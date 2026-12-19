"""Flint 自动化测试：验证器 + 编译器 + VM。直接 `python tests/test_flint.py`。"""
import os
import sys
import json
import tempfile
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from flint_lang.lexer import tokenize, LexError
from flint_lang.parser import Parser, ParseError
from flint_lang.verify import Verifier
from flint_lang.vm import compile_program, run, VMError

PY = sys.executable
FLINT = os.path.join(ROOT, "flint.py")

passed = 0
failed = 0


def check(name, cond, detail=""):
    global passed, failed
    if cond:
        passed += 1
        print(f"  PASS  {name}")
    else:
        failed += 1
        print(f"  FAIL  {name}  {detail}")


def verify_src(src):
    prog = Parser(tokenize(src)).parse_program()
    return Verifier(prog).verify()


def run_src(src):
    prog = Parser(tokenize(src)).parse_program()
    errs = Verifier(prog).verify()
    if errs:
        raise AssertionError(f"unexpected verification errors: {errs}")
    return run(compile_program(prog))


def cli(args):
    r = subprocess.run([PY, FLINT] + args, capture_output=True, text=True, encoding="utf-8")
    return r.returncode, r.stdout, r.stderr


# ---------------------------------------------------------------- 示例程序
PASS_EXAMPLES = {
    "safe_div": "3\n-3\n",
    "gcd": "6\n1\n25\n",
    "count": "10\n0\n",
    "bounds": "10\n40\n",
    "abs": "5\n7\n",
}

REJECT_EXAMPLES = {
    "reject_overflow": "overflow",
    "reject_div_zero": "division by zero",
    "reject_bounds": "out of bounds",
    "reject_ensures": "postcondition",
    "reject_requires": "requires",
}

print("== 示例程序：应通过验证并输出正确结果 ==")
for name, expected in PASS_EXAMPLES.items():
    path = os.path.join(ROOT, "examples", name + ".fl")
    code, out, err = cli(["check", path])
    check(f"{name}: 验证通过", code == 0, err or out)
    code, out, err = cli(["run", path])
    check(f"{name}: 运行输出正确", code == 0 and out == expected, repr(out))

print("== 示例程序：应被验证器拒绝 ==")
for name, keyword in REJECT_EXAMPLES.items():
    path = os.path.join(ROOT, "examples", name + ".fl")
    code, out, err = cli(["check", path])
    check(f"{name}: 被拒绝", code == 1 and keyword in out.lower(), repr(out))

print("== 字节码 build / exec 往返 ==")
with tempfile.TemporaryDirectory() as td:
    flb = os.path.join(td, "gcd.flb")
    code, out, err = cli(["build", os.path.join(ROOT, "examples", "gcd.fl"), "-o", flb])
    check("build 成功", code == 0 and os.path.exists(flb), err or out)
    payload = json.load(open(flb, encoding="utf-8"))
    check("字节码结构正确", "functions" in payload and len(payload["functions"]) == 2)
    code, out, err = cli(["exec", flb])
    check("exec 输出正确", code == 0 and out == "6\n1\n25\n", repr(out))

print("== 验证器细项 ==")
check("加法溢出被拒", any("overflow" in m for _, _, m in verify_src(
    "fn f(a: i32, b: i32) -> i32 { a + b }")))
check("减法溢出被拒", any("overflow" in m for _, _, m in verify_src(
    "fn f(a: i32) -> i32 { a - 2147483647 }")))
check("乘法溢出被拒", any("overflow" in m for _, _, m in verify_src(
    "fn f(a: i32) -> i32 { a * a }")))
check("乘法在范围内通过", verify_src(
    "fn f(a: i32) -> i32 requires { a >= 0 && a <= 100 } { a * a }") == [])
check("MIN 取负溢出被拒", any("overflow" in m for _, _, m in verify_src(
    "fn f(a: i32) -> i32 { -a }")))
check("MIN 取负有 requires 保护则通过", verify_src(
    "fn f(a: i32) -> i32 requires { a > -2147483648 } { -a }") == [])
check("取模除零被拒", any("modulo by zero" in m for _, _, m in verify_src(
    "fn f(a: i32, b: i32) -> i32 { a % b }")))
check("requires 约束下除法通过", verify_src(
    "fn f(a: i32, b: i32) -> i32 requires { b > 0 } { a / b }") == [])
check("索引边界精确判断通过", verify_src(
    "fn f(i: i32) -> i32 requires { i >= 0 && i < 3 } { let a = [1,2,3]; a[i] }") == [])
check("索引上界越界被拒", any("out of bounds" in m for _, _, m in verify_src(
    "fn f(i: i32) -> i32 requires { i >= 0 && i < 4 } { let a = [1,2,3]; a[i] }")))
check("requires 排除负索引后通过", verify_src(
    "fn f(i: i32) -> i32 requires { i > -1 && i < 3 } { let a = [1,2,3]; a[i] }") == [])
check("数组写入越界被拒", any("out of bounds" in m for _, _, m in verify_src(
    "fn f(i: i32) { let mut a = [1,2,3]; a[i] = 5; }")))
check("循环不变量不成立被拒", any("invariant" in m for _, _, m in verify_src(
    "fn f(n: i32) -> i32 requires { n > 0 } { let mut i = 0; while i < n invariant { i >= 0 && i < n } { i = i + 1; } i }")))
check("循环不变量保持被拒", any("invariant" in m for _, _, m in verify_src(
    "fn f(n: i32) -> i32 requires { n >= 0 } { let mut i = 0; while i < n invariant { i >= 0 && i <= n && i < n } { i = i + 1; } i }")))
check("不可变变量赋值被拒", any("immutable" in m for _, _, m in verify_src(
    "fn f() -> i32 { let x = 1; x = 2; x }")))
check("类型错误被拒", any("mismatch" in m for _, _, m in verify_src(
    "fn f() -> i32 { let x: i32 = true; x }")))
check("未定义变量被拒", any("undefined" in m for _, _, m in verify_src(
    "fn f() -> i32 { y }")))
check("调用参数数量错误被拒", any("expects" in m for _, _, m in verify_src(
    "fn g(x: i32) -> i32 { x }\nfn f() -> i32 { g(1, 2) }")))
check("缺少返回值被拒", any("without returning" in m for _, _, m in verify_src(
    "fn f(x: i32) -> i32 { if x > 0 { return 1; } }")))
check("assert 不成立被拒", any("assertion" in m for _, _, m in verify_src(
    "fn f(x: i32) -> i32 requires { x >= 0 } { assert(x > 0); x }")))
check("assert 成立通过", verify_src(
    "fn f(x: i32) -> i32 requires { x >= 0 } { assert(x >= 0); x }") == [])

print("== 验证器语义：契约必须被真正证明 ==")
check("调用者看不到函数体，只能靠 ensures", any("requires" in m for _, _, m in verify_src(
    """
    fn half(x: i32) -> i32 requires { x >= 2 } ensures { result >= 1 } { x / 2 }
    fn f(a: i32) -> i32 { half(a) }
    """)))
check("满足 requires 的调用通过", verify_src(
    """
    fn half(x: i32) -> i32 requires { x >= 2 } ensures { result >= 1 } { x / 2 }
    fn f(a: i32) -> i32 requires { a >= 2 } ensures { result >= 1 } { half(a) }
    """) == [])
check("ensures 不成立时被拒", any("postcondition" in m for _, _, m in verify_src(
    "fn f(x: i32) -> i32 requires { x >= 0 } ensures { result > 0 } { x }")))
check("ensures 成立时通过", verify_src(
    "fn f(x: i32) -> i32 requires { x > 0 } ensures { result > 0 } { x }") == [])

print("== VM 运行时行为 ==")
check("if/else 分支", run_src("fn f(x: i32) -> i32 { if x > 0 { return 1; } else { return 2; } } fn main() -> i32 { f(5) }") == 1)
check("逻辑与或非", run_src("fn f(a: bool, b: bool) -> bool { (a && b) || !a } fn main() -> i32 { return 0; }") == 0)
check("数组读写", run_src("""
    fn f() -> i32 {
        let mut a = [1, 2, 3];
        a[1] = 40;
        a[0] + a[1] + a[2]
    }
    fn main() -> i32 { f() }
""") == 44)
check("截断除法与取模", run_src("""
    fn f(a: i32, b: i32) -> i32 requires { a >= -1000 && a <= 1000 && b > 0 && b <= 10 } { a / b + (a % b) * 10 }
    fn main() -> i32 { f(-7, 2) }
""") == -3 + -1 * 10)

print("== CLI 行为 ==")
code, out, err = cli(["check", os.path.join(ROOT, "examples", "reject_overflow.fl")])
check("check 拒绝时退出码为 1", code == 1)
code, out, err = cli(["run", os.path.join(ROOT, "examples", "reject_overflow.fl")])
check("run 拒绝时退出码为 1 且不执行", code == 1 and "refusing to run" in out, repr(out))
code, out, err = cli(["run", os.path.join(ROOT, "examples", "reject_overflow.fl"), "--no-verify"])
check("--no-verify 可强行运行", code == 3, (code, err))

print()
print(f"passed: {passed} failed: {failed}")
sys.exit(1 if failed else 0)
