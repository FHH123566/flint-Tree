[![test](https://github.com/FHH123566/flint-Tree/actions/workflows/test.yml/badge.svg)](https://github.com/FHH123566/flint-Tree/actions/workflows/test.yml)

![Flint demo](assets/demo.gif)

# Flint（燧石）· 轻量契约验证语言

> 灵感来自 Anthropic 的 **Rattle**（Rust 风格依赖类型语言，2026 研究预览）。
> Rattle 很强，但要 32GB 内存、4-6 小时自举、x86-64 Linux + bazel。
> **Flint 保留它最值钱的思想——"契约即证明、调用者只看契约不看实现"——把硬件门槛砍到一台老电脑就能跑。**

| | Rattle | **Flint** |
|---|---|---|
| 依赖 | bazel + gcc + rustup + 4-6 小时自举 | **一个 Python 文件（标准库，零依赖）** |
| 内存 | 32 GB（自举）/ 16 GB（运行） | **峰值 ~46 KB（验证器），Python 本身 ~15 MB** |
| 单次验证 | 分钟级 | **6.4 ms**（`gcd.fl` 解析+验证+编译） |
| 平台 | 仅 x86-64 Linux | **任何有 Python 3 的机器**（Windows / macOS / Linux / 树莓派） |
| 目标 | 验证到机器码字节 | 验证到字节码（自带栈式 VM 执行） |
| 验证深度 | 依赖类型、到 x86 可执行文件 | 溢出 / 除零 / 越界 / 契约 / 循环不变量 |
| 证明体系 | AnTT（立方类型论） | 差值约束（zone）+ 区间抽象解释 |

**一句话**：Rattle 是给"需要数学级保证的大工程"的；Flint 是"给普通人和小机器用的、带契约检查的小语言"。

## 语法速览

Rust 子集 + 三个契约关键字：

```rattle
fn div_checked(a: i32, b: i32) -> i32
    requires { b > 0 }          // 调用者必须证明 b > 0
    ensures  { result == a / b } // 函数保证返回值等于 a / b
{
    a / b                       // 这里不需要运行时检查：已证明不会除零
}

fn gcd(a: i32, b: i32) -> i32
    requires { a > 0 && b > 0 }
    ensures  { result > 0 }
{
    let mut x = a;
    let mut y = b;
    while y > 0 invariant { x > 0 && y >= 0 } {
        let t = x % y;
        x = y;
        y = t;
    }
    x
}
```

支持：`fn` / `let` / `let mut` / `if else` / `while ... invariant { }` / `return` / `assert`
类型：`i32`、`bool`、固定数组 `[i32; N]`；内置 `print(x)`。

## 验证器能证明什么

| 证明义务 | 例子 | 不通过时 |
|---|---|---|
| 加法不溢出 | `a + b` | `addition may overflow (range [...])` |
| 减法/乘法不溢出 | `a * b` | `multiplication may overflow` |
| 取负不溢出 | `-a` | `negation may overflow` |
| 不除以零 | `a / b`、`a % b` | `division by zero may occur` |
| 数组索引不越界 | `a[i]`、`a[i] = v` | `index may be out of bounds` |
| `requires` 在调用点成立 | `div_checked(x, 0)` | `cannot prove requires of ...` |
| `ensures` 在 return 处成立 | `ensures { result > x }` | `postcondition may not hold` |
| 循环不变量：进入成立、每轮保持 | `while ... invariant { }` | `loop invariant ...` |
| `assert` 恒真 | `assert(x > 0)` | `assertion may fail` |
| 不可变变量/类型/未定义/缺返回值 | — | 对应错误 |

**核心机制**：调用者只看到被调函数的 `requires` / `ensures`，**永远看不到函数体**——和 Rattle 的模块化验证一致。
调用点用 `requires` 检查实参；返回值用 `ensures` 推断范围。

**抽象域**：差值约束（zone：`x - y <= c` 的可判定片段）+ 区间。
所以它能推出 `i <= n && i >= n → i == n` 这类关系，也能在分支里收紧范围：
`if i < n { ... i <= n - 1 ... }`。

**它证明不了什么**（诚实边界）：
- 终止性（只保证部分正确性，不证循环会停）
- 乘积累加类循环不变量（如 `s <= s + a[i]` 这种非区间封闭的归纳）——需要更强的域
- 浮点、堆、递归、泛型、并发
- 也不做运行时检查之外的兜底：`--no-verify` 会跳过验证，官方不保证安全

## 用法

```bash
python flint.py check  examples/safe_div.fl      # 静态验证（不运行）
python flint.py run    examples/gcd.fl           # 验证通过才编译并运行
python flint.py run    examples/reject_overflow.fl --no-verify   # 强行跳过验证（不保证安全）
python flint.py build  examples/gcd.fl -o gcd.flb  # 编译成字节码 JSON（651 字节）
python flint.py exec   gcd.flb                    # 运行字节码
```

Windows 也可以双击 `flint.bat` 看演示。

## 示例（`examples/`）

**通过验证（5 个）**
| 文件 | 演示点 | 输出 |
|---|---|---|
| `safe_div.fl` | requires 保护除法、ensures 用 AST 相等证明 | `3` / `-3` |
| `gcd.fl` | 循环不变量 + 取模 + 赋值改名保持 `x == y` 关系 | `6` / `1` / `25` |
| `count.fl` | zone 证明循环出口 `i == n`，ensures `result == n` | `10` / `0` |
| `bounds.fl` | requires 保证数组索引 `0 <= i < 4` | `10` / `40` |
| `abs.fl` | 分支细化 `x > MIN` 让 `-x` 不溢出 | `5` / `7` |

**被验证器拒绝（5 个）**
| 文件 | 拒绝原因 |
|---|---|
| `reject_overflow.fl` | `a + b` 可能溢出 |
| `reject_div_zero.fl` | 未证明 `b != 0` |
| `reject_bounds.fl` | 索引可能越界 |
| `reject_ensures.fl` | `ensures { result > x }` 不成立 |
| `reject_requires.fl` | 调用 `need_pos(-5)` 不满足 `requires { x > 0 }` |

## 测试

```bash
python tests/test_flint.py     # 50 项断言：5 通过示例 + 5 拒绝示例 + 验证器细项 + VM + CLI
```

## 文件结构

```
Flint语言/
├─ flint.py                 CLI 入口（check / run / build / exec / version）
├─ flint_lang/
│  ├─ lexer.py              词法分析（98 行）
│  ├─ parser.py             递归下降语法分析 → AST（476 行）
│  ├─ verify.py             静态验证器：zone + 区间（941 行）
│  └─ vm.py                 字节码编译器 + 栈式 VM（330 行）
├─ examples/                10 个示例（5 通过 + 5 拒绝）
├─ tests/test_flint.py      50 项自动化测试
├─ flint.bat                Windows 双击演示
└─ README.md                本文件
```

## 与 Rattle 的思想对照

| Rattle 概念 | Flint 对应 | 说明 |
|---|---|---|
| `requires { P }` / `ensures { Q }` | 同名同语法 | 契约用表达式写，不求人 |
| 契约编译成证明义务 | 验证器把每个运算变成证明义务 | `+ - * / %`、索引、调用 |
| 调用者只看契约 | 同 | 返回值从 `ensures` 推断 |
| 循环不变量 / 度量 | `invariant { }` | 不证终止（无 measure） |
| `#[total]` 不 panic | 验证通过即不会溢出/除零/越界 | 无运行时检查 |
| 已验证后端 | 自带 VM 字节码 | 不做机器码级 refinement 证明 |
| AnTT 证明项 | zone/区间自动判定 | 用户不写证明，验证器自动证 |

**取舍说明**：Rattle 的强项是"证明能到机器码、依赖类型能表达任意数学命题"；Flint 砍掉了这两样，换来零依赖、毫秒级、几十 KB 内存。它验证的是**工程上最常出 bug 的那几类**（溢出/除零/越界/契约），用自动判定而不是手写证明。
