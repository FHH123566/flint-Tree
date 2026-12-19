#!/usr/bin/env python3
"""Flint（燧石）命令行入口。

用法：
  python flint.py check  <file.fl>          静态验证（不运行）
  python flint.py run    <file.fl>          验证后编译并运行
  python flint.py run    <file.fl> --no-verify   跳过验证直接运行（不保证安全）
  python flint.py build  <file.fl> -o a.flb 验证后编译成字节码 JSON
  python flint.py exec   <a.flb>            运行已编译的字节码
  python flint.py version
"""
import sys
import os
import json

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from flint_lang.lexer import tokenize, LexError
from flint_lang.parser import Parser, ParseError
from flint_lang.verify import Verifier
from flint_lang.vm import compile_program, run, VMError, CompileError

VERSION = "0.1.0"


def die(msg, code=2):
    print(msg, file=sys.stderr)
    sys.exit(code)


def load(path):
    try:
        src = open(path, encoding="utf-8").read()
    except OSError as e:
        die(f"flint: cannot read `{path}`: {e.strerror}")
    try:
        toks = tokenize(src)
        prog = Parser(toks).parse_program()
    except LexError as e:
        print(f"{path}:{e.line}:{e.col}: error: {e.msg}")
        sys.exit(1)
    except ParseError as e:
        print(f"{path}:{e.line}:{e.col}: error: {e.msg}")
        sys.exit(1)
    return prog


def verify(prog, path):
    errs = Verifier(prog).verify()
    for line, col, msg in errs:
        print(f"{path}:{line}:{col}: error: {msg}")
    return errs


def cmd_check(args):
    if not args:
        die("usage: flint check <file.fl>")
    path = args[0]
    prog = load(path)
    errs = verify(prog, path)
    if errs:
        print(f"\n✗ {len(errs)} verification error(s) in {path}")
        return 1
    print(f"✓ verified: {path}")
    return 0


def cmd_run(args):
    if not args:
        die("usage: flint run <file.fl> [--no-verify]")
    path = args[0]
    no_verify = "--no-verify" in args
    prog = load(path)
    if not no_verify:
        errs = verify(prog, path)
        if errs:
            print(f"\n✗ {len(errs)} verification error(s) in {path} — refusing to run")
            return 1
    else:
        print("warning: running WITHOUT verification (no safety guarantees)", file=sys.stderr)
    try:
        fns = compile_program(prog)
    except CompileError as e:
        print(f"flint: compile error: {e}", file=sys.stderr)
        return 1
    try:
        result = run(fns)
    except VMError as e:
        print(f"flint: runtime error: {e}", file=sys.stderr)
        return 1
    if isinstance(result, bool):
        return 0
    if isinstance(result, int):
        return result & 0xFF
    return 0


def cmd_build(args):
    if len(args) < 1:
        die("usage: flint build <file.fl> -o <out.flb>")
    path = args[0]
    out = None
    for i, a in enumerate(args):
        if a == "-o" and i + 1 < len(args):
            out = args[i + 1]
    if out is None:
        out = os.path.splitext(path)[0] + ".flb"
    prog = load(path)
    errs = verify(prog, path)
    if errs:
        print(f"\n✗ {len(errs)} verification error(s) in {path}")
        return 1
    try:
        fns = compile_program(prog)
    except CompileError as e:
        print(f"flint: compile error: {e}", file=sys.stderr)
        return 1
    payload = {"flint": VERSION, "functions": fns}
    with open(out, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, separators=(",", ":"))
    print(f"✓ built {out} ({len(fns)} function(s), {sum(len(f['code']) for f in fns)} instructions)")
    return 0


def cmd_exec(args):
    if not args:
        die("usage: flint exec <file.flb>")
    path = args[0]
    try:
        payload = json.load(open(path, encoding="utf-8"))
    except (OSError, ValueError) as e:
        die(f"flint: cannot read bytecode `{path}`: {e}")
    try:
        result = run(payload["functions"])
    except VMError as e:
        print(f"flint: runtime error: {e}", file=sys.stderr)
        return 1
    if isinstance(result, int) and not isinstance(result, bool):
        return result & 0xFF
    return 0


def main(argv):
    if len(argv) < 2 or argv[1] in ("-h", "--help", "help"):
        print(__doc__)
        return 0
    cmd = argv[1]
    rest = argv[2:]
    if cmd == "version" or cmd == "--version":
        print(f"flint {VERSION}")
        return 0
    if cmd == "check":
        return cmd_check(rest)
    if cmd == "run":
        return cmd_run(rest)
    if cmd == "build":
        return cmd_build(rest)
    if cmd == "exec":
        return cmd_exec(rest)
    die(f"flint: unknown command `{cmd}` (try `flint --help`)", 2)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
