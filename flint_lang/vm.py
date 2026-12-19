"""Flint 字节码编译器 + 栈式虚拟机。零依赖。"""
from .parser import (
    Int, Bool, Var, Un, Bin, Call, Index, ArrayLit,
    Let, Assign, AssignIndex, If, While, Return, Assert, ExprStmt, Block,
)
from .verify import trunc_div


class CompileError(Exception):
    pass


class VMError(Exception):
    pass


BIN_OPS = {
    "+": "ADD", "-": "SUB", "*": "MUL", "/": "DIV", "%": "MOD",
    "==": "EQ", "!=": "NE", "<": "LT", "<=": "LE", ">": "GT", ">=": "GE",
}


class FnCompiler:
    def __init__(self, fn, fnidx):
        self.fn = fn
        self.fnidx = fnidx
        self.code = []
        self.scopes = [{}]
        self.next_slot = 0
        self.max_slot = 0
        self.labels = {}
        self.patches = []
        self.lbl = 0

    def new_label(self):
        self.lbl += 1
        return f"L{self.lbl}"

    def emit(self, op, arg=None):
        self.code.append([op, arg])
        return len(self.code) - 1

    def jump(self, op, label):
        i = self.emit(op, None)
        self.patches.append((i, label))
        return i

    def mark(self, label):
        self.labels[label] = len(self.code)

    def bind(self, name):
        s = self.next_slot
        self.next_slot += 1
        self.max_slot = max(self.max_slot, self.next_slot)
        self.scopes[-1][name] = s
        return s

    def lookup(self, name):
        for sc in reversed(self.scopes):
            if name in sc:
                return sc[name]
        raise CompileError(f"undefined variable `{name}`")

    def compile(self):
        for p in self.fn.params:
            self.bind(p.name)
        self.compile_block(self.fn.body)
        self.emit("PUSH", 0)
        self.emit("RET")
        for i, label in self.patches:
            if label not in self.labels:
                raise CompileError("internal: unresolved label")
            self.code[i][1] = self.labels[label]
        return {
            "name": self.fn.name,
            "nparams": len(self.fn.params),
            "nlocals": self.max_slot,
            "code": self.code,
        }

    def compile_block(self, block):
        self.scopes.append({})
        for st in block.stmts:
            self.compile_stmt(st)
        if block.tail is not None:
            self.compile_expr(block.tail)
            self.emit("RET")
        self.scopes.pop()

    def compile_stmt(self, st):
        if isinstance(st, Let):
            self.compile_expr(st.e)
            s = self.bind(st.name)
            self.emit("STORE", s)
        elif isinstance(st, Assign):
            self.compile_expr(st.e)
            self.emit("STORE", self.lookup(st.name))
        elif isinstance(st, AssignIndex):
            self.emit("LOAD", self.lookup(st.base))
            self.compile_expr(st.idx)
            self.compile_expr(st.e)
            self.emit("ASET")
        elif isinstance(st, If):
            self.compile_expr(st.cond)
            else_l = self.new_label()
            end_l = self.new_label()
            self.jump("JZ", else_l)
            self.compile_block(st.then)
            self.jump("JMP", end_l)
            self.mark(else_l)
            if st.orelse is not None:
                self.compile_block(st.orelse)
            self.mark(end_l)
        elif isinstance(st, While):
            start = self.new_label()
            end = self.new_label()
            self.mark(start)
            self.compile_expr(st.cond)
            self.jump("JZ", end)
            self.compile_block(st.body)
            self.jump("JMP", start)
            self.mark(end)
        elif isinstance(st, Return):
            if st.e is None:
                self.emit("PUSH", 0)
            else:
                self.compile_expr(st.e)
            self.emit("RET")
        elif isinstance(st, Assert):
            self.compile_expr(st.cond)
            ok = self.new_label()
            self.jump("JNZ", ok)
            self.emit("TRAP")
            self.mark(ok)
        elif isinstance(st, ExprStmt):
            self.compile_expr(st.e)
            self.emit("POP")

    def compile_expr(self, e):
        if isinstance(e, Int):
            self.emit("PUSH", e.value)
        elif isinstance(e, Bool):
            self.emit("PUSH", bool(e.value))
        elif isinstance(e, Var):
            self.emit("LOAD", self.lookup(e.name))
        elif isinstance(e, Un):
            self.compile_expr(e.e)
            self.emit("NEG" if e.op == "-" else "NOT")
        elif isinstance(e, Bin):
            if e.op == "&&":
                end = self.new_label()
                fl = self.new_label()
                self.compile_expr(e.l)
                self.jump("JZ", fl)
                self.compile_expr(e.r)
                self.jump("JMP", end)
                self.mark(fl)
                self.emit("PUSH", False)
                self.mark(end)
            elif e.op == "||":
                end = self.new_label()
                tl = self.new_label()
                self.compile_expr(e.l)
                self.jump("JNZ", tl)
                self.compile_expr(e.r)
                self.jump("JMP", end)
                self.mark(tl)
                self.emit("PUSH", True)
                self.mark(end)
            else:
                self.compile_expr(e.l)
                self.compile_expr(e.r)
                op = BIN_OPS.get(e.op)
                if op is None:
                    raise CompileError(f"unknown operator {e.op}")
                self.emit(op)
        elif isinstance(e, Call):
            if e.name == "print":
                self.compile_expr(e.args[0])
                self.emit("PRINT")
                self.emit("PUSH", 0)
            else:
                for a in e.args:
                    self.compile_expr(a)
                self.emit("CALL", [self.fnidx[e.name], len(e.args)])
        elif isinstance(e, Index):
            self.compile_expr(e.base)
            self.compile_expr(e.idx)
            self.emit("AGET")
        elif isinstance(e, ArrayLit):
            for el in e.elems:
                self.compile_expr(el)
            self.emit("NEWARR", len(e.elems))
        else:
            raise CompileError(f"unsupported expression {type(e).__name__}")


def compile_program(prog):
    fnidx = {f.name: i for i, f in enumerate(prog.fns)}
    return [FnCompiler(fn, fnidx).compile() for fn in prog.fns]


def run(fns, entry="main"):
    idx = {f["name"]: i for i, f in enumerate(fns)}
    if entry not in idx:
        raise VMError(f"no `{entry}` function")
    stack = []
    frames = []

    def make_frame(fi, args):
        f = fns[fi]
        locs = [0] * f["nlocals"]
        for i, a in enumerate(args):
            locs[i] = a
        return {"fi": fi, "code": f["code"], "locals": locs, "pc": 0}

    frames.append(make_frame(idx[entry], []))
    while frames:
        fr = frames[-1]
        code = fr["code"]
        if fr["pc"] >= len(code):
            raise VMError("fell off the end of a function")
        op, arg = code[fr["pc"]]
        fr["pc"] += 1
        if op == "PUSH":
            stack.append(arg)
        elif op == "LOAD":
            stack.append(fr["locals"][arg])
        elif op == "STORE":
            fr["locals"][arg] = stack.pop()
        elif op == "ADD":
            b = stack.pop()
            a = stack.pop()
            stack.append(a + b)
        elif op == "SUB":
            b = stack.pop()
            a = stack.pop()
            stack.append(a - b)
        elif op == "MUL":
            b = stack.pop()
            a = stack.pop()
            stack.append(a * b)
        elif op == "DIV":
            b = stack.pop()
            a = stack.pop()
            if b == 0:
                raise VMError("division by zero at runtime")
            stack.append(trunc_div(a, b))
        elif op == "MOD":
            b = stack.pop()
            a = stack.pop()
            if b == 0:
                raise VMError("modulo by zero at runtime")
            stack.append(a - trunc_div(a, b) * b)
        elif op == "NEG":
            stack.append(-stack.pop())
        elif op == "NOT":
            stack.append(not stack.pop())
        elif op == "EQ":
            b = stack.pop()
            a = stack.pop()
            stack.append(a == b)
        elif op == "NE":
            b = stack.pop()
            a = stack.pop()
            stack.append(a != b)
        elif op == "LT":
            b = stack.pop()
            a = stack.pop()
            stack.append(a < b)
        elif op == "LE":
            b = stack.pop()
            a = stack.pop()
            stack.append(a <= b)
        elif op == "GT":
            b = stack.pop()
            a = stack.pop()
            stack.append(a > b)
        elif op == "GE":
            b = stack.pop()
            a = stack.pop()
            stack.append(a >= b)
        elif op == "JMP":
            fr["pc"] = arg
        elif op == "JZ":
            if not stack.pop():
                fr["pc"] = arg
        elif op == "JNZ":
            if stack.pop():
                fr["pc"] = arg
        elif op == "CALL":
            fi, n = arg
            args = stack[-n:] if n else []
            if n:
                del stack[-n:]
            frames.append(make_frame(fi, args))
        elif op == "RET":
            v = stack.pop()
            frames.pop()
            if not frames:
                return v
            stack.append(v)
        elif op == "PRINT":
            v = stack.pop()
            if isinstance(v, bool):
                print("true" if v else "false")
            else:
                print(v)
        elif op == "NEWARR":
            n = arg
            arr = stack[-n:] if n else []
            if n:
                del stack[-n:]
            stack.append(arr)
        elif op == "AGET":
            i = stack.pop()
            arr = stack.pop()
            stack.append(arr[i])
        elif op == "ASET":
            v = stack.pop()
            i = stack.pop()
            arr = stack.pop()
            arr[i] = v
        elif op == "POP":
            stack.pop()
        elif op == "TRAP":
            raise VMError("assertion failed at runtime")
        else:
            raise VMError(f"unknown opcode {op}")
    return None
