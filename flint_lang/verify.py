"""Flint 静态验证器。

抽象域：差值约束（zone，x - y <= c）+ 布尔三值 + 数组元素区间。
证明义务：
  - 算术不溢出（+ - * / % 一元负号）
  - 不除以零
  - 数组索引不越界
  - requires 在调用点成立
  - ensures 在 return 处成立
  - 循环不变量在进入时成立、每轮保持
  - assert 恒真

调用者只看被调函数的契约（requires/ensures），不看函数体 —— 与 Rattle 相同的模块化推理。
"""
from .parser import (
    Int, Bool, Var, Un, Bin, Call, Index, ArrayLit,
    Let, Assign, AssignIndex, If, While, Return, Assert, ExprStmt, Block, Fn, Program,
)

MIN32 = -2147483648
MAX32 = 2147483647
INF = 10 ** 15
ZERO = "@0"


def trunc_div(a, b):
    q = abs(a) // abs(b)
    if (a < 0) != (b < 0):
        q = -q
    return q


class Zone:
    """差值约束：d[(a,b)] 是 a - b 的上界。"""

    def __init__(self):
        self.vars = {ZERO}
        self.d = {(ZERO, ZERO): 0}

    def clone(self):
        z = Zone()
        z.vars = set(self.vars)
        z.d = dict(self.d)
        return z

    def get(self, a, b):
        return self.d.get((a, b), INF)

    def le(self, a, b, c):
        if c < self.d.get((a, b), INF):
            self.d[(a, b)] = c

    def close(self):
        vs = list(self.vars)
        for k in vs:
            for i in vs:
                dik = self.get(i, k)
                if dik >= INF:
                    continue
                for j in vs:
                    dkj = self.get(k, j)
                    if dkj >= INF:
                        continue
                    s = dik + dkj
                    if s < self.get(i, j):
                        self.d[(i, j)] = s

    def consistent(self):
        for v in self.vars:
            if self.get(v, v) < 0:
                return False
        return True

    def bounds(self, v):
        lo = -self.get(ZERO, v)
        hi = self.get(v, ZERO)
        return lo, hi

    def add_var(self, v, lo, hi):
        self.vars.add(v)
        self.d[(v, v)] = 0
        self.le(v, ZERO, hi)
        self.le(ZERO, v, -lo)
        self.close()

    def drop_var(self, v):
        for w in list(self.vars):
            self.d.pop((v, w), None)
            self.d.pop((w, v), None)
        self.vars.discard(v)


class Env:
    def __init__(self):
        self.z = Zone()
        self.bools = {}
        self.arrs = {}
        self.types = {}
        self.mut = set()

    def clone(self):
        e = Env()
        e.z = self.z.clone()
        e.bools = dict(self.bools)
        e.arrs = {k: (list(v[0]), v[1]) for k, v in self.arrs.items()}
        e.types = dict(self.types)
        e.mut = set(self.mut)
        return e

    def drop(self, name):
        if name in self.z.vars:
            self.z.drop_var(name)
        self.bools.pop(name, None)
        self.arrs.pop(name, None)
        self.types.pop(name, None)
        self.mut.discard(name)


def _ty_name(ty):
    if ty == "i32":
        return "i32"
    if ty == "bool":
        return "bool"
    return f"[{ty[1]}; {ty[2]}]"


class Verifier:
    def __init__(self, prog):
        self.prog = prog
        self.fns = {f.name: f for f in prog.fns}
        self.errors = []
        self.fn = None
        self.n = 0

    # ---------- 工具 ----------
    def err(self, node, msg):
        self.errors.append((getattr(node, "line", 0), getattr(node, "col", 0), msg))

    def fresh(self):
        self.n += 1
        return f"@t{self.n}"

    # ---------- 入口 ----------
    def verify(self):
        for fn in self.prog.fns:
            self.verify_fn(fn)
        return self.errors

    def verify_fn(self, fn):
        self.fn = fn
        env = Env()
        for p in fn.params:
            if p.ty == "i32":
                env.z.add_var(p.name, MIN32, MAX32)
                env.types[p.name] = "i32"
            elif p.ty == "bool":
                env.bools[p.name] = None
                env.types[p.name] = "bool"
            else:
                env.arrs[p.name] = ([(MIN32, MAX32)] * p.ty[2], "i32")
                env.types[p.name] = p.ty
        for r in fn.requires:
            env = self.refine(env, r, True)
            if env is None:
                return
        out = self.check_block(fn.body, env)
        if out is not None and fn.ret is not None:
            self.err(fn, f"function `{fn.name}` may finish without returning a value")

    # ---------- 块 / 语句 ----------
    def check_block(self, block, env):
        if env is None:
            return None
        env = env.clone()
        declared = []
        for st in block.stmts:
            if env is None:
                break
            if isinstance(st, Let):
                declared.append(st.name)
            env = self.check_stmt(st, env)
        if block.tail is not None and env is not None:
            v = self.eval(env, block.tail)
            self.check_ensures(env, block.tail, v)
            env = None
        if env is not None:
            for name in declared:
                env.drop(name)
        return env

    def check_stmt(self, st, env):
        if isinstance(st, Let):
            v = self.eval(env, st.e)
            if v is None:
                return env
            if st.name in env.types:
                self.err(st, f"variable `{st.name}` is already declared")
                return env
            if st.ty is not None:
                self.check_type(st, st.ty, v)
            self.bind(env, st.name, v, st.mutable)
            return env

        if isinstance(st, Assign):
            if st.name not in env.types:
                self.err(st, f"assignment to undeclared variable `{st.name}`")
                return env
            if st.name not in env.mut:
                self.err(st, f"cannot assign to immutable variable `{st.name}` (declare it with `let mut`)")
                return env
            if env.types[st.name] != "i32":
                self.err(st, f"`{st.name}` is not an i32")
                return env
            return self.assign_var(env, st.name, st.e)

        if isinstance(st, AssignIndex):
            if st.base not in env.arrs:
                self.err(st, f"`{st.base}` is not an array")
                return env
            if st.base not in env.mut:
                self.err(st, f"cannot assign to immutable array `{st.base}` (declare it with `let mut`)")
                return env
            idx = self.eval(env, st.idx)
            if idx is None:
                return env
            if idx[0] != "i":
                self.err(st.idx, "index must be i32")
                return env
            elems, et = env.arrs[st.base]
            self.check_bounds(st, idx, len(elems))
            val = self.eval(env, st.e)
            if val is None:
                return env
            if val[0] != "i":
                self.err(st.e, "array element must be i32")
                return env
            env = env.clone()
            elems = list(env.arrs[st.base][0])
            if idx[1] == idx[2] and 0 <= idx[1] < len(elems):
                elems[idx[1]] = (val[1], val[2])
            else:
                elems = [(min(x[0], val[1]), max(x[1], val[2])) for x in elems]
            env.arrs[st.base] = (elems, et)
            return env

        if isinstance(st, If):
            c = self.eval(env, st.cond)
            if c is None:
                return env
            if c[0] != "b":
                self.err(st.cond, "`if` condition must be bool")
                return env
            t_env = self.refine(env, st.cond, True)
            e_env = self.refine(env, st.cond, False)
            t_out = self.check_block(st.then, t_env) if t_env is not None else None
            if st.orelse is not None and e_env is not None:
                e_out = self.check_block(st.orelse, e_env)
            else:
                e_out = e_env
            return self.join(t_out, e_out)

        if isinstance(st, While):
            for inv in st.invariants:
                self.must_be_true(env, inv, "loop invariant does not hold on entry")
            assigned = set()
            self.collect_assigned(st.body, assigned)
            head = env.clone()
            for name in assigned:
                if name in head.z.vars:
                    head.z.drop_var(name)
                    head.z.add_var(name, MIN32, MAX32)
                elif name in head.bools:
                    head.bools[name] = None
                elif name in head.arrs:
                    elems, et = head.arrs[name]
                    head.arrs[name] = ([(MIN32, MAX32)] * len(elems), et)
            for inv in st.invariants:
                head = self.refine(head, inv, True)
                if head is None:
                    break
            if head is None:
                return None
            body_env = self.refine(head, st.cond, True)
            if body_env is not None:
                out = self.check_block(st.body, body_env)
                if out is not None:
                    for inv in st.invariants:
                        self.must_be_true(out, inv, "loop invariant may not be preserved")
            return self.refine(head, st.cond, False)

        if isinstance(st, Return):
            v = None if st.e is None else self.eval(env, st.e)
            self.check_ensures(env, st.e, v)
            return None

        if isinstance(st, Assert):
            self.must_be_true(env, st.cond, "assertion may fail")
            return env

        if isinstance(st, ExprStmt):
            self.eval(env, st.e)
            return env

        return env

    def collect_assigned(self, block, out):
        if block is None:
            return
        for st in block.stmts:
            if isinstance(st, Assign):
                out.add(st.name)
            elif isinstance(st, AssignIndex):
                out.add(st.base)
            elif isinstance(st, If):
                self.collect_assigned(st.then, out)
                self.collect_assigned(st.orelse, out)
            elif isinstance(st, While):
                self.collect_assigned(st.body, out)

    # ---------- 绑定 / 赋值 ----------
    def bind(self, env, name, v, mutable):
        if v[0] == "i":
            env.z.add_var(name, v[1], v[2])
            env.types[name] = "i32"
        elif v[0] == "b":
            env.bools[name] = v[1]
            env.types[name] = "bool"
        else:
            env.arrs[name] = (list(v[1]), v[2])
            env.types[name] = ("array", v[2], len(v[1]))
        if mutable:
            env.mut.add(name)

    def check_type(self, node, ty, v):
        if ty == "i32":
            if v[0] != "i":
                self.err(node, "type mismatch: expected i32")
        elif ty == "bool":
            if v[0] != "b":
                self.err(node, "type mismatch: expected bool")
        else:
            if v[0] != "a":
                self.err(node, f"type mismatch: expected {_ty_name(ty)}")
            elif len(v[1]) != ty[2]:
                self.err(node, f"type mismatch: expected {_ty_name(ty)}, got array of length {len(v[1])}")

    def assign_var(self, env, name, expr):
        val = self.eval(env, expr)
        if val is None:
            return env
        if val[0] != "i":
            self.err(expr, f"`{name}` is i32, cannot assign a non-i32 value")
            return env
        env = env.clone()
        z = env.z
        temp = self.fresh()
        for w in list(z.vars):
            z.le(temp, w, z.get(name, w))
            z.le(w, temp, z.get(w, name))
        z.vars.add(temp)
        z.d[(temp, temp)] = 0
        z.drop_var(name)
        z.add_var(name, MIN32, MAX32)
        lin = self.lin_subst(env, expr, {name: temp})
        if lin is not None:
            v, k = lin
            vv = v if v is not None else ZERO
            z.le(name, vv, k)
            z.le(vv, name, -k)
        else:
            z.le(name, ZERO, val[2])
            z.le(ZERO, name, -val[1])
        z.close()
        z.drop_var(temp)
        if not z.consistent():
            return None
        return env

    # ---------- 表达式求值（静态） ----------
    def eval(self, env, e):
        if isinstance(e, Int):
            return ("i", e.value, e.value)
        if isinstance(e, Bool):
            return ("b", e.value)
        if isinstance(e, Var):
            ty = env.types.get(e.name)
            if ty is None:
                self.err(e, f"undefined variable `{e.name}`")
                return None
            if ty == "i32":
                lo, hi = env.z.bounds(e.name)
                return ("i", max(lo, MIN32), min(hi, MAX32))
            if ty == "bool":
                return ("b", env.bools.get(e.name))
            elems, et = env.arrs[e.name]
            return ("a", elems, et)
        if isinstance(e, Un):
            v = self.eval(env, e.e)
            if v is None:
                return None
            if e.op == "-":
                if v[0] != "i":
                    self.err(e, "unary `-` needs i32")
                    return None
                if v[1] <= MIN32:
                    self.err(e, "negation may overflow")
                    return ("i", MIN32, MAX32)
                return ("i", -v[2], -v[1])
            if e.op == "!":
                if v[0] != "b":
                    self.err(e, "`!` needs bool")
                    return None
                return ("b", None if v[1] is None else (not v[1]))
        if isinstance(e, Bin):
            return self.eval_bin(env, e)
        if isinstance(e, Call):
            return self.eval_call(env, e)
        if isinstance(e, Index):
            base = self.eval(env, e.base)
            if base is None:
                return None
            if base[0] != "a":
                self.err(e, "indexing needs an array")
                return None
            idx = self.eval(env, e.idx)
            if idx is None:
                return None
            if idx[0] != "i":
                self.err(e, "index must be i32")
                return None
            elems, et = base[1], base[2]
            self.check_bounds(e, idx, len(elems))
            if idx[1] == idx[2] and 0 <= idx[1] < len(elems):
                return ("i", elems[idx[1]][0], elems[idx[1]][1])
            lo = min(x[0] for x in elems)
            hi = max(x[1] for x in elems)
            return ("i", lo, hi)
        if isinstance(e, ArrayLit):
            elems = []
            for el in e.elems:
                v = self.eval(env, el)
                if v is None:
                    return None
                if v[0] != "i":
                    self.err(el, "array elements must be i32")
                    return None
                elems.append((v[1], v[2]))
            return ("a", elems, "i32")
        self.err(e, "unsupported expression")
        return None

    def eval_bin(self, env, e):
        op = e.op
        if op == "&&":
            l = self.eval(env, e.l)
            if l is None:
                return None
            if l[0] != "b":
                self.err(e, "`&&` needs bool operands")
                return None
            if l[1] is False:
                return ("b", False)
            renv = self.refine(env, e.l, True) if l[1] is None else env
            if renv is None:
                return ("b", False)
            r = self.eval(renv, e.r)
            if r is None:
                return None
            if r[0] != "b":
                self.err(e, "`&&` needs bool operands")
                return None
            if l[1] is True:
                return r
            if r[1] is False:
                return ("b", False)
            return ("b", None)
        if op == "||":
            l = self.eval(env, e.l)
            if l is None:
                return None
            if l[0] != "b":
                self.err(e, "`||` needs bool operands")
                return None
            if l[1] is True:
                return ("b", True)
            renv = self.refine(env, e.l, False) if l[1] is None else env
            if renv is None:
                return ("b", True)
            r = self.eval(renv, e.r)
            if r is None:
                return None
            if r[0] != "b":
                self.err(e, "`||` needs bool operands")
                return None
            if l[1] is False:
                return r
            if r[1] is True:
                return ("b", True)
            return ("b", None)

        lv = self.eval(env, e.l)
        rv = self.eval(env, e.r)
        if lv is None or rv is None:
            return None

        if op in ("+", "-", "*", "/", "%"):
            if lv[0] != "i" or rv[0] != "i":
                self.err(e, f"`{op}` needs i32 operands")
                return None
            if op == "+":
                lo, hi = lv[1] + rv[1], lv[2] + rv[2]
                if lo < MIN32 or hi > MAX32:
                    self.err(e, f"addition may overflow (range [{lo}, {hi}])")
                    return ("i", max(lo, MIN32), min(hi, MAX32))
                return ("i", lo, hi)
            if op == "-":
                lo, hi = lv[1] - rv[2], lv[2] - rv[1]
                if lo < MIN32 or hi > MAX32:
                    self.err(e, f"subtraction may overflow (range [{lo}, {hi}])")
                    return ("i", max(lo, MIN32), min(hi, MAX32))
                return ("i", lo, hi)
            if op == "*":
                cands = [lv[1] * rv[1], lv[1] * rv[2], lv[2] * rv[1], lv[2] * rv[2]]
                lo, hi = min(cands), max(cands)
                if lo < MIN32 or hi > MAX32:
                    self.err(e, f"multiplication may overflow (range [{lo}, {hi}])")
                    return ("i", max(lo, MIN32), min(hi, MAX32))
                return ("i", lo, hi)
            if op in ("/", "%"):
                if rv[1] <= 0 <= rv[2]:
                    word = "division" if op == "/" else "modulo"
                    self.err(e, f"{word} by zero may occur (divisor in [{rv[1]}, {rv[2]}])")
                    return ("i", MIN32, MAX32)
                if lv[1] <= MIN32 <= lv[2] and rv[1] <= -1 <= rv[2]:
                    self.err(e, "division may overflow (MIN / -1)")
                    return ("i", MIN32, MAX32)
                if op == "/":
                    cands = [trunc_div(x, y) for x in (lv[1], lv[2]) for y in (rv[1], rv[2])]
                    return ("i", min(cands), max(cands))
                m = max(abs(rv[1]), abs(rv[2]))
                if lv[1] >= 0 and rv[1] > 0:
                    return ("i", 0, rv[2] - 1)
                if lv[2] <= 0 and rv[1] > 0:
                    return ("i", -(rv[2] - 1), 0)
                return ("i", -(m - 1), m - 1)

        if op in ("==", "!=", "<", "<=", ">", ">="):
            if lv[0] != rv[0]:
                self.err(e, "comparison operands must have the same type")
                return None
            if lv[0] == "i":
                return ("b", self.cmp_int(env, e, lv, rv, op))
            if op == "==":
                if lv[1] is None or rv[1] is None:
                    return ("b", None)
                return ("b", lv[1] == rv[1])
            if op == "!=":
                if lv[1] is None or rv[1] is None:
                    return ("b", None)
                return ("b", lv[1] != rv[1])
            self.err(e, f"`{op}` cannot compare bool values")
            return None
        self.err(e, f"unknown operator `{op}`")
        return None

    def cmp_int(self, env, e, lv, rv, op):
        l = self.lin(env, e.l)
        r = self.lin(env, e.r)
        if l is not None and r is not None:
            v1 = l[0] if l[0] is not None else ZERO
            k1 = l[1]
            v2 = r[0] if r[0] is not None else ZERO
            k2 = r[1]
            return self._cmp_zone(op, env.z.get(v1, v2), env.z.get(v2, v1), k2 - k1)
        a, b = lv, rv
        if op == "<":
            if a[2] < b[1]:
                return True
            if a[1] >= b[2]:
                return False
            return None
        if op == "<=":
            if a[2] <= b[1]:
                return True
            if a[1] > b[2]:
                return False
            return None
        if op == ">":
            return self.cmp_int(env, e, rv, lv, "<")
        if op == ">=":
            return self.cmp_int(env, e, rv, lv, "<=")
        if op == "==":
            if a[1] == a[2] and b[1] == b[2]:
                return a[1] == b[1]
            if a[2] < b[1] or b[2] < a[1]:
                return False
            return None
        if op == "!=":
            t = self.cmp_int(env, e, lv, rv, "==")
            return None if t is None else (not t)
        return None

    def _cmp_zone(self, op, d12, d21, delta):
        if op == "<":
            if d12 <= delta - 1:
                return True
            if d21 <= -delta - 1:
                return False
            return None
        if op == "<=":
            if d12 <= delta:
                return True
            if d21 <= -delta - 1:
                return False
            return None
        if op == ">":
            return self._cmp_zone("<", d21, d12, -delta)
        if op == ">=":
            return self._cmp_zone("<=", d21, d12, -delta)
        if op == "==":
            if d12 <= delta and d21 <= -delta:
                return True
            if d12 <= delta - 1 or d21 <= -delta - 1:
                return False
            return None
        if op == "!=":
            t = self._cmp_zone("==", d12, d21, delta)
            return None if t is None else (not t)
        return None

    def lin(self, env, e):
        """线性形式：返回 (变量名或 None, 常数偏移)；仅支持 变量 ± 常数。"""
        if isinstance(e, Int):
            return (None, e.value)
        if isinstance(e, Var):
            if env.types.get(e.name) == "i32":
                return (e.name, 0)
            return None
        if isinstance(e, Un) and e.op == "-":
            r = self.lin(env, e.e)
            if r is None:
                return None
            if r[0] is not None:
                return None
            return (None, -r[1])
        if isinstance(e, Bin) and e.op in ("+", "-"):
            a = self.lin(env, e.l)
            b = self.lin(env, e.r)
            if a is None or b is None:
                return None
            if e.op == "+":
                if a[0] is None and b[0] is None:
                    return (None, a[1] + b[1])
                if a[0] is not None and b[0] is None:
                    return (a[0], a[1] + b[1])
                if a[0] is None and b[0] is not None:
                    return (b[0], a[1] + b[1])
                return None
            if a[0] is not None and b[0] is None:
                return (a[0], a[1] - b[1])
            if a[0] is None and b[0] is None:
                return (None, a[1] - b[1])
            return None
        return None

    def lin_subst(self, env, e, subst):
        if isinstance(e, Var) and e.name in subst:
            return (subst[e.name], 0)
        if isinstance(e, Int):
            return (None, e.value)
        if isinstance(e, Var):
            if env.types.get(e.name) == "i32":
                return (e.name, 0)
            return None
        if isinstance(e, Un) and e.op == "-":
            r = self.lin_subst(env, e.e, subst)
            if r is None:
                return None
            if r[0] is not None:
                return None
            return (None, -r[1])
        if isinstance(e, Bin) and e.op in ("+", "-"):
            a = self.lin_subst(env, e.l, subst)
            b = self.lin_subst(env, e.r, subst)
            if a is None or b is None:
                return None
            if e.op == "+":
                if a[0] is None and b[0] is None:
                    return (None, a[1] + b[1])
                if a[0] is not None and b[0] is None:
                    return (a[0], a[1] + b[1])
                if a[0] is None and b[0] is not None:
                    return (b[0], a[1] + b[1])
                return None
            if a[0] is not None and b[0] is None:
                return (a[0], a[1] - b[1])
            if a[0] is None and b[0] is None:
                return (None, a[1] - b[1])
            return None
        return None

    # ---------- 条件细化 ----------
    def refine(self, env, e, truth):
        if env is None:
            return None
        if isinstance(e, Bool):
            return env if e.value == truth else None
        if isinstance(e, Un) and e.op == "!":
            return self.refine(env, e.e, not truth)
        if isinstance(e, Bin) and e.op == "&&":
            if truth:
                env = self.refine(env, e.l, True)
                return self.refine(env, e.r, True)
            return env
        if isinstance(e, Bin) and e.op == "||":
            if not truth:
                env = self.refine(env, e.l, False)
                return self.refine(env, e.r, False)
            return env
        if isinstance(e, Var):
            if e.name in env.bools:
                env = env.clone()
                env.bools[e.name] = truth
                return env
            return env
        if isinstance(e, Bin) and e.op in ("<", "<=", ">", ">=", "==", "!="):
            op = e.op
            if not truth:
                op = {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}[op]
            l = self.lin(env, e.l)
            r = self.lin(env, e.r)
            if l is None or r is None:
                return env
            v1 = l[0] if l[0] is not None else ZERO
            k1 = l[1]
            v2 = r[0] if r[0] is not None else ZERO
            k2 = r[1]
            if op == ">":
                v1, v2, k1, k2 = v2, v1, k2, k1
                op = "<"
            elif op == ">=":
                v1, v2, k1, k2 = v2, v1, k2, k1
                op = "<="
            env = env.clone()
            z = env.z
            if op == "<":
                z.le(v1, v2, k2 - k1 - 1)
            elif op == "<=":
                z.le(v1, v2, k2 - k1)
            elif op == "==":
                z.le(v1, v2, k2 - k1)
                z.le(v2, v1, k1 - k2)
            elif op == "!=":
                return env
            z.close()
            if not z.consistent():
                return None
            return env
        return env

    # ---------- 断言 / 后置条件 ----------
    def must_be_true(self, env, expr, msg):
        v = self.eval(env, expr)
        if v is None:
            return
        if not (v[0] == "b" and v[1] is True):
            self.err(expr, msg)

    def check_ensures(self, env, ret_expr, val):
        fn = self.fn
        if not fn.ensures:
            return
        env2 = env.clone()
        env2.z.add_var("result", MIN32, MAX32)
        env2.types["result"] = "i32"
        if val is not None and val[0] == "i":
            lin = self.lin(env, ret_expr) if ret_expr is not None else None
            if lin is not None:
                v = lin[0] if lin[0] is not None else ZERO
                k = lin[1]
                env2.z.le("result", v, k)
                env2.z.le(v, "result", -k)
            else:
                env2.z.le("result", ZERO, val[2])
                env2.z.le(ZERO, "result", -val[1])
            env2.z.close()
        for ens in fn.ensures:
            for c in self.conjuncts(ens):
                if ret_expr is not None and isinstance(c, Bin) and c.op == "==" and self.eq_result(c, ret_expr):
                    continue
                self.must_be_true(env2, c, "postcondition may not hold")
        env2.drop("result")

    def eq_result(self, c, ret_expr):
        if isinstance(c.l, Var) and c.l.name == "result":
            return self.ast_eq(c.r, ret_expr)
        if isinstance(c.r, Var) and c.r.name == "result":
            return self.ast_eq(c.l, ret_expr)
        return False

    def ast_eq(self, a, b):
        if type(a) is not type(b):
            return False
        if isinstance(a, Int):
            return a.value == b.value
        if isinstance(a, Bool):
            return a.value == b.value
        if isinstance(a, Var):
            return a.name == b.name
        if isinstance(a, Un):
            return a.op == b.op and self.ast_eq(a.e, b.e)
        if isinstance(a, Bin):
            return a.op == b.op and self.ast_eq(a.l, b.l) and self.ast_eq(a.r, b.r)
        if isinstance(a, Call):
            return a.name == b.name and len(a.args) == len(b.args) and all(
                self.ast_eq(x, y) for x, y in zip(a.args, b.args))
        if isinstance(a, Index):
            return self.ast_eq(a.base, b.base) and self.ast_eq(a.idx, b.idx)
        if isinstance(a, ArrayLit):
            return len(a.elems) == len(b.elems) and all(
                self.ast_eq(x, y) for x, y in zip(a.elems, b.elems))
        return False

    def conjuncts(self, e):
        if isinstance(e, Bin) and e.op == "&&":
            return self.conjuncts(e.l) + self.conjuncts(e.r)
        return [e]

    # ---------- 函数调用 ----------
    def eval_call(self, env, e):
        if e.name == "print":
            if len(e.args) != 1:
                self.err(e, "`print` takes one argument")
                return None
            self.eval(env, e.args[0])
            return None
        fn = self.fns.get(e.name)
        if fn is None:
            self.err(e, f"undefined function `{e.name}`")
            return None
        if len(e.args) != len(fn.params):
            self.err(e, f"`{e.name}` expects {len(fn.params)} argument(s), got {len(e.args)}")
            return None
        args = []
        for a in e.args:
            v = self.eval(env, a)
            if v is None:
                return None
            args.append(v)
        arg_env = Env()
        for p, v in zip(fn.params, args):
            if p.ty == "i32":
                if v[0] != "i":
                    self.err(e, f"argument `{p.name}` of `{e.name}` must be i32")
                    return None
                arg_env.z.add_var(p.name, v[1], v[2])
                arg_env.types[p.name] = "i32"
            elif p.ty == "bool":
                if v[0] != "b":
                    self.err(e, f"argument `{p.name}` of `{e.name}` must be bool")
                    return None
                arg_env.bools[p.name] = v[1]
                arg_env.types[p.name] = "bool"
            else:
                if v[0] != "a" or len(v[1]) != p.ty[2]:
                    self.err(e, f"argument `{p.name}` of `{e.name}` must be {_ty_name(p.ty)}")
                    return None
                arg_env.arrs[p.name] = (list(v[1]), "i32")
                arg_env.types[p.name] = p.ty
        for req in fn.requires:
            rv = self.eval(arg_env, req)
            if rv is not None and not (rv[0] == "b" and rv[1] is True):
                self.err(e, f"cannot prove `requires` of `{e.name}` at this call")
        if fn.ret is None:
            return None
        if fn.ret == "bool":
            return ("b", None)
        return self.infer_result(fn, arg_env)

    def infer_result(self, fn, arg_env):
        lo, hi = MIN32, MAX32
        saved = len(self.errors)
        for ens in fn.ensures:
            for c in self.conjuncts(ens):
                if not (isinstance(c, Bin) and c.op in (">=", ">", "<=", "<", "==")):
                    continue
                if isinstance(c.l, Var) and c.l.name == "result":
                    v = self.eval(arg_env, c.r)
                    op = c.op
                elif isinstance(c.r, Var) and c.r.name == "result":
                    v = self.eval(arg_env, c.l)
                    op = {">=": "<=", "<=": ">=", ">": "<", "<": ">", "==": "=="}[c.op]
                else:
                    continue
                if v is None or v[0] != "i":
                    continue
                if op == ">=":
                    lo = max(lo, v[1])
                elif op == ">":
                    lo = max(lo, v[1] + 1)
                elif op == "<=":
                    hi = min(hi, v[2])
                elif op == "<":
                    hi = min(hi, v[2] - 1)
                elif op == "==":
                    lo = max(lo, v[1])
                    hi = min(hi, v[2])
        del self.errors[saved:]
        if lo > hi:
            return ("i", MIN32, MAX32)
        return ("i", lo, hi)

    # ---------- 合并 ----------
    def join(self, a, b):
        if a is None:
            return b
        if b is None:
            return a
        out = a.clone()
        allv = a.z.vars | b.z.vars
        z = Zone()
        z.vars = set(allv)
        z.d = {}
        for i in allv:
            for j in allv:
                z.d[(i, j)] = max(a.z.get(i, j), b.z.get(i, j))
        out.z = z
        for k in set(a.bools) | set(b.bools):
            av = a.bools.get(k)
            bv = b.bools.get(k)
            out.bools[k] = av if av == bv else None
        for k in a.arrs:
            if k in b.arrs:
                ea, et = a.arrs[k]
                eb, _ = b.arrs[k]
                out.arrs[k] = ([(min(x[0], y[0]), max(x[1], y[1])) for x, y in zip(ea, eb)], et)
        return out

    def check_bounds(self, node, idx, length):
        if idx[1] < 0 or idx[2] >= length:
            self.err(node, f"index may be out of bounds (index in [{idx[1]}, {idx[2]}], length {length})")
