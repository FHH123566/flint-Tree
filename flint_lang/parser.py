"""Flint 语法分析器：递归下降，产出 AST（dataclass）。"""
from dataclasses import dataclass, field
from typing import Optional, List


# ---------- 表达式 ----------
@dataclass
class Int:
    value: int
    line: int
    col: int


@dataclass
class Bool:
    value: bool
    line: int
    col: int


@dataclass
class Var:
    name: str
    line: int
    col: int


@dataclass
class Un:
    op: str
    e: object
    line: int
    col: int


@dataclass
class Bin:
    op: str
    l: object
    r: object
    line: int
    col: int


@dataclass
class Call:
    name: str
    args: list
    line: int
    col: int


@dataclass
class Index:
    base: object
    idx: object
    line: int
    col: int


@dataclass
class ArrayLit:
    elems: list
    line: int
    col: int


# ---------- 语句 ----------
@dataclass
class Let:
    name: str
    ty: object
    e: object
    mutable: bool
    line: int
    col: int


@dataclass
class Assign:
    name: str
    e: object
    line: int
    col: int


@dataclass
class AssignIndex:
    base: str
    idx: object
    e: object
    line: int
    col: int


@dataclass
class If:
    cond: object
    then: object
    orelse: object
    line: int
    col: int


@dataclass
class While:
    cond: object
    invariants: list
    body: object
    line: int
    col: int


@dataclass
class Return:
    e: object
    line: int
    col: int


@dataclass
class Assert:
    cond: object
    line: int
    col: int


@dataclass
class ExprStmt:
    e: object
    line: int
    col: int


@dataclass
class Block:
    stmts: list
    tail: object
    line: int
    col: int


@dataclass
class Param:
    name: str
    ty: object
    line: int
    col: int


@dataclass
class Fn:
    name: str
    params: list
    ret: object
    requires: list
    ensures: list
    body: Block
    line: int
    col: int


@dataclass
class Program:
    fns: list
    line: int = 1
    col: int = 1


class ParseError(Exception):
    def __init__(self, msg, tok):
        super().__init__(f"{tok.line}:{tok.col}: {msg}")
        self.line = tok.line
        self.col = tok.col
        self.msg = msg


class Parser:
    def __init__(self, toks):
        self.toks = toks
        self.i = 0

    def peek(self, k=0):
        j = self.i + k
        if j >= len(self.toks):
            return self.toks[-1]
        return self.toks[j]

    def at(self, kind):
        return self.peek().kind == kind

    def eat(self, kind):
        t = self.peek()
        if t.kind != kind:
            raise ParseError(f"expected {kind!r}, got {t.kind!r} ({t.value!r})", t)
        self.i += 1
        return t

    def accept(self, kind):
        if self.at(kind):
            self.i += 1
            return True
        return False

    # ---------- program ----------
    def parse_program(self):
        fns = []
        while not self.at("eof"):
            if self.at("fn"):
                fns.append(self.parse_fn())
            else:
                t = self.peek()
                raise ParseError(f"expected `fn`, got {t.kind!r}", t)
        return Program(fns)

    def parse_type(self):
        t = self.peek()
        if t.kind == "i32":
            self.i += 1
            return "i32"
        if t.kind == "bool":
            self.i += 1
            return "bool"
        if t.kind == "[":
            self.i += 1
            elem = self.parse_type()
            self.eat(";")
            n = self.eat("int").value
            self.eat("]")
            return ("array", elem, n)
        raise ParseError(f"expected a type (i32 / bool / [i32; N]), got {t.kind!r}", t)

    def parse_fn(self):
        kw = self.eat("fn")
        name = self.eat("id").value
        self.eat("(")
        params = []
        if not self.at(")"):
            while True:
                pn = self.eat("id")
                self.eat(":")
                ty = self.parse_type()
                params.append(Param(pn.value, ty, pn.line, pn.col))
                if not self.accept(","):
                    break
        self.eat(")")
        ret = None
        if self.accept("->"):
            ret = self.parse_type()
        requires = []
        ensures = []
        while self.at("requires") or self.at("ensures"):
            kw2 = self.peek().kind
            self.i += 1
            self.eat("{")
            e = self.parse_expr()
            self.eat("}")
            if kw2 == "requires":
                requires.append(e)
            else:
                ensures.append(e)
        body = self.parse_block()
        return Fn(name, params, ret, requires, ensures, body, kw.line, kw.col)

    def parse_block(self):
        lb = self.eat("{")
        stmts = []
        tail = None
        while not self.at("}"):
            if self.at("eof"):
                raise ParseError("unexpected end of file, expected `}`", self.peek())
            if self.at("let"):
                stmts.append(self.parse_let())
                continue
            if self.at("if"):
                stmts.append(self.parse_if())
                continue
            if self.at("while"):
                stmts.append(self.parse_while())
                continue
            if self.at("return"):
                stmts.append(self.parse_return())
                continue
            if self.at("assert"):
                stmts.append(self.parse_assert())
                continue
            e = self.parse_expr()
            if self.at("="):
                eq = self.peek()
                self.i += 1
                rhs = self.parse_expr()
                self.eat(";")
                if isinstance(e, Var):
                    stmts.append(Assign(e.name, rhs, e.line, e.col))
                elif isinstance(e, Index) and isinstance(e.base, Var):
                    stmts.append(AssignIndex(e.base.name, e.idx, rhs, e.line, e.col))
                else:
                    raise ParseError("invalid assignment target", eq)
                continue
            if self.at(";"):
                self.i += 1
                stmts.append(ExprStmt(e, getattr(e, "line", lb.line), getattr(e, "col", lb.col)))
                continue
            if self.at("}"):
                tail = e
                break
            t = self.peek()
            raise ParseError(f"expected `;` or `}}`, got {t.kind!r}", t)
        self.eat("}")
        return Block(stmts, tail, lb.line, lb.col)

    def parse_let(self):
        kw = self.eat("let")
        mutable = self.accept("mut")
        nt = self.eat("id")
        ty = None
        if self.accept(":"):
            ty = self.parse_type()
        self.eat("=")
        e = self.parse_expr()
        self.eat(";")
        return Let(nt.value, ty, e, mutable, kw.line, kw.col)

    def parse_if(self):
        kw = self.eat("if")
        cond = self.parse_expr()
        then = self.parse_block()
        orelse = None
        if self.accept("else"):
            if self.at("if"):
                inner = self.parse_if()
                orelse = Block([inner], None, inner.line, inner.col)
            else:
                orelse = self.parse_block()
        return If(cond, then, orelse, kw.line, kw.col)

    def parse_while(self):
        kw = self.eat("while")
        cond = self.parse_expr()
        invs = []
        while self.at("invariant"):
            self.i += 1
            self.eat("{")
            invs.append(self.parse_expr())
            self.eat("}")
        body = self.parse_block()
        return While(cond, invs, body, kw.line, kw.col)

    def parse_return(self):
        kw = self.eat("return")
        e = None
        if not self.at(";"):
            e = self.parse_expr()
        self.eat(";")
        return Return(e, kw.line, kw.col)

    def parse_assert(self):
        kw = self.eat("assert")
        self.eat("(")
        e = self.parse_expr()
        self.eat(")")
        self.eat(";")
        return Assert(e, kw.line, kw.col)

    # ---------- expressions ----------
    def parse_expr(self):
        return self.parse_or()

    def parse_or(self):
        e = self.parse_and()
        while self.at("||"):
            t = self.peek()
            self.i += 1
            r = self.parse_and()
            e = Bin("||", e, r, t.line, t.col)
        return e

    def parse_and(self):
        e = self.parse_cmp()
        while self.at("&&"):
            t = self.peek()
            self.i += 1
            r = self.parse_cmp()
            e = Bin("&&", e, r, t.line, t.col)
        return e

    def parse_cmp(self):
        e = self.parse_add()
        if self.peek().kind in ("==", "!=", "<", "<=", ">", ">="):
            t = self.peek()
            self.i += 1
            r = self.parse_add()
            e = Bin(t.kind, e, r, t.line, t.col)
        return e

    def parse_add(self):
        e = self.parse_mul()
        while self.peek().kind in ("+", "-"):
            t = self.peek()
            self.i += 1
            r = self.parse_mul()
            e = Bin(t.kind, e, r, t.line, t.col)
        return e

    def parse_mul(self):
        e = self.parse_unary()
        while self.peek().kind in ("*", "/", "%"):
            t = self.peek()
            self.i += 1
            r = self.parse_unary()
            e = Bin(t.kind, e, r, t.line, t.col)
        return e

    def parse_unary(self):
        if self.peek().kind in ("-", "!"):
            t = self.peek()
            self.i += 1
            e = self.parse_unary()
            return Un(t.kind, e, t.line, t.col)
        return self.parse_postfix()

    def parse_postfix(self):
        e = self.parse_primary()
        while True:
            if self.at("["):
                t = self.peek()
                self.i += 1
                idx = self.parse_expr()
                self.eat("]")
                e = Index(e, idx, t.line, t.col)
                continue
            if self.at("(") and isinstance(e, Var):
                t = self.peek()
                self.i += 1
                args = []
                if not self.at(")"):
                    while True:
                        args.append(self.parse_expr())
                        if not self.accept(","):
                            break
                self.eat(")")
                e = Call(e.name, args, e.line, e.col)
                continue
            break
        return e

    def parse_primary(self):
        t = self.peek()
        if t.kind == "int":
            self.i += 1
            return Int(t.value, t.line, t.col)
        if t.kind == "true":
            self.i += 1
            return Bool(True, t.line, t.col)
        if t.kind == "false":
            self.i += 1
            return Bool(False, t.line, t.col)
        if t.kind == "id":
            self.i += 1
            return Var(t.value, t.line, t.col)
        if t.kind == "(":
            self.i += 1
            e = self.parse_expr()
            self.eat(")")
            return e
        if t.kind == "[":
            self.i += 1
            elems = []
            if not self.at("]"):
                while True:
                    elems.append(self.parse_expr())
                    if not self.accept(","):
                        break
            self.eat("]")
            return ArrayLit(elems, t.line, t.col)
        raise ParseError(f"unexpected token {t.kind!r} ({t.value!r})", t)
