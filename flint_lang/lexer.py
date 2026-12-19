"""Flint 词法分析器。零依赖。"""

KEYWORDS = {
    "fn", "let", "mut", "if", "else", "while", "invariant", "return",
    "requires", "ensures", "assert", "true", "false", "i32", "bool",
}

TWO = {"->", "==", "!=", "<=", ">=", "&&", "||"}
SINGLE = set("+-*/%<>=!(){}[],;:")


class Token:
    __slots__ = ("kind", "value", "line", "col")

    def __init__(self, kind, value, line, col):
        self.kind = kind
        self.value = value
        self.line = line
        self.col = col

    def __repr__(self):
        return f"Token({self.kind!r}, {self.value!r}, {self.line}:{self.col})"


class LexError(Exception):
    def __init__(self, msg, line, col):
        super().__init__(f"{line}:{col}: {msg}")
        self.line = line
        self.col = col
        self.msg = msg


def tokenize(src):
    toks = []
    i = 0
    n = len(src)
    line = 1
    col = 1
    while i < n:
        c = src[i]
        if c == "\n":
            line += 1
            col = 1
            i += 1
            continue
        if c in " \t\r":
            i += 1
            col += 1
            continue
        if src.startswith("//", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src.startswith("/*", i):
            j = src.find("*/", i + 2)
            if j < 0:
                raise LexError("unterminated block comment", line, col)
            seg = src[i:j + 2]
            nl = seg.count("\n")
            if nl:
                line += nl
                col = len(seg) - seg.rfind("\n")
            else:
                col += len(seg)
            i = j + 2
            continue
        if c.isdigit():
            j = i
            while j < n and src[j].isdigit():
                j += 1
            toks.append(Token("int", int(src[i:j]), line, col))
            col += j - i
            i = j
            continue
        if c.isalpha() or c == "_":
            j = i
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            word = src[i:j]
            kind = word if word in KEYWORDS else "id"
            toks.append(Token(kind, word, line, col))
            col += j - i
            i = j
            continue
        two = src[i:i + 2]
        if two in TWO:
            toks.append(Token(two, two, line, col))
            i += 2
            col += 2
            continue
        if c in SINGLE:
            toks.append(Token(c, c, line, col))
            i += 1
            col += 1
            continue
        raise LexError(f"unexpected character {c!r}", line, col)
    toks.append(Token("eof", "", line, col))
    return toks
