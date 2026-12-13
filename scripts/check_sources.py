#!/usr/bin/env python3
"""Source checks of the Lean package "codex", before anything is built.

    python3 -I scripts/check_sources.py            the checks; exit status 0 only if all pass
    python3 -I scripts/check_sources.py --order    print the modules of Lex/ in dependency order, one line

Checks:
  1. Every module of Lex/ is scanned with its comments and docstrings removed (string literals are recognised, so
     that a `--` or `/-` inside one never opens a comment, and are kept and scanned): no `sorry`, `admit`, `axiom`,
     `native_decide`, `implemented_by`, `extern` or `unsafe` as a name component, and no `set_option debug.*`. Words
     in comments and docstrings are not code and are not counted.
  2. The scanner's controls: a planted `sorry` and a planted `axiom` are found; a file that names them only in a
     docstring and a comment, with `--` and `/-` inside a string, passes.
  3. The imports among Lex/'s modules form no cycle, and audit/Audit.lean imports every module of Lex/ (its
     subdirectories included: Lex/Bounded/X.lean is the module Lex.Bounded.X).
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "implemented_by", "extern", "unsafe"]
_IDCHAR = re.compile(r"[\w'!?]", re.UNICODE)
_CHARLIT = re.compile(r"'(?:\\(?:u\{[0-9A-Fa-f]+\}|x[0-9A-Fa-f]{2}|.)|[^\\'\n])'")
_TOKEN = re.compile(r"[\w'!?.«»]+", re.UNICODE)


def strip_comments(text):
    """Blank every comment (line, nested block, doc) of a Lean source, keeping newlines. String literals, raw
    strings, char literals and «names» are recognised, and kept (they are scanned)."""
    out = list(text)
    i, n = 0, len(text)

    def blank(a, b):
        for k in range(a, b):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        c = text[i]
        prev = text[i - 1] if i > 0 else ""
        if c == "-" and text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif c == "/" and text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth > 0:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif c == "r" and not _IDCHAR.match(prev) and re.match(r'r#*"', text[i:i + 64]):
            m = re.match(r'r(#*)"', text[i:])
            close = '"' + m.group(1)
            j = text.find(close, i + len(m.group(0)))
            i = n if j < 0 else j + len(close)
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
        elif c == "'" and not _IDCHAR.match(prev) and _CHARLIT.match(text, i):
            i = _CHARLIT.match(text, i).end()
        elif c == "«":
            j = text.find("»", i + 1)
            i = n if j < 0 else j + 1
        else:
            i += 1
    return "".join(out)


def scan(text):
    code = strip_comments(text)
    hits = []
    toks = [(m.start(), m.group(0)) for m in _TOKEN.finditer(code)]
    for k, (pos, tok) in enumerate(toks):
        comps = [p.strip("«»") for p in tok.split(".")]
        for w in FORBIDDEN:
            if w in comps:
                hits.append((code.count("\n", 0, pos) + 1, w))
        if tok == "set_option" and k + 1 < len(toks) and toks[k + 1][1].split(".")[0].strip("«»") == "debug":
            hits.append((code.count("\n", 0, pos) + 1, "set_option debug"))
    return hits


def modules():
    d = os.path.join(ROOT, "Lex")
    mods = {}
    for f in lean_files(d):
        code = strip_comments(open(os.path.join(d, f), encoding="utf-8").read())
        mods["Lex." + f[:-5].replace(os.sep, ".")] = [i for i in re.findall(r"^import\s+(\S+)", code, re.M)
                                                     if i.startswith("Lex.")]
    return mods


def lean_files(d):
    """The .lean files under d, subdirectories included (Lex/Bounded/), as paths relative to d, sorted."""
    out = []
    for dp, dns, fs in os.walk(d):
        dns.sort()
        out += [os.path.relpath(os.path.join(dp, f), d) for f in fs if f.endswith(".lean")]
    return sorted(out)


def order(mods):
    out, state = [], {}

    def visit(m, path):
        if state.get(m) == 2:
            return
        if state.get(m) == 1:
            raise SystemExit("import cycle: " + " -> ".join(path + [m]))
        state[m] = 1
        for d in mods[m]:
            if d not in mods:
                raise SystemExit("%s imports %s, which is not in Lex/" % (m, d))
            visit(d, path + [m])
        state[m] = 2
        out.append(m)

    for m in sorted(mods):
        visit(m, [])
    return out


def main():
    mods = modules()
    if sys.argv[1:] == ["--order"]:
        print(" ".join(order(mods)))
        return
    ok = True

    def need(cond, what):
        nonlocal ok
        ok &= bool(cond)
        print("%s: %s" % (what, "PASS" if cond else "FAIL"))

    nhits = 0
    for m in sorted(mods):
        path = os.path.join(ROOT, *m.split(".")) + ".lean"
        for ln, w in scan(open(path, encoding="utf-8").read()):
            nhits += 1
            print("  %s:%d: %s" % (os.path.relpath(path, ROOT), ln, w))
    need(nhits == 0, "scan of %d modules for %s and set_option debug (code only)" % (len(mods), ", ".join(FORBIDDEN)))
    planted = "theorem t : 1 = 2 := by sorry\naxiom a : False\n"
    clean = ('/-- names `sorry` and `axiom` -/\ntheorem t : 1 = 1 := rfl -- not sorry\n'
             'def s : String := "a -- /- string"\ndef q : Char := \'"\'\n')
    need({w for _, w in scan(planted)} == {"sorry", "axiom"} and not scan(clean),
         "scanner controls: the planted sorry and axiom are found, the clean control passes")
    try:
        n = len(order(mods))
        need(n == len(mods), "imports among the %d modules form no cycle" % n)
    except SystemExit as e:
        print(e)
        need(False, "imports form no cycle")
    audit = strip_comments(open(os.path.join(ROOT, "audit", "Audit.lean"), encoding="utf-8").read())
    imported = set(re.findall(r"^import\s+(Lex\.\S+)", audit, re.M))
    need(imported == set(mods), "audit/Audit.lean imports every module of Lex/ (%d)" % len(imported))
    print("source checks: %s" % ("PASS" if ok else "FAIL"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
