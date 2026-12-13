#!/usr/bin/env python3
"""Read the logs of audit/Audit.lean and audit/AuditCtl.lean and decide the axiom audit.

    python3 -I scripts/check_audit.py AUDIT_LOG CONTROL_LOG

Release (tag `lex`): one line for every module of Lex/ and no other; axiom_declarations=0, sorryAx_dependents=0,
nonallowlisted=0; the axioms used are among propext, Classical.choice and Quot.sound; the per-module counts add up
to the total; and Lean reported no error.
Control (tag `control`): the planted `sorry` and axiom are flagged: declarations=3, axiom_declarations=1,
sorryAx_dependents=1, nonallowlisted=3, and Lean warned that a declaration uses `sorry`.
The audit procedure (between the BEGIN and END lines) is the same text in both files.
Exits 0 only if all of this holds. Prints the counts.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(path):
    d = {}
    text = open(path, encoding="utf-8", errors="replace").read()
    for line in text.split("\n"):
        m = re.search(r"LEXAUDIT (\S+) (.*)$", line.rstrip())
        if not m:
            continue
        tag, rest = m.groups()
        t = d.setdefault(tag, {"count": {}, "items": []})
        c = re.fullmatch(r"([a-zA-Z_]+)=(\d+)", rest)
        if c:
            t["count"][c.group(1)] = int(c.group(2))
        else:
            t["items"].append(rest)
    errors = len(re.findall(r":\d+:\d+: error", text))
    return d, errors, text


def procedure(path):
    t = open(path, encoding="utf-8").read()
    m = re.search(r"^-- BEGIN AUDIT PROCEDURE.*?^-- END AUDIT PROCEDURE$", t, re.S | re.M)
    return m.group(0) if m else None


def main():
    (rel, rerr, _), (ctl, cerr, ctext) = read(sys.argv[1]), read(sys.argv[2])
    ok = True

    def need(cond, what):
        nonlocal ok
        ok &= bool(cond)
        print("%s: %s" % (what, "PASS" if cond else "FAIL"))

    pa, pc = procedure(os.path.join(ROOT, "audit", "Audit.lean")), procedure(os.path.join(ROOT, "audit", "AuditCtl.lean"))
    need(pa is not None and pa == pc, "the audit procedure is the same text in audit/Audit.lean and audit/AuditCtl.lean")
    lex = os.path.join(ROOT, "Lex")
    mods = sorted("Lex." + os.path.relpath(os.path.join(dp, f), lex)[:-5].replace(os.sep, ".")
                  for dp, _, fs in os.walk(lex) for f in fs if f.endswith(".lean"))
    t = rel.get("lex")
    need(t is not None and rerr == 0, "release: audit output present, no Lean error")
    if t is not None:
        c = t["count"]
        per = {}
        for i in t["items"]:
            m = re.fullmatch(r"MODULE (\S+) declarations=(\d+) theorems=(\d+)", i)
            if m:
                per[m.group(1)] = (int(m.group(2)), int(m.group(3)))
        need(sorted(per) == mods and c.get("modules") == len(mods),
             "release: every module of Lex/ audited, and no other (%d)" % len(per))
        need(sum(v[0] for v in per.values()) == c.get("declarations"),
             "release: the modules' declarations add up to the total (%s)" % c.get("declarations"))
        need(sum(v[1] for v in per.values()) == c.get("theorems"),
             "release: the modules' theorems add up to the total (%s)" % c.get("theorems"))
        for k in ("axiom_declarations", "sorryAx_dependents", "nonallowlisted"):
            need(c.get(k) == 0, "release: %s = 0 (found %s)" % (k, c.get(k)))
        used = [i.split(" ", 1)[1] for i in t["items"] if i.startswith("USED ")]
        axs = set(used[0].split(",")) if used and used[0] else set()
        need(len(used) == 1 and axs <= ALLOWED,
             "release: axioms used: %s" % (", ".join(sorted(axs)) or "none"))
        bad = [i for i in t["items"] if i.startswith(("BAD ", "AXIOM "))]
        need(not bad, "release: no declaration named as bad (%d)" % len(bad))
        for i in bad[:20]:
            print("  " + i)
        print("release: %d modules, %s declarations, %s of them theorems" % (len(per), c.get("declarations"),
                                                                            c.get("theorems")))
    c = ctl.get("control", {"count": {}})["count"]
    need(c.get("declarations") == 3 and c.get("axiom_declarations") == 1 and c.get("sorryAx_dependents") == 1
         and c.get("nonallowlisted") == 3,
         "control: the planted sorry and axiom are flagged (declarations=%s, axiom_declarations=%s, "
         "sorryAx_dependents=%s, nonallowlisted=%s)" % (c.get("declarations"), c.get("axiom_declarations"),
                                                         c.get("sorryAx_dependents"), c.get("nonallowlisted")))
    need(re.search(r"declaration uses .sorry.", ctext) is not None and cerr == 0,
         "control: Lean warns of the planted sorry, and reports no error")
    print("axiom audit: %s" % ("PASS" if ok else "FAIL"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
