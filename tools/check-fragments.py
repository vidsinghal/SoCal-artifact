#!/usr/bin/env python3
r"""Structural gate for the factored formalism (socal-design.tex + main-fragments/).

Fails when:
  * socal-design.tex inputs a main fragment that does not exist, or inputs one
    in any form other than a whole line `\input{main-fragments/...}%`
    (tools/socal_tex.assemble() only expands that form, so any other form
    would be invisible to every check that reads the assembled text);
  * a file under main-fragments/ is input zero times (orphaned: it would be
    edited and never rendered) or more than once;
  * a fragment inputs another fragment (fragments do not nest);
  * a fragment does not end in a newline;
  * a fragment is not self-contained: an environment or a \[...\] display
    opened in it is not closed in it, or the reverse.

Usage: python3 tools/check-fragments.py [--quiet]
"""
from __future__ import annotations

import collections
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import socal_tex as T  # noqa: E402

LOOSE_INPUT_RE = re.compile(rb"\\input\{main-fragments/")


def displays_balanced(masked: bytes) -> bool:
    depth = 0
    for m in re.finditer(rb"\\+[\[\]]", masked):
        if (len(m.group(0)) - 1) % 2 == 0:
            continue                          # \\[ is a row break, not a display
        depth += 1 if m.group(0).endswith(b"[") else -1
        if depth not in (0, 1):
            return False
    return depth == 0


def main(argv) -> int:
    quiet = "--quiet" in argv
    errs = []
    doc = open(T.DOC, "rb").read()
    lines = doc.split(b"\n")
    uses = collections.Counter()
    for n, line in enumerate(lines, 1):
        m = T.INPUT_LINE_RE.match(line)
        if m:
            uses[m.group(1).decode() + ".tex"] += 1
        elif LOOSE_INPUT_RE.search(T.strip_comments(line)):
            errs.append("socal-design.tex:%d: main fragment input not on a line of its own "
                        "in the form \\input{main-fragments/...}%%" % n)
    on_disk = {os.path.relpath(p, T.FORMALISM)
               for p in glob.glob(os.path.join(T.MAIN_FRAGMENTS, "**", "*.tex"), recursive=True)}
    for rel, c in sorted(uses.items()):
        if rel not in on_disk:
            errs.append("socal-design.tex inputs %s, which does not exist" % rel)
        elif c > 1:
            errs.append("%s is input %d times" % (rel, c))
    for rel in sorted(on_disk - set(uses)):
        errs.append("%s is never input by socal-design.tex (orphaned)" % rel)
    for rel in sorted(on_disk):
        body = open(os.path.join(T.FORMALISM, rel), "rb").read()
        if not body.endswith(b"\n"):
            errs.append("%s does not end in a newline" % rel)
        masked = T.strip_comments(body)
        if LOOSE_INPUT_RE.search(masked):
            errs.append("%s inputs another fragment; fragments do not nest" % rel)
        try:
            T.scan_environments(masked, rel)
        except T.TexError as e:
            errs.append("%s is not self-contained: %s" % (rel, e))
        if not displays_balanced(masked):
            errs.append("%s is not self-contained: unbalanced \\[ \\]" % rel)
    try:
        T.assemble(T.DOC)
    except T.TexError as e:
        errs.append(str(e))
    for e in errs:
        print("ERROR  " + e)
    if not quiet or errs:
        print("check-fragments: %d fragments, %d inputs, %d error(s)"
              % (len(on_disk), sum(uses.values()), len(errs)))
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
