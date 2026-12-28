"""Shared TeX plumbing for the SoCal formalism tools.

socal-design.tex is a skeleton: prose, section structure, and one line

    \\input{main-fragments/<dir>/<name>}%

per factored unit (a grammar display, a rule display, a definition, a
lemma/theorem/corollary, a proof, or a prose unit the paper also imports).
The fragments under main-fragments/ are the authoritative source of those
units.

Every tool that reasons about the formalism as ONE text -- describes-check,
arity-check, the paper-fragment generator's equivalence check -- reads it
through `assemble()`, which expands those input lines back in place. The
expansion is exact: an input line is replaced by the fragment's bytes, and a
fragment always ends in a newline, so the assembled text is the document as
it read before it was factored.

Also here, the one LaTeX reader the checks share: `strip_comments`
(byte-for-byte comment masking) and `scan_environments` (one shared begin/end
stack).
"""
from __future__ import annotations

import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
FORMALISM = os.path.dirname(HERE)
DOC = os.path.join(FORMALISM, "socal-design.tex")
MAIN_FRAGMENTS = os.path.join(FORMALISM, "main-fragments")

# A fragment input line: the whole line, nothing else on it but the
# trailing `%` that suppresses the line-end space (the fragment's own last
# newline supplies the one the original text had).
INPUT_LINE_RE = re.compile(rb"^\\input\{(main-fragments/[A-Za-z0-9_./-]+)\}%[ \t]*$")

ENV_TOKEN_RE = re.compile(rb"\\(begin|end)\{([A-Za-z*]+)\}")


class TexError(Exception):
    """A structural problem the tools refuse to guess past."""


def strip_comments(buf: bytes) -> bytes:
    """Blank unescaped TeX comments to end-of-line, byte-for-byte: the
    returned buffer is exactly len(buf) long, so every offset found by
    scanning it is a valid offset into the original, unmasked bytes.
    A '%' begins a comment unless it is preceded by an odd number of
    consecutive backslashes."""
    out = bytearray(buf)
    n = len(buf)
    i = 0
    backslash_run = 0
    while i < n:
        c = buf[i]
        if c == 0x5C:
            backslash_run += 1
            i += 1
            continue
        if c == 0x25 and backslash_run % 2 == 0:
            k = i
            while k < n and buf[k] != 0x0A:
                out[k] = 0x20
                k += 1
            i = k
            backslash_run = 0
            continue
        backslash_run = 0
        i += 1
    return bytes(out)


def scan_environments(masked: bytes, where: str):
    """Every \\begin{X}...\\end{X} span, tracked on one shared stack."""
    stack, spans = [], []
    for m in ENV_TOKEN_RE.finditer(masked):
        kind, name = m.group(1), m.group(2).decode("ascii")
        if kind == b"begin":
            stack.append((name, m.start()))
        else:
            if not stack:
                raise TexError("%s: \\end{%s} at byte %d has no open environment"
                               % (where, name, m.start()))
            top_name, top_start = stack[-1]
            if top_name != name:
                raise TexError("%s: \\end{%s} at byte %d does not match open "
                               "\\begin{%s} at byte %d"
                               % (where, name, m.start(), top_name, top_start))
            stack.pop()
            spans.append({"name": name, "start": top_start, "end": m.end(),
                          "depth": len(stack)})
    if stack:
        name, start = stack[-1]
        raise TexError("%s: \\begin{%s} at byte %d is never closed" % (where, name, start))
    return spans


def fragment_inputs(doc_bytes: bytes):
    """The main-fragment paths the document inputs, in order."""
    return [m.group(1).decode() for m in
            (INPUT_LINE_RE.match(l) for l in doc_bytes.split(b"\n")) if m]


def assemble(doc_path: str = DOC, with_map: bool = False):
    """Expand every fragment input line in place.

    Returns the assembled bytes, or (bytes, line_map) where line_map[i] is
    (file, line_number) for assembled line i+1, so a tool can report a
    finding at the file the author actually edits. Fragments do not nest.
    """
    base = os.path.dirname(os.path.abspath(doc_path))
    out, lmap = [], []
    lines = open(doc_path, "rb").read().split(b"\n")
    rel_doc = os.path.relpath(doc_path, base)
    for n, line in enumerate(lines, 1):
        m = INPUT_LINE_RE.match(line)
        if not m:
            out.append(line)
            lmap.append((rel_doc, n))
            continue
        rel = m.group(1).decode() + ".tex"
        path = os.path.join(base, rel)
        if not os.path.isfile(path):
            raise TexError("%s:%d inputs %s, which does not exist" % (rel_doc, n, rel))
        body = open(path, "rb").read()
        if not body.endswith(b"\n"):
            raise TexError("%s does not end in a newline; the assembly would "
                           "join its last line to the next" % rel)
        if any(INPUT_LINE_RE.match(l) for l in body.split(b"\n")):
            raise TexError("%s inputs another fragment; fragments do not nest" % rel)
        flines = body[:-1].split(b"\n")
        out.extend(flines)
        lmap.extend((rel, k) for k in range(1, len(flines) + 1))
    text = b"\n".join(out)
    return (text, lmap) if with_map else text
