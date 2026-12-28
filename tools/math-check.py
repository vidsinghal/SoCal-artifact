#!/usr/bin/env python3
"""Inline-math integrity check over main-fragments/ and socal-design.tex.

A shell that expands `$D`, `$W` or `$D_2` inside an unquoted heredoc or
`echo` deletes the math's opening dollar and its first symbol, leaving an
odd number of `$` in the paragraph (`derivation $` for `derivation $D$`).
TeX then reads the rest of the paragraph in math mode, or reports a
missing `$` far from the damage. This check fails on:

- a paragraph (text between blank lines, comments removed) with an odd
  number of unescaped `$`;
- empty inline math, `$$` used as `$ $` with nothing between, or `$ $`;
- prose inside inline math (two plain words in a row outside `\\text`-like
  arguments), the sign of damage that paired up: `Let $ be a derivation and
  (D)$` has an even count but reads prose as math.

Display math `\\[...\\]` and `$$...$$` are not used in the document; a `$$`
is reported as empty inline math.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def strip_comments(line: str) -> str:
    out = []
    i = 0
    while i < len(line):
        c = line[i]
        if c == '\\' and i + 1 < len(line):
            out.append(line[i:i + 2])
            i += 2
            continue
        if c == '%':
            break
        out.append(c)
        i += 1
    return ''.join(out)


def dollars(text: str) -> list[int]:
    """Offsets of unescaped `$` in `text`."""
    pos = []
    i = 0
    while i < len(text):
        if text[i] == '\\':
            i += 2
            continue
        if text[i] == '$':
            pos.append(i)
        i += 1
    return pos


TEXTLIKE = re.compile(r'\\(?:text\w*|mathrm|mathit|mbox|operatorname|ng\w*|label|ref|eqref|cite)\s*\{[^{}]*\}')


def prose_in_math(m: str) -> bool:
    m = TEXTLIKE.sub(' ', m)
    m = re.sub(r'\\[A-Za-z]+', ' ', m)
    return re.search(r'(?<![A-Za-z_^])[a-z]{3,}\s+[a-z]{3,}(?![A-Za-z])', m) is not None


def drop_text_groups(t: str) -> str:
    """Blank out brace-balanced `\\text{...}` groups, whose own `$...$` is
    math nested in text nested in math, so it does not confuse the pairing."""
    out, i = [], 0
    for m in re.finditer(r'\\text\w*\s*\{', t):
        if m.start() < i:
            continue
        depth, j = 1, m.end()
        while j < len(t) and depth:
            if t[j] == '\\':
                j += 2
                continue
            depth += {'{': 1, '}': -1}.get(t[j], 0)
            j += 1
        out.append(t[i:m.start()])
        out.append(re.sub(r'[^\n]', ' ', t[m.start():j]))
        i = j
    out.append(t[i:])
    return ''.join(out)


def check_text(name: str, text: str) -> list[str]:
    errs = []
    lines = [strip_comments(l) for l in text.split('\n')]
    para, start = [], 1
    for n, l in enumerate(lines + [''], 1):
        if l.strip() == '':
            if para:
                orig = '\n'.join(para)
                body = drop_text_groups(orig)
                ds = dollars(body)
                if len(ds) % 2:
                    errs.append(f'{name}:{start}: odd number of $ in paragraph ({len(ds)})')
                for a, b in zip(ds[0::2], ds[1::2]):
                    if prose_in_math(body[a + 1:b]):
                        ln = start + body[:a].count('\n')
                        errs.append(f'{name}:{ln}: prose inside inline math: ${body[a + 1:b][:60]}$')
                    if orig[a + 1:b].strip() == '':
                        ln = start + body[:a].count('\n')
                        errs.append(f'{name}:{ln}: empty inline math')
            para, start = [], n + 1
        else:
            if not para:
                start = n
            para.append(l)
    return errs


def self_test() -> None:
    good = 'Let $D$ be a derivation and $W(D)$ its word.\n\nAnd \\$5.\n'
    bad1 = 'Let $ be a derivation and (D)$ its word.\n'
    bad3 = 'Let $ be a derivation.\n'
    assert check_text('bad3', bad3), 'odd $ not caught'
    bad2 = 'Let $ $ be empty.\n'
    assert check_text('good', good) == [], check_text('good', good)
    assert check_text('bad1', bad1), 'odd $ not caught'
    assert check_text('bad2', bad2), 'empty math not caught'
    assert check_text('c', 'a 50% $x$ % $\n') == []
    assert check_text('sc', 'rule $\\textsc{T-Var}$ here\n') == []
    assert check_text('adj', 'both $a$ $b$ here\n') == []
    assert check_text('nest', '$f = 1 + (\\text{the count of $x$ over $y$ here})$\n') == []
    print('math-check self-test: ok')


def main() -> int:
    if '--self-test' in sys.argv:
        self_test()
        return 0
    files = sorted((ROOT / 'main-fragments').rglob('*.tex')) + [ROOT / 'socal-design.tex']
    errs = []
    for f in files:
        errs += check_text(str(f.relative_to(ROOT)), f.read_text())
    for e in errs:
        print(e)
    print(f'math-check: {len(files)} files, {len(errs)} problem(s)')
    return 1 if errs else 0


if __name__ == '__main__':
    sys.exit(main())
