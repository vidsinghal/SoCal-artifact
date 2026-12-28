#!/usr/bin/env python3
"""Source-level guard for the SoCal mechanization.

Fails if any Lean source of the development (mechanization/lean/SoCal/**, SoCal.lean,
SoCalCheck.lean) contains, outside comments and string literals, a token that
assumes a result or bypasses the kernel, or if a module under SoCal/ is not
imported by SoCal.lean (transitively), since the axiom check (SoCalCheck.lean)
only sees imported modules.

The kernel-level check is SoCalCheck.lean; this script complements it.
Usage: check-no-admits.py [--self-test]
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MECH = os.path.normpath(os.path.join(HERE, '..'))

FORBIDDEN = [
    'sorry', 'admit', 'stop', 'axiom', 'native_decide', 'ofReduceBool', 'ofNat_reduceBool',
    'skipKernelTC', 'implemented_by', 'extern', 'unsafe', 'debug.byAsSorry',
]
TOKEN_RE = re.compile(r'(?<![\w.\'])(%s)(?![\w\'])' % '|'.join(re.escape(t) for t in FORBIDDEN))


# A character literal: `'a'`, `'"'`, `'\\n'`, `'\\x41'`, `'\\u0041'`. It is only a
# literal where the quote does not end an identifier (`h'` is a name).
CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW_RE = re.compile(r'r(#*)"')


def strip_comments_and_strings(src):
    """Blank out `-- ...`, nested `/- ... -/`, "...", raw strings `r#"..."#` and
    character literals, keeping line breaks. A `"` inside a character literal
    does not open a string."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        prev = src[i - 1] if i > 0 else ' '
        ident_before = prev.isalnum() or prev in "_'.!?"
        if depth == 0 and src[i] == "'" and not ident_before and CHAR_RE.match(src, i):
            j = CHAR_RE.match(src, i).end()
            out.append(' ' * (j - i)); i = j
        elif depth == 0 and src[i] == 'r' and not ident_before and RAW_RE.match(src, i):
            hashes = RAW_RE.match(src, i).group(1)
            close = '"' + hashes
            j = src.find(close, RAW_RE.match(src, i).end())
            j = n if j < 0 else j + len(close)
            out.append(''.join('\n' if c == '\n' else ' ' for c in src[i:j])); i = j
        elif depth == 0 and src.startswith('--', i):
            j = src.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif src.startswith('/-', i):
            depth += 1; out.append('  '); i += 2
        elif depth > 0 and src.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2
        elif depth > 0:
            out.append('\n' if src[i] == '\n' else ' '); i += 1
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            j = min(j, n - 1)
            out.append('"' + ''.join('\n' if c == '\n' else ' ' for c in src[i + 1:j]) + '"'); i = j + 1
        else:
            out.append(src[i]); i += 1
    return ''.join(out)


def violations(src):
    clean = strip_comments_and_strings(src)
    for ln, line in enumerate(clean.split('\n'), 1):
        for m in TOKEN_RE.finditer(line):
            yield ln, m.group(1)


def sources():
    files = [os.path.join(MECH, 'SoCal.lean'), os.path.join(MECH, 'SoCalCheck.lean')]
    for d, _, fs in os.walk(os.path.join(MECH, 'SoCal')):
        files += [os.path.join(d, f) for f in sorted(fs) if f.endswith('.lean')]
    return sorted(files)


IMPORT_RE = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)$')


def imported_closure(root=MECH):
    # the modules the build compiles and axiom-checks: SoCal's closure and
    # SoCalCheck's (which adds SoCal.Index, itself importing SoCal)
    seen, todo = set(), ['SoCal', 'SoCalCheck']
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = os.path.join(root, *mod.split('.')) + '.lean'
        if not os.path.exists(path):
            continue
        # imports are read after comments and strings are blanked, so that an
        # `import` inside a comment does not make a module look reachable
        header = strip_comments_and_strings(open(path).read())
        for line in header.split('\n'):
            m0 = IMPORT_RE.match(line)
            if not m0:
                continue
            for m in re.findall(r'(SoCal[\w.]*)', m0.group(1)):
                todo.append(m)
    return seen


def self_test():
    assert list(violations('theorem t : True := sorry')) == [(1, 'sorry')]
    assert list(violations('-- no sorry here\n/- nor /- nested admit -/ here -/ x')) == []
    assert list(violations('def s := "sorry"')) == []
    assert list(violations('axiom foo : False')) == [(1, 'axiom')]
    assert list(violations('#print axioms foo')) == []  # `axioms` is a different token
    assert list(violations('by native_decide')) == [(1, 'native_decide')]
    assert list(violations('theorem sorryFree : True := trivial')) == []
    # a `"` inside a character literal opens no string: the `sorry` after it is seen
    assert list(violations("def c : Char := '\"'\ntheorem t : False := sorry")) == [(2, 'sorry')]
    assert list(violations("def c := '\\''\ndef d := sorry")) == [(2, 'sorry')]
    # primes in names are not character literals
    assert list(violations("theorem h' : True := trivial\ntheorem g' : False := sorry")) == [(2, 'sorry')]
    # raw strings are blanked, and do not swallow what follows
    assert list(violations('def s := r"sorry \\" \ndef t := sorry')) == [(2, 'sorry')]
    assert list(violations('def s := r#"a "sorry" b"#\ndef t := admit')) == [(2, 'admit')]
    # `stop` is `repeat sorry`
    assert list(violations('theorem t : False := by\n  stop\n  trivial')) == [(2, 'stop')]
    assert list(violations('def stopAt := 1')) == []
    # line numbers survive multi-line strings
    assert list(violations('def s := "a\nb"\ndef t := sorry')) == [(3, 'sorry')]
    # the import closure: an `import` in a comment does not make a module reachable;
    # module-system import forms do
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, 'SoCal'))
        def w(rel, text):
            with open(os.path.join(d, rel), 'w') as fh:
                fh.write(text)
        w('SoCal.lean', 'import SoCal.A\n/- import SoCal.B -/\n-- import SoCal.C\n')
        w('SoCalCheck.lean', 'import SoCal\n')
        w('SoCal/A.lean', 'public import SoCal.D\nmeta import SoCal.E\n')
        for m in 'BCDE':
            w('SoCal/%s.lean' % m, '')
        got = imported_closure(d)
        assert {'SoCal.A', 'SoCal.D', 'SoCal.E'} <= got, got
        assert not ({'SoCal.B', 'SoCal.C'} & got), got
    print('check-no-admits self-test: ok')


def main():
    if '--self-test' in sys.argv:
        self_test()
        return 0
    bad = []
    for f in sources():
        for ln, tok in violations(open(f).read()):
            bad.append('%s:%d: forbidden `%s`' % (os.path.relpath(f, MECH), ln, tok))
    reach = imported_closure()
    for f in sources():
        rel = os.path.relpath(f, MECH)
        if rel.startswith('SoCal' + os.sep):
            mod = rel[:-len('.lean')].replace(os.sep, '.')
            if mod not in reach:
                bad.append('%s: module %s is not imported by SoCal.lean or SoCalCheck.lean' % (rel, mod))
    if bad:
        print('\n'.join(bad))
        print('check-no-admits: FAILED (%d)' % len(bad))
        return 1
    print('check-no-admits: %d files clean' % len(sources()))
    return 0


if __name__ == '__main__':
    sys.exit(main())
