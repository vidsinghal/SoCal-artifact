#!/usr/bin/env python3
"""Checks of the SoCal Rocq development (mechanization/rocq/).

Usage: rocq-check.py [--rocq-bin DIR] [--root DIR] COMMAND
       rocq-check.py [--root DIR] entry [--write]
       rocq-check.py [--rocq-bin DIR] --self-test

COMMAND is one of:

  toolchain    `rocq` and `rocqchk` are version 9.1.1, and the opam switch they
               belong to holds exactly the packages rocq-socal.opam pins.
  sources      The source guard and the module inventory, before compilation:
               - no token that assumes a result or bypasses the kernel
                 (`Admitted`, `admit`, `Axiom`, `Parameter`, `Hypothesis`,
                 `Variable`, `vm_compute`, casts, unset checking flags, axiom-
                 bearing standard-library modules, ...) outside comments and
                 strings, in any .v file;
               - _RocqProject holds only -Q/-R mappings and .v files (no flag
                 such as -type-in-type);
               - every .v file is listed in _RocqProject and every listed
                 file exists;
               - every listed module other than the entry point
                 Check/Assumptions.v is reached from SoCal/All.v, transitively
                 (`rocq dep`), and the entry point requires SoCal.All;
               - Check/Assumptions.v is exactly what `entry --write` generates
                 from SoCal/Index.v (as `entry` checks), and the index uses only
                 the supported `Check` forms;
               - the coverage table of CORRESPONDENCE.md has one row for
                 every unit of main-fragments/ (proofs aside), and the
                 document labels of its implemented and partial rows are
                 exactly the labels SoCal/Index.v's section comments name.
  assumptions  After compilation: `Print Assumptions` for every global
               declaration of every module (read from the `.glob` file the
               compiler writes for it, whose digest must match the current
               source), and for every
               declaration of the entry point Check/Assumptions.v. Each report
               must be "Closed under the global context": the allowance of
               additional axioms is empty.
  entry        Read-only: fail if Check/Assumptions.v differs from what
               SoCal/Index.v gives. With --write, regenerate it: the file's
               preamble (header comment and imports, up to the generation
               marker line) is kept, and below it comes one
               `Print Assumptions name.` per declaration the index checks with
               `Check name.` or `Check @name.`, in order of first occurrence.
               `Check (term).` is a term query and gets no line; any other
               `Check` form, or another query command, is an error. Needs no
               Rocq installation.
  kernel       After compilation: `rocqchk -o` re-checks every module and
               everything it depends on (std++, the standard library), and
               its context summary must show predicative Set, no rewrite
               rules, no axioms, nothing relying on type-in-type or unsafe
               (co)fixpoints, and no assumed positivity.

--self-test exercises the parsers and, with a Rocq installation, runs the
inventory, assumption and kernel checks on small temporary projects that must
fail (an axiom, an admitted proof, an orphaned module, an unlisted file).

DIR for --rocq-bin is the directory holding `rocq` and `rocqchk`; default:
the one on PATH. --root is the development's directory (default: the parent
of this script's directory).
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..'))
REPO = os.path.normpath(os.path.join(ROOT, '..', '..'))
PINS = 'rocq-socal.opam'
ROCQ_VERSION = '9.1.1'
ENTRY = 'Check/Assumptions.v'
AGGREGATE = 'SoCal/All.v'
INDEX = 'SoCal/Index.v'
# The allowance of additional axioms: empty for this milestone.
ALLOWED_AXIOMS = []

# ---------------------------------------------------------------- source guard

FORBIDDEN_TOKENS = [
    # unproved results
    'Admitted', 'admit', 'give_up',
    # assumptions
    'Axiom', 'Axioms', 'Parameter', 'Parameters', 'Conjecture', 'Conjectures',
    'Hypothesis', 'Hypotheses', 'Variable', 'Variables',
    # obligations that can be left open or admitted
    'Program', 'Obligation', 'Obligations',
    # project type classes: an instance argument could carry an unproved
    # result past `Print Assumptions`; none is needed yet, and introducing one
    # is a decision for review (std++'s classes and our instances of them are
    # fine)
    'Class',
    # kernel extensions
    'Primitive', 'Symbol', 'Symbols', 'bypass_check',
    # evaluation and casts outside the standard conversion
    'vm_compute', 'native_compute', 'vm_cast_no_check', 'native_cast_no_check',
    'exact_no_check', 'change_no_check',
]
# Standard-library modules that declare axioms (classical logic, choice,
# extensionality, proof irrelevance, UIP, description).
FORBIDDEN_LIBRARIES = [
    'Classical', 'Classical_Prop', 'Classical_Pred_Type', 'ClassicalFacts',
    'ClassicalChoice', 'ClassicalDescription', 'ClassicalEpsilon',
    'ClassicalUniqueChoice', 'FunctionalExtensionality', 'ProofIrrelevance',
    'ProofIrrelevanceFacts', 'PropExtensionality', 'PropExtensionalityFacts',
    'Eqdep', 'JMeq', 'Epsilon', 'ChoiceFacts', 'IndefiniteDescription',
    'Description', 'SetoidChoice', 'Diaconescu', 'RelationalChoice',
    'ExtensionalityFacts', 'StrictProp',
]
FORBIDDEN_PHRASES = [
    (r'\bUnset\s+(?:Guard|Positivity|Universe)\s+Checking\b', 'unset checking'),
    (r'\bSet\s+Definitional\s+UIP\b', 'definitional UIP'),
    (r'\bTyping\s+Flags\b', 'typing flags'),
    (r'\bDeclare\s+(?:ML\s+)?Module\b', 'Declare Module'),
    (r'\bModule\s+Type\b', 'Module Type'),
    (r'\bRewrite\s+Rules?\b', 'rewrite rules'),
    (r'\bAdmit\s+Obligations\b', 'Admit Obligations'),
    (r'\bExtract\s+(?:Constant|Inductive|Inlined)\b', 'extraction override'),
    (r'<<?:', 'cast'),
]
TOKEN_RE = re.compile(r"(?<![\w.'])(%s)(?![\w'])" % '|'.join(map(re.escape, FORBIDDEN_TOKENS)))
LIBRARY_RE = re.compile(r"(?<![\w'])(%s)(?![\w'])" % '|'.join(map(re.escape, FORBIDDEN_LIBRARIES)))
PHRASE_RES = [(re.compile(p), what) for p, what in FORBIDDEN_PHRASES]


def strip_comments_and_strings(src):
    """Blank out nested `(* ... *)` comments and "..." strings (with `""` as an
    escaped quote), keeping line breaks. As in Rocq's lexer, a string inside
    a comment is lexed as a string, so `"*)"` there does not close it."""
    out, i, depth, n = [], 0, 0, len(src)

    def blank(s):
        return ''.join('\n' if c == '\n' else ' ' for c in s)

    while i < n:
        if src.startswith('(*', i):
            depth += 1; out.append('  '); i += 2
        elif depth > 0 and src.startswith('*)', i):
            depth -= 1; out.append('  '); i += 2
        elif src[i] == '"':
            j = i + 1
            while j < n:
                if src[j] == '"' and src.startswith('""', j):
                    j += 2
                elif src[j] == '"':
                    break
                else:
                    j += 1
            j = min(j + 1, n)
            out.append(blank(src[i:j]) if depth else '"' + blank(src[i + 1:j - 1]) + '"')
            i = j
        elif depth > 0:
            out.append('\n' if src[i] == '\n' else ' '); i += 1
        else:
            out.append(src[i]); i += 1
    return ''.join(out)


def violations(src):
    """(line, what) for every forbidden token, library or phrase."""
    clean = strip_comments_and_strings(src)
    found = []
    for rx in (TOKEN_RE, LIBRARY_RE):
        for m in rx.finditer(clean):
            found.append((clean.count('\n', 0, m.start()) + 1, m.group(1)))
    for rx, what in PHRASE_RES:
        for m in rx.finditer(clean):
            found.append((clean.count('\n', 0, m.start()) + 1, what))
    return sorted(found)


# ------------------------------------------------------------ project inventory

def read_project(root):
    """The (mappings, files) of _RocqProject; a line that is neither a -Q/-R
    mapping nor a .v file is an error (no flags reach the compiler)."""
    errors, maps, files = [], [], []
    path = os.path.join(root, '_RocqProject')
    if not os.path.exists(path):
        return maps, files, ['_RocqProject: missing']
    for ln, line in enumerate(open(path, encoding='utf-8').read().split('\n'), 1):
        s = line.strip()
        if not s or s.startswith('#'):
            continue
        parts = s.split()
        if parts[0] in ('-Q', '-R') and len(parts) == 3:
            maps.append((parts[1], parts[2]))
        elif len(parts) == 1 and s.endswith('.v'):
            files.append(os.path.normpath(s))
        else:
            errors.append('_RocqProject:%d: only -Q/-R mappings and .v files are allowed: %s' % (ln, s))
    return maps, files, errors


def disk_sources(root):
    found = []
    for d, dirs, fs in os.walk(root):
        dirs[:] = [x for x in dirs if x not in ('build', 'tools') and not x.startswith('.')]
        for f in fs:
            if f.endswith('.v'):
                found.append(os.path.relpath(os.path.join(d, f), root))
    return sorted(found)


def rocq_deps(root, rocq):
    """Direct dependencies between the project's files, read from `rocq dep`."""
    r = subprocess.run([rocq, 'dep', '-f', '_RocqProject'], cwd=root,
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError('rocq dep failed:\n' + r.stdout + r.stderr)
    deps = {}
    for line in r.stdout.split('\n'):
        if ':' not in line:
            continue
        targets, _, prereqs = line.partition(':')
        vo = [t for t in targets.split() if t.endswith('.vo')]
        if not vo:
            continue
        src = vo[0][:-3] + '.v'
        deps[src] = sorted(p[:-3] + '.v' for p in prereqs.split()
                           if p.endswith('.vo') and not os.path.isabs(p))
    return deps, r.stderr


def closure(deps, start):
    seen, todo = set(), [start]
    while todo:
        f = todo.pop()
        if f not in seen:
            seen.add(f)
            todo.extend(deps.get(f, []))
    return seen


# ------------------------------------------------- the index and the entry point
#
# Check/Assumptions.v is generated from SoCal/Index.v: its hand-written preamble
# (the header comment and the imports, up to and including ENTRY_MARKER), then one
# `Print Assumptions` line per declaration the index checks by name, in order of
# first occurrence. `entry --write` regenerates it; `entry` and `sources` fail
# when it differs from what the index gives.

# A Rocq identifier: a letter of any script (Greek included) or `_`, then
# letters, digits, `_`, `'`, and sub- or superscript digits; QUALID adds
# `.`-separated qualifiers.
IDENT = r"[^\W\d][\w'\u2070-\u209f]*"
QUALID = r"%s(?:\.%s)*" % (IDENT, IDENT)
NAME_RE = re.compile(r"@?(%s)" % QUALID)
ENTRY_MARKER = ('(* Generated from SoCal/Index.v by `tools/rocq-check.py entry --write`:'
                ' edit the index, not the lines below. *)')
# Query commands that would name a declaration without `Check`: refused in the
# index rather than silently given no report.
OTHER_QUERIES = ('About', 'Print', 'Locate', 'Search', 'SearchPattern', 'Compute', 'Eval', 'Fail', 'Type')


def sentences(src):
    """(line, sentence) for every sentence of a Rocq source, comments and strings
    blanked: a sentence ends at a `.` followed by whitespace or the end."""
    clean = strip_comments_and_strings(src)
    out, start = [], 0
    for m in re.finditer(r'\.(?=\s|$)', clean):
        text = clean[start:m.start()]
        if text.strip():
            lead = len(text) - len(text.lstrip())
            out.append((clean.count('\n', 0, start + lead) + 1, ' '.join(text.split())))
        start = m.end()
    if clean[start:].strip():
        out.append((clean.count('\n', 0, start) + 1, ' '.join(clean[start:].split())))
    return out


def index_names(src, where=INDEX):
    """The declarations an index checks by name, in order of first occurrence,
    and the errors: a `Check` that is neither `Check name.`, `Check @name.` nor a
    term query `Check (term).`, and any other query command."""
    names, seen, errors = [], set(), []
    for ln, sent in sentences(src):
        word, _, arg = sent.partition(' ')
        if word != 'Check' and 'Check' in sent.split(' ')[1:3]:
            errors.append('%s:%d: unsupported Check form `%s.`: write `Check name.` or `Check @name.` '
                          'with no prefix (attribute, `Local`, `Time`, `Redirect`)' % (where, ln, sent))
        elif word == 'Check':
            m = NAME_RE.fullmatch(arg)
            paren = re.fullmatch(r'\(\s*(@?%s)\s*\)' % QUALID, arg)
            if m:
                if m.group(1) not in seen:
                    seen.add(m.group(1)); names.append(m.group(1))
            elif paren:
                errors.append('%s:%d: `%s.` names a declaration in parentheses: write `Check %s.` so that '
                              'it gets a Print Assumptions line' % (where, ln, sent, paren.group(1)))
            elif not arg.startswith('('):
                errors.append('%s:%d: unsupported Check form `%s.`: use `Check name.`, `Check @name.`, '
                              'or `Check (term).` for a term query (which names no declaration)'
                              % (where, ln, sent))
        elif word in OTHER_QUERIES:
            errors.append('%s:%d: unsupported query `%s.`: the index lists declarations with '
                          '`Check name.` or `Check @name.`' % (where, ln, sent))
    return names, errors


def entry_names(src, where=ENTRY):
    """The declarations the entry point reports, in order, and the errors: a
    sentence other than a `Require` or `Print Assumptions name`."""
    names, errors = [], []
    for ln, sent in sentences(src):
        words = sent.split(' ')
        if words[:2] == ['Print', 'Assumptions'] and len(words) == 3 and NAME_RE.fullmatch(words[2]):
            names.append(NAME_RE.fullmatch(words[2]).group(1))
        elif not ('Require' in words[:3] and words[0] in ('From', 'Require')):
            errors.append('%s:%d: unexpected sentence `%s.`' % (where, ln, sent))
    return names, errors


def generate_entry(index_src, entry_src):
    """(text, errors): the entry point the index gives, keeping entry_src's
    preamble up to and including ENTRY_MARKER."""
    names, errors = index_names(index_src)
    if ENTRY_MARKER not in entry_src:
        return None, errors + ['%s: no generation marker line; add the line `%s` after the imports, '
                               'then run `python3 mechanization/rocq/tools/rocq-check.py entry --write`'
                               % (ENTRY, ENTRY_MARKER)]
    pre = entry_src[:entry_src.index(ENTRY_MARKER) + len(ENTRY_MARKER)] + '\n'
    return pre + ''.join('Print Assumptions %s.\n' % n for n in names), errors


def preamble_errors(entry_src):
    """The hand-written preamble (above ENTRY_MARKER) may hold only comments and
    `Require` sentences: no `Print Assumptions` and no other command."""
    if ENTRY_MARKER not in entry_src:
        return []
    pre = entry_src[:entry_src.index(ENTRY_MARKER)]
    names, errors = entry_names(pre)
    return errors + ['%s: `Print Assumptions %s.` above the generation marker: the index generates '
                     'these lines; remove it' % (ENTRY, n) for n in names]


def read_sources(root):
    """(index_src, entry_src, errors)."""
    try:
        return (open(os.path.join(root, INDEX), encoding='utf-8').read(),
                open(os.path.join(root, ENTRY), encoding='utf-8').read(), [])
    except OSError as e:
        return None, None, ['cannot read %s: %s' % (e.filename, e.strerror)]


def entry_drift(root):
    """Errors when Check/Assumptions.v is not exactly what SoCal/Index.v gives."""
    index_src, entry_src, errors = read_sources(root)
    if errors:
        return errors
    want, errors = generate_entry(index_src, entry_src)
    errors += preamble_errors(entry_src)
    if want is None or errors:
        return errors
    if want == entry_src:
        return []
    listed, _ = index_names(index_src)
    printed, errs = entry_names(entry_src)
    errors += errs
    errors += ['%s lists %s, which %s does not report' % (INDEX, n, ENTRY) for n in listed if n not in set(printed)]
    errors += ['%s reports %s, which %s does not list' % (ENTRY, n, INDEX) for n in printed if n not in set(listed)]
    if not errors:
        a, b = entry_src.split('\n'), want.split('\n')
        k = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), min(len(a), len(b)))
        errors.append('%s differs from what %s gives (order or formatting), first at line %d: '
                      'found %r, expected %r' % (ENTRY, INDEX, k + 1, a[k] if k < len(a) else '<end>',
                                                 b[k] if k < len(b) else '<end>'))
    return errors + ['regenerate it: python3 mechanization/rocq/tools/rocq-check.py entry --write']


def inventory(root, rocq):
    errors = []
    _, files, errs = read_project(root)
    errors += errs
    on_disk = disk_sources(root)
    for f in on_disk:
        if f not in files:
            errors.append('%s: not listed in _RocqProject (it would never be compiled)' % f)
    for f in files:
        if not os.path.exists(os.path.join(root, f)):
            errors.append('_RocqProject lists %s, which does not exist' % f)
    if AGGREGATE not in files:
        errors.append('_RocqProject does not list the aggregate %s' % AGGREGATE)
    if ENTRY not in files:
        errors.append('_RocqProject does not list the entry point %s' % ENTRY)
    if errors:
        return errors
    deps, warn = rocq_deps(root, rocq)
    if warn.strip():
        errors.append('rocq dep warned (an unresolved Require?):\n' + warn.strip())
    reached = closure(deps, AGGREGATE)
    for f in files:
        if f != ENTRY and f not in reached:
            errors.append('%s: not reached from %s (an unchecked module)' % (f, AGGREGATE))
    if AGGREGATE not in deps.get(ENTRY, []):
        errors.append('%s does not require SoCal.All' % ENTRY)
    if os.path.exists(os.path.join(root, INDEX)):
        errors += entry_drift(root)
    return errors


def sources(root, rocq, repo=None):
    errors = []
    for f in disk_sources(root):
        for ln, what in violations(open(os.path.join(root, f), encoding='utf-8').read()):
            errors.append('%s:%d: forbidden: %s' % (f, ln, what))
    errors += inventory(root, rocq)
    if repo is not None:
        errors += coverage(root, repo)
    return errors


# --------------------------------------------------------------------- coverage

UNIT_DIRS = ['grammar', 'definitions', 'rules/static', 'rules/dynamic', 'results', 'prose']
STATUSES = {'implemented', 'partial', 'outstanding', 'prose'}
LABEL_RE = re.compile(r'\\label\{([^}]*)\}')
UNIT_LABEL_PREFIXES = ('def:', 'gr:', 'rule:', 'lem:', 'thm:', 'cor:')
# A unit-level label named outside main-fragments/, listed in the table too.
EXTRA_UNITS = {'(socal-design.tex) base sorts': 'def:base-sorts'}


def source_units(repo):
    """(unit, label) for every unit of main-fragments/ but proofs: the label
    is the one the document attaches to the unit (the first \\label after its
    \\input in socal-design.tex, within two lines), else the unit's own first
    label, else '—'."""
    doc = open(os.path.join(repo, 'socal-design.tex'), encoding='utf-8').read().split('\n')
    after = {}
    for k, line in enumerate(doc):
        m = re.match(r'\\input\{main-fragments/([^}]*)\}', line.strip())
        if m:
            for nxt in doc[k + 1:k + 3]:
                lm = LABEL_RE.match(nxt.strip())
                if lm:
                    after[m.group(1)] = lm.group(1)
                    break
                if nxt.strip().startswith('\\input'):
                    break
    units = []
    for sub in UNIT_DIRS:
        d = os.path.join(repo, 'main-fragments', sub)
        for f in sorted(os.listdir(d)):
            if not f.endswith('.tex') or f.endswith('.proof.tex'):
                continue
            unit = sub + '/' + f[:-4]
            own = LABEL_RE.findall(open(os.path.join(d, f), encoding='utf-8').read())
            units.append((unit, after.get(unit) or (own[0] if own else '—')))
    return units


COV_BEGIN, COV_END = '<!-- coverage:begin -->', '<!-- coverage:end -->'


def coverage_table(text):
    """The rows (unit, label, status) between the coverage markers."""
    if COV_BEGIN not in text or COV_END not in text:
        raise RuntimeError('no coverage table markers')
    body = text[text.index(COV_BEGIN) + len(COV_BEGIN):text.index(COV_END)]
    rows = []
    for line in body.split('\n'):
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) < 3 or not cells[0].startswith('`'):
            continue
        rows.append((cells[0].strip('`'), cells[1].strip('`'), cells[2].strip('*')))
    return rows


def index_labels(index_text):
    """The document labels SoCal/Index.v's section comments name."""
    labels = set()
    for m in re.finditer(r'\(\*\*(.*?)\*\)', index_text, re.S):
        for lab in re.findall(r'\b([a-z]+:[a-z0-9-]+)', m.group(1)):
            if lab.startswith(UNIT_LABEL_PREFIXES):
                labels.add(lab)
    return labels


def coverage(root, repo):
    errors = []
    corr = os.path.join(root, 'CORRESPONDENCE.md')
    try:
        rows = coverage_table(open(corr, encoding='utf-8').read())
    except (OSError, RuntimeError) as e:
        return ['CORRESPONDENCE.md: %s' % e]
    want = dict(source_units(repo))
    want.update(EXTRA_UNITS)
    seen = {}
    for unit, label, status in rows:
        if unit in seen:
            errors.append('coverage: %s has two rows' % unit)
        seen[unit] = (label, status)
        if unit not in want:
            errors.append('coverage: %s is not a unit of main-fragments/' % unit)
        elif label != want[unit]:
            errors.append('coverage: %s has label %s, the document gives %s' % (unit, label, want[unit]))
        if status not in STATUSES:
            errors.append('coverage: %s has status %r, not one of %s' % (unit, status, sorted(STATUSES)))
    for unit in want:
        if unit not in seen:
            errors.append('coverage: unit %s has no row' % unit)
    claimed = {lab for lab, st in seen.values()
               if st in ('implemented', 'partial') and lab.startswith(UNIT_LABEL_PREFIXES)}
    indexed = index_labels(open(os.path.join(root, INDEX), encoding='utf-8').read())
    for lab in sorted(claimed - indexed):
        errors.append('coverage: %s is implemented or partial in the table but not in %s' % (lab, INDEX))
    for lab in sorted(indexed - claimed):
        errors.append('coverage: %s is in %s but not implemented or partial in the table' % (lab, INDEX))
    return errors


# ------------------------------------------------------------------ assumptions

# The kinds of `.glob` entries that are global declarations, and those that
# are not (section variables, binders, sections, modules, notations,
# libraries, and attributes of declarations already listed). Any other kind
# is an error, so that a new kind of declaration is not skipped silently.
GLOB_DECLS = {'def', 'prf', 'thm', 'ind', 'rec', 'constr', 'proj', 'inst', 'scheme', 'class',
              'meth', 'ex', 'ax', 'prfax', 'prim'}
GLOB_OTHER = {'var', 'binder', 'sec', 'mod', 'modtype', 'not', 'abbrev', 'lib',
              'coe', 'subclass', 'canonstruc'}
CLOSED = 'Closed under the global context'


def declarations(glob_text, source_text):
    """Fully qualified names of the global declarations recorded in a module's
    `.glob` file, which the compiler writes: a line `KIND START:END PATH NAME`
    per declaration, PATH being the module path inside the file (`<>` at top
    level). The glob's DIGEST must be the MD5 of the current source, so a
    stale build is an error."""
    import hashlib
    lines = glob_text.split('\n')
    if not lines or not lines[0].startswith('DIGEST '):
        raise RuntimeError('not a .glob file')
    if lines[0].split()[1] != hashlib.md5(source_text.encode()).hexdigest():
        raise RuntimeError('stale .glob: the source changed since it was compiled')
    if len(lines) < 2 or not lines[1].startswith('F'):
        raise RuntimeError('.glob file without a library line')
    lib = lines[1][1:].strip()
    names = []
    for line in lines[2:]:
        if not line or line.startswith('R'):
            continue
        parts = line.split()
        kind = parts[0]
        if kind in GLOB_OTHER:
            continue
        if kind not in GLOB_DECLS or len(parts) != 4:
            raise RuntimeError('unknown .glob entry: %s' % line)
        path, name = parts[2], parts[3]
        names.append('.'.join([lib] + ([] if path == '<>' else [path]) + [name]))
    return names


def run_rocq(root, rocq, maps, body, name):
    """Compile `body` as a scratch file under root/build, with the project's
    mappings; return (status, output)."""
    build = os.path.join(root, 'build', 'rocq-check')
    os.makedirs(build, exist_ok=True)
    path = os.path.join(build, name + '.v')
    with open(path, 'w') as fh:
        fh.write(body)
    args = [rocq, 'c']
    for d, lib in maps:
        args += ['-Q', d, lib]
    args += ['-o', os.path.join(build, name + '.vo'), path]
    r = subprocess.run(args, cwd=root, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def module_name(maps, f):
    for d, lib in maps:
        d = os.path.normpath(d)
        if f.startswith(d + os.sep):
            return lib + '.' + f[len(d) + 1:-2].replace(os.sep, '.')
    raise RuntimeError('%s is under no -Q/-R mapping' % f)


def assumption_reports(out):
    """Split `Print Assumptions` output into one report per command."""
    reports, cur = [], []
    for line in out.rstrip('\n').split('\n'):
        if line == CLOSED:
            if cur:
                reports.append('\n'.join(cur)); cur = []
            reports.append(CLOSED)
        elif line and not line.startswith(' ') and cur and not cur[-1].endswith(':'):
            reports.append('\n'.join(cur)); cur = [line]
        else:
            cur.append(line)
    if cur:
        reports.append('\n'.join(cur))
    return [r for r in reports if r.strip()]


def check_reports(names, out, what):
    errors = []
    reports = assumption_reports(out)
    bad = [r for r in reports if r != CLOSED and not allowed(r)]
    if len(reports) != len(names) or bad:
        errors.append('%s: %d declarations, %d reports, %d not closed:\n%s'
                      % (what, len(names), len(reports), len(bad), '\n'.join(bad) or out))
    return errors


def allowed(report):
    lines = [l.strip() for l in report.split('\n')[1:] if l.strip()]
    return report.split('\n')[0] == 'Axioms:' and lines and all(
        l.split(' :')[0] in ALLOWED_AXIOMS for l in lines)


def assumptions(root, rocq, verbose=True):
    maps, files, errors = read_project(root)
    if errors:
        return errors
    # the entry point
    status, out = run_rocq(root, rocq, maps, open(os.path.join(root, ENTRY), encoding='utf-8').read(), 'Entry')
    if status != 0:
        return ['%s does not compile:\n%s' % (ENTRY, out)]
    entry, errs = entry_names(open(os.path.join(root, ENTRY), encoding='utf-8').read())
    if errs:
        return errs
    errors += check_reports(entry, out, ENTRY)
    # every declaration of every module, read off the compiler's .glob files
    modules = [module_name(maps, f) for f in files if f != ENTRY]
    requires = ''.join('Require %s.\n' % m for m in modules)
    names = []
    for f in files:
        if f == ENTRY:
            continue
        g = os.path.join(root, f[:-2] + '.glob')
        if not os.path.exists(g):
            return errors + ['%s: no .glob file (not compiled?)' % f]
        try:
            names += declarations(open(g, encoding='utf-8').read(), open(os.path.join(root, f), encoding='utf-8').read())
        except RuntimeError as e:
            return errors + ['%s: %s' % (g, e)]
    for n in entry:
        if not any(x.endswith('.' + n) for x in names):
            errors.append('declaration %s of %s not found in the .glob files (reader fault?)' % (n, ENTRY))
    body = requires + ''.join('Print Assumptions %s.\n' % n for n in names)
    status, out = run_rocq(root, rocq, maps, body, 'Declarations')
    if status != 0:
        return errors + ['Print Assumptions failed:\n' + out]
    errors += check_reports(names, out, 'all declarations')
    if verbose and not errors:
        print('rocq-check assumptions: %d entry-point reports and %d declarations in %d modules, '
              'all closed under the global context (allowed axioms: %s)'
              % (len(entry), len(names), len(modules), ALLOWED_AXIOMS or 'none'))
    return errors


# ----------------------------------------------------------------------- kernel

EXPECTED_SUMMARY = {
    'Theory': None,  # checked separately: two lines
    'Axioms': '<none>',
    'Constants/Inductives relying on type-in-type': '<none>',
    'Constants/Inductives relying on unsafe (co)fixpoints': '<none>',
    'Inductives whose positivity is assumed': '<none>',
}


def summary_errors(out):
    """Check rocqchk's CONTEXT SUMMARY: every category present and empty (axioms
    within the allowance), Set predicative, rewrite rules not allowed."""
    if 'CONTEXT SUMMARY' not in out:
        return ['rocqchk printed no context summary']
    text = out[out.index('CONTEXT SUMMARY'):]
    items, cur = {}, None
    theories = []
    for line in text.split('\n')[2:]:
        if line.startswith('* '):
            key, _, val = line[2:].partition(':')
            cur = key.strip()
            if cur == 'Theory':
                theories.append(val.strip())
            else:
                items[cur] = [val.strip()] if val.strip() else []
        elif line.strip() and cur and cur != 'Theory':
            items[cur].append(line.strip())
    errors = []
    if sorted(theories) != ['Rewrite rules are not allowed', 'Set is predicative']:
        errors.append('rocqchk theory: %s' % theories)
    for key, want in EXPECTED_SUMMARY.items():
        if key == 'Theory':
            continue
        if key not in items:
            errors.append('rocqchk summary lacks "%s"' % key)
            continue
        got = items[key]
        if key == 'Axioms':
            got = [g for g in got if g != '<none>' and g.split(' :')[0] not in ALLOWED_AXIOMS]
            if got:
                errors.append('rocqchk: axioms: %s' % got)
        elif got != [want]:
            errors.append('rocqchk: %s: %s' % (key, got))
    for key in items:
        if key not in EXPECTED_SUMMARY:
            errors.append('rocqchk summary has an unknown category "%s": %s' % (key, items[key]))
    return errors


def kernel(root, rocqchk, verbose=True):
    maps, files, errors = read_project(root)
    if errors:
        return errors
    args = [rocqchk, '-silent', '-o']
    for d, lib in maps:
        args += ['-Q', d, lib]
    args += [module_name(maps, f) for f in files]
    r = subprocess.run(args, cwd=root, capture_output=True, text=True)
    out = r.stdout + r.stderr
    if r.returncode != 0:
        return ['rocqchk failed (status %d):\n%s' % (r.returncode, out)]
    errors = summary_errors(out)
    if verbose:
        print(out[out.index('CONTEXT SUMMARY'):].rstrip() if 'CONTEXT SUMMARY' in out else out)
        if not errors:
            print('rocq-check kernel: %d modules and their dependencies re-checked by rocqchk'
                  % len(files))
    return errors


# -------------------------------------------------------------------- toolchain

def toolchain(root, bindir):
    errors = []
    for tool, want in (('rocq', 'The Rocq Prover, version ' + ROCQ_VERSION),
                       ('rocqchk', 'The Rocq Proof Checker, version ' + ROCQ_VERSION)):
        r = subprocess.run([os.path.join(bindir, tool), '--version'], capture_output=True, text=True)
        first = (r.stdout.split('\n') or [''])[0].strip()
        if r.returncode != 0 or first != want:
            errors.append('%s --version: %r, expected %r' % (tool, first, want))
    pins = re.findall(r'"([\w-]+)"\s*\{\s*=\s*"([^"]+)"\s*\}', open(os.path.join(root, PINS)).read())
    if not pins:
        errors.append('%s pins nothing' % PINS)
    pkgdir = os.path.join(os.path.dirname(os.path.abspath(bindir)), '.opam-switch', 'packages')
    if not os.path.isdir(pkgdir):
        errors.append('%s is not the bin directory of an opam switch; cannot verify %s'
                      % (bindir, PINS))
        return errors
    installed = os.listdir(pkgdir)
    for pkg, ver in pins:
        have = [p[len(pkg) + 1:] for p in installed if p.startswith(pkg + '.')]
        if have != [ver]:
            errors.append('%s: installed %s, pinned %s' % (pkg, have or 'none', ver))
    if not errors:
        print('rocq-check toolchain: Rocq %s; %s' % (ROCQ_VERSION, ', '.join('%s %s' % p for p in pins)))
    return errors


# -------------------------------------------------------------------- self-test

def self_test(bindir):
    # the guard
    assert violations('Lemma t : False. Admitted.') == [(1, 'Admitted')]
    assert violations('(* Admitted (* nested admit *) Axiom *) Lemma t : True.') == []
    assert violations('Definition s := "Admitted".') == []
    assert violations('Definition s := "a""b". Axiom x : False.') == [(1, 'Axiom')]
    assert violations('(* a "*)" in a comment string *) Axiom x : False.') == [(1, 'Axiom')]
    assert violations('Lemma admit_free : True. Lemma Parameters_ok : True.') == []
    assert violations('Proof. admit. Qed.') == [(1, 'admit')]
    assert violations('Hypothesis H : False.') == [(1, 'Hypothesis')]
    assert violations('Section s. Variable x : nat.') == [(1, 'Variable')]
    assert violations('Context (x : nat).') == []
    assert violations('Proof. vm_compute. Qed.') == [(1, 'vm_compute')]
    assert violations('Definition x := (I <: True).') == [(1, 'cast')]
    assert violations('Unset  Guard\n Checking.') == [(1, 'unset checking')]
    assert violations('#[bypass_check(guard)] Fixpoint f n := f n.') == [(1, 'bypass_check')]
    assert violations('From Stdlib Require Import Logic.FunctionalExtensionality.') == \
        [(1, 'FunctionalExtensionality')]
    assert violations('From Stdlib Require Import Classical.') == [(1, 'Classical')]
    assert violations('Require Import Eqdep_dec.') == []
    assert violations('Program Definition x := 1.') == [(1, 'Program')]
    assert violations('Declare ML Module "foo".') == [(1, 'Declare Module')]
    assert violations('Module Type T. End T.') == [(1, 'Module Type')]
    assert violations('Class Results := { pres : False }.') == [(1, 'Class')]
    assert violations('Existing Class foo.') == [(1, 'Class')]
    assert violations('#[global] Instance x : EqDecision nat := _.') == []
    assert violations('Definition a := 1.\n\n Axiom b : False.') == [(3, 'Axiom')]
    # the summary parser
    ok = ('CONTEXT SUMMARY\n===============\n\n* Theory: Set is predicative\n  \n'
          '* Theory: Rewrite rules are not allowed\n  \n* Axioms: <none>\n  \n'
          '* Constants/Inductives relying on type-in-type: <none>\n  \n'
          '* Constants/Inductives relying on unsafe (co)fixpoints: <none>\n  \n'
          '* Inductives whose positivity is assumed: <none>\n  \n')
    assert summary_errors(ok) == [], summary_errors(ok)
    assert summary_errors(ok.replace('* Axioms: <none>', '* Axioms:\n    M.bad : False'))
    assert summary_errors(ok.replace('positivity is assumed: <none>', 'positivity is assumed:\n    M.T'))
    assert summary_errors(ok.replace('* Axioms: <none>\n', ''))
    assert summary_errors(ok.replace('Set is predicative', 'Set is impredicative'))
    assert summary_errors(ok + '* Something new: x\n')
    # the declaration reader, on a .glob in the form Rocq 9.1 writes
    import hashlib
    src = 'Definition top := 1.\n'
    glob = ('DIGEST %s\nFT.N\nR1:2 Stdlib.Init <> <> lib\ndef 11:13 <> top\nmod 28:32 <> Inner\n'
            'def 48:48 Inner d\nprf 64:64 Inner l\nmod 109:114 <> Inner.Deeper\n'
            'def 132:132 Inner.Deeper e\nind 175:175 <> c\nconstr 186:186 <> C\n'
            'scheme 175:175 <> c_rect\nsec 1:2 <> s\nvar  3:4 s x\nbinder 5:6 <> y:1\n'
            'ax 7:8 <> bad\n' % hashlib.md5(src.encode()).hexdigest())
    assert declarations(glob, src) == ['T.N.top', 'T.N.Inner.d', 'T.N.Inner.l', 'T.N.Inner.Deeper.e',
                                       'T.N.c', 'T.N.C', 'T.N.c_rect', 'T.N.bad'], declarations(glob, src)
    for bad_glob, bad_src in ((glob, src + ' '), (glob + 'newkind 1:2 <> z\n', src)):
        try:
            declarations(bad_glob, bad_src)
            assert False, 'a stale glob or an unknown kind must be an error'
        except RuntimeError:
            pass
    # the report splitter
    assert assumption_reports(CLOSED + '\n' + CLOSED + '\n') == [CLOSED, CLOSED]
    assert len(assumption_reports(CLOSED + '\nAxioms:\nbad : False\n' + CLOSED + '\n')) == 3
    assert check_reports(['a', 'b'], CLOSED + '\nAxioms:\nbad : False\n', 'x')
    assert not check_reports(['a', 'b'], CLOSED + '\n' + CLOSED + '\n', 'x')
    # the coverage table and the index labels
    table = ('x\n' + COV_BEGIN + '\n| unit | label | status | Rocq |\n|---|---|---|---|\n'
             '| `definitions/def-a` | `def:a` | **implemented** | `A` |\n'
             '| `definitions/def-b` | `def:b` | outstanding | |\n' + COV_END + '\n')
    assert coverage_table(table) == [('definitions/def-a', 'def:a', 'implemented'),
                                     ('definitions/def-b', 'def:b', 'outstanding')], coverage_table(table)
    assert index_labels('(** def:a and lem:b *) Check x. (** D3: no label; wlog:once *)') == {'def:a', 'lem:b'}
    with tempfile.TemporaryDirectory() as d:
        repo, root = os.path.join(d, 'repo'), os.path.join(d, 'repo', 'mech')
        for sub in UNIT_DIRS:
            os.makedirs(os.path.join(repo, 'main-fragments', sub))
        os.makedirs(os.path.join(root, 'SoCal'))
        with open(os.path.join(repo, 'socal-design.tex'), 'w') as fh:
            fh.write('\\input{main-fragments/definitions/def-a}%\n\\label{def:a}\n'
                     '\\input{main-fragments/definitions/def-b}%\n')
        for f, t in (('def-a.tex', 'A'), ('def-b.tex', '\\label{def:b} B'), ('def-b.proof.tex', 'p')):
            with open(os.path.join(repo, 'main-fragments', 'definitions', f), 'w') as fh:
                fh.write(t)
        def cov(table_text, index_text):
            with open(os.path.join(root, 'CORRESPONDENCE.md'), 'w') as fh:
                fh.write(table_text)
            with open(os.path.join(root, INDEX), 'w') as fh:
                fh.write(index_text)
            return [e for e in coverage(root, repo) if 'base sorts' not in e]
        assert cov(table, '(** def:a *)') == [], cov(table, '(** def:a *)')
        # a unit without a row, an implemented label missing from the index,
        # an index label the table does not claim, a wrong label, a bad status
        assert any('def-b has no row' in e for e in cov(table.replace('| `definitions/def-b` |', '| x |'), '(** def:a *)'))
        assert any('not in' in e for e in cov(table, ''))
        assert any('def:b is in' in e for e in cov(table, '(** def:a *) (** def:b *)'))
        assert any('the document gives' in e for e in cov(table.replace('`def:a`', '`def:z`'), '(** def:z *)'))
        assert any('status' in e for e in cov(table.replace('outstanding', 'done'), '(** def:a *)'))
    # the index and entry-point parsers: Unicode names (a Greek first letter
    # included), several commands on one line, commands inside comments and
    # strings, `@`, qualified names, term queries, repeats in first-occurrence order
    idx = ('(** Check hidden. *) Check @Γσ_lookup. Check @Γσ_lookup_inv. Check init_isθ.\n'
           'Check a. Check @b. Check (fun Θ : Theta => Θ). Check M.c. Check a.\n'
           'Definition s := "Check fake.". (* Check also_hidden. "*)" *) Check d.\n')
    old_check_re = re.compile(r"\bCheck\s+@?([A-Za-z_][\w']*)\s*\.")  # the rule before M106
    assert 'Γσ_lookup' not in old_check_re.findall(strip_comments_and_strings(idx))
    assert index_names(idx) == (['Γσ_lookup', 'Γσ_lookup_inv', 'init_isθ', 'a', 'b', 'M.c', 'd'], []), index_names(idx)
    errs = index_names('Check a.\nCheck b : nat.\nAbout c.\n')[1]
    assert len(errs) == 2 and ':2: unsupported Check form `Check b : nat.`' in errs[0] and ':3: unsupported query' in errs[1], errs
    pre = '(** header *)\nFrom SoCal Require Import All.\n\n' + ENTRY_MARKER
    text, errs = generate_entry(idx, pre + '\nPrint Assumptions stale.\n')
    assert errs == [] and text == pre + '\n' + ''.join('Print Assumptions %s.\n' % n for n in
           ['Γσ_lookup', 'Γσ_lookup_inv', 'init_isθ', 'a', 'b', 'M.c', 'd']), text
    assert generate_entry(idx, text)[0] == text  # a second generation leaves the same bytes
    assert entry_names(text) == (['Γσ_lookup', 'Γσ_lookup_inv', 'init_isθ', 'a', 'b', 'M.c', 'd'], [])
    assert entry_names(text + 'Check x.\n')[1]
    assert generate_entry(idx, '(** no marker *)\n')[0] is None
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, 'SoCal')); os.makedirs(os.path.join(d, 'Check'))
        with open(os.path.join(d, INDEX), 'w', encoding='utf-8') as fh:
            fh.write(idx)
        def drift(entry_text):
            with open(os.path.join(d, ENTRY), 'w', encoding='utf-8') as fh:
                fh.write(entry_text)
            return entry_drift(d)
        assert drift(text) == []
        errs = drift(text.replace('Print Assumptions Γσ_lookup.\n', ''))
        assert any('lists Γσ_lookup, which' in e for e in errs) and any('entry --write' in e for e in errs), errs
        assert any('reports zz, which' in e for e in drift(text + 'Print Assumptions zz.\n'))
        assert any('order or formatting' in e for e in drift(text.replace('Print Assumptions a.\n', 'Print Assumptions  a.\n')))
        assert any('first at line' in e for e in drift(text.replace('Print Assumptions a.\nPrint Assumptions b.\n',
                                                                     'Print Assumptions b.\nPrint Assumptions a.\n')))
        assert any('above the generation marker' in e for e in drift(text.replace(ENTRY_MARKER, 'Print Assumptions a.\n' + ENTRY_MARKER)))
        assert any('unexpected sentence' in e for e in drift(text.replace(ENTRY_MARKER, 'Definition z := 0.\n' + ENTRY_MARKER)))
        assert any('after the imports' in e for e in drift(text.replace(ENTRY_MARKER, '')))
        with open(os.path.join(d, INDEX), 'a', encoding='utf-8') as fh:
            fh.write('Check e : nat.\n')
        assert any('unsupported Check form' in e for e in drift(text))
        os.remove(os.path.join(d, INDEX))
        assert any('cannot read' in e for e in entry_drift(d))
    errs = index_names('#[local] Check x.\nTime Check y.\nCheck (z).\nCheck (@w).\n')[1]
    assert len(errs) == 4 and 'no prefix' in errs[0] and 'no prefix' in errs[1] and 'Check z.' in errs[2] \
        and 'Check @w.' in errs[3], errs
    print('rocq-check self-test: guard and parsers ok')
    rocq = os.path.join(bindir, 'rocq') if bindir else shutil.which('rocq')
    rocqchk = os.path.join(bindir, 'rocqchk') if bindir else shutil.which('rocqchk')
    if not rocq or not os.path.exists(rocq):
        print('rocq-check self-test: no Rocq installation; project tests skipped')
        return
    with tempfile.TemporaryDirectory(prefix='rocq-check-') as d:
        def project(files, listed=None):
            shutil.rmtree(d); os.makedirs(d)
            for rel, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
                with open(os.path.join(d, rel), 'w') as fh:
                    fh.write(text)
            listed = listed if listed is not None else [f for f in files if f.endswith('.v')]
            with open(os.path.join(d, '_RocqProject'), 'w') as fh:
                fh.write('-Q SoCal SoCal\n-Q Check SoCalCheck\n' + '\n'.join(listed) + '\n')

        def build():
            for f in ['SoCal/A.v', 'SoCal/B.v', 'SoCal/All.v', ENTRY]:
                if os.path.exists(os.path.join(d, f)):
                    r = subprocess.run([rocq, 'c', '-Q', 'SoCal', 'SoCal', '-Q', 'Check', 'SoCalCheck', f],
                                       cwd=d, capture_output=True, text=True)
                    assert r.returncode == 0, r.stdout + r.stderr

        good = {'SoCal/A.v': 'Lemma a : True. Proof. exact I. Qed.\nLemma Γσ_a : True. Proof. exact I. Qed.\n',
                'SoCal/All.v': 'From SoCal Require Export A.\n',
                ENTRY: 'From SoCal Require Import All.\nPrint Assumptions a.\nPrint Assumptions Γσ_a.\n'}
        project(good)
        assert inventory(d, rocq) == [], inventory(d, rocq)
        build()
        assert assumptions(d, rocq, verbose=False) == []
        assert kernel(d, rocqchk, verbose=False) == []
        # an orphaned module: listed and compiled, not reached from All
        project(dict(good, **{'SoCal/B.v': 'Lemma b : True. Proof. exact I. Qed.\n'}))
        errs = inventory(d, rocq)
        assert any('SoCal/B.v: not reached' in e for e in errs), errs
        # a file on disk that _RocqProject does not list
        project(dict(good, **{'SoCal/B.v': 'Lemma b : True. Proof. exact I. Qed.\n'}),
                listed=['SoCal/A.v', 'SoCal/All.v', ENTRY])
        errs = inventory(d, rocq)
        assert any('SoCal/B.v: not listed' in e for e in errs), errs
        # a flag in _RocqProject
        project(good)
        with open(os.path.join(d, '_RocqProject'), 'a') as fh:
            fh.write('-arg -type-in-type\n')
        assert any('only -Q/-R' in e for e in inventory(d, rocq))
        # an entry point that does not require All
        project(dict(good, **{ENTRY: 'From SoCal Require Import A.\nPrint Assumptions a.\n'}))
        assert any('does not require SoCal.All' in e for e in inventory(d, rocq))
        # an axiom: caught by the guard, by the assumption report and by rocqchk
        bad = dict(good, **{'SoCal/A.v': 'Axiom ax : False.\nLemma a : True. Proof. exact I. Qed.\n'
                                         'Lemma z : False. Proof. exact ax. Qed.\n'
                                         'Lemma Γσ_a : True. Proof. exact I. Qed.\n'})
        project(bad)
        assert any('forbidden: Axiom' in e for e in sources(d, rocq))
        build()
        errs = assumptions(d, rocq, verbose=False)
        assert any('ax' in e for e in errs), errs
        errs = kernel(d, rocqchk, verbose=False)
        assert any('axioms' in e for e in errs), errs
        # an admitted proof: caught by the guard and the assumption report, and
        # rocqchk lists it among the axioms
        bad = dict(good, **{'SoCal/A.v': 'Lemma a : True. Proof. exact I. Qed.\n'
                                         'Lemma z : False. Proof. Admitted.\n'
                                         'Lemma Γσ_a : True. Proof. exact I. Qed.\n'})
        project(bad)
        assert any('forbidden: Admitted' in e for e in sources(d, rocq))
        build()
        assert assumptions(d, rocq, verbose=False)
        assert kernel(d, rocqchk, verbose=False)
    print('rocq-check self-test: inventory, assumption and kernel checks reject the bad projects')


def entry_command(root, write):
    """`entry` (read-only drift check) and `entry --write` (regenerate)."""
    path = os.path.join(root, ENTRY)
    index_src, entry_src, errors = read_sources(root)
    if errors:
        for e in errors:
            print('rocq-check entry: %s' % e, file=sys.stderr)
        return 1
    if write:
        text, errors = generate_entry(index_src, entry_src)
        errors += preamble_errors(entry_src)
        if text is None or errors:
            for e in errors:
                print('rocq-check entry: %s' % e, file=sys.stderr)
            return 1
        if text != entry_src:
            with open(path, 'w', encoding='utf-8') as fh:
                fh.write(text)
        print('rocq-check entry: %s %s, %d Print Assumptions lines'
              % (ENTRY, 'rewritten' if text != entry_src else 'unchanged', text.count('\nPrint Assumptions ')))
        return 0
    errors = entry_drift(root)
    for e in errors:
        print('rocq-check entry: %s' % e, file=sys.stderr)
    if not errors:
        print('rocq-check entry: %s matches %s (%d declarations)'
              % (ENTRY, INDEX, len(index_names(index_src)[0])))
    return 1 if errors else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--rocq-bin', default='')
    ap.add_argument('--root', default=ROOT)
    ap.add_argument('--self-test', action='store_true')
    ap.add_argument('--write', action='store_true', help='with `entry`: regenerate Check/Assumptions.v')
    ap.add_argument('command', nargs='?', choices=['toolchain', 'sources', 'assumptions', 'kernel', 'entry'])
    a = ap.parse_args()
    if a.self_test:
        if a.command:
            ap.error('--self-test takes no command')
        self_test(a.rocq_bin)
        return 0
    if not a.command:
        ap.error('a command is required')
    if a.write and a.command != 'entry':
        ap.error('--write goes with `entry` only')
    if a.command == 'entry':
        return entry_command(a.root, a.write)
    bindir = a.rocq_bin or os.path.dirname(shutil.which('rocq') or '')
    if not bindir or not os.path.exists(os.path.join(bindir, 'rocq')):
        sys.exit('rocq-check: no `rocq` found (set --rocq-bin, or ROCQ_BIN for make)')
    rocq, rocqchk = os.path.join(bindir, 'rocq'), os.path.join(bindir, 'rocqchk')
    if a.command == 'toolchain':
        errors = toolchain(a.root, bindir)
    elif a.command == 'sources':
        errors = sources(a.root, rocq, REPO)
        if not errors:
            print('rocq-check sources: %d files clean, all listed and reached from %s'
                  % (len(disk_sources(a.root)), AGGREGATE))
    elif a.command == 'assumptions':
        errors = assumptions(a.root, rocq)
    else:
        errors = kernel(a.root, rocqchk)
    for e in errors:
        print('rocq-check %s: %s' % (a.command, e), file=sys.stderr)
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())
