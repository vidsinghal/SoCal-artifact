#!/usr/bin/env python3
"""Dependency map of the SoCal results, read off the \\ref's of main-fragments/.

Each statement unit results/<name>.tex is merged with its proof
results/<name>.proof.tex. A unit depends on every other unit owning a label it
\\ref's (item labels such as swf:nursery count for the unit that states them).
Theorem-level proofs of thm-progress and thm-preservation are prose in
socal-design.tex, between the statement's \\input and the next one; their
\\ref's are read from there. Typing and reduction rules are cited by name
(T-Let, D-Ctx, ...) rather than by \\ref, so every grammar and rule unit is
needed by construction and is not tracked here.

Usage: deps.py [--md OUT.md]           (the map on stdout, or written to OUT.md)
       deps.py --check MAP.md          (read-only: fail if MAP.md is not what --md writes)
       deps.py --remaining STATUS      (unproved results in thm-preservation's closure)
       deps.py --sweep STATUS          (pattern hits in those results' proofs)
       deps.py --map STATUS NOTES [PLAN]
                                       (the remaining-work map: the table above, the
                                        order, obligations and sweep verdicts NOTES
                                        gives, checked against the dependencies; with
                                        PLAN, written between its map markers)

STATUS is a Markdown status table with one row per result; NOTES is a JSON file
of ordering notes and sweep verdicts; PLAN is a Markdown file carrying the map
markers. None of them is part of this repository.
"""
import collections
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def find_repo(start):
    """The repository root: the nearest directory at or above `start` holding
    both socal-design.tex and main-fragments/. Found by search rather than by a
    fixed number of `..` steps, so the script does not depend on its depth."""
    d = start
    while True:
        if (os.path.isfile(os.path.join(d, 'socal-design.tex'))
                and os.path.isdir(os.path.join(d, 'main-fragments'))):
            return d
        parent = os.path.dirname(d)
        if parent == d:
            sys.exit('deps.py: no socal-design.tex with main-fragments/ above %s' % start)
        d = parent


REPO = find_repo(HERE)
FRAG = os.path.join(REPO, 'main-fragments')
sys.path.insert(0, os.path.join(REPO, 'tools'))
import socal_tex  # noqa: E402

MAIN = ['results/thm-progress', 'results/thm-preservation', 'results/thm-type-safety']
REF_RE = re.compile(r'\\(?:ref|cref|Cref|autoref)\{([^}]*)\}')


def strip(t):
    return socal_tex.strip_comments(t.encode()).decode()


def load():
    text, owner_of = {}, {}
    for d, _, fs in os.walk(FRAG):
        for f in sorted(fs):
            if not f.endswith('.tex'):
                continue
            unit = os.path.relpath(os.path.join(d, f), FRAG)[:-4]
            t = strip(open(os.path.join(d, f)).read())
            text[unit] = t
            owner = unit[:-6] if unit.endswith('.proof') else unit
            for lab in re.findall(r'\\label\{([^}]*)\}', t):
                owner_of.setdefault(lab, owner)
    deps = collections.defaultdict(set)

    def add(owner, t):
        for group in REF_RE.findall(t):
            for lab in group.split(','):
                o = owner_of.get(lab.strip())
                if o and o != owner:
                    deps[owner].add(o)

    for unit, t in text.items():
        add(unit[:-6] if unit.endswith('.proof') else unit, t)
    doc = strip(open(os.path.join(REPO, 'socal-design.tex')).read())
    for unit in ('results/thm-progress', 'results/thm-preservation'):
        i = doc.index('\\input{main-fragments/%s}' % unit)
        ends = [doc.find(k, i + 10) for k in ('\\input{', '\\subsection{', '\\section{')]
        add(unit, doc[i:min(e for e in ends if e >= 0)])
    return text, deps


def closure(deps, roots):
    seen, todo = set(), list(roots)
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(deps.get(u, ()))
    return seen


def proof_closure(deps, roots):
    """Closure following only edges out of results: a definition's remark
    citing a lemma does not make that lemma part of a proof."""
    seen, todo = set(), list(roots)
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            if u.startswith('results/'):
                todo.extend(deps.get(u, ()))
    return seen


def layers(deps, results):
    """Layer = 1 + the longest chain of results below. Mutually citing results
    (e.g. preservation-core and -le) share one layer: the layer is taken over
    strongly connected components, so it does not depend on visiting order."""
    sub = {u: sorted(x for x in deps.get(u, ()) if x in results) for u in results}
    reach = {}
    for u in sorted(results):
        seen, todo = set(), list(sub[u])
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(sub[x])
        reach[u] = seen
    comp = {u: frozenset([u] + [x for x in reach[u] if u in reach[x]]) for u in results}
    memo = {}

    def depth(c):
        if c not in memo:
            below = {comp[x] for u in c for x in sub[u] if comp[x] != c}
            memo[c] = 1 + max((depth(b) for b in sorted(below, key=sorted)), default=0)
        return memo[c]

    return {u: depth(comp[u]) for u in results}


SWEEP = [r'swf:chains', r'uniqueness', r'union of the', r'no \\gramkw\{letloc\}', r'lem:pinned',
         r'continuity', r'continuous', r'throughout', r'anywhere', r'at every judgment', r'every judgment of']


def label_of(u):
    b = u.split('/')[1]
    for pre in ('lem', 'cor', 'thm'):
        if b.startswith(pre + '-'):
            return pre + ':' + b[len(pre) + 1:]
    return b


def proved_labels(status):
    txt = open(status).read()
    table = txt[:txt.index('**total**')]
    return set(re.findall(r'(?:lem|cor|thm):[a-z0-9-]+', table))


def remaining(deps, text, status):
    results = sorted(u for u in text if u.startswith('results/') and not u.endswith('.proof'))
    need = proof_closure(deps, ['results/thm-preservation'])
    lay = layers(deps, set(results))
    done = proved_labels(status)
    todo = [u for u in results if u in need and label_of(u) not in done]

    def lines(u):
        p = os.path.join(FRAG, u + '.proof.tex')
        return sum(1 for _ in open(p)) if os.path.exists(p) else 0
    return todo, lay, lines, done, results, need


def sweep_hits(todo, lay):
    pat = re.compile('|'.join(SWEEP))
    hits = []
    for u in sorted(todo, key=lambda u: (lay[u], u)):
        p = os.path.join(FRAG, u + '.proof.tex')
        if not os.path.exists(p):
            continue
        for n, line in enumerate(open(p), 1):
            m = pat.search(line)
            if m:
                hits.append((label_of(u), n, m.group(0), line.strip()))
    return hits


MAP_BEGIN = '<!-- remaining-map: generated by tools/deps.py --map; do not edit by hand -->'
MAP_END = '<!-- remaining-map: end -->'


def cell(t):
    return t.replace('|', '\\|')


def render_map(deps, text, status, notes_path):
    import json
    notes = json.load(open(notes_path))
    for n in notes.get('not_dependencies', []):
        a, b = ('results/' + n['from'].replace(':', '-', 1)), ('results/' + n['to'].replace(':', '-', 1))
        if b not in deps.get(a, set()):
            sys.stderr.write('not_dependencies: %s -> %s is not an edge of the document\n' % (n['from'], n['to']))
            sys.exit(1)
        deps[a] = deps[a] - {b}
    todo, lay, lines, done, results, need = remaining(deps, text, status)
    lab = {label_of(u): u for u in results}
    todo_l = [label_of(u) for u in sorted(todo, key=lambda u: (lay[u], u))]
    skip = {(n['from'], n['to']): n['why'] for n in notes.get('not_dependencies', [])}

    def unproved_deps(u):
        return sorted(label_of(x) for x in deps.get(u, ())
                      if x.startswith('results/') and x in need and label_of(x) not in done)

    errs = []
    seq = [r for st in notes['order'] for r in st['results']]
    if len(seq) != len(set(seq)):
        errs.append('order: a result is listed twice')
    for r in sorted(set(todo_l) - set(seq)):
        errs.append('order: %s is unproved but not placed' % r)
    for r in sorted(set(seq) - set(todo_l)):
        errs.append('order: %s is placed but is not an unproved result of the closure' % r)
    pos = {r: i for i, r in enumerate(seq)}
    for r in seq:
        if r not in lab:
            continue
        for d in unproved_deps(lab[r]):
            if (r, d) not in skip and d in pos and pos[d] > pos[r]:
                errs.append('order: %s is placed before %s, which it uses' % (r, d))
    for r in notes.get('obligations', {}):
        if r not in todo_l:
            errs.append('obligations: %s is not an unproved result of the closure' % r)
    hits = sweep_hits(todo, lay)
    verdicts = notes.get('verdicts', {})
    keys = ['%s:%d' % (h[0], h[1]) for h in hits]
    for k in keys:
        if k not in verdicts:
            errs.append('sweep: no verdict for %s' % k)
    for k in sorted(set(verdicts) - set(keys)):
        errs.append('sweep: stale verdict %s (no such hit)' % k)
    for k, v in list(verdicts.items()) + list(notes.get('resolved', {}).items()):
        if v[0] not in ('sound', 'pattern', 'unclear'):
            errs.append('sweep: verdict of %s is not sound/pattern/unclear' % k)
    if errs:
        sys.stderr.write('\n'.join(errs) + '\n')
        sys.exit(1)

    word = {'sound': 'looks sound', 'pattern': 'same pattern: likely F-class (a)', 'unclear': 'unclear'}
    per = collections.defaultdict(collections.Counter)
    for h in hits:
        per[h[0]][verdicts['%s:%d' % (h[0], h[1])][0]] += 1
    obl = notes.get('obligations', {})
    total_lines = sum(lines(lab[r]) for r in todo_l)
    out = [MAP_BEGIN, '', '## 13. Remaining-work map', '',
           'Generated by `mechanization/tools/deps.py --map STATUS NOTES PLAN`.',
           'Layers, proof lengths and dependencies are read off the document; the order, the',
           'obligations and the sweep verdicts are the NOTES file, which the tool',
           'checks (the order respects every unproved dependency and places exactly the',
           'unproved results; every sweep hit has a verdict, and none is stale).', '',
           '- unproved results in thm:preservation\'s closure: %d, %d proof lines' % (len(todo_l), total_lines),
           '- proved (STATUS): %d of %d results' % (len([u for u in results if label_of(u) in done]), len(results)),
           '', '### The unproved results', '',
           '| layer | result | proof lines | unproved results it uses | open obligations | sweep hits |',
           '|---:|---|---:|---|---|---|']
    for r in todo_l:
        u = lab[r]
        ds = unproved_deps(u) + ['(%s cited, not a dependency: below)' % b for (a, b) in sorted(skip) if a == r]
        sw = ', '.join('%d %s' % (per[r][k], word[k]) for k in ('pattern', 'unclear', 'sound') if per[r][k])
        out.append('| %d | %s | %d | %s | %s | %s |' % (
            lay[u], r, lines(u), ', '.join(ds), '; '.join(cell(o) for o in obl.get(r, [])), sw))
    out += ['']
    for (a, b), why in sorted(skip.items()):
        out.append('Not a dependency: %s -> %s. %s.' % (a, b, why))
    out += ['', '### Proposed order', '']
    for i, st in enumerate(notes['order'], 1):
        rs = ', '.join('%s (%d)' % (r, lines(lab[r])) for r in st['results'])
        out.append('%d. **%s.**%s%s' % (i, st['step'], (' ' + rs + '.') if rs else '',
                                        (' ' + st['note'] + '.') if st['note'] else ''))
    out += ['', '### Open obligations, each with the result that discharges it', '']
    for r in todo_l:
        for o in obl.get(r, []):
            out.append('- %s: %s' % (r, o))
    outside = [u for u in results if u not in need and label_of(u) not in done]
    ts = proof_closure(deps, ['results/thm-type-safety'])
    others = proof_closure(deps, ['results/thm-progress', 'results/thm-preservation'])
    out += ['', '### Outside thm:preservation\'s closure (owed for the full %d)' % len(results), '']
    for u in outside:
        if u == 'results/thm-type-safety':
            why = 'the theorem itself'
        elif u in ts and u not in others:
            why = 'needed by thm:type-safety beyond Preservation and Progress'
        elif u in proof_closure(deps, MAIN):
            why = 'in the closure of the main theorems'
        else:
            why = 'outside all three main theorems (`*`)'
        out.append('- %s%s: %s' % (label_of(u), '' if u in proof_closure(deps, MAIN) else ' *', why))
    c = collections.Counter(verdicts['%s:%d' % (h[0], h[1])][0] for h in hits)
    out += ['', '### Pattern sweep', '',
            'Patterns (regex): %s. Hits: %d (%s). Triage only; nothing is repaired ahead of proving.' % (
                ', '.join('`%s`' % p for p in SWEEP), len(hits),
                ', '.join('%d %s' % (c[k], word[k]) for k in ('pattern', 'unclear', 'sound'))), '',
            '| hit | pattern | line | verdict | why |', '|---|---|---|---|---|']
    for (r, n, m, t) in hits:
        v = verdicts['%s:%d' % (r, n)]
        out.append('| %s:%d | `%s` | `%s` | %s | %s |' % (r, n, cell(m), cell(t[:90]), word[v[0]], cell(v[1])))
    resolved = notes.get('resolved', {})
    if resolved:
        out += ['', '### Sweep hits in results since proved', '',
                '| hit | predicted | outcome |', '|---|---|---|']
        for k in sorted(resolved):
            out.append('| %s | %s | %s |' % (k, word[resolved[k][0]], cell(resolved[k][1])))
    out += ['', MAP_END]
    return '\n'.join(out) + '\n'


def main():
    text, deps = load()
    if len(sys.argv) in (4, 5) and sys.argv[1] == '--map':
        md = render_map(deps, text, sys.argv[2], sys.argv[3])
        if len(sys.argv) == 5:
            plan = open(sys.argv[4]).read()
            if MAP_BEGIN in plan:
                i, j = plan.index(MAP_BEGIN), plan.index(MAP_END) + len(MAP_END) + 1
                plan = plan[:i] + md + plan[j:]
            else:
                plan = plan.rstrip('\n') + '\n\n' + md
            open(sys.argv[4], 'w').write(plan)
        else:
            sys.stdout.write(md)
        return
    if len(sys.argv) == 3 and sys.argv[1] in ('--remaining', '--sweep'):
        todo, lay, lines, done, results, need = remaining(deps, text, sys.argv[2])
        if sys.argv[1] == '--remaining':
            print('| layer | result | proof lines | unproved results it uses |')
            print('|---:|---|---:|---|')
            for u in sorted(todo, key=lambda u: (lay[u], u)):
                un = sorted(label_of(x) for x in deps.get(u, ())
                            if x.startswith('results/') and x in need and label_of(x) not in done)
                print('| %d | %s | %d | %s |' % (lay[u], label_of(u), lines(u), ', '.join(un)))
            out = [u for u in results if u not in need and label_of(u) not in done]
            print()
            print('Outside the closure of thm:preservation, unproved: ' +
                  ', '.join('%s%s' % (label_of(u), '' if u in proof_closure(deps, MAIN) else ' *')
                            for u in out))
        else:
            for (r, n, m, t) in sweep_hits(todo, lay):
                print('%s:%d: [%s] %s' % (r, n, m, t[:110]))
        return
    if len(sys.argv) == 3 and sys.argv[1] == '--check':
        sys.exit(check_md(render_md(text, deps), sys.argv[2]))
    md = render_md(text, deps)
    if len(sys.argv) == 3 and sys.argv[1] == '--md':
        with open(sys.argv[2], 'w', encoding='utf-8') as fh:
            fh.write(md)
    elif len(sys.argv) == 1:
        sys.stdout.write(md)
    else:
        sys.exit(__doc__)


def check_md(md, path):
    """Read-only: 0 if `path` holds exactly the map `--md` would write, else 1
    with the first differing lines and the command that regenerates it."""
    import difflib
    rel = os.path.relpath(os.path.abspath(path), REPO)
    try:
        cur = open(path, encoding='utf-8').read()
    except OSError as e:
        print('deps.py --check: cannot read %s: %s' % (rel, e.strerror), file=sys.stderr)
        return 1
    if cur == md:
        print('deps.py --check: %s is up to date' % rel)
        return 0
    diff = list(difflib.unified_diff(cur.split('\n'), md.split('\n'), rel + ' (checked in)',
                                     rel + ' (from the document)', n=0, lineterm=''))
    print('deps.py --check: %s is out of date with the document\'s \\ref graph '
          '(%d changed lines); the first differences:' % (rel, sum(1 for l in diff[2:] if l[:1] in '+-')),
          file=sys.stderr)
    for line in diff[:24]:
        print('  ' + line[:160], file=sys.stderr)
    print('Regenerate it from the repository root with:\n'
          '  python3 mechanization/tools/deps.py --md %s' % rel, file=sys.stderr)
    return 1


def render_md(text, deps):
    """The Markdown map that `--md` writes and `--check` compares against."""
    results = sorted(u for u in text if u.startswith('results/') and not u.endswith('.proof'))
    defs = sorted(u for u in text if u.startswith('definitions/'))
    need = proof_closure(deps, MAIN)
    lay = layers(deps, set(results))

    def lines(u):
        p = os.path.join(FRAG, u + '.proof.tex')
        return sum(1 for _ in open(p)) if os.path.exists(p) else 0

    out = ['# Dependency map of the results', '',
           'A map of the LaTeX cross-references of the formalism document, generated by',
           '`mechanization/tools/deps.py`; do not edit it by hand. A result depends on a',
           'definition or another result when its statement or proof (`main-fragments/`,',
           'and for thm-progress and thm-preservation the proof prose in',
           '`socal-design.tex`) cites a label that unit owns with `\\ref`, `\\cref`,',
           '`\\Cref` or `\\autoref`. Typing and reduction rules, cited by name, are not',
           'tracked, and a dependency is only as complete as the citations are.',
           '"Proof lines" counts the lines of each result\'s `.proof.tex`. The map is not',
           'a statement about the Lean or Rocq developments.', '',
           '- results: %d; in the closure of the three main theorems: %d' %
           (len(results), len([u for u in results if u in need])),
           '- definitions: %d; in the closure: %d' % (len(defs), len([u for u in defs if u in need])),
           '- proof lines: %d' % sum(lines(u) for u in results)] + [
           '- results used by %s: %d' % (m.split('/')[1], len([x for x in proof_closure(deps, [m])
                                                               if x.startswith('results/')]))
           for m in MAIN] + ['',
           'Closures follow edges out of results only (a definition citing a lemma in a',
           'remark does not pull that lemma into a proof). Definitions whose text cites a',
           'result: ' + ', '.join('%s -> %s' % (a.split('/')[1], b.split('/')[1])
                                  for a in sorted(deps) if a.startswith('definitions/')
                                  for b in sorted(deps[a]) if b.startswith('results/')) + '.', '',
           'Layer = 1 + the longest chain of results below it. `*` = outside the closure',
           'of Progress, Preservation and Type Safety.', '',
           '| layer | result | proof lines | results used | definitions used |',
           '|---:|---|---:|---|---|']
    for u in sorted(results, key=lambda u: (lay[u], u)):
        r = sorted(x.split('/')[1] for x in deps.get(u, ()) if x.startswith('results/'))
        d = sorted(x.split('/')[1] for x in deps.get(u, ()) if x.startswith('definitions/'))
        out.append('| %d | %s%s | %d | %s | %s |' % (
            lay[u], u.split('/')[1], '' if u in need else ' *', lines(u),
            ', '.join(r), ', '.join(d)))
    return '\n'.join(out) + '\n'


if __name__ == '__main__':
    main()
