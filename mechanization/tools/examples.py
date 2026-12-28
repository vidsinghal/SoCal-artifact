#!/usr/bin/env python3
"""Generate the program data, claim checks and catalog blocks of the canonical example programs.

The canonical programs live in mechanization/examples/programs/ (format: FORMAT.md there). For each
example the manifest names a Lean file, a Rocq file and a page; this script writes the program data
from the program file, the listing and claims blocks of the page, the Lean and Rocq modules that check
every claim's theorem against its statement shape (Programs/Claims.lean, Programs/Claims.v), and the
claims index of catalog.md.

Usage: examples.py --write          regenerate every output
       examples.py --check          read-only: fail if any output differs from what the sources give,
                                    or if a generated output no manifest entry produces is left behind
       examples.py --self-test      the loader's, claims' and orphan checks on small fixtures

Only the program's structure is validated (keys, forms, names of the right sort). Typing, scoping and
admission are not: a program SoCal rejects is emitted unchanged, so the provers decide it. Nothing is
ever deleted: orphaned outputs are listed with how to remove them.
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MECH = os.path.dirname(HERE)
REPO = os.path.dirname(MECH)
PROGRAMS = os.path.join(MECH, 'examples', 'programs')
MANIFEST = os.path.join(PROGRAMS, 'manifest.json')
REGEN = 'python3 mechanization/tools/examples.py --write'

SORTS = ['types', 'constructors', 'regions', 'atoms', 'variables']


def sf_sources(cfg):
    """A Lean manifest entry's `symbols_from`, one source or a list of them, as a list."""
    sf = cfg.get('symbols_from')
    return [] if sf is None else sf if isinstance(sf, list) else [sf]
LEAN_PREFIX = {'types': 't', 'constructors': 'k', 'regions': 'r', 'atoms': 'a', 'variables': 'v'}
LEAN_TYPE = {'types': 'Ty', 'constructors': 'Con', 'regions': 'Region', 'atoms': 'Atom', 'variables': 'Var'}
ROCQ_CTOR = {'types': 'MkTy', 'constructors': 'MkCon', 'regions': 'MkRegion', 'atoms': 'MkAtom',
             'variables': 'MkVar'}
NAME_RE = re.compile(r"[A-Za-z][A-Za-z0-9_']*\Z")


class FormatError(Exception):
    """A file whose structure is not a valid socal-program/socal-claims/socal-manifest file."""


# ------------------------------------------------------------------------------------- loading

def load_json(path):
    def pairs(ps):
        d = {}
        for k, v in ps:
            if k in d:
                raise FormatError('%s: duplicate key %r' % (rel(path), k))
            d[k] = v
        return d
    try:
        with open(path, encoding='utf-8') as fh:
            return json.load(fh, object_pairs_hook=pairs)
    except json.JSONDecodeError as e:
        raise FormatError('%s: not JSON: %s' % (rel(path), e))
    except OSError as e:
        raise FormatError('%s: %s' % (rel(path), e.strerror))


def rel(path):
    return os.path.relpath(path, REPO)


class Program:
    """A loaded program: the JSON tree, checked for structure, and its symbol tables."""
    # manifest export paths: the parts named by a root alone, and the root of the expression tree
    ROOTS = ('datatypes', 'bootstrap', 'program')
    MAIN = 'main'
    SOURCE = 'program'

    def __init__(self, data, where):
        self.where = where
        self.data = data
        self.keys(data, {'format', 'id', 'symbols', 'datatypes', 'functions', 'bootstrap', 'main'}, '')
        if data['format'] != 'socal-program/1':
            self.fail('', 'format is %r, not "socal-program/1"' % (data['format'],))
        self.id = data['id']
        self.load_symbols(data['symbols'])
        self.check_all()

    def load_symbols(self, syms):
        self.syms = {}
        self.keys(syms, set(SORTS), 'symbols')
        for sort in SORTS:
            table, ids = {}, set()
            if not isinstance(syms[sort], list):
                self.fail('symbols/' + sort, 'not a list')
            for i, ent in enumerate(syms[sort]):
                p = 'symbols/%s/%d' % (sort, i)
                if not (isinstance(ent, list) and len(ent) == 2 and isinstance(ent[0], str)
                        and isinstance(ent[1], int) and not isinstance(ent[1], bool) and ent[1] >= 0):
                    self.fail(p, 'not a [name, id] pair with a natural-number id')
                if not NAME_RE.match(ent[0]):
                    self.fail(p, 'name %r is not an identifier' % ent[0])
                if ent[0] in table:
                    self.fail(p, 'the %s symbol %r is declared twice' % (sort[:-1], ent[0]))
                if ent[1] in ids:
                    self.fail(p, 'the %s id %d is used twice' % (sort[:-1], ent[1]))
                table[ent[0]] = ent[1]
                ids.add(ent[1])
            self.syms[sort] = table

    # structure helpers
    def fail(self, path, msg):
        raise FormatError('%s: %s: %s' % (self.where, path or '<top>', msg))

    def keys(self, obj, want, path):
        if not isinstance(obj, dict):
            self.fail(path, 'not an object')
        if set(obj) != want:
            missing, extra = sorted(want - set(obj)), sorted(set(obj) - want)
            self.fail(path, 'keys: missing %s, unexpected %s' % (missing, extra))

    def name(self, sort, x, path):
        if not isinstance(x, str) or x not in self.syms[sort]:
            self.fail(path, '%r is not a declared %s' % (x, sort[:-1]))

    def lst(self, x, path):
        if not isinstance(x, list):
            self.fail(path, 'not a list')
        return x

    def tagged(self, x, path, arities):
        if not (isinstance(x, list) and x and isinstance(x[0], str) and x[0] in arities):
            self.fail(path, 'not one of the forms %s' % sorted(arities))
        if len(x) != arities[x[0]] + 1:
            self.fail(path, '%s takes %d arguments, not %d' % (x[0], arities[x[0]], len(x) - 1))
        return x[0]

    # the forms
    def check_all(self):
        self.check_decls()
        self.check_boot()
        self.expr(self.data['main'], 'main')

    def check_boot(self):
        b = self.data['bootstrap']
        self.keys(b, {'region', 'atom', 'type'}, 'bootstrap')
        self.name('regions', b['region'], 'bootstrap/region')
        self.name('atoms', b['atom'], 'bootstrap/atom')
        self.name('types', b['type'], 'bootstrap/type')

    def event(self, e, path):
        """A store event `ρ[i] ↦ K`: [region, path, index, constructor], the path a list of [constructor, j]."""
        if not (isinstance(e, list) and len(e) == 4 and is_nat(e[2]) and isinstance(e[1], list)
                and all(isinstance(kj, list) and len(kj) == 2 and is_nat(kj[1]) and kj[1] >= 1 for kj in e[1])):
            self.fail(path, 'an event is [region, path, index, constructor], a path key [constructor, index ≥ 1]')
        self.name('regions', e[0], path + '/0')
        self.name('constructors', e[3], path + '/3')
        for kj in e[1]:
            self.name('constructors', kj[0], path + '/1')

    def check_decls(self):
        d = self.data
        for i, dd in enumerate(self.lst(d['datatypes'], 'datatypes')):
            self.check_datatype(dd, 'datatypes/%d' % i)
        for i, f in enumerate(self.lst(d['functions'], 'functions')):
            self.check_function(f, 'functions/%d' % i)

    def check_datatype(self, dd, p):
        if True:
            self.keys(dd, {'type', 'constructors'}, p)
            self.name('types', dd['type'], p + '/type')
            for j, c in enumerate(self.lst(dd['constructors'], p + '/constructors')):
                q = '%s/constructors/%d' % (p, j)
                if not (isinstance(c, list) and len(c) == 2):
                    self.fail(q, 'not a [constructor, [field types]] pair')
                self.name('constructors', c[0], q)
                for k, t in enumerate(self.lst(c[1], q + '/1')):
                    self.name('types', t, '%s/1/%d' % (q, k))

    def check_function(self, f, p):
        if True:
            self.keys(f, {'name', 'scheme', 'parameters', 'body'}, p)
            self.name('variables', f['name'], p + '/name')
            s = f['scheme']
            self.keys(s, {'quantified', 'arguments', 'result'}, p + '/scheme')
            for j, q in enumerate(self.lst(s['quantified'], p + '/scheme/quantified')):
                qp = '%s/scheme/quantified/%d' % (p, j)
                if not (isinstance(q, list) and len(q) == 2):
                    self.fail(qp, 'not an [atom, region] pair')
                self.name('atoms', q[0], qp)
                self.name('regions', q[1], qp)
            for j, t in enumerate(self.lst(s['arguments'], p + '/scheme/arguments')):
                self.lty(t, '%s/scheme/arguments/%d' % (p, j))
            self.lty(s['result'], p + '/scheme/result')
            for j, x in enumerate(self.lst(f['parameters'], p + '/parameters')):
                self.name('variables', x, '%s/parameters/%d' % (p, j))
            self.expr(f['body'], p + '/body')

    def loc(self, l, path):
        if not (isinstance(l, list) and len(l) == 3):
            self.fail(path, 'a location is [atom, region, path]')
        self.name('atoms', l[0], path + '/0')
        self.name('regions', l[1], path + '/1')
        for i, k in enumerate(self.lst(l[2], path + '/2')):
            if not (isinstance(k, list) and len(k) == 2 and isinstance(k[1], int)
                    and not isinstance(k[1], bool) and k[1] >= 1):
                self.fail('%s/2/%d' % (path, i), 'a field key is [constructor, index ≥ 1]')
            self.name('constructors', k[0], '%s/2/%d/0' % (path, i))

    def lty(self, t, path):
        if not (isinstance(t, list) and len(t) == 2):
            self.fail(path, 'a located type is [type, location]')
        self.name('types', t[0], path + '/0')
        self.loc(t[1], path + '/1')

    def val(self, v, path):
        tag = self.tagged(v, path, {'var': 1, 'loc': 1})
        if tag == 'var':
            self.name('variables', v[1], path + '/1')
        else:
            self.loc(v[1], path + '/1')

    def locexpr(self, le, path):
        tag = self.tagged(le, path, {'start': 2, 'advanceTags': 2, 'after': 1, 'advanceField': 4})
        if tag == 'start':
            self.name('regions', le[1], path + '/1'); self.name('types', le[2], path + '/2')
        elif tag == 'advanceTags':
            self.loc(le[1], path + '/1'); self.name('constructors', le[2], path + '/2')
        elif tag == 'after':
            self.lty(le[1], path + '/1')
        else:
            self.loc(le[1], path + '/1'); self.name('constructors', le[2], path + '/2')
            if not (isinstance(le[3], int) and not isinstance(le[3], bool) and le[3] >= 1):
                self.fail(path + '/3', 'a field index is a natural number ≥ 1')
            self.lty(le[4], path + '/4')

    def expr(self, e, path):
        tag = self.tagged(e, path, {'val': 1, 'app': 3, 'data': 3, 'let': 4, 'letloc': 3,
                                     'letregion': 3, 'case': 2})
        if tag == 'val':
            self.val(e[1], path + '/1')
        elif tag == 'app':
            self.name('variables', e[1], path + '/1')
            for i, l in enumerate(self.lst(e[2], path + '/2')):
                self.loc(l, '%s/2/%d' % (path, i))
            for i, v in enumerate(self.lst(e[3], path + '/3')):
                self.val(v, '%s/3/%d' % (path, i))
        elif tag == 'data':
            self.name('constructors', e[1], path + '/1'); self.loc(e[2], path + '/2')
            for i, v in enumerate(self.lst(e[3], path + '/3')):
                self.val(v, '%s/3/%d' % (path, i))
        elif tag == 'let':
            self.name('variables', e[1], path + '/1'); self.lty(e[2], path + '/2')
            self.expr(e[3], path + '/3'); self.expr(e[4], path + '/4')
        elif tag == 'letloc':
            self.loc(e[1], path + '/1'); self.locexpr(e[2], path + '/2'); self.expr(e[3], path + '/3')
        elif tag == 'letregion':
            self.name('regions', e[1], path + '/1'); self.name('types', e[2], path + '/2')
            self.expr(e[3], path + '/3')
        else:
            self.val(e[1], path + '/1')
            for i, c in enumerate(self.lst(e[2], path + '/2')):
                cp = '%s/2/%d' % (path, i)
                self.tagged(c, cp, {'clause': 3})
                self.name('constructors', c[1], cp + '/1')
                for j, b in enumerate(self.lst(c[2], cp + '/2')):
                    if not (isinstance(b, list) and len(b) == 2):
                        self.fail('%s/2/%d' % (cp, j), 'a binder is [variable, located type]')
                    self.name('variables', b[0], '%s/2/%d/0' % (cp, j))
                    self.lty(b[1], '%s/2/%d/1' % (cp, j))
                self.expr(c[3], cp + '/3')

    # navigation by manifest path
    def node(self, path):
        """The node a manifest path names: (kind, value)."""
        d = self.data
        parts = path.split('/')
        head = parts[0]
        if head in self.ROOTS and (len(parts) == 1 or head != 'functions'):
            if len(parts) != 1:
                raise FormatError('manifest path %r: %s has no parts' % (path, head))
            return head, (None if head == 'program' else d[head])
        if head == self.MAIN:
            kind, node, rest = 'expr', d[self.MAIN], parts[1:]
        elif head == 'functions':
            i = int(parts[1])
            f = d['functions'][i]
            if len(parts) == 2:
                return 'fundecl', f
            if parts[2] == 'scheme' and len(parts) == 3:
                return 'scheme', f['scheme']
            if parts[2] != 'body':
                raise FormatError('manifest path %r: unknown part %r' % (path, parts[2]))
            kind, node, rest = 'expr', f['body'], parts[3:]
        else:
            raise FormatError('manifest path %r: unknown root %r' % (path, head))
        i = 0
        while i < len(rest):
            step = rest[i]
            if kind == 'expr' and step == 'cont' and node[0] in ('let', 'letloc', 'letregion'):
                node = node[-1]
            elif kind == 'expr' and step == 'bound' and node[0] == 'let':
                node = node[3]
            elif kind == 'expr' and step == 'clauses' and node[0] == 'case':
                kind, node = 'clauses', node[2]
            elif kind == 'clauses':
                kind, node = 'clause', node[int(step)]
            elif kind == 'clause' and step == 'body':
                kind, node = 'expr', node[3]
            else:
                raise FormatError('manifest path %r: %r does not apply at a %s' % (path, step, kind))
            i += 1
        return kind, node


# ------------------------------------------------------------------------------------- libraries

LEAN_KEYWORDS = {'fun', 'let', 'in', 'have', 'show', 'from', 'by', 'do', 'then', 'else', 'if', 'match', 'with',
                 'at', 'end', 'def', 'theorem', 'open', 'namespace', 'section', 'where', 'deriving', 'instance',
                 'structure', 'class', 'inductive', 'import', 'variable', 'universe', 'example', 'abbrev'}


class Library(Program):
    """A shared library file (`socal-library/1`): symbols, and datatype and function declarations that
    programs select by name (a datatype by its type, a function by its name)."""

    def __init__(self, data, where):
        self.where = where
        self.keys(data, {'format', 'id', 'symbols', 'datatypes', 'functions'}, '')
        if data['format'] != 'socal-library/1':
            self.fail('', 'format is %r, not "socal-library/1"' % (data['format'],))
        if not (isinstance(data['id'], str) and NAME_RE.match(data['id'])):
            self.fail('id', 'not an identifier')
        self.id = data['id']
        # a declaration may carry a "doc" string (emitted as its Lean docstring); it is not part of the program
        self.docs = {}
        bare = {'datatypes': [], 'functions': []}
        for part, key in (('datatypes', 'type'), ('functions', 'name')):
            for i, x in enumerate(self.lst(data[part], part)):
                if not isinstance(x, dict):
                    self.fail('%s/%d' % (part, i), 'not an object')
                x = dict(x)
                doc = x.pop('doc', None)
                if doc is not None and not isinstance(doc, str):
                    self.fail('%s/%d/doc' % (part, i), 'not a string')
                bare[part].append(x)
                if doc:
                    self.docs[(part, x.get(key))] = doc
        self.data = bare
        self.load_symbols(data['symbols'])
        self.check_decls()
        self.datatypes, self.functions = {}, {}
        for i, d in enumerate(bare['datatypes']):
            if d['type'] in self.datatypes:
                self.fail('datatypes/%d' % i, 'the library declares datatype %r twice' % d['type'])
            self.datatypes[d['type']] = d
        for i, f in enumerate(bare['functions']):
            if f['name'] in self.functions:
                self.fail('functions/%d' % i, 'the library declares function %r twice' % f['name'])
            if f['name'] in LEAN_KEYWORDS or f['name'] in ['d' + t for t in self.datatypes] or \
                    any(f['name'] == LEAN_PREFIX[so] + x for so in ('types', 'constructors') for x in self.syms[so]):
                self.fail('functions/%d' % i, 'the Lean name %r of function %r is a keyword or another constant'
                          % (f['name'], f['name']))
            self.functions[f['name']] = f

    def used(self, decl):
        """The library symbols a declaration uses, each in the sort of the position it occupies (the walk of
        the structure check): {sort: {name: id}}."""
        out = {so: {} for so in SORTS}
        check = self.name

        def record(sort, x, path):
            check(sort, x, path)
            out[sort][x] = self.syms[sort][x]
        self.name = record
        try:
            if 'constructors' in decl:
                self.check_datatype(decl, 'selected')
            else:
                self.check_function(decl, 'selected')
        finally:
            del self.name
        return out


class Configuration(Program):
    """A runtime configuration (`socal-configuration/1`): the declarations, functions and bootstrap data of a
    program, with a store, a location map and a term in place of its main expression; `Θ` is not part of
    it (a claim quantifies it).

    The store is the write log in event order, repeated addresses kept. The location map is its own list
    of bindings `[location, cursor]`, independent of the bootstrap: nothing binds the bootstrap location
    unless a binding does (I32). A cursor is written as its root index `n`, `⟨n⟩` with no sub-cursors."""
    ROOTS = ('datatypes', 'functions', 'bootstrap', 'store', 'locations')
    MAIN = 'expression'
    SOURCE = 'configuration'

    def __init__(self, data, where):
        self.where = where
        self.data = data
        self.keys(data, {'format', 'id', 'symbols', 'datatypes', 'functions', 'bootstrap', 'store', 'locations',
                         'expression'}, '')
        if data['format'] != 'socal-configuration/1':
            self.fail('', 'format is %r, not "socal-configuration/1"' % (data['format'],))
        self.id = data['id']
        self.load_symbols(data['symbols'])
        self.check_decls()
        self.check_boot()
        for i, e in enumerate(self.lst(data['store'], 'store')):
            self.event(e, 'store/%d' % i)
        seen = []
        for i, bnd in enumerate(self.lst(data['locations'], 'locations')):
            p = 'locations/%d' % i
            if not (isinstance(bnd, list) and len(bnd) == 2):
                self.fail(p, 'a binding is [location, cursor]')
            self.loc(bnd[0], p + '/0')
            if not is_nat(bnd[1]):
                self.fail(p + '/1', 'a cursor is written as its root index, a natural number')
            if bnd[0] in seen:
                self.fail(p, 'the location %r is bound twice: a location map is a function' % (bnd[0],))
            seen.append(bnd[0])
        self.expr(data['expression'], 'expression')

    def cursors(self):
        """The root indices of the cursors the location map uses, in increasing order."""
        return sorted({bnd[1] for bnd in self.data['locations']})


SOURCE_FORMATS = {'socal-program/1': Program, 'socal-configuration/1': Configuration}


def load_source(data, where):
    """A program or a runtime configuration, by its format."""
    fmt = data.get('format') if isinstance(data, dict) else None
    if fmt not in SOURCE_FORMATS:
        raise FormatError('%s: <top>: format is %r, not one of %s' % (where, fmt, sorted(SOURCE_FORMATS)))
    return SOURCE_FORMATS[fmt](data, where)


REF_KEYS = {'datatypes': 'datatype', 'functions': 'function'}


def assemble(raw, libs, where):
    """A program file with library selections, as the full program and where each part came from.

    Each entry of `datatypes` and `functions` is either a declaration or a selection
    {"library": L, "datatype": τ} / {"library": L, "function": f}; the assembled list keeps the order,
    each selection replaced by the library's declaration (a selection may repeat, as a declaration may).
    The symbol table is the program's own plus the library symbols the selected declarations mention; a
    pair given by both must agree (same name, same id); a name or an id paired differently is an error.
    Returns (data, refs, origin): refs[part][i] = (library, name) for a selection; origin[sort][name] =
    library id for a symbol that only a library provides."""
    def fail(path, msg):
        raise FormatError('%s: %s: %s' % (where, path, msg))
    if not isinstance(raw, dict):
        fail('<top>', 'not an object')
    data = dict(raw)
    refs = {'datatypes': {}, 'functions': {}}
    extra = {so: {} for so in SORTS}
    xorigin = {so: {} for so in SORTS}
    for part, sel in REF_KEYS.items():
        if not isinstance(raw.get(part), list):
            continue
        out = []
        for i, x in enumerate(raw[part]):
            if isinstance(x, dict) and 'library' in x:
                if set(x) != {'library', sel}:
                    fail('%s/%d' % (part, i), 'a selection is {"library": L, "%s": name}' % sel)
                lib = libs.get(x['library'])
                if lib is None:
                    fail('%s/%d' % (part, i), 'library %r is not declared in the manifest (libraries: %s)'
                         % (x['library'], sorted(libs)))
                table = lib.datatypes if part == 'datatypes' else lib.functions
                if x[sel] not in table:
                    fail('%s/%d' % (part, i), 'library %r has no %s %r' % (lib.id, sel, x[sel]))
                decl = table[x[sel]]
                refs[part][i] = (lib.id, x[sel])
                for so, t in lib.used(decl).items():
                    for name, ident in t.items():
                        if xorigin[so].get(name, lib.id) != lib.id:
                            fail('%s/%d' % (part, i), 'the %s %r is provided by libraries %r and %r'
                                 % (so[:-1], name, xorigin[so][name], lib.id))
                        extra[so][name] = ident
                        xorigin[so][name] = lib.id
                out.append(decl)
            else:
                out.append(x)
        data[part] = out
    origin = {so: {} for so in SORTS}
    if isinstance(raw.get('symbols'), dict):
        syms = {}
        for so in SORTS:
            own = raw['symbols'].get(so)
            if not isinstance(own, list):
                syms[so] = own
                continue
            pairs = {e[0]: e[1] for e in own if isinstance(e, list) and len(e) == 2}
            ids = {v: k for k, v in pairs.items()}
            merged = list(own)
            for name, ident in sorted(extra[so].items(), key=lambda kv: kv[1]):
                if name in pairs and pairs[name] != ident:
                    fail('symbols/' + so, '%r is %d here but %d in library %r' % (name, pairs[name], ident,
                                                                                     xorigin[so][name]))
                if ident in ids and ids[ident] != name:
                    fail('symbols/' + so, 'id %d is %r here but %r in library %r' % (ident, ids[ident], name,
                                                                                     xorigin[so][name]))
                if name not in pairs:
                    merged.append([name, ident])
                origin[so][name] = xorigin[so][name]
            syms[so] = merged
        data['symbols'] = syms
    return data, refs, origin


# -------------------------------------------------------------------------------------- emitting

class Emitter:
    """Common emission: exports become definitions; an exported node inside another is named."""

    def __init__(self, prog, cfg, lib=None):
        self.p = prog
        self.cfg = cfg
        # lib: (refs, origin, {library id: its manifest entry}) when the program selects library declarations
        self.lib = lib
        self.libref = {}
        if lib and any(lib[0].values()):
            for part, table in lib[0].items():
                for i, (lid, name) in table.items():
                    self.libref[id(prog.data[part][i])] = (lid, name, part)
        # an optional per-prover renumbering of symbols, to keep an existing encoding: it must be a
        # bijection within each sort (distinct ids after overriding), naming only declared symbols
        for sort, table in cfg.get('ids', {}).items():
            if sort not in SORTS or not all(x in prog.syms[sort] for x in table):
                raise FormatError('%s: manifest ids: %s names an undeclared symbol' % (prog.where, sort))
            if lib and any(x in lib[1].get(sort, {}) for x in table):
                raise FormatError('%s: manifest ids: %s renumbers a symbol a library provides; the library fixes '
                                  'its ids' % (prog.where, sort))
            final = dict(prog.syms[sort]); final.update(table)
            if len(set(final.values())) != len(final):
                raise FormatError('%s: manifest ids: the %s renumbering is not injective' % (prog.where, sort))
        for src in sf_sources(cfg):
            for sort, names in src.get('except', {}).items():
                if any(x not in prog.syms.get(sort, {}) for x in names):
                    raise FormatError('%s: symbols_from except: %s names a symbol the program does not declare'
                                      % (prog.where, sort))
        self.exports = []        # (name, kind, node, path)
        for ent in cfg['exports']:
            name, path = ent[0], ent[1]
            kind, node = prog.node(path)
            if len(ent) == 3:
                form = node[0] if kind in ('expr', 'clause') else kind
                if form != ent[2]:
                    raise FormatError('%s: export %r at %r is a %s, the manifest expects a %s; the program changed '
                                      'shape: update the export paths' % (prog.where, name, path, form, ent[2]))
            if self.libref and (id(node) in self.libref or any(
                    path.startswith('functions/%d/' % i) for i in lib[0]['functions'])):
                raise FormatError('%s: export %r at %r is part of a library declaration; name it in the library'
                                  % (prog.where, name, path))
            self.exports.append((name, kind, node, path))
        if isinstance(prog, Configuration):
            clash = {'c%d' % n for n in prog.cursors()} & {x[0] for x in self.exports}
            if clash:
                raise FormatError('%s: export %s has the name of a generated cursor (c<n>); rename the export'
                                  % (prog.where, sorted(clash)[0]))

    def ref(self, node):
        for name, _, n, _ in self.exports:
            if n is node:
                return name
        return None

    def references(self):
        """The exports that name an existing declaration by its full name (Lean only): [(name, kind)]."""
        return [(name, kind) for name, kind, _, _ in self.exports if '.' in name]

    def sym(self, sort, x):
        raise NotImplementedError


class Lean(Emitter):
    def sym(self, sort, x):
        return LEAN_PREFIX[sort] + x

    def lib_cfg(self, lid):
        return self.lib[2][lid]['lean']

    def lib_origin(self, sort, x):
        return self.lib[1][sort].get(x) if self.lib else None

    def decl_ref(self, node):
        """The Lean name of a selected library declaration, or None."""
        r = self.libref.get(id(node))
        if not r:
            return None
        lid, name, part = r
        return '%s.%s' % (self.lib_cfg(lid)['namespace'], ('d' + name) if part == 'datatypes' else name)

    def loc(self, l):
        a, r = self.sym('atoms', l[0]), self.sym('regions', l[1])
        if not l[2]:
            return 'Loc.root %s %s' % (a, r) if self.cfg['loc'] == 'root' else '⟨%s, ⟨%s, []⟩⟩' % (a, r)
        keys = ', '.join('⟨%s, %d⟩' % (self.sym('constructors', k), j) for k, j in l[2])
        return '⟨%s, ⟨%s, [%s]⟩⟩' % (a, r, keys)

    def ploc(self, l):
        s = self.loc(l)
        return '(%s)' % s if s.startswith('Loc.root') else s

    def lty(self, t):
        return '⟨%s, %s⟩' % (self.sym('types', t[0]), self.loc(t[1]))

    def val(self, v):
        return '.var %s' % self.sym('variables', v[1]) if v[0] == 'var' else '.locval (%s)' % self.loc(v[1])

    def locexpr(self, le):
        t = le[0]
        if t == 'start':
            return '.start %s %s' % (self.sym('regions', le[1]), self.sym('types', le[2]))
        if t == 'advanceTags':
            return '.advTags %s %s' % (self.ploc(le[1]), self.sym('constructors', le[2]))
        if t == 'after':
            return '.after %s' % self.lty(le[1])
        return '.advField %s %s %d %s' % (self.ploc(le[1]), self.sym('constructors', le[2]), le[3],
                                          self.lty(le[4]))

    def pat(self, c, ind):
        r = self.ref(c)
        if r:
            return r
        bs = ', '.join('(%s, %s)' % (self.sym('variables', x), self.lty(t)) for x, t in c[2])
        return '.mk %s [%s]\n%s(%s)' % (self.sym('constructors', c[1]), bs, ' ' * (ind + 2),
                                         self.expr(c[3], ind + 2))

    def clauses(self, cs, ind):
        r = self.ref(cs)
        if r:
            return r
        sep = ',\n' + ' ' * (ind + 1)
        return '[' + sep.join(self.pat(c, ind + 1) for c in cs) + ']'

    def expr(self, e, ind=2, top=False):
        r = None if top else self.ref(e)
        if r:
            return r
        t, sp = e[0], ' ' * (ind + 2)
        if t == 'val':
            return '.val (%s)' % self.val(e[1])
        if t == 'app':
            return '.app %s [%s] [%s]' % (self.sym('variables', e[1]), ', '.join(self.loc(l) for l in e[2]),
                                          ', '.join(self.val(v) for v in e[3]))
        if t == 'data':
            return '.datacon %s %s [%s]' % (self.sym('constructors', e[1]), self.ploc(e[2]),
                                            ', '.join(self.val(v) for v in e[3]))
        if t == 'let':
            return '.letE %s %s (%s)\n%s(%s)' % (self.sym('variables', e[1]), self.lty(e[2]),
                                                 self.expr(e[3], ind + 2), sp, self.expr(e[4], ind + 2))
        if t == 'letloc':
            return '.letloc %s (%s)\n%s(%s)' % (self.ploc(e[1]), self.locexpr(e[2]), sp, self.expr(e[3], ind + 2))
        if t == 'letregion':
            return '.letregion %s %s\n%s(%s)' % (self.sym('regions', e[1]), self.sym('types', e[2]), sp,
                                                 self.expr(e[3], ind + 2))
        return '.case (%s)\n%s%s' % (self.val(e[1]), sp, self.clauses(e[2], ind + 2))

    def scheme(self, s):
        r = self.ref(s)
        if r:
            return r
        q = ', '.join('(%s, %s)' % (self.sym('atoms', a), self.sym('regions', b)) for a, b in s['quantified'])
        return '⟨[%s], [%s], %s⟩' % (q, ', '.join(self.lty(t) for t in s['arguments']), self.lty(s['result']))

    def fundecl(self, f):
        r = self.ref(f) or self.decl_ref(f)
        if r:
            return r
        return '⟨%s, %s, [%s],\n    %s⟩' % (self.sym('variables', f['name']), self.scheme(f['scheme']),
                                         ', '.join(self.sym('variables', x) for x in f['parameters']),
                                         self.expr(f['body'], 4))

    def decls(self):
        r = self.ref(self.p.data['datatypes'])
        if r:
            return r
        return '[' + ', '.join(self.decl_ref(d) or self.datadecl(d) for d in self.p.data['datatypes']) + ']'

    def datadecl(self, d):
        return '⟨%s, [%s]⟩' % (self.sym('types', d['type']), ', '.join(
            '(%s, [%s])' % (self.sym('constructors', k), ', '.join(self.sym('types', t) for t in ts))
            for k, ts in d['constructors']))

    def definition(self, name, kind, node):
        ty, body = self.typed(kind, node)
        sep = ' ' if kind in ('datatypes', 'bootstrap', 'program', 'functions', 'store', 'locations') else '\n  '
        return 'def %s : %s :=%s%s' % (name, ty, sep, body)

    def typed(self, kind, node):
        """The Lean type and the term of an exported part (the part itself, not its own export name)."""
        d = self.p.data
        if kind == 'datatypes':
            return 'Decls', self.decls_body()
        if kind == 'bootstrap':
            b = d['bootstrap']
            return 'Boot', '⟨%s, %s, %s⟩' % (self.sym('regions', b['region']), self.sym('atoms', b['atom']),
                                            self.sym('types', b['type']))
        if kind == 'program':
            funs = ', '.join(self.fundecl(f) for f in d['functions'])
            return 'Program', '⟨%s, [%s], %s⟩' % (self.decls(), funs, self.expr(d['main']))
        if kind == 'functions':
            return 'List FunDecl', '[%s]' % ', '.join(self.fundecl(f) for f in d['functions'])
        if kind == 'store':
            return 'Store', '[%s]' % ', '.join(self.event(e) for e in d['store'])
        if kind == 'locations':
            # the map as updates of the empty map, one per binding in order (the locations are distinct)
            m = '(fun _ => none)'
            for l, c in d['locations']:
                m = 'Function.update %s %s (some %s)' % (m if m.startswith('(') else '(%s)' % m, self.ploc(l),
                                                         self.cursor(c))
            return 'MEnv', m[1:-1] if m.startswith('(') else m
        if kind == 'fundecl':
            return 'FunDecl', self.fundecl_body(node)
        if kind == 'scheme':
            return 'Scheme', self.scheme_body(node)
        if kind == 'clauses':
            return 'List Pat', self.clauses_body(node)
        if kind == 'clause':
            return 'Pat', self.pat_body(node)
        return 'Expr', self.expr(node, 2, top=True)

    def event(self, e):
        keys = ', '.join('⟨%s, %d⟩' % (self.sym('constructors', k), j) for k, j in e[1])
        return '(⟨⟨%s, [%s]⟩, %d⟩, %s)' % (self.sym('regions', e[0]), keys, e[2], self.sym('constructors', e[3]))

    @staticmethod
    def cursor(n):
        """The name of the cursor `⟨n⟩` (no sub-cursors) a configuration module defines."""
        return 'c%d' % n

    # bodies: the node itself, not its own export name
    def decls_body(self):
        saved, self.exports = self.exports, [x for x in self.exports if x[1] != 'datatypes']
        try:
            return self.decls()
        finally:
            self.exports = saved

    def without(self, node, fn):
        saved, self.exports = self.exports, [x for x in self.exports if x[2] is not node]
        try:
            return fn()
        finally:
            self.exports = saved

    def fundecl_body(self, f):
        return self.without(f, lambda: self.fundecl(f))

    def scheme_body(self, s):
        return self.without(s, lambda: self.scheme(s))

    def clauses_body(self, cs):
        return self.without(cs, lambda: self.clauses(cs, 2))

    def pat_body(self, c):
        return self.without(c, lambda: self.pat(c, 2))

    def shared(self, sort, x=None):
        """The namespace that defines this symbol, or None: generated here. It is the first source of the
        manifest's `symbols_from` that lists the sort and does not name the symbol among the sort's `except`
        names."""
        src = self.source(sort, x)
        return src['namespace'] if src else None

    def source(self, sort, x):
        for src in sf_sources(self.cfg):
            if sort in src['sorts'] and x not in src.get('except', {}).get(sort, []):
                return src
        return None

    def symbol_names(self):
        """The full names of the symbols this module defines itself."""
        ns = self.cfg['namespace']
        names = []
        for sort in SORTS:
            ids = dict(self.p.syms[sort]); ids.update(self.cfg.get('ids', {}).get(sort, {}))
            names += ['%s.%s' % (ns, self.sym(sort, x)) for x in ids
                      if not self.lib_origin(sort, x) and not self.shared(sort, x)]
        return names

    def local_names(self):
        """The full names this module declares: its own symbols, its exports (not the references), its listing."""
        ns = self.cfg['namespace']
        names = []
        for sort in SORTS:
            ids = dict(self.p.syms[sort]); ids.update(self.cfg.get('ids', {}).get(sort, {}))
            names += ['%s.%s' % (ns, self.sym(sort, x)) for x in ids
                      if not self.lib_origin(sort, x) and not self.shared(sort, x)]
        names += ['%s.%s' % (ns, name) for name, _, _, _ in self.exports if '.' not in name]
        if isinstance(self.p, Configuration):
            names += ['%s.%s' % (ns, self.cursor(n)) for n in self.p.cursors()]
        if 'listing' in self.cfg:
            names.append('%s.%s' % (ns, self.cfg['listing']))
        return names

    def qname(self, sort, x):
        """A symbol's full Lean name."""
        lid = self.lib_origin(sort, x)
        if lid:
            c = self.lib_cfg(lid)
            return '%s.%s' % (c['namespace'] if sort in ('types', 'constructors') else c['names_namespace'],
                              self.sym(sort, x))
        return '%s.%s' % (self.shared(sort, x) or self.cfg['namespace'], self.sym(sort, x))

    def render(self, src):
        ns = self.cfg['namespace']
        out = ['/-', 'GENERATED by mechanization/tools/examples.py from %s; do not edit.' % src,
               'Edit the %s file and run `%s`.' % (self.p.SOURCE, REGEN), '-/', 'import SoCal.StaticDefs']
        for m in [s['module'] for s in sf_sources(self.cfg)] + getattr(self, 'ref_imports', []):
            if 'import %s' % m not in out:
                out.append('import %s' % m)
        used_libs = sorted({lid for t in (self.lib[1].values() if self.lib else []) for lid in t.values()})
        for lid in used_libs:
            out.append('import %s' % self.lib_cfg(lid)['file'][:-5].replace('/', '.'))
        out += ['', 'namespace %s' % ns, '', 'open SoCal' + ''.join(
            ' %s %s' % (self.lib_cfg(lid)['namespace'], self.lib_cfg(lid)['names_namespace']) for lid in used_libs), '']
        pins = {}
        for sort in SORTS:
            ids = dict(self.p.syms[sort]); ids.update(self.cfg.get('ids', {}).get(sort, {}))
            for x, i in sorted(ids.items(), key=lambda kv: (kv[1], kv[0])):
                if self.lib_origin(sort, x):
                    continue
                if self.shared(sort, x):
                    pins.setdefault(self.shared(sort, x), []).append((self.sym(sort, x), LEAN_TYPE[sort], i))
                else:
                    out.append('def %s : %s := ⟨%d⟩' % (self.sym(sort, x), LEAN_TYPE[sort], i))
        for space in [s['namespace'] for s in sf_sources(self.cfg)]:
            if space not in pins:
                continue
            # symbols defined by an imported module: used by name, each checked to have the program file's id
            out += ['', '-- the symbols of %s used by this program, with the ids of the program file' % space,
                    'open %s (%s)' % (space, ' '.join(n for n, _, _ in pins[space]))]
            out += ['example : %s = (⟨%d⟩ : %s) := rfl' % (n, i, t) for n, t, i in pins[space]]
        if isinstance(self.p, Configuration) and self.p.cursors():
            # the cursors of the location map: a root index, no sub-cursors
            out += [''] + ['def %s : Cursor := .mk %d fun _ => none' % (self.cursor(n), n) for n in self.p.cursors()]
        out.append('')
        out += self.export_lines()
        if 'listing' in self.cfg:
            # the page's listing as Lean strings, for a proof module that checks Lean's printer against it
            lines = listing(self.p)
            if any('"' in l or '\\' in l for l in lines):
                raise FormatError('%s: the listing has a character Lean strings would escape' % self.p.where)
            out += ['/-- The listing of the program page, line by line (generated with it). -/',
                    'def %s : List String := [' % self.cfg['listing']]
            out += ['  "%s"%s' % (l, ',' if i < len(lines) - 1 else ']') for i, l in enumerate(lines)]
            out += ['']
        out += ['end %s' % ns]
        return '\n'.join(out) + '\n'


    def export_lines(self):
        """The exported parts: a definition each, or for a reference an `rfl` check against it."""
        out = []
        for name, kind, node, _ in ordered(self.exports):
            if '.' in name:
                # a reference: the existing declaration stands for this part, checked equal to it
                ty, body = self.typed(kind, node)
                out += ['-- this part of the program is the existing declaration %s' % name,
                        'example : %s =\n    (%s : %s) := rfl' % (name, body, ty), '']
            else:
                out += [self.definition(name, kind, node), '']
        return out


def render_module(mod, group):
    """A shared module: the programs of several entries in one Lean file and namespace, in the order the
    module lists them. Each symbol is defined once (the programs must give it one id); each entry's
    exports follow under a comment naming it. A part two programs share is exported by the first and
    named by the later ones as a reference (checked by `rfl`)."""
    ns = mod['lean']['namespace']
    out = ['/-', 'GENERATED by mechanization/tools/examples.py from the program files of the shared module '
           '`%s`; do not edit.' % mod['id']]
    out += ['  %s: %s' % (ex['id'], src) for ex, src, _ in group]
    out += ['Edit the program files and run `%s`.' % REGEN, '-/', 'import SoCal.StaticDefs']
    own = lean_module(mod['lean'])
    for _, _, em in group:
        for m in getattr(em, 'ref_imports', []):
            if m != own and 'import %s' % m not in out:
                out.append('import %s' % m)
    out += ['', 'namespace %s' % ns, '', 'open SoCal', '']
    syms = {}
    for ex, _, em in group:
        for sort in SORTS:
            for x, i in em.p.syms[sort].items():
                prev = syms.setdefault(sort, {}).setdefault(x, (i, ex['id']))
                if prev[0] != i:
                    raise FormatError('%s: module %s: the %s %r is %d in %s and %d in %s; the programs of a shared '
                                      'module give each symbol one id' % (rel(MANIFEST), mod['id'], sort[:-1], x,
                                                                          prev[0], prev[1], i, ex['id']))
    for sort in SORTS:
        byid = {}
        for x, (i, owner) in syms.get(sort, {}).items():
            if byid.setdefault(i, x) != x:
                raise FormatError('%s: module %s: the %s id %d names both %r and %r; the programs of a shared module '
                                  'name each id once' % (rel(MANIFEST), mod['id'], sort[:-1], i, byid[i], x))
        for x, (i, _) in sorted(syms.get(sort, {}).items(), key=lambda kv: (kv[1][0], kv[0])):
            out.append('def %s : %s := ⟨%d⟩' % (LEAN_PREFIX[sort] + x, LEAN_TYPE[sort], i))
    for ex, src, em in group:
        out += ([] if out[-1] == '' else ['']) + ['-- %s (%s)' % (ex['id'], src), '']
        out += em.export_lines()
    out += ['end %s' % ns]
    return '\n'.join(out) + '\n'


def render_library(lib, cfg, src):
    """The Lean module of a library: its type and constructor symbols and its declarations in the
    library's namespace (the names `d<Type>` and each function's name), its other symbols in the names
    namespace (a child of it)."""
    ns, names = cfg['namespace'], cfg['names_namespace']
    em = Lean(lib, {'namespace': ns, 'loc': 'root', 'exports': []})
    out = ['/-', 'GENERATED by mechanization/tools/examples.py from %s; do not edit.' % src,
           'Edit the library file and run `%s`.' % REGEN, '-/', 'import SoCal.StaticDefs', '',
           'namespace %s' % ns, '', 'open SoCal', '']
    for sort in ('types', 'constructors'):
        for x, i in sorted(lib.syms[sort].items(), key=lambda kv: (kv[1], kv[0])):
            out.append('def %s : %s := ⟨%d⟩' % (em.sym(sort, x), LEAN_TYPE[sort], i))
    child = names[len(ns) + 1:]
    out += ['', '/-! The atoms, regions and variables of the declarations below. -/', '', 'namespace %s' % child, '']
    for sort in ('regions', 'atoms', 'variables'):
        for x, i in sorted(lib.syms[sort].items(), key=lambda kv: (kv[1], kv[0])):
            out.append('def %s : %s := ⟨%d⟩' % (em.sym(sort, x), LEAN_TYPE[sort], i))
    out += ['', 'end %s' % child, '', 'open %s' % child, '']
    for d in lib.data['datatypes']:
        doc = lib.docs.get(('datatypes', d['type']))
        if doc:
            out.append('/-- %s -/' % doc)
        out += ['def d%s : DataDecl := %s' % (d['type'], em.datadecl(d)), '']
    for f in lib.data['functions']:
        doc = lib.docs.get(('functions', f['name']))
        if doc:
            out.append('/-- %s -/' % doc)
        out += ['def %s : FunDecl :=\n  %s' % (f['name'], em.fundecl(f)), '']
    out += ['end %s' % ns]
    return '\n'.join(out) + '\n'


class Rocq(Emitter):
    def sym(self, sort, x):
        ids = self.cfg.get('ids', {}).get(sort, {})
        return '(%s %d)' % (ROCQ_CTOR[sort], ids.get(x, self.p.syms[sort][x]))

    def loc(self, l):
        a, r = self.sym('atoms', l[0]), self.sym('regions', l[1])
        if not l[2] and self.cfg['loc'] == 'loc_root':
            return '(loc_root %s %s)' % (a, r)
        keys = '; '.join('MkKey %s %d' % (self.sym('constructors', k), j) for k, j in l[2])
        return '(MkLoc %s (MkPos %s [%s]))' % (a, r, keys)

    def lty(self, t):
        return '(MkLTy %s %s)' % (self.sym('types', t[0]), self.loc(t[1]))

    def val(self, v):
        return '(VVar %s)' % self.sym('variables', v[1]) if v[0] == 'var' else '(VLoc %s)' % self.loc(v[1])

    def locexpr(self, le):
        t = le[0]
        if t == 'start':
            return '(LStart %s %s)' % (self.sym('regions', le[1]), self.sym('types', le[2]))
        if t == 'advanceTags':
            return '(LAdvTags %s %s)' % (self.loc(le[1]), self.sym('constructors', le[2]))
        if t == 'after':
            return '(LAfter %s)' % self.lty(le[1])
        return '(LAdvField %s %s %d %s)' % (self.loc(le[1]), self.sym('constructors', le[2]), le[3],
                                           self.lty(le[4]))

    def pat(self, c, ind):
        r = self.ref(c)
        if r:
            return r
        bs = '; '.join('(%s, %s)' % (self.sym('variables', x), self.lty(t)) for x, t in c[2])
        return '(PClause %s [%s]\n%s%s)' % (self.sym('constructors', c[1]), bs, ' ' * (ind + 2),
                                            self.expr(c[3], ind + 2))

    def clauses(self, cs, ind):
        r = self.ref(cs)
        if r:
            return r
        return '[' + (';\n' + ' ' * (ind + 1)).join(self.pat(c, ind + 1) for c in cs) + ']'

    def expr(self, e, ind=2, top=False):
        r = None if top else self.ref(e)
        if r:
            return r
        t, sp = e[0], ' ' * (ind + 2)
        if t == 'val':
            return '(EVal %s)' % self.val(e[1])
        if t == 'app':
            return '(EApp %s [%s] [%s])' % (self.sym('variables', e[1]), '; '.join(self.loc(l) for l in e[2]),
                                            '; '.join(self.val(v) for v in e[3]))
        if t == 'data':
            return '(EData %s %s [%s])' % (self.sym('constructors', e[1]), self.loc(e[2]),
                                           '; '.join(self.val(v) for v in e[3]))
        if t == 'let':
            return '(ELet %s %s %s\n%s%s)' % (self.sym('variables', e[1]), self.lty(e[2]),
                                              self.expr(e[3], ind + 2), sp, self.expr(e[4], ind + 2))
        if t == 'letloc':
            return '(ELetLoc %s %s\n%s%s)' % (self.loc(e[1]), self.locexpr(e[2]), sp, self.expr(e[3], ind + 2))
        if t == 'letregion':
            return '(ELetRegion %s %s\n%s%s)' % (self.sym('regions', e[1]), self.sym('types', e[2]), sp,
                                                 self.expr(e[3], ind + 2))
        return '(ECase %s\n%s%s)' % (self.val(e[1]), sp, self.clauses(e[2], ind + 2))

    def scheme(self, s):
        r = self.ref(s)
        if r:
            return r
        q = '; '.join('(%s, %s)' % (self.sym('atoms', a), self.sym('regions', b)) for a, b in s['quantified'])
        return '(MkScheme [%s] [%s] %s)' % (q, '; '.join(self.lty(t) for t in s['arguments']),
                                            self.lty(s['result']))

    def fundecl(self, f):
        r = self.ref(f)
        if r:
            return r
        return '(MkFunDecl %s %s [%s]\n    %s)' % (self.sym('variables', f['name']), self.scheme(f['scheme']),
                                                '; '.join(self.sym('variables', x) for x in f['parameters']),
                                                self.expr(f['body'], 4))

    def decls(self):
        r = self.ref(self.p.data['datatypes'])
        if r:
            return r
        return '[' + '; '.join('MkDataDecl %s [%s]' % (self.sym('types', d['type']), '; '.join(
            '(%s, [%s])' % (self.sym('constructors', k), '; '.join(self.sym('types', t) for t in ts))
            for k, ts in d['constructors'])) for d in self.p.data['datatypes']) + ']'

    without = Lean.without

    def definition(self, name, kind, node):
        d = self.p.data
        if kind == 'datatypes':
            return 'Definition %s : Decls := %s.' % (name, self.without(d['datatypes'], self.decls))
        if kind == 'bootstrap':
            b = d['bootstrap']
            return 'Definition %s : Boot := MkBoot %s %s %s.' % (
                name, self.sym('regions', b['region']), self.sym('atoms', b['atom']), self.sym('types', b['type']))
        if kind == 'program':
            funs = '; '.join(self.fundecl(f) for f in d['functions'])
            return 'Definition %s : Top := MkTop %s [%s] %s.' % (name, self.decls(), funs, self.expr(d['main']))
        if kind == 'fundecl':
            return 'Definition %s : FunDecl :=\n  %s.' % (name, self.without(node, lambda: self.fundecl(node)))
        if kind == 'scheme':
            return 'Definition %s : Scheme :=\n  %s.' % (name, self.without(node, lambda: self.scheme(node)))
        if kind == 'clauses':
            return 'Definition %s : list Pat :=\n  %s.' % (name, self.without(node, lambda: self.clauses(node, 2)))
        if kind == 'clause':
            return 'Definition %s : Pat :=\n  %s.' % (name, self.without(node, lambda: self.pat(node, 2)))
        return 'Definition %s : Expr :=\n  %s.' % (name, self.expr(node, 2, top=True))

    def render(self, src):
        out = ['(** GENERATED by mechanization/tools/examples.py from %s; do not edit.' % src,
               '    Edit the program file and run [%s]. *)' % REGEN.replace('[', '').replace(']', ''),
               '', 'From stdpp Require Import prelude.',
               'From SoCal Require Import Base Regions Syntax Admission.', '']
        for name, kind, node, _ in ordered(self.exports):
            out += [self.definition(name, kind, node), '']
        return '\n'.join(out).rstrip('\n') + '\n'


def ordered(exports):
    """Definitions before their users: deeper parts first, the whole program last."""
    rank = {'scheme': 0, 'clause': 1, 'clauses': 2, 'expr': 3, 'fundecl': 4, 'datatypes': 5, 'bootstrap': 5,
            'functions': 5, 'store': 5, 'locations': 5, 'program': 6}

    def key(x):
        name, kind, node, path = x
        depth = path.count('/') + path.count('cont')
        return (rank[kind] if kind in ('fundecl', 'datatypes', 'bootstrap', 'program', 'functions', 'store',
                                       'locations') else 0, -depth, rank[kind], path)
    return sorted(exports, key=key)


# -------------------------------------------------------------------------------------- listings

def listing(prog):
    d = prog.data

    def loc(l):
        if not l[2]:
            return '%s^%s' % (l[0], l[1])
        return '%s^{%s%s}' % (l[0], l[1], ''.join('.(%s,%d)' % (k, j) for k, j in l[2]))

    def lty(t):
        return '%s@%s' % (t[0], loc(t[1]))

    def val(v):
        return v[1] if v[0] == 'var' else 'locval(%s)' % loc(v[1])

    def locexpr(le):
        t = le[0]
        if t == 'start':
            return 'start %s : %s' % (le[1], le[2])
        if t == 'advanceTags':
            return 'advanceTags %s for %s' % (loc(le[1]), le[2])
        if t == 'after':
            return 'after %s' % lty(le[1])
        return 'advanceField %s (%s,%d) beyond %s' % (loc(le[1]), le[2], le[3], lty(le[4]))

    def expr(e):
        t = e[0]
        if t == 'val':
            return [val(e[1])]
        if t == 'app':
            return ['%s [%s] [%s]' % (e[1], ', '.join(loc(l) for l in e[2]), ', '.join(val(v) for v in e[3]))]
        if t == 'data':
            return ['%s %s [%s]' % (e[1], loc(e[2]), ', '.join(val(v) for v in e[3]))]
        if t == 'let':
            b = expr(e[3])
            if len(b) == 1:
                return ['let %s : %s = %s in' % (e[1], lty(e[2]), b[0])] + expr(e[4])
            return ['let %s : %s =' % (e[1], lty(e[2]))] + ['  ' + s for s in b] + ['in'] + expr(e[4])
        if t == 'letloc':
            return ['letloc %s = %s in' % (loc(e[1]), locexpr(e[2]))] + expr(e[3])
        if t == 'letregion':
            return ['letregion %s : %s in' % (e[1], e[2])] + expr(e[3])
        out = ['case %s of' % val(e[1]) + ('' if e[2] else ' {}')]   # an empty clause list is shown as `{}`
        for i, c in enumerate(e[2]):
            head = ('  ' if i == 0 else '| ') + c[1] + (
                ' (%s)' % ', '.join('%s : %s' % (x, lty(t)) for x, t in c[2]) if c[2] else '') + ' ->'
            b = expr(c[3])
            out += [head + ' ' + b[0]] if len(b) == 1 else [head] + ['    ' + s for s in b]
        return out

    # a datatype with no constructors (I24) is shown as `data Void`, with no `=`
    lines = [('data %s = %s' % (dd['type'], ' | '.join(' '.join([k] + ts) for k, ts in dd['constructors']))
              if dd['constructors'] else 'data %s' % dd['type']) for dd in d['datatypes']]
    for f in d['functions']:
        s = f['scheme']
        lines.append('%s : forall %s. %s ;' % (f['name'], ', '.join('%s^%s' % (a, r) for a, r in s['quantified']),
                                              ' -> '.join(lty(t) for t in s['arguments'] + [s['result']])))
        lines.append(' '.join([f['name']] + f['parameters']) + ' =')
        lines += ['  ' + s for s in expr(f['body'])]
    b = d['bootstrap']
    lines.append('bootstrap (%s, %s, %s)' % (b['region'], b['atom'], b['type']))
    if isinstance(prog, Configuration):
        # the runtime state: the write log in event order (`ε` when empty), the location map's bindings
        # as given (the bootstrap location only if a binding names it), and the term
        evs = ['%s[%d] ↦ %s' % (pos_text(e[0], e[1]), e[2], e[3]) for e in d['store']]
        lines.append('S = [%s]' % ', '.join(evs) if evs else 'S = ε')
        lines.append('M = {%s}' % ', '.join('%s ↦ ⟨%d⟩' % (loc(l), c) for l, c in d['locations']))
        t = expr(d['expression'])
        lines += ['e = ' + t[0]] if len(t) == 1 else ['e ='] + ['  ' + s for s in t]
        return lines
    lines.append('main')
    lines += ['  ' + s for s in expr(d['main'])]
    return lines


def pos_text(region, path):
    """A position `R.π` as listings print it (`R.ε` at the root)."""
    return '%s.%s' % (region, '.'.join('(%s,%d)' % (k, j) for k, j in path) or 'ε')


def with_listing(page_text, ident, lines, page, variant=None, source=None):
    """The listing block of an example, or of one variant of it (labelled with its name and id)."""
    source = source or '%s.program.json' % ident
    what = 'configuration' if source.endswith('.configuration.json') else 'program'
    begin, end = '<!-- listing:begin %s -->' % ident, '<!-- listing:end %s -->' % ident
    if page_text.count(begin) != 1 or page_text.count(end) != 1:
        raise FormatError('%s: needs exactly one %r and one %r line' % (page, begin, end))
    a = page_text.index(begin) + len(begin)
    b = page_text.index(end)
    label = '\nVariant `%s` (%s `%s`):\n' % (variant, what, ident) if variant else ''
    block = ('\n<!-- generated by mechanization/tools/examples.py from %s; do not edit -->\n'
             '<a id="listing-%s"></a>\n%s\n```\n%s\n```\n' % (source, anchor(ident), label, '\n'.join(lines)))
    return page_text[:a] + block + page_text[b:]


# ---------------------------------------------------------------------------------------- claims

KINDS = ('admission', 'execution', 'run', 'read-back', 'type-safety', 'rejection')
KIND_KEYS = {'admission': set(), 'execution': {'steps', 'final_store', 'result'},
             'run': {'steps', 'final_store'}, 'read-back': {'result'},
             'type-safety': set(), 'rejection': {'predicate', 'bootstrap'}}
# optional data keys: an execution may also state facts about its whole final store
KIND_OPTIONAL = {'execution': {'whole_store'}, 'rejection': {'excluded_type'}}
KIND_TITLE = {'admission': 'admission', 'execution': 'execution (run with result)', 'run': 'run (standalone)',
              'read-back': 'read-back (standalone)',
              'type-safety': 'type safety', 'rejection': 'rejection'}
def kind_title(cl):
    """The claim's kind as the catalog names it (an execution with whole_store says so)."""
    if cl['kind'] == 'execution' and 'whole_store' in cl:
        return 'execution (run with result, whole store)'
    return KIND_TITLE[cl['kind']]


# the rejection predicates with a statement shape, by bootstrap scope: `every` quantifies the bootstrap in
# the shape (the program alone is named), `except-type` at every bootstrap whose type is not the claim's
# `excluded_type` (the program and that datatype are named), `fixed` states it at the program's own bootstrap, `none` is a
# property of the datatype declarations alone (the generated declaration list is named); each prover's
# shape, None where that prover has none
REJECTIONS = {('not-typable', 'except-type'): {'lean': 'SoCal.Examples.Claim.UntypableUnlessType', 'rocq': None},
              ('not-typable', 'every'): {'lean': 'SoCal.Examples.Claim.UntypableEvery', 'rocq': 'ClaimUntypableEvery'},
              ('not-typable', 'fixed'): {'lean': 'SoCal.Examples.Claim.UntypableAt', 'rocq': None},
              ('ill-formed-datatypes', 'none'): {'lean': 'SoCal.Examples.Claim.IllFormedDatatypes', 'rocq': None},
              ('not-singly-bound', 'fixed'): {'lean': 'SoCal.Examples.Claim.NotSinglyBound', 'rocq': None},
              ('not-singly-bound-only', 'fixed'): {'lean': 'SoCal.Examples.Claim.NotSinglyBoundOnly', 'rocq': None},
              ('undeclared-annotations-only', 'fixed'): {'lean': 'SoCal.Examples.Claim.UndeclaredOnly',
                                                         'rocq': None},
              ('inconsistent-annotations-only', 'fixed'): {'lean': 'SoCal.Examples.Claim.InconsistentOnly',
                                                           'rocq': None},
              # a runtime configuration (a configuration source, not a program): `Θ` and `τ` are
              # quantified in the shape, everything else is the generated configuration's
              ('ill-formed-configuration', 'fixed'): {'lean': 'SoCal.Examples.Claim.IllFormedConfig', 'rocq': None}}
# the predicates about a runtime configuration; every other predicate is about a program
CONFIG_PREDICATES = {'ill-formed-configuration'}
REJECTION_TEXT = {
    'not-typable': 'the program of the generated listing has no T-Program derivation (`not-typable`)',
    'ill-formed-datatypes': 'the datatype declarations of the generated listing are not well formed: `⊢data` '
                            '(`WfDecl`) fails for them (`ill-formed-datatypes`)',
    'not-singly-bound': '`SinglyBound` (def:singlybound) fails for the program of the generated listing '
                        '(`not-singly-bound`; nothing is claimed about the other admission conditions)',
    'not-singly-bound-only': '`SinglyBound` fails for the program of the generated listing, and only it: '
                             '`ConsistentAnnotations`, `DeclaredAnnotations` and a T-Program derivation hold '
                             '(`not-singly-bound-only`)',
    'undeclared-annotations-only': '`DeclaredAnnotations` fails for the program of the generated listing, and only '
                                   'it: `ConsistentAnnotations`, `SinglyBound` and a T-Program derivation hold '
                                   '(`undeclared-annotations-only`)',
    'inconsistent-annotations-only': '`ConsistentAnnotations` fails for the program of the generated listing, and '
                                     'only it: `DeclaredAnnotations`, `SinglyBound` and a T-Program derivation hold '
                                     '(`inconsistent-annotations-only`)',
    'ill-formed-configuration': 'no `Θ` and no result type `τ` make the runtime configuration of the generated '
                                'listing well formed: `⊢ ⟨Θ; S; M; e⟩ : τ` (`CfgWF`, def:cfgwf) fails at every `Θ` '
                                'and `τ` (`ill-formed-configuration`)'}
PROVERS = ('lean', 'rocq')
DECL_RE = {'lean': r'(?:theorem|lemma|def|abbrev|noncomputable def|instance|structure|inductive)\s+%s(?![\w\'.])',
           'rocq': r'(?:Theorem|Lemma|Corollary|Definition|Fact|Proposition|Example|Remark)\s+%s(?![\w\'])'}


def module_source(prover, module, mech=None):
    """The source file of a Lean or Rocq module named by its full module path."""
    mech = mech or MECH
    return os.path.join(mech, prover, *module.split('.')) + ('.lean' if prover == 'lean' else '.v')


def check_claims(c, where, ident, prog, ex, mech=None):
    """Structure of a claims file; each evidence link is checked to name a declaration of its module.

    That the declaration states the claim is checked by the provers (the generated Claims modules)."""
    def fail(msg):
        raise FormatError('%s: %s' % (where, msg))
    if not isinstance(c, dict) or c.get('format') != 'socal-claims/2':
        fail('format is not "socal-claims/2"')
    if set(c) != {'format', 'id', 'classification', 'claims', 'illustrations'}:
        fail('the keys are format, id, classification, claims, illustrations')
    if c['id'] != ident:
        fail('id %r is not %r' % (c['id'], ident))
    if c['classification'] not in ('legal', 'illegal'):
        fail('classification is "legal" or "illegal"')
    if not isinstance(c['claims'], list) or not c['claims']:
        fail('claims is a non-empty list')
    kinds, ids = [], set()
    for i, cl in enumerate(c['claims']):
        at = 'claims/%d' % i
        if not isinstance(cl, dict) or not {'id', 'kind', 'evidence'} <= set(cl):
            fail('%s: a claim has id, kind and evidence' % at)
        if cl['kind'] not in KINDS:
            fail('%s: kind %r is not one of %s' % (at, cl['kind'], list(KINDS)))
        extra = set(cl) - {'id', 'kind', 'evidence'} - KIND_OPTIONAL.get(cl['kind'], set())
        if extra != KIND_KEYS[cl['kind']]:
            fail('%s: a claim of kind %s has the data keys %s, not %s' % (at, cl['kind'], sorted(KIND_KEYS[cl['kind']]),
                                                                    sorted(extra)))
        # a claim's id is "<example>.<kind>"; an illegal example with several rejections (I30: binder
        # discipline and typing) names each "<example>.rejection-<predicate>"
        idok = cl['id'] == '%s.%s' % (ident, cl['kind']) or (
            cl['kind'] == 'rejection' and cl['id'] == '%s.rejection-%s' % (ident, cl.get('predicate')))
        if not idok or cl['id'] in ids:
            fail('%s: the claim id is "<example>.<kind>" (%r), once per kind, or for one of several rejections '
                 '"<example>.rejection-<predicate>"' % (at, '%s.%s' % (ident, cl['kind'])))
        ids.add(cl['id'])
        kinds.append(cl['kind'])
        k = cl['kind']
        if k in ('run', 'execution'):
            if not (cl['steps'] is None or is_nat(cl['steps'])):
                fail('%s/steps: a natural number or null' % at)
            fs = cl['final_store']
            if not isinstance(fs, list):
                fail('%s/final_store: a list of [region, path, index, constructor]' % at)
            for j, e in enumerate(fs):
                if not (isinstance(e, list) and len(e) == 4 and is_nat(e[2]) and isinstance(e[1], list)
                        and all(isinstance(kj, list) and len(kj) == 2 and is_nat(kj[1]) and kj[1] >= 1
                                for kj in e[1])):
                    fail('%s/final_store/%d: [region, path, index, constructor], a path key [constructor, index ≥ 1]'
                         % (at, j))
                prog.name('regions', e[0], '%s: %s/final_store/%d/0' % (where, at, j))
                prog.name('constructors', e[3], '%s: %s/final_store/%d/3' % (where, at, j))
                for kj in e[1]:
                    prog.name('constructors', kj[0], '%s: %s/final_store/%d/1' % (where, at, j))
        if 'whole_store' in cl:
            ws = cl['whole_store']
            if not (isinstance(ws, dict) and set(ws) == {'events', 'write_once'} and is_nat(ws['events'])
                    and ws['write_once'] is True):
                fail('%s/whole_store: {"events": the number of events of the whole final store, "write_once": true}'
                     % at)
            if cl['steps'] is None:
                fail('%s/whole_store: has a statement shape only for a counted execution (steps)' % at)
        if k in ('read-back', 'execution'):
            def rv(v, p):
                if not (isinstance(v, list) and v and isinstance(v[0], str)):
                    fail('%s: a value is [constructor, field values...]' % p)
                prog.name('constructors', v[0], '%s: %s' % (where, p))
                for q, f in enumerate(v[1:]):
                    rv(f, '%s/%d' % (p, q + 1))
            rv(cl['result'], at + '/result')
        if k == 'rejection' and ('excluded_type' in cl) != (cl.get('bootstrap') == 'except-type'):
            fail('%s: excluded_type is given exactly for a rejection at "except-type" bootstraps' % at)
        if 'excluded_type' in cl:
            prog.name('types', cl['excluded_type'], '%s: %s/excluded_type' % (where, at))
            if cl['excluded_type'] not in [d['type'] for d in prog.data['datatypes']]:
                fail('%s/excluded_type: %r is not a datatype the program declares' % (at, cl['excluded_type']))
        if isinstance(prog, Configuration) and not (k == 'rejection' and cl.get('predicate') in CONFIG_PREDICATES):
            fail('%s: the claims of a runtime configuration are rejections with a configuration predicate (%s); '
                 '%s claims are about programs' % (at, sorted(CONFIG_PREDICATES),
                                                   cl.get('predicate', k) if k == 'rejection' else k))
        if not isinstance(prog, Configuration) and k == 'rejection' and cl.get('predicate') in CONFIG_PREDICATES:
            fail('%s: %r is a predicate about a runtime configuration, and %s is a program' % (
                at, cl['predicate'], ident))
        if k == 'rejection' and (cl['predicate'], cl['bootstrap']) not in REJECTIONS:
            fail('%s: no statement shape for the rejection %r at %r bootstraps (shapes: %s)'
                 % (at, cl['predicate'], cl['bootstrap'], sorted(REJECTIONS)))
        if not isinstance(cl['evidence'], list) or not cl['evidence']:
            fail('%s/evidence: a non-empty list' % at)
        counted = False
        for j, ev in enumerate(cl['evidence']):
            p = '%s/evidence/%d' % (at, j)
            want = {'prover', 'module', 'declaration', 'from'} | ({'counts_steps'} if k in ('run', 'execution') else set())
            if not isinstance(ev, dict) or set(ev) != want:
                fail('%s: evidence has the keys %s' % (p, sorted(want)))
            if ev['prover'] not in PROVERS:
                fail('%s: prover is "lean" or "rocq"' % p)
            if sum(e2['prover'] == ev['prover'] for e2 in cl['evidence'] if isinstance(e2, dict)) != 1:
                fail('%s: one theorem per prover and claim' % p)
            if ev['prover'] not in ex:
                fail('%s: the manifest has no %s output for %s' % (p, ev['prover'], ident))
            if k == 'rejection' and REJECTIONS[(cl['predicate'], cl['bootstrap'])][ev['prover']] is None:
                fail('%s: %s has no statement shape for the rejection %r' % (p, ev['prover'], cl['predicate']))
            if k in ('run', 'execution'):
                if not isinstance(ev['counts_steps'], bool):
                    fail('%s/counts_steps: true or false' % p)
                if 'whole_store' in cl and not (ev['prover'] == 'lean' and ev['counts_steps']):
                    fail('%s: whole_store has a statement shape only for Lean evidence that counts steps '
                         '(ExecStepsStore)' % p)
                counted = counted or ev['counts_steps']
                if ev['counts_steps'] and cl['steps'] is None:
                    fail('%s: counts_steps, but the claim states no step count' % p)
            if not (isinstance(ev['from'], list) and all(isinstance(x, str) for x in ev['from'])):
                fail('%s/from: a list of declaration names' % p)
            for name in [ev['declaration']] + ev['from']:
                check_link(ev['prover'], ev['module'], name, p, where, mech)
        if k in ('run', 'execution') and cl['steps'] is not None and not counted:
            fail('%s: steps is %d, but no evidence counts steps (counts_steps); state null instead'
                 % (at, cl['steps']))
    want_kinds = {'legal': ['admission', 'execution', 'run', 'read-back', 'type-safety'], 'illegal': ['rejection']}
    if c['classification'] == 'illegal' and (not kinds or set(kinds) != {'rejection'}):
        fail('an illegal example\'s claims are rejections, at least one')
    rids = [cl['id'] for cl in c['claims'] if isinstance(cl, dict) and cl.get('kind') == 'rejection']
    if len(rids) > 1 and '%s.rejection' % ident in rids:
        fail('several rejections are each named "<example>.rejection-<predicate>"')
    if len(rids) == 1 and rids[0] != '%s.rejection' % ident:
        fail('a single rejection is named "<example>.rejection"; "-<predicate>" names one of several')
    if c['classification'] == 'legal' and not set(kinds) <= set(want_kinds['legal']):
        fail('a legal example\'s claims are among %s' % want_kinds['legal'])
    if {'run', 'read-back'} <= set(kinds) and 'execution' not in kinds:
        fail('a standalone run and a standalone read-back may concern different executions; claim the run '
             'with its result as one execution (kind "execution")')
    if not isinstance(c['illustrations'], list):
        fail('illustrations is a list')
    for i, il in enumerate(c['illustrations']):
        p = 'illustrations/%d' % i
        if not isinstance(il, dict) or set(il) != {'prover', 'module', 'declaration', 'shows'} \
                or il['prover'] not in PROVERS or not isinstance(il['shows'], str):
            fail('%s: an illustration has prover, module, declaration and shows' % p)
        check_link(il['prover'], il['module'], il['declaration'], p, where, mech)


def check_link(prover, module, name, path, where, mech=None):
    """A declaration link: fully qualified, in its module (Rocq: by its path), declared in the module's source."""
    def fail(msg):
        raise FormatError('%s: %s: %s' % (where, path, msg))
    if not (isinstance(module, str) and isinstance(name, str) and module.startswith('SoCal.')):
        fail('module and declaration are strings, the module a SoCal module')
    if not name.startswith('SoCal.'):
        fail('%r is not a fully qualified name (SoCal....)' % name)
    if prover == 'rocq' and not name.startswith(module + '.'):
        fail('%r is not a declaration of %s (Rocq names are qualified by their module)' % (name, module))
    src = module_source(prover, module, mech)
    try:
        with open(src, encoding='utf-8') as fh:
            text = fh.read()
    except OSError:
        fail('module %s has no source file %s' % (module, rel(src) if mech is None else src))
    short = name.rsplit('.', 1)[1]
    if not re.search(DECL_RE[prover] % re.escape(short), text):
        fail('%s declares nothing named %r (link %s)' % (module, short, name))


def program_names(prover, ex, cl):
    """The prover's full names of the generated program and bootstrap of an example (the program alone for a
    rejection at every bootstrap; the datatype declarations alone for a rejection of the declarations)."""
    cfg = ex[prover]
    kind = cl['kind']
    paths = {e[1]: e[0] for e in cfg['exports']}
    need = (['datatypes', 'functions', 'bootstrap', 'store', 'locations', 'expression']
            if kind == 'rejection' and cl['predicate'] in CONFIG_PREDICATES else
            ['datatypes'] if kind == 'rejection' and cl['bootstrap'] == 'none' else
            ['program'] if kind == 'rejection' and cl['bootstrap'] in ('every', 'except-type')
            else ['program', 'bootstrap'])
    if any(p not in paths for p in need):
        raise FormatError('%s: %s exports of %s: a %s claim needs the %s exported' % (
            rel(MANIFEST), prover, ex['id'], kind, ' and '.join(need)))
    if prover == 'lean':
        q = cfg['namespace'] + '.'
    else:
        q = '.'.join(['SoCal'] + cfg['file'][:-2].split('/')[1:]) + '.'
    return [paths[p] if '.' in paths[p] else q + paths[p] for p in need]


def rocq_module(cfg):
    return '.'.join(['SoCal'] + cfg['file'][:-2].split('/')[1:])


def lean_module(cfg):
    return cfg['file'][:-5].replace('/', '.')


def claim_data(prover, cl, em):
    """The claim's data as terms of the prover, through the example's emitter (its symbols and ids)."""
    if prover == 'lean':
        def sym(sort, x):
            return em.qname(sort, x)

        def ev(e):
            path = ', '.join('⟨%s, %d⟩' % (sym('constructors', k), j) for k, j in e[1])
            return '(⟨⟨%s, [%s]⟩, %d⟩, %s)' % (sym('regions', e[0]), path, e[2], sym('constructors', e[3]))

        def rv(v):
            return '(SoCal.Exec.RVal.node %s [%s])' % (sym('constructors', v[0]), ', '.join(rv(f) for f in v[1:]))
        sep = ', '
    else:
        def sym(sort, x):
            return em.sym(sort, x)

        def ev(e):
            path = '; '.join('MkKey %s %d' % (sym('constructors', k), j) for k, j in e[1])
            return '(MkAddr (MkPos %s [%s]) %d, %s)' % (sym('regions', e[0]), path, e[2], sym('constructors', e[3]))

        def rv(v):
            return '(RVNode %s [%s])' % (sym('constructors', v[0]), '; '.join(rv(f) for f in v[1:]))
        sep = '; '
    out = []
    if cl['kind'] == 'rejection' and cl['bootstrap'] == 'except-type':
        out.append(sym('types', cl['excluded_type']))
    if cl['kind'] in ('run', 'execution'):
        out.append('[%s]' % sep.join(ev(e) for e in cl['final_store']))
    if cl['kind'] in ('read-back', 'execution'):
        out.append(rv(cl['result']))
    return out


LEAN_SHAPE = {'admission': 'SoCal.Examples.Claim.Admission',
              'read-back': 'SoCal.Examples.Claim.ReadBack', 'type-safety': 'SoCal.Examples.Claim.TypeSafety'}
ROCQ_SHAPE = {'admission': 'ClaimAdmission', 'read-back': 'ClaimReadBack', 'type-safety': 'ClaimTypeSafety'}


def shape(prover, cl, ev, ex, em):
    """The statement the linked declaration must have: the kind's shape at the generated program."""
    args = program_names(prover, ex, cl)
    k = cl['kind']
    if k == 'rejection':
        head = REJECTIONS[(cl['predicate'], cl['bootstrap'])][prover]
    elif k in ('run', 'execution'):
        base = 'Run' if k == 'run' else 'Exec'
        head = ('SoCal.Examples.Claim.' if prover == 'lean' else 'Claim') + base + ('Steps' if ev['counts_steps'] else '')
        if ev['counts_steps']:
            args.append(str(cl['steps']))
        if 'whole_store' in cl:
            head += 'Store'
            args.append(str(cl['whole_store']['events']))
    else:
        head = (LEAN_SHAPE if prover == 'lean' else ROCQ_SHAPE)[k]
    args += claim_data(prover, cl, em)
    return '%s %s' % (head, ' '.join(args))


def claims_module(prover, examples):
    """The generated Lean or Rocq module that checks every link of the claims files."""
    imports, body = [], []
    for ex, prog, claims, ems in examples:
        for cl in claims['claims']:
            for ev in cl['evidence']:
                if ev['prover'] != prover:
                    continue
                if ev['module'] not in imports:
                    imports.append(ev['module'])
                if prover == 'rocq':
                    mod = rocq_module(ex['rocq'])
                    if mod not in imports:
                        imports.append(mod)
                st = shape(prover, cl, ev, ex, ems[prover])
                body.append('')
                if prover == 'lean':
                    body.append('-- %s: %s' % (cl['id'], kind_title(cl)))
                    body.append('#claim_evidence %s %s' % (ev['module'], ev['declaration']))
                    body.append('example : %s :=\n  @%s' % (st, ev['declaration']))
                    for f in ev['from']:
                        body.append('#claim_evidence %s %s' % (ev['module'], f))
                else:
                    body.append('(** %s: %s *)' % (cl['id'], kind_title(cl)))
                    body.append('Example %s :\n  %s :=\n  @%s.' % (
                        'claim_' + re.sub(r'[^A-Za-z0-9]', '_', cl['id']), st, ev['declaration']))
                    for f in ev['from']:
                        body.append('Check @%s.' % f)
        for il in claims['illustrations']:
            if il['prover'] != prover:
                continue
            if il['module'] not in imports:
                imports.append(il['module'])
            body.append('')
            if prover == 'lean':
                body.append('-- %s illustration: %s' % (ex['id'], il['shows']))
                body.append('#claim_evidence %s %s' % (il['module'], il['declaration']))
            else:
                body.append('(** %s illustration: %s *)' % (ex['id'], il['shows']))
                body.append('Check @%s.' % il['declaration'])
    srcs = 'the claims files in mechanization/examples/programs/'
    if prover == 'lean':
        head = ['/-', 'GENERATED by mechanization/tools/examples.py from %s; do not edit.' % srcs,
                'Edit the claims files and run `%s`.' % REGEN, '',
                'Every Lean link of the example claims. `#claim_evidence M d` checks that `d` is the exact full',
                'name of a declaration of module `M`; each `example` checks the linked theorem against its',
                'claim\'s shape (`SoCal.Examples.Claim`) at the generated program and the claim\'s data.',
                'Illustrations are only resolved.', '-/', 'import SoCal.Examples.ClaimShapes']
        head += ['import %s' % m for m in imports]
        return '\n'.join(head + body) + '\n'
    head = ['(** GENERATED by mechanization/tools/examples.py from %s; do not edit.' % srcs,
            '    Edit the claims files and run [%s].' % REGEN, '',
            '    Every Rocq link of the example claims, by its full name (a name resolves only in',
            '    its own module); each [Example] checks the linked theorem against its claim\'s',
            '    shape ([SoCal.Examples.ClaimShapes]) at the generated program and the claim\'s data.',
            '    Illustrations are only resolved. *)', '',
            'From stdpp Require Import prelude.',
            'From SoCal Require Import Base Regions Syntax Store Admission Examples.ClaimShapes.']
    head += ['From SoCal Require %s.' % m[len('SoCal.'):] for m in imports]
    return '\n'.join(head + body) + '\n'


# ------------------------------------------------------------------------------- catalog blocks

def with_block(page_text, kind, ident, body, page):
    """Replace the lines between <!-- KIND:begin ID --> and <!-- KIND:end ID --> (ID may be empty)."""
    tag = ('%s:begin %s' % (kind, ident)).rstrip(), ('%s:end %s' % (kind, ident)).rstrip()
    begin, end = '<!-- %s -->' % tag[0], '<!-- %s -->' % tag[1]
    if page_text.count(begin) != 1 or page_text.count(end) != 1:
        raise FormatError('%s: needs exactly one %r and one %r line' % (page, begin, end))
    a = page_text.index(begin) + len(begin)
    b = page_text.index(end)
    return page_text[:a] + '\n' + body + page_text[b:]


def link(page, target, text):
    return '[%s](%s)' % (text, os.path.relpath(target, os.path.dirname(page)))


def shown(name, base=None):
    """A declaration's name as a page shows it: its last component, or for a variant its name below the
    namespace that the example's variants share (`SBranch.admitted` beside `admitted`)."""
    if base and name.startswith(base + '.'):
        return name[len(base) + 1:]
    return name.rsplit('.', 1)[1]


def variant_bases(man):
    """{example: the longest namespace that contains every variant's Lean namespace}, for the examples
    with variants."""
    spaces = {}
    for ex in man['examples']:
        if 'example' in ex and 'lean' in ex:
            spaces.setdefault(ex['example'], []).append(ex['lean']['namespace'].split('.'))
    out = {}
    for name, ns in spaces.items():
        common = ns[0]
        for n in ns[1:]:
            k = 0
            while k < min(len(common), len(n)) and common[k] == n[k]:
                k += 1
            common = common[:k]
        out[name] = '.'.join(common)
    return out


def evidence_cell(page, ev, cl, base=None):
    if ev is None:
        return '—'
    src = module_source(ev['prover'], ev['module'])
    base = base if ev['prover'] == 'lean' else None      # the shared namespace is a Lean namespace
    short = shown(ev['declaration'], base)
    cell = link(page, src, '`%s`' % short)
    notes = []
    if cl['kind'] == 'execution':
        notes.append(('**counted run with result**: %d steps, %sstore and read-back of its final configuration'
                      % (cl['steps'], 'whole store, ' if 'whole_store' in cl else '')) if ev['counts_steps'] else
                     '**uncounted run with result**: store and read-back of its final configuration')
    elif cl['kind'] == 'run':
        notes.append('**standalone**: %s run, store only' % ('counted' if ev['counts_steps'] else 'uncounted'))
    elif cl['kind'] == 'read-back':
        notes.append('**standalone**: read-back of some run\'s final store')
    if ev['from']:
        notes.append('from ' + ', '.join('`%s`' % shown(f, base) for f in ev['from']))
    return cell + (' (%s)' % '; '.join(notes) if notes else '')


def show_value(v):
    return v[0] + ('(%s)' % ', '.join(show_value(f) for f in v[1:]) if len(v) > 1 else '')


def show_event(e):
    return '%s[%d] = %s' % (pos_text(e[0], e[1]), e[2], e[3])


def expected(cl, prog):
    k = cl['kind']
    b = prog.data['bootstrap']
    if k == 'admission':
        return 'admitted at the bootstrap `%s^%s : %s`' % (b['atom'], b['region'], b['type'])
    if k == 'execution':
        n = ('in exactly %d steps' % cl['steps']) if cl['steps'] is not None else 'steps not counted'
        counting = [ev['prover'] for ev in cl['evidence'] if ev['counts_steps']]
        if cl['steps'] is not None and len(counting) < len(cl['evidence']):
            n += ' (counted by %s only)' % ' and '.join('Lean' if q == 'lean' else 'Rocq' for q in counting)
        evs = ', '.join('`%s`' % show_event(e) for e in cl['final_store']) or 'none'
        if 'whole_store' in cl:
            return ('one run reaches `locval(%s^%s)` %s; its final store has %d events in all, no address written '
                    'twice; at `%s`, in write order, it has %s, and it reads `%s` from `%s.ε`'
                    % (b['atom'], b['region'], n, cl['whole_store']['events'], b['region'], evs,
                       show_value(cl['result']), b['region']))
        return ('one run reaches `locval(%s^%s)` %s; its final store has, at `%s` in write order, %s, and '
                'reads `%s` from `%s.ε`' % (b['atom'], b['region'], n, b['region'], evs, show_value(cl['result']),
                                           b['region']))
    if k == 'run':
        n = ('in exactly %d steps' % cl['steps']) if cl['steps'] is not None else 'steps not counted'
        counting = [ev['prover'] for ev in cl['evidence'] if ev['counts_steps']]
        if cl['steps'] is not None and len(counting) < len(cl['evidence']):
            n += ' (counted by %s only)' % ' and '.join('Lean' if q == 'lean' else 'Rocq' for q in counting)
        evs = ', '.join('`%s`' % show_event(e) for e in cl['final_store']) or 'none'
        return 'reaches `locval(%s^%s)` %s; final store at `%s`, in write order: %s' % (
            b['atom'], b['region'], n, b['region'], evs)
    if k == 'read-back':
        return 'the final store of some run to the result reads `%s` at `%s.ε`' % (show_value(cl['result']), b['region'])
    if k == 'type-safety':
        return '`thm_type_safety` from the initial configuration: every reachable configuration is well formed and is a value or steps'
    if cl['predicate'] in CONFIG_PREDICATES:
        return ('%s; the declarations, functions, bootstrap `%s^%s : %s`, store, location map and term are those '
                'of the listing' % (REJECTION_TEXT[cl['predicate']], b['atom'], b['region'], b['type']))
    if cl['bootstrap'] == 'except-type':
        return ('%s, at every bootstrap whose type is not `%s`; nothing is claimed at a bootstrap of type `%s`'
                % (REJECTION_TEXT[cl['predicate']], cl['excluded_type'], cl['excluded_type']))
    if cl['bootstrap'] == 'none':
        return '%s; a property of the declarations alone, with no bootstrap and no main expression' % (
            REJECTION_TEXT[cl['predicate']])
    return '%s, at %s' % (REJECTION_TEXT[cl['predicate']], 'every bootstrap' if cl['bootstrap'] == 'every'
                          else 'its bootstrap `%s^%s : %s` (not claimed at other bootstraps)'
                          % (b['atom'], b['region'], b['type']))


def claims_block(page, ex, prog, claims, base=None):
    pdir = PROGRAMS
    v = variant_name(ex)
    lines = ['<!-- generated by mechanization/tools/examples.py from %s; do not edit -->' % ex['claims'], '',
             '**Checked claims%s**. %s %s (the %s above), claims %s. Each theorem below is checked against '
             'its claim\'s statement shape at the generated %s by the generated `Programs/Claims` '
             'modules; a dash means the prover does not check that claim.' % (
                 (', variant `%s`' % v) if v else '', 'Configuration' if src_key(ex) == 'configuration' else 'Program',
                 link(page, os.path.join(pdir, ex[src_key(ex)]), '`%s`' % ex[src_key(ex)]),
                 ('[listing of variant `%s`](#listing-%s)' % (v, anchor(ex['id']))) if v else
                 '[listing](#listing-%s)' % anchor(ex['id']),
                 link(page, os.path.join(pdir, ex['claims']), '`%s`' % ex['claims']),
                 'configuration' if src_key(ex) == 'configuration' else 'program'), '',
             '| claim | kind | expected | Lean | Rocq |', '|---|---|---|---|---|']
    for cl in claims['claims']:
        by = {ev['prover']: ev for ev in cl['evidence']}
        lines.append('| <a id="claim-%s"></a>`%s` | %s | %s | %s | %s |' % (
            anchor(cl['id']), cl['id'], kind_title(cl), expected(cl, prog),
            evidence_cell(page, by.get('lean'), cl, base), evidence_cell(page, by.get('rocq'), cl, base)))
    if claims['illustrations']:
        lines += ['', 'Supporting evidence (declarations named and resolved by the provers; not checked against '
                      'a claim shape):', '']
        for il in claims['illustrations']:
            lines.append('- %s %s: %s' % ('Lean' if il['prover'] == 'lean' else 'Rocq', link(
                page, module_source(il['prover'], il['module']),
                '`%s`' % shown(il['declaration'], base if il['prover'] == 'lean' else None)),
                il['shows']))
    return '\n'.join(lines) + '\n'


def index_block(page, entries):
    lines = ['<!-- generated by mechanization/tools/examples.py from programs/manifest.json and the claims '
             'files; do not edit -->', '',
             '| ID | source | claims (provers that check them) |', '|---|---|---|']
    for ex, prog, claims, _ in entries:
        target = os.path.relpath(os.path.join(MECH, 'examples', ex['listing']['page']), os.path.dirname(page))
        # several rejections of one example are told apart by their predicates (I30)
        cells = ['[%s](%s#claim-%s) (%s)' % (kind_title(cl) + (' `%s`' % cl['predicate'] if '.rejection-' in cl['id']
                                                                 else '')
                                              + (' at bootstrap types other than `%s`' % cl['excluded_type']
                                                 if 'excluded_type' in cl else ''), target, anchor(cl['id']),
                                              ' + '.join('Lean' if ev['prover'] == 'lean' else 'Rocq'
                                                         for ev in cl['evidence']))
                 for cl in claims['claims']]
        v = variant_name(ex)
        name = ('[%s](%s) variant [`%s`](%s#listing-%s)' % (ex['example'], target, v, target, anchor(ex['id']))
                if v else '[%s](%s)' % (ex['id'], target))
        lines.append('| %s | %s | %s |' % (name,
                                                 link(page, os.path.join(PROGRAMS, ex[src_key(ex)]),
                                                      '`%s`' % ex[src_key(ex)]),
                                                 '; '.join(cells)))
    return '\n'.join(lines) + '\n'


# ------------------------------------------------------------------------------------- orphans

GEN_DIRS = (('lean', os.path.join('lean', 'SoCal', 'Examples', 'Programs'), '.lean'),
            ('rocq', os.path.join('rocq', 'SoCal', 'Examples', 'Programs'), '.v'))
BLOCK_RE = re.compile(r'^<!-- (listing|claims):begin (\S+) -->$', re.M)
LEAN_CLAIMS = os.path.join('lean', 'SoCal', 'Examples', 'Programs', 'Claims.lean')
ROCQ_CLAIMS = os.path.join('rocq', 'SoCal', 'Examples', 'Programs', 'Claims.v')


def orphans(expected_files, expected_blocks, mech=None, sources=None):
    """Generated outputs no source produces any more, with how to resolve each.

    The generator owns two directories (the Lean and Rocq Programs/: every source file there is
    generated) and the listing and claims blocks of the example pages. Hand-written proofs and page
    prose are outside both. With `sources` (the files the manifest names), a program, claims or library
    file in programs/ that no entry names is listed too: what a removed entry leaves of its sources.
    Nothing is removed here."""
    mech = mech or MECH
    found = []
    pdir = os.path.join(mech, 'examples', 'programs')
    if sources is not None and os.path.isdir(pdir):
        for f in sorted(os.listdir(pdir)):
            p = os.path.normpath(os.path.join(pdir, f))
            if f.endswith('.json') and f != 'manifest.json' and p not in sources:
                r = os.path.relpath(p, os.path.dirname(mech))
                found.append('%s: a source file no manifest entry names; remove it (git rm %s), or restore the entry'
                             % (r, r))
    for prover, d, ext in GEN_DIRS:
        full = os.path.join(mech, d)
        if not os.path.isdir(full):
            continue
        for f in sorted(os.listdir(full)):
            p = os.path.join(full, f)
            if not f.endswith(ext) or os.path.normpath(p) in expected_files:
                continue
            with open(p, encoding='utf-8') as fh:
                generated = 'GENERATED by mechanization/tools/examples.py' in fh.read(400)
            r = os.path.relpath(p, os.path.dirname(mech))
            if generated:
                found.append('%s: generated, but no manifest entry produces it; remove it (git rm %s), its '
                             'registration and the modules that import it, or restore the entry' % (r, r))
            else:
                found.append('%s: not generated, in a directory the generator owns; move it out' % r)
    for prover, reg, pat in (('rocq', os.path.join('rocq', '_RocqProject'), r'^(SoCal/Examples/Programs/\S+\.v)$'),
                             ('rocq', os.path.join('rocq', 'SoCal', 'All.v'), r'\bExamples\.Programs\.(\w+)\b'),
                             ('lean', os.path.join('lean', 'SoCal.lean'), r'^import SoCal\.Examples\.Programs\.(\w+)$')):
        p = os.path.join(mech, reg)
        if not os.path.exists(p):
            continue
        with open(p, encoding='utf-8') as fh:
            text = fh.read()
        for m in re.finditer(pat, text, re.M):
            name = m.group(1)
            target = os.path.join(mech, prover, name) if name.endswith('.v') else os.path.join(
                mech, dict((g[0], g[1]) for g in GEN_DIRS)[prover], name + ('.lean' if prover == 'lean' else '.v'))
            if os.path.normpath(target) not in expected_files:
                found.append('%s: registers %s, which no manifest entry produces; remove the line' % (
                    os.path.relpath(p, os.path.dirname(mech)), name))
    pages_dir = os.path.join(mech, 'examples')
    for root, _, files in os.walk(pages_dir):
        for f in sorted(files):
            if not f.endswith('.md'):
                continue
            p = os.path.join(root, f)
            with open(p, encoding='utf-8') as fh:
                text = fh.read()
            for m in BLOCK_RE.finditer(text):
                if (os.path.normpath(p), m.group(1), m.group(2)) not in expected_blocks:
                    r = os.path.relpath(p, os.path.dirname(mech))
                    found.append('%s: %s block %s has no manifest entry; delete the lines from '
                                 '<!-- %s:begin %s --> to <!-- %s:end %s -->, or restore the entry'
                                 % (r, m.group(1), m.group(2), m.group(1), m.group(2), m.group(1), m.group(2)))
    return found


# ------------------------------------------------------------------------------------------ main

def src_key(ex):
    """The manifest key that names an entry's source file: "program", or "configuration" for a runtime
    configuration."""
    return 'configuration' if 'configuration' in ex else 'program'


def is_nat(x):
    return isinstance(x, int) and not isinstance(x, bool) and x >= 0


def check_manifest(man):
    """Structure of the manifest; each error names the manifest, the example and the field."""
    where = rel(MANIFEST)
    if not (isinstance(man, dict) and {'format', 'examples'} <= set(man) <= {'format', 'examples', 'libraries',
                                                                            'modules'}
            and man['format'] == 'socal-manifest/1' and isinstance(man['examples'], list)):
        raise FormatError('%s: {"format": "socal-manifest/1", "libraries": [...] (optional), "modules": [...] '
                          '(optional), "examples": [...]} expected' % where)
    lids = set()
    for i, lb in enumerate(man.get('libraries', [])):
        at = '%s: libraries/%d' % (where, i)
        lean = lb.get('lean') if isinstance(lb, dict) else None
        if not (isinstance(lb, dict) and set(lb) == {'id', 'file', 'lean'} and isinstance(lb['id'], str)
                and NAME_RE.match(lb['id']) and isinstance(lb['file'], str) and isinstance(lean, dict)
                and set(lean) == {'file', 'namespace', 'names_namespace'}
                and all(isinstance(lean[k], str) for k in lean) and lean['file'].endswith('.lean')
                and lean['file'].startswith('SoCal/Examples/Programs/')
                and lean['names_namespace'].startswith(lean['namespace'] + '.')
                and NAME_RE.match(lean['names_namespace'][len(lean['namespace']) + 1:])):
            raise FormatError('%s: {"id": L, "file": "<L>.library.json", "lean": {"file": "SoCal/Examples/Programs/'
                              '….lean", "namespace": N, "names_namespace": "N.<Ident>"}} expected' % at)
        if lb['id'] in lids:
            raise FormatError('%s: library id %r declared twice' % (at, lb['id']))
        lids.add(lb['id'])
    mids = set()
    for i, md in enumerate(man.get('modules', [])):
        at = '%s: modules/%d' % (where, i)
        lean = md.get('lean') if isinstance(md, dict) else None
        if not (isinstance(md, dict) and set(md) == {'id', 'lean', 'entries'} and isinstance(md['id'], str)
                and NAME_RE.match(md['id']) and isinstance(lean, dict) and set(lean) == {'file', 'namespace'}
                and all(isinstance(lean[k], str) for k in lean) and lean['file'].startswith('SoCal/Examples/Programs/')
                and lean['file'].endswith('.lean') and lean['namespace'].startswith('SoCal.')
                and isinstance(md['entries'], list) and md['entries']
                and all(isinstance(x, str) for x in md['entries']) and len(set(md['entries'])) == len(md['entries'])):
            raise FormatError('%s: {"id": M, "lean": {"file": "SoCal/Examples/Programs/….lean", "namespace": '
                              '"SoCal.…"}, "entries": [example id, …]} expected (the entries in the order the module '
                              'defines them)' % at)
        if md['id'] in mids:
            raise FormatError('%s: module id %r declared twice' % (at, md['id']))
        mids.add(md['id'])
    seen = set()
    for i, ex in enumerate(man['examples']):
        at = '%s: examples/%d' % (where, i)
        if not isinstance(ex, dict):
            raise FormatError(at + ': not an object')
        at += ' (%s)' % ex.get('id')
        extra = set(ex) - {'id', 'program', 'configuration', 'claims', 'listing', 'lean', 'rocq', 'example'}
        missing = {'id', 'claims', 'listing'} - set(ex)
        if extra or missing:
            raise FormatError('%s: keys: missing %s, unexpected %s' % (at, sorted(missing), sorted(extra)))
        if ('program' in ex) == ('configuration' in ex):
            raise FormatError(at + ': an entry names its source as "program" or as "configuration", exactly one')
        if 'configuration' in ex and 'rocq' in ex:
            raise FormatError(at + ': a runtime configuration has a Lean output only')
        if not all(isinstance(ex[k], str) for k in ('id', src_key(ex), 'claims')) or ex['id'].lower() in seen:
            raise FormatError(at + ': id, program (or configuration) and claims are strings, and ids are distinct (ignoring case: page '
                              'anchors are lower case)')
        seen.add(ex['id'].lower())
        if 'example' in ex:
            # a variant: one of several programs of one catalog entry, on its page
            if not (isinstance(ex['example'], str) and ID_RE.match(ex['example'])
                    and ex['id'].startswith(ex['example'] + '.') and ID_RE.match(ex['id'][len(ex['example']) + 1:])):
                raise FormatError(at + ': a variant\'s id is "<example>.<Variant>", both identifiers without dots '
                                  '(example %r)' % (ex.get('example'),))
        elif not ID_RE.match(ex['id']):
            raise FormatError(at + ': an id is an identifier without dots (only a variant, with "example", has '
                              '"<example>.<Variant>")')
        if not (isinstance(ex['listing'], dict) and set(ex['listing']) == {'page'} and isinstance(ex['listing']['page'], str)):
            raise FormatError(at + ': listing is {"page": path}')
        for prover, locs, keys in (('lean', ('root', 'anon'), {'file', 'namespace', 'loc', 'exports', 'ids', 'listing',
                                                               'symbols_from', 'module'}),
                                   ('rocq', ('loc_root', 'MkLoc'), {'file', 'loc', 'exports', 'ids'})):
            if prover not in ex:
                continue
            c, pat = ex[prover], '%s/%s' % (at, prover)
            if prover == 'lean' and isinstance(c, dict) and 'module' in c:
                # an entry of a shared module: the module gives the file and namespace
                mods = {m['id']: m for m in man.get('modules', []) if isinstance(m, dict)}
                given = {k: c[k] for k in ('file', 'namespace') if k in c}   # filled in by an earlier check
                if not (set(c) - set(given) <= {'module', 'loc', 'exports'} and {'module', 'loc', 'exports'} <= set(c)
                        and all(c['module'] in mods and mods[c['module']]['lean'][k] == v for k, v in given.items())):
                    raise FormatError('%s: an entry of a shared module has the keys module, loc and exports (the '
                                      'module gives file and namespace, which the entry may repeat only with the '
                                      'module\'s values; ids, listing and symbols_from are not available)' % pat)
                if c['module'] not in mods:
                    raise FormatError('%s/module: %r is not a module of the manifest (modules: %s)'
                                      % (pat, c['module'], sorted(mods)))
                c = dict(c, file=mods[c['module']]['lean']['file'], namespace=mods[c['module']]['lean']['namespace'])
                ex[prover] = c
            if not isinstance(c, dict) or set(c) - keys or {'file', 'loc', 'exports'} - set(c) \
                    or (prover == 'lean' and 'namespace' not in c):
                raise FormatError('%s: keys are %s (ids, listing and symbols_from optional)' % (pat, sorted(keys)))
            if 'listing' in c and not (isinstance(c['listing'], str) and NAME_RE.match(c['listing'])):
                raise FormatError('%s/listing: the name of the generated listing definition' % pat)
            sf = c.get('symbols_from')
            if sf is not None and not ((isinstance(sf, dict) or (isinstance(sf, list) and sf))
                                       and all(isinstance(x, dict) and {'module', 'namespace', 'sorts'} <= set(x)
                                               <= {'module', 'namespace', 'sorts', 'except'}
                                               and isinstance(x.get('except', {}), dict)
                                               and all(so in x['sorts'] and isinstance(v, list)
                                                       and all(isinstance(n, str) for n in v)
                                                       for so, v in x.get('except', {}).items())
                                               and all(isinstance(x[k], str) and x[k].startswith('SoCal.')
                                                       for k in ('module', 'namespace'))
                                               and isinstance(x['sorts'], list) and x['sorts']
                                               and set(x['sorts']) <= set(SORTS)
                                               and len(set(x['sorts'])) == len(x['sorts'])
                                               for x in sf_sources(c))
                                       and len({x['namespace'] for x in sf_sources(c)}) == len(sf_sources(c))):
                raise FormatError('%s/symbols_from: {"module": M, "namespace": N, "sorts": [sort, ...], "except": '
                                  '{sort: [name, ...]} (optional, for listed sorts)}, sorts among %s, or a list of '
                                  'them with distinct namespaces (the first source that provides a symbol defines '
                                  'it)' % (pat, SORTS))
            if c['loc'] not in locs:
                raise FormatError('%s/loc: %r is not one of %s' % (pat, c['loc'], list(locs)))
            names = set()
            for j, e in enumerate(c['exports'] if isinstance(c['exports'], list) else [None]):
                if not (isinstance(e, list) and len(e) in (2, 3) and all(isinstance(x, str) for x in e)):
                    raise FormatError('%s/exports/%d: an export is [name, path] or [name, path, form]' % (pat, j))
                if not (NAME_RE.match(e[0]) or (prover == 'lean' and e[0].startswith('SoCal.')
                                                and all(NAME_RE.match(x) for x in e[0].split('.')))):
                    raise FormatError('%s/exports/%d: %r is neither a name nor (Lean only) the full name '
                                      '"SoCal.…" of an existing declaration' % (pat, j, e[0]))
                if e[0] in names:
                    raise FormatError('%s/exports/%d: the name %r is exported twice' % (pat, j, e[0]))
                names.add(e[0])
            if c.get('listing') in names:
                raise FormatError('%s/listing: %r is also an export' % (pat, c['listing']))
            ids = c.get('ids', {})
            if not isinstance(ids, dict) or set(ids) - set(SORTS) or not all(
                    isinstance(t, dict) and all(isinstance(k, str) and is_nat(v) for k, v in t.items())
                    for t in ids.values()):
                raise FormatError('%s/ids: {sort: {name: natural number}} with sorts among %s' % (pat, SORTS))
    byid = {ex['id']: ex for ex in man['examples']}
    for md in man.get('modules', []):
        # a module's data are imported by hand-written modules (Adequacy.Witness): every entry it lists is
        # required, and only those entries generate into it
        for x in md['entries']:
            if x not in byid:
                raise FormatError('%s: module %s needs the entry %s, which the manifest does not have: its program '
                                  'data are part of %s, which hand-written modules import; restore the entry'
                                  % (where, md['id'], x, md['lean']['file']))
            if byid[x].get('lean', {}).get('module') != md['id']:
                raise FormatError('%s: module %s lists %s, whose lean entry does not name the module'
                                  % (where, md['id'], x))
            if src_key(byid[x]) != 'program':
                raise FormatError('%s: module %s lists %s, which is not a program' % (where, md['id'], x))
        for ex in man['examples']:
            if ex.get('lean', {}).get('module') == md['id'] and ex['id'] not in md['entries']:
                raise FormatError('%s: %s names module %s, which does not list it' % (where, ex['id'], md['id']))
        listed = [ex['id'] for ex in man['examples'] if ex['id'] in md['entries']]
        if listed != md['entries']:
            raise FormatError('%s: module %s lists its entries as %s, but the manifest has them in the order %s; '
                              'keep one order (a part is defined before the programs that name it)'
                              % (where, md['id'], md['entries'], listed))
    check_sharing(man, where)


ID_RE = re.compile(r'[A-Za-z][A-Za-z0-9]*\Z')


def check_sharing(man, where):
    """Across entries: a page holds one example's blocks, or the blocks of several variants of one example;
    the variants of an example are on one page; no generated file is produced twice; a Lean namespace is
    generated into by one entry, or by variants of one example (whose declared names `outputs` checks to be
    distinct)."""
    exs = man['examples']
    singles = {ex['id'] for ex in exs if 'example' not in ex}
    by_page, pages_of = {}, {}
    for ex in exs:
        by_page.setdefault(ex['listing']['page'], []).append(ex)
        if 'example' in ex:
            if ex['example'] in singles:
                raise FormatError('%s: %s is a variant of %s, which is also a single-program entry'
                                  % (where, ex['id'], ex['example']))
            pages_of.setdefault(ex['example'], set()).add(ex['listing']['page'])
    for page, group in sorted(by_page.items()):
        owners = {ex.get('example') for ex in group}
        if len(group) > 1 and (None in owners or len(owners) > 1):
            raise FormatError('%s: page %s has the blocks of %s: entries share a page only as variants of one '
                              'example' % (where, page, ', '.join(ex['id'] for ex in group)))
    for name, pages in sorted(pages_of.items()):
        if len(pages) > 1:
            raise FormatError('%s: the variants of %s are on the pages %s, not on one' % (where, name, sorted(pages)))
    made = {}
    for lb in man.get('libraries', []):
        made[('lean', lb['lean']['file'])] = 'library ' + lb['id']
    spaces = {}
    for ex in exs:
        for prover in PROVERS:
            if prover not in ex:
                continue
            k = (prover, ex[prover]['file'])
            if k in made and prover == 'lean' and ex['lean'].get('module') and made[k] == 'module ' + ex['lean']['module']:
                continue
            if prover == 'lean' and ex['lean'].get('module'):
                if k in made:
                    raise FormatError('%s: %s and module %s both generate the lean %s' % (where, made[k],
                                                                                          ex['lean']['module'], k[1]))
                made[k] = 'module ' + ex['lean']['module']
                continue
            if k in made:
                raise FormatError('%s: %s and %s both generate the %s %s' % (where, made[k], ex['id'], k[0], k[1]))
            made[k] = ex['id']
        if 'lean' in ex:
            ns = ex['lean']['namespace']
            other = spaces.setdefault(ns, ex)
            same_module = ex['lean'].get('module') and other['lean'].get('module') == ex['lean']['module']
            if other is not ex and not same_module and ('example' not in ex or other.get('example') != ex['example']):
                raise FormatError('%s: %s and %s both generate the lean namespace %s (only the variants of one '
                                  'example may share one)' % (where, other['id'], ex['id'], ns))


def link_references(rendered):
    """Across the Lean modules: no full name is declared twice (variants of one example may share a
    namespace), and each reference export names a declaration that exists: an export of another entry, of
    the same kind, whose module is then imported; or a name of a `symbols_from` namespace, whose module is
    imported already (Lean checks that it exists)."""
    declared, exported, generated = {}, {}, set()
    for ex, _, ems in rendered:
        if ems.get('lean'):
            generated.add(ems['lean'].cfg['namespace'])
    module_of = {ex['id']: ex.get('lean', {}).get('module') for ex, _, _ in rendered}
    symbols_of = {ex['id']: set(ems['lean'].symbol_names()) for ex, _, ems in rendered if ems.get('lean')}
    order = {ex['id']: i for i, (ex, _, _) in enumerate(rendered)}
    for ex, _, ems in rendered:
        em = ems.get('lean')
        if not em:
            continue
        syms = set(em.symbol_names())
        for n in em.local_names():
            if n in declared:
                # the programs of one shared module define their common symbols once (render_module)
                if module_of[ex['id']] and module_of[declared[n]] == module_of[ex['id']] and n in syms \
                        and n in symbols_of[declared[n]]:
                    continue
                raise FormatError('%s: %s and %s both declare %s' % (rel(MANIFEST), declared[n], ex['id'], n))
            declared[n] = ex['id']
        for name, kind, _, _ in em.exports:
            if '.' not in name:
                exported[em.cfg['namespace'] + '.' + name] = (ex, kind)
    for ex, _, ems in rendered:
        em = ems.get('lean')
        if not em:
            continue
        em.ref_imports = []
        for name, kind in em.references():
            if name in exported:
                other, k = exported[name]
                if other is ex or k != kind:
                    raise FormatError('%s: %s: the reference %s names %s, not a %s of another entry'
                                      % (rel(MANIFEST), ex['id'], name, 'its own export' if other is ex
                                         else 'a %s' % k, kind))
                mod = lean_module(other['lean'])
                if module_of[ex['id']] and module_of[other['id']] == module_of[ex['id']]:
                    # within one shared module the referenced part must be defined above
                    if order[other['id']] > order[ex['id']]:
                        raise FormatError('%s: %s: the reference %s names an export of %s, which comes later in '
                                          'module %s' % (rel(MANIFEST), ex['id'], name, other['id'],
                                                         module_of[ex['id']]))
                    continue
                if module_of[ex['id']]:
                    # a shared module imports nothing but SoCal.StaticDefs (hand-written modules import it)
                    raise FormatError('%s: %s: the reference %s names an export of %s, outside module %s; a shared '
                                      'module imports no other generated module' % (rel(MANIFEST), ex['id'], name,
                                                                                    other['id'], module_of[ex['id']]))
                if mod not in em.ref_imports:
                    em.ref_imports.append(mod)
            elif name.rsplit('.', 1)[0] in generated:
                # a generated namespace: only another entry's export stands for a program part (its entry
                # may have been removed, leaving a stale module behind)
                raise FormatError('%s: %s: the reference %s is in a generated namespace but is not an export of '
                                  'another entry' % (rel(MANIFEST), ex['id'], name))
            elif not any(name.rsplit('.', 1)[0] == s['namespace'] for s in sf_sources(em.cfg)):
                raise FormatError('%s: %s: the reference %s is neither an export of another entry nor a name of '
                                  'a symbols_from namespace' % (rel(MANIFEST), ex['id'], name))


def variant_name(ex):
    """The variant's name (`Z` of `L19.Z`), or None for a single-program entry."""
    return ex['id'][len(ex['example']) + 1:] if 'example' in ex else None


def anchor(ident):
    """The page anchor of an id (`L19.Z` → `l19-z`)."""
    return ident.lower().replace('.', '-')


CATALOG = os.path.join(MECH, 'examples', 'catalog.md')


def outputs():
    """({path: text} for every generated output, the expected (page, kind, id) blocks), from the sources."""
    man = load_json(MANIFEST)
    check_manifest(man)
    out, pages, entries, blocks, sources = {}, {}, [], set(), set()
    rendered = []
    bases = variant_bases(man)

    def page_text(page):
        if page not in pages:
            with open(page, encoding='utf-8') as fh:
                pages[page] = fh.read()
        return pages[page]
    libs, libcfgs = {}, {}
    for lb in man.get('libraries', []):
        lpath = os.path.join(PROGRAMS, lb['file'])
        sources.add(os.path.normpath(lpath))
        if not os.path.exists(lpath):
            raise FormatError('%s: library %r: the file %s does not exist' % (rel(MANIFEST), lb['id'], rel(lpath)))
        lib = Library(load_json(lpath), rel(lpath))
        if lib.id != lb['id']:
            raise FormatError('%s: id %r is not the manifest\'s %r' % (rel(lpath), lib.id, lb['id']))
        libs[lib.id], libcfgs[lib.id] = lib, lb
        out[os.path.join(MECH, 'lean', lb['lean']['file'])] = render_library(lib, lb['lean'], rel(lpath))
    for ex in man['examples']:
        ident = ex['id']
        ppath = os.path.join(PROGRAMS, ex[src_key(ex)])
        sources.add(os.path.normpath(ppath))
        data, refs, origin = assemble(load_json(ppath), libs, rel(ppath))
        prog = load_source(data, rel(ppath))
        if prog.SOURCE != src_key(ex):
            raise FormatError('%s: %s names %s as its %s, but the file is a %s' % (
                rel(MANIFEST), ident, ex[src_key(ex)], src_key(ex), prog.SOURCE))
        if prog.id != ident:
            raise FormatError('%s: id %r is not the manifest\'s %r' % (rel(ppath), prog.id, ident))
        src = rel(ppath)
        ems = {}
        selects = any(refs.values())
        if selects and 'rocq' in ex:
            raise FormatError('%s: %s selects library declarations, which the Rocq output does not support'
                              % (rel(MANIFEST), ident))
        if selects and 'symbols_from' in ex.get('lean', {}):
            raise FormatError('%s: %s: symbols_from and library selections are exclusive' % (rel(MANIFEST), ident))
        for prover, emitter in (('lean', Lean), ('rocq', Rocq)):
            if prover in ex:
                try:
                    ems[prover] = emitter(prog, ex[prover], (refs, origin, libcfgs))
                except (IndexError, KeyError, ValueError, TypeError) as e:
                    raise FormatError('%s: %s exports of %s: a path does not name a part of the program (%s)'
                                      % (rel(MANIFEST), prover, ident, e))
        cpath = os.path.join(PROGRAMS, ex['claims'])
        sources.add(os.path.normpath(cpath))
        claims = load_json(cpath)
        check_claims(claims, rel(cpath), ident, prog, ex)
        entries.append((ex, prog, claims, ems))
        rendered.append((ex, src, ems))
        page = os.path.join(MECH, 'examples', ex['listing']['page'])
        text = with_listing(page_text(page), ident, listing(prog), rel(page), variant_name(ex), ex[src_key(ex)])
        pages[page] = with_block(text, 'claims', ident, claims_block(page, ex, prog, claims,
                                                                      bases.get(ex.get('example'))), rel(page))
        blocks |= {(os.path.normpath(page), 'listing', ident), (os.path.normpath(page), 'claims', ident)}
    link_references(rendered)
    modules = {md['id']: md for md in man.get('modules', [])}
    for mid, md in modules.items():
        group = sorted([(ex, src, ems['lean']) for ex, src, ems in rendered
                        if ex.get('lean', {}).get('module') == mid], key=lambda g: md['entries'].index(g[0]['id']))
        out[os.path.join(MECH, 'lean', md['lean']['file'])] = render_module(md, group)
    for ex, src, ems in rendered:
        for prover, em in ems.items():
            if prover == 'lean' and ex['lean'].get('module'):
                continue
            try:
                out[os.path.join(MECH, prover, ex[prover]['file'])] = em.render(src)
            except (IndexError, KeyError, ValueError, TypeError) as e:
                raise FormatError('%s: %s exports of %s: a path does not name a part of the program (%s)'
                                  % (rel(MANIFEST), prover, ex['id'], e))
    out[os.path.join(MECH, LEAN_CLAIMS)] = claims_module('lean', entries)
    out[os.path.join(MECH, ROCQ_CLAIMS)] = claims_module('rocq', entries)
    pages[CATALOG] = with_block(page_text(CATALOG), 'claims-index', '', index_block(CATALOG, entries), rel(CATALOG))
    out.update(pages)
    return out, blocks, sources


def main(argv):
    if argv == ['--self-test']:
        return self_test()
    if argv not in (['--write'], ['--check']):
        sys.exit(__doc__)
    try:
        want, blocks, sources = outputs()
    except FormatError as e:
        print('examples.py: %s' % e, file=sys.stderr)
        return 1
    stale = []
    for path, text in sorted(want.items()):
        try:
            with open(path, encoding='utf-8') as fh:
                cur = fh.read()
        except OSError:
            cur = None
        if cur != text:
            stale.append(rel(path))
            if argv == ['--write']:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, 'w', encoding='utf-8') as fh:
                    fh.write(text)
    orph = orphans({os.path.normpath(p) for p in want}, blocks, sources=sources)
    if orph:
        print('examples.py: orphaned generated outputs (nothing was removed):', file=sys.stderr)
        for o in orph:
            print('  ' + o, file=sys.stderr)
    if argv == ['--write']:
        print('examples.py: %d outputs, %d rewritten' % (len(want), len(stale)))
        return 1 if orph else 0
    if stale:
        print('examples.py --check: out of date with the canonical programs and claims:', file=sys.stderr)
        for p in stale:
            print('  ' + p, file=sys.stderr)
        print('Regenerate them from the repository root with:\n  ' + REGEN, file=sys.stderr)
        return 1
    if orph:
        return 1
    print('examples.py --check: %d outputs up to date, no orphaned outputs' % len(want))
    return 0


# ------------------------------------------------------------------------------------- self-test

def self_test():
    base = {'format': 'socal-program/1', 'id': 'T',
            'symbols': {'types': [['Nat', 0]], 'constructors': [['Z', 0], ['S', 1]], 'regions': [['R', 0]],
                        'atoms': [['L', 0], ['L1', 1]], 'variables': [['f', 0], ['x', 1]]},
            'datatypes': [{'type': 'Nat', 'constructors': [['Z', []], ['S', ['Nat']]]}],
            'functions': [{'name': 'f',
                           'scheme': {'quantified': [['L', 'R'], ['L1', 'R']], 'arguments': [['Nat', ['L', 'R', []]]],
                                      'result': ['Nat', ['L1', 'R', []]]},
                           'parameters': ['x', 'x'],                      # repeated: SoCal rejects it
                           'body': ['val', ['var', 'x']]}],
            'bootstrap': {'region': 'R', 'atom': 'L', 'type': 'Nat'},
            'main': ['case', ['var', 'x'], [['clause', 'S', [['x', ['Nat', ['L', 'R', [['S', 1]]]]],
                                                                ['x', ['Nat', ['L1', 'R', []]]]],
                                             ['data', 'Z', ['L', 'R', []], []]]]]}
    import copy

    def bad(mutate, needle):
        d = copy.deepcopy(base)
        mutate(d)
        try:
            Program(d, 'fixture')
        except FormatError as e:
            assert needle in str(e), (needle, str(e))
            return
        raise AssertionError('accepted: ' + needle)

    p = Program(copy.deepcopy(base), 'fixture')
    # a repeated name in a binding group (parameters, clause binders) is a valid file, emitted unchanged
    cfg = {'namespace': 'X', 'loc': 'root', 'exports': [['P', 'program'], ['fd', 'functions/0']]}
    lean = Lean(p, cfg).render('fixture')
    assert 'fd : FunDecl :=\n  ⟨vf, ⟨[(aL, rR), (aL1, rR)], [⟨tNat, Loc.root aL rR⟩], ⟨tNat, Loc.root aL1 rR⟩⟩, [vx, vx],' in lean, lean
    assert '.mk kS [(vx, ⟨tNat, ⟨aL, ⟨rR, [⟨kS, 1⟩]⟩⟩⟩), (vx, ⟨tNat, Loc.root aL1 rR⟩)]' in lean, lean
    rocq = Rocq(p, {'loc': 'MkLoc', 'exports': [['P', 'program']]}).render('fixture')
    assert '[(MkVar 1); (MkVar 1)]' in rocq and '[((MkVar 1), (MkLTy (MkTy 0) (MkLoc (MkAtom 0) (MkPos (MkRegion 0) [MkKey (MkCon 1) 1])))); ((MkVar 1)' in rocq, rocq
    lst = listing(p)
    empty = copy.deepcopy(base)
    empty['main'] = ['case', ['var', 'x'], []]
    assert listing(Program(empty, 'fixture'))[-1].endswith('case x of {}'), listing(Program(empty, 'fixture'))
    empty['datatypes'].append({'type': 'Nat', 'constructors': []})
    assert listing(Program(empty, 'fixture'))[1] == 'data Nat', listing(Program(empty, 'fixture'))
    assert 'f x x =' in lst and '    S (x : Nat@L^{R.(S,1)}, x : Nat@L1^R) -> Z L^R []' in lst, lst
    # invalid structure is refused, with the path
    bad(lambda d: d.pop('main'), "missing ['main']")
    bad(lambda d: d['symbols']['atoms'].append(['L', 7]), 'declared twice')
    bad(lambda d: d['symbols']['atoms'].append(['L9', 0]), 'used twice')
    bad(lambda d: d.__setitem__('main', ['val', ['var', 'y']]), "main/1/1: 'y' is not a declared variable")
    bad(lambda d: d.__setitem__('main', ['lett', 'x']), 'not one of the forms')
    bad(lambda d: d.__setitem__('main', ['data', 'Z', ['L', 'R', [['S', 0]]], []]), 'index ≥ 1')
    bad(lambda d: d['bootstrap'].__setitem__('type', 'S'), "'S' is not a declared type")
    library_self_test()
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 'dup.json')
        with open(f, 'w') as fh:
            fh.write('{"format": "socal-program/1", "format": "x"}')
        try:
            load_json(f)
            raise AssertionError('a duplicate key was accepted')
        except FormatError as e:
            assert 'duplicate key' in str(e), e
    # an export that names a part of another form is refused (the program changed shape)
    try:
        Lean(p, {'namespace': 'X', 'loc': 'root', 'exports': [['m', 'main', 'let']]})
        raise AssertionError('a shifted export was accepted')
    except FormatError as e:
        assert 'is a case, the manifest expects a let' in str(e), e
    # a Lean renumbering changes the symbol definitions
    assert 'def kS : Con := ⟨7⟩' in Lean(p, dict(cfg, ids={'constructors': {'S': 7}})).render('fixture')
    # manifest structure
    good = {'format': 'socal-manifest/1', 'examples': [{'id': 'T', 'program': 'T.program.json',
            'claims': 'T.claims.json', 'listing': {'page': 'x.md'},
            'rocq': {'file': 'x.v', 'loc': 'MkLoc', 'exports': [['P', 'program']]}}]}
    check_manifest(good)
    for mutate, needle in ((lambda m: m['examples'][0]['rocq'].__setitem__('loc', 'root'), "is not one of"),
                           (lambda m: m['examples'][0]['rocq'].__setitem__('Ids', {}), 'keys are'),
                           (lambda m: m['examples'][0]['rocq'].__setitem__('ids', {'types': {'Nat': -3}}), 'natural'),
                           (lambda m: m['examples'][0]['rocq']['exports'].append(['P', 'main']), 'exported twice'),
                           (lambda m: m['examples'][0].pop('listing'), 'missing')):
        m = copy.deepcopy(good)
        mutate(m)
        try:
            check_manifest(m)
            raise AssertionError('accepted: ' + needle)
        except FormatError as e:
            assert needle in str(e) and 'examples/0 (T)' in str(e), e
    # variants: several programs of one example on its page, each with its own id, files and outputs
    def var(v, page='x.md', **kw):
        e = {'id': 'T.' + v, 'example': 'T', 'program': 'T.%s.program.json' % v, 'claims': 'T.%s.claims.json' % v,
             'listing': {'page': page}, 'lean': {'file': 'SoCal/P/T_%s.lean' % v, 'namespace': 'X.T.' + v,
                                                 'loc': 'root', 'exports': [['P', 'program']]}}
        e.update(kw)
        return e
    vm = {'format': 'socal-manifest/1', 'examples': [var('A'), var('B')]}
    check_manifest(vm)
    assert variant_name(vm['examples'][1]) == 'B' and variant_name(good['examples'][0]) is None
    assert anchor('T.B') == 't-b' and anchor('L07') == 'l07'
    for mutate, needle in (
            (lambda m: m['examples'].append(var('A', page='y.md')), 'ids are distinct'),
            (lambda m: m['examples'].append(var('a', page='x.md')), 'ids are distinct (ignoring case'),
            (lambda m: m['examples'][1].__setitem__('id', 'U.B'), '"<example>.<Variant>"'),
            (lambda m: m['examples'][1].__setitem__('id', 'T.B.C'), '"<example>.<Variant>"'),
            (lambda m: m['examples'][1].pop('example'), 'only a variant'),
            (lambda m: m['examples'][1].__setitem__('listing', {'page': 'y.md'}), 'not on one'),
            (lambda m: m['examples'].append(dict(good['examples'][0], id='V', listing={'page': 'x.md'})),
             'share a page only as variants of one example'),
            (lambda m: m['examples'].append(dict(good['examples'][0], listing={'page': 'z.md'})),
             'also a single-program entry'),
            (lambda m: m['examples'][1]['lean'].__setitem__('file', 'SoCal/P/T_A.lean'), 'both generate the lean'),
            (lambda m: m['examples'].append(dict(good['examples'][0], id='V', listing={'page': 'v.md'},
                                                 lean=dict(var('A')['lean'], file='SoCal/P/V.lean'))),
             'both generate the lean namespace'),
            (lambda m: m['examples'][1]['lean']['exports'].append(['X.T.b', 'bootstrap']), '"SoCal.…"'),
            (lambda m: m['examples'][1]['lean'].__setitem__('symbols_from', []), 'symbols_from'),
            (lambda m: m['examples'][1]['lean'].__setitem__('symbols_from', [
                {'module': 'SoCal.M', 'namespace': 'SoCal.N', 'sorts': ['types']},
                {'module': 'SoCal.M2', 'namespace': 'SoCal.N', 'sorts': ['atoms']}]), 'distinct namespaces')):
        m = copy.deepcopy(vm)
        mutate(m)
        try:
            check_manifest(m)
            raise AssertionError('accepted: ' + needle)
        except FormatError as e:
            assert needle in str(e), (needle, str(e))
    # determinism: the same input gives the same bytes
    assert Lean(Program(copy.deepcopy(base), 'fixture'), cfg).render('fixture') == lean
    claims_self_test(p, cfg)
    references_self_test(p)
    configurations_self_test()
    modules_self_test()
    print('examples.py self-test: loader, emitters, listing, claims and orphans ok')
    return 0


def configurations_self_test():
    """Runtime configurations: structure, emission of the state as given (repeated writes in order, no
    binding the source does not list, free variables), listing, manifest keys, and claims kept apart from
    program claims."""
    import copy
    import tempfile
    base = {'format': 'socal-configuration/1', 'id': 'C',
            'symbols': {'types': [['Nat', 0]], 'constructors': [['Z', 0], ['S', 1]], 'regions': [['R', 0]],
                        'atoms': [['L', 0], ['L2', 2]], 'variables': [['x', 0]]},
            'datatypes': [{'type': 'Nat', 'constructors': [['Z', []], ['S', ['Nat']]]}],
            'functions': [],
            'bootstrap': {'region': 'R', 'atom': 'L', 'type': 'Nat'},
            'store': [['R', [], 0, 'Z'], ['R', [['S', 1]], 0, 'Z'], ['R', [], 0, 'S']],
            'locations': [[['L2', 'R', []], 0], [['L', 'R', [['S', 1]]], 3]],
            'expression': ['data', 'S', ['L', 'R', []], [['var', 'x']]]}

    def bad(mutate, needle):
        d = copy.deepcopy(base)
        mutate(d)
        try:
            load_source(d, 'fixture')
        except FormatError as e:
            assert needle in str(e), (needle, str(e))
            return
        raise AssertionError('accepted: ' + needle)
    c = load_source(copy.deepcopy(base), 'fixture')
    assert isinstance(c, Configuration) and c.SOURCE == 'configuration' and c.cursors() == [0, 3]
    assert not isinstance(load_source(dict(
        {k: v for k, v in base.items() if k not in ('store', 'locations', 'expression')},
        format='socal-program/1', main=['val', ['var', 'x']]), 'fixture'), Configuration)
    exports = [['DD', 'datatypes'], ['FD', 'functions'], ['b', 'bootstrap'], ['S', 'store'], ['M', 'locations'],
               ['e', 'expression']]
    lean = Lean(c, {'namespace': 'X', 'loc': 'root', 'exports': exports}).render('fixture')
    # the store as given: three events, the first and third at one address, in order
    assert ('def S : Store := [(⟨⟨rR, []⟩, 0⟩, kZ), (⟨⟨rR, [⟨kS, 1⟩]⟩, 0⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)]'
            in lean), lean
    # the map binds exactly the listed locations: not the bootstrap location L^R
    assert ('def M : MEnv := Function.update (Function.update (fun _ => none) (Loc.root aL2 rR) (some c0)) '
            '⟨aL, ⟨rR, [⟨kS, 1⟩]⟩⟩ (some c3)' in lean), lean
    assert 'Loc.root aL rR) (some' not in lean
    assert 'def c0 : Cursor := .mk 0 fun _ => none' in lean and 'def c3 : Cursor := .mk 3 fun _ => none' in lean
    # the free variable is emitted unchanged
    assert 'def e : Expr :=\n  .datacon kS (Loc.root aL rR) [.var vx]' in lean, lean
    assert 'def FD : List FunDecl := []' in lean and 'Edit the configuration file' in lean
    empty = copy.deepcopy(base)
    empty['store'], empty['locations'] = [], []
    el = Lean(load_source(empty, 'fixture'), {'namespace': 'X', 'loc': 'root', 'exports': exports}).render('f')
    assert 'def M : MEnv := fun _ => none' in el and 'def S : Store := []' in el and 'Cursor' not in el, el
    assert listing(c) == ['data Nat = Z | S Nat', 'bootstrap (R, L, Nat)',
                          'S = [R.ε[0] ↦ Z, R.(S,1)[0] ↦ Z, R.ε[0] ↦ S]', 'M = {L2^R ↦ ⟨0⟩, L^{R.(S,1)} ↦ ⟨3⟩}',
                          'e = S L^R [x]'], listing(c)
    assert listing(load_source(empty, 'fixture'))[2:4] == ['S = ε', 'M = {}']
    # structure errors
    bad(lambda d: d.pop('store'), "missing ['store']")
    bad(lambda d: d.__setitem__('main', d.pop('expression')), "unexpected ['main']")
    bad(lambda d: d['locations'].append([['L2', 'R', []], 1]), 'is bound twice')
    bad(lambda d: d['locations'][0].__setitem__(1, -1), 'root index')
    bad(lambda d: d['locations'][0].__setitem__(1, {'idx': 0}), 'root index')
    bad(lambda d: d['store'].append(['R', [], 0]), 'an event is')
    bad(lambda d: d['store'].append(['R', [], 0, 'Q']), "'Q' is not a declared constructor")
    bad(lambda d: d['store'].append(['R', [['S', 0]], 0, 'Z']), 'index ≥ 1')
    try:
        Lean(c, {'namespace': 'X', 'loc': 'root', 'exports': exports + [['c3', 'store']]})
        raise AssertionError('an export named like a cursor was accepted')
    except FormatError as e:
        assert 'name of a generated cursor' in str(e), e
    bad(lambda d: d.__setitem__('format', 'socal-configuration/2'), "format is 'socal-configuration/2', not one of")
    # a configuration has no `program` part, and no Rocq output
    try:
        Lean(c, {'namespace': 'X', 'loc': 'root', 'exports': [['P', 'program']]})
        raise AssertionError('a program export of a configuration was accepted')
    except FormatError as e:
        assert "unknown root 'program'" in str(e), e
    man = {'format': 'socal-manifest/1', 'examples': [{'id': 'C', 'configuration': 'C.configuration.json',
           'claims': 'C.claims.json', 'listing': {'page': 'c.md'},
           'lean': {'file': 'SoCal/P/C.lean', 'namespace': 'X', 'loc': 'root', 'exports': exports}}]}
    check_manifest(man)
    assert src_key(man['examples'][0]) == 'configuration'
    for mutate, needle in ((lambda m: m['examples'][0].__setitem__('program', 'C.program.json'), 'exactly one'),
                           (lambda m: m['examples'][0].pop('configuration'), 'exactly one'),
                           (lambda m: m['examples'][0].__setitem__('rocq', {'file': 'x.v', 'loc': 'MkLoc',
                                                                            'exports': []}), 'Lean output only')):
        m = copy.deepcopy(man)
        mutate(m)
        try:
            check_manifest(m)
            raise AssertionError('accepted: ' + needle)
        except FormatError as e:
            assert needle in str(e), (needle, str(e))
    # claims: a configuration's claims are configuration rejections, and a program has none
    ex = dict(man['examples'][0])
    with tempfile.TemporaryDirectory() as mech:
        os.makedirs(os.path.join(mech, 'lean', 'SoCal', 'M'))
        with open(os.path.join(mech, 'lean', 'SoCal', 'M', 'C.lean'), 'w') as fh:
            fh.write('theorem rejected : True := trivial\n')
        cl = {'id': 'C.rejection', 'kind': 'rejection', 'predicate': 'ill-formed-configuration', 'bootstrap': 'fixed',
              'evidence': [{'prover': 'lean', 'module': 'SoCal.M.C', 'declaration': 'SoCal.M.C.rejected', 'from': []}]}
        good = {'format': 'socal-claims/2', 'id': 'C', 'classification': 'illegal', 'claims': [cl], 'illustrations': []}
        check_claims(copy.deepcopy(good), 'fixture', 'C', c, ex, mech)
        em = Lean(c, ex['lean'])
        assert shape('lean', cl, cl['evidence'][0], ex, em) == 'SoCal.Examples.Claim.IllFormedConfig X.DD X.FD X.b X.S X.M X.e'
        assert expected(cl, c).startswith('no `Θ` and no result type `τ`') and 'bootstrap `L^R : Nat`' in expected(cl, c)
        for mutate, needle in ((lambda g: g['claims'][0].__setitem__('predicate', 'not-typable'), 'claims are about programs'),
                               (lambda g: g['claims'][0].update(predicate='not-typable', bootstrap='every'),
                                'claims are about programs'),
                               (lambda g: g['claims'][0].__setitem__('bootstrap', 'every'), 'no statement shape'),
                               (lambda g: g.update(classification='legal', claims=[dict(
                                   cl, id='C.admission', kind='admission', **{})]), 'admission claims are about programs')):
            g = copy.deepcopy(good)
            mutate(g)
            for k in ('predicate', 'bootstrap'):
                if g['claims'][0]['kind'] == 'admission':
                    g['claims'][0].pop(k, None)
            try:
                check_claims(g, 'fixture', 'C', c, ex, mech)
                raise AssertionError('accepted: ' + needle)
            except FormatError as e:
                assert needle in str(e), (needle, str(e))
        # the configuration predicate on a program
        prog = Program(dict({k: v for k, v in base.items() if k not in ('store', 'locations', 'expression')},
                            format='socal-program/1', main=['val', ['var', 'x']]), 'fixture')
        try:
            check_claims(copy.deepcopy(good), 'fixture', 'C', prog, ex, mech)
            raise AssertionError('a configuration predicate on a program was accepted')
        except FormatError as e:
            assert 'is a predicate about a runtime configuration' in str(e), e
        # a configuration claim needs every part of the state exported
        short = dict(ex, lean=dict(ex['lean'], exports=exports[:-1]))
        try:
            shape('lean', cl, cl['evidence'][0], short, Lean(c, short['lean']))
            raise AssertionError('a configuration claim without the term exported was accepted')
        except FormatError as e:
            assert 'needs the datatypes and functions and bootstrap and store and locations and expression' in str(e), e


def modules_self_test():
    """Shared modules: manifest structure and membership, one definition per symbol, references to earlier
    entries only, and the module rendered once with each entry's exports."""
    import copy

    def prog(ident, atoms, main, boot='L'):
        return Program({'format': 'socal-program/1', 'id': ident,
                        'symbols': {'types': [['Nat', 0]], 'constructors': [['Z', 0], ['S', 1]], 'regions': [['R', 0]],
                                    'atoms': atoms, 'variables': []},
                        'datatypes': [{'type': 'Nat', 'constructors': [['Z', []], ['S', ['Nat']]]}], 'functions': [],
                        'bootstrap': {'region': 'R', 'atom': boot, 'type': 'Nat'}, 'main': main}, ident)

    def entry(ident, exports):
        return {'id': ident, 'program': ident + '.program.json', 'claims': ident + '.claims.json',
                'listing': {'page': ident + '.md'}, 'lean': {'module': 'w', 'loc': 'root', 'exports': exports}}
    man = {'format': 'socal-manifest/1',
           'modules': [{'id': 'w', 'lean': {'file': 'SoCal/Examples/Programs/W.lean', 'namespace': 'SoCal.W'},
                        'entries': ['A', 'B']}],
           'examples': [entry('A', [['decls', 'datatypes'], ['P1', 'program'], ['b1', 'bootstrap']]),
                        entry('B', [['SoCal.W.decls', 'datatypes'], ['P2', 'program'], ['SoCal.W.b1', 'bootstrap']])]}
    m = copy.deepcopy(man)
    check_manifest(m)
    check_manifest(m)       # idempotent: the entries carry the module's file and namespace after the first check
    assert m['examples'][1]['lean']['file'] == 'SoCal/Examples/Programs/W.lean'
    for mutate, needle in (
            (lambda m: m['examples'].pop(1), 'module w needs the entry B, which the manifest does not have'),
            (lambda m: m['examples'][0]['lean'].__setitem__('module', 'v'), "'v' is not a module of the manifest"),
            (lambda m: m['modules'][0]['entries'].pop(), 'B names module w, which does not list it'),
            (lambda m: m['modules'][0].__setitem__('entries', ['B', 'A']), 'keep one order'),
            (lambda m: m['examples'][0]['lean'].__setitem__('ids', {}), 'an entry of a shared module has the keys'),
            (lambda m: m['examples'][0]['lean'].__setitem__('file', 'SoCal/X.lean'),
             'an entry of a shared module has the keys'),
            (lambda m: m['modules'].append(dict(m['modules'][0])), 'declared twice'),
            (lambda m: m['modules'][0]['lean'].__setitem__('file', 'W.lean'), '"entries"'),
            (lambda m: m['examples'].append(dict(entry('C', [['P3', 'program']]), lean={
                'file': 'SoCal/Examples/Programs/W.lean', 'namespace': 'SoCal.C', 'loc': 'root',
                'exports': [['P3', 'program']]})), 'both generate the lean')):
        mm = copy.deepcopy(man)
        mutate(mm)
        try:
            check_manifest(mm)
            raise AssertionError('accepted: ' + needle)
        except FormatError as e:
            assert needle in str(e), (needle, str(e))
    a = prog('A', [['L', 0]], ['data', 'Z', ['L', 'R', []], []])
    b = prog('B', [['L', 0], ['L1', 1]], ['data', 'S', ['L', 'R', []], [['loc', ['L1', 'R', []]]]])
    exa, exb = m['examples']
    ema, emb = Lean(a, exa['lean']), Lean(b, exb['lean'])
    link_references([(exa, 'A.program.json', {'lean': ema}), (exb, 'B.program.json', {'lean': emb})])
    assert emb.ref_imports == []       # the referenced part is in the same file: no import of itself
    text = render_module(m['modules'][0], [(exa, 'A.program.json', ema), (exb, 'B.program.json', emb)])
    assert text.count('def tNat : Ty := ⟨0⟩') == 1 and text.count('def aL : Atom := ⟨0⟩') == 1, text
    assert 'def aL1 : Atom := ⟨1⟩' in text and 'import SoCal.StaticDefs\n\nnamespace SoCal.W' in text, text
    assert text.index('-- A (A.program.json)') < text.index('def P1') < text.index('-- B (B.program.json)') \
        < text.index('example : SoCal.W.decls =') < text.index('def P2 : Program := ⟨SoCal.W.decls, [], ')
    # an export of one entry with the name of a later entry's symbol is refused (both orders)
    a2 = Lean(a, dict(exa['lean'], exports=exa['lean']['exports'] + [['aL1', 'main']]))
    for order in ([(exa, 'A', a2), (exb, 'B', emb)], [(exb, 'B', Lean(b, dict(exb['lean'], exports=[
            ['P2', 'program']]))), (exa, 'A', a2)]):
        try:
            link_references([(x, s_, {'lean': e}) for x, s_, e in order])
            raise AssertionError('a symbol and an export of one name were accepted')
        except FormatError as e:
            assert 'both declare SoCal.W.aL1' in str(e), e
    # a reference to a later entry of the module is refused
    try:
        link_references([(exb, 'B.program.json', {'lean': emb}), (exa, 'A.program.json', {'lean': ema})])
        raise AssertionError('a reference to a later entry was accepted')
    except FormatError as e:
        assert 'which comes later in module w' in str(e), e
    # a shared symbol with two ids, or an id with two names, is refused
    for atoms, needle in (([['L', 0], ['L1', 2]], None), ([['L', 3], ['L1', 1]], "the atom 'L' is 0 in A and 3 in B"),
                          ([['L', 0], ['L2', 1], ['L1', 2]], None), ([['L1', 1], ['L2', 0]], "the atom id 0 names both")):
        bb = prog('B', atoms, ['data', 'Z', [atoms[0][0], 'R', []], []], boot=atoms[0][0])
        try:
            render_module(m['modules'][0], [(exa, 'A', ema), (exb, 'B', Lean(bb, exb['lean']))])
            assert needle is None, needle
        except FormatError as e:
            assert needle and needle in str(e), (needle, str(e))


def library_self_test():
    """Libraries: structure, assembly (order, repetition, symbols), errors, Lean emission."""
    import copy
    lib_data = {'format': 'socal-library/1', 'id': 'base',
                'symbols': {'types': [['Nat', 0]], 'constructors': [['Z', 0], ['S', 1]], 'regions': [['R1', 1]],
                            'atoms': [['L1', 1], ['L2', 2]], 'variables': [['g', 10], ['y', 11]]},
                'datatypes': [{'doc': 'naturals', 'type': 'Nat', 'constructors': [['Z', []], ['S', ['Nat']]]}],
                'functions': [{'name': 'g', 'scheme': {'quantified': [['L1', 'R1'], ['L2', 'R1']],
                                                       'arguments': [['Nat', ['L1', 'R1', []]]],
                                                       'result': ['Nat', ['L2', 'R1', []]]},
                               'parameters': ['y'], 'body': ['val', ['var', 'y']]}]}
    lib = Library(copy.deepcopy(lib_data), 'lib')
    assert lib.docs == {('datatypes', 'Nat'): 'naturals'} and set(lib.functions) == {'g'}
    libs = {'base': lib}
    cfgs = {'base': {'id': 'base', 'file': 'base.library.json',
                     'lean': {'file': 'SoCal/Examples/Programs/BaseLib.lean', 'namespace': 'B', 'names_namespace': 'B.N'}}}
    local = {'name': 'h', 'scheme': {'quantified': [['L', 'R']], 'arguments': [], 'result': ['Nat', ['L', 'R', []]]},
             'parameters': [], 'body': ['app', 'g', [['L', 'R', []], ['L', 'R', []]], []]}
    prog = {'format': 'socal-program/1', 'id': 'T',
            'symbols': {'types': [['Nat', 0]], 'constructors': [], 'regions': [['R', 0]], 'atoms': [['L', 0]],
                        'variables': [['h', 20]]},
            'datatypes': [{'library': 'base', 'datatype': 'Nat'}],
            'functions': [{'library': 'base', 'function': 'g'}, local, {'library': 'base', 'function': 'g'}],
            'bootstrap': {'region': 'R', 'atom': 'L', 'type': 'Nat'},
            'main': ['app', 'g', [['L', 'R', []], ['L', 'R', []]], []]}
    data, refs, origin = assemble(copy.deepcopy(prog), libs, 'fx')
    # order kept, each selection replaced in place, a repeated selection repeated
    assert [f['name'] for f in data['functions']] == ['g', 'h', 'g'] and data['functions'][1] == local
    assert refs['functions'] == {0: ('base', 'g'), 2: ('base', 'g')} and refs['datatypes'] == {0: ('base', 'Nat')}
    # an identical pair given by both is one symbol, provided by the library
    assert origin['types'] == {'Nat': 'base'} and origin['variables'] == {'g': 'base', 'y': 'base'}
    p = Program(data, 'fx')
    em = Lean(p, {'namespace': 'X', 'loc': 'root', 'exports': [['P', 'program'], ['b', 'bootstrap']]},
              (refs, origin, cfgs))
    text = em.render('fx')
    assert 'import SoCal.Examples.Programs.BaseLib' in text and 'open SoCal B B.N' in text, text
    assert 'def tNat' not in text and 'def vg' not in text and 'def vh : Var := ⟨20⟩' in text, text
    assert 'def P : Program := ⟨[B.dNat], [B.g, ⟨vh,' in text and '⟩, B.g], .app vg' in text, text
    assert em.qname('types', 'Nat') == 'B.tNat' and em.qname('variables', 'y') == 'B.N.vy'
    lt = render_library(lib, cfgs['base']['lean'], 'base.library.json')
    assert 'namespace B\n' in lt and 'namespace N\n' in lt and '/-- naturals -/\ndef dNat : DataDecl' in lt, lt
    assert 'def g : FunDecl :=\n  ⟨vg, ⟨[(aL1, rR1), (aL2, rR1)]' in lt, lt
    full = '\n'.join(listing(p))
    assert 'g [L^R, L^R] []' in full and 'g y =' in full and 'h =' in full, full   # the full program
    # a program that selects without the declarations it calls is assembled (admission is the prover's)
    assemble(dict(copy.deepcopy(prog), datatypes=[]), libs, 'fx')

    def bad(mutate, needle, lib_mut=None):
        d, ld = copy.deepcopy(prog), copy.deepcopy(lib_data)
        mutate(d)
        try:
            if lib_mut:
                lib_mut(ld)
            ls = {'base': Library(ld, 'lib')}
            dd, rr, oo = assemble(d, ls, 'fx')
            pp = Program(dd, 'fx')
            Lean(pp, {'namespace': 'X', 'loc': 'root', 'exports': [['P', 'program'], ['h', 'functions/0']]},
                 (rr, oo, cfgs))
        except FormatError as e:
            assert needle in str(e), (needle, str(e))
            return
        raise AssertionError('accepted: ' + needle)
    bad(lambda d: d['functions'].__setitem__(0, {'library': 'base', 'function': 'gg'}), "library 'base' has no function 'gg'")
    bad(lambda d: d['datatypes'].__setitem__(0, {'library': 'nope', 'datatype': 'Nat'}), "library 'nope' is not declared")
    bad(lambda d: d['functions'].__setitem__(0, {'library': 'base', 'function': 'g', 'x': 1}), 'a selection is')
    bad(lambda d: d['symbols']['variables'].append(['y', 12]), "'y' is 12 here but 11 in library 'base'")
    bad(lambda d: d['symbols']['variables'].append(['z', 11]), "id 11 is 'z' here but 'y' in library 'base'")
    bad(lambda d: None, "export 'h' at 'functions/0' is part of a library declaration")
    bad(lambda d: None, "declares function 'g' twice", lambda ld: ld['functions'].append(ld['functions'][0]))
    bad(lambda d: None, "is a keyword or another constant", lambda ld: (
        ld['symbols']['variables'].append(['dNat', 12]),
        ld['functions'].append(dict(ld['functions'][0], name='dNat'))))
    try:
        Lean(p, {'namespace': 'X', 'loc': 'root', 'exports': [], 'ids': {'types': {'Nat': 9}}}, (refs, origin, cfgs))
        raise AssertionError('accepted ids on a library symbol')
    except FormatError as e:
        assert 'renumbers a symbol a library provides' in str(e), e
    two = {'base': lib, 'other': Library(dict(copy.deepcopy(lib_data), id='other'), 'lib2')}
    try:
        assemble(dict(copy.deepcopy(prog), functions=[{'library': 'base', 'function': 'g'},
                                                      {'library': 'other', 'function': 'g'}]), two, 'fx')
        raise AssertionError('accepted a symbol from two libraries')
    except FormatError as e:
        assert "provided by libraries 'base' and 'other'" in str(e), e
    # only the selected declarations' symbols, by sort: a library datatype not selected leaves its symbols free
    assert lib.used(lib.functions['g'])['constructors'] == {} and lib.used(lib.functions['g'])['types'] == {'Nat': 0}
    bad(lambda d: None, 'format is', lambda ld: ld.__setitem__('format', 'socal-library/2'))
    bad(lambda d: None, "is not a declared variable", lambda ld: ld['functions'][0].__setitem__('parameters', ['q']))


def claims_self_test(p, cfg):
    """Claims validation, claim shapes and orphan detection, on a fixture tree."""
    import copy
    import tempfile
    with tempfile.TemporaryDirectory() as mech:
        def write(path, text):
            full = os.path.join(mech, path)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, 'w', encoding='utf-8') as fh:
                fh.write(text)
        write('lean/SoCal/Ex/T.lean', 'theorem admitted : True := trivial\ntheorem claim_run : True := trivial\n'
              'theorem run : True := trivial\n')
        write('rocq/SoCal/Ex/T.v', 'Theorem t_admitted : True.\n')
        ex = {'id': 'T', 'lean': dict(cfg, exports=[['P', 'program'], ['b', 'bootstrap']])}
        ev = {'prover': 'lean', 'module': 'SoCal.Ex.T', 'declaration': 'SoCal.Ex.T.admitted', 'from': []}
        good = {'format': 'socal-claims/2', 'id': 'T', 'classification': 'legal', 'illustrations': [],
                'claims': [{'id': 'T.admission', 'kind': 'admission', 'evidence': [ev]},
                           {'id': 'T.run', 'kind': 'run', 'steps': 3, 'final_store': [['R', [['S', 1]], 0, 'Z']],
                            'evidence': [dict(ev, declaration='SoCal.Ex.T.claim_run', counts_steps=True,
                                              **{'from': ['SoCal.Ex.T.run']})]}]}
        write('lean/SoCal/Ex/T.lean', 'theorem admitted : True := trivial\ntheorem claim_run : True := trivial\n'
              'theorem run : True := trivial\ntheorem claim_execution : True := trivial\n')
        good['claims'].append({'id': 'T.execution', 'kind': 'execution', 'steps': None,
                               'final_store': [['R', [], 0, 'S']], 'result': ['S', ['Z']],
                               'evidence': [dict(ev, declaration='SoCal.Ex.T.claim_execution', counts_steps=False,
                                                 **{'from': ['SoCal.Ex.T.run']})]})
        # a Lean-only claim set is valid
        check_claims(copy.deepcopy(good), 'fx', 'T', p, ex, mech)

        def bad(mutate, needle, ex=ex):
            c = copy.deepcopy(good)
            mutate(c)
            try:
                check_claims(c, 'fx', 'T', p, ex, mech)
            except FormatError as e:
                assert needle in str(e), (needle, str(e))
                return
            raise AssertionError('accepted: ' + needle)
        ev0 = lambda c: c['claims'][0]['evidence'][0]
        bad(lambda c: ev0(c).__setitem__('declaration', 'SoCal.Ex.T.admited'), "declares nothing named 'admited'")
        bad(lambda c: ev0(c).__setitem__('declaration', 'admitted'), 'not a fully qualified name')
        bad(lambda c: ev0(c).__setitem__('module', 'SoCal.Ex.U'), 'has no source file')
        bad(lambda c: c['claims'][1]['evidence'][0]['from'].append('SoCal.Ex.T.ran'), "declares nothing named 'ran'")
        bad(lambda c: c['claims'][0]['evidence'].append(dict(ev, prover='rocq', module='SoCal.Ex.T',
                                                             declaration='SoCal.Ex.T.t_admitted')),
            'the manifest has no rocq output')
        rex = dict(ex, rocq={'file': 'x.v', 'loc': 'MkLoc', 'exports': [['P', 'program']]})
        bad(lambda c: c['claims'][0]['evidence'].append(dict(ev, prover='rocq', module='SoCal.Ex.T',
                                                             declaration='SoCal.Ex.U.t_admitted')),
            'Rocq names are qualified by their module', rex)
        bad(lambda c: c['claims'][1]['evidence'][0].__setitem__('counts_steps', False), 'no evidence counts steps')
        bad(lambda c: c['claims'][1].__setitem__('final_store', [['R', [], 0, 'Q']]), "'Q' is not a declared constructor")
        bad(lambda c: c['claims'][0].__setitem__('kind', 'termination'), 'is not one of')
        bad(lambda c: c['claims'][2].pop('result'), 'a claim of kind execution has the data keys')
        bad(lambda c: c['claims'][2].__setitem__('steps', 4), 'no evidence counts steps')
        bad(lambda c: c['claims'][2]['evidence'][0].pop('counts_steps'), 'evidence has the keys')
        bad(lambda c: (c['claims'].pop(2), c['claims'].append(
            {'id': 'T.read-back', 'kind': 'read-back', 'result': ['Z'], 'evidence': [ev]})),
            'may concern different executions')
        bad(lambda c: c['claims'][0].__setitem__('id', 'T.admitted'), '<example>.<kind>')
        bad(lambda c: c.__setitem__('classification', 'illegal'), 'claims are rejections, at least one')
        bad(lambda c: c['claims'].__setitem__(0, {'id': 'T.rejection', 'kind': 'rejection', 'predicate': 'unsafe',
                                                  'bootstrap': 'every', 'evidence': [ev]}), 'no statement shape')
        bad(lambda c: c['illustrations'].append({'prover': 'lean', 'module': 'SoCal.Ex.T',
                                                 'declaration': 'SoCal.Ex.T.nothing', 'shows': 'x'}),
            "declares nothing named 'nothing'")
        # rejections: a shape exists per predicate, bootstrap scope and prover
        rej = {'id': 'T.rejection', 'kind': 'rejection', 'predicate': 'inconsistent-annotations-only',
               'bootstrap': 'fixed', 'evidence': [ev]}
        bad(lambda c: c['claims'].__setitem__(0, dict(rej, bootstrap='every')), 'no statement shape')
        bad(lambda c: c['claims'].__setitem__(0, dict(rej, predicate='not-typable', bootstrap='some')),
            'no statement shape')
        bad(lambda c: (c.__setitem__('classification', 'illegal'), c.__setitem__('claims', [dict(
            rej, evidence=[dict(ev, prover='rocq', module='SoCal.Ex.T', declaration='SoCal.Ex.T.t_admitted')])])),
            'rocq has no statement shape for the rejection', rex)
        ok = copy.deepcopy(good)
        ok['classification'], ok['claims'] = 'illegal', [rej]
        check_claims(ok, 'fx', 'T', p, ex, mech)
        # shapes: the program's generated names and the claim's data, at the prover's encoding
        em = Lean(p, ex['lean'])
        st = shape('lean', good['claims'][1], good['claims'][1]['evidence'][0], ex, em)
        assert st == ('SoCal.Examples.Claim.RunSteps X.P X.b 3 [(⟨⟨X.rR, [⟨X.kS, 1⟩]⟩, 0⟩, X.kZ)]'), st
        # whole_store: a counted Lean execution only; its shape adds the store size
        wsc = dict(good['claims'][2], steps=4, whole_store={'events': 9, 'write_once': True},
                   evidence=[dict(good['claims'][2]['evidence'][0], counts_steps=True)])
        st = shape('lean', wsc, wsc['evidence'][0], ex, em)
        assert st.startswith('SoCal.Examples.Claim.ExecStepsStore X.P X.b 4 9 [('), st
        assert '9 events in all, no address written twice' in expected(wsc, p)
        assert kind_title(wsc) == 'execution (run with result, whole store)'
        assert kind_title(good['claims'][2]) == 'execution (run with result)'
        assert 'whole store' in evidence_cell(os.path.join(MECH, 'x.md'), wsc['evidence'][0], wsc)
        bad(lambda c: c['claims'].__setitem__(2, dict(wsc, whole_store={'events': 9, 'write_once': False})),
            'whole_store: {"events"')
        bad(lambda c: c['claims'].__setitem__(2, dict(wsc, whole_store={'events': 9, 'write_once': True}, steps=None,
                                                      evidence=good['claims'][2]['evidence'])),
            'only for a counted execution')
        bad(lambda c: c['claims'].__setitem__(2, dict(wsc, evidence=[dict(wsc['evidence'][0], counts_steps=False)])),
            'only for Lean evidence that counts steps')
        check_claims(dict(copy.deepcopy(good), claims=[good['claims'][0], good['claims'][1], wsc]), 'fx', 'T', p, ex,
                     mech)
        # a rejection at the program's own bootstrap names it; at every bootstrap, the program alone
        st = shape('lean', rej, ev, ex, em)
        assert st == 'SoCal.Examples.Claim.InconsistentOnly X.P X.b', st
        st = shape('lean', dict(rej, predicate='not-typable', bootstrap='every'), ev, ex, em)
        assert st == 'SoCal.Examples.Claim.UntypableEvery X.P', st
        assert 'at its bootstrap `L^R : Nat`' in expected(rej, p) and 'only it' in expected(rej, p)
        assert expected(dict(rej, predicate='not-typable', bootstrap='every'), p).endswith('at every bootstrap')
        # not-typable at the program's own bootstrap: a different shape from every bootstrap, Lean only
        fx = dict(rej, predicate='not-typable')
        assert shape('lean', fx, ev, ex, em) == 'SoCal.Examples.Claim.UntypableAt X.P X.b'
        assert expected(fx, p).endswith('at its bootstrap `L^R : Nat` (not claimed at other bootstraps)'), expected(fx, p)
        assert REJECTIONS[('not-typable', 'fixed')]['rocq'] is None
        # a conditional rejection: every bootstrap whose type is not the named datatype
        cond = dict(rej, predicate='not-typable', bootstrap='except-type', excluded_type='Nat')
        assert shape('lean', cond, ev, ex, em) == 'SoCal.Examples.Claim.UntypableUnlessType X.P X.tNat'
        assert expected(cond, p).endswith('whose type is not `Nat`; nothing is claimed at a bootstrap of type `Nat`')
        okc = dict(copy.deepcopy(good), classification='illegal', claims=[cond])
        check_claims(okc, 'fx', 'T', p, ex, mech)
        for mut, needle in ((lambda c: c.pop('excluded_type'), 'excluded_type is given exactly'),
                            (lambda c: c.__setitem__('bootstrap', 'every'), 'excluded_type is given exactly'),
                            (lambda c: c.__setitem__('excluded_type', 'S'), "'S' is not a declared type"),
                            (lambda c: c.__setitem__('excluded_type', 'Q'), "'Q' is not a declared type")):
            bad(lambda c, mut=mut: (c.__setitem__('classification', 'illegal'),
                                    c.__setitem__('claims', [dict(cond)]), mut(c['claims'][0])), needle)
        pq = copy.deepcopy(p.data)
        pq['symbols']['types'].append(['Q', 7])
        try:
            check_claims(dict(okc, claims=[dict(cond, excluded_type='Q')]), 'fx', 'T', Program(pq, 'fx'), ex, mech)
            raise AssertionError('an excluded type that no datatype declares was accepted')
        except FormatError as e:
            assert 'not a datatype the program declares' in str(e), e
        # admission-side shapes: a bare failed condition, and a failure in isolation (the others hold)
        for pred, head in (('not-singly-bound', 'NotSinglyBound'), ('not-singly-bound-only', 'NotSinglyBoundOnly'),
                           ('undeclared-annotations-only', 'UndeclaredOnly')):
            assert shape('lean', dict(rej, predicate=pred), ev, ex, em) == 'SoCal.Examples.Claim.%s X.P X.b' % head
            assert REJECTIONS[(pred, 'fixed')]['rocq'] is None and (pred, 'every') not in REJECTIONS
        assert 'nothing is claimed about the other' in expected(dict(rej, predicate='not-singly-bound'), p)
        assert 'and only it' in expected(dict(rej, predicate='not-singly-bound-only'), p)
        # several rejections: each "<example>.rejection-<predicate>", all distinct
        two = [dict(rej, id='T.rejection-not-singly-bound', predicate='not-singly-bound'),
               dict(rej, id='T.rejection-not-typable', predicate='not-typable')]
        check_claims(dict(copy.deepcopy(good), classification='illegal', claims=two), 'fx', 'T', p, ex, mech)
        bad(lambda c: (c.__setitem__('classification', 'illegal'), c.__setitem__('claims', [
            dict(two[0], id='T.rejection'), two[1]])), 'each named')
        bad(lambda c: (c.__setitem__('classification', 'illegal'), c.__setitem__('claims', [two[0], two[0]])),
            'once per kind')
        bad(lambda c: (c.__setitem__('classification', 'illegal'), c.__setitem__('claims', [
            dict(two[0], id='T.rejection-not-typable')])), '<example>.rejection-<predicate>')
        bad(lambda c: (c.__setitem__('classification', 'illegal'), c.__setitem__('claims', [two[0]])),
            'a single rejection is named')
        # the declarations' own rejection: no bootstrap, the generated declaration list alone
        dl = dict(rej, predicate='ill-formed-datatypes', bootstrap='none')
        dex = dict(ex, lean=dict(ex['lean'], exports=[['decls', 'datatypes'], ['P', 'program'], ['b', 'bootstrap']]))
        assert shape('lean', dl, ev, dex, Lean(p, dex['lean'])) == 'SoCal.Examples.Claim.IllFormedDatatypes X.decls'
        assert 'no bootstrap and no main expression' in expected(dl, p)
        try:
            shape('lean', dl, ev, ex, em)
            raise AssertionError('a declarations claim without a datatypes export was accepted')
        except FormatError as e:
            assert 'datatypes exported' in str(e), e
        for scope in ('every', 'fixed'):
            assert ('ill-formed-datatypes', scope) not in REJECTIONS
        assert ('not-typable', 'none') not in REJECTIONS
        # a bootstrap exported as a reference is named by its full name in the shape
        rex2 = dict(ex, lean=dict(ex['lean'], exports=[['P', 'program'], ['SoCal.Other.b', 'bootstrap']]))
        assert shape('lean', fx, ev, rex2, Lean(p, rex2['lean'])) == 'SoCal.Examples.Claim.UntypableAt X.P SoCal.Other.b'
        # symbols from an imported module: not defined, opened and pinned to the program file's ids; the claim
        # data names them in that module's namespace
        sf = dict(ex['lean'], symbols_from={'module': 'SoCal.Lib', 'namespace': 'SoCal.Lib', 'sorts': ['constructors']})
        text = Lean(p, sf).render('x')
        assert 'import SoCal.Lib\n' in text and 'def kZ' not in text and 'def tNat : Ty := ⟨0⟩' in text, text
        assert 'open SoCal.Lib (kZ kS)' in text and 'example : kS = (⟨1⟩ : Con) := rfl' in text, text
        sfx = dict(ex['lean'], symbols_from={'module': 'SoCal.Lib', 'namespace': 'SoCal.Lib', 'sorts': ['constructors'],
                                             'except': {'constructors': ['S']}})
        textx = Lean(p, sfx).render('x')
        assert 'open SoCal.Lib (kZ)' in textx and 'def kS : Con := ⟨1⟩' in textx, textx
        try:
            Lean(p, dict(sfx, symbols_from=dict(sfx['symbols_from'], **{'except': {'constructors': ['Q']}})))
            raise AssertionError('accepted a stale except name')
        except FormatError as e:
            assert 'does not declare' in str(e), e
        assert Lean(p, sfx).qname('constructors', 'S') == 'X.kS' and Lean(p, sfx).qname('constructors', 'Z') == 'SoCal.Lib.kZ'
        exc = good['claims'][2]
        st = shape('lean', exc, exc['evidence'][0], dict(ex, lean=sf), Lean(p, sf))
        assert '(⟨⟨X.rR, []⟩, 0⟩, SoCal.Lib.kS)' in st and 'RVal.node SoCal.Lib.kZ' in st, st
        # an execution: one shape over one final configuration, counted only where the evidence counts
        exc = good['claims'][2]
        st = shape('lean', exc, exc['evidence'][0], ex, em)
        assert st == ('SoCal.Examples.Claim.Exec X.P X.b [(⟨⟨X.rR, []⟩, 0⟩, X.kS)] '
                      '(SoCal.Exec.RVal.node X.kS [(SoCal.Exec.RVal.node X.kZ [])])'), st
        st = shape('lean', dict(exc, steps=4), dict(exc['evidence'][0], counts_steps=True), ex, em)
        assert st.startswith('SoCal.Examples.Claim.ExecSteps X.P X.b 4 [('), st
        rc = {'file': 'SoCal/Ex/Programs/T.v', 'loc': 'MkLoc', 'exports': [['prog', 'program'], ['boot', 'bootstrap']]}
        st = shape('rocq', dict(exc, steps=4), dict(exc['evidence'][0], counts_steps=True), dict(ex, rocq=rc), Rocq(p, rc))
        assert st == ('ClaimExecSteps SoCal.Ex.Programs.T.prog SoCal.Ex.Programs.T.boot 4 '
                      '[(MkAddr (MkPos (MkRegion 0) []) 0, (MkCon 1))] (RVNode (MkCon 1) [(RVNode (MkCon 0) [])])'), st
        assert 'counted run with result' in evidence_cell(os.path.join(MECH, 'x.md'),
                                                          dict(exc['evidence'][0], counts_steps=True), dict(exc, steps=4))
        assert 'uncounted run with result' in evidence_cell(os.path.join(MECH, 'x.md'), exc['evidence'][0], exc)
        rcfg = {'file': 'SoCal/Ex/Programs/T.v', 'loc': 'MkLoc', 'exports': [['prog', 'program'], ['boot', 'bootstrap']],
                'ids': {'constructors': {'Z': 4, 'S': 5}}}
        rb = {'id': 'T.read-back', 'kind': 'read-back', 'result': ['S', ['Z']], 'evidence': []}
        st = shape('rocq', rb, None, dict(ex, rocq=rcfg), Rocq(p, rcfg))
        assert st == 'ClaimReadBack SoCal.Ex.Programs.T.prog SoCal.Ex.Programs.T.boot (RVNode (MkCon 5) [(RVNode (MkCon 4) [])])', st
        # orphans: a generated file and blocks no entry produces, a hand-written file in a generated directory,
        # stale registrations; nothing is removed
        gen = '/-\nGENERATED by mechanization/tools/examples.py from x; do not edit.\n-/\n'
        write('lean/SoCal/Examples/Programs/T.lean', gen)
        write('lean/SoCal/Examples/Programs/Old.lean', gen)
        write('lean/SoCal/Examples/Programs/Mine.lean', '-- hand-written\n')
        write('rocq/SoCal/Examples/Programs/Old.v', '(** GENERATED by mechanization/tools/examples.py *)\n')
        write('rocq/_RocqProject', 'SoCal/Examples/Programs/Old.v\n')
        write('lean/SoCal.lean', 'import SoCal.Examples.Programs.T\nimport SoCal.Examples.Programs.Old\n')
        write('examples/legal/T.md', '<!-- listing:begin T -->\n<!-- listing:end T -->\n'
              '<!-- claims:begin Old -->\n<!-- claims:end Old -->\n`<!-- listing:begin ID -->`\n')
        page = os.path.normpath(os.path.join(mech, 'examples/legal/T.md'))
        found = orphans({os.path.normpath(os.path.join(mech, 'lean/SoCal/Examples/Programs/T.lean'))},
                        {(page, 'listing', 'T')}, mech)
        text = '\n'.join(found)
        for needle in ('Programs/Old.lean: generated, but no manifest entry', 'Programs/Mine.lean: not generated',
                       'Programs/Old.v: generated', '_RocqProject: registers SoCal/Examples/Programs/Old.v',
                       'SoCal.lean: registers Old', 'claims block Old has no manifest entry'):
            assert needle in text, (needle, text)
        assert len(found) == 6, found
        assert os.path.exists(os.path.join(mech, 'lean/SoCal/Examples/Programs/Old.lean'))
        variants_self_test(mech, write, p, ex, ev, good, rej)


def references_self_test(p):
    """Several symbol sources, exports that are existing declarations, and variants sharing a namespace."""
    import copy
    # the first source that provides a symbol defines it; an except falls through to the next source
    cfg = {'namespace': 'SoCal.X', 'loc': 'root', 'exports': [['P', 'program']],
           'symbols_from': [{'module': 'SoCal.A', 'namespace': 'SoCal.A', 'sorts': ['types', 'variables'],
                             'except': {'variables': ['x']}},
                            {'module': 'SoCal.B', 'namespace': 'SoCal.B', 'sorts': ['variables', 'regions']}]}
    text = Lean(p, cfg).render('x')
    assert 'import SoCal.A\nimport SoCal.B\n' in text, text
    assert 'open SoCal.A (tNat vf)' in text and 'open SoCal.B (rR vx)' in text, text
    assert 'def vx' not in text and 'def tNat' not in text and 'def kZ : Con := ⟨0⟩' in text, text
    assert Lean(p, cfg).qname('variables', 'x') == 'SoCal.B.vx' and Lean(p, cfg).qname('variables', 'f') == 'SoCal.A.vf'
    # references: the part is not defined but checked equal to the named declaration, and used by name
    rcfg = dict(cfg, exports=[['SoCal.A.decls', 'datatypes'], ['P', 'program'], ['SoCal.Y.b', 'bootstrap'],
                              ['SoCal.Y.f', 'functions/0']])
    em = Lean(p, rcfg)
    assert em.references() == [('SoCal.A.decls', 'datatypes'), ('SoCal.Y.b', 'bootstrap'),
                                ('SoCal.Y.f', 'fundecl')]
    assert em.local_names() == ['SoCal.X.kZ', 'SoCal.X.kS', 'SoCal.X.aL', 'SoCal.X.aL1', 'SoCal.X.P'], em.local_names()
    # Y exports b and f; X refers to them, Z declares a name of Y's
    ycfg = {'namespace': 'SoCal.Y', 'file': 'SoCal/Y.lean', 'loc': 'root', 'exports': [['b', 'bootstrap'],
                                                                                    ['f', 'functions/0']]}
    exx = {'id': 'X', 'lean': dict(rcfg, file='SoCal/X.lean')}
    exy = {'id': 'Y', 'lean': ycfg}
    rendered = [(exx, 'x', {'lean': Lean(p, exx['lean'])}), (exy, 'y', {'lean': Lean(p, ycfg)})]
    link_references(rendered)
    text = rendered[0][2]['lean'].render('x')
    assert 'import SoCal.A\nimport SoCal.B\nimport SoCal.Y\n' in text, text
    assert ('-- this part of the program is the existing declaration SoCal.Y.b\nexample : SoCal.Y.b =\n    '
            '(⟨rR, aL, tNat⟩ : Boot) := rfl') in text, text
    assert 'example : SoCal.A.decls =\n    ([⟨tNat, [(kZ, []), (kS, [tNat])]⟩] : Decls) := rfl' in text, text
    assert 'def P : Program := ⟨SoCal.A.decls, [SoCal.Y.f], ' in text, text
    assert 'def b ' not in text and 'def f ' not in text and 'def decls' not in text, text

    def refused(rendered, needle):
        try:
            link_references(rendered)
            raise AssertionError('accepted: ' + needle)
        except FormatError as e:
            assert needle in str(e), (needle, str(e))
    # a reference of another kind, to an unknown name, to its own export; a name declared twice
    wrong = dict(rcfg, exports=[['P', 'program'], ['SoCal.Y.f', 'bootstrap']])
    refused([({'id': 'X', 'lean': wrong}, 'x', {'lean': Lean(p, wrong)}), rendered[1]], 'not a bootstrap')
    gen_ns = dict(rcfg, exports=[['P', 'program'], ['SoCal.Y.zz', 'bootstrap']])
    refused([({'id': 'X', 'lean': gen_ns}, 'x', {'lean': Lean(p, gen_ns)}), rendered[1]], 'in a generated namespace')
    unknown = dict(rcfg, exports=[['P', 'program'], ['SoCal.Q.b', 'bootstrap']])
    refused([({'id': 'X', 'lean': unknown}, 'x', {'lean': Lean(p, unknown)})], 'neither an export')
    own = dict(ycfg, exports=[['b', 'bootstrap'], ['SoCal.Y.b', 'bootstrap']])
    try:
        refused([({'id': 'Y', 'lean': own}, 'y', {'lean': Lean(p, own)})], 'its own export')
    except FormatError as e:
        assert 'exported twice' in str(e) or 'its own' in str(e), e
    zcfg = dict(ycfg, file='SoCal/Z.lean', exports=[['P', 'program']])
    allsyms = [{'module': 'SoCal.A', 'namespace': 'SoCal.A', 'sorts': list(SORTS)}]
    yy = dict(ycfg, symbols_from=allsyms)
    zz = dict(ycfg, file='SoCal/Z.lean', exports=[['b', 'bootstrap']], symbols_from=allsyms)
    refused([(exy, 'y', {'lean': Lean(p, yy)}), ({'id': 'Z', 'lean': zz}, 'z', {'lean': Lean(p, zz)})],
            'Y and Z both declare SoCal.Y.b')
    # two variants in one namespace: disjoint names are accepted (the symbols are shared)
    link_references([(exy, 'y', {'lean': Lean(p, dict(ycfg, symbols_from=cfg['symbols_from'], exports=[['b', 'bootstrap']]))}),
                     ({'id': 'Z', 'lean': zcfg}, 'z', {'lean': Lean(p, dict(zcfg, symbols_from=[
                         {'module': 'SoCal.A', 'namespace': 'SoCal.A', 'sorts': list(SORTS)}]))})])
    # the Rocq output has no references
    try:
        check_manifest({'format': 'socal-manifest/1', 'examples': [{
            'id': 'T', 'program': 'T.program.json', 'claims': 'T.claims.json', 'listing': {'page': 'x.md'},
            'rocq': {'file': 'x.v', 'loc': 'MkLoc', 'exports': [['SoCal.A.P', 'program']]}}]})
        raise AssertionError('a Rocq reference was accepted')
    except FormatError as e:
        assert '(Lean only)' in str(e), e


def variants_self_test(mech, write, p, ex, ev, good, rej):
    """Two variants of one example on one page: labelled blocks and anchors, claims of different kinds
    (one admitted, one rejected), index rows, and the orphans left when one variant's entry is removed."""
    import copy
    page = os.path.join(mech, 'examples/legal/V.md')
    text = ''.join('<!-- %s:begin T.%s -->\n<!-- %s:end T.%s -->\n' % (k, v, k, v) for v in 'AB'
                   for k in ('listing', 'claims'))
    write('examples/legal/V.md', text)
    exs = {v: dict(ex, id='T.' + v, example='T', program='T.%s.program.json' % v, claims='T.%s.claims.json' % v,
                   listing={'page': 'legal/V.md'}) for v in 'AB'}
    # A is admitted, B rejected: each claims file is checked on its own, under its variant id
    ca = dict(copy.deepcopy(good), id='T.A', claims=[dict(good['claims'][0], id='T.A.admission')])
    cb = dict(copy.deepcopy(good), id='T.B', classification='illegal', claims=[dict(rej, id='T.B.rejection')])
    check_claims(ca, 'fx', 'T.A', p, exs['A'], mech)
    check_claims(cb, 'fx', 'T.B', p, exs['B'], mech)
    try:
        check_claims(dict(ca, claims=[dict(good['claims'][0], id='T.admission')]), 'fx', 'T.A', p, exs['A'], mech)
        raise AssertionError('accepted a claim id without the variant')
    except FormatError as e:
        assert "'T.A.admission'" in str(e), e
    bases = variant_bases({'examples': [dict(exs['A'], lean=dict(ex['lean'], namespace='SoCal.Ex.T')),
                                        dict(exs['B'], lean=dict(ex['lean'], namespace='SoCal.Ex.T.B'))]})
    assert bases == {'T': 'SoCal.Ex.T'}, bases
    assert shown('SoCal.Ex.T.B.thm', bases['T']) == 'B.thm' and shown('SoCal.Ex.T.thm', bases['T']) == 'thm'
    assert shown('SoCal.Ex.T.B.thm') == 'thm' and shown('SoCal.Other.thm', bases['T']) == 'thm'
    for v, c in (('A', ca), ('B', cb)):
        text = with_listing(text, 'T.' + v, listing(p), 'V.md', v)
        text = with_block(text, 'claims', 'T.' + v, claims_block(page, exs[v], p, c, bases['T']), 'V.md')
    assert text.count('<a id="listing-t-a"></a>\n\nVariant `A` (program `T.A`):\n\n```') == 1, text
    assert '**Checked claims, variant `B`**' in text and '[listing of variant `B`](#listing-t-b)' in text, text
    assert '<a id="claim-t-a-admission"></a>`T.A.admission` | admission' in text, text
    assert '<a id="claim-t-b-rejection"></a>`T.B.rejection` | rejection' in text, text
    # a single-program entry's blocks are unchanged by the variant support
    single = with_listing('<!-- listing:begin T -->\n<!-- listing:end T -->\n', 'T', ['x'], 'S.md')
    assert single == ('<!-- listing:begin T -->\n<!-- generated by mechanization/tools/examples.py from T.program.json; '
                      'do not edit -->\n<a id="listing-t"></a>\n\n```\nx\n```\n<!-- listing:end T -->\n'), single
    idx = index_block(CATALOG, [(exs['A'], p, ca, {}), (exs['B'], p, cb, {})])
    assert '| [T](legal/V.md) variant [`A`](legal/V.md#listing-t-a) |' in idx, idx
    assert '[rejection](legal/V.md#claim-t-b-rejection) (Lean)' in idx, idx
    # removing B's entry: B's blocks (and its generated module) are orphans, A's are not
    write('lean/SoCal/Examples/Programs/T_A.lean', '/-\nGENERATED by mechanization/tools/examples.py\n-/\n')
    write('lean/SoCal/Examples/Programs/T_B.lean', '/-\nGENERATED by mechanization/tools/examples.py\n-/\n')
    with open(page, 'w', encoding='utf-8') as fh:
        fh.write(text)
    for f in ('lean/SoCal/Examples/Programs/T.lean', 'lean/SoCal/Examples/Programs/Old.lean',
              'lean/SoCal/Examples/Programs/Mine.lean', 'rocq/SoCal/Examples/Programs/Old.v', 'rocq/_RocqProject',
              'lean/SoCal.lean', 'examples/legal/T.md'):
        os.remove(os.path.join(mech, f))
    keep = {os.path.normpath(os.path.join(mech, 'lean/SoCal/Examples/Programs/T_A.lean'))}
    found = orphans(keep, {(os.path.normpath(page), k, 'T.A') for k in ('listing', 'claims')}, mech)
    assert len(found) == 3, found
    assert 'Programs/T_B.lean: generated' in found[0] and 'listing block T.B' in found[1] \
        and 'claims block T.B' in found[2], found
    assert not any('T.A' in f or 'T_A' in f for f in found), found
    for v in 'AB':
        for k in ('program', 'claims'):
            write('examples/programs/T.%s.%s.json' % (v, k), '{}\n')
    write('examples/programs/manifest.json', '{}\n')
    srcs = {os.path.normpath(os.path.join(mech, 'examples/programs/T.A.%s.json' % k)) for k in ('program', 'claims')}
    found = orphans(keep, {(os.path.normpath(page), k, 'T.A') for k in ('listing', 'claims')}, mech, srcs)
    assert len(found) == 5 and 'examples/programs/T.B.claims.json: a source file no manifest entry names' in found[0] \
        and 'T.B.program.json' in found[1], found


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
