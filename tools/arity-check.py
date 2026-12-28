#!/usr/bin/env python3
"""Judgment-macro arity guard.

Each macro on the allowlist below is declared with a fixed number of
arguments in socal-macros.tex.  A call that supplies fewer is silently
completed by TeX from the following text, which typesets a different
judgment and raises no error, no warning, and no change in any page or
reference count.  This checker requires exactly the declared number of
adjacent braced groups at every call site.

Deliberately narrow: an explicit allowlist of judgment macros, brace
counting only, no heuristics.  A macro with no call
sites has no call-site arity to validate and is not listed.

CONTEXT ARGUMENTS.  The grouped-context positions of the judgment macros
(CONTEXT_ARGS) must each be exactly one of
    a declared context symbol, \ngTyCtx or \ngAlCtx, with optional primes
        and then an optional subscript _x or _{...}   (\ngAlCtx'_{1});
    \ngTup{..}{..}{..} with nothing after it;
    a macro parameter #1 to #9 (a definition passing its argument on).
The argument is read as tokens after comment masking: a control word, a
balanced brace group or a single character, with whitespace only as a
separator.  So an extra brace group around the argument (which TeX strips
before socal-macros.tex's \ngArg can see it), a wrapper, an undeclared
symbol or trailing material is a violation.  This is a shape check only:
whether a symbol has a \ngBind in scope, under exactly its spelling, is
checked by the TeX build (\ngLookup), and a tuple's components are not
checked here.

Usage:  arity-check.py [DIR ...]      exit 1 if any violation
        arity-check.py --self-test    run the fixtures
"""
import os, re, sys, glob

ALLOWLIST = {
    'vwf':          5,   # S |-^rho_val c : tau ~> c'
    'storewfj':     7,   # Sigma;C;A;N;U |-_wf M;S
    'ngFieldChain': 5,   # C |- L0 >->_{K,j} L'
    'crealj':       3,   # S |-_cr C ; M
    'allocwfj':     4,   # S;M |-_alloc A ; N
    'ngStampOf':    2,   # stamp_S(Pos[i])
    'ngStepW':      4,   # Theta |- S;M;e --> S';M';e' -| Theta'  (paper only)
    'ngStepWB':     4,   # the same, at the base relation  (paper only)
    'ngStepWStar':  4,   # the same, at the closure  (paper only)
    'ngCfg':        4,   # <Theta; S; M; e>
    'ngStepCfg':    8,   # <Theta;S;M;e> --> <Theta';S';M';e'>
    'ngStepCfgB':   8,   # the same, at basic reduction ==>_b
    'ngStepCfgStar':8,   # the same, at multistep reduction -->*
    'ngStepCfgLong':     8,   # \ngStepCfg over two lines
    'ngStepCfgBLong':    8,   # \ngStepCfgB over two lines
    'ngStepCfgStarLong': 8,   # \ngStepCfgStar over two lines
    'ngDesc':       2,   # desc_R(pi), the descendant cone of a path
    'ngDescOverride': 4, # F[desc_R(pi) |-> L]
    'ngJ':          4,   # Psi; Omega |- e : tau-hat -| Omega'  (without Theta)
    'ngJT':         5,   # Theta; Psi; Omega |- e : tau-hat -| Omega'
    'ngJP':         5,   # tau''@L_s; Psi; Omega |-pat ...  (without Theta)
    'ngJPT':        6,   # Theta; tau''@L_s; Psi; Omega |-pat pat : tau-hat -| Omega'
    'ngJProg':      2,   # |-prog dd; fd; e : tau-hat -| Omega'  (without Theta)
    'ngJProgT':     3,   # Theta |-prog dd; fd; e : tau-hat -| Omega'
    'ngJFunT':      2,   # Theta |-fun fd
    'ngJLong':      4,   # the expression judgment over two lines (without Theta)
    'ngJLongT':     5,   # the same, with Theta
    'ngJHeadT':     3,   # Theta; Psi; Omega  (first line of \ngJLongT)
    'ngTup':        3,   # (c1, c2, c3)
    'ngBind':       4,   # declare symbol = (c1, c2, c3)
    'ngFresh':      2,   # fresh(a; F_1,...,F_k)
    'ngFreshCtx':   3,   # fresh(a; Psi, Omega)
    'ngJHead':      2,   # Psi; Omega  (first line of \ngJLong)
    'ngJTail':      2,   # |- e : tau-hat -| Omega'  (its second line)
    'ngQuantBody':  2,   # a quantifier with its body on aligned lines
    'ngPremBlock':  1,   # a left-aligned premise block
    'ngShow':       1,   # symbol = (c1, c2, c3)
}


# The context-argument positions (1-based) of the grouped judgment macros,
# and the symbols that stand for a context (socal-macros.tex, \ngTyCtx and
# \ngAlCtx).  A call with the wrong number of arguments is reported by the
# arity check and its positions are not read.
CONTEXT_ARGS = {
    'ngJ':        (1, 2, 4),
    'ngJT':       (2, 3, 5),
    'ngJP':       (2, 3, 5),
    'ngJPT':      (3, 4, 6),
    'ngJProg':    (2,),
    'ngJProgT':   (3,),
    'ngJLong':    (1, 2, 4),
    'ngJLongT':   (2, 3, 5),
    'ngJHead':    (1, 2),
    'ngJHeadT':   (2, 3),
    'ngJTail':    (2,),
    'ngFreshCtx': (2, 3),
}
CONTEXT_SYMBOLS = ('ngTyCtx', 'ngAlCtx')

# The region-typing-environment positions of the judgments with Theta, and of
# the configurations and transitions (each configuration's first component).
# The argument must be a region typing environment: \Theta with any decoration
# (primes, a subscript, an update [..]), or \Theta under one name action
# written in front of it (\pi\Theta); or a macro parameter.  An empty
# argument, an extra brace group, or a grouped context there is a violation.
THETA_ARGS = {
    'ngJT': (1,), 'ngJPT': (1,), 'ngJFunT': (1,), 'ngJProgT': (1,),
    'ngJLongT': (1,), 'ngJHeadT': (1,), 'ngCfg': (1,),
    'ngStepCfg': (1, 5), 'ngStepCfgB': (1, 5), 'ngStepCfgStar': (1, 5),
    'ngStepCfgLong': (1, 5), 'ngStepCfgBLong': (1, 5),
    'ngStepCfgStarLong': (1, 5),
}
THETA_ACTIONS = ('pi',)

# The judgment forms without Theta, kept in socal-macros.tex for existing
# consumers (the paper's own text).  The formalism's sources, socal-design.tex
# and main-fragments/, write every typing judgment with its Theta, so a call
# to one of these there is a violation; paper-fragments/ and socal-macros.tex
# itself may use them.  An instance of the function or program judgment
# written by hand, \tcfun or \vdash_{\mathit{prog}} followed by anything but
# the end of the math or of a group, is a violation there too: those
# judgments are written \ngJFunT{Theta}{..} and \ngJProgT{Theta}{..}{..}.
# The bare symbol, naming the judgment form ($\tcfun$), is allowed.
WITHOUT_THETA = ('ngJ', 'ngJP', 'ngJProg', 'ngJHead', 'ngJLong')
BARE_FORMS = (r'\\tcfun', r'\\vdash_\{\\mathit\{prog\}\}')

# The reduction forms with Theta outside the configuration, kept in
# socal-macros.tex for the paper.  The formalism's sources write every
# transition between configurations, \ngStepCfg / \ngStepCfgB /
# \ngStepCfgStar (or their ...Long forms), so a call to one of these there is
# a violation.  So is a configuration written by hand, \langle followed by a
# region typing environment or a store (use \ngCfg), and a transition written
# by hand, a \ngCfg{..}{..}{..}{..} followed by a reduction arrow (use the
# transition macros).  The bare arrow, naming the relation ($\ngStepsto$),
# is allowed.
OLD_STEPS = {'ngStepW': 'ngStepCfg', 'ngStepWB': 'ngStepCfgB',
             'ngStepWStar': 'ngStepCfgStar'}
HAND_CONFIG = re.compile(r'\\langle\s*(?:\\pi\s*)?\\(?:Theta|STOR)(?![a-zA-Z])')
ARROWS = re.compile(r'\s*(?:\\;\s*)?\\(?:ngStepsto|ngStepstoB|ngStepstoStar|'
                    r'ngRedArrow|longrightarrow|Longrightarrow|to|rightarrow)'
                    r'(?![a-zA-Z])')


def strip_comments(s):
    """Blank out TeX comments, keeping every byte position.  A % begins a
    comment unless preceded by an odd number of backslashes (\\% is a
    literal percent, \\\\% is a comment after a line break)."""
    out, i, n = list(s), 0, len(s)
    while i < n:
        if s[i] == '%':
            b = 0
            while i - b - 1 >= 0 and s[i - b - 1] == '\\':
                b += 1
            if b % 2 == 0:                      # not escaped: comment to EOL
                j = s.find('\n', i)
                j = n if j < 0 else j
                for k in range(i, j):
                    out[k] = ' '
                i = j
                continue
        i += 1
    return ''.join(out)


def group_end(s, j):
    """s[j] is '{': the index of its matching '}', or None if unbalanced."""
    depth, k = 0, j
    while k < len(s):
        if s[k] == '\\':
            k += 2
            continue
        if s[k] == '{':
            depth += 1
        elif s[k] == '}':
            depth -= 1
            if depth == 0:
                return k
        k += 1
    return None


def braced_spans(s, i):
    """The adjacent {...} groups starting at i, skipping whitespace, as
    (start, end) spans of their contents."""
    spans = []
    while True:
        j = i
        while j < len(s) and s[j] in ' \t\n':
            j += 1
        if j >= len(s) or s[j] != '{':
            return spans
        k = group_end(s, j)
        if k is None:
            return spans                        # unbalanced; stop quietly
        spans.append((j + 1, k))
        i = k + 1


def braced_args(s, i):
    """Count adjacent {...} groups starting at i, skipping whitespace."""
    return len(braced_spans(s, i))


def tokens(a):
    """The comment-masked argument text a as tokens: ('cs', name) for a
    control sequence, ('group', text) for a balanced brace group, ('char',
    c) otherwise.  Whitespace separates tokens and is dropped; it ends a
    control word, so `\\ngTy Ctx` is not `\\ngTyCtx`.  None if a brace
    is unbalanced."""
    out, i, n = [], 0, len(a)
    while i < n:
        c = a[i]
        if c in ' \t\n':
            i += 1
        elif c == '\\':
            j = i + 1
            if j < n and a[j].isalpha():
                while j < n and a[j].isalpha():
                    j += 1
            else:
                j = min(j + 1, n)
            out.append(('cs', a[i + 1:j]))
            i = j
        elif c == '{':
            k = group_end(a, i)
            if k is None:
                return None
            out.append(('group', a[i + 1:k]))
            i = k + 1
        elif c == '}':
            return None
        else:
            out.append(('char', c))
            i += 1
    return out


def context_arg_error(a):
    """None if the argument text a is a valid context argument, else why."""
    t = tokens(a)
    if t is None:
        return "unbalanced braces"
    if not t:
        return "empty"
    if t[0][0] == 'group':
        return ("an extra brace group around the argument; write the symbol "
                "or \\ngTup{..}{..}{..} directly")
    if len(t) == 2 and t[0] == ('char', '#') and t[1][0] == 'char' \
            and t[1][1] in '123456789':
        return None
    if t[0] == ('cs', 'ngTup'):
        if len(t) < 4 or any(x[0] != 'group' for x in t[1:4]):
            return "\\ngTup needs three braced components"
        if len(t) > 4:
            return "trailing material after \\ngTup{..}{..}{..}"
        return None
    if t[0][0] == 'cs' and t[0][1] in CONTEXT_SYMBOLS:
        k = 1
        while k < len(t) and t[k] == ('char', "'"):
            k += 1
        if k < len(t) and t[k] == ('char', '_'):
            if k + 1 >= len(t):
                return "a subscript with nothing after _"
            k += 2
        if k < len(t):
            return "trailing material after \\%s" % t[0][1]
        return None
    return ("not a declared context symbol (\\%s) or \\ngTup{..}{..}{..}"
            % ", \\".join(CONTEXT_SYMBOLS))


def theta_arg_error(a):
    """None if the argument text a is a valid region-typing-environment
    argument, else why."""
    t = tokens(a)
    if t is None:
        return "unbalanced braces"
    if not t:
        return "empty"
    if t[0][0] == 'group':
        return ("an extra brace group around the argument; write the "
                "environment directly")
    if len(t) == 2 and t[0] == ('char', '#') and t[1][0] == 'char' \
            and t[1][1] in '123456789':
        return None
    k = 0
    if t[0][0] == 'cs' and t[0][1] in THETA_ACTIONS:
        k = 1
    if k < len(t) and t[k] == ('cs', 'Theta'):
        return None
    if t[0][0] == 'cs' and (t[0][1] in CONTEXT_SYMBOLS or t[0][1] == 'ngTup'):
        return "a grouped context, not a region typing environment"
    return "not a region typing environment (\\Theta, decorated)"


def is_formalism_source(path):
    """socal-design.tex and main-fragments/: the sources that must write every
    typing judgment with its Theta."""
    p = path.replace(os.sep, '/')
    return p.endswith('socal-design.tex') or '/main-fragments/' in p \
        or p.startswith('main-fragments/')


def check_text(text, path, formalism=None):
    """Violations as (path, line, message).  formalism: whether the
    Theta-only rule applies; by default, from the path."""
    s = strip_comments(text)
    bad = []
    if formalism is None:
        formalism = is_formalism_source(path)
    if formalism:
        for name in WITHOUT_THETA:
            for m in re.finditer(r'\\%s(?![a-zA-Z])' % name, s):
                bad.append((path, s[:m.start()].count('\n') + 1,
                            "\\%s writes a judgment without its region typing "
                            "environment; use \\%sT" % (name, name)))
        for pat in BARE_FORMS:
            for m in re.finditer(pat + r'(?![a-zA-Z])', s):
                rest = s[m.end():].lstrip(' \t\n')
                if rest[:1] in ('$', '}', '') or rest.startswith('\\)') \
                        or rest.startswith('\\]'):
                    continue
                bad.append((path, s[:m.start()].count('\n') + 1,
                            "a function or program judgment written without "
                            "its region typing environment; use \\ngJFunT or "
                            "\\ngJProgT"))
        for name, new in OLD_STEPS.items():
            for m in re.finditer(r'\\%s(?![a-zA-Z])' % name, s):
                bad.append((path, s[:m.start()].count('\n') + 1,
                            "\\%s writes a reduction with Theta outside the "
                            "configurations; use \\%s" % (name, new)))
        for m in HAND_CONFIG.finditer(s):
            bad.append((path, s[:m.start()].count('\n') + 1,
                        "a configuration written by hand; use \\ngCfg"))
        for m in re.finditer(r'\\ngCfg(?![a-zA-Z])', s):
            spans = braced_spans(s, m.end())
            if len(spans) == 4 and ARROWS.match(s, spans[-1][1] + 1):
                bad.append((path, s[:m.start()].count('\n') + 1,
                            "a transition written by hand; use \\ngStepCfg, "
                            "\\ngStepCfgB or \\ngStepCfgStar"))
    for name, want in ALLOWLIST.items():
        for m in re.finditer(r'\\%s(?![a-zA-Z])' % name, s):
            if s[max(0, m.start() - 12):m.start()].rstrip().endswith('newcommand{'):
                continue                        # the definition itself
            line = s[:m.start()].count('\n') + 1
            spans = braced_spans(s, m.end())
            if len(spans) != want:
                bad.append((path, line, "\\%s takes %d braced arguments, found %d"
                            % (name, want, len(spans))))
                continue
            for pos in THETA_ARGS.get(name, ()):
                a, b = spans[pos - 1]
                why = theta_arg_error(s[a:b])
                if why:
                    bad.append((path, s[:a].count('\n') + 1,
                                "\\%s argument %d is not a region typing "
                                "environment: %s" % (name, pos, why)))
            for pos in CONTEXT_ARGS.get(name, ()):
                a, b = spans[pos - 1]
                why = context_arg_error(s[a:b])
                if why:
                    bad.append((path, s[:a].count('\n') + 1,
                                "\\%s argument %d is not a context argument: %s"
                                % (name, pos, why)))
    return bad


def check_file(path):
    with open(path, encoding='utf-8') as f:
        return check_text(f.read(), path)


FIXTURES = [
    ("correct",         r"$\vwf{\STOR}{\ngPos}{c}{\TYP}{c'}$ tail",            0),
    ("under-supplied",  r"$\vwf{\STOR}{c}{\TYP}{c'}$ tail",                    1),
    ("over-supplied",   r"$\vwf{\STOR}{\ngPos}{c}{\TYP}{c'}{x}$",              1),
    ("nested braces",   r"\vwf{\STOR}{\ngReg.\ngPath.\ngFieldKey{\DC}{j}}"
                        r"{d_{j-1}(\DC,j)}{\TYP'_j}{g_j}",                     0),
    ("multiline",       "\\vwf{\\STOR}{\\ngPos}\n  {c}{\\TYP}\n  {c'}\n",      0),
    ("commented out",   "% old form: \\vwf{\\STOR}{c}{\\TYP}{c'}\n",           0),
    ("escaped percent", r"\vwf{\STOR}{\ngPos}{100\%}{\TYP}{c'}",               0),
    ("seven-arg wf",    r"\storewfj{\SENV}{\CENV}{\AENV}{\NENV}{\UENV}"
                        r"{\MENV}{\STOR}",                                     0),
    ("definition site", r"\newcommand{\vwf}[5]{#1}",                           0),
    ("world step",      r"$\ngStepW{\Theta}{\STOR;\MENV;\EXPR}"
                        r"{\STOR';\MENV';\EXPR'}{\Theta'}$",                    0),
    ("world step short",r"$\ngStepW{\Theta}{\STOR;\MENV;\EXPR}{\Theta'}$",     1),
    ("base world step", r"\ngStepWB{\Theta}{\STOR;\MENV;\EXPR}"
                        r"{\STOR;\MENV;\EXPR'}{\Theta[\ngReg_f \mapsto \TYP]}",0),
    ("base step short", r"\ngStepWB{\Theta}{a}{b}",                             1),
    ("star world step", r"\ngStepWStar{\Theta_0}{\STOR_0;\MENV_0;\EXPR_0}"
                        r"{\STOR_n;\MENV_n;\EXPR_n}{\Theta_n}",                 0),
    ("star step over",  r"\ngStepWStar{a}{b}{c}{d}{e}",                          1),
    ("world defn site", r"\newcommand{\ngStepW}[4]{#1}",                        0),
    ("desc cone",       r"$\ngDesc{\ngReg}{\ngPath}$ tail",                      0),
    ("desc cone short", r"$\ngDesc{\ngReg}$ tail",                                1),
    ("desc override",   r"\ngDescOverride{\AENV(\ngReg)}{\ngReg}"
                        r"{\ngPath}{\ngLoc}",                                    0),
    ("desc over short", r"\ngDescOverride{\ngFam}{\ngReg}{\ngPath}",            1),
    ("desc defn site",  r"\newcommand{\ngDesc}[2]{#1}",                          0),
    ("desc ov defn",    r"\newcommand{\ngDescOverride}[4]{#1}",                  0),
    # context arguments of the grouped judgments
    ("ctx symbols",     r"$\ngJ{\ngTyCtx}{\ngAlCtx}{e : t}{\ngAlCtx'}$",          0),
    ("ctx sub, primes", r"\ngJ{\ngTyCtx_0}{\ngAlCtx''}{e}{\ngAlCtx'_{1}}"
                        r"\ngFreshCtx{a}{\ngTyCtx_{\mathrm{f}}}{\ngAlCtx_1}",   0),
    ("ctx tuple",       r"\ngJT{\Theta}{\ngTup{\TENV}{\SENV}{\CENV}}"
                        r"{\ngAlCtx}{e}{\ngTup{A}{N_{\{x\}}}{U}}",            0),
    ("ctx whitespace",  "\\ngJ{ \\ngTyCtx }{\\ngAlCtx\n}{e}\n"
                        "  {\\ngTup {\\AENV}\n   {\\NENV} {\\UENV}\n  }", 0),
    ("ctx comments",    "\\ngJ{\\ngTyCtx% the context\n}{\\ngAlCtx}{e}"
                        "{\\ngTup{A}% first\n{N}{U}}",                       0),
    ("ctx parameter",   r"\newcommand{\ngJLong}[4]{\ngJHead{#1}{#2}"
                        r"\ngJTail{#3}{#4}}",                                  0),
    ("braced symbol",   r"\ngJ{{\ngTyCtx}}{\ngAlCtx}{e}{\ngAlCtx}",            1),
    ("braced tuple",    r"\ngJ{\ngTyCtx}{{\ngTup{A}{N}{U}}}{e}{\ngAlCtx}",    1),
    ("braced, spaced",  "\\ngJProg{p}{ \n {\\ngTup{A}{N}{U}} }",             1),
    ("double braces",   r"\ngFreshCtx{a}{{{\ngTyCtx}}}{\ngAlCtx}",               1),
    ("brace after ws",  "\\ngJHead{\\ngTyCtx}{% wrapped\n {\\ngAlCtx}}",    1),
    ("undeclared",      r"\ngJ{\Gamma}{\ngAlCtx}{e}{\ngAlCtx}",               1),
    ("misspelt symbol", r"\ngJ{\ngTyCtxx}{\ngAlCtx}{e}{\ngAlCtx}",            1),
    ("split symbol",    "\\ngJ{\\ngTy%\nCtx}{\\ngAlCtx}{e}{\\ngAlCtx}",  1),
    ("empty context",   r"\ngJ{}{\ngAlCtx}{e}{\ngAlCtx}",                       1),
    ("tuple trailing",  r"\ngJ{\ngTup{A}{N}{U}x}{\ngAlCtx}{e}{\ngAlCtx}",      1),
    ("tuple 2 trailing",r"\ngJ{\ngTyCtx}{\ngTup{A}{N}{U}\ngTup{A}{N}{U}}"
                        r"{e}{\ngAlCtx}",                                      1),
    ("tuple short",     r"\ngJTail{e}{\ngTup{A}{N} U}",                         2),
    ("symbol trailing", r"\ngJ{\ngTyCtx, x}{\ngAlCtx}{e}{\ngAlCtx}",          1),
    ("trailing group",  r"\ngJP{p}{\ngTyCtx}{\ngAlCtx{}}{e}{\ngAlCtx}",      1),
    ("sub then prime",  r"\ngJ{\ngTyCtx}{\ngAlCtx_1'}{e}{\ngAlCtx}",           1),
    ("dangling sub",    r"\ngJ{\ngTyCtx}{\ngAlCtx_}{e}{\ngAlCtx}",             1),
    ("multiline trail", "\\ngJLong{\\ngTyCtx}{\\ngAlCtx}{e}\n  {\\ngTup{A}\n  {N}{U}\n  ;}", 1),
    ("not a context",   r"\ngJ{\ngTyCtx}{\ngAlCtx}{{x}}{\ngAlCtx}",            0),
    # the region typing environment argument of the judgments with Theta
    ("theta forms",     r"\ngJT{\Theta}{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx'}"
                        r"\ngJPT{\Theta''}{t@L}{\ngTyCtx}{\ngAlCtx}{p}{\ngAlCtx'}"
                        r"\ngJFunT{\Theta_{P;b}}{\FD_\ind}"
                        r"\ngJProgT{\Theta_0}{p : t}{\ngAlCtx'}",              0),
    ("theta decorated", r"\ngJT{\Theta[\ngReg \mapsto \ngAnn]}{\ngTyCtx}"
                        r"{\ngAlCtx}{e}{\ngAlCtx}\ngJFunT{\pi\Theta}{f}"
                        r"\ngJLongT{\Theta'_1}{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx}", 0),
    ("theta parameter", r"\newcommand{\ngJLongT}[5]{\ngJHeadT{#1}{#2}{#3}"
                        r"\ngJTail{#4}{#5}}",                                 0),
    ("theta omitted",   r"\ngJT{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx'} tail",     1),
    ("theta omitted 2", r"\ngJT{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx'}{x}",       3),
    ("theta empty",     r"\ngJT{}{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx}",           1),
    ("theta braced",    r"\ngJFunT{{\Theta}}{f}",                               1),
    ("theta a tuple",   r"\ngJProgT{\ngTup{A}{N}{U}}{p}{\ngAlCtx}",            1),
    ("theta other",     r"\ngJPT{\Gamma}{t}{\ngTyCtx}{\ngAlCtx}{p}{\ngAlCtx}", 1),
    ("clause short",    r"\ngJPT{\Theta}{\ngTyCtx}{\ngAlCtx}{p}{\ngAlCtx}",   1),
    ("fun short",       r"$\ngJFunT{\FD}$",                                     1),
    ("prog short",      r"\ngJProgT{p}{\ngAlCtx'}",                             1),
    # configurations and transitions
    ("config",          r"$\ngCfg{\Theta}{\STOR}{\MENV}{\EXPR}$",               0),
    ("config short",    r"$\ngCfg{\Theta}{\STOR}{\MENV;\EXPR}$",                1),
    ("config no theta", r"$\ngCfg{\STOR}{\MENV}{\EXPR}{x}$",                   1),
    ("step forms",      r"\ngStepCfg{\Theta}{\STOR}{\MENV}{\EXPR}"
                        r"{\Theta'}{\STOR'}{\MENV'}{\EXPR'}"
                        r"\ngStepCfgB{\Theta}{\STOR}{\MENV}{r}"
                        r"{\Theta[\ngReg_f \mapsto \TYP]}{\STOR}{\MENV}{r'}"
                        r"\ngStepCfgStar{\Theta_{P;b}}{\STOR_0}{\MENV_0}{\EXPR_0}"
                        r"{\Theta_k}{\STOR_k}{\MENV_k}{\EXPR_k}"
                        r"\ngStepCfgLong{\pi\Theta}{\pi\STOR}{\pi\MENV}{\pi\EXPR}"
                        r"{\pi\Theta'}{\pi\STOR'}{\pi\MENV'}{\pi\EXPR'}",       0),
    ("step multiline",  "\\ngStepCfgBLong{\\Theta}\n  {\\STOR}{\\MENV}{r}\n"
                        "  {\\Theta}{\\STOR'}{\\MENV}{r'}",                      0),
    ("step short",      r"\ngStepCfg{\Theta}{\STOR}{\MENV}{\EXPR}"
                        r"{\STOR'}{\MENV'}{\EXPR'}",                          1),
    ("step old arity",  r"\ngStepCfgB{\Theta}{\STOR;\MENV;r}"
                        r"{\STOR;\MENV;r'}{\Theta}",                           1),
    ("step target theta", r"\ngStepCfgStar{\Theta}{\STOR}{\MENV}{\EXPR}"
                        r"{\STOR'}{\MENV'}{\EXPR'}{\Theta'}",                 1),
    ("step source theta", r"\ngStepCfgStarLong{}{\STOR}{\MENV}{\EXPR}"
                        r"{\Theta'}{\STOR'}{\MENV'}{\EXPR'}",                 1),
    ("step defn site",  r"\newcommand{\ngStepCfg}[8]{\ngCfg{#1}{#2}{#3}{#4}}",  0),
]

# The same checks with the rule for the formalism's own sources: every
# typing judgment written with its Theta.
FORMALISM_FIXTURES = [
    ("theta forms",     r"\ngJT{\Theta}{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx'}"
                        r"\ngJFunT{\Theta}{\FD}",                            0),
    ("expr w/o theta",  r"\ngJ{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx'}",            1),
    ("clause w/o theta",r"\ngJP{t}{\ngTyCtx}{\ngAlCtx}{p}{\ngAlCtx'}",        1),
    ("prog w/o theta",  r"\ngJProg{p}{\ngAlCtx'}",                            1),
    ("long w/o theta",  r"\ngJLong{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx}",         1),
    ("fun instance",    r"$\tcfun\;\FD_\ind$ holds",                           1),
    ("prog instance",   r"$\vdash_{\mathit{prog}} P$",                          1),
    ("bare symbols",    r"the judgments $\tcfun$ and $\vdash_{\mathit{prog}}$, "
                        r"\textsc{T-FunctionDef} at $\tcfun$.",               0),
    ("commented out",   "% \\ngJ{\\ngTyCtx}{\\ngAlCtx}{e}{\\ngAlCtx}\n",    0),
    ("step forms",      r"$\ngStepCfg{\Theta}{\STOR}{\MENV}{\EXPR}"
                        r"{\Theta'}{\STOR'}{\MENV'}{\EXPR'}$ and "
                        r"$\vdash \ngCfg{\Theta}{\STOR}{\MENV}{\EXPR} : \TYP$",  0),
    ("bare arrows",     r"no rule of $\ngStepsto$ or $\ngStepstoB$ does",      0),
    ("old step",        r"$\ngStepW{\Theta}{\STOR;\MENV;\EXPR}"
                        r"{\STOR';\MENV';\EXPR'}{\Theta'}$",                  1),
    ("old base step",   r"\ngStepWB{\Theta}{a}{b}{\Theta}",                       1),
    ("old star step",   r"\ngStepWStar{\Theta}{a}{b}{\Theta}",                    1),
    ("hand config",     r"$\Theta \vdash \langle \STOR;\MENV;\EXPR \rangle$"
                        r" and $\langle\pi\Theta; S; M; e\rangle$",          2),
    ("hand transition", r"$\ngCfg{\Theta}{\STOR}{\MENV}{\EXPR} \ngStepsto"
                        r" \ngCfg{\Theta}{\STOR'}{\MENV}{\EXPR'}$",          1),
    ("hand trans, sp",  "\\ngCfg{\\Theta}{S}{M}{e}\n  \\;\\ngRedArrow^*\\; x",  1),
    ("empty sequence",  r"$\set{\langle\rangle}$",                              0),
]


def self_test():
    ok = True
    cases = [(n, t, w, False) for n, t, w in FIXTURES] + \
        [("formalism: " + n, t, w, True) for n, t, w in FORMALISM_FIXTURES]
    for name, text, want, formalism in cases:
        got = len(check_text(text, '<fixture>', formalism))
        status = 'ok  ' if got == want else 'FAIL'
        if got != want:
            ok = False
        print("  %s %-27s expected %d violation(s), got %d" % (status, name, want, got))
    return ok


def main(argv):
    if '--self-test' in argv:
        print("arity-check self-test:")
        sys.exit(0 if self_test() else 1)
    # The live formalism: the skeleton, every authoritative fragment, and the
    # generated paper copies (a formatting transform must not drop an argument
    # either). Nothing outside these paths is scanned.
    roots = [a for a in argv[1:] if not a.startswith('-')] or ['.']
    files = []
    for r in roots:
        files += sorted(glob.glob(os.path.join(r, 'socal-design.tex')))
        files += sorted(glob.glob(os.path.join(r, 'socal-macros.tex')))
        files += sorted(glob.glob(os.path.join(r, 'main-fragments', '**', '*.tex'), recursive=True))
        files += sorted(glob.glob(os.path.join(r, 'paper-fragments', '*.tex')))
    bad = []
    for f in files:
        bad += check_file(f)
    for path, line, msg in bad:
        print("%s:%d: %s" % (path, line, msg), file=sys.stderr)
    print("arity-check: %d files, %d violation(s)" % (len(files), len(bad)))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main(sys.argv)
