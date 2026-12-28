#!/usr/bin/env python3
"""Tests for the factored document's tools, on temporary fixtures only:
socal_tex.assemble (exact reassembly, line map, refusals), check-fragments
(orphans, self-containment), arity-check's context-argument and
region-typing-environment shapes and its configuration and transition forms, and
describes-check's command line (strict options, --accept and --accept
--dry-run, report and enforce exit statuses), and the pre-commit gate's
triggers (including the dependency map's check-deps and the example programs'
check-examples) and its unstaged-lock refusal (in temporary git repositories, with a stub make), and the dependency map's drift check (deps.py --check, on a
fixture repository). Nothing in this
repository is written."""
import importlib.util
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import socal_tex as T  # noqa: E402


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


RULE = r"""  \[
  \inferrule*[lab=T-Foo]{
    a \in A \\
    b \in B \\
    c = f(a, b)
  }{
    \vdash a : c
  }
  \]
"""


class Fixture(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp(prefix="socal-pipe-")
        os.makedirs(os.path.join(self.d, "main-fragments", "rules"))
        os.makedirs(os.path.join(self.d, "paper-fragments"))
        self.write("main-fragments/rules/rule-tfoo.tex", RULE)
        self.write("socal-design.tex", "Intro text.\n\\input{main-fragments/rules/rule-tfoo}%\nAfter.\n")
    def tearDown(self):
        shutil.rmtree(self.d)

    def write(self, rel, text):
        p = os.path.join(self.d, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as fh:
            fh.write(text)


class Assemble(Fixture):
    def test_expansion_is_exact_and_mapped(self):
        text, lmap = T.assemble(os.path.join(self.d, "socal-design.tex"), with_map=True)
        self.assertEqual(text.decode(), "Intro text.\n" + RULE + "After.\n")
        self.assertEqual(lmap[1], ("main-fragments/rules/rule-tfoo.tex", 1))
        self.assertEqual(lmap[-2], ("socal-design.tex", 3))

    def test_missing_fragment_is_an_error(self):
        self.write("socal-design.tex", "\\input{main-fragments/rules/nope}%\n")
        with self.assertRaises(T.TexError):
            T.assemble(os.path.join(self.d, "socal-design.tex"))

    def test_nested_input_is_refused(self):
        self.write("main-fragments/rules/rule-tfoo.tex", "\\input{main-fragments/rules/x}%\n")
        with self.assertRaises(T.TexError):
            T.assemble(os.path.join(self.d, "socal-design.tex"))

    def test_fragment_without_final_newline_is_refused(self):
        self.write("main-fragments/rules/rule-tfoo.tex", RULE.rstrip("\n"))
        with self.assertRaises(T.TexError):
            T.assemble(os.path.join(self.d, "socal-design.tex"))


class CheckFragments(Fixture):
    def run_check(self):
        cf = load("check_fragments_under_test", "check-fragments.py")
        cf.T.DOC = os.path.join(self.d, "socal-design.tex")
        cf.T.FORMALISM = self.d
        cf.T.MAIN_FRAGMENTS = os.path.join(self.d, "main-fragments")
        buf = io.StringIO()
        try:
            with redirect_stdout(buf):
                rc = cf.main([])
        finally:
            import importlib
            importlib.reload(T)
        return rc, buf.getvalue()

    def test_clean_fixture_passes(self):
        rc, out = self.run_check()
        self.assertEqual(rc, 0, out)

    def test_orphaned_fragment_fails(self):
        self.write("main-fragments/rules/orphan.tex", "x\n")
        rc, out = self.run_check()
        self.assertEqual(rc, 1)
        self.assertIn("orphan", out)

    def test_unbalanced_fragment_fails(self):
        self.write("main-fragments/rules/rule-tfoo.tex", "\\begin{lemma}\nx\n")
        rc, out = self.run_check()
        self.assertEqual(rc, 1)
        self.assertIn("not self-contained", out)


DC_DOC = rb"""\documentclass{article}\begin{document}
\begin{definition}[Package]
\label{def:pkg}
\begin{enumerate}
\item first
\item second
\item third
\end{enumerate}
\end{definition}

% DESCRIBES: def:pkg
% COUNT: items(def:pkg) = 3
The package of Definition~\ref{def:pkg} has three clauses.
\end{document}
"""


class ContextArguments(unittest.TestCase):
    """arity-check's shape check on the grouped-context arguments."""
    ac = load("arity_check_under_test", "arity-check.py")

    def why(self, call):
        bad = self.ac.check_text(call, "<t>")
        return [m for _, _, m in bad]

    def test_valid_forms(self):
        for call in (r"\ngJ{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx'}",
                     r"\ngJ{\ngTyCtx_0}{\ngAlCtx''}{e}{\ngAlCtx'_{1}}",
                     r"\ngJT{\Theta}{\ngTup{\TENV}{\SENV}{\CENV}}{\ngAlCtx}{e}"
                     r"{\ngTup{A}{N_{\{x\}}}{U}}",
                     "\\ngJLong{\\ngTup\n  {A}{N}\n  {U}\n}{\\ngAlCtx}{e}{\\ngAlCtx}",
                     "\\ngFreshCtx{a}{\\ngTyCtx% c\n}{\\ngAlCtx}",
                     r"% \ngJ{{\ngTyCtx}}{x}{e}{y}" "\n"):
            self.assertEqual(self.why(call), [], call)

    def test_reasons(self):
        cases = [
            (r"\ngJ{{\ngTyCtx}}{\ngAlCtx}{e}{\ngAlCtx}", "argument 1", "extra brace group"),
            (r"\ngJ{\ngTyCtx}{{\ngTup{A}{N}{U}}}{e}{\ngAlCtx}", "argument 2", "extra brace group"),
            ("\\ngJTail{e}{%\n  {\\ngAlCtx}\n}", "argument 2", "extra brace group"),
            (r"\ngJ{\ngTyCtx}{\ngAlCtx}{e}{\ngTup{A}{N}{U} x}", "argument 4", "trailing material after \\ngTup"),
            (r"\ngJ{\ngTyCtx'_1 x}{\ngAlCtx}{e}{\ngAlCtx}", "argument 1", "trailing material after \\ngTyCtx"),
            (r"\ngJ{\Psi}{\ngAlCtx}{e}{\ngAlCtx}", "argument 1", "not a declared context symbol"),
            (r"\ngFreshCtx{a}{\ngTyCtx}{}", "argument 3", "empty"),
        ]
        for call, pos, reason in cases:
            msgs = self.why(call)
            self.assertEqual(len(msgs), 1, (call, msgs))
            self.assertIn(pos, msgs[0])
            self.assertIn(reason, msgs[0])

    def test_command_line_exit_status(self):
        import subprocess
        d = tempfile.mkdtemp(prefix="socal-ac-")
        try:
            p = os.path.join(d, "socal-design.tex")
            with open(p, "w") as fh:
                fh.write("$\\ngJT{\\Theta}{\\ngTyCtx}{\\ngAlCtx}{e}{\\ngAlCtx}$\n")
            tool = [sys.executable, os.path.join(HERE, "arity-check.py"), d]
            self.assertEqual(subprocess.run(tool, capture_output=True).returncode, 0)
            with open(p, "a") as fh:
                fh.write("$\\ngJT{\\Theta}{{\\ngTup{A}{N}{U}}}{\\ngAlCtx}{e}{\\ngAlCtx}$\n")
            r = subprocess.run(tool, capture_output=True, text=True)
            self.assertEqual(r.returncode, 1)
            self.assertIn("socal-design.tex:2:", r.stderr)
        finally:
            shutil.rmtree(d)


class ThetaArguments(unittest.TestCase):
    """arity-check on the region typing environment: its argument position in
    the judgments with Theta, and the rule that the formalism's sources write
    every typing judgment with it."""
    ac = load("arity_check_theta_under_test", "arity-check.py")

    def why(self, call, formalism=False):
        return [m for _, _, m in self.ac.check_text(call, "<t>", formalism)]

    def test_valid_environments(self):
        for env in (r"\Theta", r"\Theta'", r"\Theta''", r"\Theta_{P;b}",
                    r"\Theta_{k+1}", r"\Theta[\ngReg \mapsto \ngAnn]",
                    r"\Theta[\ngReg_f \mapsto \TYP]", r"\pi\Theta", "\\Theta% c\n"):
            for call in (r"\ngJT{%s}{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx'}" % env,
                         r"\ngJPT{%s}{t@L}{\ngTyCtx}{\ngAlCtx}{p}{\ngAlCtx'}" % env,
                         r"\ngJFunT{%s}{\FD}" % env,
                         r"\ngJProgT{%s}{P : t}{\ngAlCtx'}" % env):
                self.assertEqual(self.why(call, True), [], call)

    def test_invalid_environments(self):
        cases = [
            (r"\ngJT{}{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx}", "empty"),
            (r"\ngJT{{\Theta}}{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx}", "extra brace group"),
            (r"\ngJFunT{\ngTyCtx}{\FD}", "grouped context"),
            (r"\ngJProgT{\ngTup{A}{N}{U}}{P}{\ngAlCtx}", "grouped context"),
            (r"\ngJPT{\Gamma}{t}{\ngTyCtx}{\ngAlCtx}{p}{\ngAlCtx}", "not a region typing"),
            (r"\ngJFunT{\pi}{\FD}", "not a region typing"),
        ]
        for call, reason in cases:
            msgs = self.why(call)
            self.assertEqual(len(msgs), 1, (call, msgs))
            self.assertIn("argument 1 is not a region typing environment", msgs[0])
            self.assertIn(reason, msgs[0])

    def test_omitted_environment_shifts_the_arguments(self):
        # Theta forgotten: the call has one argument too few.
        msgs = self.why(r"\ngJT{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx'} and")
        self.assertEqual(len(msgs), 1, msgs)
        self.assertIn("takes 5 braced arguments, found 4", msgs[0])

    def test_judgments_without_theta_in_formalism_sources(self):
        for call in (r"\ngJ{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx}",
                     r"\ngJP{t}{\ngTyCtx}{\ngAlCtx}{p}{\ngAlCtx}",
                     r"\ngJProg{P}{\ngAlCtx}",
                     r"\ngJLong{\ngTyCtx}{\ngAlCtx}{e}{\ngAlCtx}",
                     r"$\tcfun\;\FD_\ind$",
                     r"$\vdash_{\mathit{prog}}\; P$"):
            self.assertEqual(len(self.why(call, True)), 1, call)
            self.assertEqual(self.why(call, False), [], call)
        self.assertEqual(self.why(r"$\tcfun$ and $\vdash_{\mathit{prog}}$", True), [])

    def test_formalism_sources_by_path(self):
        self.assertTrue(self.ac.is_formalism_source("./socal-design.tex"))
        self.assertTrue(self.ac.is_formalism_source("./main-fragments/rules/x.tex"))
        self.assertFalse(self.ac.is_formalism_source("./socal-macros.tex"))
        self.assertFalse(self.ac.is_formalism_source("./paper-fragments/x.tex"))
        d = tempfile.mkdtemp(prefix="socal-ac-")
        try:
            call = "$\\ngJ{\\ngTyCtx}{\\ngAlCtx}{e}{\\ngAlCtx}$\n"
            for rel in ("paper-fragments/x.tex", "main-fragments/x.tex"):
                os.makedirs(os.path.join(d, os.path.dirname(rel)), exist_ok=True)
                with open(os.path.join(d, rel), "w") as fh:
                    fh.write(call)
            bad = self.ac.check_file(os.path.join(d, "paper-fragments/x.tex"))
            self.assertEqual(bad, [])
            bad = self.ac.check_file(os.path.join(d, "main-fragments/x.tex"))
            self.assertEqual(len(bad), 1)
        finally:
            shutil.rmtree(d)


class Configurations(unittest.TestCase):
    """arity-check on configurations and transitions: the arity of \\ngCfg and
    of the transition macros, the region typing environment as each
    configuration's first component, and the rule that the formalism's sources
    write every reduction between configurations, through \\ngCfg."""
    ac = load("arity_check_config_under_test", "arity-check.py")
    SRC = r"{\Theta}{\STOR}{\MENV}{\EXPR}"
    TGT = r"{\Theta'}{\STOR'}{\MENV'}{\EXPR'}"
    STEPS = ("ngStepCfg", "ngStepCfgB", "ngStepCfgStar", "ngStepCfgLong",
             "ngStepCfgBLong", "ngStepCfgStarLong")

    def why(self, call, formalism=False):
        return [m for _, _, m in self.ac.check_text(call, "<t>", formalism)]

    def test_valid_transitions(self):
        self.assertEqual(self.why(r"\ngCfg" + self.SRC, True), [])
        for name in self.STEPS:
            call = "\\%s%s%s" % (name, self.SRC, self.TGT)
            self.assertEqual(self.why(call, True), [], call)
            call = "\\%s%s{\\Theta[\\ngReg_f \\mapsto \\TYP]}{S}{M}{e}" % (name, self.SRC)
            self.assertEqual(self.why(call, True), [], call)

    def test_source_and_target_environments_are_checked(self):
        for name in self.STEPS:
            msgs = self.why("\\%s{}{S}{M}{e}%s" % (name, self.TGT))
            self.assertEqual(len(msgs), 1, msgs)
            self.assertIn("argument 1 is not a region typing environment", msgs[0])
            msgs = self.why("\\%s%s{\\ngAlCtx}{S}{M}{e}" % (name, self.SRC))
            self.assertEqual(len(msgs), 1, msgs)
            self.assertIn("argument 5 is not a region typing environment", msgs[0])
            self.assertIn("grouped context", msgs[0])

    def test_four_argument_world_form_is_refused(self):
        # The \ngStepW argument shape given to a transition macro.
        msgs = self.why(r"\ngStepCfg{\Theta}{\STOR;\MENV;\EXPR}"
                        r"{\STOR';\MENV';\EXPR'}{\Theta'} and")
        self.assertEqual(len(msgs), 1, msgs)
        self.assertIn("takes 8 braced arguments, found 4", msgs[0])

    def test_old_forms_only_outside_the_formalism(self):
        for call in (r"\ngStepW{\Theta}{a}{b}{\Theta'}",
                     r"\ngStepWB{\Theta}{a}{b}{\Theta'}",
                     r"\ngStepWStar{\Theta}{a}{b}{\Theta'}",
                     r"$\Theta \vdash \langle \STOR;\MENV;\EXPR \rangle : \TYP$",
                     r"$\langle \Theta; S; M; e \rangle$",
                     r"$\ngCfg{\Theta}{S}{M}{e} \ngStepsto \ngCfg{\Theta}{S}{M}{e'}$",
                     r"$\ngCfg{\Theta}{S}{M}{e} \ngStepstoB \ngCfg{\Theta}{S}{M}{e'}$"):
            self.assertEqual(len(self.why(call, True)), 1, call)
            self.assertEqual(self.why(call, False), [], call)
        for ok in (r"$\ngStepsto$ and $\ngStepstoB$", r"$\set{\langle\rangle}$",
                   r"$\vdash \ngCfg{\Theta}{S}{M}{e} : \TYP$"):
            self.assertEqual(self.why(ok, True), [], ok)


class DescribesCheckCli(unittest.TestCase):
    """describes-check.py's command line, run as a subprocess on a temporary
    document, lock and pairs file. Every case checks the exit status and the
    bytes of the temporary directory."""
    TOOL = os.path.join(HERE, "describes-check.py")

    def setUp(self):
        self.d = tempfile.mkdtemp(prefix="socal-dc-")
        self.doc = os.path.join(self.d, "doc.tex")
        self.lock = os.path.join(self.d, "doc.lock.json")
        self.pairs = os.path.join(self.d, "pairs.json")
        self.fixture = DC_DOC
        with open(self.doc, "wb") as fh:
            fh.write(self.fixture)
        with open(self.pairs, "w") as fh:
            json.dump({"pairs": []}, fh)

    def tearDown(self):
        shutil.rmtree(self.d)

    def files(self):
        out = {}
        for name in sorted(os.listdir(self.d)):
            with open(os.path.join(self.d, name), "rb") as fh:
                out[name] = fh.read()
        return out

    def run_tool(self, *args, paths=True):
        import subprocess
        argv = list(args)
        if paths:
            argv += ["--doc", self.doc, "--lock", self.lock, "--pairs", self.pairs]
        p = subprocess.run([sys.executable, self.TOOL] + argv,
                           capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr

    def seed(self):
        rc, out = self.run_tool("--accept")
        self.assertEqual(rc, 0, out)
        return self.files()

    def drift(self):
        """Change the described definition and not the paragraph describing it."""
        with open(self.doc, "wb") as fh:
            fh.write(self.fixture.replace(b"third\n", b"third, changed\n", 1))

    def assert_rejected(self, *args):
        before = self.files()
        rc, out = self.run_tool(*args)
        self.assertEqual(rc, 2, out)
        self.assertIn("usage:", out)
        self.assertEqual(self.files(), before, "a rejected invocation wrote")
        return out

    def test_unknown_options_are_rejected(self):
        self.seed()
        for bad in (["--dryrun"], ["--acept"], ["--enforse"], ["--verbose"],
                    ["-x"], ["stray-positional"]):
            self.assert_rejected(*bad)

    def test_abbreviations_are_rejected(self):
        self.seed()
        self.assert_rejected("--acc")
        self.assert_rejected("--enf")

    def test_accept_with_unknown_option_does_not_write(self):
        self.seed()
        self.drift()
        for extra in (["--dry-rn"], ["--force"], ["positional"]):
            self.assert_rejected("--accept", *extra)
            self.assert_rejected(*extra, "--accept")
        # the same, with no lock yet: none is created
        os.remove(self.lock)
        self.assert_rejected("--accept", "--dryrun")
        self.assertFalse(os.path.exists(self.lock))

    def test_conflicting_modes_and_missing_values_are_rejected(self):
        self.seed()
        self.assert_rejected("--report", "--enforce")
        self.assert_rejected("--accept", "--enforce")
        self.assert_rejected("--accept", "--self-test")
        rc, out = self.run_tool("--accept", "--lock", paths=False)
        self.assertEqual(rc, 2, out)

    def test_bare_dry_run_is_rejected(self):
        self.seed()
        out = self.assert_rejected("--dry-run")
        self.assertIn("--dry-run applies only to --accept", out)
        self.assert_rejected("--enforce", "--dry-run")
        self.assert_rejected("--report", "--dry-run")

    def test_accept_dry_run_reports_and_does_not_write(self):
        self.seed()
        self.drift()
        before = self.files()
        rc, out = self.run_tool("--accept", "--dry-run")
        self.assertEqual(rc, 0, out)
        self.assertIn("DRY RUN", out)
        self.assertIn("~ site", out)
        self.assertIn("~ env def:pkg", out)
        self.assertIn("would be written", out)
        self.assertEqual(self.files(), before)
        # option order does not matter
        rc, out = self.run_tool("--dry-run", "--accept")
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.files(), before)
        # with no lock yet, a dry run does not create one
        os.remove(self.lock)
        rc, out = self.run_tool("--accept", "--dry-run")
        self.assertEqual(rc, 0, out)
        self.assertIn("+ site", out)
        self.assertFalse(os.path.exists(self.lock))

    def test_dry_run_matches_real_accept(self):
        self.seed()
        self.drift()
        _, dry = self.run_tool("--accept", "--dry-run")
        rc, real = self.run_tool("--accept")
        self.assertEqual(rc, 0, real)
        changes = lambda s: [l for l in s.splitlines() if l.startswith("  ~ ")]
        self.assertTrue(changes(dry))
        self.assertEqual(changes(dry), changes(real))

    def test_accept_writes_and_clears_the_failure(self):
        self.assertFalse(os.path.exists(self.lock))
        self.seed()
        self.assertTrue(os.path.exists(self.lock))
        self.drift()
        rc, out = self.run_tool("--enforce")
        self.assertEqual(rc, 1, out)
        old = self.files()["doc.lock.json"]
        rc, out = self.run_tool("--accept")
        self.assertEqual(rc, 0, out)
        self.assertIn("accepted:", out)
        self.assertNotEqual(self.files()["doc.lock.json"], old)
        rc, out = self.run_tool("--enforce")
        self.assertEqual(rc, 0, out)

    def test_report_and_enforce(self):
        self.seed()
        before = self.files()
        for args in ((), ("--report",), ("--enforce",)):
            rc, out = self.run_tool(*args)
            self.assertEqual(rc, 0, out)
            self.assertIn("0 Check-A failure(s)", out)
        self.drift()
        before = self.files()
        rc, out = self.run_tool()
        self.assertEqual(rc, 0, out)
        self.assertIn("[report]: 1 Check-A failure(s)", out)
        rc, out = self.run_tool("--report")
        self.assertEqual(rc, 0, out)
        rc, out = self.run_tool("--enforce")
        self.assertEqual(rc, 1, out)
        self.assertIn("[enforce]: 1 Check-A failure(s)", out)
        self.assertEqual(self.files(), before, "report/enforce wrote")

    def test_help(self):
        self.seed()
        before = self.files()
        for args in (("--help",), ("-h",), ("--accept", "--help")):
            rc, out = self.run_tool(*args)
            self.assertEqual(rc, 0, out)
            for opt in ("--report", "--enforce", "--accept", "--dry-run",
                        "--self-test", "--doc", "--lock", "--pairs", "--sweep-only"):
                self.assertIn(opt, out)
        self.assertEqual(self.files(), before)

    def test_self_test_takes_no_other_option(self):
        rc, out = self.run_tool("--self-test", "--lock", self.lock, paths=False)
        self.assertEqual(rc, 2, out)
        self.assertFalse(os.path.exists(self.lock))


class PreCommitGate(unittest.TestCase):
    """tools/pre-commit, run in a temporary git repository with a stub `make`
    that records its arguments and exits with a chosen status. Each case
    stages files and checks which builds the gate asks for: `make mech-lean`
    for mechanization/lean/, `make mech-rocq` for mechanization/rocq/, `make
    mech` for both or for a shared file under mechanization/, `make` for the
    document's sources, nothing otherwise.
    HOME points into the temporary directory, so the gate's PATH prefix
    ($HOME/.elan/bin) finds no real tool."""
    HOOK = os.path.join(HERE, "pre-commit")

    def setUp(self):
        import subprocess
        self.sp = subprocess
        self.d = tempfile.mkdtemp(prefix="socal-gate-")
        self.repo = os.path.join(self.d, "repo")
        self.bin = os.path.join(self.d, "bin")
        self.log = os.path.join(self.d, "make.log")
        os.makedirs(self.repo)
        os.makedirs(self.bin)
        stub = os.path.join(self.bin, "make")
        with open(stub, "w") as fh:
            fh.write('#!/bin/sh\necho "make $*" >> "$STUB_LOG"\n'
                     'if [ -n "$STUB_FAIL_ARGS" ] && [ "$*" = "$STUB_FAIL_ARGS" ]; then exit 1; fi\n'
                     'exit "${STUB_STATUS:-0}"\n')
        os.chmod(stub, 0o755)
        self.git("init", "-q")

    def tearDown(self):
        shutil.rmtree(self.d, ignore_errors=True)

    def fresh(self):
        # A new repository for the next subtest.
        self.tearDown()
        self.setUp()

    def env(self, status=0, fail_args=""):
        e = dict(os.environ)
        e.update(HOME=self.d, STUB_LOG=self.log, STUB_STATUS=str(status), STUB_FAIL_ARGS=fail_args,
                 PATH=self.bin + os.pathsep + e.get("PATH", ""),
                 GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.invalid",
                 GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@example.invalid")
        return e

    def git(self, *args, status=0):
        return self.sp.run(["git", "-C", self.repo, *args], env=self.env(status),
                           capture_output=True, text=True)

    def stage(self, *paths):
        for p in paths:
            full = os.path.join(self.repo, p)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, "w") as fh:
                fh.write("x\n")
            self.git("add", p)

    def run_gate(self, status=0, fail_args=""):
        r = self.sp.run(["bash", self.HOOK], cwd=self.repo, env=self.env(status, fail_args),
                        capture_output=True, text=True)
        calls = []
        if os.path.exists(self.log):
            with open(self.log) as fh:
                calls = fh.read().split("\n")[:-1]
        return r.returncode, calls

    def test_document_triggers(self):
        for path in ("socal-macros.tex", "defs.tex", "refs.bib", "socal-design.tex",
                     "Makefile", "main-fragments/results/x.tex", "tools/x.py",
                     "descriptive-surface.lock.json"):
            with self.subTest(path=path):
                self.fresh()
                self.stage(path)
                rc, calls = self.run_gate()
                self.assertEqual((rc, calls), (0, ["make "]), path)

    def test_lean_trigger(self):
        for path in ("mechanization/lean/SoCal/X.lean", "mechanization/lean/CORRESPONDENCE.md",
                     "mechanization/lean/tools/check-no-admits.py"):
            with self.subTest(path=path):
                self.fresh()
                self.stage(path)
                self.assertEqual(self.run_gate(), (0, ["make mech-lean"]))

    def test_rocq_trigger(self):
        for path in ("mechanization/rocq/SoCal/Base.v", "mechanization/rocq/_RocqProject",
                     "mechanization/rocq/tools/rocq-check.py"):
            with self.subTest(path=path):
                self.fresh()
                self.stage(path)
                self.assertEqual(self.run_gate(), (0, ["make mech-rocq"]))

    def test_shared_mechanization_trigger(self):
        # both developments, or a file they share, run both
        for paths in (("mechanization/lean/SoCal/X.lean", "mechanization/rocq/SoCal/X.v"),
                      ("mechanization/README.md",)):
            with self.subTest(paths=paths):
                self.fresh()
                self.stage(*paths)
                self.assertEqual(self.run_gate(), (0, ["make mech"]))
        # the dependency map and its generator are shared files too, and also
        # run the map's drift check first
        for paths in (("mechanization/tools/deps.py",),
                      ("mechanization/rocq/SoCal/X.v", "mechanization/DEPENDENCIES.md")):
            with self.subTest(paths=paths):
                self.fresh()
                self.stage(*paths)
                self.assertEqual(self.run_gate(), (0, ["make check-deps", "make mech"]))

    def test_example_programs_trigger(self):
        # the canonical example programs, their generator and their generated modules run the
        # read-only drift check first, then the shared-file build; a stale output refuses the commit
        for path, build in (("mechanization/examples/legal/L01-x.md", "make mech"),
                            ("mechanization/examples/programs/L07.program.json", "make mech"),
                            ("mechanization/tools/examples.py", "make mech"),
                            ("mechanization/lean/SoCal/Examples/Programs/L07.lean", "make mech-lean"),
                            ("mechanization/rocq/SoCal/Examples/Programs/L07.v", "make mech-rocq")):
            with self.subTest(path=path):
                self.fresh()
                self.stage(path)
                self.assertEqual(self.run_gate(), (0, ["make check-examples", build]))
                self.fresh()
                self.stage(path)
                rc, calls = self.run_gate(fail_args="check-examples")
                self.assertNotEqual(rc, 0)
                self.assertEqual(calls, ["make check-examples"])
        # with a document change, `make` (whose `make check` includes it) runs it once
        self.fresh()
        self.stage("socal-design.tex", "mechanization/examples/programs/L07.program.json")
        self.assertEqual(self.run_gate(), (0, ["make mech", "make "]))

    MAP = "mechanization/DEPENDENCIES.md"

    def map_bytes(self):
        with open(os.path.join(self.repo, self.MAP), "rb") as fh:
            return fh.read()

    def test_map_only_stale(self):
        # a stale map: the drift check fails, the gate stops before the
        # mechanization build, and the map is left as staged
        self.stage(self.MAP)
        before = self.map_bytes()
        rc, calls = self.run_gate(fail_args="check-deps")
        self.assertNotEqual(rc, 0)
        self.assertEqual(calls, ["make check-deps"])
        self.assertEqual(self.map_bytes(), before)

    def test_map_only_regenerated(self):
        # a regenerated map: the drift check passes and the shared-file build runs
        self.stage(self.MAP)
        before = self.map_bytes()
        self.assertEqual(self.run_gate(), (0, ["make check-deps", "make mech"]))
        self.assertEqual(self.map_bytes(), before)

    def test_generator_change(self):
        for fail, want in (("", (0, ["make check-deps", "make mech"])),
                           ("check-deps", (1, ["make check-deps"]))):
            with self.subTest(fail=fail):
                self.fresh()
                self.stage("mechanization/tools/deps.py")
                rc, calls = self.run_gate(fail_args=fail)
                self.assertEqual((rc != 0, calls), (want[0] != 0, want[1]))

    def test_paper_and_map_change(self):
        # with a document change the gate runs `make`, whose `make check`
        # includes the drift check, so no separate check-deps call
        self.stage("main-fragments/results/x.tex", self.MAP)
        before = self.map_bytes()
        self.assertEqual(self.run_gate(), (0, ["make mech", "make "]))
        self.assertEqual(self.map_bytes(), before)
        # and a failing document build (which a stale map fails) fails the gate
        self.fresh()
        self.stage("socal-design.tex", "mechanization/tools/deps.py")
        rc, calls = self.run_gate(fail_args="")
        self.assertEqual((rc, calls), (0, ["make mech", "make "]))
        self.fresh()
        self.stage("socal-design.tex", "mechanization/tools/deps.py")
        rc, calls = self.run_gate(status=2)
        self.assertNotEqual(rc, 0)
        self.assertNotIn("make check-deps", calls)

    def test_installed_gate_refuses_a_stale_map(self):
        # through `git commit` with the installed copy: a map-only commit whose
        # drift check fails is refused, and the map is left as staged
        hook = os.path.join(self.repo, ".git", "hooks", "pre-commit")
        shutil.copy(self.HOOK, hook)
        os.chmod(hook, 0o755)
        self.stage(self.MAP)
        before = self.map_bytes()
        r = self.sp.run(["git", "-C", self.repo, "commit", "-q", "-m", "map"],
                        env=self.env(fail_args="check-deps"), capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0, r.stderr)
        self.assertNotEqual(self.git("rev-parse", "-q", "--verify", "HEAD").returncode, 0)
        self.assertEqual(self.map_bytes(), before)
        r = self.sp.run(["git", "-C", self.repo, "commit", "-q", "-m", "map"],
                        env=self.env(), capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_both_triggers(self):
        self.stage("mechanization/lean/CORRESPONDENCE.md", "refs.bib")
        self.assertEqual(self.run_gate(), (0, ["make mech-lean", "make "]))

    def test_no_trigger(self):
        # A source basename in a subdirectory does not trigger the document build.
        for path in ("README.md", "docs/socal-macros.tex", "x/defs.tex",
                     "refs.bib.orig", "docs/refs.bib", ".gitignore"):
            with self.subTest(path=path):
                self.fresh()
                self.stage(path)
                self.assertEqual(self.run_gate(), (0, []), path)

    def test_failing_build_fails_the_gate(self):
        for path, call in (("socal-macros.tex", "make "),
                           ("mechanization/lean/SoCal/X.lean", "make mech-lean"),
                           ("mechanization/rocq/SoCal/X.v", "make mech-rocq"),
                           ("mechanization/examples/README.md", "make check-examples")):
            with self.subTest(path=path):
                self.fresh()
                self.stage(path)
                rc, calls = self.run_gate(status=2)
                self.assertNotEqual(rc, 0)
                self.assertEqual(calls, [call])

    def lock_edited_unstaged(self):
        # A committed lock, then a working-tree edit left unstaged.
        lock = os.path.join(self.repo, "descriptive-surface.lock.json")
        with open(lock, "w") as fh:
            fh.write("{}\n")
        self.git("add", "descriptive-surface.lock.json")
        self.git("commit", "-q", "-m", "lock")
        with open(lock, "w") as fh:
            fh.write('{"changed": 1}\n')

    def test_unstaged_lock_refuses_document_commit(self):
        # The describes check reads the working-tree lock, so a document
        # commit beside an unstaged lock edit would be checked against a lock
        # it does not contain: the gate refuses before running any build.
        for path in ("socal-design.tex", "main-fragments/results/x.tex",
                     "tools/x.py"):
            with self.subTest(path=path):
                self.fresh()
                self.lock_edited_unstaged()
                self.stage(path)
                rc, calls = self.run_gate()
                self.assertNotEqual(rc, 0, path)
                self.assertEqual(calls, [], path)

    def test_staged_lock_passes(self):
        self.lock_edited_unstaged()
        self.git("add", "descriptive-surface.lock.json")
        self.stage("socal-design.tex")
        self.assertEqual(self.run_gate(), (0, ["make "]))

    def test_unstaged_lock_ignored_without_document_change(self):
        # Neither a mechanization-only nor an unrelated commit reads the lock.
        for path, calls in (("mechanization/lean/SoCal/X.lean", ["make mech-lean"]),
                            ("mechanization/rocq/SoCal/X.v", ["make mech-rocq"]),
                            ("README.md", [])):
            with self.subTest(path=path):
                self.fresh()
                self.lock_edited_unstaged()
                self.stage(path)
                self.assertEqual(self.run_gate(), (0, calls), path)

    def test_installed_gate_blocks_a_commit(self):
        # The hook as `make install-hooks` installs it (a copy), in the
        # temporary repository: a failing document build refuses the commit,
        # a passing one lets it through.
        hook = os.path.join(self.repo, ".git", "hooks", "pre-commit")
        shutil.copy(self.HOOK, hook)
        os.chmod(hook, 0o755)
        self.stage("defs.tex")
        r = self.git("commit", "-q", "-m", "x", status=1)
        self.assertNotEqual(r.returncode, 0, r.stderr)
        self.assertNotEqual(self.git("rev-parse", "-q", "--verify", "HEAD").returncode, 0)
        r = self.git("commit", "-q", "-m", "x", status=0)
        self.assertEqual(r.returncode, 0, r.stderr)


class DepsRoot(unittest.TestCase):
    """mechanization/tools/deps.py finds the repository root by searching
    upward for socal-design.tex beside main-fragments/, not by a fixed number
    of `..` steps, so it keeps working if it moves to another depth."""
    DEPS = os.path.join(os.path.dirname(HERE), "mechanization", "tools", "deps.py")

    def load(self):
        spec = importlib.util.spec_from_file_location("socal_deps", self.DEPS)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod

    def test_real_root(self):
        self.assertEqual(self.load().REPO, os.path.dirname(HERE))

    def test_any_depth(self):
        deps = self.load()
        d = tempfile.mkdtemp(prefix="socal-deps-")
        try:
            os.makedirs(os.path.join(d, "main-fragments"))
            open(os.path.join(d, "socal-design.tex"), "w").close()
            for sub in ("a", os.path.join("a", "b"), os.path.join("a", "b", "c")):
                os.makedirs(os.path.join(d, sub), exist_ok=True)
                self.assertEqual(deps.find_repo(os.path.join(d, sub)), d)
            # a directory with the document but no fragments is not the root
            os.makedirs(os.path.join(d, "a", "x", "main"))
            open(os.path.join(d, "a", "x", "socal-design.tex"), "w").close()
            self.assertEqual(deps.find_repo(os.path.join(d, "a", "x", "main")), d)
        finally:
            shutil.rmtree(d)

    def test_no_root(self):
        deps = self.load()
        d = tempfile.mkdtemp(prefix="socal-deps-")
        try:
            with self.assertRaises(SystemExit):
                deps.find_repo(d)
        finally:
            shutil.rmtree(d)


class DepsDrift(unittest.TestCase):
    """deps.py --check, the read-only drift check of mechanization/DEPENDENCIES.md,
    on a fixture repository with its own copies of deps.py and socal_tex.py: the
    map --md writes passes, checking leaves it untouched, a changed \\ref fails
    with the regeneration command, regenerating passes again, and successive
    generations are byte-identical."""
    DEPS = os.path.join(os.path.dirname(HERE), "mechanization", "tools", "deps.py")
    FRAGS = {
        "results/thm-progress.tex": "\\begin{theorem}\\label{thm:progress}P\\end{theorem}\n",
        "results/thm-preservation.tex": "\\begin{theorem}\\label{thm:preservation}Q\\end{theorem}\n",
        "results/thm-type-safety.tex":
            "\\begin{theorem}\\label{thm:type-safety}By \\ref{thm:progress}, \\ref{thm:preservation}.\\end{theorem}\n",
        "results/lem-a.tex": "\\begin{lemma}\\label{lem:a}A\\end{lemma}\n",
        "results/lem-b.tex": "\\begin{lemma}\\label{lem:b}B\\end{lemma}\n",
        "results/lem-b.proof.tex": "\\begin{proof}By \\ref{lem:a}.\\end{proof}\n",
        "definitions/def-x.tex": "\\begin{definition}\\label{def:x}X\\end{definition}\n",
    }

    def setUp(self):
        import subprocess
        self.sp = subprocess
        self.d = tempfile.mkdtemp(prefix="socal-depsdrift-")
        for rel, text in self.FRAGS.items():
            path = os.path.join(self.d, "main-fragments", rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w") as fh:
                fh.write(text)
        with open(os.path.join(self.d, "socal-design.tex"), "w") as fh:
            fh.write("\\input{main-fragments/results/thm-progress}%\nUses \\ref{lem:b}.\n"
                     "\\input{main-fragments/results/thm-preservation}%\nUses \\ref{lem:a}.\n"
                     "\\section{End}\n")
        os.makedirs(os.path.join(self.d, "tools"))
        os.makedirs(os.path.join(self.d, "mechanization", "tools"))
        shutil.copy(os.path.join(HERE, "socal_tex.py"), os.path.join(self.d, "tools"))
        shutil.copy(self.DEPS, os.path.join(self.d, "mechanization", "tools"))
        self.map = os.path.join(self.d, "mechanization", "DEPENDENCIES.md")

    def tearDown(self):
        shutil.rmtree(self.d, ignore_errors=True)

    def deps(self, *argv):
        return self.sp.run([sys.executable, os.path.join(self.d, "mechanization", "tools", "deps.py")] + list(argv),
                           cwd=self.d, capture_output=True, text=True)

    def read(self):
        with open(self.map, "rb") as fh:
            return fh.read()

    def test_drift_detected_and_repaired(self):
        self.assertEqual(self.deps("--md", self.map).returncode, 0)
        first = self.read()
        self.assertIn(b"lem-b", first)
        r = self.deps("--check", self.map)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("up to date", r.stdout)
        self.assertEqual(self.read(), first)           # checking leaves the map untouched
        self.assertEqual(self.deps("--md", self.map).returncode, 0)
        self.assertEqual(self.read(), first)           # a second generation is byte-identical
        self.assertEqual(self.deps().stdout.encode(), first)   # stdout is the same map
        # change a reference the generator tracks: lem:b's proof now cites def:x, not lem:a
        with open(os.path.join(self.d, "main-fragments", "results", "lem-b.proof.tex"), "w") as fh:
            fh.write("\\begin{proof}By \\ref{def:x}.\\end{proof}\n")
        r = self.deps("--check", self.map)
        self.assertEqual(r.returncode, 1)
        self.assertIn("out of date", r.stderr)
        self.assertIn("python3 mechanization/tools/deps.py --md mechanization/DEPENDENCIES.md", r.stderr)
        self.assertEqual(self.read(), first)           # a failing check writes nothing
        self.assertEqual(self.deps("--md", self.map).returncode, 0)
        self.assertNotEqual(self.read(), first)
        self.assertEqual(self.deps("--check", self.map).returncode, 0)

    def test_missing_map(self):
        r = self.deps("--check", self.map)
        self.assertEqual(r.returncode, 1)
        self.assertIn("cannot read", r.stderr)


if __name__ == "__main__":
    unittest.main()
