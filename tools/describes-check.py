#!/usr/bin/env python3
"""Mechanical check on socal-design.tex's DESCRIPTIVE SURFACE.

This document's recurring defect is not a wrong proof.  It is a
statement changing while a site that describes it does not, or a
relation being read at the wrong object.  This tool finds that shape
mechanically.

It reuses the parser of tools/socal_tex.py -- `strip_comments` (byte-for-
byte comment masking) and `scan_environments` (one shared stack, so a
nested \\begin{enumerate} can never close an outer \\begin{definition})
-- and adds no second LaTeX reader.  Where the parser cannot resolve
something unambiguously it says so and stops, rather than guessing.

FOUR CHECKS

  A  DESCRIBES-DIGEST.  An annotation

         % DESCRIBES: lem:preservation-lv, def:reduct-package

     placed before a paragraph declares that the paragraph restates
     those results.  The lock records, per (site, described label), the
     digest of the described environment last accepted and the digest
     of the describing paragraph itself.  The check FAILS when a
     described label's digest has moved and the describing paragraph's
     has not.  That edge -- and only that edge -- is the defect.

     Digests are normalised by stripping comments and collapsing
     whitespace, and by NOTHING ELSE.  A renamed metavariable IS a
     change and must trip the check.

  B  DECLARED COUNTS.  An annotation

         % COUNT: items(def:reduct-package) = 13

     declares a count that prose beneath it states in words.  FAILS
     when the computed count differs from the declared one.

  C  CENSUSES.  Emitted on every run: labels with no \\ref citation;
     labels cited only from comments; environments whose digest has
     moved since the last accepted lock.  The third lists the
     statements that changed since that lock.

  D  OBJECT-KEYED PROXIMITY SWEEP, declared per sweep in
     tools/sweep-pairs.json.  Over a sliding window of N
     lines, flag any window naming an object from set A together with
     an object or term from set B.  This check DOES NOT DECIDE
     CORRECTNESS.  It produces a reading list, it never fails a build,
     and it says so in its own output.

MODES
  --report   (default) run everything, exit 0
  --enforce  exit 1 on a Check A or Check B failure.  Check D is
             report-only in both modes.
  --accept   rewrite the lock.  Prints every digest it changes; it is
             never silent and never the default.
  --accept --dry-run
             print the changes --accept would make; the lock is not
             written.  --dry-run is accepted only with --accept: the
             other modes never write.

Usage:
  describes-check.py [--report|--enforce|--accept [--dry-run]] [--doc F]
                     [--lock F] [--pairs F] [--sweep-only NAME]
  describes-check.py --self-test

Arguments are parsed strictly, before anything is read or written: an
unknown or abbreviated option, a positional argument, two modes, or
--dry-run without --accept is a usage error (exit 2).
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_DOC = os.path.join(os.path.dirname(HERE), "socal-design.tex")
DEFAULT_LOCK = os.path.join(os.path.dirname(HERE), "descriptive-surface.lock.json")
DEFAULT_PAIRS = os.path.join(HERE, "sweep-pairs.json")

STATEMENT_ENVS = {"lemma", "theorem", "corollary", "definition"}
LIST_ENVS = {"enumerate", "itemize", "description"}
REF_CMDS = ("ref", "Cref", "cref", "autoref", "eqref", "pageref")


sys.path.insert(0, HERE)
import socal_tex as EX  # noqa: E402  (strip_comments, scan_environments, assemble)


class CheckError(Exception):
    """A problem the tool refuses to guess its way past."""


# ------------------------------------------------------------ digesting

_WS = re.compile(rb"\s+")


def normalise(chunk):
    """Comments stripped, whitespace collapsed, and nothing else.

    Deliberately not more: lower-casing, macro expansion or metavariable
    folding would all make a rename invisible, and a rename is exactly
    the change this document keeps failing to propagate."""
    return _WS.sub(b" ", EX.strip_comments(chunk)).strip()


def digest(chunk):
    return hashlib.sha256(normalise(chunk)).hexdigest()[:16]


def describing_digest(chunk):
    """Digest of a describing block, which may be a COMMENT block.

    A comment block can describe a statement as well as the rendered text
    can, and readers orient themselves by the header comments before the
    rendered text, so a comment block must be describable. `normalise` blanks comments and
    would give every such block the digest of the empty string, so an
    all-comment block is digested from its raw text with whitespace
    collapsed instead."""
    n = normalise(chunk)
    if n:
        return hashlib.sha256(n).hexdigest()[:16]
    return hashlib.sha256(b"c:" + _WS.sub(b" ", chunk).strip()).hexdigest()[:16]


# ------------------------------------------------------------- document

class Doc(object):
    """One parse of the document, shared by all four checks."""

    def __init__(self, path):
        self.path = path
        # socal-design.tex inputs its units from main-fragments/; every check
        # here reads the ASSEMBLED text (identical to the document before it
        # was factored), and reports positions in the file the author edits.
        self.raw, self._lmap = EX.assemble(path, with_map=True)
        self.masked = EX.strip_comments(self.raw)
        self.spans = EX.scan_environments(self.masked, os.path.basename(path))
        self.lines = self.raw.split(b"\n")
        self._line_starts = []
        off = 0
        for ln in self.lines:
            self._line_starts.append(off)
            off += len(ln) + 1

        self.labels = {}
        dupes = {}
        for m in re.finditer(rb"\\label\{([^}]*)\}", self.masked):
            name = m.group(1).decode("utf-8", "replace")
            dupes.setdefault(name, []).append(m.start())
        for name, offs in dupes.items():
            if len(offs) > 1:
                raise CheckError("%s: duplicate \\label{%s} (%d occurrences)"
                                 % (path, name, len(offs)))
            self.labels[name] = offs[0]
        self.label_order = sorted(self.labels.items(), key=lambda kv: kv[1])

    def at(self, line_no):
        """(file, line) that assembled line `line_no` came from."""
        if 1 <= line_no <= len(self._lmap):
            return self._lmap[line_no - 1]
        return (os.path.basename(self.path), line_no)

    def line_of(self, offset):
        lo, hi = 0, len(self._line_starts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self._line_starts[mid] <= offset:
                lo = mid
            else:
                hi = mid - 1
        return lo + 1

    def env_span(self, label):
        """The innermost named statement environment holding `label`.

        Refuses, rather than guessing, when the label is not inside
        one -- a \\label on a \\section or a \\paragraph has no body to
        digest and must not be silently attributed to a neighbour."""
        if label not in self.labels:
            raise CheckError("no \\label{%s} in %s" % (label, self.path))
        p = self.labels[label]
        cand = [s for s in self.spans
                if s["name"] in STATEMENT_ENVS and s["start"] <= p < s["end"]]
        if not cand:
            raise CheckError(
                "\\label{%s} (line %d) is not inside a lemma/theorem/"
                "corollary/definition; it has no body to digest"
                % (label, self.line_of(p)))
        return max(cand, key=lambda s: s["depth"])

    def is_own_label(self, label):
        """True when `label` names the environment rather than one of its
        items: no \\item stands between the environment's start and it.
        An item label with no citation is ordinary; a STATEMENT with no
        citation is the census entry worth reading."""
        s = self.env_span(label)
        head = self.masked[s["start"]:self.labels[label]]
        return re.search(rb"\\item(?![a-zA-Z])", head) is None

    def env_digest(self, label):
        s = self.env_span(label)
        return digest(self.raw[s["start"]:s["end"]])

    def is_comment_line(self, i):
        return self.lines[i].lstrip().startswith(b"%")

    # ------------------------------------------------------- counting

    def top_level_items(self, label):
        """Items of the outermost list(s) inside the labelled environment.

        Depth-aware on purpose: def:storewf has fifteen \\item\\label
        entries but TWELVE clauses, three of them being (a)(b)(c) under
        one clause.  A flat count of \\item would declare the wrong
        number and the check would enforce it."""
        s = self.env_span(label)
        inner = [x for x in self.spans if x["name"] in LIST_ENVS
                 and s["start"] < x["start"] and x["end"] <= s["end"]]
        if not inner:
            return [], 0
        d = min(x["depth"] for x in inner)
        outer = [x for x in inner if x["depth"] == d]
        deeper = [(x["start"], x["end"]) for x in inner if x["depth"] > d]
        found = []
        for o in outer:
            for m in re.finditer(rb"\\item(?![a-zA-Z])",
                                 self.masked[o["start"]:o["end"]]):
                p = o["start"] + m.start()
                if any(a <= p < b for a, b in deeper):
                    continue
                lab = re.match(rb"\s*\\label\{([^}]*)\}", self.masked[p + 5:])
                found.append(lab.group(1).decode() if lab else "(unlabelled)")
        return found, len(outer)

    def labelled_items(self, label):
        s = self.env_span(label)
        body = self.masked[s["start"]:s["end"]]
        return [m.group(1).decode()
                for m in re.finditer(rb"\\item\s*\\label\{([^}]*)\}", body)]

    def ref_count(self, label, in_comments=False):
        hay = self.comment_text() if in_comments else self.masked
        n = 0
        for cmd in REF_CMDS:
            n += len(re.findall(
                (r"\\%s\{%s\}" % (cmd, re.escape(label))).encode(), hay))
        return n

    def comment_text(self):
        """Exactly the bytes strip_comments blanked: the comments alone."""
        if not hasattr(self, "_ctext"):
            out = bytearray(self.raw)
            for i, b in enumerate(self.masked):
                if b != self.raw[i]:
                    continue
                out[i] = 0x20 if self.raw[i] not in (0x0A,) else 0x0A
            # keep only positions the mask blanked
            keep = bytearray(len(self.raw))
            for i in range(len(self.raw)):
                keep[i] = self.raw[i] if self.masked[i] != self.raw[i] else (
                    0x0A if self.raw[i] == 0x0A else 0x20)
            self._ctext = bytes(keep)
        return self._ctext

    def comment_mentions(self, label):
        """Citations of a label from prose in comments.

        The document's own record comments name results in a hyphenated
        form (lem-preservation-lv) as well as by \\ref, so both are
        counted; otherwise "cited only from comments" would report
        results that half the appendix headers discuss."""
        hay = self.comment_text()
        n = self.ref_count(label, in_comments=True)
        for variant in {label, label.replace(":", "-")}:
            n += len(re.findall(r"(?<![A-Za-z0-9:_-])%s(?![A-Za-z0-9:_-])"
                                % re.escape(variant), hay.decode("utf-8", "replace")))
        return n

    def envs_matching(self, pattern):
        rx = re.compile(pattern)
        out = []
        for name, off in self.label_order:
            if not rx.search(name):
                continue
            cand = [s for s in self.spans if s["name"] in STATEMENT_ENVS
                    and s["start"] <= off < s["end"]]
            if cand:
                out.append(name)
        return out


# ---------------------------------------------------------- annotations

ANN_RE = re.compile(
    r"^\s*%\s*(DESCRIBES|COUNT)\b(?:\s+site=([A-Za-z0-9_.-]+))?"
    r"(?:\s+in\s+(\d+)\s+lines)?\s*:\s*(.*?)\s*$")
# The trailing `stated` is an explicit opt-in to check B2. Without it the
# tool checks the count and says nothing about the prose: several COUNTs
# may share one block, and a tool that guessed which numeral belonged to
# which would produce false alarms and be switched off.
COUNT_RE = re.compile(r"^([a-z_]+)\(([^)]*)\)\s*=\s*(\d+)"
                      r"(?:\s+stated\s+as\s+([A-Za-z]+)"
                      r"(?:\s+in\s+(\d+)\s+lines)?)?\s*$")


def read_annotations(doc):
    """Annotation lines, each bound to the paragraph immediately below.

    A DESCRIBES with no paragraph under it, or a COUNT whose expression
    does not parse, is a hard error.  An annotation that silently
    attaches to nothing is worse than no annotation: it reports a site
    as covered when it is not."""
    describes, counts, errors = [], [], []
    n = len(doc.lines)
    i = 0
    anchor_seen = {}
    while i < n:
        m = ANN_RE.match(doc.lines[i].decode("utf-8", "replace"))
        if not m:
            i += 1
            continue
        kind, site_override, payload = m.group(1), m.group(2), m.group(4)
        scope = int(m.group(3)) if m.group(3) else None
        line_no = i + 1
        if kind == "COUNT":
            cm = COUNT_RE.match(payload)
            if not cm:
                errors.append("%s:%d: COUNT payload %r does not parse as "
                              "fn(arg) = N" % (*doc.at(line_no), payload))
            else:
                # A COUNT binds to the block beneath it whether that block
                # is rendered prose or a comment header: both are places
                # this document has stated a count in words and let it go
                # stale, and both must be readable by check B2.
                j = i + 1
                while j < n and not doc.lines[j].strip():
                    j += 1
                k = j
                while k < n and doc.lines[k].strip():
                    k += 1
                counts.append({"line": line_no, "fn": cm.group(1),
                               "arg": cm.group(2).strip(),
                               "want": int(cm.group(3)),
                               "stated": cm.group(4),
                               "scope": int(cm.group(5) or B2_LINES),
                               "block": b"\n".join(doc.lines[j:k]),
                               "block_line": j + 1,
                               "expr": "%s(%s)" % (cm.group(1), cm.group(2).strip())})
            i += 1
            continue

        labels = [x.strip() for x in payload.split(",") if x.strip()]
        if not labels:
            errors.append("%s:%d: DESCRIBES names no label" % (*doc.at(line_no),))
            i += 1
            continue
        # the paragraph: skip further annotation/comment/blank lines, then
        # take lines to the next blank line.
        j = i + 1
        while j < n and (not doc.lines[j].strip()
                         or ANN_RE.match(doc.lines[j].decode("utf-8", "replace"))):
            j += 1
        if j >= n:
            errors.append("%s:%d: DESCRIBES has no paragraph beneath it"
                          % (*doc.at(line_no),))
            i += 1
            continue
        first = doc.lines[j].lstrip()
        if first.startswith(b"\\end{"):
            errors.append("%s:%d: DESCRIBES is followed by %s, not a paragraph"
                          % (*doc.at(line_no), first[:20].decode()))
            i += 1
            continue
        # A header comment in this document is one unbroken run of `%`
        # lines hundreds long. Digesting the whole run would mean any edit
        # anywhere in it refreshed every site inside it, so `in N lines`
        # bounds the describing block to the passage that does the
        # describing.
        k = j
        while k < n and doc.lines[k].strip():
            k += 1
        if scope:
            k = min(k, j + scope)
        para = b"\n".join(doc.lines[j:k])
        if not _WS.sub(b" ", para).strip():
            errors.append("%s:%d: DESCRIBES binds to an empty block"
                          % (*doc.at(line_no),))
            i = k
            continue

        anchor = site_override
        if anchor is None:
            off = doc._line_starts[i]
            prev = [name for name, o in doc.label_order if o < off]
            # Prefer the nearest preceding label that NAMES an environment
            # over one that names an item inside it: "def:storewf#1" is a
            # readable line in a lock diff and "swf:nursery-cross#1" is not,
            # and both denote the same place.
            own = [n for n in prev if _safe_own(doc, n)]
            base = own[-1] if own else (prev[-1] if prev else "(file-head)")
            seq = anchor_seen.get(base, 0) + 1
            anchor_seen[base] = seq
            anchor = "%s#%d" % (base, seq)
        describes.append({"site": anchor, "line": line_no, "para_line": j + 1,
                          "labels": labels, "para": para})
        # Advance one line, not past the paragraph: a DESCRIBES and a COUNT
        # commonly sit in one annotation block above the same paragraph,
        # and skipping to the paragraph's end would silently swallow every
        # annotation beneath the first.
        i += 1
    dup = {}
    for d in describes:
        dup.setdefault(d["site"], []).append(d["line"])
    for site, ls in dup.items():
        if len(ls) > 1:
            errors.append("duplicate site key %r at lines %s -- give one an "
                          "explicit `site=NAME`" % (site, ls))
    return describes, counts, errors


# --------------------------------------------------------------- counts

B2_LINES = 3

NUMWORDS = {0: "zero", 1: "one", 2: "two", 3: "three", 4: "four", 5: "five",
            6: "six", 7: "seven", 8: "eight", 9: "nine", 10: "ten",
            11: "eleven", 12: "twelve", 13: "thirteen", 14: "fourteen",
            15: "fifteen", 16: "sixteen", 17: "seventeen", 18: "eighteen",
            19: "nineteen", 20: "twenty"}
WORDNUMS = dict((v, k) for k, v in NUMWORDS.items())
_NUMWORD_RE = re.compile(r"(?<![A-Za-z])(%s)(?![A-Za-z])"
                         % "|".join(NUMWORDS[i] for i in range(2, 21)), re.I)


def qualified_counts(block, noun):
    """Numbers that directly qualify `noun` in a block of text.

    Not "numbers anywhere in the block": a paragraph of this document
    routinely names half a dozen counts, and a check asking only that
    the right one appear SOMEWHERE passes on "with its seven items" the
    moment the same paragraph also says "six input components" -- which
    is what the commit this rule exists to catch actually said. So the
    number must stand within two words before the noun, or be
    hyphenated onto it ("the eleven-clause package").

    Comments are NOT stripped: a count stated in a section-header comment
    is one of the counts this document let go stale."""
    text = re.sub(r"\s+", " ", block.decode("utf-8", "replace"))
    n = re.escape(noun.rstrip("s"))
    num = r"(?:%s|\d{1,2})" % "|".join(NUMWORDS[i] for i in range(0, 21))
    found = []
    for m in re.finditer(r"(?<![A-Za-z0-9])(%s)-%ss?(?![A-Za-z])" % (num, n),
                         text, re.I):
        found.append(_num(m.group(1)))
    for m in re.finditer(r"(?<![A-Za-z0-9])(%s)(?:\s+\S+){0,2}\s+%ss?(?![A-Za-z])"
                         % (num, n), text, re.I):
        found.append(_num(m.group(1)))
    return sorted(set(found))


def _num(tok):
    tok = tok.lower()
    return WORDNUMS[tok] if tok in WORDNUMS else int(tok)


def _safe_own(doc, name):
    try:
        return doc.is_own_label(name)
    except CheckError:
        return False


def evaluate_count(doc, c):
    fn, arg = c["fn"], c["arg"]
    if fn == "items":
        found, lists = doc.top_level_items(arg)
        return len(found), "%d top-level item(s) across %d list(s): %s" % (
            len(found), lists, ", ".join(found))
    if fn == "labelled_items":
        found = doc.labelled_items(arg)
        return len(found), ", ".join(found)
    if fn == "refs":
        return doc.ref_count(arg), "\\ref-family citations in rendered text"
    if fn == "comment_refs":
        return doc.ref_count(arg, in_comments=True), "citations inside comments"
    if fn == "envs_matching":
        found = doc.envs_matching(arg)
        return len(found), ", ".join(found)
    raise CheckError("unknown COUNT function %r (line %d); known: items, "
                     "labelled_items, refs, comment_refs, envs_matching"
                     % (fn, c["line"]))


# ---------------------------------------------------------------- lock

LOCK_FORMAT = 1


def load_lock(path):
    if not os.path.exists(path):
        return {"format": LOCK_FORMAT, "describes": {}, "counts": {},
                "sweep": {}, "envs": {}}
    with open(path, encoding="utf-8") as f:
        d = json.load(f)
    if d.get("format") != LOCK_FORMAT:
        raise CheckError("%s: lock format %r, expected %d"
                         % (path, d.get("format"), LOCK_FORMAT))
    for k in ("describes", "counts", "sweep", "envs"):
        d.setdefault(k, {})
    return d


def save_lock(path, lock, doc_path):
    lock["format"] = LOCK_FORMAT
    lock["doc"] = os.path.basename(doc_path)
    lock["note"] = ("Digests are sha256 of the environment/paragraph with "
                    "comments stripped and whitespace collapsed, truncated "
                    "to 16 hex. No line numbers are stored: a line number "
                    "churns on every edit and would bury the real changes "
                    "in this file's diff.")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(lock, f, indent=2, sort_keys=True)
        f.write("\n")


# ------------------------------------------------------------- checks

def check_a(doc, lock):
    """Returns (failures, drifts, news, removed)."""
    describes, _, errors = read_annotations(doc)
    fails, drifts, news, removed = [], [], [], []
    seen = set()
    locked = lock["describes"]
    for d in describes:
        seen.add(d["site"])
        pd = describing_digest(d["para"])
        # Resolve every named label FIRST, so an annotation that names a
        # label the document does not have -- or one on a \section, which
        # has no body to digest -- is reported whether or not the site is
        # already in the lock. A new site must not be a way to smuggle an
        # unresolvable label past the check.
        resolved = {}
        for lab in d["labels"]:
            try:
                resolved[lab] = doc.env_digest(lab)
            except CheckError as e:
                errors.append("%s:%d: %s" % (*doc.at(d["line"]), e))
        entry = locked.get(d["site"])
        if entry is None:
            news.append((d, pd))
            continue
        para_moved = entry.get("paragraph") != pd
        for lab, ed in resolved.items():
            was = entry.get("described", {}).get(lab)
            if was is None:
                news.append((d, pd))
                continue
            if ed != was and not para_moved:
                fails.append((d, lab, was, ed))
            elif ed != was and para_moved:
                drifts.append((d, lab, "both moved"))
            elif ed == was and para_moved:
                drifts.append((d, lab, "describing paragraph moved only"))
    for site in locked:
        if site not in seen:
            removed.append(site)
    return describes, fails, drifts, news, removed, errors


def check_b(doc):
    """B1: the declared count must equal the computed one.

    B2: the block the annotation binds to must not state a DIFFERENT
    count in words. B1 alone would not have caught the defects this
    check exists for -- "StoreWF's fourteen clauses" went stale in a
    header while def:storewf itself was correct, so a computed-versus-
    declared check would have passed. B2 reads the prose numeral."""
    _, counts, errors = read_annotations(doc)
    rows = []
    for c in counts:
        try:
            got, detail = evaluate_count(doc, c)
        except CheckError as e:
            errors.append("%s:%d: %s" % (*doc.at(c["line"]), e))
            continue
        noun = c.get("stated")
        if not noun:
            rows.append((c, got, detail, got == c["want"], ("prose not checked", None)))
            continue
        # B2 reads a SENTENCE-SIZED window, not the whole block: a header
        # comment in this document runs sixty lines and names a dozen
        # counts of a dozen different things, and a check reading all of
        # them would fire on every one. The annotation goes directly above
        # the sentence that states the count; `in N lines` widens it.
        stated = qualified_counts(
            b"\n".join(c.get("block", b"").split(b"\n")[:c.get("scope", B2_LINES)]),
            noun)
        wrong = [x for x in stated if x != c["want"]]
        if wrong:
            prose = ("says %s %s, against %d"
                     % ("/".join(str(x) for x in wrong), noun, c["want"]), False)
        elif stated:
            prose = ("says %d %s too" % (c["want"], noun), True)
        else:
            prose = ("names no count of %s" % noun, None)
        rows.append((c, got, detail, got == c["want"], prose))
    return rows, errors


def check_c(doc, lock):
    uncited, comment_only, changed = [], [], []
    for name, off in doc.label_order:
        try:
            own = doc.is_own_label(name)
        except CheckError:
            continue                      # not a statement: nothing to cite
        if doc.ref_count(name):
            continue
        kind = "statement" if own else "item"
        if doc.comment_mentions(name) > 0:
            comment_only.append((name, doc.line_of(off), kind))
        else:
            uncited.append((name, doc.line_of(off), kind))
    prev = lock.get("envs", {})
    for name, off in doc.label_order:
        try:
            d = doc.env_digest(name)
        except CheckError:
            continue
        if name in prev and prev[name] != d:
            changed.append((name, doc.line_of(off), prev[name], d))
    return uncited, comment_only, changed


def check_d(doc, pairs, only=None):
    """Windows that name an object from A together with one from B.

    Two numbers come out, and they are not the same number. `windows`
    counts every firing window POSITION -- that is the figure Stage
    14L-K29-F recorded (62 before its repair, 64 after), and it is the
    one to compare against `expected_windows`, because it moves when
    any line inside a flagged passage moves. `runs` groups adjacent
    firing positions into one passage, and is the reading list a human
    actually works through."""
    results = []
    for pair in pairs.get("pairs", []):
        if only and pair["name"] != only:
            continue
        window = int(pair.get("window", 3))
        a_rx = [re.compile(p) for p in pair["a"]]
        b_rx = [re.compile(p) for p in pair["b"]]
        text_lines = [l.decode("utf-8", "replace") for l in doc.lines]
        n = len(text_lines)
        firing = []
        for i in range(n):
            chunk = "\n".join(text_lines[i:i + window])
            if any(r.search(chunk) for r in a_rx) and \
               any(r.search(chunk) for r in b_rx):
                firing.append(i)
        runs = []
        for i in firing:
            if runs and i == runs[-1][1] + 1:
                runs[-1][1] = i
            else:
                runs.append([i, i])
        out = []
        for a, b in runs:
            body = text_lines[a:min(b + window, n)]
            kind = "comment" if all(
                (not l.strip()) or l.lstrip().startswith("%") for l in body
            ) else "rendered"
            out.append((a + 1, min(b + window, n), kind, b - a + 1))
        results.append((pair, len(firing), out))
    return results


# ------------------------------------------------------------ reporting

def run(doc_path, lock_path, pairs_path, mode, sweep_only):
    doc = Doc(doc_path)
    lock = load_lock(lock_path)
    pairs = ({"pairs": []} if not os.path.exists(pairs_path)
             else json.load(open(pairs_path, encoding="utf-8")))

    describes, fails, drifts, news, removed, errs_a = check_a(doc, lock)
    rows, errs_b = check_b(doc)
    uncited, comment_only, changed = check_c(doc, lock)
    sweeps = check_d(doc, pairs, sweep_only)
    errors = errs_a + [e for e in errs_b if e not in errs_a]

    print("describes-check on %s" % os.path.basename(doc_path))
    print("  %d labelled statement environments, %d labels, %d annotations "
          "(%d DESCRIBES, %d COUNT)"
          % (len({(doc.env_span(n)["start"]) for n, _ in doc.label_order
                  if _is_stmt(doc, n)}),
             len(doc.labels), len(describes) + len(rows), len(describes), len(rows)))
    print()

    # ---- A
    print("CHECK A -- describes-digest")
    if not lock["describes"]:
        print("  lock is empty: every site is NEW; run --accept to seed it")
    for d, lab, was, now in fails:
        print("  FAIL %s (line %d): described %s moved %s -> %s while the "
              "describing paragraph did not" % (d["site"], d["para_line"],
                                                lab, was, now))
    for d, lab, why in drifts:
        print("  drift %s (line %d): %s -- %s" % (d["site"], d["para_line"], lab, why))
    for d, pd in news:
        print("  new   %s (line %d): %s" % (d["site"], d["para_line"],
                                            ", ".join(d["labels"])))
    for site in removed:
        print("  gone  %s: in the lock, no longer in the document" % site)
    print("  %d site(s), %d FAIL, %d drift, %d new, %d gone"
          % (len(describes), len(fails), len(drifts), len(news), len(removed)))
    print()

    # ---- B
    print("CHECK B -- declared counts")
    bad_b = 0
    for c, got, detail, ok, (why, prose_ok) in rows:
        if not ok:
            bad_b += 1
            print("  FAIL %-38s B1: declared %d, computed %d  (line %d)"
                  % (c["expr"], c["want"], got, c["line"]))
            print("       %s" % detail)
        elif prose_ok is False:
            bad_b += 1
            print("  FAIL %-38s B2: computed %d, but the block at line %d %s"
                  % (c["expr"], got, c["block_line"], why))
        elif prose_ok is None:
            print("  ok   %-38s = %-3d  (%s)" % (c["expr"], got, why))
        else:
            print("  ok   %-38s = %-3d  (block states it too)"
                  % (c["expr"], got))
    print("  %d declared count(s), %d FAIL" % (len(rows), bad_b))
    print()

    # ---- C
    print("CHECK C -- censuses")
    print("  labels with no \\ref citation in rendered text: %d" % len(uncited))
    for name, ln, kind in uncited:
        print("      %-44s line %-6d %s" % (name, ln, kind))
    print("  labels cited only from comments: %d" % len(comment_only))
    for name, ln, kind in comment_only:
        print("      %-44s line %-6d %s" % (name, ln, kind))
    print("  environments whose digest moved since the last accepted lock: %d"
          % len(changed))
    for name, ln, a, b in changed:
        print("      %-44s line %-6d %s -> %s" % (name, ln, a, b))
    print()

    # ---- D
    print("CHECK D -- object-keyed proximity sweep")
    print("  THIS CHECK DOES NOT DECIDE CORRECTNESS. It produces a reading")
    print("  list. A clean run is not a proof of anything; it only means no")
    print("  window paired the declared objects. It never fails a build.")
    for pair, nwin, runs in sweeps:
        exp = pair.get("expected_windows")
        rendered = sum(1 for _, _, k, _ in runs if k == "rendered")
        drift = "" if exp is None else (
            "  (expected %d: %s)" % (exp, "no drift" if exp == nwin
                                     else "DRIFT %+d" % (nwin - exp)))
        print("  pair %-22s %d window(s)%s" % (pair["name"], nwin, drift))
        print("       %d passage(s) to read: %d rendered, %d comment"
              % (len(runs), rendered, len(runs) - rendered))
        if pair.get("note"):
            print("       %s" % pair["note"])
        for a, b, k, w in runs:
            print("       lines %5d-%-5d  %-8s (%d window%s)"
                  % (a, b, k, w, "" if w == 1 else "s"))
    print()

    if errors:
        print("ANNOTATION ERRORS (%d) -- these are refusals, not guesses:" % len(errors))
        for e in errors:
            print("  %s" % e)
        print()

    return doc, lock, describes, rows, fails, bad_b, errors


def _is_stmt(doc, name):
    try:
        doc.env_span(name)
        return True
    except CheckError:
        return False


def do_accept(doc, lock, describes, rows, lock_path, sweeps_pairs, write=True):
    """Rewrite the lock, printing every change. Never silent.  With
    write=False (--accept --dry-run) print the same changes and leave the
    lock file untouched."""
    changes = 0
    newd = {}
    for d in describes:
        pd = describing_digest(d["para"])
        described = {}
        for lab in d["labels"]:
            try:
                described[lab] = doc.env_digest(lab)
            except CheckError as e:
                print("  refused: %s" % e)
                return None
        old = lock["describes"].get(d["site"])
        if old is None:
            print("  + site %s: %s" % (d["site"], ", ".join(d["labels"])))
            changes += 1
        else:
            if old.get("paragraph") != pd:
                print("  ~ site %s: describing paragraph %s -> %s"
                      % (d["site"], old.get("paragraph"), pd))
                changes += 1
            for lab, dg in described.items():
                was = old.get("described", {}).get(lab)
                if was != dg:
                    print("  ~ site %s: %s %s -> %s" % (d["site"], lab, was, dg))
                    changes += 1
            for lab in old.get("described", {}):
                if lab not in described:
                    print("  - site %s: no longer describes %s" % (d["site"], lab))
                    changes += 1
        newd[d["site"]] = {"paragraph": pd, "described": described}
    for site in lock["describes"]:
        if site not in newd:
            print("  - site %s removed" % site)
            changes += 1
    newc = {}
    for c, got, _detail, ok, _prose in rows:
        newc[c["expr"]] = got
        if lock["counts"].get(c["expr"]) != got:
            print("  ~ count %s: %s -> %d"
                  % (c["expr"], lock["counts"].get(c["expr"]), got))
            changes += 1
    newe = {}
    for name, _off in doc.label_order:
        try:
            newe[name] = doc.env_digest(name)
        except CheckError:
            continue
    for name, dg in sorted(newe.items()):
        was = lock["envs"].get(name)
        if was is None:
            changes += 1
        elif was != dg:
            print("  ~ env %s: %s -> %s" % (name, was, dg))
            changes += 1
    gone = [n for n in lock["envs"] if n not in newe]
    for n in gone:
        print("  - env %s no longer present" % n)
        changes += 1
    news = [n for n in newe if n not in lock["envs"]]
    if news:
        print("  + %d environment digest(s) recorded for the first time" % len(news))
    newsweep = {}
    for pair, nwin, runs in sweeps_pairs:
        newsweep[pair["name"]] = {"windows": nwin, "passages": len(runs)}
        was = lock["sweep"].get(pair["name"], {}).get("windows")
        if was != nwin:
            print("  ~ sweep %s: %s -> %d windows" % (pair["name"], was, nwin))
            changes += 1
    if not write:
        print("  dry run: %d change(s) would be written to %s; lock not modified"
              % (changes, os.path.basename(lock_path)))
        return changes
    lock["describes"], lock["counts"] = newd, newc
    lock["envs"], lock["sweep"] = newe, newsweep
    save_lock(lock_path, lock, doc.path)
    print("  accepted: %d change(s) written to %s"
          % (changes, os.path.basename(lock_path)))
    return changes


# ------------------------------------------------------------ self-test

FIXTURE = rb"""\documentclass{article}\begin{document}
\begin{definition}[Package]
\label{def:pkg}
\begin{enumerate}
\item\label{p:one} first
\item\label{p:two} second, with sub-items
  \begin{enumerate}
  \item\label{p:two-a} a
  \item\label{p:two-b} b
  \end{enumerate}
\item\label{p:three} third
\end{enumerate}
\end{definition}

\begin{lemma}[Target]
\label{lem:target}
The subject is $D_{\mathrm{step}}$ and the root is $D_{\mathrm{root}}$.
\end{lemma}

% DESCRIBES: def:pkg
The package of Definition~\ref{def:pkg} has three clauses.

% COUNT: items(def:pkg) = 3 stated as clauses
% COUNT: labelled_items(def:pkg) = 5
% COUNT: refs(def:pkg) = 1
Three clauses, as counted above.

\begin{lemma}[Uncited]
\label{lem:lonely}
Nobody reads this.
\end{lemma}
% lem-lonely is discussed only here, in a comment.
\end{document}
"""


def self_test():
    import tempfile
    ok = True

    def say(name, cond, extra=""):
        nonlocal ok
        if not cond:
            ok = False
        print("  %s %-46s %s" % ("ok  " if cond else "FAIL", name, extra))

    tmp = tempfile.mkdtemp()
    docp = os.path.join(tmp, "fixture.tex")
    lockp = os.path.join(tmp, "fixture.lock.json")
    pairsp = os.path.join(tmp, "pairs.json")
    with open(docp, "wb") as f:
        f.write(FIXTURE)
    with open(pairsp, "w") as f:
        json.dump({"pairs": [{"name": "step-root", "window": 3,
                              "a": [r"D_\{\\mathrm\{step\}\}"],
                              "b": [r"D_\{\\mathrm\{root\}\}"],
                              "expected_windows": 1}]}, f)

    doc = Doc(docp)
    say("parses the fixture", len(doc.labels) == 8, "%d labels" % len(doc.labels))
    say("depth-aware items(def:pkg) = 3", doc.top_level_items("def:pkg")[0]
        == ["p:one", "p:two", "p:three"])
    say("labelled_items(def:pkg) = 5", len(doc.labelled_items("def:pkg")) == 5)
    say("refs(def:pkg) = 1", doc.ref_count("def:pkg") == 1)
    say("uncited census finds lem:lonely",
        [n for n, _, _ in check_c(doc, load_lock(lockp))[1]] == ["lem:lonely"])

    d, c, e = read_annotations(doc)
    say("one DESCRIBES site, three COUNTs, no errors",
        len(d) == 1 and len(c) == 3 and not e, "%s" % (e or ""))
    say("site key anchors on the nearest preceding label",
        d[0]["site"] == "lem:target#1", d[0]["site"])
    say("two annotations in one block are both read",
        len(read_annotations(doc)[1]) == 3)

    lock = load_lock(lockp)
    _, fails, _, news, _, _ = check_a(doc, lock)
    say("empty lock reports NEW, not FAIL", not fails and len(news) == 1)

    sweeps = check_d(doc, json.load(open(pairsp)))
    say("sweep pair fires on the fixture", sweeps[0][1] >= 1,
        "%d window(s), %d passage(s)" % (sweeps[0][1], len(sweeps[0][2])))

    rows, _ = check_b(doc)
    say("all three declared counts hold", all(r[3] for r in rows))
    say("B2 reads a number-word qualifying the noun",
        qualified_counts(b"has three clauses", "clauses") == [3])
    say("B2 reads a digit too",
        qualified_counts(b"has 3 clauses", "clauses") == [3])
    say("B2 reads a hyphenated qualifier",
        qualified_counts(b"the eleven-clause package", "clauses") == [11])
    say("B2 reads across a line wrap",
        qualified_counts(b"against the eleven-clause\n% def:reduct-package",
                         "clause") == [11])
    say("B2 ignores a count of a DIFFERENT noun",
        qualified_counts(b"with its seven items and six input components",
                         "items") == [7])

    # B2: prose stating a different count must FAIL even though B1 passes
    with open(docp, "wb") as f:
        f.write(FIXTURE.replace(b"Three clauses, as counted above.",
                                b"Four clauses, as counted above."))
    rows_b2, _ = check_b(Doc(docp))
    b1_all_ok = all(r[3] for r in rows_b2)
    b2_fails = [r for r in rows_b2 if r[4][1] is False]
    say("B2 catches prose stating another count while B1 passes",
        b1_all_ok and len(b2_fails) == 1 and b2_fails[0][0]["fn"] == "items",
        "B1 ok=%s, B2 fails=%d" % (b1_all_ok, len(b2_fails)))
    with open(docp, "wb") as f:
        f.write(FIXTURE)
    doc = Doc(docp)
    rows, _ = check_b(doc)

    # accept, then mutate the DESCRIBED environment only: must FAIL
    do_accept(doc, lock, d, rows, lockp, sweeps)
    body = FIXTURE.replace(b"\\item\\label{p:three} third",
                           b"\\item\\label{p:three} third, renamed")
    with open(docp, "wb") as f:
        f.write(body)
    doc2 = Doc(docp)
    lock2 = load_lock(lockp)
    _, fails2, _, _, _, _ = check_a(doc2, lock2)
    say("described-only change FAILS", len(fails2) == 1,
        "%d failure(s)" % len(fails2))

    # mutate BOTH: must not FAIL
    body2 = body.replace(b"has three clauses.", b"has three clauses, renamed.")
    with open(docp, "wb") as f:
        f.write(body2)
    doc3 = Doc(docp)
    _, fails3, drifts3, _, _, _ = check_a(doc3, load_lock(lockp))
    say("both-moved is drift, not FAIL", not fails3 and len(drifts3) == 1)

    # mutate the DESCRIBING paragraph only: must not FAIL
    body3 = FIXTURE.replace(b"has three clauses.", b"has three clauses, restated.")
    with open(docp, "wb") as f:
        f.write(body3)
    doc4 = Doc(docp)
    _, fails4, drifts4, _, _, _ = check_a(doc4, load_lock(lockp))
    say("describing-only change is drift, not FAIL",
        not fails4 and len(drifts4) == 1)

    # a COMMENT-block describing site: accepted, it must read clean, and an
    # edit to the comment must drift (check and accept digest it alike)
    cbody = FIXTURE.replace(b"\\end{document}",
                            b"% DESCRIBES site=cmt: lem:target\n"
                            b"% lem:target is described here, in a comment.\n"
                            b"\n\\end{document}")
    with open(docp, "wb") as f:
        f.write(cbody)
    cdoc = Doc(docp)
    clockp = os.path.join(tmp, "comment.lock.json")
    cd, _, _ = read_annotations(cdoc)
    crows, _ = check_b(cdoc)
    do_accept(cdoc, load_lock(clockp), cd, crows, clockp,
              check_d(cdoc, json.load(open(pairsp))))
    _, cf, cdr, _, _, _ = check_a(cdoc, load_lock(clockp))
    say("an accepted comment-block site reads clean", not cf and not cdr,
        "%d drift(s)" % len(cdr))
    with open(docp, "wb") as f:
        f.write(cbody.replace(b"described here, in a comment",
                              b"described here, in a changed comment"))
    _, cf2, cdr2, _, _, _ = check_a(Doc(docp), load_lock(clockp))
    say("an edited comment-block site drifts", not cf2 and len(cdr2) == 1)

    # a renamed metavariable inside a described environment must be seen
    body4 = FIXTURE.replace(b"The subject is $D_{\\mathrm{step}}$",
                            b"The subject is $D_{\\mathrm{inert}}$")
    with open(docp, "wb") as f:
        f.write(body4)
    doc5 = Doc(docp)
    say("a renamed metavariable changes the digest",
        doc5.env_digest("lem:target") != doc.env_digest("lem:target"))

    # whitespace-only reflow must NOT change the digest
    body5 = FIXTURE.replace(b"The subject is $D_{\\mathrm{step}}$ and the root",
                            b"The subject is\n$D_{\\mathrm{step}}$   and the root")
    with open(docp, "wb") as f:
        f.write(body5)
    doc6 = Doc(docp)
    say("whitespace reflow does not change the digest",
        doc6.env_digest("lem:target") == doc.env_digest("lem:target"))

    # a comment added inside a described environment must NOT change it
    body6 = FIXTURE.replace(b"\\label{lem:target}",
                            b"\\label{lem:target}\n% a note about this lemma")
    with open(docp, "wb") as f:
        f.write(body6)
    doc7 = Doc(docp)
    say("an added comment does not change the digest",
        doc7.env_digest("lem:target") == doc.env_digest("lem:target"))

    # a DESCRIBES with no paragraph is an error, not a silent pass
    body7 = FIXTURE.replace(b"% DESCRIBES: def:pkg\nThe package",
                            b"% DESCRIBES: def:pkg\n\nThe package")
    with open(docp, "wb") as f:
        f.write(body7)
    _, _, e2 = read_annotations(Doc(docp))
    say("DESCRIBES over a blank line still binds the next paragraph", not e2,
        "%s" % (e2 or ""))
    body8 = FIXTURE.replace(b"% DESCRIBES: def:pkg", b"% DESCRIBES: def:absent")
    with open(docp, "wb") as f:
        f.write(body8)
    docx = Doc(docp)
    _, _, _, _, _, errx = check_a(docx, load_lock(lockp))
    say("DESCRIBES naming an absent label is an error", len(errx) == 1)

    # a label on a section has no body: refuse rather than attribute
    body9 = FIXTURE.replace(b"% DESCRIBES: def:pkg",
                            b"\\section{S}\\label{sec:s}\n% DESCRIBES: sec:s")
    with open(docp, "wb") as f:
        f.write(body9)
    docy = Doc(docp)
    _, _, _, _, _, erry = check_a(docy, load_lock(lockp))
    say("DESCRIBES on a non-statement label is refused", len(erry) == 1,
        erry[0].split(": ", 1)[-1][:44] if erry else "")

    # a duplicate label is refused at parse time
    with open(docp, "wb") as f:
        f.write(FIXTURE.replace(b"\\label{lem:lonely}", b"\\label{lem:target}"))
    try:
        Doc(docp)
        say("duplicate label is refused", False)
    except CheckError:
        say("duplicate label is refused", True)

    # a malformed COUNT is an error
    with open(docp, "wb") as f:
        f.write(FIXTURE.replace(b"% COUNT: items(def:pkg) = 3 stated as clauses",
                                b"% COUNT: items def:pkg 3"))
    _, _, e3 = read_annotations(Doc(docp))
    say("a malformed COUNT is an error", len(e3) == 1)

    # an unknown COUNT function is an error
    with open(docp, "wb") as f:
        f.write(FIXTURE.replace(b"% COUNT: items(def:pkg) = 3 stated as clauses",
                                b"% COUNT: clauses(def:pkg) = 3 stated as clauses"))
    _, e4 = check_b(Doc(docp))
    say("an unknown COUNT function is an error", len(e4) == 1)
    return ok


# ----------------------------------------------------------------- main

def parse_args(argv):
    """Parse argv (without the program name) strictly.  Exits 2 on any
    usage error, before the caller reads or writes a file."""
    ap = argparse.ArgumentParser(
        prog="describes-check.py", allow_abbrev=False,
        description="Descriptive-surface check: Check A (describes-digest), "
                    "Check B (declared counts), Check C (censuses) and "
                    "Check D (proximity sweep, report-only).",
        epilog="--report and --enforce never write.  --accept rewrites the "
               "lock and prints every change; add --dry-run to print the "
               "changes without writing.")
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--report", dest="mode", action="store_const",
                       const="report",
                       help="run every check and exit 0 (the default)")
    modes.add_argument("--enforce", dest="mode", action="store_const",
                       const="enforce",
                       help="exit 1 on a Check A or Check B failure or an "
                            "annotation error")
    modes.add_argument("--accept", dest="mode", action="store_const",
                       const="accept",
                       help="rewrite the lock, printing every change; refused "
                            "while annotation errors stand")
    modes.add_argument("--self-test", dest="mode", action="store_const",
                       const="self-test",
                       help="run the built-in self-test on temporary fixtures "
                            "(takes no other option)")
    ap.add_argument("--dry-run", action="store_true",
                    help="with --accept only: print the changes, do not "
                         "write the lock")
    ap.add_argument("--doc", metavar="F", default=None,
                    help="the document (default: socal-design.tex)")
    ap.add_argument("--lock", metavar="F", default=None,
                    help="the lock (default: descriptive-surface.lock.json)")
    ap.add_argument("--pairs", metavar="F", default=None,
                    help="Check D's pairs (default: tools/sweep-pairs.json)")
    ap.add_argument("--sweep-only", metavar="NAME", default=None,
                    help="run only the named Check D pair")
    a = ap.parse_args(argv)
    if a.mode is None:
        a.mode = "report"
    if a.dry_run and a.mode != "accept":
        ap.error("--dry-run applies only to --accept "
                 "(--report and --enforce never write)")
    if a.mode == "self-test" and any(
            v is not None for v in (a.doc, a.lock, a.pairs, a.sweep_only)):
        ap.error("--self-test takes no other option")
    return a


def main(argv):
    a = parse_args(argv)
    if a.mode == "self-test":
        print("describes-check self-test:")
        sys.exit(0 if self_test() else 1)

    doc_path = a.doc or DEFAULT_DOC
    lock_path = a.lock or DEFAULT_LOCK
    pairs_path = a.pairs or DEFAULT_PAIRS
    sweep_only = a.sweep_only
    mode = a.mode

    try:
        doc, lock, describes, rows, fails, bad_b, errors = run(
            doc_path, lock_path, pairs_path, mode, sweep_only)
    except (CheckError, EX.ExtractError) as e:
        sys.exit("describes-check: %s" % e)

    if mode == "accept":
        if errors:
            sys.exit("describes-check --accept: refusing to write a lock while "
                     "%d annotation error(s) stand" % len(errors))
        print("%s %s:" % ("DRY RUN, not writing" if a.dry_run else "ACCEPTING into",
                          os.path.basename(lock_path)))
        pairs = ({"pairs": []} if not os.path.exists(pairs_path)
                 else json.load(open(pairs_path, encoding="utf-8")))
        n = do_accept(doc, lock, describes, rows, lock_path,
                      check_d(doc, pairs, sweep_only), write=not a.dry_run)
        sys.exit(0 if n is not None else 1)

    total = len(fails) + bad_b + len(errors)
    print("describes-check [%s]: %d Check-A failure(s), %d Check-B failure(s), "
          "%d annotation error(s)" % (mode, len(fails), bad_b, len(errors)))
    if mode == "enforce" and total:
        sys.exit(1)
    sys.exit(0)


if __name__ == "__main__":
    main(sys.argv[1:])
