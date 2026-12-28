/-
Raw-term examples for binding and reduction: terms that are not well formed
(they rebind a name in its own scope, or repeat a name in one binding group),
at which the dynamic rules are read as stated.

1. Lexical opening. The four `letloc` rules, D-LetRegion and D-Case open the
   scope of the binder they consume: a binder of the same name inside that
   scope keeps its name and its own scope (`shadowA_reduct`, `shadowR_reduct`,
   `caseRebind_reduct`), where the textual renaming would rewrite them
   (`shadowA_textual_differs`, `shadowR_textual_differs`).
2. Definedness. D-App does not fire at a declaration with a repeated parameter
   (`no_app_dupParam`), at a scheme with a repeated quantified atom
   (`no_app_dupQuant`), or at a body containing a clause with a repeated binder
   (`no_app_badBody`); D-Case does not fire at a selected clause with a repeated
   variable (`no_case_dupVar`), a repeated annotation atom (`no_case_dupAtom`),
   or a branch containing a clause with a repeated binder
   (`no_case_badBranch`); D-Let-Val does not fire at a continuation containing
   such a clause (`no_letVal_badBody`). For D-Case and D-Let-Val both halves of
   the rule are refuted: the plain contraction (`BStep`) and the clash
   contraction (`FStep`, the `_clash` theorems). At the step relation, a
   `case` whose selected clause repeats a variable or an annotation atom, or
   whose branch contains such a clause, does not step by either D-Ctx lifting
   (`no_step_dupVar`, `no_step_dupAtom`, `no_step_badBranch`).
3. Capture-avoiding value substitution at D-Let-Val, one redex per namespace
   (variable `capV`, atom `capA`, region `capR`): the plain contraction does
   not apply (`cap*_no_plain`), and the clash contraction renames the binder
   to a fresh name, so the value is not captured (`cap*_steps`, each through
   `Step.ctxFresh`). The contractum of `capV`'s clash step is a result of
   def:value-subst (`capV_isResult`), while the naive replacement is not a
   capture-avoiding instance (`capV_naive_not_instance`). Renaming two binders
   that bore different names to one fresh name gives an instance whose renamed
   binders are fresh, yet not a result (`mergedYZ_not_result`); the clash step
   renames them apart (`apartYZ_isResult`). Without a clash the result is the
   plain replacement exactly: an α-variant that is an instance is not a result
   (`renamedV_not_result`).
4. D-Case at a clause whose branch rebinds the scrutinee's region
   (`caseRegion_no_plain`, `caseRegion_steps`, through `Step.ctxFresh`): the
   field location is not captured.
5. A store writing one address twice: def:storeview leaves `S(ρ)(i)` undefined
   there, so D-Case does not apply, though the cell holds both constructors
   (`doubleWrite_holds_both`): no step by either D-Ctx lifting
   (`no_step_doubleWrite`).
6. Binding-sensitive α-equivalence, one example per namespace: renaming a
   binder to the name of a free occurrence in its scope is not an
   α-equivalence (`alpha_capture_var`, `alpha_capture_atom`,
   `alpha_capture_region`); renaming it to a fresh name is
   (`alpha_rename_var`).

The data declaration, names and the store of part 1's D-Case step are those of
the adequacy witness (`SoCal.Witness`: `data Nat = Z | S Nat`).

Ordinary well-formed runs through the same rules are in Examples/Legal and
Examples/Region: D-LetLoc (L05, L06, L07), D-LetRegion (L08, L17, L18–L26),
D-Case (L03, L09, L14), D-App (L04, L09, L10, L16) and D-Let-Val (every run;
L13 for a shadowed variable).
-/
import SoCal.Adequacy.Witness
import SoCal.Results.StepInversion
import SoCal.Results.NoClash
import SoCal.Results.CaInstStep

namespace SoCal.Examples.RawBinding

open SoCal SoCal.Witness

/-! ### 1. Lexical opening -/

/-- The region typing environment `{R ↦ Nat}`. -/
def Θ0 : Theta := fun R => if R = rR then some tNat else none

/-- The empty location map. -/
def M0e : MEnv := fun _ => none

def aF : Atom := ⟨7⟩

/-- `letloc L1^R = start R in ⟨L1^R⟩`. -/
def innerA : Expr := .letloc (Loc.root aL1 rR) (.start rR tNat) (.val (.locval (Loc.root aL1 rR)))

/-- `letloc L1^R = start R in (letloc L1^R = start R in ⟨L1^R⟩)`: the inner
`letloc` rebinds `L1` in the scope of the outer one. -/
def shadowA : Expr := .letloc (Loc.root aL1 rR) (.start rR tNat) innerA

/-- Every D-LetLoc-Start contraction of the outer `letloc` leaves the inner
term unchanged: the inner binder and the occurrence it binds keep `L1`,
whatever fresh atom is picked. -/
theorem shadowA_reduct {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {r' : Expr}
    (B : BStep decls FD whole Θ S M (.letloc (Loc.root aL1 rR) (.start rR tNat) innerA) Θ' S' M' r') :
    r' = innerA := by
  obtain ⟨Lf, -, rfl⟩ := B.letLocStart_inv
  rfl

/-- The step exists: with the fresh atom `F`, the configuration steps to the
inner term, recording `F^R` in the location map. -/
theorem shadowA_steps : Nonempty (Step decls [] Θ0 [] M0e shadowA Θ0 []
    (Function.update M0e (Loc.root aF rR) (some c0)) innerA) :=
  ⟨Step.ctx .hole Θ0 [] M0e shadowA _ _ _ innerA
    (BStep.letLocStart Θ0 [] M0e aL1 rR tNat innerA aF c0 (by simp [Θ0]) hzero
      ⟨by simp [MEnv.atoms, M0e], by decide, by simp [funsAtoms]⟩ rfl)⟩

/-- The atom renaming of def:atom-renaming rewrites the inner binder: it is
not the contractum. -/
theorem shadowA_textual_differs : AtomRen.expr aL1 aF innerA ≠ innerA := fun h =>
  absurd (congrArg Expr.atoms h) (by decide)

def rQ : Region := ⟨5⟩
def rG : Region := ⟨6⟩

/-- `letregion Q : Nat in ⟨L^Q⟩`. -/
def innerR : Expr := .letregion rQ tNat (.val (.locval (Loc.root aL rQ)))

/-- `letregion Q : Nat in (letregion Q : Nat in ⟨L^Q⟩)`. -/
def shadowR : Expr := .letregion rQ tNat innerR

/-- Every D-LetRegion contraction of the outer `letregion` leaves the inner
term unchanged. -/
theorem shadowR_reduct {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {r' : Expr}
    (B : BStep decls FD whole Θ S M (.letregion rQ tNat innerR) Θ' S' M' r') : r' = innerR := by
  obtain ⟨Rf, -, rfl⟩ := B.letRegion_inv
  rfl

/-- The step exists, with the fresh region `G`. -/
theorem shadowR_steps : Nonempty (Step decls [] Θ0 [] M0e shadowR
    (Function.update Θ0 rG (some tNat)) [] M0e innerR) :=
  ⟨Step.ctx .hole Θ0 [] M0e shadowR _ _ _ innerR
    (BStep.letRegion Θ0 [] M0e rQ tNat innerR rG
      ⟨by simp [Store.regions], by simp [MEnv.regions, M0e], by decide, by simp [funsRegions],
        by simp [Θ0, rG, rR]⟩ rfl)⟩

/-- The region renaming of def:region-renaming rewrites the inner binder and
its body. -/
theorem shadowR_textual_differs : RegRen.expr rQ rG innerR ≠ innerR := fun h =>
  absurd (congrArg Expr.regions h) (by decide)

def vq : Var := ⟨9⟩
def aB : Atom := ⟨8⟩

/-- The branch `letloc B^R = advanceTags B^R for S in Z B^R [q]`: it rebinds the
clause's annotation atom `B`. The `advanceTags` argument stands outside the
inner binder's scope and refers to the clause's `B`. -/
def branch : Expr :=
  .letloc ⟨aB, ρ0⟩ (.advTags ⟨aB, ρ0⟩ kS) (.datacon kZ ⟨aB, ρ0⟩ [.var vq])

/-- The one clause `S (q : Nat@B^R) → branch`. -/
def patsRb : List Pat := [.mk kS [(vq, ⟨tNat, ⟨aB, ρ0⟩⟩)] branch]

/-- The D-Case contractum at the fresh atom `Lf`: the free occurrence of `B`
(the `advanceTags` argument) is opened to `Lf`; the inner binder `B` and the
destination it binds keep `B`; `q` is replaced by the field location
`⟨Lf^R⟩`, which the inner binder does not capture. -/
def rebound (Lf : Atom) : Expr :=
  .letloc ⟨aB, ρ0⟩ (.advTags ⟨Lf, ρ0⟩ kS) (.datacon kZ ⟨aB, ρ0⟩ [.locval ⟨Lf, ρ0⟩])

/-- Every plain D-Case contraction of `case ⟨L^R⟩ of S (q : Nat@B^R) → branch`
has the contractum `rebound Lf` for its fresh atom `Lf`. (The clash half does
not apply when the fresh atoms are read against the redex:
`caseRebind_step_reduct`.) -/
theorem caseRebind_reduct {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {r' : Expr}
    (B : BStep decls FD whole Θ S M (.case (.locval (Loc.root aL rR)) patsRb) Θ' S' M' r') :
    ∃ Lf, r' = rebound Lf := by
  obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, hn, hLfs, -, -, hpos, -, -, -, -, rfl⟩ := B.case_guards
  match κ, hpat with
  | 0, hpat =>
    simp only [patsRb, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
    obtain ⟨rfl, rfl, rfl⟩ := hpat
    have hn1 : n = 1 := by simpa using hn.symm
    subst hn1
    match Lfs, hLfs with
    | [Lf], _ =>
      have hp := hpos 0 (by simp)
      simp only [List.getElem_cons_zero] at hp
      refine ⟨Lf, ?_⟩
      simp only [List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, ← hp]
      rfl
  | κ + 1, hpat => simp [patsRb] at hpat

/-- Every step of the `case` (D-Ctx at the empty context, the fresh atoms read
against the redex) has the contractum `rebound Lf`: the plain contraction gives
it, and the clash contraction does not apply, since the fresh atom is not the
branch's binder `B` and the branch binds no region. -/
theorem caseRebind_step_reduct {FD : List FunDecl} {Θ Θ' : Theta} {S S' : Store} {M M' : MEnv}
    {e' : Expr}
    (st : Step decls FD Θ S M (.case (.locval (Loc.root aL rR)) patsRb) Θ' S' M' e') :
    ∃ Lf, e' = rebound Lf := by
  generalize he : Expr.case (.locval (Loc.root aL rR)) patsRb = e at st
  cases st with
  | ctx E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact caseRebind_reduct B
  | ctxFresh E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exfalso
    obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, hn, hLfs, hfresh, -, -, -, hclash⟩ := B.case_guards
    match κ, hpat with
    | 0, hpat =>
      simp only [patsRb, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
      obtain ⟨rfl, rfl, rfl⟩ := hpat
      rw [Clash.openAtoms_iff] at hclash
      rcases hclash with ⟨v, hv, x, hx, -⟩ | ⟨v, hv, l, hl, hb⟩ | ⟨v, hv, l, hl, hb⟩ <;>
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      · simp [Val.vars] at hx
      · simp only [Val.locs, List.mem_singleton] at hl; subst hl
        have hkL : Lfs.getD k ⟨0⟩ ∈ Lfs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
            have := List.mem_range.1 hk; omega)]
          exact List.getElem_mem _
        have hB : Lfs.getD k ⟨0⟩ = aB := by simpa [branch, Expr.atomBinders] using hb
        exact (hfresh _ hkL).2.1 (hB ▸ (by decide))
      · simp [branch, Expr.regionBinders] at hb
    | κ + 1, hpat => simp [patsRb] at hpat

/-- The step exists, at the store and location map of the adequacy witness's
D-Case step (`S` read at `R.ε[0]`, its field `Z` at `R.ε[1]`), with the fresh
atom `F2`. -/
theorem caseRebind_steps : Nonempty (Step decls [] (programTheta P1 b1) S3b M1b
    (.case (.locval (Loc.root aL rR)) patsRb) (programTheta P1 b1) S3b
    (Function.update M1b ⟨aF2, ρ0⟩ (some (.mk 1 fun _ => none))) (rebound aF2)) := by
  refine ⟨Step.ctx .hole _ _ _ (.case (.locval (Loc.root aL rR)) patsRb) _ _ _ (rebound aF2)
    (BStep.case (hwo := by decide) (hpos := by case_pos) (programTheta P1 b1) S3b M1b (Loc.root aL rR) patsRb 0
      (fun _ => none) kS tNat [tNat] 0 [(vq, ⟨tNat, ⟨aB, ρ0⟩⟩)] branch 0 1
      (fun _ => .mk 0 fun _ => none) (fun j => j.elim0) (fun j => j.elim0)
      (fun k => .mk (k.1 + 1) fun _ => none) [aF2]
      ⟨[], [], tNat, tNat, c0, by simp [M1b, M0, Loc.root, ρ0, aL, aF1], rfl, hΘ, .nil _, .nil _,
        rfl⟩
      ⟨1, rfl⟩ inC_S rfl ?huniq rfl
      (fun h hh _ => by simp at hh; subst hh; rfl)
      nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
      (fun k => match k with | ⟨0, _⟩ => vwfZ S3b ⟨0, rfl⟩)
      rfl (List.nodup_singleton _)
      (fun a ha => by
        simp at ha; subst ha
        exact ⟨notin_M1b_atoms (by decide) (by decide), by decide, by simp [funsAtoms]⟩)
      (by decide) (by decide) (by decide) (by decide) rfl)⟩
  case huniq =>
    intro κ' bs' e' h
    rcases κ' with _ | κ'
    · rfl
    · simp [patsRb] at h

/-! ### 2. Definedness -/

def vf : Var := ⟨20⟩
def vp : Var := ⟨21⟩
def vr : Var := ⟨22⟩

/-- A scheme `∀ L^R. Nat@L^R`-shaped placeholder; the examples below refute a
contraction before the scheme's shape is read. -/
def sch (quant : List (Atom × Region)) : Scheme := ⟨quant, [], ⟨tNat, Loc.root aL rR⟩⟩

/-- A clause with a repeated variable. -/
def patDupVar : Pat :=
  .mk kS [(vp, ⟨tNat, ⟨aL1, ρ0⟩⟩), (vp, ⟨tNat, ⟨aL2, ρ0⟩⟩)] (.val (.var vp))

/-- A clause with a repeated annotation atom. -/
def patDupAtom : Pat :=
  .mk kS [(vp, ⟨tNat, ⟨aL1, ρ0⟩⟩), (vr, ⟨tNat, ⟨aL1, ρ0⟩⟩)] (.val (.var vp))

/-- A term with a repeated-variable clause nested under a `let`. -/
def badBody : Expr :=
  .letE vr ⟨tNat, Loc.root aL rR⟩ (.case (.var vp) [patDupVar]) (.val (.var vr))

/-- `f x x = x`: a repeated parameter. -/
def fdDupParam : FunDecl := ⟨vf, sch [(aL, rR)], [vp, vp], .val (.var vp)⟩

/-- A scheme quantifying the atom `L` twice. -/
def fdDupQuant : FunDecl := ⟨vf, sch [(aL, rR), (aL, rQ)], [vp], .val (.var vp)⟩

/-- A declaration whose body contains a clause with a repeated variable. -/
def fdBadBody : FunDecl := ⟨vf, sch [(aL, rR)], [vp], badBody⟩

/-- The declaration D-App looks up in a one-declaration program is that
declaration. -/
theorem lookup_single {fd : FunDecl} {f : Var} {ts : Scheme} {xs : List Var} {e : Expr}
    (h : FunctionLookup [fd] f ts xs e) : ts = fd.scheme ∧ xs = fd.params ∧ e = fd.body := by
  obtain ⟨fd', hfd', -, rfl, rfl, rfl, -⟩ := h
  rw [List.mem_singleton.1 hfd']
  exact ⟨rfl, rfl, rfl⟩

/-- No D-App contraction at a declaration with a repeated parameter. -/
theorem no_app_dupParam {whole : Expr} {Θ Θ' : Theta} {S S' : Store} {M M' : MEnv}
    {locs : List Loc} {vs : List Val} {r' : Expr} :
    IsEmpty (BStep decls [fdDupParam] whole Θ S M (.app vf locs vs) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨ts, xs, e, hfun, hxnd, -, -⟩ := B.app_guards
  obtain ⟨-, rfl, -⟩ := lookup_single hfun
  exact absurd hxnd (by decide)⟩

/-- No D-App contraction at a scheme with a repeated quantified atom. -/
theorem no_app_dupQuant {whole : Expr} {Θ Θ' : Theta} {S S' : Store} {M M' : MEnv}
    {locs : List Loc} {vs : List Val} {r' : Expr} :
    IsEmpty (BStep decls [fdDupQuant] whole Θ S M (.app vf locs vs) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨ts, xs, e, hfun, -, hqnd, -⟩ := B.app_guards
  obtain ⟨rfl, -, -⟩ := lookup_single hfun
  exact absurd hqnd (by decide)⟩

/-- No D-App contraction when the callee's body contains a clause with a
repeated binder, here nested under a `let`. -/
theorem no_app_badBody {whole : Expr} {Θ Θ' : Theta} {S S' : Store} {M M' : MEnv}
    {locs : List Loc} {vs : List Val} {r' : Expr} :
    IsEmpty (BStep decls [fdBadBody] whole Θ S M (.app vf locs vs) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨ts, xs, e, hfun, -, -, hcd⟩ := B.app_guards
  obtain ⟨-, -, rfl⟩ := lookup_single hfun
  exact absurd hcd (by decide)⟩

/-- The same at the step relation: a call of such a function is stuck (a call
is not a `let`, so D-Ctx's context is empty). -/
theorem no_step_dupParam {Θ Θ' : Theta} {S S' : Store} {M M' : MEnv} {locs : List Loc}
    {vs : List Val} {e' : Expr} :
    IsEmpty (Step decls [fdDupParam] Θ S M (.app vf locs vs) Θ' S' M' e') := ⟨fun st => by
  generalize he : Expr.app vf locs vs = e at st
  cases st with
  | ctx E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact no_app_dupParam.false B
  | ctxFresh E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    cases B⟩

/-- No D-Case contraction at a selected clause with a repeated variable. -/
theorem no_case_dupVar {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {ls : Loc} {r' : Expr} :
    IsEmpty (BStep decls FD whole Θ S M (.case (.locval ls) [patDupVar]) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, -, -, -, -, -, hxnd, -, -, -, -⟩ := B.case_guards
  match κ, hpat with
  | 0, hpat =>
    simp only [patDupVar, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
    obtain ⟨-, rfl, -⟩ := hpat
    exact absurd hxnd (by decide)
  | κ + 1, hpat => simp at hpat⟩

/-- No D-Case contraction at a selected clause with a repeated annotation atom. -/
theorem no_case_dupAtom {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {ls : Loc} {r' : Expr} :
    IsEmpty (BStep decls FD whole Θ S M (.case (.locval ls) [patDupAtom]) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, -, -, -, -, -, -, hand, -, -, -⟩ := B.case_guards
  match κ, hpat with
  | 0, hpat =>
    simp only [patDupAtom, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
    obtain ⟨-, rfl, -⟩ := hpat
    exact absurd hand (by decide)
  | κ + 1, hpat => simp at hpat⟩

/-- No D-Let-Val contraction when the continuation contains a clause with a
repeated binder. -/
theorem no_letVal_badBody {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {x : Var} {t : LTy} {v : Val} {r' : Expr} :
    IsEmpty (BStep decls FD whole Θ S M (.letE x t (.val v) badBody) Θ' S' M' r') := ⟨fun B =>
  absurd B.letVal_guards.1 (by decide)⟩

/-- Nor a clash contraction at a selected clause with a repeated variable. -/
theorem no_case_dupVar_clash {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {ls : Loc} {r' : Expr} :
    IsEmpty (FStep decls FD whole Θ S M (.case (.locval ls) [patDupVar]) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, -, -, -, hxnd, -, -, -⟩ := B.case_guards
  match κ, hpat with
  | 0, hpat =>
    simp only [patDupVar, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
    obtain ⟨-, rfl, -⟩ := hpat
    exact absurd hxnd (by decide)
  | κ + 1, hpat => simp at hpat⟩

/-- Nor a clash contraction at a selected clause with a repeated annotation
atom. -/
theorem no_case_dupAtom_clash {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {ls : Loc} {r' : Expr} :
    IsEmpty (FStep decls FD whole Θ S M (.case (.locval ls) [patDupAtom]) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, -, -, -, -, hand, -, -⟩ := B.case_guards
  match κ, hpat with
  | 0, hpat =>
    simp only [patDupAtom, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
    obtain ⟨-, rfl, -⟩ := hpat
    exact absurd hand (by decide)
  | κ + 1, hpat => simp at hpat⟩

/-- Nor a clash contraction of D-Let-Val at such a continuation. -/
theorem no_letVal_badBody_clash {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {x : Var} {t : LTy} {v : Val} {r' : Expr} :
    IsEmpty (FStep decls FD whole Θ S M (.letE x t (.val v) badBody) Θ' S' M' r') := ⟨fun B =>
  absurd B.letVal_guards.1 (by decide)⟩

/-- The one clause `S (q : Nat@B^R) → badBody`: its own binders are distinct,
and its branch contains, under a `let`, a clause with a repeated variable. -/
def patsBadBranch : List Pat := [.mk kS [(vq, ⟨tNat, ⟨aB, ρ0⟩⟩)] badBody]

/-- No D-Case contraction when the selected branch contains a clause with a
repeated binder: the plain half. -/
theorem no_case_badBranch {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {ls : Loc} {r' : Expr} :
    IsEmpty (BStep decls FD whole Θ S M (.case (.locval ls) patsBadBranch) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, -, -, -, -, -, -, -, hcd, -, -⟩ := B.case_guards
  match κ, hpat with
  | 0, hpat =>
    simp only [patsBadBranch, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
    obtain ⟨-, -, rfl⟩ := hpat
    exact absurd hcd (by decide)
  | κ + 1, hpat => simp [patsBadBranch] at hpat⟩

/-- The clash half. -/
theorem no_case_badBranch_clash {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {ls : Loc} {r' : Expr} :
    IsEmpty (FStep decls FD whole Θ S M (.case (.locval ls) patsBadBranch) Θ' S' M' r') := ⟨fun B => by
  obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, -, -, -, -, -, hcd, -⟩ := B.case_guards
  match κ, hpat with
  | 0, hpat =>
    simp only [patsBadBranch, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
    obtain ⟨-, -, rfl⟩ := hpat
    exact absurd hcd (by decide)
  | κ + 1, hpat => simp [patsBadBranch] at hpat⟩

/-- Hence no step: a `case` is not a `let`, so D-Ctx's context is empty. -/
theorem no_step_badBranch {FD : List FunDecl} {Θ Θ' : Theta} {S S' : Store} {M M' : MEnv} {ls : Loc}
    {e' : Expr} :
    IsEmpty (Step decls FD Θ S M (.case (.locval ls) patsBadBranch) Θ' S' M' e') := ⟨fun st => by
  generalize he : Expr.case (.locval ls) patsBadBranch = e at st
  cases st with
  | ctx E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact no_case_badBranch.false B
  | ctxFresh E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact no_case_badBranch_clash.false B⟩

/-- No step at a `case` whose selected clause repeats a variable: neither the
plain nor the clash D-Case contraction applies, so neither D-Ctx lifting does
(a `case` is not a `let`, so the context is empty). -/
theorem no_step_dupVar {FD : List FunDecl} {Θ Θ' : Theta} {S S' : Store} {M M' : MEnv} {ls : Loc}
    {e' : Expr} :
    IsEmpty (Step decls FD Θ S M (.case (.locval ls) [patDupVar]) Θ' S' M' e') := ⟨fun st => by
  generalize he : Expr.case (.locval ls) [patDupVar] = e at st
  cases st with
  | ctx E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact no_case_dupVar.false B
  | ctxFresh E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact no_case_dupVar_clash.false B⟩

/-- No step at a `case` whose selected clause repeats an annotation atom, by
either D-Ctx lifting. -/
theorem no_step_dupAtom {FD : List FunDecl} {Θ Θ' : Theta} {S S' : Store} {M M' : MEnv} {ls : Loc}
    {e' : Expr} :
    IsEmpty (Step decls FD Θ S M (.case (.locval ls) [patDupAtom]) Θ' S' M' e') := ⟨fun st => by
  generalize he : Expr.case (.locval ls) [patDupAtom] = e at st
  cases st with
  | ctx E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact no_case_dupAtom.false B
  | ctxFresh E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact no_case_dupAtom_clash.false B⟩

/-! ### 3. Capture-avoiding value substitution, one example per namespace

Each redex below is a D-Let-Val redex whose continuation has a binder bearing
a name of the substituted value. The plain contraction does not apply
(`BStep.letVal` asks for no clash); the clash contraction `FStep.letVal`
freshens the continuation's binders with a supply fresh for the transition and
then substitutes, so the value is not captured. -/

def vy : Var := ⟨31⟩
def vw : Var := ⟨32⟩
def tN : LTy := ⟨tNat, Loc.root aL rR⟩

/-- `let y = ⟨L^R⟩ in x`. -/
def contV : Expr := .letE vy tN (.val (.locval (Loc.root aL rR))) (.val (.var vp))

/-- `let x = y in (let y = ⟨L^R⟩ in x)`: the inner `let` binds the variable
substituted for `x`. -/
def capV : Expr := .letE vp tN (.val (.var vy)) contV

theorem capV_no_plain {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {r' : Expr} :
    IsEmpty (BStep decls FD whole Θ S M (.letE vp tN (.val (.var vy)) contV) Θ' S' M' r') :=
  ⟨fun B => B.letVal_guards.2.1 (by decide)⟩

/-- The clash contraction: the inner binder is renamed to the fresh `w`. -/
def capV_fstep : FStep decls [] capV Θ0 [] M0e capV Θ0 [] M0e
    (.letE vw tN (.val (.locval (Loc.root aL rR))) (.val (.var vy))) :=
  FStep.letVal Θ0 [] M0e vp tN (.var vy) contV
    (.letE vw tN (.val (.locval (Loc.root aL rR))) (.val (.var vp))) ⟨[], [], [vw]⟩ ⟨[], [], []⟩
    (by decide) (by decide)
    ⟨by decide, by decide, by decide, fun a ha => by simp at ha, fun R hR => by simp at hR,
      fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact ⟨by decide, by simp [funsVars]⟩⟩
    rfl

/-- The clash step (D-Ctx at the empty context, `Step.ctxFresh`): the inner
binder is renamed to the fresh `w`, and the substituted `y` stays free. -/
theorem capV_steps : Nonempty (Step decls [] Θ0 [] M0e capV Θ0 [] M0e
    (.letE vw tN (.val (.locval (Loc.root aL rR))) (.val (.var vy)))) :=
  ⟨Step.ctxFresh .hole Θ0 [] M0e capV _ _ _ _ capV_fstep⟩

/-- The clash step's contractum is a result of def:value-subst at the
transition: a capture-avoiding instance whose one renamed binder bears the
fresh `w`. -/
theorem capV_isResult : IsResult (FreshNameDyn [] Θ0 [] M0e capV) [vp] [.var vy] contV
    (.letE vw tN (.val (.locval (Loc.root aL rR))) (.val (.var vy))) :=
  FStep.letVal_isResult capV_fstep (Ctx.namesSub_fill _ .hole)

/-- The naive replacement `let y = ⟨L^R⟩ in y` puts the substituted `y` under
the binder `y`: it is not a capture-avoiding instance. -/
theorem capV_naive_not_instance : ¬ CaInst [] (vecSubst [vp] [.var vy]) contV
    (.letE vy tN (.val (.locval (Loc.root aL rR))) (.val (.var vy))) := by
  simp [contV, CaInst, CaVal, vecSubst, Val.names, vy, vp]

/-! Two renamed binders that bore different names. In `let y = ⟨L^R⟩ in
let z = ⟨L^R⟩ in x` under `x ↦ y`, renaming both binders to the one fresh `w`
gives a capture-avoiding instance whose renamed binders all bear a fresh name,
outside the term, at a clash; it is still not a result, since the two binders
bore different names. Renaming them to two distinct fresh names is. -/

def vz : Var := ⟨33⟩
def vu : Var := ⟨34⟩

/-- `let y = ⟨L^R⟩ in let z = ⟨L^R⟩ in x`. -/
def contYZ : Expr :=
  .letE vy tN (.val (.locval (Loc.root aL rR))) (.letE vz tN (.val (.locval (Loc.root aL rR))) (.val (.var vp)))

/-- `let x = y in (let y = ⟨L^R⟩ in let z = ⟨L^R⟩ in x)`. -/
def capYZ : Expr := .letE vp tN (.val (.var vy)) contYZ

/-- `let w = ⟨L^R⟩ in let w = ⟨L^R⟩ in y`: both binders renamed to `w`. -/
def mergedYZ : Expr :=
  .letE vw tN (.val (.locval (Loc.root aL rR))) (.letE vw tN (.val (.locval (Loc.root aL rR))) (.val (.var vy)))

/-- `let w = ⟨L^R⟩ in let u = ⟨L^R⟩ in y`: the binders renamed apart. -/
def apartYZ : Expr :=
  .letE vw tN (.val (.locval (Loc.root aL rR))) (.letE vu tN (.val (.locval (Loc.root aL rR))) (.val (.var vy)))

/-- The merged renaming is a capture-avoiding instance of `contYZ` under
`x ↦ y`. -/
theorem mergedYZ_instance : CaInst [] (vecSubst [vp] [.var vy]) contYZ mergedYZ := by
  simp [contYZ, mergedYZ, CaInst, CaVal, AlphaVal, AlphaLTy, AlphaLoc, AlphaPos, AlphaName, vecSubst,
    Val.names, vy, vw, vp, vz]

/-- Every renamed binder of the merged renaming bears a name occurring nowhere
in `contYZ` and fresh for the transition, at a clash. -/
theorem mergedYZ_renamed_fresh : ∀ p ∈ contYZ.binderZip mergedYZ, p.1 ≠ p.2 →
    Clash [.var vy] contYZ ∧ p.2 ∉ contYZ.names ∧ FreshNameDyn [] Θ0 [] M0e capYZ p.2 := by
  intro p hp _
  simp only [contYZ, mergedYZ, Expr.binderZip, List.append_nil, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by simp [funsVars]⟩

/-- The merged renaming is not a result: its two renamed binders bore `y` and
`z` but bear the one name `w`. -/
theorem mergedYZ_not_result : ¬ IsResult (FreshNameDyn [] Θ0 [] M0e capYZ) [vp] [.var vy] contYZ mergedYZ :=
  fun h => h.2.2 (.var vy, .var vw) (by simp [contYZ, mergedYZ, Expr.binderZip])
    (.var vz, .var vw) (by simp [contYZ, mergedYZ, Expr.binderZip]) (by decide) (by decide) (by decide) rfl

/-- The clash contraction with the supply `w, u` renames the binders apart. -/
def capYZ_fstep : FStep decls [] capYZ Θ0 [] M0e capYZ Θ0 [] M0e apartYZ :=
  FStep.letVal Θ0 [] M0e vp tN (.var vy) contYZ
    (.letE vw tN (.val (.locval (Loc.root aL rR))) (.letE vu tN (.val (.locval (Loc.root aL rR)))
      (.val (.var vp)))) ⟨[], [], [vw, vu]⟩ ⟨[], [], []⟩
    (by decide) (by decide)
    ⟨by decide, by decide, by decide, fun a ha => by simp at ha, fun R hR => by simp at hR,
      fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨by decide, by simp [funsVars]⟩⟩
    rfl

/-- Renaming the binders apart, as the clash step does, is a result. -/
theorem apartYZ_isResult : IsResult (FreshNameDyn [] Θ0 [] M0e capYZ) [vp] [.var vy] contYZ apartYZ :=
  FStep.letVal_isResult capYZ_fstep (Ctx.namesSub_fill _ .hole)

/-! No clash: exact, not up to α. In `let y = ⟨L^R⟩ in x` under
`x ↦ ⟨L1^R⟩` no binder clashes. The variant `let w = ⟨L^R⟩ in ⟨L1^R⟩` is
α-equivalent to the plain replacement `let y = ⟨L^R⟩ in ⟨L1^R⟩` and a
capture-avoiding instance, but it is not a result: without a clash the plain
replacement is the only one (`isResult_noClash_iff`). -/

/-- The substituted location value `⟨L1^R⟩`. -/
def vL1 : Val := .locval (Loc.root aL1 rR)

/-- `let y = ⟨L^R⟩ in ⟨L1^R⟩`. -/
def plainV : Expr := .letE vy tN (.val (.locval (Loc.root aL rR))) (.val vL1)

/-- `let w = ⟨L^R⟩ in ⟨L1^R⟩`. -/
def renamedV : Expr := .letE vw tN (.val (.locval (Loc.root aL rR))) (.val vL1)

theorem contV_noClash_L1 : ¬ Clash [vL1] contV := by decide

/-- The plain replacement is a result. -/
theorem plainV_isResult {Fresh : SName → Prop} : IsResult Fresh [vp] [vL1] contV plainV := by
  refine (isResult_noClash_iff contV_noClash_L1).2 ((substVec_eq_substP contV_noClash_L1).trans ?_).symm
  rfl

theorem renamedV_alpha : Alpha renamedV plainV := by
  simp [renamedV, plainV, vL1, Alpha, CaInst, CaVal, AlphaVal, AlphaLTy, AlphaLoc, AlphaPos, AlphaName,
    Loc.root, vy, vw]

theorem renamedV_instance : CaInst [] (vecSubst [vp] [vL1]) contV renamedV := by
  simp [contV, renamedV, vL1, CaInst, CaVal, AlphaVal, AlphaLTy, AlphaLoc, AlphaPos, AlphaName, vecSubst,
    Val.names, Loc.root, vy, vw, vp]

/-- The α-variant is not a result, whatever names are fresh: its renamed binder
occurs where no binder clashes. -/
theorem renamedV_not_result {Fresh : SName → Prop} : ¬ IsResult Fresh [vp] [vL1] contV renamedV :=
  fun h => contV_noClash_L1 (h.2.1 (.var vy, .var vw) (by simp [contV, renamedV, Expr.binderZip])
    (by decide)).1

/-- `letloc L1^R = start R in x`. -/
def contA : Expr := .letloc (Loc.root aL1 rR) (.start rR tNat) (.val (.var vp))

/-- `let x = ⟨L1^R⟩ in (letloc L1^R = start R in x)`: the `letloc` binds the
atom of the substituted location. -/
def capA : Expr := .letE vp ⟨tNat, Loc.root aL1 rR⟩ (.val (.locval (Loc.root aL1 rR))) contA

theorem capA_no_plain {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {r' : Expr} :
    IsEmpty (BStep decls FD whole Θ S M
      (.letE vp ⟨tNat, Loc.root aL1 rR⟩ (.val (.locval (Loc.root aL1 rR))) contA) Θ' S' M' r') :=
  ⟨fun B => B.letVal_guards.2.1 (by decide)⟩

/-- The clash step: the `letloc` binder is renamed to the fresh atom `F`, and
the substituted `⟨L1^R⟩` is not captured. -/
theorem capA_steps : Nonempty (Step decls [] Θ0 [] M0e capA Θ0 [] M0e
    (.letloc (Loc.root aF rR) (.start rR tNat) (.val (.locval (Loc.root aL1 rR))))) :=
  ⟨Step.ctxFresh .hole Θ0 [] M0e capA _ _ _ _
    (FStep.letVal Θ0 [] M0e vp ⟨tNat, Loc.root aL1 rR⟩ (.locval (Loc.root aL1 rR)) contA
      (.letloc (Loc.root aF rR) (.start rR tNat) (.val (.var vp))) ⟨[aF], [], []⟩ ⟨[], [], []⟩
      (by decide) (by decide)
      ⟨by decide, by decide, by decide,
        fun a ha => by
          simp only [List.mem_singleton] at ha; subst ha
          exact ⟨by simp [MEnv.atoms, M0e], by decide, by simp [funsAtoms]⟩,
        fun R hR => by simp at hR, fun x hx => by simp at hx⟩
      rfl)⟩

/-- `letregion Q : Nat in x`. -/
def contR : Expr := .letregion rQ tNat (.val (.var vp))

/-- `let x = ⟨L^Q⟩ in (letregion Q : Nat in x)`: the `letregion` binds the
region of the substituted location. -/
def capR : Expr := .letE vp ⟨tNat, Loc.root aL rQ⟩ (.val (.locval (Loc.root aL rQ))) contR

theorem capR_no_plain {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {r' : Expr} :
    IsEmpty (BStep decls FD whole Θ S M
      (.letE vp ⟨tNat, Loc.root aL rQ⟩ (.val (.locval (Loc.root aL rQ))) contR) Θ' S' M' r') :=
  ⟨fun B => B.letVal_guards.2.1 (by decide)⟩

/-- The clash step: the `letregion` binder is renamed to the fresh region `G`,
and the substituted `⟨L^Q⟩` is not captured. -/
theorem capR_steps : Nonempty (Step decls [] Θ0 [] M0e capR Θ0 [] M0e
    (.letregion rG tNat (.val (.locval (Loc.root aL rQ))))) :=
  ⟨Step.ctxFresh .hole Θ0 [] M0e capR _ _ _ _
    (FStep.letVal Θ0 [] M0e vp ⟨tNat, Loc.root aL rQ⟩ (.locval (Loc.root aL rQ)) contR
      (.letregion rG tNat (.val (.var vp))) ⟨[], [rG], []⟩ ⟨[], [], []⟩
      (by decide) (by decide)
      ⟨by decide, by decide, by decide, fun a ha => by simp at ha,
        fun R hR => by
          simp only [List.mem_singleton] at hR; subst hR
          exact ⟨by simp [Store.regions], by simp [MEnv.regions, M0e], by decide,
            by simp [funsRegions], by simp [Θ0, rG, rR]⟩,
        fun x hx => by simp at hx⟩
      rfl)⟩

/-! ### 4. D-Case at a branch that rebinds the scrutinee's region -/

/-- The one clause `S (q : Nat@B^R) → letregion R : Nat in q`: its branch binds
the region `R` the scrutinee, and so every field location, stands in. -/
def patsCr : List Pat := [.mk kS [(vq, ⟨tNat, ⟨aB, ρ0⟩⟩)] (.letregion rR tNat (.val (.var vq)))]

/-- The plain D-Case contraction does not apply: the field location's region is
bound by the branch's `letregion`, whatever fresh atom is picked. -/
theorem caseRegion_no_plain {FD : List FunDecl} {whole : Expr} {Θ Θ' : Theta} {S S' : Store}
    {M M' : MEnv} {r' : Expr} :
    IsEmpty (BStep decls FD whole Θ S M (.case (.locval (Loc.root aL rR)) patsCr) Θ' S' M' r') :=
  ⟨fun B => by
    obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, hn, -, -, -, hpos, -, -, -, hnc, -⟩ := B.case_guards
    match κ, hpat with
    | 0, hpat =>
      simp only [patsCr, List.getElem?_cons_zero, Option.some.injEq, Pat.mk.injEq] at hpat
      obtain ⟨rfl, rfl, rfl⟩ := hpat
      have hn1 : n = 1 := by simpa using hn.symm
      subst hn1
      have hp := hpos 0 (by simp)
      simp only [List.getElem_cons_zero] at hp
      refine hnc (Or.inr (Or.inr ⟨_, List.mem_map.2 ⟨0, by simp, rfl⟩, _, List.mem_singleton_self _, ?_⟩))
      rw [Expr.rb_openAtoms, ← hp]
      exact (by decide : rR ∈ (Expr.letregion rR tNat (.val (.var vq))).regionBinders.map Prod.fst)
    | κ + 1, hpat => simp [patsCr] at hpat⟩

/-- The clash contraction exists, at the store and location map of the
adequacy witness's D-Case step: the branch's `letregion` is renamed to the
fresh region `G`, and the field location `⟨F2^R⟩` is not captured. -/
theorem caseRegion_steps : Nonempty (Step decls [] Θ0 S3b M1b
    (.case (.locval (Loc.root aL rR)) patsCr) Θ0 S3b
    (Function.update M1b ⟨aF2, ρ0⟩ (some (.mk 1 fun _ => none)))
    (.letregion rG tNat (.val (.locval ⟨aF2, ρ0⟩)))) := by
  refine ⟨Step.ctxFresh .hole _ _ _ (.case (.locval (Loc.root aL rR)) patsCr) _ _ _
    (.letregion rG tNat (.val (.locval ⟨aF2, ρ0⟩)))
    (FStep.case (hwo := by decide) (hpos := by case_pos) Θ0 S3b M1b (Loc.root aL rR) patsCr 0
      (fun _ => none) kS tNat [tNat] 0 [(vq, ⟨tNat, ⟨aB, ρ0⟩⟩)] (.letregion rR tNat (.val (.var vq))) 0 1
      (fun _ => .mk 0 fun _ => none) (fun j => j.elim0) (fun j => j.elim0)
      (fun k => .mk (k.1 + 1) fun _ => none) [aF2]
      (.letregion rG tNat (.val (.var vq))) ⟨[], [rG], []⟩ ⟨[], [], []⟩
      ⟨[], [], tNat, tNat, c0, by simp [M1b, M0, Loc.root, ρ0, aL, aF1], rfl, (by simp [Θ0, Loc.root] : Θ0 (Loc.root aL rR).pos.region = some tNat),
        .nil _, .nil _, rfl⟩
      ⟨1, rfl⟩ inC_S rfl ?huniq rfl
      (fun h hh _ => by simp at hh; subst hh; rfl)
      nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
      (fun k => match k with | ⟨0, _⟩ => vwfZ S3b ⟨0, rfl⟩)
      rfl (List.nodup_singleton _)
      (fun a ha => by
        simp at ha; subst ha
        exact ⟨notin_M1b_atoms (by decide) (by decide), by decide, by simp [funsAtoms]⟩)
      (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, fun a ha => by simp at ha,
        fun R hR => by
          simp only [List.mem_singleton] at hR; subst hR
          refine ⟨by decide, ?_, by decide, by simp [funsRegions], by simp [Θ0, rG, rR]⟩
          rintro ⟨l, hl, he⟩
          unfold M1b M0 at hl
          simp only [Function.update_apply] at hl
          split_ifs at hl with h1 h2
          · subst h1; simp [rG, rR, ρ0] at he
          · subst h2; simp [rG, rR, Loc.root] at he
          · simp at hl,
        fun x hx => by simp at hx⟩
      (fun a ha => by simp at ha) rfl)⟩
  case huniq =>
    intro κ' bs' e' h
    rcases κ' with _ | κ'
    · rfl
    · simp [patsCr] at h

/-! ### 5. A double write -/

/-- The store `[(R[0], Z), (R[0], S)]`: the cell `R[0]` is written twice. -/
def Sdw : Store := [(⟨ρ0, 0⟩, kZ), (⟨ρ0, 0⟩, kS)]

/-- Both constructors stand at `R[0]`. -/
theorem doubleWrite_holds_both : Holds Sdw ρ0 0 kZ ∧ Holds Sdw ρ0 0 kS :=
  ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-- No step at a `case` on a location of a store that writes an address twice:
neither D-Case contraction applies (both read the store only where it is
write-once), so neither D-Ctx lifting does. -/
theorem no_step_doubleWrite {FD : List FunDecl} {Θ Θ' : Theta} {M M' : MEnv} {S' : Store} {ls : Loc}
    {pats : List Pat} {e' : Expr} :
    IsEmpty (Step decls FD Θ Sdw M (.case (.locval ls) pats) Θ' S' M' e') := ⟨fun st => by
  have hnw : ¬ WriteOnce Sdw := by decide
  generalize he : Expr.case (.locval ls) pats = e at st
  cases st with
  | ctx E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact hnw B.case_writeOnce
  | ctxFresh E _ _ _ r _ _ _ r' B =>
    obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_of_not_let he.symm (by intro _ _ _ _ h; cases h)
    exact hnw B.case_writeOnce⟩

/-! ### 6. Binding-sensitive α-equivalence -/

/-- `let y = ⟨L^R⟩ in x` is not α-equivalent to `let x = ⟨L^R⟩ in x`: the
renamed binder would capture the free `x`. -/
theorem alpha_capture_var :
    ¬ Alpha (.letE vy tN (.val (.locval (Loc.root aL rR))) (.val (.var vp)))
      (.letE vp tN (.val (.locval (Loc.root aL rR))) (.val (.var vp))) := by
  simp [Alpha, CaInst, CaVal, AlphaVal, AlphaName, vy, vp]

/-- `let y = ⟨L^R⟩ in y` is α-equivalent to `let w = ⟨L^R⟩ in w`. -/
theorem alpha_rename_var :
    Alpha (.letE vy tN (.val (.locval (Loc.root aL rR))) (.val (.var vy)))
      (.letE vw tN (.val (.locval (Loc.root aL rR))) (.val (.var vw))) := by
  simp [Alpha, CaInst, CaVal, AlphaVal, AlphaName, AlphaLTy, AlphaLoc, AlphaPos, vy, vw]

/-- `letloc L1^R = start R in ⟨L2^R⟩` is not α-equivalent to
`letloc L2^R = start R in ⟨L2^R⟩`: the renamed `letloc` would capture the free
atom `L2`. -/
theorem alpha_capture_atom :
    ¬ Alpha (.letloc (Loc.root aL1 rR) (.start rR tNat) (.val (.locval (Loc.root aL2 rR))))
      (.letloc (Loc.root aL2 rR) (.start rR tNat) (.val (.locval (Loc.root aL2 rR)))) := by
  simp [Alpha, CaInst, CaVal, AlphaVal, AlphaLoc, AlphaName, Loc.root, aL1, aL2]

/-- `letregion Q : Nat in ⟨L^R⟩` is not α-equivalent to
`letregion R : Nat in ⟨L^R⟩`: the renamed `letregion` would capture the free
region `R`. -/
theorem alpha_capture_region :
    ¬ Alpha (.letregion rQ tNat (.val (.locval (Loc.root aL rR))))
      (.letregion rR tNat (.val (.locval (Loc.root aL rR)))) := by
  simp [Alpha, CaInst, CaVal, AlphaVal, AlphaLoc, AlphaPos, AlphaName, Loc.root, rQ, rR]

end SoCal.Examples.RawBinding
