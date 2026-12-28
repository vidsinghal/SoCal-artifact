/-
Shared definitions for the example collection (`SoCal/Examples/`).

The source-admission predicate `Admitted P b` (`SoCal.Admission`, over
the region-allocation calculus's typing judgment and its `Θ_{P;b}`) is
exactly the list of hypotheses `thm_type_safety` asks of a program `P` at
bootstrap data `b`, except the zero cursor, which `⊢data` always supplies
(`zeroCursor_exists`) and so is derived, not assumed. The instantiation of
the exported theorem from it, `Admitted.safe`, lives in
`SoCal.Examples.CommonSafety`, so that the typing and run parts of each
example compile independently of the safety development.

A rejection theorem states the negation of one of these conditions (or of
`Typable`, the T-Program part), at the example's own `b` unless it says
otherwise, and quantified over every output triple and located type.
-/
import SoCal.Admission
import SoCal.ConfigWF
import SoCal.Results.Resolve

namespace SoCal.Examples

open SoCal

/-- The initial location map `M₀ = {L^R ↦ c₀}` of lem:initial-cfgwf. -/
def initM (b : Boot) (c₀ : Cursor) : MEnv :=
  Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)

/-! ### `Θ_{P;b}` read off `B(P;b)`

Copies of `SoCal.programTheta_of`, `SoCal.brel_of_programTheta` and
`SoCal.programTheta_boot` (`SoCal.Results.InitialCfg`), so that the typing and
run parts of the examples do not depend on the safety development. -/

section theta
variable {P : Program} {b : Boot}

theorem programTheta_of (hcons : ConsistentAnnotations P b) {R : Region} {τ : Ty}
    (h : BRel P b R τ) : programTheta P b R = some τ := by
  have hex : ∃ τ, BRel P b R τ := ⟨τ, h⟩
  simp only [programTheta, hex, dite_true, Option.some.injEq]
  exact hcons R _ _ (Classical.choose_spec hex) h

theorem brel_of_programTheta {R : Region} {τ : Ty} (h : programTheta P b R = some τ) :
    BRel P b R τ := by
  unfold programTheta at h
  split_ifs at h with hex
  rw [← Option.some.inj h]; exact Classical.choose_spec hex

theorem programTheta_boot (hcons : ConsistentAnnotations P b) :
    programTheta P b b.R = some b.τ :=
  programTheta_of hcons (Or.inr (Or.inr ⟨rfl, rfl⟩))

end theta

/-! ### Reading a `Θ` extended at one region

T-LetRegion reads its body at `Θ[R ↦ τ]`; these unfold the path and
descendant predicates there, for `simp`. -/

section update
variable {DD : Decls} {Θ : Theta} {r R : Region} {τ : Ty}

theorem regPath_update {π : Path} :
    RegPath DD (Function.update Θ r (some τ)) R π ↔
      (R = r ∧ PathOf DD τ π) ∨ (R ≠ r ∧ RegPath DD Θ R π) := by
  by_cases h : R = r
  · subst h; simp [RegPath]
  · simp [RegPath, h, Function.update_of_ne h]

theorem inDesc_update {π π' : Path} :
    InDesc DD (Function.update Θ r (some τ)) R π π' ↔
      (R = r ∧ ∃ τp πc, TypeAt DD τ π τp ∧ PathOf DD τp πc ∧ π' = π ++ πc) ∨
        (R ≠ r ∧ InDesc DD Θ R π π') := by
  by_cases h : R = r
  · subst h; simp [InDesc]
  · simp [InDesc, h, Function.update_of_ne h]

end update

/-! ### Eliminating `Typable` (for rejection proofs)

Stated in namespace `SoCal.Typable` (the predicate is `SoCal.Typable`, from
`SoCal.Admission`), so that dot notation `h.main` etc. applies. -/

section elim
variable {P : Program} {b : Boot}

/-- T-Program's premise `⊢data dd⃗`. -/
theorem _root_.SoCal.Typable.wfDecl (h : Typable P b) : WfDecl P.decls := by
  obtain ⟨_, _, _, _, ⟨D⟩⟩ := h
  cases D with | tProg τR hwf hfuns hn hl hR D' hd hr => exact hwf

/-- T-Program's premise that the function names are pairwise distinct. -/
theorem _root_.SoCal.Typable.namesNodup (h : Typable P b) : (P.funs.map (·.name)).Nodup := by
  obtain ⟨_, _, _, _, ⟨D⟩⟩ := h
  cases D with | tProg τR hwf hfuns hn hl hR D' hd hr => exact hn

/-- T-Program's premise that no location value occurs in `fd⃗` or `e`. -/
theorem _root_.SoCal.Typable.noLocvals (h : Typable P b) :
    (∀ fd ∈ P.funs, fd.body.locvals = []) ∧ P.main.locvals = [] := by
  obtain ⟨_, _, _, _, ⟨D⟩⟩ := h
  cases D with | tProg τR hwf hfuns hn hl hR D' hd hr => exact hl

/-- T-Program's premises `⊢fun FD_i`. -/
theorem _root_.SoCal.Typable.funOk (h : Typable P b) :
    ∀ fd ∈ P.funs, Nonempty (FunOk P.decls P.funs (programTheta P b) fd) := by
  obtain ⟨_, _, _, _, ⟨D⟩⟩ := h
  cases D with
  | tProg τR hwf hfuns hn hl hR D' hd hr =>
    intro fd hfd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
    exact ⟨hfuns ⟨i, hi⟩⟩

/-- T-Program's main premise: the main expression is typed at the bootstrap
components `∅; ∅; {L^R ↦ start R τ_R}; {R ↦ F_L}; {L^{R.π}}; ∅`. -/
theorem _root_.SoCal.Typable.main (h : Typable P b) :
    ∃ (τR : Ty) (A' : AEnv) (N' U' : LocSet) (t : LTy),
      programTheta P b b.R = some τR ∧
      Nonempty (HasType P.decls P.funs (programTheta P b)
        (bootJudg P.decls (programTheta P b) b.R b.L A' N' U' P.main t τR)) := by
  obtain ⟨A', N', U', t, ⟨D⟩⟩ := h
  cases D with
  | tProg τR hwf hfuns hn hl hR D' hd hr => exact ⟨τR, _, _, _, _, hR, ⟨D'⟩⟩

end elim

end SoCal.Examples
