/-
Rejection by the fixed-environment typing judgment, `SoCal.Legacy`
(module `SoCal.Legacy.FixedEnv`), for the region-allocation legal examples L18–L25.

Three facts about `Legacy.HasType`, each used by some of the examples:

* the `case` restriction (`Findings.CaseLetregion.typable_main_caseBindersUniform`):
  at a T-Case node every clause binds the same regions (L18–L20);
* `typable_fun_letregion`: a `letregion` binder of a declaration body is the
  body's result region. T-FunctionDef types the body from and to
  `bootA R_res L_res`, whose only key is the result region, and the fixed-environment
  T-LetRegion inserts its region into the allocation environment, which no rule
  removes (`Findings.CaseLetregion.binders_out`) (L21–L23);
* inversions of T-LetRegion, T-LetLoc-Start and T-Let, which carry the
  located type through; T-LetRegion's `hty` equates its annotation with the
  result type (L24, L25).
-/
import SoCal.Examples.Findings.CaseLetregion

set_option autoImplicit false

namespace SoCal.Examples.Region.LegacyRejection

open SoCal SoCal.Examples

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Inversions -/

/-- T-LetRegion inversion: the body is typed at the same located type, whose
type is the annotation (`hty`). -/
theorem region_inv {J : Judg} (D : Legacy.HasType DD FD Θ J) {R : Region} {τ : Ty} {e : Expr}
    (he : J.e = .letregion R τ e) :
    J.t.ty = τ ∧ ∃ J' : Judg, J'.e = e ∧ J'.t = J.t ∧ Nonempty (Legacy.HasType DD FD Θ J') := by
  cases D with
  | tRegion Γ Sg C A N U A'' N' U' R' τ' e' t hfresh D hne hty =>
    obtain ⟨rfl, rfl, rfl⟩ := Expr.letregion.inj he
    refine ⟨hty, _, ?_, ?_, ⟨D⟩⟩ <;> rfl
  | _ => cases he

/-- T-LetLoc-Start inversion: the body is typed at the same located type. -/
theorem start_inv {J : Judg} (D : Legacy.HasType DD FD Θ J) {l : Loc} {R : Region} {τ : Ty}
    {e : Expr} (he : J.e = .letloc l (.start R τ) e) :
    ∃ J' : Judg, J'.e = e ∧ J'.t = J.t ∧ Nonempty (Legacy.HasType DD FD Θ J') := by
  cases D with
  | tStart Γ Sg C A N U A'' N'' U' L R' τ' e' t hA hτ hfresh hN'' hres D =>
    obtain ⟨-, -, rfl⟩ := Expr.letloc.inj he
    refine ⟨_, ?_, ?_, ⟨D⟩⟩ <;> rfl
  | _ => cases he

/-- T-Let inversion: the bound expression is typed at the annotation, the body
at the same located type. -/
theorem let_inv {J : Judg} (D : Legacy.HasType DD FD Θ J) {x : Var} {t₁ : LTy} {e₁ e₂ : Expr}
    (he : J.e = .letE x t₁ e₁ e₂) :
    (∃ J₁ : Judg, J₁.e = e₁ ∧ J₁.t = t₁ ∧ Nonempty (Legacy.HasType DD FD Θ J₁)) ∧
    (∃ J₂ : Judg, J₂.e = e₂ ∧ J₂.t = J.t ∧ Nonempty (Legacy.HasType DD FD Θ J₂)) := by
  cases D with
  | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁' e₂' t₂ D₁ D₂ =>
    obtain ⟨-, rfl, rfl, rfl⟩ := Expr.letE.inj he
    refine ⟨⟨_, ?_, ?_, ⟨D₁⟩⟩, ⟨_, ?_, ?_, ⟨D₂⟩⟩⟩ <;> rfl
  | _ => cases he

/-- T-Program inversion: the main expression has a derivation. -/
theorem typable_main {P : Program} {b : Boot} (h : Legacy.Typable P b) :
    ∃ J : Judg, J.e = P.main ∧
      Nonempty (Legacy.HasType P.decls P.funs (Legacy.programTheta P b) J) := by
  obtain ⟨A', N', U', t, ⟨Dp⟩⟩ := h
  cases Dp with
  | tProg τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
    refine ⟨_, ?_, ⟨D⟩⟩; rfl

/-! ### `letregion` in a declaration body -/

/-- Under T-FunctionDef (fixed-environment), a `letregion` binder of the body of a
declaration whose `case`s all have a clause is the scheme's result region: the
body's output allocation environment has the binder as a key
(`Findings.CaseLetregion.binders_out`) and must equal
`bootA R_res L_res`, whose only key is `R_res`. -/
theorem funOk_letregion {fd : FunDecl} (h : Legacy.FunOk DD FD Θ fd)
    (hne : Findings.CaseLetregion.Expr.ClausesNonempty fd.body) :
    ∀ R ∈ fd.body.regionBinders.map Prod.fst, R = fd.scheme.res.loc.pos.region := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU =>
    intro R hR
    have hk := Findings.CaseLetregion.binders_out D
      (Findings.CaseLetregion.cc_of_clausesNonempty D hne) R hR
    simp only [Legacy.bootA] at hk
    by_contra hRne
    simp [hRne] at hk

/-- The program form of `funOk_letregion`. -/
theorem typable_fun_letregion {P : Program} {b : Boot} (h : Legacy.Typable P b)
    {fd : FunDecl} (hfd : fd ∈ P.funs)
    (hne : Findings.CaseLetregion.Expr.ClausesNonempty fd.body) :
    ∀ R ∈ fd.body.regionBinders.map Prod.fst, R = fd.scheme.res.loc.pos.region := by
  obtain ⟨A', N', U', t, ⟨Dp⟩⟩ := h
  cases Dp with
  | tProg τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
    exact funOk_letregion (hfuns ⟨i, hi⟩) hne

end SoCal.Examples.Region.LegacyRejection
