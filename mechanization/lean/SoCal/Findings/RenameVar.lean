/-
This module shows that lem:rename-var without its hypothesis that the location
of `τ̂₁` and of every located type in the range of `Γ` is a member of `Σ` is
false.

T-LetRegion (and each `letloc` rule, and T-Pattern) asks its bound name to be
fresh for the whole typing context. Under a binder that rebinds `x`, the
original context does not carry `τ̂₁` (the override hides it); the renamed
context carries it at `x'`. A region (or atom) of `τ̂₁` bound beneath the
rebinding is then fresh for the original context and not for the renamed one.

Counterexample, with no declarations and `Θ = {R₀ ↦ σ}`:
`x ↦ σ@L^{R₁.ε}; {m} ; ∅; ∅; ∅; ∅ ⊢ let x : σ@m = m in letregion R₁ : σ in m`
where `m = M^{R₀.ε}`, is derivable; `x' ≠ x` is fresh for `dom Γ = ∅` and for
the term; but at context `x' ↦ σ@L^{R₁.ε}` the inner `letregion R₁` sees
`R₁` in the context, and no derivation exists. The original derivation's
outputs are masked at `R₁` (the allocation environment and the consumable
set), and `Θ₀ R₁ = none` discharges T-LetRegion's premise `R ∉ dom Θ`.

The formalism document states the lemma with the hypothesis that the location
of `τ̂₁` and of every located type in the range of `Γ` is a member of `Σ`,
which this counterexample violates (`L^{R₁.ε} ∉ {m}`); `lem_rename_var`
(SoCal/Results/RenameVar) proves it.
-/
import SoCal.Results.StrengthenA

namespace SoCal.Findings.RenameVar

/-- lem:rename-var without its hypothesis that the locations of `t₁` and of
`Γ`'s range are members of `Σ`. -/
def Statement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  ∀ (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (A' : AEnv) (N' U' : LocSet)
    (x : Var) (t₁ : LTy) (x' : Var) (e : Expr) (t : LTy),
    HasType DD FD Θ ⟨Function.update Γ x (some t₁), Sg, C, A, N, U, A', N', U', e, t⟩ →
    Γ x' = none → x' ∉ e.allVars →
    Nonempty (HasType DD FD Θ
      ⟨Function.update Γ x' (some t₁), Sg, C, A, N, U, A', N', U', e.subst1 x (.var x'), t⟩)

def σ : Ty := ⟨0⟩
def R₀ : Region := ⟨0⟩
def R₁ : Region := ⟨1⟩
def Θ₀ : Theta := fun R => if R = R₀ then some σ else none
def m : Loc := ⟨⟨0⟩, ⟨R₀, []⟩⟩
def L : Loc := ⟨⟨1⟩, ⟨R₁, []⟩⟩
def x : Var := ⟨0⟩
def x' : Var := ⟨1⟩
def Γ₀ : TEnv := fun _ => none
def t₁ : LTy := ⟨σ, L⟩
def e : Expr := .letE x ⟨σ, m⟩ (.val (.locval m)) (.letregion R₁ σ (.val (.locval m)))
def A₀ : AEnv := fun _ => none

theorem Θ₀_R₀ : Θ₀ R₀ = some σ := by simp [Θ₀]

/-- The original judgment is derivable. -/
def original : HasType [] [] Θ₀
    ⟨Function.update Γ₀ x (some t₁), {m}, fun _ => none, A₀, ∅, ∅,
      (A₀.insertUnstarted R₁).remove R₁, ∅, {l | l ∈ (∅ : LocSet) ∧ l.pos.region ≠ R₁}, e, ⟨σ, m⟩⟩ := by
  refine .tLet _ _ _ _ _ _ A₀ ∅ ∅ _ _ _ x σ m _ _ ⟨σ, m⟩
    (.tLoc _ _ _ _ _ _ σ σ m (by simp) Θ₀_R₀ (.nil _)) ?_
  refine .tRegion _ _ _ _ _ _ _ _ _ R₁ σ _ _ (by simp [Θ₀, R₁, R₀]) ?_
    (.tLoc _ _ _ _ _ _ σ σ m (by simp) (by simp [Θ₀, R₁, R₀, m]) (.nil _)) (by simp [R₁, R₀, m])
    (by simp) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, t, h, ht⟩
    by_cases hy : y = x
    · subst hy; simp at h; subst h; simp [m, R₀, R₁] at ht
    · simp [Function.update_of_ne hy, Γ₀] at h
  · rintro ⟨l, hl, hr⟩
    simp only [Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hl
    subst hl; simp [m, R₀, R₁] at hr
  · rintro ⟨l, le, h, -⟩; simp at h
  · simp [AEnv.regionsOcc, A₀]
  · rintro ⟨l, hl, -⟩; simp at hl
  · rintro ⟨l, hl, -⟩; simp at hl

/-- The renaming leaves the term alone: `x` is not free in it. -/
theorem e_subst : e.subst1 x (.var x') = e := by
  simp [e, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars, renameBinders,
    Expr.freeVars, Val.vars, Expr.allVars, x, x']

/-- The renamed judgment is not derivable. -/
theorem renamed_not_derivable (A'' : AEnv) (N'' U'' : LocSet) (t : LTy) :
    IsEmpty (HasType [] [] Θ₀
      ⟨Function.update Γ₀ x' (some t₁), {m}, fun _ => none, A₀, ∅, ∅, A'', N'', U'', e, t⟩) := by
  constructor
  intro D
  generalize hJ : (⟨Function.update Γ₀ x' (some t₁), {m}, fun _ => none, A₀, ∅, ∅, A'', N'', U'',
    e, t⟩ : Judg) = J at D
  cases D with
  | tLet Γ Sg C A N U A' N' U' A₂ N₂ U₂ y τ₁ l e₁ e₂ t₂ D₁ D₂ =>
    simp only [Judg.mk.injEq, e, Expr.letE.injEq, LTy.mk.injEq] at hJ
    obtain ⟨rfl, -, -, -, -, -, -, -, -, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, -⟩ := hJ
    generalize hJ₂ : (⟨Function.update (Function.update Γ₀ x' (some t₁)) x (some ⟨σ, m⟩),
      Sg ∪ {m}, C, A', N', U', A₂, N₂, U₂, .letregion R₁ σ (.val (.locval m)), t₂⟩ : Judg) = J₂
      at D₂
    cases D₂ with
    | tRegion Γ' Sg' C' A₃ N₃ U₃ A₄ N₄ U₄ R τ e₃ t₃ hdom hfresh =>
      simp only [Judg.mk.injEq, Expr.letregion.injEq] at hJ₂
      obtain ⟨rfl, -, -, -, -, -, -, -, -, ⟨rfl, -, -⟩, -⟩ := hJ₂
      apply hfresh.1
      refine ⟨x', t₁, ?_, rfl⟩
      rw [Function.update_of_ne (by decide : x' ≠ x), Function.update_self]
    | _ => simp [Judg.mk.injEq] at hJ₂
  | _ => simp [Judg.mk.injEq, e] at hJ

/-- lem:rename-var without that hypothesis is false. -/
theorem statement_false : ¬ Statement [] [] Θ₀ := by
  intro h
  obtain ⟨D⟩ := h Γ₀ {m} (fun _ => none) A₀ ∅ ∅ _ ∅ _ x t₁ x' e ⟨σ, m⟩ original rfl
    (by simp [e, Expr.allVars, Val.vars, x, x'])
  rw [e_subst] at D
  exact (renamed_not_derivable _ _ _ _).false D

end SoCal.Findings.RenameVar
