/-
This module shows that lem:subst-val without its hypothesis that the location
of every located type in the range of `Γ` is a member of `Σ` is false, for the
same reason as lem:rename-var (`Findings.RenameVar`).

The conclusion is typed at `Γ`, which may carry an entry at `x` that the
hypothesis's `Γ[x ↦ τ₁@l₁]` hides. A region of that hidden entry may be bound
in `e` (it is fresh for the hypothesis's context), and is not fresh for `Γ`.

Counterexample, with no declarations and `Θ = {R₀ ↦ σ}`: at
`Γ = {x ↦ σ@L^{R₁.ε}}`, `Σ = {m}`, `m = M^{R₀.ε}`, the judgment
`Γ[x ↦ σ@m]; {m}; ∅; ∅; ∅; ∅ ⊢ letregion R₁ : σ in m : σ@m` is derivable and
`Γ; {m}; … ⊢ m : σ@m`, but `Γ; {m}; … ⊢ letregion R₁ : σ in m` is not. The
given derivation's outputs are masked at `R₁`, and `Θ₀ R₁ = none` discharges
T-LetRegion's premise `R ∉ dom Θ`.

The formalism document states the lemma with the hypothesis that the location
of every located type in the range of `Γ` is a member of `Σ`, which this
counterexample violates (`L^{R₁.ε} ∉ {m}`); `lem_subst_val`
(SoCal/Results/SubstVal) proves it.
-/
import SoCal.Findings.RenameVar

namespace SoCal.Findings.SubstVal

open RenameVar

/-- lem:subst-val without its hypothesis that the locations of `Γ`'s range are
members of `Σ`. -/
def Statement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  ∀ (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (A' : AEnv) (N' U' : LocSet)
    (x : Var) (τ₁ : Ty) (l₁ : Loc) (e : Expr) (t : LTy) (v : Val),
    HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l₁⟩), Sg, C, A, N, U, A', N', U', e, t⟩ →
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τ₁, l₁⟩⟩ →
    Nonempty (HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e.subst1 x v, t⟩)

def Γ₁ : TEnv := Function.update Γ₀ x (some t₁)
def e₁ : Expr := .letregion R₁ σ (.val (.locval m))

def original : HasType [] [] Θ₀
    ⟨Function.update Γ₁ x (some ⟨σ, m⟩), {m}, fun _ => none, A₀, ∅, ∅,
      (A₀.insertUnstarted R₁).remove R₁, ∅, {l | l ∈ (∅ : LocSet) ∧ l.pos.region ≠ R₁}, e₁,
      ⟨σ, m⟩⟩ := by
  refine .tRegion _ _ _ _ _ _ _ _ _ R₁ σ _ _ (by simp [Θ₀, R₁, R₀]) ?_
    (.tLoc _ _ _ _ _ _ σ σ m (by simp) (by simp [Θ₀, R₁, R₀, m]) (.nil _)) (by simp [R₁, R₀, m])
    (by simp) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, t, h, ht⟩
    by_cases hy : y = x
    · subst hy; simp at h; subst h; simp [m, R₀, R₁] at ht
    · simp [Γ₁, Function.update_of_ne hy, Γ₀] at h
  · rintro ⟨l, hl, hr⟩
    simp only [Set.mem_singleton_iff] at hl
    subst hl; simp [m, R₀, R₁] at hr
  · rintro ⟨l, le, h, -⟩; simp at h
  · simp [AEnv.regionsOcc, A₀]
  · rintro ⟨l, hl, -⟩; simp at hl
  · rintro ⟨l, hl, -⟩; simp at hl

def value : HasType [] [] Θ₀ ⟨Γ₁, {m}, fun _ => none, A₀, ∅, ∅, A₀, ∅, ∅, .val (.locval m), ⟨σ, m⟩⟩ :=
  .tLoc _ _ _ _ _ _ σ σ m (by simp) Θ₀_R₀ (.nil _)

theorem e₁_subst : e₁.subst1 x (.locval m) = e₁ := by
  simp [e₁, Expr.subst1, Expr.substV, Val.substV]

theorem substituted_not_derivable (A'' : AEnv) (N'' U'' : LocSet) (t : LTy) :
    IsEmpty (HasType [] [] Θ₀ ⟨Γ₁, {m}, fun _ => none, A₀, ∅, ∅, A'', N'', U'', e₁, t⟩) := by
  constructor
  intro D
  generalize hJ : (⟨Γ₁, {m}, fun _ => none, A₀, ∅, ∅, A'', N'', U'', e₁, t⟩ : Judg) = J at D
  cases D with
  | tRegion Γ' Sg' C' A₃ N₃ U₃ A₄ N₄ U₄ R τ e₃ t₃ hdom hfresh =>
    simp only [Judg.mk.injEq, e₁, Expr.letregion.injEq] at hJ
    obtain ⟨rfl, -, -, -, -, -, -, -, -, ⟨rfl, -, -⟩, -⟩ := hJ
    exact hfresh.1 ⟨x, t₁, by simp [Γ₁], rfl⟩
  | _ => simp [Judg.mk.injEq, e₁] at hJ

/-- lem:subst-val without that hypothesis is false. -/
theorem statement_false : ¬ Statement [] [] Θ₀ := by
  intro h
  obtain ⟨D⟩ := h Γ₁ {m} (fun _ => none) A₀ ∅ ∅ _ ∅ _ x σ m e₁ ⟨σ, m⟩ (.locval m) original value
  rw [e₁_subst] at D
  exact (substituted_not_derivable _ _ _ _).false D

end SoCal.Findings.SubstVal
