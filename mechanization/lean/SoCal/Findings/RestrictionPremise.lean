/-
This module shows that lem:restriction-premise without its clause-completeness
hypothesis is false, at a derivation that is not clause-complete.

The argument that reads item inert:unstarted at a premise ("no rule removes an
allocation key", so the `φ` entry at `R ∈ Q` is the entry of every judgment)
fails at a T-Case with no clauses, whose output allocation environment no
premise constrains. After a `let` whose first premise is such a T-Case, the
second premise's input allocation environment need not key `R` at all.

Counterexample (the declarations and `Θ` of `Findings.RenameAtom`: `Θ = {R₀ ↦ τ_u, R₁ ↦ τ}` with
`τ_u` undeclared, `m = M^{R₀.ε}`): `Q = {R₂}`, `M = ∅`, and
`D₀ = let x : τ_u@m = case m of {} in m` at inputs
`∅; {m}; ∅; [R₂ ↦ φ]; ∅; ∅`, the empty case outputting the empty allocation
environment. `D`, the same tree with `R₂` deleted from every allocation
environment, is the `Q`-restriction of `D₀` against `M`; but the second
premise of `D₀`'s root is read at an allocation environment without `R₂`, so
item inert:unstarted fails there and `D`'s subderivation at that premise is no
`Q`-restriction of `D₀`'s.

The formalism document states the lemma for a clause-complete `D₀`
(def:clause-complete); `lem_restriction_premise` (SoCal/Results/Restriction)
proves it.
-/
import SoCal.Results.Restriction
import SoCal.Findings.RenameAtom

namespace SoCal.Findings.RestrictionPremise

open SoCal.Findings.RenameAtom

def R₂ : Region := ⟨7⟩
def Q : Finset Region := {R₂}
def AQ : AEnv := fun R => if R = R₂ then some .unstarted else none
def M₀ : MEnv := fun _ => none
def t₀ : LTy := ⟨τu, m⟩
def e₁ : Expr := .case (.locval m) []
def e₂ : Expr := .val (.locval m)

/-- The scrutinee's value premise, at any allocation environment. -/
def Dv (A : AEnv) : HasType DD₀ [] Θ₀ ⟨Γ₀, {m}, C₀, A, ∅, ∅, A, ∅, ∅, .val (.locval m), t₀⟩ :=
  .tLoc _ _ _ _ _ _ τu τu m (by simp) (by simp [Θ₀, m]) (.nil _)

/-- The empty case, from `A` to `A'`. -/
def D₁ (A A' : AEnv) : HasType DD₀ [] Θ₀ ⟨Γ₀, {m}, C₀, A, ∅, ∅, A', ∅, ∅, e₁, t₀⟩ :=
  .tCase _ _ _ _ _ _ _ _ _ (.locval m) τu m [] t₀ (Dv A) (by simp)
    (fun K' τs h => absurd h (not_inCtors_τu K' τs)) (fun i => Fin.elim0 i)

/-- The continuation `m`. -/
def D₂ (A : AEnv) : HasType DD₀ [] Θ₀
    ⟨Function.update Γ₀ x (some t₀), {m} ∪ {m}, C₀, A, ∅, ∅, A, ∅, ∅, e₂, t₀⟩ :=
  .tLoc _ _ _ _ _ _ τu τu m (by simp) (by simp [Θ₀, m]) (.nil _)

def J₀ : Judg := ⟨Γ₀, {m}, C₀, AQ, ∅, ∅, A₀, ∅, ∅, .letE x t₀ e₁ e₂, t₀⟩

/-- The original derivation: its empty case drops `R₂`. -/
def Dorig : HasType DD₀ [] Θ₀ J₀ :=
  .tLet _ _ _ _ _ _ A₀ ∅ ∅ A₀ ∅ ∅ x τu m e₁ e₂ t₀ (D₁ AQ A₀) (D₂ A₀)

/-- The same tree with `R₂` deleted from every allocation environment. -/
def Dres : HasType DD₀ [] Θ₀ (J₀.restrict Q) :=
  .tLet _ _ _ _ _ _ (A₀.removeSet Q) ∅ ∅ (A₀.removeSet Q) ∅ ∅ x τu m e₁ e₂ t₀
    (D₁ (AQ.removeSet Q) (A₀.removeSet Q)) (D₂ (A₀.removeSet Q))

theorem corr : DNode.Corr (Judg.restrict Q) (PJudg.restrict Q) (DNode.e _ _ Dorig) (DNode.e _ _ Dres) := by
  refine DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_
  match i, h with
  | 0, _ =>
    refine DNode.Corr.of_children rfl rfl rfl fun j hj hj' => ?_
    match j, hj with
    | 0, _ => exact DNode.Corr.leaf rfl rfl rfl rfl
  | 1, _ => exact DNode.Corr.leaf rfl rfl rfl rfl

/-- `Dres` is the `Q`-restriction of `Dorig` against `M₀`. -/
theorem is_restriction : QRestriction Q M₀ ⟨_, Dres⟩ ⟨_, Dorig⟩ := by
  refine ⟨fun R hR => ?_, fun a => ?_⟩
  · simp only [Q, Finset.mem_singleton] at hR
    subst hR
    refine ⟨by simp [J₀, AQ], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [J₀, e₁, e₂, t₀, Expr.regions, Expr.locs, Expr.bareRegions, Val.locs, Pat.listLocs,
        Pat.listBareRegions, locRegions, m, R₀, R₂]
    · rintro ⟨_, _, h, -⟩; simp [J₀, Γ₀] at h
    · rintro ⟨l, hl, h⟩; simp only [J₀, Set.mem_singleton_iff] at hl; subst hl; simp [m, R₀, R₂] at h
    · rintro ⟨_, _, h, -⟩; simp [J₀, C₀] at h
    · rintro ⟨_, h, -⟩; simp [J₀] at h
    · rintro ⟨_, h, -⟩; simp [J₀] at h
    · simp [J₀, t₀, m, R₀, R₂]
    · rintro L π ⟨c, π₀, π₁, τR, τ₀, c₀, h, -⟩; simp [M₀] at h
  · obtain ⟨h₁, h₂⟩ := corr a
    cases e : (DNode.e _ _ Dres).subAt a with
    | none =>
      cases e₀ : (DNode.e _ _ Dorig).subAt a with
      | none => trivial
      | some n₀ =>
        obtain ⟨n', hn', -⟩ := h₁ n₀ e₀
        rw [e] at hn'; cases hn'
    | some n =>
      obtain ⟨n₀, hn₀⟩ := h₂ n e
      simp only [hn₀]
      obtain ⟨n', hn', hr, hj⟩ := h₁ n₀ hn₀
      rw [e] at hn'; cases hn'
      refine ⟨hr.symm, ?_⟩
      cases n₀ <;> cases n <;> simp_all [DNode.JRel, DNode.Judgment, DNode.JudgR]

/-- lem:restriction-premise without its clause-completeness hypothesis is
false. -/
theorem statement_false : ¬ RestrictionPremiseStatement DD₀ [] Θ₀ := by
  intro h
  obtain ⟨-, -, hp⟩ := h Q M₀ ⟨_, Dres⟩ ⟨_, Dorig⟩ is_restriction [] _ _ rfl rfl
  have := hp 1 _ _ (D₂ (A₀.removeSet Q)) (D₂ A₀) rfl rfl
  have hA := (this.1 R₂ (by simp [Q])).1
  simp [A₀] at hA

/-- `Dorig` is not clause-complete: lem:restriction-premise as the formalism
document states it, for a clause-complete `D₀`, does not apply to it. -/
theorem not_cc : ¬ Dorig.ClauseComplete := by
  simp [Dorig, D₁, HasType.ClauseComplete]

end SoCal.Findings.RestrictionPremise
