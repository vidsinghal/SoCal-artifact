/-
This module shows that lem:transport with an avoidance hypothesis that reads
the entries `q ↦ A₁(q)` at positions only is false: a region `A₁` keys without
a position escapes it.

A region `R ∉ dom Θ` has no position (`paths(τ_R)` needs `τ_R`), so an
unstarted key `R ↦ φ` of `A₁` contributes no entry: agreement and avoidance say
nothing about it. T-LetRegion's freshness premise reads the region keys of `A`
(def:fresh-core: a region occurs "in a key of `A`"), and fails under `A₁` at a
`letregion R` of `e`.

Counterexample (the declarations and `Θ` of `Findings.RenameAtom`, `R₃ ∉ dom Θ`):
`e = letregion R₃ : τu in m` at inputs `∅; {m}; ∅; ∅; ∅; ∅`, and `A₁ = [R₃ ↦ φ]`.
`MustAgree` of the derivation is empty, `A₁` has no entry, and `Δ_N = ∅`; but no
derivation of `e` at `A₁` exists. The derivation's outputs are masked at `R₃`,
and `Θ₀ R₃ = none` discharges T-LetRegion's premise `R ∉ dom Θ`.

The formalism document's avoidance hypothesis also asks every region `A₁` keys
and `A` does not to avoid `e`; that region-key hypothesis fails here
(`repaired_hyp_fails`), and `lem_transport` (SoCal/Results/Transport) proves
the lemma with it.
-/
import SoCal.Results.Transport

namespace SoCal.Findings.Transport

open SoCal.Findings.RenameAtom

/-- lem:transport with avoidance read at positions only (derivation part of the
conclusion). T-LetLoc-After's `∉ N` premise is carried by restriction (5),
`HasType.absent`, not by the position-level restriction (3); the counterexample
has `Δ_N = ∅`, so neither restriction bears on it. -/
def Statement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  WfDecl DD → ∀ (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (A' : AEnv) (N' U' : LocSet)
    (e : Expr) (t : LTy) (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩), D.ClauseComplete →
    ∀ A₁ : AEnv, AEnv.WF DD Θ A₁ →
    (∀ q ∈ D.mustAgree, ∃ o, AObs DD Θ A q o ∧ AObs DD Θ A₁ q o) →
    TAvoidEntries (DD := DD) (Θ := Θ) A A₁ e.atomBinders e.regionBinders →
    ∀ ΔN : LocSet, (∀ l ∈ ΔN, l ∉ D.subtracted) → (∀ l ∈ ΔN, l.pos ∉ D.occupied) →
      (∀ l ∈ ΔN, l.Avoids e) → (∀ l ∈ ΔN, l ∉ D.absent) →
      ∃ A₁', Nonempty (HasType DD FD Θ ⟨Γ, Sg, C, A₁, N ∪ ΔN, U, A₁', N' ∪ ΔN, U', e, t⟩)

def R₃ : Region := ⟨9⟩
def Aᵣ : AEnv := A₀.insertUnstarted R₃
def e₃ : Expr := .letregion R₃ τu (.val (.locval m))

theorem Θ₀_R₃ : Θ₀ R₃ = none := by simp [Θ₀, R₃, R₀, R₁]

/-- The derivation at the empty allocation environment. -/
def D₀ : HasType DD₀ [] Θ₀ ⟨Γ₀, {m}, C₀, A₀, ∅, ∅, Aᵣ.remove R₃, ∅,
    {l | l ∈ (∅ : LocSet) ∧ l.pos.region ≠ R₃}, e₃, ⟨τu, m⟩⟩ :=
  .tRegion _ _ _ _ _ _ _ _ _ R₃ τu _ _ Θ₀_R₃
    ⟨by rintro ⟨_, _, h, -⟩; simp [Γ₀] at h,
     by rintro ⟨l, hl, h⟩; simp only [Set.mem_singleton_iff] at hl; subst hl; simp [m, R₀, R₃] at h,
     by rintro ⟨_, _, h, -⟩; simp [C₀] at h,
     by simp [AEnv.regionsOcc, A₀],
     by rintro ⟨_, h, -⟩; simp at h,
     by rintro ⟨_, h, -⟩; simp at h⟩
    (.tLoc _ _ _ _ _ _ τu τu m (by simp) (by simp [Θ₀, m, R₀, R₃]) (.nil _))
    (by simp [m, R₀, R₃]) (by simp) (by simp)

/-- lem:transport with avoidance read at positions only is false. -/
theorem statement_false : ¬ Statement DD₀ [] Θ₀ := by
  intro h
  obtain ⟨A₁', ⟨D'⟩⟩ := h wfDecl_DD₀ _ _ _ _ _ _ _ _ _ _ _ D₀ trivial Aᵣ
    (fun R F (hF : Aᵣ R = some (.started F)) => by
      by_cases e : R = R₃
      · subst e; simp [Aᵣ, AEnv.insertUnstarted] at hF
      · simp [Aᵣ, AEnv.insertUnstarted, Function.update_of_ne e, A₀] at hF)
    (fun q (hq : q ∈ D₀.mustAgree) => by simp [D₀, HasType.mustAgree] at hq)
    (fun q o (hq : AObs DD₀ Θ₀ Aᵣ q o) _ => by
      exfalso
      obtain ⟨⟨τ', hτ', -⟩, -⟩ := id hq
      by_cases e : q.region = R₃
      · rw [e, Θ₀_R₃] at hτ'; cases hτ'
      · obtain ⟨_, ⟨h, _⟩ | ⟨_, _, h, _⟩⟩ := hq
        · unfold Aᵣ AEnv.insertUnstarted at h; rw [Function.update_of_ne e] at h; simp [A₀] at h
        · unfold Aᵣ AEnv.insertUnstarted at h; rw [Function.update_of_ne e] at h; simp [A₀] at h)
    ∅ (by simp) (by simp) (by simp) (by simp)
  -- the only rule concluding at `letregion` asks `R₃` fresh for `Aᵣ`
  have key : ∀ {J : Judg} (D : HasType DD₀ [] Θ₀ J), J.e = e₃ → J.A = Aᵣ → False := by
    intro J D he hA
    cases D with
    | tRegion _ _ _ _ _ _ _ _ _ R _ _ _ _ hfresh =>
      simp only [e₃, Expr.letregion.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      simp only at hA
      subst hA
      exact hfresh.2.2.2.1 (by simp [AEnv.regionsOcc, Aᵣ, AEnv.insertUnstarted])
    | _ => simp [e₃] at he
  exact key D' rfl rfl

/-- The region-key hypothesis of the formalism document's lem:transport fails
at this `Aᵣ`. -/
theorem repaired_hyp_fails : ¬ ∀ R, (Aᵣ R).isSome → A₀ R = none → R ∉ e₃.boundRegions := by
  intro h
  exact h R₃ (by simp [Aᵣ, AEnv.insertUnstarted]) (by simp [A₀])
    (by simp [e₃, Expr.boundRegions, Expr.regionBinders])

end SoCal.Findings.Transport
