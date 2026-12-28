/-
This module shows that lem:field-projection without the hypothesis that `M` is
defined at `E` and at `L_x^{R.π}` is false. The lemma concludes the equation
`π(M(E), (K,j)) = M(L_x^{R.π})`, and under def:aenv-core's convention an
equation between partial terms asserts that both sides are defined; without
that hypothesis nothing makes `M` defined at `E` or at `L_x^{R.π}`.

Counterexample: `C = ∅`, `M = ∅`, `S` empty, one region `R₀ : T`, and
`A(R₀.ε) = L_x^{R₀.ε}`. So `E = L_x^{R₀.ε}` is its own chain root, by the
empty sequence, and `N = {L_x^{R₀.(K,j)}}`. Every hypothesis holds, but
`M(E)` is undefined.

The formalism document states the lemma with that definedness hypothesis,
which every caller supplies; `lem_field_projection` (SoCal/Results/Cursor)
proves it, concluding definedness and the equation.
-/
import SoCal.Results.Cursor

namespace SoCal.Findings.FieldProjection

/-- lem:field-projection without the definedness hypothesis on `M`: its other
hypotheses, and its conclusion read as def:aenv-core reads an equation between
partial terms (both sides defined, and equal). -/
def Statement (DD : Decls) (Θ : Theta) : Prop :=
  ∀ (S : Store), WriteOnce S → ∀ (C : CEnv) (A : AEnv) (N : LocSet) (M : MEnv),
    MEnv.WF DD Θ M → CReal DD Θ S C M → ∀ (ρ₀ : Pos) (K : Con) (j : ℕ) (E : Loc),
    AObs DD Θ A ρ₀ (.loc E) → ∀ (Lx : Atom), ChainRoot C E ⟨Lx, ρ₀⟩ →
    (∃ (k : ℕ) (ls : ℕ → Atom), ls 0 = Lx ∧ ls k = E.atom ∧
      ∀ i, 1 ≤ i → i ≤ k → ∃ ki t, ki < j ∧ C ⟨ls i, ρ₀⟩ = some (.advField ⟨ls (i - 1), ρ₀⟩ K ki t)) →
    (⟨Lx, ρ₀.child ⟨K, j⟩⟩ : Loc) ∈ N → E.pos = ρ₀ →
    ∃ cE cx, MRes DD Θ M E cE ∧ MRes DD Θ M ⟨Lx, ρ₀.child ⟨K, j⟩⟩ cx ∧ cE.proj [⟨K, j⟩] = some cx

def T : Ty := ⟨0⟩
def R₀ : Region := ⟨0⟩
def Lx : Atom := ⟨0⟩
def K : Con := ⟨0⟩
def ρ₀ : Pos := ⟨R₀, []⟩
def E : Loc := ⟨Lx, ρ₀⟩
def Θ₀ : Theta := fun r => if r = R₀ then some T else none
def A₀ : AEnv := fun r => if r = R₀ then some (.started fun π => if π = [] then some Lx else none) else none
def M₀ : MEnv := fun _ => none
def C₀ : CEnv := fun _ => none

theorem wf_M₀ : MEnv.WF [] Θ₀ M₀ :=
  ⟨by simp [MapFinite, M₀], fun _ _ h => by simp [M₀] at h, fun _ _ h => by simp [M₀] at h⟩

theorem creal_C₀ : CReal [] Θ₀ [] C₀ M₀ := fun _ _ h => by simp [C₀] at h

theorem aobs_E : AObs [] Θ₀ A₀ ρ₀ (.loc E) :=
  ⟨⟨T, by simp [Θ₀, ρ₀], .nil _⟩, Or.inr ⟨fun π => if π = [] then some Lx else none, Lx, by simp [A₀, ρ₀], by simp [ρ₀], rfl⟩⟩

theorem root_E : ChainRoot C₀ E ⟨Lx, ρ₀⟩ :=
  ⟨rfl, fun ⟨_, h, _⟩ => by simp [C₀] at h, 0, fun _ => Lx, rfl, rfl, fun i h1 h2 => by omega⟩

theorem not_mres {l : Loc} {c : Cursor} : ¬ MRes [] Θ₀ M₀ l c := by
  rintro ⟨_, _, _, _, _, h, -⟩; simp [M₀] at h

/-- lem:field-projection without the definedness hypothesis on `M` is false. -/
theorem statement_false : ¬ Statement [] Θ₀ := by
  intro h
  obtain ⟨cE, -, hE, -⟩ := h [] List.nodup_nil C₀ A₀ {⟨Lx, ρ₀.child ⟨K, 0⟩⟩} M₀ wf_M₀ creal_C₀ ρ₀ K 0 E
    aobs_E Lx root_E ⟨0, fun _ => Lx, rfl, rfl, fun i h1 h2 => by omega⟩ rfl rfl
  exact not_mres hE

end SoCal.Findings.FieldProjection
