/-
This module shows that lem:world-weaken's adequacy hypothesis (`Θ` adequate for
`J`) is consumed by the allocation-well-formedness case. Without it,
allocation well-formedness is not preserved by extending `Θ`: at a region `R ∉ dom Θ` that `A` holds unstarted, item awf:unstarted is
vacuous under `Θ` (the region has no path), but under `Θ' = Θ[R ↦ τ]` it asks
`M` to resolve nothing at `R.ε`, and a key of `M` there resolves.

The formalism document states the lemma with adequacy, whose coverage puts
every region of `A` and `M` in `dom Θ`, and in that form it holds
(`lem_world_weaken`, SoCal/Results/WorldWeaken). T-FunctionDef and T-Program
likewise read `Θ` at the functions' result regions (`bootA`, `rootFamily`), where adequacy's root agreement is used.
-/
import SoCal.Results.WorldWeaken

namespace SoCal.Findings.WorldWeaken

def R : Region := ⟨0⟩
def τ : Ty := ⟨0⟩
def Lx : Atom := ⟨0⟩
def Θ₀ : Theta := fun _ => none
def Θ₁ : Theta := fun R' => if R' = R then some τ else none
def A : AEnv := fun R' => if R' = R then some .unstarted else none
def c : Cursor := .mk 0 fun _ => none
def M : MEnv := fun l => if l = ⟨Lx, ⟨R, []⟩⟩ then some c else none

theorem le : ThetaLe Θ₀ Θ₁ := by intro R' τ' h; simp [Θ₀] at h

/-- Allocation well-formedness holds under `Θ₀`. -/
theorem wf₀ (DD : Decls) : AllocWF DD Θ₀ [] M A ∅ := by
  refine ⟨fun R' _ Lx' π hp => ?_, fun ρ hρ E hE => ?_⟩
  · obtain ⟨τ', h, -⟩ := hp; simp [Θ₀] at h
  · obtain ⟨-, τ', h, -⟩ := hρ; simp [Θ₀] at h

/-- ... and fails under `Θ₁ ⊒ Θ₀`. -/
theorem not_wf₁ (DD : Decls) : ¬ AllocWF DD Θ₁ [] M A ∅ := by
  rintro ⟨h₁, -⟩
  refine h₁ R (by simp [A]) Lx [] ⟨τ, by simp [Θ₁], .nil _⟩
    ⟨c, [], [], τ, τ, c, by simp [M], rfl, by simp [Θ₁], .nil _, .nil _, rfl⟩

/-- Hence the adequacy hypothesis of lem:world-weaken is consumed: dropping it
makes the allocation-well-formedness case false. -/
theorem adequacy_needed (DD : Decls) :
    ∃ (Θ Θ' : Theta) (S : Store) (M' : MEnv) (A' : AEnv) (N : LocSet),
      ThetaLe Θ Θ' ∧ AllocWF DD Θ S M' A' N ∧ ¬ AllocWF DD Θ' S M' A' N :=
  ⟨Θ₀, Θ₁, [], M, A, ∅, le, wf₀ DD, not_wf₁ DD⟩

end SoCal.Findings.WorldWeaken
