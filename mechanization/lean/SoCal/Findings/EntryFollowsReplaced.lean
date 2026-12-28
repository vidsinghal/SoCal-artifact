/-
This module shows that a literal reading of lem:entry-follows' second bullet
is false. Read of the replaced location ("its own where-clause removes the
replaced location from its output pending-location set"), the bullet fails for
a constructor with self-recursive fields. The formalism document states the
bullet of the installed location, the rule's destination, and in that form it
holds (`StepFacts`; `lem_entry_follows`, SoCal/Results/EntryFollows).

Counterexample: declarations `T = Nil | Cons T` (BootstrapFresh's), `Θ = {Rs ↦ T}`,
`ρ = Rs.ε`. One T-DataConstructor building `Cons` at destination `Ls^ρ`, its one
self-recursive field at the chain location `L₃^ρ`, with
`Σ = U = {L₃^ρ}`, `N = {Ls^ρ, L₃^ρ}`, `C = {L₃^ρ ↦ advanceTags Ls^ρ Cons}` and
`A(ρ) = L₃^ρ`. The rule's replacement at `ρ` itself (def:aenv-replacement's
second production) replaces `L₃^ρ` by the destination `Ls^ρ`. The where-clause
removes `Ls^ρ` from `N`, and `L₃^ρ` from `U`, not from `N`: the replaced entry
stays in the output pending-location set.
-/
import SoCal.Findings.BootstrapFresh
import SoCal.Results.EntryFollows

namespace SoCal.Findings.EntryFollowsReplaced

open SoCal.Findings.BootstrapFresh

/-- The bullet at `R.π` itself, read of the replaced entry: a T-DataConstructor
standing at the replaced position removes the replaced location from its output
pending-location set. -/
def Statement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  ∀ {J : Judg} (D : HasType DD FD Θ J), D.ClauseComplete → (DNode.e _ J D).rule = .tData →
    ∀ (ρ : Pos) (l' l : Loc), RepBy ρ l' l (DNode.e _ J D) → (DNode.e _ J D).resLoc = l →
      l' ∉ (DNode.e _ J D).outN

def Θe : Theta := fun r => if r = Rs then some T else none
def Fe : Path → Option Atom := fun π => if π = [] then some L3 else none
def Ae : AEnv := fun r => if r = Rs then some (.started Fe) else none
def Ce : CEnv := fun l => if l = ⟨L3, ρs⟩ then some (.advTags ⟨Ls, ρs⟩ Cons) else none
def Ne : LocSet := {⟨Ls, ρs⟩, ⟨L3, ρs⟩}
def Se : LocSet := {⟨L3, ρs⟩}

theorem hΘ : Θe ρs.region = some T := by simp [Θe, ρs]

theorem hAe : AObs DD₃ Θe Ae ρs (.loc ⟨L3, ρs⟩) :=
  ⟨⟨T, hΘ, .nil _⟩, Or.inr ⟨Fe, L3, by simp [Ae, ρs], by simp [Fe, ρs], rfl⟩⟩

/-- The constructor at its own chain location's entry. -/
noncomputable def Dc : HasType DD₃ [] Θe
    ⟨fun _ => none, Se, Ce, Ae, Ne, Se,
      Ae.set ρs.region (.started (famDescUpdate DD₃ Θe Fe ρs.region ρs.path Ls)),
      ((Ne \ ({⟨Ls, ρs⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [T] T ∧ l = ⟨(fun _ => Ls) j, ρs⟩}) \
        {l | l.atom = Ls ∧ l.pos.region = ρs.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD₃ T (κ :: π') ∧ κ.con ≠ Cons ∧ l.pos.path = ρs.path ++ κ :: π'},
      ((Se \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [T] T ∧ l = ⟨Ls, ρs.child ⟨Cons, j⟩⟩}) \
          {l | ∃ t, t < [T].length - numFactored [T] T ∧ l = ⟨(fun _ => L3) t, ρs⟩}) ∪ {⟨Ls, ρs⟩},
      .datacon Cons ⟨Ls, ρs⟩ [.locval ⟨L3, ρs⟩], ⟨T, ⟨Ls, ρs⟩⟩⟩ :=
  .tData _ _ _ _ _ _ Cons Ls ρs [.locval ⟨L3, ρs⟩] T T [T] (fun _ => Ls) (fun _ => L3) Fe
    inCtors_Cons hΘ (.nil _) rfl rfl
    (fun j h1 h2 => by rw [numFactored_T] at h2; omega)
    (fun _ => by simp [Ce, numFactored_T])
    (fun k h1 h2 => by rw [numFactored_T] at h2; simp at h2; omega)
    (by simp [Ne])
    (fun ⟨le, h, hadv⟩ => by simp [Ce, ρs, Ls, L3] at h)
    (fun j h1 h2 => by rw [numFactored_T] at h2; omega)
    (fun π' h hne => absurd (pathOf_T.1 h) hne)
    ⟨fun _ => hAe, fun h => by rw [numFactored_T] at h; simp at h⟩
    (fun j h1 h2 => by rw [numFactored_T] at h2; omega)
    (fun t ht => by simp [Se])
    (by simp [Ae, ρs])
    (fun j => Fin.elim0 (by simpa [numFactored_T] using j))
    (fun t => match t with
      | ⟨0, _⟩ => .tLoc _ _ _ _ _ _ T T ⟨L3, ρs⟩ (by simp [Se]) hΘ (.nil _))

theorem cc : Dc.ClauseComplete :=
  ⟨fun j => Fin.elim0 (by simpa [numFactored_T] using j), fun t => match t with | ⟨0, _⟩ => trivial⟩

/-- The literal reading of the bullet is false. -/
theorem statement_false : ¬ Statement DD₃ [] Θe := by
  intro h
  apply h Dc cc rfl ρs ⟨L3, ρs⟩ ⟨Ls, ρs⟩ (Or.inl ⟨rfl, rfl, hAe⟩) rfl
  simp [DNode.outN, Ne, Ls, L3, ρs]

/-- Read of the installed location, the bullet holds here: the destination
leaves the output pending-location set (as `StepFacts` states it in general). -/
theorem installed_removed : (⟨Ls, ρs⟩ : Loc) ∉ (DNode.e _ _ Dc).outN := by
  simp [DNode.outN]

end SoCal.Findings.EntryFollowsReplaced
