/-
The allocation sort (gr:environments-ap: a family stands at a region `Θ`
types and is defined exactly on that type's paths; `AEnv.WF`), where the
development reads it.

It is a condition on the objects a *configuration* carries (`Sorts`, part of
`CfgWF`). A generalized preservation lemma reaches its `D_step` through
`Rooted`: a `Q`-restriction of a let-descendant of `D_root`. So the sort is
asked of `D_root`'s input allocation environment, which the configuration
supplies and the core/let recursion keeps (it recurs at the same `D_root`),
and it is carried to `D_step` here. It is kept by region removal (inert
restriction, lem:strengthen-a), by unstarted insertion (T-LetRegion, the
`+Q'` restoration of lem:preservation-le), by atom renaming and by a fresh
region renaming, and along a derivation (`HasType.awf_out`). It is not kept by
a location substitution whose target region is new (`Aσ` then holds at the
target region a family defined only below the target position): no statement
asks for it at such an intermediate derivation.
-/
import SoCal.Results.RootedKeyed

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem AEnv.WF.removeSet {A : AEnv} (h : AEnv.WF DD Θ A) (Q : Finset Region) :
    AEnv.WF DD Θ (A.removeSet Q) := by
  intro R F hR
  simp only [AEnv.removeSet] at hR
  split_ifs at hR
  exact h R F hR

theorem AEnv.WF.atomRen {A : AEnv} (h : AEnv.WF DD Θ A) (L Lf : Atom) :
    AEnv.WF DD Θ (AtomRen.aenv L Lf A) := by
  intro R F hR
  simp only [AtomRen.aenv, Option.map_eq_some_iff] at hR
  obtain ⟨st, hst, he⟩ := hR
  cases st with
  | unstarted => simp [AtomRen.astate] at he
  | started G =>
    simp only [AtomRen.astate, AState.started.injEq] at he
    subst he
    obtain ⟨τ, hθ, hG⟩ := h R G hst
    exact ⟨τ, hθ, fun π => by simpa using hG π⟩

/-- A region renaming to a region `A` does not key, at the region typing
environment that gains the fresh region at the renamed one's type. -/
theorem AEnv.WF.regRen {A : AEnv} (h : AEnv.WF DD Θ A) {R Rf : Region} (hRf : A Rf = none) :
    AEnv.WF DD (RegRen.theta R Rf Θ) (RegRen.aenv R Rf A) := by
  intro R' F hR'
  simp only [RegRen.aenv, mapKeys] at hR'
  split_ifs at hR' with hex
  · have hspec := Classical.choose_spec hex
    generalize Classical.choose hex = a at hspec hR'
    obtain ⟨ha, hsome⟩ := hspec
    obtain ⟨τ, hθ, hF⟩ := h a F (by simpa using hR')
    refine ⟨τ, ?_, hF⟩
    by_cases haR : a = R
    · have : R' = Rf := by rw [← ha, haR]; simp [Region.rename]
      subst this; rw [← haR]; simp [RegRen.theta, hθ]
    · have hR'a : R' = a := by rw [← ha]; simp [Region.rename, haR]
      have hne : R' ≠ Rf := by
        rintro rfl; rw [hR'a] at hRf; rw [hRf] at hsome; simp at hsome
      simp only [RegRen.theta, Function.update_of_ne hne]; rw [hR'a]; exact hθ

/-- `D_step`'s input allocation environment is of its sort when `D_root`'s is. -/
theorem Rooted.awf {M : MEnv} {L : Atom} {R : Region} {Dstep Droot : Node Θ DD FD}
    (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M L R Dstep Droot)
    (h : AEnv.WF DD Θ Droot.1.A) : AEnv.WF DD Θ Dstep.1.A := by
  obtain ⟨D₀, Q, hd, hq, -, -⟩ := hrt
  rw [hq.root]
  simp only [Judg.restrict]
  rw [hd.inputs.1]
  exact h.removeSet Q

end SoCal
