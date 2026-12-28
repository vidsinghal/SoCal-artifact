/-
Where `D_root` is read (lem:preservation-ap's paragraph of that name; lt and la
read it the same way). A rooted `D_step` stands, up to its `Q`-restriction, at
an actual node `J` of `D_root`: the root of the let-descendant `D₀`. `J`
carries `D_step`'s rule, subject and result, and `D_root`'s five input
components, and it lies on `D_root`'s T-Let first-premise descent (rt:descent); store well-formedness holds at `D_root`'s components, restored
from `D_step`'s by lem:inert-restore at `Q`.
-/
import SoCal.Results.PartA
import SoCal.Results.InertRestore
import SoCal.Results.PreservationLV

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A let-descendant is a node of its root, at some address. -/
theorem LetDescends.path {d root : Node Θ DD FD} (h : LetDescends Θ DD FD d root) :
    ∃ p, (DNode.e _ _ root.2).subAt p = some (DNode.e _ _ d.2) ∧ (DNode.e _ _ root.2).OnLetDescent p := by
  induction h with
  | refl => exact ⟨[], rfl, trivial⟩
  | step Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ _ ih =>
    obtain ⟨p, hp, hd⟩ := ih
    refine ⟨0 :: p, by simpa [DNode.subAt, DNode.children] using hp, rfl, rfl, fun c hc => ?_⟩
    simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc; exact hd

/-- A let-descendant reads its root's input components (lem:descent's input
part, all six). -/
theorem LetDescends.inputs_all {d root : Node Θ DD FD} (h : LetDescends Θ DD FD d root) :
    d.1.Γ = root.1.Γ ∧ d.1.Sg = root.1.Sg ∧ d.1.C = root.1.C ∧ d.1.A = root.1.A ∧
      d.1.N = root.1.N ∧ d.1.U = root.1.U := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | step Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ _ ih => exact ih

/-- The node of `D_root` a rooted `D_step` stands at, and what `D_root`'s
components give there. `Jn` has `D_step`'s rule and result location and
`D_root`'s input components; store well-formedness holds at `D_root`'s
components; `D_root` is discharged outright, so its output consumable-value set
stands at empty paths; its term keeps binder discipline. -/
theorem Rooted.node {M : MEnv} {L : Atom} {R : Region} {J : Judg} {D : HasType DD FD Θ J}
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M L R ⟨J, D⟩ Droot)
    {S : Store} (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) :
    ∃ (p : List ℕ) (Jn : DNode DD FD), (DNode.e _ _ Droot.2).subAt p = some Jn ∧
      Jn.rule = (DNode.e _ J D).rule ∧ Jn.resLoc = J.t.loc ∧
      (Jn.inSg = Droot.1.Sg ∧ Jn.inC = Droot.1.C ∧ Jn.inA = Droot.1.A ∧ Jn.inN = Droot.1.N ∧
        Jn.inU = Droot.1.U) ∧
      J.Sg = Droot.1.Sg ∧ J.C = Droot.1.C ∧ J.N = Droot.1.N ∧ J.U = Droot.1.U ∧
      (∀ R', (Droot.1.A R').isSome → R' ∉ J.e.regions → (J.A R').isSome ∨ Droot.1.A R' = some .unstarted) ∧
      (∀ ρ E, AObs DD Θ J.A ρ (.loc E) ↔ AObs DD Θ Droot.1.A ρ (.loc E)) ∧
      StoreWF DD Θ Droot.1.Sg Droot.1.C Droot.1.A Droot.1.N Droot.1.U M S ∧
      (∀ l ∈ Droot.1.U', l.pos.path = []) ∧ SinglyBound Droot.1.e FD L R ∧
      ∃ (J₀ : Judg) (D₀ : HasType DD FD Θ J₀), Jn = DNode.e _ J₀ D₀ ∧ J₀.e = J.e ∧ J₀.t = J.t ∧
        J₀.U = J.U ∧ (DNode.e _ _ Droot.2).OnLetDescent p := by
  obtain ⟨D₀, Q, hd, hq, hdis, hsb⟩ := hrt
  obtain ⟨p, hp, hpd⟩ := hd.path
  obtain ⟨-, hSg, hC, hA, hN, hU⟩ := hd.inputs_all
  have hJ : J = D₀.1.restrict Q := hq.root
  have hr := hq.node (a := []) rfl rfl
  subst hJ
  have hQ := hq.1
  -- `D_root`'s allocation environment is `D_step`'s with `Q`'s keys restored
  have hAr : Droot.1.A = (D₀.1.restrict Q).A.restoreSet Q := by
    funext R'
    simp only [AEnv.restoreSet, Judg.restrict, AEnv.removeSet]
    by_cases h : R' ∈ Q
    · simp only [h, ↓reduceIte]; rw [← hA]; exact (hQ R' h).1
    · simp only [h, ↓reduceIte]; rw [hA]
  have hnone : ∀ R' ∈ Q, (D₀.1.restrict Q).A R' = none := fun R' h => by
    simp [Judg.restrict, AEnv.removeSet, h]
  refine ⟨p, _, hp, hr.1.symm, ?_, ⟨hSg, hC, hA, hN, hU⟩, ?_, ?_, ?_, ?_, fun R' hR' hne => ?_,
    fun ρ E => ?_, ?_, fun l hl => hdis.2 l hl, hsb, D₀.1, D₀.2, rfl, rfl, rfl, rfl, hpd⟩
  · simp [DNode.resLoc, Judg.restrict]
  · exact hSg
  · exact hC
  · exact hN
  · exact hU
  · by_cases h : R' ∈ Q
    · exact Or.inr (by rw [← hA]; exact (hQ R' h).1)
    · left; rw [hAr] at hR'; simpa [AEnv.restoreSet, h] using hR'
  · rw [hAr]; exact (aobs_restore_loc hnone).symm
  · rw [hAr, ← hSg, ← hC, ← hN, ← hU]
    exact lem_inert_restore hswf hnone fun R' h Lx π _ => (hQ R' h).2.2.2.2.2.2.2.2 Lx π

end SoCal
