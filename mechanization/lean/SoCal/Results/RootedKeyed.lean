/-
cor:rooted-nursery-keyed: a rooted derivation keys every region its pending
locations stand in.
-/
import SoCal.Results.UnkeyedPending
import SoCal.Results.Restriction
import SoCal.Adequacy.Finite

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A `Q`-restriction has the restricted derivation's shape. -/
theorem QRestriction.shape {Q : Finset Region} {M : MEnv} {D D₀ : Node Θ DD FD}
    (h : QRestriction Q M D D₀) : DNode.Shape (DNode.e _ _ D₀.2) (DNode.e _ _ D.2) := by
  intro a
  have ha := h.2 a
  refine ⟨fun m hm => ?_, fun m' hm' => ?_⟩
  · cases hD : (DNode.e _ _ D.2).subAt a with
    | none => rw [hD, hm] at ha; exact ha.elim
    | some m' => rw [hD, hm] at ha; exact ⟨m', rfl, Or.inl ha.1.symm⟩
  · cases hD₀ : (DNode.e _ _ D₀.2).subAt a with
    | none => rw [hm', hD₀] at ha; exact ha.elim
    | some m => exact ⟨m, rfl⟩

/-- A let-descendant reads its root's six inputs (lem:descent's input part). -/
theorem LetDescends.inputs {d root : Node Θ DD FD} (h : LetDescends Θ DD FD d root) :
    d.1.A = root.1.A ∧ d.1.N = root.1.N := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ _ ih => exact ih

/-- At a keyed region, a well-sorted allocation environment answers at every
path of the region's type (def:aenv-core). -/
theorem AObs.defined {A : AEnv} (hwf : AEnv.WF DD Θ A) {ρ : Pos} (hk : (A ρ.region).isSome)
    (hp : RegPath DD Θ ρ.region ρ.path) : ∃ o, AObs DD Θ A ρ o := by
  cases hA : A ρ.region with
  | none => simp [hA] at hk
  | some st =>
    cases st with
    | unstarted => exact ⟨.phi, hp, Or.inl ⟨hA, rfl⟩⟩
    | started F =>
      obtain ⟨τ, hθ, hF⟩ := hwf _ F hA
      obtain ⟨τ', hθ', hpo⟩ := hp
      rw [hθ] at hθ'; cases hθ'
      obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 ((hF ρ.path).2 hpo)
      exact ⟨.loc ⟨L, ρ⟩, ⟨τ, hθ, hpo⟩, Or.inr ⟨F, L, hA, hL, rfl⟩⟩

/-- cor:rooted-nursery-keyed (A rooted derivation keys every region its
pending locations stand in). Let `D_step ⊑^M_rt D_root` with `D_root`
clause-complete. Then `regions(N) ⊆ regions(A)` and
`regions(N_o) ⊆ regions(A_o)`. Consequently, where `A` is of its sort
(`AEnv.WF`, a sort condition of the representation), `A` and `A_o` are
defined at every position of `paths(τ_R)` that `N`, respectively `N_o`, holds a
location at. (`⊢wfdecl` is not needed: stronger.) -/
theorem cor_rooted_nursery_keyed {M : MEnv} {L : Atom} {R : Region} {Dstep Droot : Node Θ DD FD}
    (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M L R Dstep Droot) (hcc : Droot.2.ClauseComplete) :
    LocSet.regions Dstep.1.N ⊆ Dstep.1.A.regions ∧ LocSet.regions Dstep.1.N' ⊆ Dstep.1.A'.regions ∧
    (AEnv.WF DD Θ Dstep.1.A →
      (∀ l ∈ Dstep.1.N, RegPath DD Θ l.pos.region l.pos.path → ∃ o, AObs DD Θ Dstep.1.A l.pos o) ∧
      (∀ l ∈ Dstep.1.N', RegPath DD Θ l.pos.region l.pos.path → ∃ o, AObs DD Θ Dstep.1.A' l.pos o)) := by
  obtain ⟨D₀, Q, hd, hq, hdis, -⟩ := hrt
  have hroot : LocSet.regions Droot.1.N ⊆ Droot.1.A.regions := by
    rintro R' ⟨l, hl, rfl⟩
    by_contra hk
    exact cor_unkeyed_not_settled Droot.2 hcc ⟨l, hl, hk⟩ hdis
  obtain ⟨hA₀, hN₀⟩ := hd.inputs
  have hJ := hq.root
  have hccs : Dstep.2.ClauseComplete := HasType.cc_of_shape hq.shape (hd.clauseComplete hcc)
  have hin : LocSet.regions Dstep.1.N ⊆ Dstep.1.A.regions := by
    rintro R' ⟨l, hl, rfl⟩
    rw [hJ] at hl ⊢
    simp only [Judg.restrict] at hl ⊢
    have hQ : l.pos.region ∉ Q := fun hQ => (hq.1 _ hQ).2.2.2.2.2.1 ⟨l, hl, rfl⟩
    have hk : l.pos.region ∈ D₀.1.A.regions := by
      rw [hA₀]; rw [hN₀] at hl; exact hroot ⟨l, hl, rfl⟩
    simpa [AEnv.regions, AEnv.removeSet, hQ] using hk
  have hout := Dstep.2.keyed_out hccs hin
  refine ⟨hin, hout, fun hwf => ⟨fun l hl hp => AObs.defined hwf (hin ⟨l, hl, rfl⟩) hp,
    fun l hl hp => AObs.defined (Dstep.2.awf_out hccs hwf) (hout ⟨l, hl, rfl⟩) hp⟩⟩

end SoCal
