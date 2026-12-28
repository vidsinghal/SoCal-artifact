/-
cor:rooted-nursery-keyed, the cross reading of its consequence: `A` and `A_o` are both defined at every position that either `N` or
`N_o` holds a location at.

The core is `N_o ⊆ N` at a rooted node. By the census (`HasType.pendingCensus`),
a member of `N_o` stands in `N` or on an atom the subject binds. Under the
uniqueness of the subject's atom binders, which `SinglyBound` on `D_root`'s term
gives down the let-descent, no member of `N_o` stands on a bound atom
(`HasType.boundNotPending`). A `letloc` binder's `⟨L,ρ⟩ ∉ N''` premise, with
T-DataConstructor's `hbelow` and T-App's family subtraction, retires the family
it seeded. So `regions(N_o) ⊆ regions(N) ⊆ regions(A)`. The other half is
`regions(A) ⊆ regions(A_o)` (`lem_aenv_domain_grows`).
-/
import SoCal.Results.RootedKeyed
import SoCal.Results.PendingOut
import SoCal.Results.AllocDomain

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A let-descendant's atom binders are among its root's, in order. -/
theorem LetDescends.atomBinders_sublist {d root : Node Θ DD FD} (h : LetDescends Θ DD FD d root) :
    (d.1.e.atomBinders.map Prod.fst).Sublist (root.1.e.atomBinders.map Prod.fst) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ _ ih =>
    simp only [Expr.atomBinders, List.map_append]
    exact ih.trans (List.sublist_append_left _ _)

/-- At a rooted node, the output pending-location set is contained in the input
one. -/
theorem Rooted.pending_out_sub {M : MEnv} {L : Atom} {R : Region} {Dstep Droot : Node Θ DD FD}
    (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M L R Dstep Droot) (hcc : Droot.2.ClauseComplete) :
    Dstep.1.N' ⊆ Dstep.1.N := by
  obtain ⟨D₀, Q, hd, hq, -, hsb⟩ := hrt
  have hccs : Dstep.2.ClauseComplete := HasType.cc_of_shape hq.shape (hd.clauseComplete hcc)
  have hnd₀ : (Droot.1.e.atomBinders.map Prod.fst).Nodup :=
    (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have he : Dstep.1.e = D₀.1.e := by rw [hq.root]; rfl
  have hnd : (Dstep.1.e.atomBinders.map Prod.fst).Nodup := by
    rw [he]; exact hnd₀.sublist hd.atomBinders_sublist
  intro l hl
  rcases Dstep.2.pendingCensus hccs l hl with h | h
  · exact h
  · exact absurd h (Dstep.2.boundNotPending hccs hnd l hl)

/-- cor:rooted-nursery-keyed, the cross reading of its consequence. Let
`D_step ⊑^M_rt D_root` with `D_root` clause-complete, and `A` of its sort
(`AEnv.WF`). Then `A` is defined at every position of `paths(τ_R)` that `N_o`
holds a location at, and `A_o` at every such position that `N` holds a
location at. With `cor_rooted_nursery_keyed`'s pairwise reading, `A` and `A_o`
are both defined at every position either `N` or `N_o` holds a location at. -/
theorem cor_rooted_nursery_keyed_cross {M : MEnv} {L : Atom} {R : Region} {Dstep Droot : Node Θ DD FD}
    (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M L R Dstep Droot) (hcc : Droot.2.ClauseComplete) :
    AEnv.WF DD Θ Dstep.1.A →
      (∀ l ∈ Dstep.1.N', RegPath DD Θ l.pos.region l.pos.path → ∃ o, AObs DD Θ Dstep.1.A l.pos o) ∧
      (∀ l ∈ Dstep.1.N, RegPath DD Θ l.pos.region l.pos.path → ∃ o, AObs DD Θ Dstep.1.A' l.pos o) := by
  intro hwf
  have hin := (cor_rooted_nursery_keyed hrt hcc).1
  have hsub := hrt.pending_out_sub hcc
  obtain ⟨D₀, Q, hd, hq, -, -⟩ := hrt
  have hccs : Dstep.2.ClauseComplete := HasType.cc_of_shape hq.shape (hd.clauseComplete hcc)
  have hgrow := (lem_aenv_domain_grows Dstep.2 hccs).1
  refine ⟨fun l hl hp => AObs.defined hwf (hin ⟨l, hsub hl, rfl⟩) hp,
    fun l hl hp => AObs.defined (Dstep.2.awf_out hccs hwf) (hgrow (hin ⟨l, hl, rfl⟩)) hp⟩

end SoCal
