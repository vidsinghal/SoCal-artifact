/-
lem:weaken-u: weakening the consumable-value set.
-/
import SoCal.DerivDefs
import SoCal.Results.ShapeCore
import SoCal.Results.OutputAtoms

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A location avoids a clause: no binder of the clause (its annotations'
atoms, its branch's `letloc`, clause and `letregion` binders) binds its atom or
its region (def:avoids, at a clause). -/
def Loc.AvoidsPat (l : Loc) (p : Pat) : Prop :=
  l.atom ∉ p.atomBinders.map Prod.fst ∧ l.pos.region ∉ p.regionBinders.map Prod.fst

theorem AtomFreshEnvs.union_U {a : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U V : LocSet} (h : AtomFreshEnvs a Γ Sg C A N U) (hV : ∀ l ∈ V, l.atom ≠ a) :
    AtomFreshEnvs a Γ Sg C A N (U ∪ V) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun ha => ?_⟩
  rcases LocSet.atoms_union ha with h' | ⟨l, hl, rfl⟩
  · exact h.2.2.2.2.2 h'
  · exact hV l hl rfl

theorem RegionFreshEnvs.union_U {R : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U V : LocSet} (h : RegionFreshEnvs R Γ Sg C A N U) (hV : ∀ l ∈ V, l.pos.region ≠ R) :
    RegionFreshEnvs R Γ Sg C A N (U ∪ V) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun ⟨l, hl, e⟩ => ?_⟩
  rcases hl with hl | hl
  · exact h.2.2.2.2.2 ⟨l, hl, e⟩
  · exact hV l hl e

theorem Pat.listAtomBinders_mem {p : Pat} {ps : List Pat} (h : p ∈ ps) :
    p.atomBinders ⊆ Pat.listAtomBinders ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listAtomBinders]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

theorem Pat.listRegionBinders_mem {p : Pat} {ps : List Pat} (h : p ∈ ps) :
    p.regionBinders ⊆ Pat.listRegionBinders ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listRegionBinders]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

/-- A value derivation extends by `V` at its input and output `U` alike. -/
theorem HasType.val_union_U {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) (V : LocSet) :
    Nonempty (HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U ∪ V, J.A', J.N', J.U' ∪ V, J.e, J.t⟩) := by
  cases D with
  | tVar Γ Sg C A N U x τ τR l hΓ hS hR hτ => exact ⟨.tVar Γ Sg C A N (U ∪ V) x τ τR l hΓ hS hR hτ⟩
  | tLoc Γ Sg C A N U τ τR l hS hR hτ => exact ⟨.tLoc Γ Sg C A N (U ∪ V) τ τR l hS hR hτ⟩
  | _ => simp [Expr.IsVal] at hv

/-- lem:weaken-u, with the derivation built and its shape. -/
theorem HasType.weakenU_shape {J : Judg} (D : HasType DD FD Θ J) (V : LocSet)
    (hav : ∀ l ∈ V, l.Avoids J.e) (hdisj : V ∩ D.consumed = ∅) :
    ∃ D' : HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U ∪ V, J.A', J.N', J.U' ∪ V, J.e, J.t⟩,
      DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D') := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ V : LocSet, (∀ l ∈ V, l.Avoids J.e) → V ∩ D.consumed = ∅ →
      ∃ D' : HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U ∪ V, J.A', J.N', J.U' ∪ V, J.e, J.t⟩,
        DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ J D => ∀ V : LocSet, (∀ l ∈ V, l.AvoidsPat J.pat) → V ∩ D.consumed = ∅ →
      ∃ D' : PatType DD FD Θ ⟨J.scrut, J.Γ, J.Sg, J.C, J.A, J.N, J.U ∪ V, J.A', J.N', J.U' ∪ V, J.pat, J.t⟩,
        DNode.ShapeK id (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D V hav hdisj
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ V _ _
    exact ⟨.tVar Γ Sg C A N (U ∪ V) x τ τR l hΓ hS hR hτ, DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ V _ _
    exact ⟨.tLoc Γ Sg C A N (U ∪ V) τ τR l hS hR hτ, DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ V hav hdisj
    have hd : V ∩ (D₁.consumed ∪ D₂.consumed) = ∅ := hdisj
    obtain ⟨D₁', s₁⟩ := ih₁ V (fun l' hl => ⟨fun a ha h => (hav l' hl).1 a ha (by
        simp only [Expr.boundAtoms, Expr.atomBinders, List.map_append, List.mem_append] at h ⊢
        exact Or.inl h),
      fun r hr h => (hav l' hl).2 r hr (by
        simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append] at h ⊢
        exact Or.inl h)⟩)
      (Set.eq_empty_of_subset_empty fun x ⟨h₁, h₂⟩ => hd.subset ⟨h₁, Or.inl h₂⟩)
    obtain ⟨D₂', s₂⟩ := ih₂ V (fun l' hl => ⟨fun a ha h => (hav l' hl).1 a ha (by
        simp only [Expr.boundAtoms, Expr.atomBinders, List.map_append, List.mem_append] at h ⊢
        exact Or.inr h),
      fun r hr h => (hav l' hl).2 r hr (by
        simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append] at h ⊢
        exact Or.inr h)⟩)
      (Set.eq_empty_of_subset_empty fun x ⟨h₁, h₂⟩ => hd.subset ⟨h₁, Or.inr h₂⟩)
    refine ⟨.tLet Γ Sg C A N (U ∪ V) A' N' (U' ∪ V) A'' N'' (U'' ∪ V) x τ₁ l e₁ e₂ t₂ D₁' D₂',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact s₁
    | 1, _ => exact s₂
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp V hav hdisj
    obtain ⟨Dv'⟩ := Dv.val_union_U trivial V
    have hpat : ∀ i : Fin pats.length, ∃ D' : PatType DD FD Θ
        ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U ∪ V, A', N', U' ∪ V, pats[i], t⟩,
        DNode.ShapeK id (DNode.p _ _ (Dpat i)) (DNode.p _ _ D') := by
      intro i
      refine ihp i V (fun l hl => ⟨fun h => (hav l hl).1 l.atom rfl ?_,
        fun h => (hav l hl).2 l.pos.region rfl ?_⟩) ?_
      · simp only [Expr.boundAtoms, Expr.atomBinders]
        exact List.map_subset _ (Pat.listAtomBinders_mem (List.getElem_mem i.2)) h
      · simp only [Expr.boundRegions, Expr.regionBinders]
        exact List.map_subset _ (Pat.listRegionBinders_mem (List.getElem_mem i.2)) h
      · exact Set.eq_empty_of_subset_empty fun x ⟨h₁, h₂⟩ =>
          hdisj.subset ⟨h₁, Set.mem_iUnion.2 ⟨i, h₂⟩⟩
    refine ⟨.tCase Γ Sg C A N (U ∪ V) A' N' (U' ∪ V) v τs'' ls pats t Dv' hd hc
      fun i => Classical.choose (hpat i), DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [DNode.children])
        fun i h h' => ?_⟩
    cases i with
    | zero => exact HasType.shapeK_val _ _ trivial trivial
    | succ i =>
      have hi : i < pats.length := by simpa [DNode.children] using h
      simp only [DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
      exact Classical.choose_spec (hpat ⟨i, hi⟩)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih V hav hdisj
    have hne : ∀ l ∈ V, l.atom ≠ L := fun l hl h => (hav l hl).1 l.atom rfl (by
      simp [Expr.boundAtoms, Expr.atomBinders, h, Loc.root])
    obtain ⟨D', s'⟩ := ih V (fun l hl => ⟨fun a ha h => (hav l hl).1 a ha (by
        simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons] at h ⊢
        exact Or.inr h),
      fun r hr h => (hav l hl).2 r hr (by simpa [Expr.boundRegions, Expr.regionBinders] using h)⟩)
      hdisj
    exact ⟨.tStart Γ Sg C A N (U ∪ V) A'' N'' (U' ∪ V) L R τ e t hA hτ (hfresh.union_U hne) hN''
      hres D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih V hav hdisj
    have hne : ∀ l ∈ V, l.atom ≠ L := fun l hl h => (hav l hl).1 l.atom rfl (by
      simp [Expr.boundAtoms, Expr.atomBinders, h])
    obtain ⟨D', s'⟩ := ih V (fun l hl => ⟨fun a ha h => (hav l hl).1 a ha (by
        simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons] at h ⊢
        exact Or.inr h),
      fun r hr h => (hav l hl).2 r hr (by simpa [Expr.boundRegions, Expr.regionBinders] using h)⟩)
      hdisj
    exact ⟨.tAdvTags Γ Sg C A N (U ∪ V) A'' N'' (U' ∪ V) L L' L₀ ρ K τR τp τs F e t hA hN hR hτp
      hK hself hroot hchain hothers (hfresh.union_U hne) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih V hav hdisj
    have hne : ∀ l ∈ V, l.atom ≠ L := fun l hl h => (hav l hl).1 l.atom rfl (by
      simp [Expr.boundAtoms, Expr.atomBinders, h])
    obtain ⟨D', s'⟩ := ih V (fun l hl => ⟨fun a ha h => (hav l hl).1 a ha (by
        simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons] at h ⊢
        exact Or.inr h),
      fun r hr h => (hav l hl).2 r hr (by simpa [Expr.boundRegions, Expr.regionBinders] using h)⟩)
      hdisj
    exact ⟨.tAdvField Γ Sg C A N (U ∪ V) A'' N'' (U' ∪ V) L L' L₀ ρ K j τ' F e t hA hN hS
      (Or.inl hU) hty hchain (hfresh.union_U hne) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih V hav hdisj
    have hne : ∀ l ∈ V, l.atom ≠ L := fun l hl h => (hav l hl).1 l.atom rfl (by
      simp [Expr.boundAtoms, Expr.atomBinders, h])
    obtain ⟨D', s'⟩ := ih V (fun l hl => ⟨fun a ha h => (hav l hl).1 a ha (by
        simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons] at h ⊢
        exact Or.inr h),
      fun r hr h => (hav l hl).2 r hr (by simpa [Expr.boundRegions, Expr.regionBinders] using h)⟩)
      hdisj
    exact ⟨.tAfter Γ Sg C A N (U ∪ V) A'' N'' (U' ∪ V) L L' ρ τR τ' F e t hA hS hR hτ' (Or.inl hU)
      hN hnonroot hbelow (hfresh.union_U hne) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself V hav hdisj
    have hval : ∀ (v : Val) (t : LTy) (Dv : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, t⟩),
        Nonempty (HasType DD FD Θ ⟨Γ, Sg, C, A, N, U ∪ V, A, N, U ∪ V, .val v, t⟩) :=
      fun v t Dv => Dv.val_union_U trivial V
    have hU' : (((U ∪ V) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) ∪ ({⟨L, ρ⟩} : LocSet) =
        ((((U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) ∪ ({⟨L, ρ⟩} : LocSet)) ∪ V) := by
      ext l
      constructor
      · rintro (⟨⟨h | h, h₁⟩, h₂⟩ | h)
        · exact Or.inl (Or.inl ⟨⟨h, h₁⟩, h₂⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((⟨⟨h, h₁⟩, h₂⟩ | h) | h)
        · exact Or.inl ⟨⟨Or.inl h, h₁⟩, h₂⟩
        · exact Or.inr h
        · refine Or.inl ⟨⟨Or.inr h, fun h₁ => ?_⟩, fun h₂ => ?_⟩
          · exact (hdisj.subset ⟨h, Or.inl (Or.inl (Or.inl h₁))⟩ :)
          · exact (hdisj.subset ⟨h, Or.inl (Or.inl (Or.inr h₂))⟩ :)
    let D' := HasType.tData Γ Sg C A N (U ∪ V) K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac
      htags hafter hN hlink hNchain hbelow hAentry (fun j h₁ h₂ => Or.inl (hUfac j h₁ h₂))
      (fun t ht => Or.inl (hUself t ht)) hF (fun j => (hval _ _ (Dfac j)).some)
      (fun t => (hval _ _ (Dself t)).some)
    refine ⟨HasType.cast (by rw [hU']) D', DNode.ShapeK.cast_right _ ?_⟩
    refine DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [D', DNode.children]) ?_
    exact DNode.ShapeK.ofFn_append (fun j => HasType.shapeK_val _ _ trivial trivial)
      (fun t => HasType.shapeK_val _ _ trivial trivial)
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs V hav hdisj
    have hval : ∀ (v : Val) (t : LTy) (Dv : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, t⟩),
        Nonempty (HasType DD FD Θ ⟨Γ, Sg, C, A, N, U ∪ V, A, N, U ∪ V, .val v, t⟩) :=
      fun v t Dv => Dv.val_union_U trivial V
    let D' := HasType.tApp Γ Sg C A N (U ∪ V) f ts xs body locs vs lout τro hfun hshape hlocs
      hcons hout hR hτ hN hlink hA hlinks hsrcs hothers (fun i => (hval _ _ (Dargs i)).some)
    have hU' : U ∪ V ∪ {lout} = U ∪ {lout} ∪ V := by
      rw [Set.union_assoc, Set.union_comm V, ← Set.union_assoc]
    refine ⟨HasType.cast (by rw [hU']) D', DNode.ShapeK.cast_right _ ?_⟩
    refine DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [D', DNode.children]) ?_
    exact DNode.ShapeK.ofFn (fun i => HasType.shapeK_val _ _ trivial trivial)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih V hav hdisj
    have hneR : ∀ l ∈ V, l.pos.region ≠ R := fun l hl h => (hav l hl).2 l.pos.region rfl (by
      simp [Expr.boundRegions, Expr.regionBinders, h])
    obtain ⟨D', s'⟩ := ih V (fun l hl => ⟨fun a ha h => (hav l hl).1 a ha (by
        simpa [Expr.boundAtoms, Expr.atomBinders] using h),
      fun r hr h => (hav l hl).2 r hr (by
        simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons] at h ⊢
        exact Or.inr h)⟩) hdisj
    -- `V` avoids `R`, so masking the body's `U' ∪ V` at `R` is masking `U'` and adding `V`
    have hmask : {l | l ∈ U' ∪ V ∧ l.pos.region ≠ R} = {l | l ∈ U' ∧ l.pos.region ≠ R} ∪ V := by
      ext l; constructor
      · rintro ⟨hl | hl, hr⟩
        · exact Or.inl ⟨hl, hr⟩
        · exact Or.inr hl
      · rintro (⟨hl, hr⟩ | hl)
        · exact ⟨Or.inl hl, hr⟩
        · exact ⟨Or.inr hl, hneR l hl⟩
    refine ⟨HasType.cast (by rw [hmask])
      (.tRegion Γ Sg C A N (U ∪ V) A'' N' (U' ∪ V) R τ e t hdom (hfresh.union_U hneR) D' hne hNR
        (fun l hl hr => by
          rcases hl with hl | hl
          · exact hUR l hl hr
          · exact absurd hr (hneR l hl))), DNode.ShapeK.cast_right _ ?_⟩
    exact DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih V hav hdisj
    have hne : ∀ b ∈ bs, ∀ l ∈ V, l.atom ≠ b.2.loc.atom := fun b hb l hl h => (hav l hl).1 (by
      simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, List.mem_map]
      exact Or.inl ⟨b, hb, h.symm⟩)
    obtain ⟨D', s'⟩ := ih V (fun l hl => ⟨fun a ha h => (hav l hl).1 (by
        simp only [Set.mem_singleton_iff] at ha
        subst ha
        simp only [Pat.atomBinders, List.map_append, List.mem_append]
        exact Or.inr h),
      fun r hr h => (hav l hl).2 (by
        simp only [Set.mem_singleton_iff] at hr
        subst hr
        simpa [Pat.regionBinders, Expr.boundRegions] using h)⟩) hdisj
    exact ⟨.tPat τs'' ls Γ Sg C A N (U ∪ V) A' N' (U' ∪ V) K bs e t τs hK hn hbind
      (fun b hb => (hfresh b hb).union_U (hne b hb)) hLd hxd hres D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩


/-- lem:weaken-u (Weakening the consumable-value set). If `D` derives
`Γ;Σ;C;A;N;U ⊢ A';N';U'; e : τ̂`, every member of `V` avoids `e`, and `V` is
disjoint from `ConsumedLocations(D)`, then
`Γ;Σ;C;A;N;U ∪ V ⊢ A';N';U' ∪ V; e : τ̂` is derivable, by a derivation of
`D`'s shape (`HasType.weakenU_shape`). (`V`'s finiteness is not needed and is
dropped: a stronger statement.) -/
theorem lem_weaken_u {J : Judg} (D : HasType DD FD Θ J) (V : LocSet)
    (hav : ∀ l ∈ V, l.Avoids J.e) (hdisj : V ∩ D.consumed = ∅) :
    Nonempty (HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U ∪ V, J.A', J.N', J.U' ∪ V, J.e, J.t⟩) :=
  let ⟨D', _⟩ := D.weakenU_shape V hav hdisj; ⟨D'⟩
end SoCal
