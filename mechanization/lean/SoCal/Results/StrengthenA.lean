/-
lem:strengthen-a: removing an unused unstarted region.
-/
import SoCal.Results.Traces
import SoCal.Results.WeakenU

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The regions of a clause: of its locations and its bare regions. -/
def Pat.regions (p : Pat) : List Region := locRegions p.locs ++ p.bareRegions

theorem AEnv.remove_update_comm {A : AEnv} {R R' : Region} (h : R' ≠ R) (v : Option AState) :
    AEnv.remove (Function.update A R' v) R = Function.update (A.remove R) R' v :=
  by simp only [AEnv.remove]; exact Function.update_comm h _ _ _

theorem AEnv.remove_ne {A : AEnv} {R R' : Region} (h : R' ≠ R) : A.remove R R' = A R' :=
  Function.update_of_ne h _ _

theorem AtomFreshEnvs.remove_A {a : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (h : AtomFreshEnvs a Γ Sg C A N U) (R : Region) :
    AtomFreshEnvs a Γ Sg C (A.remove R) N U := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun ⟨R', F, π, hF, hπ⟩ => h.2.2.2.1 ⟨R', F, π, ?_, hπ⟩, h.2.2.2.2⟩
  by_cases hR : R' = R
  · subst hR; simp [AEnv.remove] at hF
  · rwa [AEnv.remove_ne hR] at hF

theorem RegionFreshEnvs.remove_A {R' : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (h : RegionFreshEnvs R' Γ Sg C A N U) (R : Region) :
    RegionFreshEnvs R' Γ Sg C (A.remove R) N U := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun hR' => h.2.2.2.1 ?_, h.2.2.2.2⟩
  by_cases hR : R' = R
  · subst hR; simp [AEnv.remove, AEnv.regionsOcc] at hR'
  · simpa [AEnv.regionsOcc, AEnv.remove_ne hR] using hR'

theorem Pat.bareRegions_sub_list {p : Pat} {ps : List Pat} (h : p ∈ ps) :
    p.bareRegions ⊆ Pat.listBareRegions ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listBareRegions]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

theorem Pat.regions_sub_case {p : Pat} {ps : List Pat} {v : Val} (h : p ∈ ps) {R : Region}
    (hR : R ∈ p.regions) : R ∈ (Expr.case v ps).regions := by
  simp only [Pat.regions, Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.mem_append,
    List.mem_map] at hR ⊢
  rcases hR with ⟨l, hl, rfl⟩ | hR
  · exact Or.inl ⟨l, Or.inr (Pat.locs_sub_list h hl), rfl⟩
  · exact Or.inr (Pat.bareRegions_sub_list h hR)

/-- A value derivation reads nothing of `A` and returns it unchanged: it holds
at any allocation environment. -/
theorem HasType.val_any_A {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) (A₀ : AEnv) :
    J.A' = J.A ∧ Nonempty (HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, A₀, J.N, J.U, A₀, J.N', J.U', J.e, J.t⟩) := by
  cases D with
  | tVar Γ Sg C A N U x τ τR l hΓ hS hR hτ => exact ⟨rfl, ⟨.tVar Γ Sg C A₀ N U x τ τR l hΓ hS hR hτ⟩⟩
  | tLoc Γ Sg C A N U τ τR l hS hR hτ => exact ⟨rfl, ⟨.tLoc Γ Sg C A₀ N U τ τR l hS hR hτ⟩⟩
  | _ => simp [Expr.IsVal] at hv

/-- lem:strengthen-a, with the derivation built and its shape. -/
theorem HasType.strengthenA_shape {J : Judg} (D : HasType DD FD Θ J) (R : Region)
    (hR : R ∉ J.e.regions) :
    ∃ D' : HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A.remove R, J.N, J.U, J.A'.remove R, J.N', J.U', J.e, J.t⟩,
      DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D') := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ R, R ∉ J.e.regions → ∃ D' : HasType DD FD Θ
        ⟨J.Γ, J.Sg, J.C, J.A.remove R, J.N, J.U, J.A'.remove R, J.N', J.U', J.e, J.t⟩,
        DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ J D => ∀ R, R ∉ J.pat.regions → ∃ D' : PatType DD FD Θ
        ⟨J.scrut, J.Γ, J.Sg, J.C, J.A.remove R, J.N, J.U, J.A'.remove R, J.N', J.U', J.pat, J.t⟩,
        DNode.ShapeK id (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D R hR
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ R _
    exact ⟨.tVar Γ Sg C (A.remove R) N U x τ τR l hΓ hS hR hτ, DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ R _
    exact ⟨.tLoc Γ Sg C (A.remove R) N U τ τR l hS hR hτ, DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ R hR
    obtain ⟨D₁', s₁⟩ := ih₁ R (fun h => hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
        List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    obtain ⟨D₂', s₂⟩ := ih₂ R (fun h => hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
        List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    refine ⟨.tLet Γ Sg C (A.remove R) N U (A'.remove R) N' U' (A''.remove R) N'' U'' x τ₁ l
      e₁ e₂ t₂ D₁' D₂', DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact s₁
    | 1, _ => exact s₂
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp R hR
    obtain ⟨-, ⟨Dv'⟩⟩ := Dv.val_any_A trivial (A.remove R)
    have hsub : ∀ i : Fin pats.length, R ∉ pats[i].regions :=
      fun i h => hR (Pat.regions_sub_case (List.getElem_mem i.2) h)
    refine ⟨.tCase Γ Sg C (A.remove R) N U (A'.remove R) N' U' v τs'' ls pats t Dv' hd hc
      fun i => Classical.choose (ihp i R (hsub i)), DNode.ShapeK.of_children (Or.inl rfl) rfl
        (by simp [DNode.children]) fun i h h' => ?_⟩
    cases i with
    | zero => exact HasType.shapeK_val _ _ trivial trivial
    | succ i =>
      have hi : i < pats.length := by simpa [DNode.children] using h
      simp only [DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
      exact Classical.choose_spec (ihp ⟨i, hi⟩ R (hsub ⟨i, hi⟩))
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R' τ e t hA hτ hfresh hN'' hres D ih R hR
    have hne : R' ≠ R := fun h => hR (by subst h; simp [Expr.regions, Expr.locs, locRegions, Loc.root])
    obtain ⟨D', s'⟩ := ih R (fun h => hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    have hc : (A.start DD Θ R' L).remove R = (A.remove R).start DD Θ R' L :=
      AEnv.remove_update_comm hne _
    have hA' : AObs DD Θ (A.remove R) ⟨R', []⟩ .phi := (AObs.update_ne hne _).2 hA
    exact ⟨.tStart Γ Sg C (A.remove R) N U (A''.remove R) N'' U' L R' τ e t hA' hτ
      (hfresh.remove_A R) hN'' hres (HasType.cast (by dsimp only; rw [hc]) D'),
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right _ s'⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih R hR'
    have hne : ρ.region ≠ R := fun h => hR' (by subst h; simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D', s'⟩ := ih R (fun h => hR' (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAdvTags Γ Sg C (A.remove R) N U (A''.remove R) N'' U' L L' L₀ ρ K τR τp τs F e t
      ((AObs.update_ne hne _).2 hA) hN hR hτp hK hself hroot hchain hothers (hfresh.remove_A R)
      hN'' hres (by rw [AEnv.remove_ne hne]; exact hF)
      (HasType.cast (by simp only [AEnv.set, AEnv.remove_update_comm hne]) D'),
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right _ s'⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih R hR
    have hne : ρ.region ≠ R := fun h => hR (by subst h; simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D', s'⟩ := ih R (fun h => hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAdvField Γ Sg C (A.remove R) N U (A''.remove R) N'' U' L L' L₀ ρ K j τ' F e t
      ((AObs.update_ne hne _).2 hA) hN hS hU hty hchain (hfresh.remove_A R) hN'' hres
      (by rw [AEnv.remove_ne hne]; exact hF)
      (HasType.cast (by simp only [AEnv.set, AEnv.remove_update_comm hne]) D'),
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right _ s'⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih R hR'
    have hne : ρ.region ≠ R := fun h => hR' (by subst h; simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D', s'⟩ := ih R (fun h => hR' (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAfter Γ Sg C (A.remove R) N U (A''.remove R) N'' U' L L' ρ τR τ' F e t
      ((AObs.update_ne hne _).2 hA) hS hR hτ' hU hN hnonroot hbelow (hfresh.remove_A R) hN'' hres
      (by rw [AEnv.remove_ne hne]; exact hF)
      (HasType.cast (by simp only [AEnv.set, AEnv.remove_update_comm hne]) D'),
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right _ s'⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself R hR'
    have hne : ρ.region ≠ R := fun h => hR' (by subst h; simp [Expr.regions, Expr.locs, locRegions])
    have hAentry' := hAentry
    simp only [← AObs.update_ne (A := A) (v := none) hne] at hAentry'
    let D' := HasType.tData Γ Sg C (A.remove R) N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀
      hfac htags hafter hN hlink hNchain hbelow hAentry' hUfac hUself
      (by rw [AEnv.remove_ne hne]; exact hF)
      (fun j => ((Dfac j).val_any_A trivial (A.remove R)).2.some)
      (fun t => ((Dself t).val_any_A trivial (A.remove R)).2.some)
    have hc : (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))).remove R =
        (A.remove R).set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)) :=
      AEnv.remove_update_comm hne _
    refine ⟨HasType.cast (by dsimp only; rw [hc]) D', DNode.ShapeK.cast_right _ ?_⟩
    refine DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [D', DNode.children]) ?_
    exact DNode.ShapeK.ofFn_append (fun j => HasType.shapeK_val _ _ trivial trivial)
      (fun t => HasType.shapeK_val _ _ trivial trivial)
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs R hR'
    have hne : lout.pos.region ≠ R := fun h => hR' (by
      subst h
      simp only [Expr.regions, Expr.locs, locRegions, List.mem_append, List.mem_map]
      exact Or.inl ⟨lout, Or.inl (List.mem_of_getElem? hout), rfl⟩)
    exact ⟨.tApp Γ Sg C (A.remove R) N U f ts xs body locs vs lout τro hfun hshape hlocs hcons
      hout hR hτ hN hlink ((AObs.update_ne hne _).2 hA) hlinks hsrcs hothers
      (fun i => ((Dargs i).val_any_A trivial (A.remove R)).2.some),
      DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [DNode.children])
        (DNode.ShapeK.ofFn fun i => HasType.shapeK_val _ _ trivial trivial)⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih R hR
    have hne' : R' ≠ R := fun h => hR (by subst h; simp [Expr.regions, Expr.bareRegions])
    obtain ⟨D', s'⟩ := ih R (fun h => hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    have hc : (A''.remove R').remove R = (A''.remove R).remove R' := by
      simp only [AEnv.remove]; exact Function.update_comm hne' _ _ _
    exact ⟨HasType.cast (by dsimp only; rw [hc]) (.tRegion Γ Sg C (A.remove R) N U (A''.remove R)
      N' U' R' τ e t hdom (hfresh.remove_A R)
      (HasType.cast (by simp only [AEnv.insertUnstarted, AEnv.remove_update_comm hne']) D') hne
      hNR hUR),
      DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right _ s')⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih R hR
    obtain ⟨D', s'⟩ := ih R (fun h => hR (by
      simp only [Pat.regions, Expr.regions, Pat.locs, Pat.bareRegions, locRegions, List.map_append,
        List.mem_append] at h ⊢
      tauto))
    exact ⟨.tPat τs'' ls Γ Sg C (A.remove R) N U (A'.remove R) N' U' K bs e t τs hK hn hbind
      (fun b hb => (hfresh b hb).remove_A R) hLd hxd hres D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩


/-- lem:strengthen-a (Removing an unused unstarted region). If
`Γ;Σ;C;A;N;U ⊢ A';N';U'; e : τ̂` and `R` does not occur in `e`, then
`Γ;Σ;C;A∖R;N;U ⊢ A'∖R;N';U'; e : τ̂` is derivable. The statement's further
hypotheses (`R` occurs in none of `Γ,Σ,C,N,U` nor in `τ̂`, and `A(R) = φ`)
are not needed and are dropped: a stronger statement. -/
theorem lem_strengthen_a {J : Judg} (D : HasType DD FD Θ J) (R : Region)
    (hR : R ∉ J.e.regions) :
    Nonempty (HasType DD FD Θ
      ⟨J.Γ, J.Sg, J.C, J.A.remove R, J.N, J.U, J.A'.remove R, J.N', J.U', J.e, J.t⟩) :=
  let ⟨D', _⟩ := D.strengthenA_shape R hR; ⟨D'⟩

end SoCal
