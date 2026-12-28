/-
lem:world-weaken: region-environment weakening.
-/
import SoCal.Results.Transport

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- `Θ ⊑ Θ'` (def:region-typing-environment-order). -/
def ThetaLe (Θ Θ' : Theta) : Prop := ∀ R τ, Θ R = some τ → Θ' R = some τ

variable {Θ Θ' : Theta} (hle : ThetaLe Θ Θ')
include hle

/-! ### Readings of `Θ` at a region it defines -/

theorem ThetaLe.eq {R : Region} (h : (Θ R).isSome) : Θ' R = Θ R := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  rw [hτ, hle R τ hτ]

theorem RegPath.weaken {R : Region} {π : Path} (h : RegPath DD Θ R π) : RegPath DD Θ' R π :=
  let ⟨τ, hτ, hp⟩ := h; ⟨τ, hle R τ hτ, hp⟩

theorem regPath_iff {R : Region} (h : (Θ R).isSome) (π : Path) : RegPath DD Θ' R π ↔ RegPath DD Θ R π := by
  simp only [RegPath, hle.eq h]

theorem inDesc_iff {R : Region} (h : (Θ R).isSome) (π π' : Path) :
    InDesc DD Θ' R π π' ↔ InDesc DD Θ R π π' := by
  simp only [InDesc, hle.eq h]

theorem constFam_eq {R : Region} (h : (Θ R).isSome) (L : Atom) : constFam DD Θ' R L = constFam DD Θ R L := by
  funext π; unfold constFam
  by_cases hp : RegPath DD Θ R π
  · rw [if_pos ((regPath_iff hle h π).2 hp), if_pos hp]
  · rw [if_neg (fun h' => hp ((regPath_iff hle h π).1 h')), if_neg hp]

theorem famDescUpdate_eq {R : Region} (h : (Θ R).isSome) (F : Path → Option Atom) (π : Path) (L : Atom) :
    famDescUpdate DD Θ' F R π L = famDescUpdate DD Θ F R π L := by
  funext π'; unfold famDescUpdate
  by_cases hp : InDesc DD Θ R π π'
  · rw [if_pos ((inDesc_iff hle h π π').2 hp), if_pos hp]
  · rw [if_neg (fun h' => hp ((inDesc_iff hle h π π').1 h')), if_neg hp]

theorem start_eq {A : AEnv} {R : Region} (h : (Θ R).isSome) (L : Atom) :
    A.start DD Θ' R L = A.start DD Θ R L := by
  simp only [AEnv.start, constFam_eq hle h]

theorem rootFamily_eq {R : Region} (h : (Θ R).isSome) (L : Atom) :
    rootFamily DD Θ' L R = rootFamily DD Θ L R := by
  ext l; simp only [rootFamily, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, h₂, (regPath_iff hle h _).1 h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, h₂, (regPath_iff hle h _).2 h₃⟩

theorem bootA_eq {R : Region} (h : (Θ R).isSome) (L : Atom) : bootA DD Θ' R L = bootA DD Θ R L := by
  funext R'; simp only [bootA, constFam_eq hle h]

theorem AObs.weaken {A : AEnv} {ρ : Pos} {o : Obs} (h : AObs DD Θ A ρ o) : AObs DD Θ' A ρ o :=
  ⟨h.1.weaken hle, h.2⟩

theorem PosTy.weaken {ρ : Pos} {τ : Ty} (h : PosTy DD Θ ρ τ) : PosTy DD Θ' ρ τ :=
  let ⟨τR, hR, hτ⟩ := h; ⟨τR, hle _ _ hR, hτ⟩

theorem posTy_iff {ρ : Pos} (h : (Θ ρ.region).isSome) (τ : Ty) : PosTy DD Θ' ρ τ ↔ PosTy DD Θ ρ τ := by
  simp only [PosTy, hle.eq h]

theorem MRes.weaken {M : MEnv} {l : Loc} {c : Cursor} (h : MRes DD Θ M l c) : MRes DD Θ' M l c := by
  obtain ⟨π₀, π₁, τR, τ₀, c₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨π₀, π₁, τR, τ₀, c₀, h₁, h₂, hle _ _ h₃, h₄, h₅, h₆⟩

/-! ### Typing judgments, by the same derivation -/

omit hle in
private theorem cc_cast {Θ₀ : Theta} {J J' : Judg} (h : J = J') (D : HasType DD FD Θ₀ J) :
    DNode.e _ J' (HasType.cast h D) = DNode.e _ J D := by subst h; rfl

omit hle in
/-- A derivation at `Θ` stands at every `Θ₁ ⊒ Θ` whose new keys are not bound
by a `letregion` of the subject, node for node, at the same judgments
(T-LetRegion's `R ∉ dom Θ` is not monotone in `Θ`). -/
theorem HasType.worldWeaken_aux {Θ₀ : Theta} {J : Judg} (D : HasType DD FD Θ₀ J) :
    ∀ Θ₁ : Theta, ThetaLe Θ₀ Θ₁ → (∀ R, Θ₀ R = none → (Θ₁ R).isSome → R ∉ J.e.boundRegions) →
      ∃ D' : HasType DD FD Θ₁ J, DNode.Corr id id (DNode.e _ J D) (DNode.e _ J D') := by
  refine HasType.rec
    (motive_1 := fun Θ₀ J D => ∀ Θ₁ : Theta, ThetaLe Θ₀ Θ₁ →
      (∀ R, Θ₀ R = none → (Θ₁ R).isSome → R ∉ J.e.boundRegions) →
      ∃ D' : HasType DD FD Θ₁ J, DNode.Corr id id (DNode.e _ J D) (DNode.e _ J D'))
    (motive_2 := fun Θ₀ J D => ∀ Θ₁ : Theta, ThetaLe Θ₀ Θ₁ →
      (∀ R, Θ₀ R = none → (Θ₁ R).isSome → R ∉ J.pat.regionBinders.map Prod.fst) →
      ∃ D' : PatType DD FD Θ₁ J, DNode.Corr id id (DNode.p _ J D) (DNode.p _ J D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ₀ Γ Sg C A N U x τ τR l hΓ hS hR hτ Θ₁ hle₁ hnew
    exact ⟨.tVar Γ Sg C A N U x τ τR l hΓ hS (hle₁ _ _ hR) hτ, DNode.Corr.leaf rfl rfl rfl rfl⟩
  case tLoc =>
    intro Θ₀ Γ Sg C A N U τ τR l hS hR hτ Θ₁ hle₁ hnew
    exact ⟨.tLoc Γ Sg C A N U τ τR l hS (hle₁ _ _ hR) hτ, DNode.Corr.leaf rfl rfl rfl rfl⟩
  case tLet =>
    intro Θ₀ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ Θ₁ hle₁ hnew
    obtain ⟨D₁', c₁⟩ := ih₁ Θ₁ hle₁ (fun R h1 h2 hb => hnew R h1 h2 (by
      simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append] at hb ⊢
      exact Or.inl hb))
    obtain ⟨D₂', c₂⟩ := ih₂ Θ₁ hle₁ (fun R h1 h2 hb => hnew R h1 h2 (by
      simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append] at hb ⊢
      exact Or.inr hb))
    refine ⟨.tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁' D₂',
      DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact c₁
    | 1, _ => exact c₂
  case tCase =>
    intro Θ₀ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp Θ₁ hle₁ hnew
    have hpat := fun i : Fin pats.length => ihp i Θ₁ hle₁ (fun R h1 h2 hb => hnew R h1 h2 (by
      simp only [Expr.boundRegions, Expr.regionBinders, List.mem_map] at hb ⊢
      obtain ⟨x, hx, rfl⟩ := hb
      exact ⟨x, Pat.mem_listRegionBinders.2 ⟨_, List.getElem_mem i.2, hx⟩, rfl⟩))
    obtain ⟨Dv', cv⟩ := ihv Θ₁ hle₁ (fun R _ _ hb => by simp [Expr.boundRegions, Expr.regionBinders] at hb)
    let Dp' := fun i => Classical.choose (hpat i)
    have cp : ∀ i, DNode.Corr id id (DNode.p _ _ (Dpat i)) (DNode.p _ _ (Dp' i)) :=
      fun i => Classical.choose_spec (hpat i)
    refine ⟨.tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv' hd hc Dp',
      DNode.Corr.of_children rfl rfl (by simp [DNode.children]) fun i h h' => ?_⟩
    cases i with
    | zero => exact cv
    | succ i =>
      have hi : i < pats.length := by simpa [DNode.children] using h
      simp only [DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
      exact cp ⟨i, hi⟩
  case tStart =>
    intro Θ₀ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih Θ₁ hle₁ hnew
    obtain ⟨D', c⟩ := ih Θ₁ hle₁ (fun R h1 h2 hb => hnew R h1 h2 (by simpa [Expr.boundRegions, Expr.regionBinders] using hb))
    have hs : (Θ₀ R).isSome := by simp [hτ]
    have h₁ : (⟨Γ, Sg, Function.update C (Loc.root L R) (some (.start R τ)), A.start DD Θ₀ R L,
        N ∪ rootFamily DD Θ₀ L R, U, A'', N'', U', e, t⟩ : Judg) =
        ⟨Γ, Sg, Function.update C (Loc.root L R) (some (.start R τ)), A.start DD Θ₁ R L,
        N ∪ rootFamily DD Θ₁ L R, U, A'', N'', U', e, t⟩ := by
      rw [start_eq hle₁ hs, rootFamily_eq hle₁ hs]
    refine ⟨.tStart Γ Sg C A N U A'' N'' U' L R τ e t (hA.weaken hle₁) (hle₁ _ _ hτ) hfresh hN'' hres
      (HasType.cast h₁ D'), DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [cc_cast]; exact c
  case tAdvTags =>
    intro Θ₀ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih Θ₁ hle₁ hnew
    obtain ⟨D', c⟩ := ih Θ₁ hle₁ (fun R h1 h2 hb => hnew R h1 h2 (by simpa [Expr.boundRegions, Expr.regionBinders] using hb))
    have hs : (Θ₀ ρ.region).isSome := by simp [hR]
    have hX : {l : Loc | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ₀ ρ.region ρ.path l.pos.path} =
        {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ₁ ρ.region ρ.path l.pos.path} := by
      ext l; simp only [Set.mem_setOf_eq, inDesc_iff hle₁ hs]
    have h₁ : (⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
        A.set ρ.region (.started (famDescUpdate DD Θ₀ F ρ.region ρ.path L)),
        (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ₀ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
        U, A'', N'', U', e, t⟩ : Judg) =
        ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
        A.set ρ.region (.started (famDescUpdate DD Θ₁ F ρ.region ρ.path L)),
        (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ₁ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
        U, A'', N'', U', e, t⟩ := by
      rw [famDescUpdate_eq hle₁ hs, hX]
    refine ⟨.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t (hA.weaken hle₁) hN (hle₁ _ _ hR) hτp
      hK hself hroot hchain hothers hfresh hN'' hres hF (HasType.cast h₁ D'),
      DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [cc_cast]; exact c
  case tAdvField =>
    intro Θ₀ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih Θ₁ hle₁ hnew
    obtain ⟨D', c⟩ := ih Θ₁ hle₁ (fun R h1 h2 hb => hnew R h1 h2 (by simpa [Expr.boundRegions, Expr.regionBinders] using hb))
    refine ⟨.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t (hA.weaken hle₁) hN hS hU hty hchain
      hfresh hN'' hres hF D', DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact c
  case tAfter =>
    intro Θ₀ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih Θ₁ hle₁ hnew
    obtain ⟨D', c⟩ := ih Θ₁ hle₁ (fun R h1 h2 hb => hnew R h1 h2 (by simpa [Expr.boundRegions, Expr.regionBinders] using hb))
    have hs : (Θ₀ ρ.region).isSome := by simp [hR]
    have hX : {l : Loc | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ₀ ρ.region ρ.path l.pos.path} =
        {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ₁ ρ.region ρ.path l.pos.path} := by
      ext l; simp only [Set.mem_setOf_eq, inDesc_iff hle₁ hs]
    have h₁ : (⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
        A.set ρ.region (.started (famDescUpdate DD Θ₀ F ρ.region ρ.path L)),
        N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ₀ ρ.region ρ.path l.pos.path},
        U, A'', N'', U', e, t⟩ : Judg) =
        ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
        A.set ρ.region (.started (famDescUpdate DD Θ₁ F ρ.region ρ.path L)),
        N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ₁ ρ.region ρ.path l.pos.path},
        U, A'', N'', U', e, t⟩ := by
      rw [famDescUpdate_eq hle₁ hs, hX]
    refine ⟨.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t (hA.weaken hle₁) hS (hle₁ _ _ hR) hτ' hU hN
      hnonroot hbelow hfresh hN'' hres hF (HasType.cast h₁ D'),
      DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [cc_cast]; exact c
  case tData =>
    intro Θ₀ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself Θ₁ hle₁ hnew
    have hs : (Θ₀ ρ.region).isSome := by simp [hR]
    let Df' := fun j => Classical.choose (ihfac j Θ₁ hle₁ (fun R _ _ hb => by simp [Expr.boundRegions, Expr.regionBinders] at hb))
    let Ds' := fun t => Classical.choose (ihself t Θ₁ hle₁ (fun R _ _ hb => by simp [Expr.boundRegions, Expr.regionBinders] at hb))
    have cf : ∀ j, DNode.Corr id id (DNode.e _ _ (Dfac j)) (DNode.e _ _ (Df' j)) :=
      fun j => Classical.choose_spec (ihfac j Θ₁ hle₁ (fun R _ _ hb => by simp [Expr.boundRegions, Expr.regionBinders] at hb))
    have cs : ∀ t, DNode.Corr id id (DNode.e _ _ (Dself t)) (DNode.e _ _ (Ds' t)) :=
      fun t => Classical.choose_spec (ihself t Θ₁ hle₁ (fun R _ _ hb => by simp [Expr.boundRegions, Expr.regionBinders] at hb))
    have hJ : famDescUpdate DD Θ₁ F ρ.region ρ.path L = famDescUpdate DD Θ₀ F ρ.region ρ.path L :=
      famDescUpdate_eq hle₁ hs F ρ.path L
    refine ⟨HasType.cast (by rw [hJ]) (.tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK (hle₁ _ _ hR) hτ hn hl₀
      hfac htags hafter hN hlink hNchain hbelow
      ⟨fun h => (hAentry.1 h).weaken hle₁, fun h => ⟨(hAentry.2 h).1.weaken hle₁, (hAentry.2 h).2⟩⟩
      hUfac hUself hF Df' Ds'), ?_⟩
    rw [cc_cast]
    refine DNode.Corr.of_children rfl (by simp only [DNode.JRel, id]; rw [hJ]) (by simp [DNode.children]) ?_
    exact DNode.Corr.ofFn_append cf cs
  case tApp =>
    intro Θ₀ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih Θ₁ hle₁ hnew
    let Da' := fun i => Classical.choose (ih i Θ₁ hle₁ (fun R _ _ hb => by simp [Expr.boundRegions, Expr.regionBinders] at hb))
    have ca : ∀ i, DNode.Corr id id (DNode.e _ _ (Dargs i)) (DNode.e _ _ (Da' i)) :=
      fun i => Classical.choose_spec (ih i Θ₁ hle₁ (fun R _ _ hb => by simp [Expr.boundRegions, Expr.regionBinders] at hb))
    refine ⟨.tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout (hle₁ _ _ hR) hτ hN
      hlink (hA.weaken hle₁) hlinks hsrcs hothers Da', ?_⟩
    refine DNode.Corr.of_children rfl rfl (by simp [DNode.children]) ?_
    exact DNode.Corr.ofFn ca
  case tRegion =>
    intro Θ₀ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih Θ₁ hle₁ hnew
    -- the side condition keeps the binder out of `dom Θ₁`
    have hdom' : Θ₁ R = none := by
      cases h : Θ₁ R with
      | none => rfl
      | some τ' => exact absurd (by simp [Expr.boundRegions, Expr.regionBinders]) (hnew R hdom (by simp [h]))
    obtain ⟨D', c⟩ := ih (Function.update Θ₁ R (some τ)) (fun R' τ' h => by
        by_cases hR : R' = R
        · subst hR; simpa using h
        · rw [Function.update_of_ne hR] at h ⊢; exact hle₁ _ _ h)
      (fun R' h1 h2 hb => by
        have hR' : R' ≠ R := by rintro rfl; simp at h1
        rw [Function.update_of_ne hR'] at h1 h2
        exact hnew R' h1 h2 (by
          simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons]
          exact Or.inr hb))
    refine ⟨.tRegion Γ Sg C A N U A'' N' U' R τ e t hdom' hfresh D' hne hNR hUR,
      DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact c
  case tPat =>
    intro Θ₀ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih Θ₁ hle₁
      hnew
    obtain ⟨D', c⟩ := ih Θ₁ hle₁ (fun R h1 h2 hb => hnew R h1 h2 (by
      simpa [Pat.regionBinders, Expr.boundRegions, Expr.regionBinders] using hb))
    refine ⟨.tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D',
      DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact c

/-- lem:world-weaken, typing: a derivation at `Θ` stands at `Θ' ⊒ Θ`, node for
node, at the same judgments, where no key `Θ'` adds is bound in the subject.
The side condition is `hnew`. T-LetRegion's premise `R ∉ dom Θ` is not
monotone in `Θ`, so the condition cannot be dropped. -/
theorem HasType.worldWeaken {J : Judg} (D : HasType DD FD Θ J)
    (hnew : ∀ R, Θ R = none → (Θ' R).isSome → R ∉ J.e.boundRegions) :
    ∃ D' : HasType DD FD Θ' J, DNode.Corr id id (DNode.e _ J D) (DNode.e _ J D') :=
  D.worldWeaken_aux Θ' hle hnew

/-! ### Declaration, function and program judgments -/

omit hle in
/-- `⊢fun fd` at `Θ' ⊒ Θ`, where `Θ` defines the scheme's result region
(adequacy's root agreement). -/
theorem FunOk.worldWeaken (hle : ThetaLe Θ Θ') {fd : FunDecl} (h : FunOk DD FD Θ fd)
    (hres : (Θ fd.scheme.res.loc.pos.region).isSome)
    (hnew : ∀ R, Θ R = none → (Θ' R).isSome → R ∉ fd.body.boundRegions) :
    Nonempty (FunOk DD FD Θ' fd) := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    obtain ⟨D', -⟩ := D.worldWeaken hle hnew
    refine ⟨.tFun fd N' U' hshape hatoms hvars (HasType.cast ?_ D') ?_ hU ?_⟩
    · rw [bootA_eq hle hres, rootFamily_eq hle hres]
    · rw [rootFamily_eq hle hres]; exact hdisch
    · obtain ⟨τR, h⟩ := hR; exact ⟨τR, hle _ _ h⟩

omit hle in
/-- `⊢prog` at `Θ' ⊒ Θ`, where `Θ` defines every function's result region. -/
theorem ProgType.worldWeaken (hle : ThetaLe Θ Θ') {P : Program} {R : Region} {L : Atom} {A' : AEnv}
    {N' U' : LocSet} {t : LTy} (h : ProgType Θ P R L A' N' U' t)
    (hres : ∀ fd ∈ P.funs, (Θ fd.scheme.res.loc.pos.region).isSome)
    (hnew : ∀ R, Θ R = none → (Θ' R).isSome →
      R ∉ P.main.boundRegions ∧ ∀ fd ∈ P.funs, R ∉ fd.body.boundRegions) :
    Nonempty (ProgType Θ' P R L A' N' U' t) := by
  cases h with
  | tProg τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
    have hs : (Θ R).isSome := by simp [hR]
    obtain ⟨D', -⟩ := D.worldWeaken hle fun R h1 h2 => (hnew R h1 h2).1
    refine ⟨.tProg A' N' U' t τR hwf (fun i => Classical.choice ((hfuns i).worldWeaken hle
      (hres _ (List.getElem_mem _)) fun R h1 h2 => (hnew R h1 h2).2 _ (List.getElem_mem _)))
      hnames hnoloc (hle _ _ hR) (HasType.cast ?_ D') ?_ hroot⟩
    · simp only [bootJudg, bootA_eq hle hs, rootFamily_eq hle hs]
    · rw [rootFamily_eq hle hs]; exact hdisch

omit hle in
/-- `⊢fun fd` at `Θ' ⊒ Θ` by the same derivation: the body derivation at `Θ'`
corresponds to the one at `Θ` node for node, every judgment unchanged. -/
theorem FunOk.worldWeaken_corr (hle : ThetaLe Θ Θ') {fd : FunDecl} (h : FunOk DD FD Θ fd)
    (hres : (Θ fd.scheme.res.loc.pos.region).isSome)
    (hnew : ∀ R, Θ R = none → (Θ' R).isSome → R ∉ fd.body.boundRegions) :
    ∃ h' : FunOk DD FD Θ' fd, DNode.Corr id id h.bodyNode h'.bodyNode := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    obtain ⟨D', hc⟩ := D.worldWeaken hle hnew
    have e : (⟨paramEnv fd.params fd.scheme.args,
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2}, fun _ => none,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
        rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, N', U',
        fd.body, fd.scheme.res⟩ : Judg) =
      ⟨paramEnv fd.params fd.scheme.args,
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2}, fun _ => none,
        bootA DD Θ' fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
        rootFamily DD Θ' fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
        bootA DD Θ' fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, N', U',
        fd.body, fd.scheme.res⟩ := by
      rw [bootA_eq hle hres, rootFamily_eq hle hres]
    exact ⟨.tFun fd N' U' hshape hatoms hvars (HasType.cast e D') (by rw [rootFamily_eq hle hres]; exact hdisch) hU
      (by obtain ⟨τR, h⟩ := hR; exact ⟨τR, hle _ _ h⟩),
      DNode.Corr.cast_right e hc⟩

omit hle in
/-- `⊢prog` at `Θ' ⊒ Θ` by the same derivation: the program premise and every
function premise correspond node for node. -/
theorem ProgType.worldWeaken_corr (hle : ThetaLe Θ Θ') {P : Program} {R : Region} {L : Atom}
    {A' : AEnv} {N' U' : LocSet} {t : LTy} (h : ProgType Θ P R L A' N' U' t)
    (hres : ∀ fd ∈ P.funs, (Θ fd.scheme.res.loc.pos.region).isSome)
    (hnew : ∀ R, Θ R = none → (Θ' R).isSome →
      R ∉ P.main.boundRegions ∧ ∀ fd ∈ P.funs, R ∉ fd.body.boundRegions) :
    ∃ h' : ProgType Θ' P R L A' N' U' t, DNode.Corr id id h.mainNode h'.mainNode ∧
      ∀ i, DNode.Corr id id (h.funAt i).bodyNode (h'.funAt i).bodyNode := by
  cases h with
  | tProg τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
    have hs : (Θ R).isSome := by simp [hR]
    obtain ⟨D', hc⟩ := D.worldWeaken hle fun R h1 h2 => (hnew R h1 h2).1
    have hf := fun i => (hfuns i).worldWeaken_corr hle (hres _ (List.getElem_mem _))
      fun R h1 h2 => (hnew R h1 h2).2 _ (List.getElem_mem _)
    have e : bootJudg P.decls Θ R L A' N' U' P.main t τR = bootJudg P.decls Θ' R L A' N' U' P.main t τR := by
      simp only [bootJudg, bootA_eq hle hs, rootFamily_eq hle hs]
    exact ⟨.tProg A' N' U' t τR hwf (fun i => Classical.choose (hf i)) hnames hnoloc (hle _ _ hR)
      (HasType.cast e D') (by rw [rootFamily_eq hle hs]; exact hdisch) hroot,
      DNode.Corr.cast_right e hc, fun i => Classical.choose_spec (hf i)⟩

/-! ### Formation conditions, resolution -/

theorem AEnv.WF.worldWeaken {A : AEnv} (h : AEnv.WF DD Θ A) : AEnv.WF DD Θ' A := by
  intro R F hF
  obtain ⟨τ, hτ, hdom⟩ := h R F hF
  exact ⟨τ, hle R τ hτ, hdom⟩

theorem MEnv.WF.worldWeaken {M : MEnv} (h : MEnv.WF DD Θ M) : MEnv.WF DD Θ' M := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, fun l c hc => ?_, h₃⟩
  obtain ⟨τR, τ, hR, hτ, hcur⟩ := h₂ l c hc
  exact ⟨τR, τ, hle _ _ hR, hτ, hcur⟩

omit hle in
open Classical in
/-- `endOf` as a function of the two readings of `Θ` it makes. -/
noncomputable def endOfG (DD : Decls) (P : Ty → Prop) (c : Cursor) (S : Store) (ρ : Pos) : Cursor :=
  if h : ∃ τ c', P τ ∧ Nonempty (VWF DD S ρ c τ c') then
    Classical.choose (Classical.choose_spec h)
  else .mk 0 fun _ => none

omit hle in
open Classical in
noncomputable def memberReadsG (DD : Decls) (P : Ty → Prop) (c : Cursor) (S : Store) (ρ : Pos) : Set Addr :=
  if h : ∃ τ c', P τ ∧ Nonempty (VWF DD S ρ c τ c') then
    (Classical.choice (Classical.choose_spec (Classical.choose_spec h)).2).reads
  else ∅

omit hle in
open Classical in
noncomputable def frontG (DD : Decls) (P : Cursor → Prop) (o : Option Ty) (S : Store) (N : LocSet) (l : Loc) :
    Cursor :=
  if hM : ∃ c, P c then
    let c := Classical.choose hM
    if h : l ∉ N ∧ ∃ τR τ c', o = some τR ∧ TypeAt DD τR l.pos.path τ ∧
        Nonempty (VWF DD S l.pos c τ c') then
      Classical.choose (Classical.choose_spec (Classical.choose_spec h.2))
    else c
  else .mk 0 fun _ => none

/-! ### Readings of the store and the environments, where their regions are
in `dom Θ` (adequacy's coverage) -/

section Covered
variable {M : MEnv} (hMc : ∀ l, (M l).isSome → (Θ l.pos.region).isSome)
include hMc

theorem mres_eq : MRes DD Θ' M = MRes DD Θ M := by
  funext l c
  apply propext
  refine ⟨fun h => ?_, fun h => h.weaken hle⟩
  obtain ⟨π₀, π₁, τR, τ₀, c₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hs : (Θ l.pos.region).isSome := hMc ⟨l.atom, ⟨l.pos.region, π₀⟩⟩ (by simp [h₁])
  rw [hle.eq hs] at h₃
  exact ⟨π₀, π₁, τR, τ₀, c₀, h₁, h₂, h₃, h₄, h₅, h₆⟩

theorem mdef_eq : MDef DD Θ' M = MDef DD Θ M := by
  funext l; unfold MDef; rw [mres_eq hle hMc]

theorem mget_eq : MGet DD Θ' M = MGet DD Θ M := by
  funext l; unfold MGet; rw [mres_eq hle hMc]

theorem allocPos_eq : AllocPos DD Θ' M = AllocPos DD Θ M := by
  unfold AllocPos; rw [mdef_eq hle hMc]

theorem endOf_eq {S : Store} {l : Loc} (hl : (Θ l.pos.region).isSome) :
    endOf DD Θ' S M l = endOf DD Θ S M l := by
  have e : PosTy DD Θ' l.pos = PosTy DD Θ l.pos := funext fun τ => propext (posTy_iff hle hl τ)
  calc endOf DD Θ' S M l = endOfG DD (PosTy DD Θ' l.pos) (MGet DD Θ' M l) S l.pos := rfl
    _ = endOfG DD (PosTy DD Θ l.pos) (MGet DD Θ M l) S l.pos := by rw [e, mget_eq hle hMc]
    _ = endOf DD Θ S M l := rfl

theorem memberReads_eq {S : Store} {l : Loc} (hl : (Θ l.pos.region).isSome) :
    memberReads DD Θ' S M l = memberReads DD Θ S M l := by
  have e : PosTy DD Θ' l.pos = PosTy DD Θ l.pos := funext fun τ => propext (posTy_iff hle hl τ)
  calc memberReads DD Θ' S M l = memberReadsG DD (PosTy DD Θ' l.pos) (MGet DD Θ' M l) S l.pos := rfl
    _ = memberReadsG DD (PosTy DD Θ l.pos) (MGet DD Θ M l) S l.pos := by rw [e, mget_eq hle hMc]
    _ = memberReads DD Θ S M l := rfl

theorem front_eq {S : Store} {N : LocSet} {l : Loc} (hl : (Θ l.pos.region).isSome) :
    front DD Θ' S M N l = front DD Θ S M N l := by
  calc front DD Θ' S M N l = frontG DD (MRes DD Θ' M l) (Θ' l.pos.region) S N l := rfl
    _ = frontG DD (MRes DD Θ M l) (Θ l.pos.region) S N l := by rw [mres_eq hle hMc, hle.eq hl]
    _ = front DD Θ S M N l := rfl

theorem mfront_iff {S : Store} {N U : LocSet} {l : Loc} (hl : (Θ l.pos.region).isSome) (c : Cursor) :
    MFront DD Θ' S M N U l c ↔ MFront DD Θ S M N U l c := by
  simp only [MFront, mget_eq hle hMc, endOf_eq hle hMc hl]

end Covered

theorem aobs_eq {A : AEnv} (hAc : ∀ R, (A R).isSome → (Θ R).isSome) : AObs DD Θ' A = AObs DD Θ A := by
  funext ρ o
  apply propext
  refine ⟨fun h => ?_, fun h => h.weaken hle⟩
  have hs : (A ρ.region).isSome := by
    rcases h.2 with ⟨h', -⟩ | ⟨F, L, h', -, -⟩ <;> simp [h']
  exact ⟨(regPath_iff hle (hAc _ hs) _).1 h.1, h.2⟩

theorem positions_eq {A : AEnv} (hAc : ∀ R, (A R).isSome → (Θ R).isSome) :
    AEnv.positions DD Θ' A = AEnv.positions DD Θ A := by
  ext ρ
  simp only [AEnv.positions, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨h₁, (regPath_iff hle (hAc _ h₁) _).1 h₂⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨h₁, h₂.weaken hle⟩

theorem spans_iff {N : LocSet} {Lx : Atom} {ρ : Pos} (hρ : (Θ ρ.region).isSome) :
    Spans DD Θ' N Lx ρ ↔ Spans DD Θ N Lx ρ := by
  simp only [Spans, posTy_iff hle hρ]

omit hle in
theorem AObs.region_covered {A : AEnv} (hAc : ∀ R, (A R).isSome → (Θ R).isSome) {ρ : Pos} {o : Obs}
    (h : AObs DD Θ A ρ o) : (Θ ρ.region).isSome := by
  apply hAc
  rcases h.2 with ⟨h', -⟩ | ⟨F, L, h', -, -⟩ <;> simp [h']

/-! ### Allocation and store well-formedness -/

section StoreSide
variable {S : Store} {M : MEnv} {A : AEnv} {N U Sg : LocSet} {C : CEnv}
  (hMc : ∀ l, (M l).isSome → (Θ l.pos.region).isSome) (hAc : ∀ R, (A R).isSome → (Θ R).isSome)
include hMc hAc

theorem AllocWF.worldWeaken (h : AllocWF DD Θ S M A N) : AllocWF DD Θ' S M A N := by
  obtain ⟨h₁, h₂⟩ := h
  unfold AllocWF
  rw [mdef_eq hle hMc, mres_eq hle hMc, positions_eq hle hAc, aobs_eq hle hAc]
  refine ⟨fun R hR Lx π hp => h₁ R hR Lx π ((regPath_iff hle (hAc R (by simp [hR])) π).1 hp),
    fun ρ hρ E hE => ?_⟩
  obtain ⟨hd, ha, hb⟩ := h₂ ρ hρ E hE
  exact ⟨hd, fun hn c τ hc hp => ha hn c τ hc ((posTy_iff hle (hAc _ hρ.1) τ).1 hp), hb⟩

variable (hNc : ∀ l ∈ N, (Θ l.pos.region).isSome) (hUc : ∀ l ∈ U, (Θ l.pos.region).isSome)
include hNc hUc

/-- Store well-formedness weakens clause by clause: each clause at `Θ` gives the
same clause at `Θ' ⊒ Θ`, reading only its own content and the coverage of the
components (lem:world-weaken, "every clause of store well-formedness"). -/
theorem StoreWF.worldWeaken_clauses :
    (SWFComplete DD Θ Sg M S → SWFComplete DD Θ' Sg M S) ∧
    (CReal DD Θ S C M → CReal DD Θ' S C M) ∧
    (AllocWF DD Θ S M A N → AllocWF DD Θ' S M A N) ∧
    (SWFNursery DD Θ N M S → SWFNursery DD Θ' N M S) ∧
    (SWFClaimsWalk DD Θ Sg C A N U M S → SWFClaimsWalk DD Θ' Sg C A N U M S) ∧
    (SWFClaimsCover DD Θ Sg C A N U M S → SWFClaimsCover DD Θ' Sg C A N U M S) ∧
    (SWFClaimsDisjoint DD Θ Sg C A N U M S → SWFClaimsDisjoint DD Θ' Sg C A N U M S) ∧
    (SWFChains DD Θ Sg C A N U M S → SWFChains DD Θ' Sg C A N U M S) ∧
    (SWFEntryMax DD Θ Sg C A N U M S → SWFEntryMax DD Θ' Sg C A N U M S) ∧
    (SWFNodeOrder DD Θ Sg C A N U M S → SWFNodeOrder DD Θ' Sg C A N U M S) ∧
    (SWFCursorCut DD Θ Sg C A N U M S → SWFCursorCut DD Θ' Sg C A N U M S) ∧
    (SWFStraddler DD Θ Sg C A N U M S → SWFStraddler DD Θ' Sg C A N U M S) ∧
    (SWFMemberFront DD Θ Sg C A N U M S → SWFMemberFront DD Θ' Sg C A N U M S) ∧
    (SWFNurseryCross DD Θ Sg C A N U M S → SWFNurseryCross DD Θ' Sg C A N U M S) := by
  refine ⟨fun hcomplete => ?_, fun hcons => ?_, AllocWF.worldWeaken hle hMc hAc, fun hnur => ?_,
    fun hwalk => ?_, fun hcover => ?_, fun hdisj => ?_, fun ⟨hch₁, hch₂, hch₃⟩ => ?_, fun hmax => ?_,
    fun hnode => ?_, fun hcut => ?_, fun hstr => ?_, fun hmf => ?_, fun hcross => ?_⟩
  · intro l hl
    obtain ⟨⟨c₀, hd⟩, τ, c, c', hp, hr, hv⟩ := hcomplete l hl
    exact ⟨⟨c₀, hd.weaken hle⟩, τ, c, c', hp.weaken hle, hr.weaken hle, hv⟩
  · unfold CReal; rw [mdef_eq hle hMc, mres_eq hle hMc]; exact hcons
  · unfold SWFNursery; rw [mres_eq hle hMc]; exact hnur
  · intro l hl
    obtain ⟨c, hc, hi, τ, cu, hp, hD⟩ := hwalk l hl
    exact ⟨c, hc.weaken hle, hi, τ, cu, hp.weaken hle, hD⟩
  · intro ρ hρ i hi
    rw [allocPos_eq hle hMc] at hρ
    obtain ⟨lu, hlu, π', τ, hp, hπ, hρe, h₁, h₂⟩ := hcover ρ hρ i hi
    refine ⟨lu, hlu, π', τ, hp.weaken hle, hπ, hρe, ?_, ?_⟩
    · rw [mget_eq hle hMc]; exact h₁
    · rw [endOf_eq hle hMc (hUc lu hlu)]; exact h₂
  · intro l₁ h₁ l₂ h₂ hne
    rw [memberReads_eq hle hMc (hUc l₁ h₁), memberReads_eq hle hMc (hUc l₂ h₂)]
    exact hdisj l₁ h₁ l₂ h₂ hne
  · refine ⟨?_, hch₂, ?_⟩
    · rw [mdef_eq hle hMc, mget_eq hle hMc]; exact hch₁
    · rw [aobs_eq hle hAc]; exact hch₃
  · unfold SWFEntryMax; rw [aobs_eq hle hAc, mdef_eq hle hMc, mget_eq hle hMc]; exact hmax
  · unfold SWFNodeOrder; rw [mget_eq hle hMc]
    intro lu hlu τ cu Du hp
    exact hnode lu hlu τ cu Du ((posTy_iff hle (hUc lu hlu) τ).1 hp)
  · unfold SWFCursorCut; rw [mdef_eq hle hMc]
    intro lx hlx hd τ π₁ π₂ hp h₁ h₂ hpre c hc
    have hcov : (Θ lx.pos.region).isSome := hlx.elim (hNc lx) (hUc lx)
    exact hcut lx hlx hd τ π₁ π₂ ((posTy_iff hle hcov τ).1 hp) h₁ h₂ hpre c ((mfront_iff hle hMc hcov c).1 hc)
  · unfold SWFStraddler; rw [aobs_eq hle hAc]
    intro ρ E hE Lx hx hsp
    exact hstr ρ E hE Lx hx ((spans_iff hle (hE.region_covered hAc)).1 hsp)
  · unfold SWFMemberFront; rw [aobs_eq hle hAc, mdef_eq hle hMc]
    intro ρ E hE Lx hx hd τ π' hp hπ c hc
    have hρc := hE.region_covered hAc
    have hEc : (Θ E.pos.region).isSome := by rw [hE.pos]; exact hρc
    rw [front_eq hle hMc hEc]
    exact hmf ρ E hE Lx hx hd τ π' ((posTy_iff hle hρc τ).1 hp) hπ c
      ((mfront_iff hle hMc (l := ⟨Lx, ρ⟩) hρc c).1 hc)
  · unfold SWFNurseryCross; rw [mdef_eq hle hMc, mget_eq hle hMc]
    intro Lx Ly ρ hx hy hdx hdy τ π₁ π₂ hp h₁ h₂ hpre hlt
    exact hcross Lx Ly ρ hx hy hdx hdy τ π₁ π₂ ((posTy_iff hle (hNc _ hx) τ).1 hp) h₁ h₂ hpre hlt

theorem StoreWF.worldWeaken (h : StoreWF DD Θ Sg C A N U M S) : StoreWF DD Θ' Sg C A N U M S := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
    StoreWF.worldWeaken_clauses (C := C) (Sg := Sg) hle hMc hAc hNc hUc
  exact ⟨c1 h.complete, c2 h.constraints, c3 h.allocation, c4 h.nursery, c5 h.claimsWalk, c6 h.claimsCover,
    c7 h.claimsDisjoint, c8 h.chains, c9 h.entryMax, c10 h.nodeOrder, c11 h.cursorCut, c12 h.straddler,
    c13 h.memberFront, c14 h.nurseryCross⟩

end StoreSide

/-! ### The lemma -/

theorem PatType.worldWeaken {J : PJudg} (D : PatType DD FD Θ J)
    (hnew : ∀ R, Θ R = none → (Θ' R).isSome → R ∉ J.pat.regionBinders.map Prod.fst) :
    ∃ D' : PatType DD FD Θ' J, DNode.Corr id id (DNode.p _ J D) (DNode.p _ J D') := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    obtain ⟨D', c⟩ := D.worldWeaken hle fun R h1 h2 hb => hnew R h1 h2 (by
      simpa [Pat.regionBinders, Expr.boundRegions] using hb)
    exact ⟨.tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D',
      DNode.Corr.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact c⟩

/-- lem:world-weaken (Region-environment weakening), for `Θ ⊑ Θ'`:
- expression and clause typing (values included) hold at `Θ'` by the same
  derivation, node for node (`DNode.Corr id id`);
- `⊢fun` and `⊢prog` hold at `Θ'` by the same derivation (the body, and the
  program premise with every function premise, node for node) where `Θ` is
  adequate (root agreement at the functions' result regions, which these
  judgments read);
- the formation conditions on `A` and `M`, and `M`-resolution, hold at `Θ'`;
- allocation well-formedness and each clause of store well-formedness hold at
  `Θ'`, clause by clause, where `Θ` is adequate for the configuration's
  components (coverage of `Σ, C, A, N, U, M, S`); the whole conjunction also.
The four typing conjuncts take the side condition that no key `Θ'` adds is
bound by a `letregion` of the subject (of the function bodies and the main
expression, for `⊢fun`/`⊢prog`).
Cursor projection, VWF traversal, `⊢wfdecl`, write-log conditions, discharge,
global binder uniqueness and environment-name containment do not read `Θ` in
this encoding (the definitions take no `Θ`), so they hold at `Θ'` as the same
propositions. -/
theorem lem_world_weaken :
    (∀ {J : Judg} (D : HasType DD FD Θ J), (∀ R, Θ R = none → (Θ' R).isSome → R ∉ J.e.boundRegions) →
      ∃ D' : HasType DD FD Θ' J, DNode.Corr id id (DNode.e _ J D) (DNode.e _ J D')) ∧
    (∀ {J : PJudg} (D : PatType DD FD Θ J),
      (∀ R, Θ R = none → (Θ' R).isSome → R ∉ J.pat.regionBinders.map Prod.fst) →
      ∃ D' : PatType DD FD Θ' J, DNode.Corr id id (DNode.p _ J D) (DNode.p _ J D')) ∧
    (∀ (J : AdeqScope), Adequate DD FD Θ J → ∀ fd ∈ FD, ∀ h : FunOk DD FD Θ fd,
      (∀ R, Θ R = none → (Θ' R).isSome → R ∉ fd.body.boundRegions) →
      ∃ h' : FunOk DD FD Θ' fd, DNode.Corr id id h.bodyNode h'.bodyNode) ∧
    (∀ (P : Program) (R : Region) (L : Atom) (A' : AEnv) (N' U' : LocSet) (t : LTy) (J : AdeqScope),
      Adequate P.decls P.funs Θ J → ∀ h : ProgType Θ P R L A' N' U' t,
      (∀ R, Θ R = none → (Θ' R).isSome →
        R ∉ P.main.boundRegions ∧ ∀ fd ∈ P.funs, R ∉ fd.body.boundRegions) →
      ∃ h' : ProgType Θ' P R L A' N' U' t, DNode.Corr id id h.mainNode h'.mainNode ∧
        ∀ i, DNode.Corr id id (h.funAt i).bodyNode (h'.funAt i).bodyNode) ∧
    (∀ A : AEnv, AEnv.WF DD Θ A → AEnv.WF DD Θ' A) ∧
    (∀ M : MEnv, MEnv.WF DD Θ M → MEnv.WF DD Θ' M) ∧
    (∀ (M : MEnv) l c, MRes DD Θ M l c → MRes DD Θ' M l c) ∧
    (∀ (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store),
      Adequate DD FD Θ { locsets := [Sg, N, U], cenvs := [C], aenvs := [A], menvs := [M], stores := [S] } →
      AllocWF DD Θ S M A N → AllocWF DD Θ' S M A N) ∧
    (∀ (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store),
      Adequate DD FD Θ { locsets := [Sg, N, U], cenvs := [C], aenvs := [A], menvs := [M], stores := [S] } →
      (SWFComplete DD Θ Sg M S → SWFComplete DD Θ' Sg M S) ∧
      (CReal DD Θ S C M → CReal DD Θ' S C M) ∧
      (AllocWF DD Θ S M A N → AllocWF DD Θ' S M A N) ∧
      (SWFNursery DD Θ N M S → SWFNursery DD Θ' N M S) ∧
      (SWFClaimsWalk DD Θ Sg C A N U M S → SWFClaimsWalk DD Θ' Sg C A N U M S) ∧
      (SWFClaimsCover DD Θ Sg C A N U M S → SWFClaimsCover DD Θ' Sg C A N U M S) ∧
      (SWFClaimsDisjoint DD Θ Sg C A N U M S → SWFClaimsDisjoint DD Θ' Sg C A N U M S) ∧
      (SWFChains DD Θ Sg C A N U M S → SWFChains DD Θ' Sg C A N U M S) ∧
      (SWFEntryMax DD Θ Sg C A N U M S → SWFEntryMax DD Θ' Sg C A N U M S) ∧
      (SWFNodeOrder DD Θ Sg C A N U M S → SWFNodeOrder DD Θ' Sg C A N U M S) ∧
      (SWFCursorCut DD Θ Sg C A N U M S → SWFCursorCut DD Θ' Sg C A N U M S) ∧
      (SWFStraddler DD Θ Sg C A N U M S → SWFStraddler DD Θ' Sg C A N U M S) ∧
      (SWFMemberFront DD Θ Sg C A N U M S → SWFMemberFront DD Θ' Sg C A N U M S) ∧
      (SWFNurseryCross DD Θ Sg C A N U M S → SWFNurseryCross DD Θ' Sg C A N U M S)) ∧
    (∀ (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store),
      Adequate DD FD Θ { locsets := [Sg, N, U], cenvs := [C], aenvs := [A], menvs := [M], stores := [S] } →
      StoreWF DD Θ Sg C A N U M S → StoreWF DD Θ' Sg C A N U M S) := by
  -- coverage, read off adequacy
  have cov : ∀ (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store),
      Adequate DD FD Θ { locsets := [Sg, N, U], cenvs := [C], aenvs := [A], menvs := [M], stores := [S] } →
      (∀ l, (M l).isSome → (Θ l.pos.region).isSome) ∧ (∀ R, (A R).isSome → (Θ R).isSome) ∧
      (∀ l ∈ N, (Θ l.pos.region).isSome) ∧ (∀ l ∈ U, (Θ l.pos.region).isSome) := by
    intro Sg C A N U M S had
    refine ⟨fun l hl => had.1 _ ?_, fun R hR => had.1 _ ?_, fun l hl => had.1 _ ?_, fun l hl => had.1 _ ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, by simp, l, hl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp, hR⟩)))
    · exact Or.inr (Or.inl ⟨N, by simp, l, hl, rfl⟩)
    · exact Or.inr (Or.inl ⟨U, by simp, l, hl, rfl⟩)
  refine ⟨fun D hnew => D.worldWeaken hle hnew, fun D hnew => D.worldWeaken hle hnew,
    fun J had fd hfd h hnew => ?_,
    fun P R L A' N' U' t J had h hnew => ?_, fun A h => h.worldWeaken hle, fun M h => h.worldWeaken hle,
    fun M l c h => h.weaken hle, fun Sg C A N U M S had h => ?_, fun Sg C A N U M S had => ?_,
    fun Sg C A N U M S had h => ?_⟩
  · exact h.worldWeaken_corr hle (by simp [(had.2.2.2.2.1 fd hfd).2]) hnew
  · exact h.worldWeaken_corr hle (fun fd hfd => by simp [(had.2.2.2.2.1 fd hfd).2]) hnew
  · obtain ⟨hMc, hAc, -, -⟩ := cov Sg C A N U M S had
    exact h.worldWeaken hle hMc hAc
  · obtain ⟨hMc, hAc, hNc, hUc⟩ := cov Sg C A N U M S had
    exact StoreWF.worldWeaken_clauses hle hMc hAc hNc hUc
  · obtain ⟨hMc, hAc, hNc, hUc⟩ := cov Sg C A N U M S had
    exact h.worldWeaken hle hMc hAc hNc hUc

end SoCal
