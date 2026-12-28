/-
lem:weaken-gs: weakening the variable environment and the complete-location set.

The weakened derivation is built node for node (`DNode.Corr`): at every
judgment the variable environment is the judgment's own overlaid on `Γ₁` and the
complete-location set is the judgment's own joined with `Σ₁`. At the root,
where `Γ ⊆ Γ₁` and `Σ ⊆ Σ₁`, that is `Γ₁` and `Σ₁`.
-/
import SoCal.Results.VWFForward

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `Γ` overlaid on `Γ₁`: `Γ`'s entry where it has one, `Γ₁`'s elsewhere. -/
def TEnv.overlay (Γ Γ₁ : TEnv) : TEnv := fun y => (Γ y).or (Γ₁ y)

theorem TEnv.overlay_of_le {Γ Γ₁ : TEnv} (h : ∀ x t, Γ x = some t → Γ₁ x = some t) :
    Γ.overlay Γ₁ = Γ₁ := by
  funext y
  cases hy : Γ y with
  | none => simp [TEnv.overlay, hy]
  | some t => simp [TEnv.overlay, hy, h y t hy]

theorem TEnv.overlay_update (Γ Γ₁ : TEnv) (x : Var) (t : LTy) :
    TEnv.overlay (Function.update Γ x (some t)) Γ₁ = Function.update (Γ.overlay Γ₁) x (some t) := by
  funext y
  by_cases e : y = x
  · subst e; simp [TEnv.overlay]
  · simp [TEnv.overlay, Function.update_of_ne e]

theorem TEnv.overlay_extend (Γ Γ₁ : TEnv) (bs : List (Var × LTy)) :
    (TEnv.extend Γ bs).overlay Γ₁ = TEnv.extend (Γ.overlay Γ₁) bs := by
  induction bs generalizing Γ with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨x, t⟩ := b
    simp only [TEnv.extend]
    rw [ih, TEnv.overlay_update]

theorem TEnv.extend_none {Γ : TEnv} {bs : List (Var × LTy)} {y : Var} (h : TEnv.extend Γ bs y = none) :
    Γ y = none := by
  induction bs generalizing Γ with
  | nil => exact h
  | cons b bs ih =>
    obtain ⟨x, t⟩ := b
    have h' := ih h
    by_cases e : y = x
    · subst e; simp at h'
    · simpa [Function.update_of_ne e] using h'

/-- The rewriting of a judgment. -/
def wkJ (Γ₁ : TEnv) (Sg₁ : LocSet) (J : Judg) : Judg := { J with Γ := J.Γ.overlay Γ₁, Sg := J.Sg ∪ Sg₁ }
def wkP (Γ₁ : TEnv) (Sg₁ : LocSet) (J : PJudg) : PJudg := { J with Γ := J.Γ.overlay Γ₁, Sg := J.Sg ∪ Sg₁ }

/-- The entries `Γ₁, Σ₁` add to `Γ, Σ` avoid the binders `ab`, `rb`
(def:avoids): no atom and no region they name is bound there. -/
def WkOK (Γ₁ : TEnv) (Sg₁ : LocSet) (Γ : TEnv) (Sg : LocSet) (ab : List (Atom × Expr))
    (rb : List (Region × Expr)) : Prop :=
  (∀ y t, Γ₁ y = some t → Γ y = none → t.loc.atom ∉ ab.map Prod.fst ∧ t.loc.pos.region ∉ rb.map Prod.fst) ∧
  (∀ l ∈ Sg₁, l ∉ Sg → l.atom ∉ ab.map Prod.fst ∧ l.pos.region ∉ rb.map Prod.fst)

theorem WkOK.mono {Γ₁ : TEnv} {Sg₁ : LocSet} {Γ Γ' : TEnv} {Sg Sg' : LocSet} {ab ab' : List (Atom × Expr)}
    {rb rb' : List (Region × Expr)} (h : WkOK Γ₁ Sg₁ Γ Sg ab rb) (hΓ : ∀ y, Γ' y = none → Γ y = none)
    (hS : Sg ⊆ Sg') (ha : ∀ a ∈ ab', a ∈ ab) (hr : ∀ r ∈ rb', r ∈ rb) : WkOK Γ₁ Sg₁ Γ' Sg' ab' rb' := by
  have ha' : ∀ a, a ∈ ab'.map Prod.fst → a ∈ ab.map Prod.fst := by
    intro a h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact List.mem_map_of_mem (ha p hp)
  have hr' : ∀ a, a ∈ rb'.map Prod.fst → a ∈ rb.map Prod.fst := by
    intro a h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact List.mem_map_of_mem (hr p hp)
  refine ⟨fun y t h₁ h₂ => ?_, fun l hl hn => ?_⟩
  · obtain ⟨h₃, h₄⟩ := h.1 y t h₁ (hΓ y h₂)
    exact ⟨fun h => h₃ (ha' _ h), fun h => h₄ (hr' _ h)⟩
  · obtain ⟨h₃, h₄⟩ := h.2 l hl (fun h => hn (hS h))
    exact ⟨fun h => h₃ (ha' _ h), fun h => h₄ (hr' _ h)⟩

theorem atomFresh_wk {Γ₁ : TEnv} {Sg₁ : LocSet} {L : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {ab : List (Atom × Expr)} {rb : List (Region × Expr)}
    (h : AtomFreshEnvs L Γ Sg C A N U) (hw : WkOK Γ₁ Sg₁ Γ Sg ab rb) (hL : L ∈ ab.map Prod.fst) :
    AtomFreshEnvs L (Γ.overlay Γ₁) (Sg ∪ Sg₁) C A N U := by
  refine ⟨?_, ?_, h.2.2⟩
  · rintro ⟨x, t, hx, rfl⟩
    cases hΓ : Γ x with
    | some t' =>
      simp only [TEnv.overlay, hΓ, Option.some_or, Option.some.injEq] at hx
      subst hx; exact h.1 ⟨x, _, hΓ, rfl⟩
    | none =>
      simp only [TEnv.overlay, hΓ, Option.none_or] at hx
      exact (hw.1 x t hx hΓ).1 hL
  · rintro ⟨l, hl | hl, rfl⟩
    · exact h.2.1 ⟨l, hl, rfl⟩
    · by_cases hs : l ∈ Sg
      · exact h.2.1 ⟨l, hs, rfl⟩
      · exact (hw.2 l hl hs).1 hL

theorem regionFresh_wk {Γ₁ : TEnv} {Sg₁ : LocSet} {R : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} {ab : List (Atom × Expr)} {rb : List (Region × Expr)}
    (h : RegionFreshEnvs R Γ Sg C A N U) (hw : WkOK Γ₁ Sg₁ Γ Sg ab rb) (hR : R ∈ rb.map Prod.fst) :
    RegionFreshEnvs R (Γ.overlay Γ₁) (Sg ∪ Sg₁) C A N U := by
  refine ⟨?_, ?_, h.2.2⟩
  · rintro ⟨x, t, hx, rfl⟩
    cases hΓ : Γ x with
    | some t' =>
      simp only [TEnv.overlay, hΓ, Option.some_or, Option.some.injEq] at hx
      subst hx; exact h.1 ⟨x, _, hΓ, rfl⟩
    | none =>
      simp only [TEnv.overlay, hΓ, Option.none_or] at hx
      exact (hw.1 x t hx hΓ).2 hR
  · rintro ⟨l, hl | hl, rfl⟩
    · exact h.2.1 ⟨l, hl, rfl⟩
    · by_cases hs : l ∈ Sg
      · exact h.2.1 ⟨l, hs, rfl⟩
      · exact (hw.2 l hl hs).2 hR

theorem Pat.mem_listRegionBinders {x : Region × Expr} {ps : List Pat} :
    x ∈ Pat.listRegionBinders ps ↔ ∃ p ∈ ps, x ∈ p.regionBinders := by
  induction ps with
  | nil => simp [Pat.listRegionBinders]
  | cons q ps ih => simp [Pat.listRegionBinders, ih]

/-- The weakening, node for node. -/
theorem HasType.weakenGS (Γ₁ : TEnv) (Sg₁ : LocSet) {J : Judg} (D : HasType DD FD Θ J) :
    WkOK Γ₁ Sg₁ J.Γ J.Sg J.e.atomBinders J.e.regionBinders →
    ∃ D' : HasType DD FD Θ (wkJ Γ₁ Sg₁ J),
      DNode.Corr (wkJ Γ₁ Sg₁) (wkP Γ₁ Sg₁) (DNode.e _ J D) (DNode.e _ _ D') := by
  refine HasType.rec
    (motive_1 := fun Θ J D => WkOK Γ₁ Sg₁ J.Γ J.Sg J.e.atomBinders J.e.regionBinders →
      ∃ D' : HasType DD FD Θ (wkJ Γ₁ Sg₁ J),
        DNode.Corr (wkJ Γ₁ Sg₁) (wkP Γ₁ Sg₁) (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ J D => WkOK Γ₁ Sg₁ J.Γ J.Sg J.pat.atomBinders J.pat.regionBinders →
      ∃ D' : PatType DD FD Θ (wkP Γ₁ Sg₁ J),
        DNode.Corr (wkJ Γ₁ Sg₁) (wkP Γ₁ Sg₁) (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _
    refine ⟨.tVar _ _ _ _ _ _ x τ τR l (by simp [TEnv.overlay, hΓ]) (Or.inl hS) hR hτ, ?_⟩
    exact DNode.Corr.leaf rfl rfl rfl rfl
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _
    exact ⟨.tLoc _ _ _ _ _ _ τ τR l (Or.inl hS) hR hτ, DNode.Corr.leaf rfl rfl rfl rfl⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hw
    obtain ⟨D₁', c₁⟩ := ih₁ (hw.mono (fun _ h => h) subset_rfl
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
    obtain ⟨D₂', c₂⟩ := ih₂ (hw.mono (fun y h => by
        by_cases e : y = x
        · subst e; simp at h
        · simpa [Function.update_of_ne e] using h) Set.subset_union_left
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
    have h₂ : wkJ Γ₁ Sg₁ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U', A'', N'', U'', e₂, t₂⟩ =
        ⟨Function.update (Γ.overlay Γ₁) x (some ⟨τ₁, l⟩), (Sg ∪ Sg₁) ∪ {l}, C, A', N', U', A'', N'', U'',
          e₂, t₂⟩ := by
      simp only [wkJ, TEnv.overlay_update, Set.union_right_comm]
    refine ⟨.tLet _ _ _ _ _ _ _ _ _ _ _ _ x τ₁ l _ _ _ D₁' (HasType.cast h₂ D₂'), ?_⟩
    refine DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_
    match i, h with
    | 0, _ => exact c₁
    | 1, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₂ D₂')); rw [DNode.e_hcast]; exact c₂
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hw
    obtain ⟨Dv', cv⟩ := ihv (hw.mono (fun _ h => h) subset_rfl
      (fun a h => by simp [Expr.atomBinders] at h) (fun r h => by simp [Expr.regionBinders] at h))
    have hpe := fun i : Fin pats.length => ihp i (hw.mono (fun _ h => h) subset_rfl
      (fun a h => by
        simp only [Expr.atomBinders, Pat.mem_listAtomBinders]
        exact ⟨_, List.getElem_mem _, h⟩)
      (fun r h => by
        simp only [Expr.regionBinders, Pat.mem_listRegionBinders]
        exact ⟨_, List.getElem_mem _, h⟩))
    let Dp' := fun i => Classical.choose (hpe i)
    have cp : ∀ i, DNode.Corr (wkJ Γ₁ Sg₁) (wkP Γ₁ Sg₁) (DNode.p _ _ (Dpat i)) (DNode.p _ _ (Dp' i)) :=
      fun i => Classical.choose_spec (hpe i)
    refine ⟨.tCase _ _ _ _ _ _ _ _ _ v τs'' ls pats _ Dv' hd hc Dp', ?_⟩
    refine DNode.Corr.of_children rfl rfl (by simp [DNode.children]) fun i h h' => ?_
    cases i with
    | zero => exact cv
    | succ i =>
      have hi : i < pats.length := by simpa [DNode.children] using h
      simp only [DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
      exact cp ⟨i, hi⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hw
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => h) subset_rfl
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
    refine ⟨.tStart _ _ _ _ _ _ _ _ _ L R τ _ _ hA hτ
      (atomFresh_wk hfresh hw (by simp [Expr.atomBinders, Loc.root])) hN'' hres D', ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hw
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => h) subset_rfl
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
    refine ⟨.tAdvTags _ _ _ _ _ _ _ _ _ L L' L₀ ρ K τR τp τs F _ _ hA hN hR hτp hK hself hroot hchain
      hothers (atomFresh_wk hfresh hw (by simp [Expr.atomBinders])) hN'' hres hF D', ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hw
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => h) subset_rfl
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
    refine ⟨.tAdvField _ _ _ _ _ _ _ _ _ L L' L₀ ρ K j τ' F _ _ hA hN (Or.inl hS) hU hty hchain
      (atomFresh_wk hfresh hw (by simp [Expr.atomBinders])) hN'' hres hF D', ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hw
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => h) subset_rfl
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
    refine ⟨.tAfter _ _ _ _ _ _ _ _ _ L L' ρ τR τ' F _ _ hA (Or.inl hS) hR hτ' hU hN hnonroot hbelow
      (atomFresh_wk hfresh hw (by simp [Expr.atomBinders])) hN'' hres hF D', ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hw
    have hw' := hw.mono (ab' := []) (rb' := []) (fun _ h => h) subset_rfl (by simp) (by simp)
    have hfe := fun j => ihfac j (by simpa [Expr.atomBinders, Expr.regionBinders] using hw')
    have hse := fun t => ihself t (by simpa [Expr.atomBinders, Expr.regionBinders] using hw')
    refine ⟨.tData _ _ _ _ _ _ K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF (fun j => Classical.choose (hfe j))
      (fun t => Classical.choose (hse t)), ?_⟩
    refine DNode.Corr.of_children rfl rfl (by simp [DNode.children]) ?_
    exact DNode.Corr.ofFn_append (fun j => Classical.choose_spec (hfe j))
      (fun t => Classical.choose_spec (hse t))
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ih hw
    have hw' := hw.mono (ab' := []) (rb' := []) (fun _ h => h) subset_rfl (by simp) (by simp)
    have hae := fun i => ih i (by simpa [Expr.atomBinders, Expr.regionBinders] using hw')
    refine ⟨.tApp _ _ _ _ _ _ f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers (fun i => Classical.choose (hae i)), ?_⟩
    refine DNode.Corr.of_children rfl rfl (by simp [DNode.children]) ?_
    exact DNode.Corr.ofFn (fun i => Classical.choose_spec (hae i))
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hw
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => h) subset_rfl
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
    refine ⟨.tRegion _ _ _ _ _ _ _ _ _ R τ _ _ hdom
      (regionFresh_wk hfresh hw (by simp [Expr.regionBinders])) D' hne hNR hUR, ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hw
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => TEnv.extend_none h) Set.subset_union_left
      (fun a h => by simp [Pat.atomBinders, h]) (fun r h => by simp [Pat.regionBinders, h]))
    have h₁ : wkJ Γ₁ Sg₁ ⟨TEnv.extend Γ bs, Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}, C, A, N, U, A', N', U', e, t⟩ =
        ⟨TEnv.extend (Γ.overlay Γ₁) bs, (Sg ∪ Sg₁) ∪ {l | ∃ b ∈ bs, b.2.loc = l}, C, A, N, U, A', N', U',
          e, t⟩ := by
      simp only [wkJ, TEnv.overlay_extend, Set.union_right_comm]
    refine ⟨.tPat τs'' ls _ _ _ _ _ _ _ _ _ K bs e t τs hK hn hbind
      (fun b hb => atomFresh_wk (hfresh b hb) hw (by
        simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, List.mem_map]
        exact Or.inl ⟨b, hb, rfl⟩)) hLd hxd hres (HasType.cast h₁ D'), ?_⟩
    refine DNode.Corr.of_children rfl rfl rfl fun i h h' => ?_
    match i, h with
    | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [DNode.e_hcast]; exact c

/-- lem:weaken-gs (Weakening the variable environment and complete-location set).
If `Γ;Σ;C;A;N;U ⊢ A';N';U';e : t`, `Γ ⊆ Γ₁`, `Σ ⊆ Σ₁`, and the entries
`Γ₁, Σ₁` add avoid `e` (def:avoids: no atom or region they name is bound in
`e`), then the judgment holds at `Γ₁, Σ₁`, with the same outputs, by a
derivation corresponding node for node to the given one (at every judgment
the context overlaid on `Γ₁` and `Σ₁` joined). The side condition "no
location `Σ₁` adds is in `N`" is read by no rule and is dropped (stronger). -/
theorem lem_weaken_gs {Γ Γ₁ : TEnv} {Sg Sg₁ : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy} (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩)
    (hΓ : ∀ x t, Γ x = some t → Γ₁ x = some t) (hS : Sg ⊆ Sg₁)
    (havΓ : ∀ x t, Γ₁ x = some t → Γ x = none → t.loc.Avoids e)
    (havS : ∀ l ∈ Sg₁, l ∉ Sg → l.Avoids e) :
    ∃ D' : HasType DD FD Θ ⟨Γ₁, Sg₁, C, A, N, U, A', N', U', e, t⟩,
      DNode.Corr (wkJ Γ₁ Sg₁) (wkP Γ₁ Sg₁) (DNode.e _ _ D) (DNode.e _ _ D') := by
  have hw : WkOK Γ₁ Sg₁ Γ Sg e.atomBinders e.regionBinders := by
    refine ⟨fun y t h₁ h₂ => ?_, fun l hl hn => ?_⟩
    · obtain ⟨ha, hr⟩ := havΓ y t h₁ h₂
      exact ⟨ha _ rfl, hr _ rfl⟩
    · obtain ⟨ha, hr⟩ := havS l hl hn
      exact ⟨ha _ rfl, hr _ rfl⟩
  obtain ⟨D', c⟩ := D.weakenGS Γ₁ Sg₁ hw
  have hJ : wkJ Γ₁ Sg₁ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ = ⟨Γ₁, Sg₁, C, A, N, U, A', N', U', e, t⟩ := by
    simp only [wkJ, TEnv.overlay_of_le hΓ, Set.union_eq_right.2 hS]
  exact ⟨HasType.cast hJ D', by rw [DNode.e_hcast]; exact c⟩

end SoCal
