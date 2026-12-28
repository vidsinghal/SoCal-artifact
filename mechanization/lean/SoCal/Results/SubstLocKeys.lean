/-
Trace keys under the one-root location substitution `σ` of lem:subst-loc.

`σ` acts on positions by `f := (LocSubst.one L L' R R' π').pos`: a position
`R.π` of the source region goes to `R'.(π' ++ π)` in the target subtree, and
every other position is fixed. `f` is not injective: it fixes the target
region `R'` while moving `R` into it. It is injective on the positions not at
`R'` (`substPos_injOn`), and that is the domain used below: every key a
derivation `R'` is fresh for names stands off `R'`.

`DNode.KCompat f Θ` (the key sets the derivation's own rules write
correspond) holds on that domain: a family (`letregion`, `start`) is written
only at a region other than `R`, which `f` fixes (`R ∉ e.bareRegions`); a
descendant set at `R.π` goes to the descendant set at `R'.(π' ++ π)`, by the
type agreement `typeAt(τ_{R'}, π') = τ_R` (`inDesc_pos`). The substitution
back, `R'.(π' ++ π) ↦ R.π`, undoes `f` on that domain.
-/
import SoCal.Results.MustAgreeRename

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

open SubstOne

/-! ### A node's key stands at a region its subject names -/

theorem DNode.subAt_split {n m : DNode DD FD} {a : List ℕ} (h : n.subAt a = some m) :
    (a = [] ∧ m = n) ∨ ∃ i c a', a = i :: a' ∧ n.children[i]? = some c ∧ c.subAt a' = some m := by
  cases a with
  | nil => simp only [DNode.subAt, Option.some.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  | cons i a =>
    simp only [DNode.subAt] at h
    cases hc : n.children[i]? with
    | none => rw [hc] at h; cases h
    | some c => rw [hc, Option.bind_some] at h; exact Or.inr ⟨i, c, a, rfl, hc, h⟩

/-- The goal: every key of the tree stands at a region its subject names,
and a family-writing node's at one of its bare regions. -/
def KeyIn (n : DNode DD FD) (rs bs : List Region) : Prop :=
  ∀ a m k, n.subAt a = some m → m.key = some k →
    k.region ∈ rs ∧ ((m.rule = .tRegion ∨ m.rule = .tStart) → k.region ∈ bs)

theorem KeyIn.mono {n : DNode DD FD} {rs bs rs' bs' : List Region} (h : KeyIn n rs bs)
    (hr : rs ⊆ rs') (hb : bs ⊆ bs') : KeyIn n rs' bs' := fun a m k hm hk =>
  ⟨hr (h a m k hm hk).1, fun hrule => hb ((h a m k hm hk).2 hrule)⟩

theorem KeyIn.node {n : DNode DD FD} {rs bs : List Region}
    (hroot : ∀ k, n.key = some k → k.region ∈ rs ∧ ((n.rule = .tRegion ∨ n.rule = .tStart) → k.region ∈ bs))
    (hch : ∀ (i : ℕ) c, n.children[i]? = some c → KeyIn c rs bs) : KeyIn n rs bs := by
  intro a m k hm hk
  rcases DNode.subAt_split hm with ⟨rfl, rfl⟩ | ⟨i, c, a', rfl, hc, hm'⟩
  · exact hroot k hk
  · exact hch i c hc a' m k hm' hk

theorem val_keyIn {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) (rs bs : List Region) :
    KeyIn (DNode.e _ J D) rs bs := by
  have : (DNode.e _ J D).key = none ∧ (DNode.e _ J D).children = [] := by
    cases D <;> simp_all [DNode.key, DNode.children, Expr.IsVal]
  refine KeyIn.node (fun k hk => by rw [this.1] at hk; cases hk) (fun i c hc => by rw [this.2] at hc; simp at hc)

theorem HasType.keyIn {J : Judg} (D : HasType DD FD Θ J) :
    KeyIn (DNode.e _ J D) J.e.regions J.e.bareRegions := by
  refine HasType.rec
    (motive_1 := fun Θ J D => KeyIn (DNode.e _ J D) J.e.regions J.e.bareRegions)
    (motive_2 := fun Θ J D => KeyIn (DNode.p _ J D) J.pat.regions J.pat.bareRegions)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; exact val_keyIn _ (by simp [Expr.IsVal]) _ _
  case tLoc => intros; exact val_keyIn _ (by simp [Expr.IsVal]) _ _
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂
    refine KeyIn.node (fun k hk => by simp [DNode.key] at hk) fun i c hc => ?_
    match i, hc with
    | 0, hc =>
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      exact ih₁.mono (fun r h => Expr.regions_letE₁ h)
        (fun r h => by simp [Expr.bareRegions, h])
    | 1, hc =>
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hc; subst hc
      exact ih₂.mono (fun r h => Expr.regions_letE₂ h)
        (fun r h => by simp [Expr.bareRegions, h])
    | _ + 2, hc => simp [DNode.children] at hc
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp
    refine KeyIn.node (fun k hk => by simp [DNode.key] at hk) fun i c hci => ?_
    cases i with
    | zero =>
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hci; subst hci
      exact val_keyIn _ (by simp [Expr.IsVal]) _ _
    | succ i =>
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hci
      split at hci
      · rename_i hi
        simp only [Option.some.injEq] at hci; subst hci
        have hm := List.getElem_mem hi (l := pats)
        exact (ihp ⟨i, hi⟩).mono (fun r h => Pat.regions_sub_case hm h)
          (fun r h => by simp only [Expr.bareRegions]; exact Pat.bareRegions_sub_list hm h)
      · cases hci
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih
    refine KeyIn.node (fun k hk => ?_) fun i c hc => ?_
    · simp only [DNode.key, Option.some.injEq] at hk; subst hk
      exact ⟨Expr.regions_letloc_le (Or.inr (by simp [LocExpr.bareRegions])),
        fun _ => by simp [Expr.bareRegions, LocExpr.bareRegions]⟩
    · match i, hc with
      | 0, hc =>
        simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
        exact ih.mono (fun r h => Expr.regions_letloc_e h)
          (fun r h => by simp [Expr.bareRegions, h])
      | _ + 1, hc => simp [DNode.children] at hc
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih
    refine KeyIn.node (fun k hk => ?_) fun i c hc => ?_
    · simp only [DNode.key, Option.some.injEq] at hk; subst hk
      exact ⟨Expr.regions_letloc_l ⟨L, ρ⟩ _ _, fun h => by simp [DNode.rule] at h⟩
    · match i, hc with
      | 0, hc =>
        simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
        exact ih.mono (fun r h => Expr.regions_letloc_e h)
          (fun r h => by simp [Expr.bareRegions, h])
      | _ + 1, hc => simp [DNode.children] at hc
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih
    refine KeyIn.node (fun k hk => ?_) fun i c hc => ?_
    · simp only [DNode.key, Option.some.injEq] at hk; subst hk
      exact ⟨Expr.regions_letloc_l ⟨L, ρ⟩ _ _, fun h => by simp [DNode.rule] at h⟩
    · match i, hc with
      | 0, hc =>
        simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
        exact ih.mono (fun r h => Expr.regions_letloc_e h)
          (fun r h => by simp [Expr.bareRegions, h])
      | _ + 1, hc => simp [DNode.children] at hc
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih
    refine KeyIn.node (fun k hk => ?_) fun i c hc => ?_
    · simp only [DNode.key, Option.some.injEq] at hk; subst hk
      exact ⟨Expr.regions_letloc_l ⟨L, ρ⟩ _ _, fun h => by simp [DNode.rule] at h⟩
    · match i, hc with
      | 0, hc =>
        simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
        exact ih.mono (fun r h => Expr.regions_letloc_e h)
          (fun r h => by simp [Expr.bareRegions, h])
      | _ + 1, hc => simp [DNode.children] at hc
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself
    refine KeyIn.node (fun k hk => ?_) fun i c hc => ?_
    · simp only [DNode.key, Option.some.injEq] at hk; subst hk
      exact ⟨Expr.regions_mem_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs]), fun h => by simp [DNode.rule] at h⟩
    · have hmem := List.mem_of_getElem? hc
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hmem
      rcases hmem with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact val_keyIn _ (by simp [Expr.IsVal]) _ _
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs
    refine KeyIn.node (fun k hk => ?_) fun i c hc => ?_
    · simp only [DNode.key, Option.some.injEq] at hk; subst hk
      have hl : lout ∈ (Expr.app f locs vs).locs := by
        simp only [Expr.locs]; exact List.mem_append_left _ (List.mem_of_getElem? hout)
      exact ⟨Expr.regions_mem_loc hl, fun h => by simp [DNode.rule] at h⟩
    · have hmem := List.mem_of_getElem? hc
      simp only [DNode.children, List.mem_ofFn] at hmem
      obtain ⟨j, rfl⟩ := hmem
      exact val_keyIn _ (by simp [Expr.IsVal]) _ _
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih
    refine KeyIn.node (fun k hk => ?_) fun i c hc => ?_
    · simp only [DNode.key, Option.some.injEq] at hk; subst hk
      exact ⟨by simp [Expr.regions, Expr.bareRegions], fun _ => by simp [Expr.bareRegions]⟩
    · match i, hc with
      | 0, hc =>
        simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
        exact ih.mono (fun r h => Expr.regions_letregion h)
          (fun r h => by simp [Expr.bareRegions, h])
      | _ + 1, hc => simp [DNode.children] at hc
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih
    refine KeyIn.node (fun k hk => by simp [DNode.key] at hk) fun i c hc => ?_
    match i, hc with
    | 0, hc =>
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      exact ih.mono (fun r h => Pat.regions_mk_e h) (fun r h => by simpa [Pat.bareRegions] using h)
    | _ + 1, hc => simp [DNode.children] at hc

/-! ### The position map, its domain of injectivity, and its inverse there -/

section Maps
variable (L L' : Atom) (R R' : Region) (π' : Path)

/-- The substitution back: `R'.(π' ++ π) ↦ R.π`, every other position fixed. -/
def unsubstPos (q : Pos) : Pos :=
  if q.region = R' ∧ π' <+: q.path then ⟨R, q.path.drop π'.length⟩ else q

variable {L L' R R' π'}

theorem unsubst_subst (hRR' : R ≠ R') {q : Pos} (hq : q.region ≠ R') :
    unsubstPos R R' π' ((LocSubst.one L L' R R' π').pos q) = q := by
  obtain ⟨r, p⟩ := q
  rw [pos_eq]
  by_cases h : r = R
  · subst h
    simp [unsubstPos]
  · simp only [h, if_false, unsubstPos]
    simp only at hq
    simp [hq]

theorem substPos_injOn (hRR' : R ≠ R') :
    Set.InjOn (LocSubst.one L L' R R' π').pos {q | q.region ≠ R'} := fun _ h₁ _ h₂ h =>
  pos_inj hRR' h₁ h₂ h

theorem substPos_region_ne {q : Pos} (hq : q.region ≠ R') (hRR' : R ≠ R') :
    ((LocSubst.one L L' R R' π').pos q).region ≠ R ∨ ((LocSubst.one L L' R R' π').pos q) = q := by
  rw [pos_region]
  by_cases h : q.region = R
  · left; rw [if_pos h]; exact Ne.symm hRR'
  · right; exact pos_fixed h

end Maps

/-! ### Key-set compatibility on the domain -/

section Compat
variable {L L' : Atom} {R R' : Region} {π' : Path} {τR τ' : Ty}

theorem descKeys_subst (hθR : Θ R = some τR) (hθR' : Θ R' = some τ') (hty : TypeAt DD τ' π' τR)
    (ρ : Pos) :
    (LocSubst.one L L' R R' π').pos '' descKeys DD Θ ρ =
      descKeys DD Θ ((LocSubst.one L L' R R' π').pos ρ) := by
  ext q
  constructor
  · rintro ⟨⟨r, q₀⟩, ⟨hr, hd⟩, rfl⟩
    simp only at hr; subst hr
    refine ⟨?_, (inDesc_pos hθR hθR' hty).2 ⟨q₀, hd, rfl⟩⟩
    rw [pos_region, pos_region]
  · rintro ⟨hr, hd⟩
    obtain ⟨q₀, hd₀, hq⟩ := (inDesc_pos hθR hθR' hty).1 hd
    refine ⟨⟨ρ.region, q₀⟩, ⟨rfl, hd₀⟩, ?_⟩
    obtain ⟨r, p⟩ := q
    simp only at hr hq
    subst hq
    have : ((LocSubst.one L L' R R' π').pos ⟨ρ.region, q₀⟩).region = r := by
      rw [hr, pos_region, pos_region]
    rw [← this]

theorem famKeys_subst_fixed {R₀ : Region} (h : R₀ ≠ R) :
    (LocSubst.one L L' R R' π').pos '' famKeys DD Θ R₀ =
      famKeys DD Θ ((LocSubst.one L L' R R' π').pos ⟨R₀, []⟩).region := by
  rw [pos_fixed (ρ := ⟨R₀, []⟩) h]
  ext q
  constructor
  · rintro ⟨q₀, hq₀, rfl⟩
    rw [pos_fixed (by rw [hq₀.1]; exact h)]; exact hq₀
  · intro hq
    exact ⟨q, hq, pos_fixed (by rw [hq.1]; exact h)⟩

/-- Under `σ`'s keyed shape, corresponding nodes read one `Θ`: `σ` fixes every
binder region (none is `R`, `R ∉ e.bareRegions`), and the annotations agree. -/
theorem HasType.theta_subst {J : Judg} (D : HasType DD FD Θ J) (hnostart : R ∉ J.e.bareRegions)
    {n' : DNode DD FD} (hs : DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.e _ J D) n')
    (h₀ : n'.theta = Θ) :
    ∀ a m m', (DNode.e _ J D).subAt a = some m → n'.subAt a = some m' → m'.theta = m.theta := by
  refine hs.theta_rel (fun Θa Θb => Θb = Θa) h₀ fun a m m' hm hm' hΘ => ?_
  obtain ⟨m'', hm'', -, hk, ha⟩ := (hs a).1 m hm
  rw [hm'] at hm''; cases hm''
  simp only [DNode.childTheta, ha, hk, hΘ]
  cases hma : m.annot with
  | none => rfl
  | some τ =>
    cases hmk : m.key with
    | none => rfl
    | some k =>
      have hkR : k.region ≠ R := fun e =>
        hnostart (e ▸ (D.keyIn a m k hm hmk).2 (Or.inl (DNode.rule_of_annot hma)))
      simp only [Option.map_some, pos_region, if_neg hkR]

/-- `KCompat` for `σ`'s position map, at a derivation with no `start` and no
`letregion` binder at the source region `R`, under the type agreement. -/
theorem HasType.kcompat_subst (hθR : Θ R = some τR) (hθR' : Θ R' = some τ') (hty : TypeAt DD τ' π' τR)
    {J : Judg} (D : HasType DD FD Θ J) (hnostart : R ∉ J.e.bareRegions) (hR' : R' ∉ J.e.regions)
    {n' : DNode DD FD} (hs : DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.e _ J D) n')
    (h₀ : n'.theta = Θ) :
    DNode.KCompat (LocSubst.one L L' R R' π').pos (DNode.e _ J D) n' := by
  intro a m m' hm hm'
  have hΘ := D.theta_subst hnostart hs h₀ a m m' hm hm'
  have hext := DNode.subAt_theta_ext hm
  unfold DNode.NodeCompat; rw [hΘ]
  refine ⟨fun R₀ hrule hk => famKeys_subst_fixed fun e => hnostart ?_,
    fun ρ _ _ => descKeys_subst (hext _ _ hθR) (hext _ _ hθR') hty ρ,
    fun R₀ hrule hk => ?_⟩
  · have := (D.keyIn a m ⟨R₀, []⟩ hm hk).2 (Or.inr hrule)
    simpa [e] using this
  · have hin := D.keyIn a m ⟨R₀, []⟩ hm hk
    have hR₀ : R₀ ≠ R := fun e => hnostart (by simpa [e] using hin.2 (Or.inl hrule))
    have hR₀' : R₀ ≠ R' := fun e => hR' (by simpa [e] using hin.1)
    refine ⟨fun q hq => by rw [pos_region, pos_region]; simp [hq, hR₀], fun c _ t _ blk _ ev _ he => ?_⟩
    rw [pos_region, pos_region] at he
    simp only [hR₀, if_false] at he
    split_ifs at he with h
    · exact absurd he.symm hR₀'
    · exact he

end Compat

/-! ### Trace keys off the target region -/

/-- Every event key of a derivation whose subject does not name `R'` stands
off `R'`. -/
theorem HasType.evAt_off {J : Judg} (D : HasType DD FD Θ J) {R' : Region} (hR' : R' ∉ J.e.regions)
    {q : Pos} (hq : EvAtNode (DNode.e _ J D) q) : q.region ≠ R' := by
  obtain ⟨a, m, k, hm, hk, hq⟩ := hq
  rw [hq]
  exact fun e => hR' (e ▸ (D.keyIn a m k hm hk).1)

/-! ### MustAgree keys stand at node keys' regions -/

theorem PatType.traces_evAt {J : PJudg} (D : PatType DD FD Θ J) :
    ∀ t ∈ D.traces, ∀ blk ∈ t, ∀ ev ∈ blk, EvAtNode (DNode.p _ J D) (AEvent.key ev) := by
  cases D with
  | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dc =>
    intro t ht blk hb ev hev
    exact EvAtNode.child (i := 0) rfl (Dc.traces_evAt t ht blk hb ev hev)

theorem W_evAt {n : DNode DD FD} {T : Set (List (Set AEvent))}
    (h : ∀ t ∈ T, ∀ blk ∈ t, ∀ ev ∈ blk, EvAtNode n (AEvent.key ev)) {q : Pos} (hq : q ∈ tracesW T) :
    EvAtNode n q := by
  obtain ⟨t, ht, blk, hb, o, hw⟩ := hq
  exact h t ht blk hb _ hw

theorem HasType.mustAgree_evAt {J : Judg} (D : HasType DD FD Θ J) :
    ∀ q ∈ D.mustAgree, EvAtNode (DNode.e _ J D) q := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ q ∈ D.mustAgree, EvAtNode (DNode.e _ J D) q)
    (motive_2 := fun Θ J D => ∀ q ∈ D.mustAgree, EvAtNode (DNode.p _ J D) q)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; simp_all [HasType.mustAgree]
  case tLoc => intros; simp_all [HasType.mustAgree]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ q hq
    rcases hq with hq | ⟨hq, -⟩
    · exact EvAtNode.child (i := 0) rfl (ih₁ q hq)
    · exact EvAtNode.child (i := 1) rfl (ih₂ q hq)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp q hq
    have hch : ∀ i : Fin pats.length, (DNode.e _ _ (HasType.tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat)).children[i.1 + 1]? =
        some (DNode.p _ _ (Dpat i)) := fun i => by simp [DNode.children, List.getElem?_ofFn]
    rcases hq with hq | ⟨hq, -⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
      exact EvAtNode.child (hch i) (ihp i q hi)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
      exact EvAtNode.child (hch i) (W_evAt (Dpat i).traces_evAt hi)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih q hq
    exact EvAtNode.child (i := 0) rfl (ih q hq.1)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih q hq
    rcases hq with hq | ⟨hq, -⟩
    · rw [Set.mem_singleton_iff.1 hq]; exact EvAtNode.root (k := ⟨R, []⟩) rfl rfl
    · exact EvAtNode.child (i := 0) rfl (ih q hq)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih q hq
    rcases hq with hq | ⟨hq, -⟩
    · rw [Set.mem_singleton_iff.1 hq]; exact EvAtNode.root (k := ρ) rfl rfl
    · exact EvAtNode.child (i := 0) rfl (ih q hq)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih q hq
    rcases hq with hq | ⟨hq, -⟩
    · rw [Set.mem_singleton_iff.1 hq]; exact EvAtNode.root (k := ρ) rfl rfl
    · exact EvAtNode.child (i := 0) rfl (ih q hq)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih q hq
    rcases hq with hq | ⟨hq, -⟩
    · rw [Set.mem_singleton_iff.1 hq]; exact EvAtNode.root (k := ρ) rfl rfl
    · exact EvAtNode.child (i := 0) rfl (ih q hq)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself q hq
    rw [Set.mem_singleton_iff.1 hq]; exact EvAtNode.root (k := ρ) rfl rfl
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs q hq
    rw [Set.mem_singleton_iff.1 hq]; exact EvAtNode.root (k := lout.pos) rfl rfl
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih q hq
    exact EvAtNode.child (i := 0) rfl (ih q hq)

/-! ### A keyed shape and its reverse -/

theorem DNode.key_family {m : DNode DD FD} {k : Pos} (hk : m.key = some k)
    (hr : m.rule = .tRegion ∨ m.rule = .tStart) : k = ⟨k.region, []⟩ := by
  rcases m with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · cases D <;> simp only [DNode.key, DNode.rule, Option.some.injEq, reduceCtorEq, or_self,
      false_or, or_false] at hk hr <;> subst hk <;> rfl
  · cases D; simp [DNode.rule] at hr

theorem RuleMatch.family {r r' : Rule} (h : RuleMatch r r') (hr : r' = .tRegion ∨ r' = .tStart) :
    r = .tRegion ∨ r = .tStart := by
  rcases h with rfl | ⟨-, h⟩
  · exact hr
  · rcases h with rfl | rfl <;> rcases hr with h | h <;> cases h

theorem RuleMatch.desc {r r' : Rule} (h : RuleMatch r r')
    (hr : r' = .tAdvTags ∨ r' = .tAfter ∨ r' = .tData) : r = .tAdvTags ∨ r = .tAfter ∨ r = .tData := by
  rcases h with rfl | ⟨-, h⟩
  · exact hr
  · rcases h with rfl | rfl <;> rcases hr with h | h | h <;> cases h

section Back
variable {Θ' : Theta} {f g : Pos → Pos}

theorem DNode.ShapeK.back {n : DNode DD FD} {n' : DNode DD FD} (h : DNode.ShapeK f n n')
    (hgf : ∀ a m k, n.subAt a = some m → m.key = some k → g (f k) = k) : DNode.ShapeK g n' n := by
  intro a
  refine ⟨fun m' hm' => ?_, fun m hm => ?_⟩
  · obtain ⟨m, hm⟩ := (h a).2 m' hm'
    obtain ⟨m'', hm'', hr, hk, ha⟩ := (h a).1 m hm
    rw [hm'] at hm''; cases hm''
    refine ⟨m, hm, RuleMatch.symm hr, ?_, ha.symm⟩
    rw [hk]
    cases hmk : m.key with
    | none => rfl
    | some k => simp only [Option.map_some, Option.some.injEq]; exact (hgf a m k hm hmk).symm
  · obtain ⟨m', hm', -⟩ := (h a).1 m hm
    exact ⟨m', hm'⟩

/-- The key-set compatibility back: from `f`'s at every pair of corresponding
nodes, `g` undoing `f` at each key region, and `g`'s own region behaviour at
the T-LetRegion nodes of `n'` (`hreg`). -/
theorem DNode.KCompat.back {n : DNode DD FD} {n' : DNode DD FD} (h : DNode.ShapeK f n n')
    (hk : DNode.KCompat f n n')
    (hgf : ∀ a m k, n.subAt a = some m → m.key = some k → ∀ q : Pos, q.region = k.region → g (f q) = q)
    (hreg : ∀ a m' R₀, n'.subAt a = some m' → m'.rule = .tRegion → m'.key = some ⟨R₀, []⟩ →
      ∀ q : Pos, ((g q).region = (g ⟨R₀, []⟩).region ↔ q.region = R₀)) :
    DNode.KCompat g n' n := by
  intro a m' m hm' hm
  obtain ⟨m'', hm'', hr, hkey, -⟩ := (h a).1 m hm
  rw [hm'] at hm''; cases hm''
  have hkc := hk a m m' hm hm'
  have inv : ∀ k, m.key = some k → ∀ S : Set Pos, (∀ q ∈ S, q.region = k.region) → g '' (f '' S) = S := by
    intro k hmk S hS
    rw [Set.image_image]
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩; dsimp only; rwa [hgf a m k hm hmk q' (hS q' hq')]
    · intro hq; exact ⟨q, hq, hgf a m k hm hmk q (hS q hq)⟩
  refine ⟨fun R'' hrule hk' => ?_, fun ρ' hrule hk' => ?_, fun R'' hrule hk' => ?_⟩
  · have hrule₀ := hr.family (Or.inr hrule)
    rw [hk'] at hkey
    cases hmk : m.key with
    | none => rw [hmk] at hkey; cases hkey
    | some k =>
      rw [hmk, Option.map_some, Option.some.injEq] at hkey
      have hk0 := DNode.key_family hmk hrule₀
      have hrs : m.rule = .tStart := by
        rcases hr with e | ⟨h₁, h₂⟩
        · rw [e]; exact hrule
        · rcases h₂ with h₂ | h₂ <;> rw [h₂] at hrule <;> cases hrule
      have hfam := hkc.1 k.region hrs (by rw [hmk, ← hk0])
      rw [← hk0, ← hkey] at hfam
      simp only at hfam
      rw [← hfam, inv k hmk _ fun q hq => hq.1, hkey, hgf a m k hm hmk k rfl]
  · have hrule₀ := hr.desc hrule
    rw [hk'] at hkey
    cases hmk : m.key with
    | none => rw [hmk] at hkey; cases hkey
    | some k =>
      rw [hmk, Option.map_some, Option.some.injEq] at hkey
      subst hkey
      have hdesc := hkc.2.1 k hrule₀ hmk
      rw [← hdesc, inv k hmk _ fun q hq => hq.1, hgf a m k hm hmk k rfl]
  · have hreg' := hreg a m' R'' hm' hrule hk'
    exact ⟨fun q hq => (hreg' q).2 hq, fun c _ t _ blk _ ev _ he => (hreg' _).1 he⟩

end Back

/-! ### The facts, from a keyed shape both ways -/

theorem HasType.keyFacts {Θ' : Theta} {f g : Pos → Pos} {J J' : Judg} (D : HasType DD FD Θ J)
    (D' : HasType DD FD Θ' J') (hcc : D.ClauseComplete)
    (hs : DNode.ShapeK f (DNode.e _ J D) (DNode.e _ J' D')) (hs' : DNode.ShapeK g (DNode.e _ J' D') (DNode.e _ J D))
    (hk : DNode.KCompat f (DNode.e _ J D) (DNode.e _ J' D'))
    (hk' : DNode.KCompat g (DNode.e _ J' D') (DNode.e _ J D))
    (hgf : ∀ q, EvAtNode (DNode.e _ J D) q → g (f q) = q) :
    D'.ClauseComplete ∧ tracesW D'.traces = f '' tracesW D.traces ∧
      tracesWall D'.traces = f '' tracesWall D.traces ∧
      tracesFirstRead D'.traces = f '' tracesFirstRead D.traces ∧
      D'.mustAgree = f '' D.mustAgree := by
  obtain ⟨t, m⟩ := D.traceKeys _ _ hs hk
  obtain ⟨t', m'⟩ := D'.traceKeys _ _ hs' hk'
  simp only [DNode.traces, DNode.mustAgree] at t m t' m'
  have hcc' : D'.ClauseComplete := HasType.cc_of_shape hs.shape hcc
  have hkD := D.traces_evAt
  -- the keys `D'` names are images of `D`'s
  have img : ∀ tr ∈ D'.traces, ∀ blk ∈ tr, ∀ ev ∈ blk, ∃ k, EvAtNode (DNode.e _ J D) k ∧ AEvent.key ev = f k := by
    intro tr ht blk hb ev hev
    obtain ⟨tr₀, ht₀, blk₀, hb₀, ev₀, hev₀, he⟩ := skel_keys t tr ht blk hb ev hev
    exact ⟨_, hkD tr₀ ht₀ blk₀ hb₀ ev₀ hev₀, he⟩
  have back : ∀ S : Set Pos, (∀ q ∈ S, ∃ k, EvAtNode (DNode.e _ J D) k ∧ q = f k) → f '' (g '' S) = S := by
    intro S hS
    rw [Set.image_image]
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨k, hk, rfl⟩ := hS q' hq'
      dsimp only; rwa [hgf k hk]
    · intro hq
      obtain ⟨k, hk, rfl⟩ := hS q hq
      exact ⟨f k, hq, by dsimp only; rw [hgf k hk]⟩
  have hW : tracesW D'.traces = f '' tracesW D.traces := tracesW_rel t
  have hWimg : ∀ q ∈ tracesW D'.traces, ∃ k, EvAtNode (DNode.e _ J D) k ∧ q = f k := by
    rintro q ⟨tr, ht, blk, hb, o, hw⟩; exact img tr ht blk hb _ hw
  refine ⟨hcc', hW, ?_, ?_, ?_⟩
  · have hne' := D'.traces_nonempty hcc'
    have h₁ : f '' tracesWall D.traces ⊆ tracesWall D'.traces := by
      rw [← tracesWall_skel_id D'.traces, t]; exact tracesWall_skel_sup _ _
    have h₂ : g '' tracesWall D'.traces ⊆ tracesWall D.traces := by
      rw [← tracesWall_skel_id D.traces, t']; exact tracesWall_skel_sup _ _
    have hsub : tracesWall D'.traces ⊆ tracesW D'.traces := by
      intro q hq
      obtain ⟨tr, ht⟩ := hne'
      obtain ⟨blk, hb, o, hw⟩ := hq tr ht
      exact ⟨tr, ht, blk, hb, o, hw⟩
    refine Set.Subset.antisymm ?_ h₁
    calc tracesWall D'.traces = f '' (g '' tracesWall D'.traces) :=
          (back _ fun q hq => hWimg q (hsub hq)).symm
      _ ⊆ f '' tracesWall D.traces := Set.image_mono h₂
  · have hFk : ∀ q ∈ tracesFirstRead D.traces, EvAtNode (DNode.e _ J D) q := by
      rintro q ⟨tr, ht, i, hi, hr, -⟩; exact hkD tr ht _ (List.getElem_mem hi) _ hr
    have hFimg : ∀ q ∈ tracesFirstRead D'.traces, ∃ k, EvAtNode (DNode.e _ J D) k ∧ q = f k := by
      rintro q ⟨tr, ht, i, hi, hr, -⟩; exact img tr ht _ (List.getElem_mem hi) _ hr
    have h₁ : f '' tracesFirstRead D.traces ⊆ tracesFirstRead D'.traces := by
      rw [← tracesFirstRead_skel_id D'.traces, t]
      refine tracesFirstRead_skel_sup fun tr ht blk hb ev hev q hq he => ?_
      have := congrArg g he
      rwa [hgf _ (hkD tr ht blk hb ev hev), hgf q (hFk q hq)] at this
    have h₂ : g '' tracesFirstRead D'.traces ⊆ tracesFirstRead D.traces := by
      rw [← tracesFirstRead_skel_id D.traces, t']
      refine tracesFirstRead_skel_sup fun tr ht blk hb ev hev q hq he => ?_
      obtain ⟨k₁, hk₁, e₁⟩ := img tr ht blk hb ev hev
      obtain ⟨k₂, hk₂, e₂⟩ := hFimg q hq
      rw [e₁, e₂, hgf k₁ hk₁, hgf k₂ hk₂] at he
      rw [e₁, e₂, he]
    refine Set.Subset.antisymm ?_ h₁
    calc tracesFirstRead D'.traces = f '' (g '' tracesFirstRead D'.traces) := (back _ hFimg).symm
      _ ⊆ f '' tracesFirstRead D.traces := Set.image_mono h₂
  · have hMimg : ∀ q ∈ D'.mustAgree, ∃ k, EvAtNode (DNode.e _ J D) k ∧ q = f k := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := m hq
      exact ⟨k, D.mustAgree_evAt k hk, rfl⟩
    refine Set.Subset.antisymm m ?_
    calc f '' D.mustAgree ⊆ f '' (g '' D'.mustAgree) := Set.image_mono m'
      _ = D'.mustAgree := back _ hMimg

/-! ### lem:subst-loc: the keys -/

section SubstLocFacts
variable {L L' : Atom} {R R' : Region} {π' : Path}

/-- The trace keys under lem:subst-loc's substitution, on its actual domain.
At the substitution's hypotheses, the substituted derivation `Dσ` (built with
a keyed shape under `f := σ`'s position map) is clause-complete, and
`W(Dσ) = f(W(D))`, `W_all(Dσ) = f(W_all(D))`, `FirstRead(Dσ) = f(FirstRead(D))`,
`MustAgree(Dσ) = f(MustAgree(D))`. `f` is injective only off the target region
`R'` (`substPos_injOn`); every key `D` names stands there (`evAt_off`), and the
substitution back (`unsubstPos`) undoes `f` on that domain. -/
theorem lem_subst_loc_keys
    {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet}
    {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (hR' : R' ∉ e.regions ∧ R' ∉ Γ.regions ∧ R' ∉ LocSet.regions Sg ∧ R' ∉ C.regions ∧
      R' ∉ A.regionsOcc ∧ R' ∉ LocSet.regions N ∧ R' ∉ LocSet.regions U)
    (hL' : L' = L ∨ (L' ∉ e.atoms ∧ AtomFreshEnvs L' Γ Sg C A N U))
    (havoid : (⟨L', ⟨R', π'⟩⟩ : Loc).Avoids e)
    (hnostart : R ∉ e.bareRegions)
    (hroot : D.AfterRoot R)
    (htype : ∃ τR τ', Θ R = some τR ∧ Θ R' = some τ' ∧ TypeAt DD τ' π' τR)
    (hA : ∃ F, A R = some (.started F)) :
    ∃ D' : HasType DD FD Θ
      ⟨(LocSubst.one L L' R R' π').tenv Γ, (LocSubst.one L L' R R' π').locSet Sg,
        (LocSubst.one L L' R R' π').cenv C, (LocSubst.one L L' R R' π').aenv A,
        (LocSubst.one L L' R R' π').locSet N, (LocSubst.one L L' R R' π').locSet U,
        (LocSubst.one L L' R R' π').aenv A', (LocSubst.one L L' R R' π').locSet N',
        (LocSubst.one L L' R R' π').locSet U', (LocSubst.one L L' R R' π').expr e,
        (LocSubst.one L L' R R' π').lty t⟩,
      DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.e _ _ D) (DNode.e _ _ D') ∧
      D'.ClauseComplete ∧
      tracesW D'.traces = (LocSubst.one L L' R R' π').pos '' tracesW D.traces ∧
      tracesWall D'.traces = (LocSubst.one L L' R R' π').pos '' tracesWall D.traces ∧
      tracesFirstRead D'.traces = (LocSubst.one L L' R R' π').pos '' tracesFirstRead D.traces ∧
      D'.mustAgree = (LocSubst.one L L' R R' π').pos '' D.mustAgree := by
  obtain ⟨D', hs⟩ := lem_subst_loc_shape L L' R R' π' D hcc hR' hL' havoid hnostart hroot htype hA
  obtain ⟨τR, τ', hθR, hθR', hty⟩ := htype
  have hRR' : R ≠ R' := fun h => hR'.2.2.2.2.1 (by obtain ⟨F, hF⟩ := hA; rw [← h]; simp [AEnv.regionsOcc, hF])
  have hoff : ∀ a m k, (DNode.e _ _ D).subAt a = some m → m.key = some k → k.region ≠ R' :=
    fun a m k hm hk e' => hR'.1 (e' ▸ (D.keyIn a m k hm hk).1)
  have hs' : DNode.ShapeK (unsubstPos R R' π') (DNode.e _ _ D') (DNode.e _ _ D) :=
    hs.back fun a m k hm hk => unsubst_subst hRR' (hoff a m k hm hk)
  have hk := D.kcompat_subst (L := L) (L' := L') (π' := π') hθR hθR' hty hnostart hR'.1 hs rfl
  have hk' : DNode.KCompat (unsubstPos R R' π') (DNode.e _ _ D') (DNode.e _ _ D) := by
    refine DNode.KCompat.back hs hk (fun a m k hm hk q hq => unsubst_subst hRR' (by rw [hq]; exact hoff a m k hm hk))
      fun a m' R₀ hm' hrule hk' q => ?_
    -- a binder region of `Dσ` is one of `D`'s: neither `R` nor `R'`
    obtain ⟨m, hm⟩ := (hs a).2 m' hm'
    obtain ⟨m'', hm'', hr, hkey, -⟩ := (hs a).1 m hm
    rw [hm'] at hm''; cases hm''
    have hrm : m.rule = .tRegion := by
      rcases hr with e | ⟨-, h₂⟩
      · rw [e]; exact hrule
      · rcases h₂ with h₂ | h₂ <;> rw [h₂] at hrule <;> cases hrule
    rw [hk'] at hkey
    cases hmk : m.key with
    | none => rw [hmk] at hkey; cases hkey
    | some k =>
      rw [hmk, Option.map_some, Option.some.injEq] at hkey
      have hin := D.keyIn a m k hm hmk
      have hkR : k.region ≠ R := fun e => hnostart (e ▸ hin.2 (Or.inl hrm))
      have hkR' : k.region ≠ R' := fun e => hR'.1 (e ▸ hin.1)
      have e₀ : R₀ = k.region := by
        have := congrArg Pos.region hkey; rw [pos_region, if_neg hkR] at this; simpa using this
      subst e₀
      have hg : ∀ p : Pos, (unsubstPos R R' π' p).region = if p.region = R' ∧ π' <+: p.path then R else p.region := by
        intro p; simp only [unsubstPos]; split_ifs <;> rfl
      rw [hg, hg]
      simp only [hkR', false_and, if_false]
      split_ifs with h
      · exact ⟨fun e => absurd e.symm hkR, fun e => absurd (e ▸ h.1) hkR'⟩
      · exact Iff.rfl
  exact ⟨D', hs, D.keyFacts D' hcc hs hs' hk hk' fun q hq => unsubst_subst hRR' (D.evAt_off hR'.1 hq)⟩

end SubstLocFacts

/-- Keyed shapes compose: a chain of transformations (as in lem:preservation-ap:
freshening, `σ`, the weakenings, value substitution) is a keyed shape under the
composite position map. -/
theorem DNode.ShapeK.trans {f g : Pos → Pos} {n₁ : DNode DD FD} {n₂ : DNode DD FD}
    {n₃ : DNode DD FD} (h₁ : DNode.ShapeK f n₁ n₂) (h₂ : DNode.ShapeK g n₂ n₃) :
    DNode.ShapeK (g ∘ f) n₁ n₃ := by
  intro a
  refine ⟨fun m hm => ?_, fun m₃ hm₃ => ?_⟩
  · obtain ⟨m₂, hm₂, hr₁, hk₁, ha₁⟩ := (h₁ a).1 m hm
    obtain ⟨m₃, hm₃, hr₂, hk₂, ha₂⟩ := (h₂ a).1 m₂ hm₂
    refine ⟨m₃, hm₃, ?_, by rw [hk₂, hk₁, Option.map_map], ha₂.trans ha₁⟩
    rcases hr₁ with h | ⟨h₁, h₂⟩
    · rw [h]; exact hr₂
    · rcases hr₂ with h' | ⟨-, h'⟩
      · exact Or.inr ⟨h₁, h' ▸ h₂⟩
      · exact Or.inr ⟨h₁, h'⟩
  · obtain ⟨m₂, hm₂⟩ := (h₂ a).2 m₃ hm₃
    exact (h₁ a).2 m₂ hm₂

end SoCal
