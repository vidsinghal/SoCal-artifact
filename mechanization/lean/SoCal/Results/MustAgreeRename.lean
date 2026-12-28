/-
lem:mustagree-rename, item 2: agreement keys under the region renaming of
lem:subst-reg.

The renamed derivation `Dθ` corresponds to `D` node for node
(`lem_subst_reg`), so its keys are `θ`'s images (`DNode.Corr.shapeK`), and the
family and descendant key sets its rules write are `θ`'s images of `D`'s
(`regPath_rename`, `inDesc_rename`). `HasType.traceKeys` then gives the trace
skeleton and one inclusion for `MustAgree`; the renaming back, `R_f ↦ R`,
undoes `θ` on every key `D` names (none has region `R_f`) and gives the
others. (Item 1, atom renaming, is `lem_mustagree_rename_atom`.)
-/
import SoCal.Results.SubstReg
import SoCal.Results.TraceKeys

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

open RegRen

/-! ### Keys under the renaming -/

theorem Judg.keyOf_regRen (R Rf : Region) (r : Rule) (J : Judg) :
    Judg.keyOf r (judg R Rf J) = (Judg.keyOf r J).map (RegRen.pos R Rf) := by
  obtain ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ := J
  cases r <;> cases e <;>
    simp [Judg.keyOf, judg, Expr.headPos, RegRen.loc, RegRen.pos, RegRen.lty, LTy.mapLoc, Loc.root]

theorem Judg.annotOf_regRen (R Rf : Region) (r : Rule) (J : Judg) :
    Judg.annotOf r (judg R Rf J) = Judg.annotOf r J := by
  obtain ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ := J
  cases r <;> cases e <;> simp [Judg.annotOf, judg, Expr.regionAnnot]

theorem Judg.keyOf_region (r : Rule) (J : Judg) {k : Pos} (h : Judg.keyOf r J = some k) :
    k.region ∈ J.e.regions ∨ k.region = J.t.loc.pos.region := by
  obtain ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ := J
  cases r <;> simp only [Judg.keyOf, Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; exact Or.inr rfl)
    | (left
       cases e <;> simp only [Expr.headPos, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
         first
         | exact Expr.regions_mem_loc (by simp [Expr.locs])
         | simp [Expr.regions, Expr.bareRegions])

/-- A node's key stands at a region its judgment names. -/
theorem DNode.key_region {m : DNode DD FD} {k : Pos} (h : m.key = some k) : k.region ∈ m.regionsIn := by
  rcases m with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · rw [DNode.key_e] at h
    rcases Judg.keyOf_region _ _ h with h' | h'
    · simp only [DNode.regionsIn, Judg.regionsIn, Set.mem_union, Set.mem_setOf_eq]
      exact Or.inl (Or.inr h')
    · simp only [DNode.regionsIn, Judg.regionsIn, Set.mem_union, Set.mem_singleton_iff]
      exact Or.inr h'
  · rw [DNode.key_p] at h; cases h

/-! ### Every event key stands at some node's key region -/

def EvAtNode (n : DNode DD FD) (q : Pos) : Prop := ∃ a m k, n.subAt a = some m ∧ m.key = some k ∧ q.region = k.region

theorem EvAtNode.child {n c : DNode DD FD} {i : ℕ} (hc : n.children[i]? = some c) {q : Pos}
    (h : EvAtNode c q) : EvAtNode n q := by
  obtain ⟨a, m, k, hm, hk, hq⟩ := h
  exact ⟨i :: a, m, k, by simp [DNode.subAt, hc, hm], hk, hq⟩

theorem EvAtNode.root {n : DNode DD FD} {k q : Pos} (hk : n.key = some k) (hq : q.region = k.region) :
    EvAtNode n q := ⟨[], n, k, rfl, hk, hq⟩

theorem HasType.traces_evAt {J : Judg} (D : HasType DD FD Θ J) :
    ∀ t ∈ D.traces, ∀ blk ∈ t, ∀ ev ∈ blk, EvAtNode (DNode.e _ J D) (AEvent.key ev) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ t ∈ D.traces, ∀ blk ∈ t, ∀ ev ∈ blk, EvAtNode (DNode.e _ J D) (AEvent.key ev))
    (motive_2 := fun Θ J D => ∀ t ∈ D.traces, ∀ blk ∈ t, ∀ ev ∈ blk, EvAtNode (DNode.p _ J D) (AEvent.key ev))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; simp_all [HasType.traces]
  case tLoc => intros; simp_all [HasType.traces]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ t ht blk hb ev hev
    obtain ⟨t₁, ht₁, t₂', ht₂, rfl⟩ := ht
    rcases List.mem_append.1 hb with hb | hb
    · exact EvAtNode.child (i := 0) rfl (ih₁ t₁ ht₁ blk hb ev hev)
    · exact EvAtNode.child (i := 1) rfl (ih₂ t₂' ht₂ blk hb ev hev)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp tr ht blk hb ev hev
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact EvAtNode.child (i := i.1 + 1) (by simp [DNode.children, List.getElem?_ofFn])
      (ihp i tr hi blk hb ev hev)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih tr ht blk hb ev hev
    obtain ⟨t', ht', rfl⟩ := ht
    simp only [traceErase, List.mem_map] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact EvAtNode.child (i := 0) rfl (ih t' ht' b hb ev hev.1)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih tr ht blk hb ev hev
    obtain ⟨t', ht', rfl⟩ := ht
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Set.mem_singleton_iff.1 hev]; exact EvAtNode.root (k := ⟨R, []⟩) rfl rfl
    rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨π, -, rfl⟩ := hev
      exact EvAtNode.root (k := ⟨R, []⟩) rfl rfl
    · exact EvAtNode.child (i := 0) rfl (ih t' ht' blk hb ev hev)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih tr ht blk hb ev hev
    obtain ⟨t', ht', rfl⟩ := ht
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Set.mem_singleton_iff.1 hev]; exact EvAtNode.root (k := ρ) rfl rfl
    rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨q, -, rfl⟩ := hev
      exact EvAtNode.root (k := ρ) rfl rfl
    · exact EvAtNode.child (i := 0) rfl (ih t' ht' blk hb ev hev)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih tr ht blk hb ev hev
    obtain ⟨t', ht', rfl⟩ := ht
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Set.mem_singleton_iff.1 hev]; exact EvAtNode.root (k := ρ) rfl rfl
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Set.mem_singleton_iff.1 hev]; exact EvAtNode.root (k := ρ) rfl rfl
    · exact EvAtNode.child (i := 0) rfl (ih t' ht' blk hb ev hev)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih tr ht blk hb ev hev
    obtain ⟨t', ht', rfl⟩ := ht
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Set.mem_singleton_iff.1 hev]; exact EvAtNode.root (k := ρ) rfl rfl
    rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨q, -, rfl⟩ := hev
      exact EvAtNode.root (k := ρ) rfl rfl
    · exact EvAtNode.child (i := 0) rfl (ih t' ht' blk hb ev hev)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself tr ht blk hb ev hev
    rw [Set.mem_singleton_iff.1 ht] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Set.mem_singleton_iff.1 hev]; exact EvAtNode.root (k := ρ) rfl rfl
    rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨q, -, rfl⟩ := hev
      exact EvAtNode.root (k := ρ) rfl rfl
    · simp at hb
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs tr ht blk hb ev hev
    rw [Set.mem_singleton_iff.1 ht] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Set.mem_singleton_iff.1 hev]; exact EvAtNode.root (k := lout.pos) rfl rfl
    · simp at hb
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih tr ht blk hb ev hev
    exact EvAtNode.child (i := 0) rfl (ih tr ht blk hb ev hev)

/-- No key of a derivation `R_f` is fresh for stands at `R_f`. -/
theorem RegRen.FreshD.evAt {Rf : Region} {n : DNode DD FD} (h : FreshD Rf n) {q : Pos} (hq : EvAtNode n q) :
    q.region ≠ Rf := by
  obtain ⟨a, m, k, hm, hk, hq⟩ := hq
  rw [hq]
  exact fun e => h a m hm (e ▸ DNode.key_region hk)

/-! ### The renaming and its inverse on positions -/

theorem pos_inv₁ (R Rf : Region) {q : Pos} (hq : q.region ≠ Rf) : RegRen.pos Rf R (RegRen.pos R Rf q) = q := by
  obtain ⟨r, π⟩ := q
  simp only at hq
  by_cases h : r = R
  · subst h; simp [RegRen.pos, Region.rename]
  · simp [RegRen.pos, Region.rename, h, hq]

theorem pos_inv₂ (R Rf : Region) {q : Pos} (hq : q.region ≠ R ∨ R = Rf) :
    RegRen.pos R Rf (RegRen.pos Rf R q) = q := by
  obtain ⟨r, π⟩ := q
  rcases hq with hq | rfl
  · simp only at hq
    by_cases h : r = Rf
    · subst h; simp [RegRen.pos, Region.rename]
    · simp [RegRen.pos, Region.rename, h, hq]
  · simp [RegRen.pos, Region.rename]; split_ifs <;> simp_all

theorem pos_img (R Rf : Region) (q : Pos) : (RegRen.pos R Rf q).region ≠ R ∨ R = Rf := by
  by_cases h : R = Rf
  · exact Or.inr h
  · left; simp only [RegRen.pos, Region.rename]; split_ifs with h' <;> [exact Ne.symm h; exact h']

theorem theta_back (R Rf : Region) (Θ : Theta) {r : Region} (hr : r ≠ R ∨ R = Rf) :
    Θ (Region.rename Rf R r) = theta R Rf Θ r := by
  rcases hr with hr | rfl
  · by_cases h : r = Rf
    · subst h; simp [theta, Region.rename]
    · simp [theta, Region.rename, h]
  · simp [theta, Region.rename]; split_ifs <;> simp_all

/-! ### Key-set compatibility, both ways -/

theorem famKeys_rename (R Rf : Region) {R₀ : Region} (h : R₀ ≠ Rf) :
    RegRen.pos R Rf '' famKeys DD Θ R₀ =
      famKeys DD (theta R Rf Θ) (RegRen.pos R Rf ⟨R₀, []⟩).region := by
  ext q
  constructor
  · rintro ⟨⟨r, π⟩, ⟨hr, hp⟩, rfl⟩
    simp only at hr; subst hr
    exact ⟨rfl, (regPath_rename (R := R) h π).2 hp⟩
  · rintro ⟨hr, hp⟩
    obtain ⟨r, π⟩ := q
    simp only [RegRen.pos] at hr
    subst hr
    exact ⟨⟨R₀, π⟩, ⟨rfl, (regPath_rename (R := R) h π).1 hp⟩, rfl⟩

theorem descKeys_rename (R Rf : Region) {ρ : Pos} (h : ρ.region ≠ Rf) :
    RegRen.pos R Rf '' descKeys DD Θ ρ = descKeys DD (theta R Rf Θ) (RegRen.pos R Rf ρ) := by
  ext q
  constructor
  · rintro ⟨⟨r, π⟩, ⟨hr, hp⟩, rfl⟩
    simp only at hr; subst hr
    exact ⟨rfl, (inDesc_rename (R := R) h _ _).2 hp⟩
  · rintro ⟨hr, hp⟩
    obtain ⟨r, π⟩ := q
    simp only [RegRen.pos] at hr hp
    subst hr
    exact ⟨⟨ρ.region, π⟩, ⟨rfl, (inDesc_rename (R := R) h _ _).1 hp⟩, rfl⟩

theorem famKeys_rename' (R Rf : Region) {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {R₀ : Region} (h : R₀ ≠ Rf) :
    RegRen.pos R Rf '' famKeys DD Θ R₀ = famKeys DD Θ₂ (RegRen.pos R Rf ⟨R₀, []⟩).region := by
  ext q
  constructor
  · rintro ⟨⟨r, π⟩, ⟨hr, hp⟩, rfl⟩
    simp only at hr; subst hr
    exact ⟨rfl, (regPath_rename' hΘ h π).2 hp⟩
  · rintro ⟨hr, hp⟩
    obtain ⟨r, π⟩ := q
    simp only [RegRen.pos] at hr
    subst hr
    exact ⟨⟨R₀, π⟩, ⟨rfl, (regPath_rename' hΘ h π).1 hp⟩, rfl⟩

theorem descKeys_rename' (R Rf : Region) {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {ρ : Pos}
    (h : ρ.region ≠ Rf) :
    RegRen.pos R Rf '' descKeys DD Θ ρ = descKeys DD Θ₂ (RegRen.pos R Rf ρ) := by
  ext q
  constructor
  · rintro ⟨⟨r, π⟩, ⟨hr, hp⟩, rfl⟩
    simp only at hr; subst hr
    exact ⟨rfl, (inDesc_rename' hΘ h _ _).2 hp⟩
  · rintro ⟨hr, hp⟩
    obtain ⟨r, π⟩ := q
    simp only [RegRen.pos] at hr hp
    subst hr
    exact ⟨⟨ρ.region, π⟩, ⟨rfl, (inDesc_rename' hΘ h _ _).1 hp⟩, rfl⟩

theorem DNode.subAt_cons_append {n m c m₁ : DNode DD FD} {a b : List ℕ} {i : ℕ}
    (hm : n.subAt a = some m) (hc : m.children[i]? = some c) (hm₁ : c.subAt b = some m₁) :
    n.subAt (a ++ i :: b) = some m₁ := by
  induction a generalizing n with
  | nil =>
    simp only [DNode.subAt, Option.some.injEq] at hm; subst hm
    simp [DNode.subAt, hc, hm₁]
  | cons j a ih =>
    simp only [DNode.subAt, List.cons_append] at hm ⊢
    cases hcj : n.children[j]? with
    | none => simp [hcj] at hm
    | some cj => simp only [hcj, Option.bind_some] at hm ⊢; exact ih hm

/-- A property closed under taking premises holds at every subderivation. -/
theorem DNode.sub_closed {P : DNode DD FD → Prop}
    (hP : ∀ n c (i : ℕ), P n → n.children[i]? = some c → P c) :
    ∀ (a : List ℕ) (n m : DNode DD FD), P n → n.subAt a = some m → P m := by
  intro a
  induction a with
  | nil => intro n m h hm; simp only [DNode.subAt, Option.some.injEq] at hm; subst hm; exact h
  | cons i a ih =>
    intro n m h hm
    simp only [DNode.subAt] at hm
    cases hc : n.children[i]? with
    | none => simp [hc] at hm
    | some c => rw [hc, Option.bind_some] at hm; exact ih c m (hP n c i h hc) hm

theorem FreshD.sub {Rf : Region} {n m : DNode DD FD} {a : List ℕ} (h : FreshD Rf n)
    (hm : n.subAt a = some m) : FreshD Rf m :=
  DNode.sub_closed (P := FreshD Rf) (fun _ _ _ h hc => h.child hc) a n m h hm

/-- A derivation's traces name only keys at its nodes' key regions. -/
theorem DNode.traces_evAt (n : DNode DD FD) :
    ∀ t ∈ n.traces, ∀ blk ∈ t, ∀ ev ∈ blk, EvAtNode n (AEvent.key ev) := by
  rcases n with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · exact D.traces_evAt
  · cases D with
    | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dc =>
      intro t ht blk hb ev hev
      exact EvAtNode.child (i := 0) rfl (Dc.traces_evAt t ht blk hb ev hev)

/-- Corresponding nodes of the renamed derivation read `θ(Θ)` where they read
anything (`ThetaR`), below every binder. -/
theorem theta_corr (R Rf : Region) {n n' : DNode DD FD} (hf : FreshD Rf n)
    (hs : DNode.ShapeK (RegRen.pos R Rf) n n') (h₀ : ThetaR R Rf n.theta n'.theta) :
    ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → ThetaR R Rf m.theta m'.theta := by
  refine hs.theta_rel (fun Θa Θb => ThetaR R Rf Θa Θb) h₀ fun a m m' hm hm' hΘ => ?_
  obtain ⟨m'', hm'', -, hk, ha⟩ := (hs a).1 m hm
  rw [hm'] at hm''; cases hm''
  simp only [DNode.childTheta, ha, hk]
  cases hma : m.annot with
  | none => exact hΘ
  | some τ =>
    cases hmk : m.key with
    | none => exact hΘ
    | some k =>
      simp only [Option.map_some, RegRen.pos_region]
      exact hΘ.update (fun e => hf a m hm (e ▸ DNode.key_region hmk)) τ

/-- The renaming carries the key sets `D`'s rules write onto `Dθ`'s. -/
theorem kcompat_rename (R Rf : Region) {n n' : DNode DD FD} (hf : FreshD Rf n)
    (hs : DNode.ShapeK (RegRen.pos R Rf) n n') (h₀ : ThetaR R Rf n.theta n'.theta) :
    DNode.KCompat (RegRen.pos R Rf) n n' := by
  intro a m m' hm hm'
  have hΘ := theta_corr R Rf hf hs h₀ a m m' hm hm'
  have hmk : ∀ k, m.key = some k → k.region ≠ Rf := fun k h e => hf a m hm (e ▸ DNode.key_region h)
  refine ⟨fun R₀ _ hk => famKeys_rename' R Rf hΘ (hmk _ hk), fun ρ _ hk => descKeys_rename' R Rf hΘ (hmk _ hk),
    fun R₀ _ hk => ⟨fun q hq => by simp [hq], fun c hc t ht blk hb ev hev he => ?_⟩⟩
  -- an event of the body names a key region of the body, which is not `R_f`
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
  have hfc : FreshD Rf c := (FreshD.sub hf hm).child hi
  have hev' := RegRen.FreshD.evAt hfc (c.traces_evAt t ht blk hb ev hev)
  simp only [RegRen.pos_region] at he
  exact rename_inj hev' (hmk _ hk) he

/-- The renaming back carries `Dθ`'s family and descendant key sets onto `D`'s. -/
theorem kcompat_back (R Rf : Region) {n n' : DNode DD FD} (hf : FreshD Rf n)
    (hs : DNode.ShapeK (RegRen.pos R Rf) n n') (h₀ : ThetaR R Rf n.theta n'.theta) :
    DNode.KCompat (RegRen.pos Rf R) n' n := by
  intro a m' m hm' hm
  have hΘ := theta_corr R Rf hf hs h₀ a m m' hm hm'
  obtain ⟨m'', hm'', hr, hk⟩ := (hs a).1 m hm
  rw [hm'] at hm''; cases hm''
  have hk := hk.1
  have hmk : ∀ k, m.key = some k → k.region ≠ Rf := fun k h e => hf a m hm (e ▸ DNode.key_region h)
  have inv_image : ∀ S : Set Pos, (∀ q ∈ S, q.region ≠ Rf) →
      RegRen.pos Rf R '' (RegRen.pos R Rf '' S) = S := by
    intro S hS
    rw [Set.image_image]
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩; dsimp only; rwa [pos_inv₁ R Rf (hS q' hq')]
    · intro hq; exact ⟨q, hq, pos_inv₁ R Rf (hS q hq)⟩
  -- every key region of `n'` is an image: not `R`, unless `R = R_f`
  have himg : ∀ b k' (m₁ : DNode DD FD), n'.subAt b = some m₁ → m₁.key = some k' →
      k'.region ≠ R ∨ R = Rf := by
    intro b k' m₁ hm₁ hk'
    obtain ⟨m₀, hm₀⟩ := (hs b).2 m₁ hm₁
    obtain ⟨m₂, hm₂, -, hk₂, -⟩ := (hs b).1 m₀ hm₀
    rw [hm₁] at hm₂; cases hm₂
    rw [hk₂] at hk'
    cases hk₀ : m₀.key with
    | none => rw [hk₀] at hk'; cases hk'
    | some k₀ =>
      rw [hk₀, Option.map_some, Option.some.injEq] at hk'
      subst hk'; exact pos_img R Rf k₀
  refine ⟨fun R' hrule hk' => ?_, fun ρ' hrule hk' => ?_, fun R' hrule hk' => ⟨fun q hq => by simp [hq],
    fun c hc t ht blk hb ev hev he => ?_⟩⟩
  · rw [hk'] at hk
    cases hmk' : m.key with
    | none => rw [hmk'] at hk; cases hk
    | some k =>
      rw [hmk', Option.map_some, Option.some.injEq] at hk
      have hkR := hmk k hmk'
      obtain ⟨R₀, π₀⟩ := k
      simp only [RegRen.pos, Pos.mk.injEq] at hk hkR
      obtain ⟨rfl, rfl⟩ := hk
      have hfk := famKeys_rename' (DD := DD) R Rf hΘ hkR
      have hback := congrArg Pos.region (pos_inv₁ R Rf (q := ⟨R₀, []⟩) hkR)
      simp only [RegRen.pos] at hfk hback ⊢
      rw [hback, ← hfk, inv_image _ fun q hq => by
        simp only [famKeys, Set.mem_setOf_eq] at hq; rw [hq.1]; exact hkR]
  · rw [hk'] at hk
    cases hmk' : m.key with
    | none => rw [hmk'] at hk; cases hk
    | some k =>
      rw [hmk', Option.map_some, Option.some.injEq] at hk
      have hkR := hmk k hmk'
      subst hk
      rw [pos_inv₁ R Rf hkR, ← descKeys_rename' R Rf hΘ hkR, inv_image _ fun q hq => by
        simp only [descKeys, Set.mem_setOf_eq] at hq; rw [hq.1]; exact hkR]
  · -- an event of the renamed body names an image key region
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨b, m₁, k', hm₁, hk₁, he₁⟩ := c.traces_evAt t ht blk hb ev hev
    have hx := himg _ k' m₁ (DNode.subAt_cons_append hm' hi hm₁) hk₁
    have hR' := himg a _ m' hm' hk'
    simp only [RegRen.pos_region] at he hR'
    rw [he₁] at he ⊢
    by_cases eR : R = Rf
    · subst eR
      have hid : ∀ x : Region, Region.rename R R x = x := fun x => by
        simp only [Region.rename]; split_ifs with h <;> simp [h]
      simpa [hid] using he
    · exact rename_inj (hx.resolve_right eR) (hR'.resolve_right eR) he

theorem shapeK_back (R Rf : Region) {J J' : Judg} {D : HasType DD FD Θ J}
    {D' : HasType DD FD (theta R Rf Θ) J'} (hf : FreshD Rf (DNode.e _ J D))
    (hs : DNode.ShapeK (RegRen.pos R Rf) (DNode.e _ J D) (DNode.e _ J' D')) :
    DNode.ShapeK (RegRen.pos Rf R) (DNode.e _ J' D') (DNode.e _ J D) := by
  intro a
  refine ⟨fun m' hm' => ?_, fun m hm => ?_⟩
  · obtain ⟨m, hm⟩ := (hs a).2 m' hm'
    obtain ⟨m'', hm'', hr, hk, ha⟩ := (hs a).1 m hm
    rw [hm'] at hm''; cases hm''
    refine ⟨m, hm, RuleMatch.symm hr, ?_, ha.symm⟩
    rw [hk]
    cases hmk : m.key with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact (pos_inv₁ R Rf fun e => hf a m hm (e ▸ DNode.key_region hmk)).symm
  · obtain ⟨m', hm', -⟩ := (hs a).1 m hm
    exact ⟨m', hm'⟩

/-! ### `W_all` and `FirstRead` through a skeleton -/

theorem tracesWall_skel_sup (f : Pos → Pos) (T : Set (List (Set AEvent))) :
    f '' tracesWall T ⊆ tracesWall (trSkel f T) := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨t, ht, rfl⟩
  obtain ⟨blk, hb, o, hw⟩ := hq t ht
  exact ⟨_, List.mem_map_of_mem hb, .phi, write_mem_skel.2 ⟨rfl, q, o, hw, rfl⟩⟩

theorem tracesFirstRead_skel_sup {f : Pos → Pos} {T : Set (List (Set AEvent))}
    (hinj : ∀ t ∈ T, ∀ blk ∈ t, ∀ ev ∈ blk, ∀ q ∈ tracesFirstRead T, f (AEvent.key ev) = f q → AEvent.key ev = q) :
    f '' tracesFirstRead T ⊆ tracesFirstRead (trSkel f T) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨t, ht, i, hi, hr, hbefore⟩ := hq
  refine ⟨_, ⟨t, ht, rfl⟩, i, by simpa using hi, ?_, fun j hj ev hev he => ?_⟩
  · rw [List.getElem_map]; exact read_mem_skel.2 ⟨q, hr, rfl⟩
  · rw [List.getElem_map] at hev
    obtain ⟨ev', hev', rfl⟩ := hev
    rw [AEvent.key_skel] at he
    have hj' : j < t.length := by omega
    exact hbefore j (by simpa using hj) ev' hev'
      (hinj t ht _ (List.getElem_mem hj') ev' hev' q ⟨t, ht, i, hi, hr, hbefore⟩ he)

/-- The event keys of a set of traces whose skeleton is another's image. -/
theorem skel_keys {f : Pos → Pos} {T T' : Set (List (Set AEvent))} (h : trSkel id T' = trSkel f T) :
    ∀ t' ∈ T', ∀ blk ∈ t', ∀ ev ∈ blk, ∃ t ∈ T, ∃ blk₀ ∈ t, ∃ ev₀ ∈ blk₀, AEvent.key ev = f (AEvent.key ev₀) := by
  intro t' ht' blk hb ev hev
  have hmem : List.map (Set.image (AEvent.skel id)) t' ∈ trSkel f T := h ▸ ⟨t', ht', rfl⟩
  obtain ⟨t, ht, he⟩ := hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < (List.map (Set.image (AEvent.skel f)) t).length := by rw [he]; simpa using hi
  have hblk : (List.map (Set.image (AEvent.skel f)) t)[i] = (List.map (Set.image (AEvent.skel id)) t')[i]'(by simpa using hi) := by
    simp only [he]
  rw [List.getElem_map, List.getElem_map] at hblk
  have : AEvent.skel id ev ∈ AEvent.skel f '' t[i]'(by simpa using hi') := hblk ▸ ⟨ev, hev, rfl⟩
  obtain ⟨ev₀, hev₀, he₀⟩ := this
  refine ⟨t, ht, _, List.getElem_mem (by simpa using hi'), ev₀, hev₀, ?_⟩
  have := congrArg AEvent.key he₀
  rw [AEvent.key_skel, AEvent.key_skel] at this
  exact this.symm

/-! ### The lemma -/

/-- lem:mustagree-rename, item 2, read off any node-for-node renamed derivation. For `D` clause-complete
and `R_f` fresh for it, the renamed derivation `Dθ` of lem:subst-reg (built
node for node) is clause-complete, and `W(Dθ) = θ(W(D))`,
`W_all(Dθ) = θ(W_all(D))`, `FirstRead(Dθ) = θ(FirstRead(D))`,
`MustAgree(Dθ) = θ(MustAgree(D))`, `θ` acting on positions by
`R.π ↦ R_f.π`. -/
theorem region_facts_of_corr (R Rf : Region) {J J' : Judg} (D : HasType DD FD Θ J)
    (D' : HasType DD FD (theta R Rf Θ) J')
    (hcc : D.ClauseComplete) (hfresh : FreshD Rf (DNode.e _ J D))
    (c : DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ J D) (DNode.e _ J' D')) :
    D'.ClauseComplete ∧
      tracesW D'.traces = RegRen.pos R Rf '' tracesW D.traces ∧
      tracesWall D'.traces = RegRen.pos R Rf '' tracesWall D.traces ∧
      tracesFirstRead D'.traces = RegRen.pos R Rf '' tracesFirstRead D.traces ∧
      D'.mustAgree = RegRen.pos R Rf '' D.mustAgree := by
  have hs : DNode.ShapeK (RegRen.pos R Rf) (DNode.e _ J D) (DNode.e _ _ D') :=
    c.shapeK (Judg.keyOf_regRen R Rf) (Judg.annotOf_regRen R Rf)
  have hs' := shapeK_back R Rf hfresh hs
  obtain ⟨t, m⟩ := D.traceKeys _ _ hs (kcompat_rename R Rf hfresh hs ThetaR.refl)
  obtain ⟨t', m'⟩ := D'.traceKeys _ _ hs' (kcompat_back R Rf hfresh hs ThetaR.refl)
  simp only [DNode.traces, DNode.mustAgree] at t m t' m'
  have hcc' : D'.ClauseComplete := HasType.cc_of_shape hs.shape hcc
  -- keys of `D` avoid `R_f`; keys of `D'` are images, so avoid `R` (or `R = R_f`)
  have hkD : ∀ tr ∈ D.traces, ∀ blk ∈ tr, ∀ ev ∈ blk, (AEvent.key ev).region ≠ Rf :=
    fun tr ht blk hb ev hev => RegRen.FreshD.evAt hfresh (D.traces_evAt tr ht blk hb ev hev)
  have hkD' : ∀ tr ∈ D'.traces, ∀ blk ∈ tr, ∀ ev ∈ blk, (AEvent.key ev).region ≠ R ∨ R = Rf := by
    intro tr ht blk hb ev hev
    obtain ⟨-, -, -, -, ev₀, -, he⟩ := skel_keys t tr ht blk hb ev hev
    rw [he]; exact pos_img R Rf _
  have hW : tracesW D'.traces = RegRen.pos R Rf '' tracesW D.traces := tracesW_rel t
  have hW' : tracesW D.traces = RegRen.pos Rf R '' tracesW D'.traces := tracesW_rel t'
  have hWk : ∀ q ∈ tracesW D.traces, q.region ≠ Rf := by
    rintro q ⟨tr, ht, blk, hb, o, hw⟩; exact hkD tr ht blk hb _ hw
  have hWk' : ∀ q ∈ tracesW D'.traces, q.region ≠ R ∨ R = Rf := by
    rintro q ⟨tr, ht, blk, hb, o, hw⟩; exact hkD' tr ht blk hb _ hw
  -- `θ ∘ θ⁻¹ = id` on what `D'` names
  have back : ∀ S : Set Pos, (∀ q ∈ S, q.region ≠ R ∨ R = Rf) →
      RegRen.pos R Rf '' (RegRen.pos Rf R '' S) = S := by
    intro S hS
    rw [Set.image_image]
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩; dsimp only; rwa [pos_inv₂ R Rf (hS q' hq')]
    · intro hq; exact ⟨q, hq, pos_inv₂ R Rf (hS q hq)⟩
  refine ⟨hcc', hW, ?_, ?_, ?_⟩
  · -- `W_all`
    have hne' := D'.traces_nonempty hcc'
    have h₁ : RegRen.pos R Rf '' tracesWall D.traces ⊆ tracesWall D'.traces := by
      rw [← tracesWall_skel_id D'.traces, t]; exact tracesWall_skel_sup _ _
    have h₂ : RegRen.pos Rf R '' tracesWall D'.traces ⊆ tracesWall D.traces := by
      rw [← tracesWall_skel_id D.traces, t']; exact tracesWall_skel_sup _ _
    have hsub : tracesWall D'.traces ⊆ tracesW D'.traces := by
      intro q hq
      obtain ⟨tr, ht⟩ := hne'
      obtain ⟨blk, hb, o, hw⟩ := hq tr ht
      exact ⟨tr, ht, blk, hb, o, hw⟩
    refine Set.Subset.antisymm ?_ h₁
    calc tracesWall D'.traces
        = RegRen.pos R Rf '' (RegRen.pos Rf R '' tracesWall D'.traces) :=
          (back _ fun q hq => hWk' q (hsub hq)).symm
      _ ⊆ RegRen.pos R Rf '' tracesWall D.traces := Set.image_mono h₂
  · -- `FirstRead`
    have hFk : ∀ q ∈ tracesFirstRead D.traces, q.region ≠ Rf := by
      rintro q ⟨tr, ht, i, hi, hr, -⟩; exact hkD tr ht _ (List.getElem_mem hi) _ hr
    have hFk' : ∀ q ∈ tracesFirstRead D'.traces, q.region ≠ R ∨ R = Rf := by
      rintro q ⟨tr, ht, i, hi, hr, -⟩; exact hkD' tr ht _ (List.getElem_mem hi) _ hr
    have h₁ : RegRen.pos R Rf '' tracesFirstRead D.traces ⊆ tracesFirstRead D'.traces := by
      rw [← tracesFirstRead_skel_id D'.traces, t]
      refine tracesFirstRead_skel_sup fun tr ht blk hb ev hev q hq he => ?_
      have := congrArg (RegRen.pos Rf R) he
      rwa [pos_inv₁ R Rf (hkD tr ht blk hb ev hev), pos_inv₁ R Rf (hFk q hq)] at this
    have h₂ : RegRen.pos Rf R '' tracesFirstRead D'.traces ⊆ tracesFirstRead D.traces := by
      rw [← tracesFirstRead_skel_id D.traces, t']
      refine tracesFirstRead_skel_sup fun tr ht blk hb ev hev q hq he => ?_
      have := congrArg (RegRen.pos R Rf) he
      rwa [pos_inv₂ R Rf (hkD' tr ht blk hb ev hev), pos_inv₂ R Rf (hFk' q hq)] at this
    refine Set.Subset.antisymm ?_ h₁
    calc tracesFirstRead D'.traces
        = RegRen.pos R Rf '' (RegRen.pos Rf R '' tracesFirstRead D'.traces) := (back _ hFk').symm
      _ ⊆ RegRen.pos R Rf '' tracesFirstRead D.traces := Set.image_mono h₂
  · -- `MustAgree`
    have hMk' : ∀ q ∈ D'.mustAgree, q.region ≠ R ∨ R = Rf := by
      intro q hq
      obtain ⟨q₀, -, rfl⟩ := m hq
      exact pos_img R Rf q₀
    refine Set.Subset.antisymm m ?_
    calc RegRen.pos R Rf '' D.mustAgree
        ⊆ RegRen.pos R Rf '' (RegRen.pos Rf R '' D'.mustAgree) := Set.image_mono m'
      _ = D'.mustAgree := back _ hMk'


/-- lem:mustagree-rename, item 2 (region renaming), at the expression
judgment: for `D` clause-complete and `R_f` fresh for it, the renamed
derivation `Dθ` of lem:subst-reg (built node for node) is clause-complete,
and `W(Dθ) = θ(W(D))`, `W_all(Dθ) = θ(W_all(D))`,
`FirstRead(Dθ) = θ(FirstRead(D))`, `MustAgree(Dθ) = θ(MustAgree(D))`, `θ`
acting on positions by `R.π ↦ R_f.π`. -/
theorem lem_mustagree_rename_region (R Rf : Region) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hfresh : FreshD Rf (DNode.e _ J D)) :
    ∃ D' : HasType DD FD (theta R Rf Θ) (judg R Rf J),
      DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ J D) (DNode.e _ _ D') ∧ D'.ClauseComplete ∧
      tracesW D'.traces = RegRen.pos R Rf '' tracesW D.traces ∧
      tracesWall D'.traces = RegRen.pos R Rf '' tracesWall D.traces ∧
      tracesFirstRead D'.traces = RegRen.pos R Rf '' tracesFirstRead D.traces ∧
      D'.mustAgree = RegRen.pos R Rf '' D.mustAgree :=
  let ⟨D', c⟩ := lem_subst_reg R Rf D hfresh
  ⟨D', c, region_facts_of_corr R Rf D D' hcc hfresh c⟩

theorem DNode.Corr.child {fe : Judg → Judg} {fp : PJudg → PJudg} {n : DNode DD FD}
    {n' : DNode DD FD} (h : DNode.Corr fe fp n n') {i : ℕ} {c : DNode DD FD} {c' : DNode DD FD}
    (hc : n.children[i]? = some c) (hc' : n'.children[i]? = some c') : DNode.Corr fe fp c c' := by
  intro a
  have := h (i :: a)
  simp only [DNode.subAt, hc, hc', Option.bind_some] at this
  exact this

/-- lem:mustagree-rename, item 2, at `T-Pattern`'s clause judgment. -/
theorem lem_mustagree_rename_region_pat (R Rf : Region) {J : PJudg} (D : PatType DD FD Θ J)
    (hcc : D.ClauseComplete) (hfresh : FreshD Rf (DNode.p _ J D)) :
    ∃ D' : PatType DD FD (theta R Rf Θ) (pjudg R Rf J),
      DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.p _ J D) (DNode.p _ _ D') ∧ D'.ClauseComplete ∧
      tracesW D'.traces = RegRen.pos R Rf '' tracesW D.traces ∧
      tracesWall D'.traces = RegRen.pos R Rf '' tracesWall D.traces ∧
      tracesFirstRead D'.traces = RegRen.pos R Rf '' tracesFirstRead D.traces ∧
      D'.mustAgree = RegRen.pos R Rf '' D.mustAgree := by
  obtain ⟨D', c⟩ := PatType.substReg R Rf D hfresh
  refine ⟨D', c, ?_⟩
  cases D with
  | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dc =>
    generalize hJ' : pjudg R Rf _ = J' at D' c
    cases D' with
    | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dc' =>
      have := region_facts_of_corr R Rf Dc Dc' hcc (hfresh.child (i := 0) rfl) (c.child (i := 0) rfl rfl)
      simpa only [PatType.traces, PatType.mustAgree, PatType.ClauseComplete] using this

end SoCal
