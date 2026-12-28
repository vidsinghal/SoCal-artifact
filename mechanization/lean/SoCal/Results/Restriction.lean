/-
lem:restriction-premise and lem:restriction-compose (inert allocation-family
restriction, def:inert-restriction).
-/
import SoCal.Results.WeakenGS
import SoCal.Results.Flow

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Region occurrence, read pointwise -/

theorem LocSet.not_mem_regions {X : LocSet} {R : Region} :
    R ∉ LocSet.regions X ↔ ∀ l ∈ X, l.pos.region ≠ R :=
  ⟨fun h l hl e => h ⟨l, hl, e⟩, fun h ⟨l, hl, e⟩ => h l hl e⟩

theorem TEnv.not_mem_regions {Γ : TEnv} {R : Region} :
    R ∉ Γ.regions ↔ ∀ x t, Γ x = some t → t.loc.pos.region ≠ R :=
  ⟨fun h x t hx e => h ⟨x, t, hx, e⟩, fun h ⟨x, t, hx, e⟩ => h x t hx e⟩

theorem CEnv.not_mem_regions {C : CEnv} {R : Region} :
    R ∉ C.regions ↔ ∀ l le, C l = some le → l.pos.region ≠ R ∧ R ∉ locRegions le.locs ∧ R ∉ le.bareRegions := by
  constructor
  · intro h l le hl
    exact ⟨fun e => h ⟨l, le, hl, Or.inl e⟩, fun e => h ⟨l, le, hl, Or.inr (Or.inl e)⟩,
      fun e => h ⟨l, le, hl, Or.inr (Or.inr e)⟩⟩
  · rintro h ⟨l, le, hl, e | e | e⟩
    exacts [(h l le hl).1 e, (h l le hl).2.1 e, (h l le hl).2.2 e]

theorem CEnv.not_mem_inertRegions {C : CEnv} {R : Region} :
    R ∉ C.inertRegions ↔
      ∀ l le, C l = some le → l.pos.region ≠ R ∧ R ∉ locRegions le.argLocs ∧ R ∉ le.bareRegions := by
  constructor
  · intro h l le hl
    exact ⟨fun e => h ⟨l, le, hl, Or.inl e⟩, fun e => h ⟨l, le, hl, Or.inr (Or.inl e)⟩,
      fun e => h ⟨l, le, hl, Or.inr (Or.inr e)⟩⟩
  · rintro h ⟨l, le, hl, e | e | e⟩
    exacts [(h l le hl).1 e, (h l le hl).2.1 e, (h l le hl).2.2 e]

theorem TEnv.extend_regions {Γ : TEnv} {bs : List (Var × LTy)} {R : Region}
    (h : R ∈ (TEnv.extend Γ bs).regions) : R ∈ Γ.regions ∨ ∃ b ∈ bs, b.2.loc.pos.region = R := by
  induction bs generalizing Γ with
  | nil => exact Or.inl h
  | cons b bs ih =>
    obtain ⟨y, t⟩ := b
    rcases ih h with ⟨z, s, hz, rfl⟩ | ⟨b, hb, rfl⟩
    · by_cases e : z = y
      · subst e; simp only [Function.update_self, Option.some.injEq] at hz; subst hz
        exact Or.inr ⟨_, List.mem_cons_self .., rfl⟩
      · rw [Function.update_of_ne e] at hz; exact Or.inl ⟨z, s, hz, rfl⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

/-! ### Inertness of a region at a judgment (def:inert-restriction, items 1–2) -/

/-- `R` is inert at an expression judgment: `A(R) = φ`, and `R` occurs in none
of the subject, `Γ, Σ, C, N, U` and the located result type. -/
def InertJ (R : Region) (J : Judg) : Prop :=
  J.A R = some .unstarted ∧ R ∉ J.e.regions ∧ R ∉ J.Γ.regions ∧ R ∉ LocSet.regions J.Sg ∧
    R ∉ J.C.inertRegions ∧ R ∉ LocSet.regions J.N ∧ R ∉ LocSet.regions J.U ∧ R ≠ J.t.loc.pos.region

/-- The same at a clause judgment. -/
def InertP (R : Region) (J : PJudg) : Prop :=
  J.A R = some .unstarted ∧ R ∉ J.pat.regions ∧ R ∉ J.Γ.regions ∧ R ∉ LocSet.regions J.Sg ∧
    R ∉ J.C.inertRegions ∧ R ∉ LocSet.regions J.N ∧ R ∉ LocSet.regions J.U ∧ R ≠ J.t.loc.pos.region

def DNode.Inert (R : Region) : DNode DD FD → Prop
  | .e _ J _ => InertJ R J
  | .p _ J _ => InertP R J

/-- What an inert region is at a judgment's outputs. -/
def InertOut (R : Region) (A' : AEnv) (N' U' : LocSet) : Prop :=
  A' R = some .unstarted ∧ R ∉ LocSet.regions N' ∧ R ∉ LocSet.regions U'

theorem regions_datacon_l {K : Con} {l : Loc} {vs : List Val} : l.pos.region ∈ (Expr.datacon K l vs).regions :=
  Expr.regions_mem_loc (by simp [Expr.locs])

theorem regions_val_getD {vs : List Val} {j : ℕ} {R : Region} (h : R ∈ (Expr.val (vs.getD j (.var ⟨0⟩))).regions) :
    ∃ v ∈ vs, R ∈ (Expr.val v).regions := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hj : vs[j]? with
  | none => rw [hj] at h; simp [Expr.regions, Expr.locs, Val.locs, Expr.bareRegions, locRegions] at h
  | some v => rw [hj, Option.getD_some] at h; exact ⟨v, List.mem_of_getElem? hj, h⟩

theorem mem_locs_getD {ls : List Loc} {d : Loc} {i : ℕ} (hd : d ∈ ls) : ls.getD i d ∈ ls := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ls[i]? with
  | none => exact hd
  | some l => exact List.mem_of_getElem? h

/-- T-Pattern's body premise is inert where its clause judgment is. -/
theorem inertP_body {R : Region} {τs'' : Ty} {ls : Loc} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {K : Con} {bs : List (Var × LTy)} {e : Expr} {t : LTy}
    (hi : InertP R ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', .mk K bs e, t⟩) :
    InertJ R ⟨TEnv.extend Γ bs, Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}, C, A, N, U, A', N', U', e, t⟩ := by
  obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
  have hb : ∀ b ∈ bs, b.2.loc.pos.region ≠ R := fun b hb h => he (by
    subst h
    simp only [Pat.regions, Pat.locs, locRegions, List.mem_append, List.mem_map]
    exact Or.inl ⟨b.2.loc, Or.inl ⟨b, hb, rfl⟩, rfl⟩)
  refine ⟨hA, fun h => he (Pat.regions_mk_e h), ?_, ?_, hC, hN, hU, ht⟩
  · intro h
    rcases TEnv.extend_regions h with h | ⟨b, hb', rfl⟩
    exacts [hΓ h, hb b hb' rfl]
  · rw [LocSet.not_mem_regions] at hS ⊢
    rintro m (hm | ⟨b, hb', rfl⟩)
    exacts [hS m hm, hb b hb']

/-- Inertness carries from a judgment to each premise and to the outputs, in a
clause-complete derivation. The second premise of T-Let is read at the first
premise's outputs: that is where clause-completeness is needed. -/
theorem HasType.inert (R : Region) {J : Judg} (D : HasType DD FD Θ J) :
    D.ClauseComplete → InertJ R J →
      InertOut R J.A' J.N' J.U' ∧ ∀ c ∈ (DNode.e _ J D).children, c.Inert R := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → InertJ R J →
      InertOut R J.A' J.N' J.U' ∧ ∀ c ∈ (DNode.e _ J D).children, c.Inert R)
    (motive_2 := fun Θ J D => D.ClauseComplete → InertP R J →
      InertOut R J.A' J.N' J.U' ∧ ∀ c ∈ (DNode.p _ J D).children, c.Inert R)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ hi
    exact ⟨⟨hi.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1⟩, by simp [DNode.children]⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ hi
    exact ⟨⟨hi.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1⟩, by simp [DNode.children]⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hi
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hl : R ≠ l.pos.region := fun h => he (h ▸ Expr.regions_mem_loc (by simp [Expr.locs]))
    have hi₁ : InertJ R ⟨Γ, Sg, C, A, N, U, A', N', U', e₁, ⟨τ₁, l⟩⟩ :=
      ⟨hA, fun h => he (Expr.regions_letE₁ h), hΓ, hS, hC, hN, hU, hl⟩
    obtain ⟨⟨hA', hN', hU'⟩, -⟩ := ih₁ hcc.1 hi₁
    have hi₂ : InertJ R ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U', A'', N'', U'', e₂, t₂⟩ := by
      refine ⟨hA', fun h => he (Expr.regions_letE₂ h), ?_, ?_, hC, hN', hU', ht⟩
      · rw [TEnv.not_mem_regions] at hΓ ⊢
        intro y t hy
        by_cases e : y = x
        · subst e; simp only [Function.update_self, Option.some.injEq] at hy; subst hy
          exact fun h => hl h.symm
        · simp only [Function.update_of_ne e] at hy; exact hΓ y t hy
      · rw [LocSet.not_mem_regions] at hS ⊢
        rintro m (hm | hm)
        · exact hS m hm
        · rw [Set.mem_singleton_iff] at hm; subst hm; exact fun h => hl h.symm
    refine ⟨(ih₂ hcc.2 hi₂).1, fun c hc => ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [hi₁, hi₂]
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hi
    obtain ⟨hne, -, hcl⟩ := hcc
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hls : R ≠ ls.pos.region := by
      rcases Dv.val_result rfl with ⟨y, rfl, hy⟩ | ⟨m, rfl, hm⟩
      · exact fun h => TEnv.not_mem_regions.1 hΓ y _ hy h.symm
      · simp only at hm; subst hm
        exact fun h => he (h ▸ Expr.regions_case_v (Expr.regions_mem_loc (by simp [Expr.locs, Val.locs])))
    have hiv : InertJ R ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τs'', ls⟩⟩ :=
      ⟨hA, fun h => he (Expr.regions_case_v h), hΓ, hS, hC, hN, hU, hls⟩
    have hip : ∀ i : Fin pats.length, InertP R ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', pats[i], t⟩ :=
      fun i => ⟨hA, fun h => he (Pat.regions_sub_case (List.getElem_mem _) h), hΓ, hS, hC, hN, hU, ht⟩
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    refine ⟨(ihp ⟨0, h0⟩ (hcl _) (hip _)).1, fun c hc => ?_⟩
    simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
    rcases hc with rfl | ⟨i, rfl⟩
    exacts [hiv, hip i]
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R₀ τ e t hA₀ hτ hfresh hN'' hres D ih hcc hi
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hR₀ : R₀ ≠ R := fun h => he (h ▸ Expr.regions_letloc_l (Loc.root L R₀) _ _)
    have hi' : InertJ R ⟨Γ, Sg, Function.update C (Loc.root L R₀) (some (.start R₀ τ)), A.start DD Θ R₀ L,
        N ∪ rootFamily DD Θ L R₀, U, A'', N'', U', e, t⟩ := by
      refine ⟨by simpa [AEnv.start, Function.update_of_ne (Ne.symm hR₀)] using hA, fun h => he (Expr.regions_letloc_e h),
        hΓ, hS, ?_, ?_, hU, ht⟩
      · rw [CEnv.not_mem_inertRegions] at hC ⊢
        intro m le hm
        by_cases e : m = Loc.root L R₀
        · subst e; simp only [Function.update_self, Option.some.injEq] at hm; subst hm
          refine ⟨hR₀, by simp [LocExpr.argLocs, locRegions], ?_⟩
          simp only [LocExpr.bareRegions, List.mem_singleton]; exact Ne.symm hR₀
        · simp only [Function.update_of_ne e] at hm; exact hC m le hm
      · rw [LocSet.not_mem_regions] at hN ⊢
        rintro m (hm | ⟨-, hm, -⟩)
        exacts [hN m hm, hm ▸ hR₀]
    refine ⟨(ih hcc hi').1, fun c hc => ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact hi'
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hi
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hρ : ρ.region ≠ R := fun h => he (h ▸ Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    have hi' : InertJ R ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
        U, A'', N'', U', e, t⟩ := by
      refine ⟨by simpa [AEnv.set, Function.update_of_ne (Ne.symm hρ)] using hA, fun h => he (Expr.regions_letloc_e h),
        hΓ, hS, ?_, ?_, hU, ht⟩
      · rw [CEnv.not_mem_inertRegions] at hC ⊢
        intro m le hm
        by_cases e : m = ⟨L, ρ⟩
        · subst e; simp only [Function.update_self, Option.some.injEq] at hm; subst hm
          exact ⟨hρ, by simp [LocExpr.argLocs, locRegions, Ne.symm hρ], by simp [LocExpr.bareRegions]⟩
        · simp only [Function.update_of_ne e] at hm; exact hC m le hm
      · rw [LocSet.not_mem_regions] at hN ⊢
        rintro m ⟨hm | ⟨-, hm, -⟩, -⟩
        exacts [hN m hm, hm ▸ hρ]
    refine ⟨(ih hcc hi').1, fun c hc => ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact hi'
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS₀ hU₀ hty hchain hfresh hN'' hres
      hF D ih hcc hi
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hρ : ρ.region ≠ R := fun h => he (h ▸ Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    have hi' : InertJ R ⟨Γ, Sg,
        Function.update C ⟨L, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)),
        A.set ρ.region (.started (famUpdate F ρ.path L)), N ∪ {⟨L, ρ⟩}, U, A'', N'', U', e, t⟩ := by
      refine ⟨by simpa [AEnv.set, Function.update_of_ne (Ne.symm hρ)] using hA, fun h => he (Expr.regions_letloc_e h),
        hΓ, hS, ?_, ?_, hU, ht⟩
      · rw [CEnv.not_mem_inertRegions] at hC ⊢
        intro m le hm
        by_cases e : m = ⟨L, ρ⟩
        · subst e; simp only [Function.update_self, Option.some.injEq] at hm; subst hm
          exact ⟨hρ, by simp [LocExpr.argLocs, locRegions, LTy.locs, Pos.child, Ne.symm hρ], by simp [LocExpr.bareRegions]⟩
        · simp only [Function.update_of_ne e] at hm; exact hC m le hm
      · rw [LocSet.not_mem_regions] at hN ⊢
        rintro m (hm | hm)
        · exact hN m hm
        · rw [Set.mem_singleton_iff] at hm; subst hm; exact hρ
    refine ⟨(ih hcc hi').1, fun c hc => ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact hi'
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS₀ hR hτ' hU₀ hN₀ hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hi
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hρ : ρ.region ≠ R := fun h => he (h ▸ Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    have hi' : InertJ R ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path},
        U, A'', N'', U', e, t⟩ := by
      refine ⟨by simpa [AEnv.set, Function.update_of_ne (Ne.symm hρ)] using hA, fun h => he (Expr.regions_letloc_e h),
        hΓ, hS, ?_, ?_, hU, ht⟩
      · rw [CEnv.not_mem_inertRegions] at hC ⊢
        intro m le hm
        by_cases e : m = ⟨L, ρ⟩
        · subst e; simp only [Function.update_self, Option.some.injEq] at hm; subst hm
          exact ⟨hρ, by simp [LocExpr.argLocs, locRegions, LTy.locs, Ne.symm hρ], by simp [LocExpr.bareRegions]⟩
        · simp only [Function.update_of_ne e] at hm; exact hC m le hm
      · rw [LocSet.not_mem_regions] at hN ⊢
        rintro m (hm | ⟨-, hm, -⟩)
        exacts [hN m hm, hm ▸ hρ]
    refine ⟨(ih hcc hi').1, fun c hc => ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact hi'
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN₀ hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc hi
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hρ : ρ.region ≠ R := fun h => he (h ▸ regions_datacon_l)
    have hval : ∀ j, R ∉ (Expr.val (vs.getD j (.var ⟨0⟩))).regions := fun j h => by
      obtain ⟨v, hv, h⟩ := regions_val_getD h
      exact he (Expr.regions_datacon_arg hv h)
    refine ⟨⟨by simpa [AEnv.set, Function.update_of_ne (Ne.symm hρ)] using hA, ?_, ?_⟩, fun c hc => ?_⟩
    · rw [LocSet.not_mem_regions] at hN ⊢
      rintro m ⟨⟨⟨hm, -⟩, -⟩, -⟩
      exact hN m hm
    · rw [LocSet.not_mem_regions] at hU ⊢
      rintro m (⟨⟨hm, -⟩, -⟩ | hm)
      · exact hU m hm
      · rw [Set.mem_singleton_iff] at hm; subst hm; exact hρ
    · simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨hA, hval _, hΓ, hS, hC, hN, hU, fun h => hρ h.symm⟩
      · exact ⟨hA, hval _, hΓ, hS, hC, hN, hU, fun h => hρ h.symm⟩
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink hA₀
      hlinks hsrcs hothers Dargs ih hcc hi
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hlocs' : ∀ l ∈ locs, l.pos.region ≠ R := fun l hl h =>
      he (h ▸ Expr.regions_mem_loc (by simp [Expr.locs, hl]))
    have hlout : lout ∈ locs := List.mem_of_getElem? hout
    refine ⟨⟨hA, ?_, ?_⟩, fun c hc => ?_⟩
    · rw [LocSet.not_mem_regions] at hN ⊢
      rintro m ⟨hm, -⟩
      exact hN m hm
    · rw [LocSet.not_mem_regions] at hU ⊢
      rintro m (hm | hm)
      · exact hU m hm
      · rw [Set.mem_singleton_iff] at hm; subst hm; exact hlocs' _ hlout
    · simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact ⟨hA, fun h => he (Expr.regions_app_arg (List.getElem_mem _) h), hΓ, hS, hC, hN, hU,
        fun h => hlocs' _ (mem_locs_getD hlout) h.symm⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR ih hcc hi
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩ := hi
    have hR₀ : R₀ ≠ R := fun h => he (by subst h; simp [Expr.regions, Expr.bareRegions])
    have hi' : InertJ R ⟨Γ, Sg, C, A.insertUnstarted R₀, N, U, A'', N', U', e, t⟩ :=
      ⟨by simpa [AEnv.insertUnstarted, Function.update_of_ne (Ne.symm hR₀)] using hA,
        fun h => he (Expr.regions_letregion h), hΓ, hS, hC, hN, hU, ht⟩
    obtain ⟨o₁, o₂, o₃⟩ := (ih hcc hi').1
    -- masking removes region `R₀ ≠ R` only
    refine ⟨⟨by simpa [AEnv.remove, Function.update_of_ne (Ne.symm hR₀)] using o₁, o₂,
      fun h => o₃ (LocSet.regions_mono (fun l hl => hl.1) h)⟩, fun c hc => ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact hi'
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hi
    have hi' := inertP_body hi
    refine ⟨(ih hcc hi').1, fun c hc => ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact hi'

/-! ### Every node of a clause-complete derivation -/

theorem DNode.subAt_append_bind (n : DNode DD FD) (a b : List ℕ) :
    n.subAt (a ++ b) = (n.subAt a).bind fun m => m.subAt b := by
  induction a generalizing n with
  | nil => simp [DNode.subAt]
  | cons i a ih =>
    simp only [List.cons_append, DNode.subAt]
    cases n.children[i]? with
    | none => rfl
    | some c => simp [ih]

theorem DNode.inert_child (R : Region) (n c : DNode DD FD) (hc : c ∈ n.children) (hcc : n.CC)
    (hi : n.Inert R) : c.Inert R := by
  cases n with
  | e Θ J D => exact (D.inert R hcc hi).2 c hc
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs _ _ _ _ _ _ _ D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact inertP_body hi

/-- In a clause-complete derivation, a region inert at the root is inert at
every judgment. -/
theorem DNode.inert_nodes (R : Region) (root : DNode DD FD) (hcc : root.CC) (hi : root.Inert R) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n → n.Inert R ∧ n.CC := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n hn
    simp only [DNode.subAt, Option.some.injEq] at hn
    subst hn; exact ⟨hi, hcc⟩
  | cons i a ih =>
    intro n hn
    simp only [DNode.subAt] at hn
    cases hc : root.children[i]? with
    | none => simp [hc] at hn
    | some c =>
      rw [hc, Option.bind_some] at hn
      have hmem : c ∈ root.children := List.mem_of_getElem? hc
      exact ih c ((DNode.child_facts root c hmem).1 hcc) (root.inert_child R c hmem hcc hi) n hn

/-- Below a node inert at `R`, every node's `Θ` agrees with it at `R`: a
T-LetRegion binds a region fresh for its input `A`, where `R` is a key. -/
theorem DNode.inert_theta (R : Region) (root : DNode DD FD) (hcc : root.CC) (hi : root.Inert R) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n → n.theta R = root.theta R := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n hn
    simp only [DNode.subAt, Option.some.injEq] at hn
    subst hn; rfl
  | cons i a ih =>
    intro n hn
    simp only [DNode.subAt] at hn
    cases hc : root.children[i]? with
    | none => simp [hc] at hn
    | some c =>
      rw [hc, Option.bind_some] at hn
      have hmem : c ∈ root.children := List.mem_of_getElem? hc
      rw [ih c ((DNode.child_facts root c hmem).1 hcc) (root.inert_child R c hmem hcc hi) n hn]
      by_cases hr : root.rule = .tRegion
      · rcases root with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
        · cases D with
          | tRegion Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR =>
            simp only [DNode.children, List.mem_singleton] at hmem
            subst hmem
            have hne' : R ≠ R' := by
              rintro rfl
              have hA : A R = some .unstarted := hi.1
              exact hfresh.2.2.2.1 (show (A R).isSome from by rw [hA]; rfl)
            simp only [DNode.theta]
            rw [Function.update_of_ne hne']
          | _ => simp [DNode.rule] at hr
        · cases D; simp [DNode.rule] at hr
      · exact congrFun (DNode.child_theta_of_ne hmem hr) R

/-! ### lem:restriction-premise -/

/-- The subject of a node. -/
def DNode.subject : DNode DD FD → Expr ⊕ Pat
  | .e _ J _ => .inl J.e
  | .p _ J _ => .inr J.pat

theorem QRestriction.root {Q : Finset Region} {M : MEnv} {D D₀ : Node Θ DD FD} (h : QRestriction Q M D D₀) :
    D.1 = D₀.1.restrict Q := by
  have := h.2 []
  simp only [DNode.subAt, DNode.Judgment, DNode.JudgR, Sum.inl.injEq] at this
  exact this.2

theorem QRestriction.node {Q : Finset Region} {M : MEnv} {D D₀ : Node Θ DD FD} (h : QRestriction Q M D D₀)
    {a : List ℕ} {n n₀ : DNode DD FD} (hn : (DNode.e _ _ D.2).subAt a = some n)
    (hn₀ : (DNode.e _ _ D₀.2).subAt a = some n₀) : n.rule = n₀.rule ∧ n.Judgment = n₀.JudgR Q := by
  have := h.2 a
  rw [hn, hn₀] at this
  exact this

/-- lem:restriction-premise's statement without its clause-completeness hypothesis, read at
the premises at the root's `Θ` (enough for the refutation in
`Findings.RestrictionPremise`). -/
def RestrictionPremiseStatement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  ∀ (Q : Finset Region) (M : MEnv) (D D₀ : Node Θ DD FD), QRestriction Q M D D₀ →
    ∀ (a : List ℕ) (n n₀ : DNode DD FD), (DNode.e _ _ D.2).subAt a = some n →
      (DNode.e _ _ D₀.2).subAt a = some n₀ →
      n.rule = n₀.rule ∧ n.subject = n₀.subject ∧
      ∀ (i : ℕ) (J J₀ : Judg) (E : HasType DD FD Θ J) (E₀ : HasType DD FD Θ J₀),
        n.children[i]? = some (.e _ J E) → n₀.children[i]? = some (.e _ J₀ E₀) →
        QRestriction Q M ⟨J, E⟩ ⟨J₀, E₀⟩

/-- lem:restriction-premise: the restricted derivation `D₀` is
clause-complete. Then `D` and `D₀` carry the same rule and subject at every
node, and at every node and every expression premise the subderivation of
`D` is the `Q`-restriction, against the same `M`, of `D₀`'s, each premise read
at its own region typing environment `Θ'` (the root's, or its extension below a
T-LetRegion; `Θ'` agrees with `Θ` at `Q`'s regions, `DNode.inert_theta`). -/
theorem lem_restriction_premise {Q : Finset Region} {M : MEnv} {D D₀ : Node Θ DD FD}
    (h : QRestriction Q M D D₀) (hcc : D₀.2.ClauseComplete) :
    ∀ (a : List ℕ) (n n₀ : DNode DD FD), (DNode.e _ _ D.2).subAt a = some n →
      (DNode.e _ _ D₀.2).subAt a = some n₀ →
      n.rule = n₀.rule ∧ n.subject = n₀.subject ∧
      ∀ (i : ℕ) (Θ' : Theta) (J J₀ : Judg) (E : HasType DD FD Θ' J) (E₀ : HasType DD FD Θ' J₀),
        n.children[i]? = some (.e Θ' J E) → n₀.children[i]? = some (.e Θ' J₀ E₀) →
        QRestriction (Θ := Θ') Q M ⟨J, E⟩ ⟨J₀, E₀⟩ := by
  intro a n n₀ hn hn₀
  obtain ⟨hr, hj⟩ := h.node hn hn₀
  refine ⟨hr, ?_, fun i Θ' J J₀ E E₀ hc hc₀ => ⟨fun R hR => ?_, fun b => ?_⟩⟩
  · cases n <;> cases n₀ <;> simp only [DNode.Judgment, DNode.JudgR, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hj <;> simp only [DNode.subject, hj, Judg.restrict, PJudg.restrict]
  · -- items 1 and 2 at the premise: inertness reaches every judgment of `D₀`
    obtain ⟨hA, he, hΓ, hS, hC, hN, hU, ht, hM⟩ := h.1 R hR
    have hsub : (DNode.e _ _ D₀.2).subAt (a ++ [i]) = some (DNode.e _ J₀ E₀) := by
      rw [DNode.subAt_append_bind, hn₀, Option.bind_some]; simp [DNode.subAt, hc₀]
    obtain ⟨⟨hA', he', hΓ', hS', hC', hN', hU', ht'⟩, -⟩ :=
      DNode.inert_nodes R (DNode.e _ _ D₀.2) hcc
        (show InertJ R D₀.1 from ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩) _ _ hsub
    have hθ : Θ' R = Θ R := DNode.inert_theta R (DNode.e _ _ D₀.2) hcc
      (show InertJ R D₀.1 from ⟨hA, he, hΓ, hS, hC, hN, hU, ht⟩) _ _ hsub
    refine ⟨hA', he', hΓ', hS', hC', hN', hU', ht', fun L π hm => hM L π ?_⟩
    obtain ⟨c, π₀, π₁, τR, τ₀, c₀, h1, h2, h3, h4⟩ := hm
    exact ⟨c, π₀, π₁, τR, τ₀, c₀, h1, h2, by rw [← hθ]; exact h3, h4⟩
  · -- the tree: `D`'s and `D₀`'s subtrees below the premise
    have := h.2 (a ++ i :: b)
    have e₁ : (DNode.e _ _ D.2).subAt (a ++ i :: b) = (DNode.e _ J E).subAt b := by
      rw [DNode.subAt_append_bind, hn, Option.bind_some]; simp [DNode.subAt, hc]
    have e₂ : (DNode.e _ _ D₀.2).subAt (a ++ i :: b) = (DNode.e _ J₀ E₀).subAt b := by
      rw [DNode.subAt_append_bind, hn₀, Option.bind_some]; simp [DNode.subAt, hc₀]
    rw [e₁, e₂] at this
    exact this

/-! ### lem:restriction-compose -/

theorem AEnv.removeSet_removeSet (A : AEnv) (Q Q' : Finset Region) :
    (A.removeSet Q).removeSet Q' = A.removeSet (Q ∪ Q') := by
  funext R
  simp only [AEnv.removeSet, Finset.mem_union]
  by_cases h : R ∈ Q <;> by_cases h' : R ∈ Q' <;> simp [h, h']

theorem DNode.JudgR_comp {Q Q' : Finset Region} {n n₀ : DNode DD FD} (h : n.Judgment = n₀.JudgR Q) :
    n.JudgR Q' = n₀.JudgR (Q ∪ Q') := by
  cases n <;> cases n₀ <;> simp only [DNode.Judgment, DNode.JudgR, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at h ⊢ <;> subst h <;>
    simp [Judg.restrict, PJudg.restrict, AEnv.removeSet_removeSet]

/-- lem:restriction-compose (Composition of inert restrictions). If `D` is the
`Q`-restriction of `D₀` and `D'` the `Q'`-restriction of `D`, both against
`M`, then `Q ∩ Q' = ∅` and `D'` is the `(Q ∪ Q')`-restriction of `D₀`. -/
theorem lem_restriction_compose {Q Q' : Finset Region} {M : MEnv} {D₀ D D' : Node Θ DD FD}
    (h₁ : QRestriction Q M D D₀) (h₂ : QRestriction Q' M D' D) :
    Disjoint Q Q' ∧ QRestriction (Q ∪ Q') M D' D₀ := by
  have hroot := h₁.root
  have hdis : Disjoint Q Q' := by
    rw [Finset.disjoint_left]
    intro R hR hR'
    have := (h₂.1 R hR').1
    rw [hroot] at this
    simp [Judg.restrict, AEnv.removeSet, hR] at this
  refine ⟨hdis, ⟨fun R hR => ?_, fun a => ?_⟩⟩
  · rcases Finset.mem_union.1 hR with hR | hR'
    · exact h₁.1 R hR
    · have hRQ : R ∉ Q := fun h => Finset.disjoint_left.1 hdis h hR'
      have := h₂.1 R hR'
      rw [hroot] at this
      simpa [Judg.restrict, AEnv.removeSet, hRQ] using this
  · have t₁ := h₁.2 a
    have t₂ := h₂.2 a
    cases e' : (DNode.e _ _ D'.2).subAt a with
    | none =>
      cases e : (DNode.e _ _ D.2).subAt a with
      | none =>
        rw [e, e'] at t₂
        rw [e] at t₁
        cases e₀ : (DNode.e _ _ D₀.2).subAt a with
        | none => trivial
        | some n₀ => rw [e₀] at t₁; exact t₁.elim
      | some n => rw [e, e'] at t₂; exact t₂.elim
    | some n' =>
      cases e : (DNode.e _ _ D.2).subAt a with
      | none => rw [e, e'] at t₂; exact t₂.elim
      | some n =>
        rw [e, e'] at t₂
        rw [e] at t₁
        cases e₀ : (DNode.e _ _ D₀.2).subAt a with
        | none => rw [e₀] at t₁; exact t₁.elim
        | some n₀ =>
          rw [e₀] at t₁
          exact ⟨t₂.1.trans t₁.1, t₂.2.trans (DNode.JudgR_comp t₁.2)⟩

/-- A let-descendant of a clause-complete derivation is clause-complete: the
discharge of lem:restriction-premise's hypothesis in lem:preservation-core,
where `D₀ ⪯_let D_root`. -/
theorem LetDescends.clauseComplete {d root : Node Θ DD FD} (h : LetDescends Θ DD FD d root)
    (hcc : root.2.ClauseComplete) : d.2.ClauseComplete := by
  induction h with
  | refl => exact hcc
  | step Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ _ ih => exact ih hcc.1

/-- lem:restriction-premise as lem:preservation-core reads it: at a
restriction `D_step` of a let-descendant `D₀` of a clause-complete `D_root`. -/
theorem lem_restriction_premise_of_descends {Q : Finset Region} {M : MEnv} {D D₀ Droot : Node Θ DD FD}
    (h : QRestriction Q M D D₀) (hd : LetDescends Θ DD FD D₀ Droot) (hcc : Droot.2.ClauseComplete) :
    ∀ (a : List ℕ) (n n₀ : DNode DD FD), (DNode.e _ _ D.2).subAt a = some n →
      (DNode.e _ _ D₀.2).subAt a = some n₀ →
      n.rule = n₀.rule ∧ n.subject = n₀.subject ∧
      ∀ (i : ℕ) (J J₀ : Judg) (E : HasType DD FD Θ J) (E₀ : HasType DD FD Θ J₀),
        n.children[i]? = some (.e _ J E) → n₀.children[i]? = some (.e _ J₀ E₀) →
        QRestriction Q M ⟨J, E⟩ ⟨J₀, E₀⟩ := fun a n n₀ hn hn₀ =>
  let h' := lem_restriction_premise h (hd.clauseComplete hcc) a n n₀ hn hn₀
  ⟨h'.1, h'.2.1, fun i J J₀ E E₀ => h'.2.2 i Θ J J₀ E E₀⟩

end SoCal
