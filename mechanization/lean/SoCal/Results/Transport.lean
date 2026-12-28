/-
lem:transport: allocation-environment and pending-location transport.
-/
import SoCal.Results.TransportDefs

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- At every position of `MustAgree(D)` the derivation's own input observes
something (under `⊢data`, clause-complete). -/
theorem HasType.mustAgree_defined (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) : ∀ q ∈ D.mustAgree, ∃ o, AObs DD Θ J.A q o := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ q ∈ D.mustAgree, ∃ o, AObs DD Θ J.A q o)
    (motive_2 := fun Θ J D => D.ClauseComplete → ∀ q ∈ D.mustAgree, ∃ o, AObs DD Θ J.A q o)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq; simp [HasType.mustAgree] at hq
  case tLoc => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq; simp [HasType.mustAgree] at hq
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc q hq
    rcases hq with hq | ⟨hq, hnw⟩
    · exact ih₁ hcc.1 q hq
    · obtain ⟨o, ho⟩ := ih₂ hcc.2 q hq
      exact ⟨o, (D₁.obs_of_not_written hcc.1 hnw o).1 ho⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc q hq
    obtain ⟨-, -, hcl⟩ := hcc
    rcases hq with hq | ⟨hq, hnall⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
      exact ihp i (hcl i) q hi
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
      obtain ⟨κ, hκ⟩ : ∃ κ, q ∉ tracesW (Dpat κ).traces := by
        by_contra h; push_neg at h; exact hnall (Set.mem_iInter.2 h)
      obtain ⟨o, ho⟩ := (Dpat i).obs_of_written hwf (hcl i) hi
      exact ⟨o, (lem_silent_clause Dpat hcl κ hκ o).2 ho⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc q hq
    rcases hq with hq | ⟨hq, hnk⟩
    · rw [Set.mem_singleton_iff] at hq; subst hq; exact ⟨_, hA⟩
    · obtain ⟨o, ho⟩ := ih hcc q hq
      exact ⟨o, (obs_start_off hnk o).1 ho⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc q hq
    rcases hq with hq | ⟨hq, hnk⟩
    · rw [Set.mem_singleton_iff] at hq; subst hq; exact ⟨_, hA⟩
    · obtain ⟨o, ho⟩ := ih hcc q hq
      exact ⟨o, (obs_desc_off hF hnk o).1 ho⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc q hq
    rcases hq with hq | ⟨hq, hnk⟩
    · rw [Set.mem_singleton_iff] at hq; subst hq; exact ⟨_, hA⟩
    · obtain ⟨o, ho⟩ := ih hcc q hq
      exact ⟨o, (obs_point_off hF hnk o).1 ho⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc q hq
    rcases hq with hq | ⟨hq, hnk⟩
    · rw [Set.mem_singleton_iff] at hq; subst hq; exact ⟨_, hA⟩
    · obtain ⟨o, ho⟩ := ih hcc q hq
      exact ⟨o, (obs_desc_off hF hnk o).1 ho⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc q hq
    rw [HasType.mustAgree, Set.mem_singleton_iff] at hq; subst hq
    rcases Nat.eq_zero_or_pos (τs.length - numFactored τs τ) with h | h
    · exact ⟨_, (hAentry.2 h).1⟩
    · exact ⟨_, hAentry.1 h⟩
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ih hcc q hq
    rw [HasType.mustAgree, Set.mem_singleton_iff] at hq; subst hq
    exact ⟨_, hA⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc q hq
    obtain ⟨hq, hqR⟩ := hq
    obtain ⟨o, ho⟩ := ih hcc q hq
    rw [AObs.theta_update_ne hqR] at ho
    exact ⟨o, (aobs_congr_A (by simp [AEnv.insertUnstarted, Function.update_of_ne hqR]) o).1 ho⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc q hq
    exact ih hcc q hq

/-! ### Freshness premises under the replacement input -/

theorem atomFresh_transport {L : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A A₁ : AEnv} {N U ΔN : LocSet}
    {ab : List (Atom × Expr)} {rb : List (Region × Expr)} (h : AtomFreshEnvs L Γ Sg C A N U)
    (hwf : AEnv.WF DD Θ A₁) (hav : TAvoid (DD := DD) (Θ := Θ) A A₁ ab rb) (hΔ : DAvoid ΔN ab rb)
    (hL : L ∈ ab.map Prod.fst) : AtomFreshEnvs L Γ Sg C A₁ (N ∪ ΔN) U := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, h.2.2.2.2.2⟩
  · rintro ⟨R, F, π, hF, hπ⟩
    obtain ⟨τ, hτ, hdom⟩ := hwf R F hF
    have hp : PathOf DD τ π := (hdom π).1 (by simp [hπ])
    have hobs : AObs DD Θ A₁ ⟨R, π⟩ (.loc ⟨L, ⟨R, π⟩⟩) := ⟨⟨τ, hτ, hp⟩, Or.inr ⟨F, L, hF, hπ, rfl⟩⟩
    by_cases hA : AObs DD Θ A ⟨R, π⟩ (.loc ⟨L, ⟨R, π⟩⟩)
    · obtain ⟨-, ⟨-, h'⟩ | ⟨F', L', hF', hL', h'⟩⟩ := hA
      · cases h'
      · simp only [Obs.loc.injEq, Loc.mk.injEq, and_true] at h'
        subst h'
        exact h.2.2.2.1 ⟨R, F', π, hF', hL'⟩
    · exact (hav.1 _ _ hobs hA).2 _ rfl hL
  · rintro ⟨l, hl | hl, rfl⟩
    · exact h.2.2.2.2.1 ⟨l, hl, rfl⟩
    · exact (hΔ l hl).1 hL

theorem regionFresh_transport {R : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A A₁ : AEnv}
    {N U ΔN : LocSet} {ab : List (Atom × Expr)} {rb : List (Region × Expr)}
    (h : RegionFreshEnvs R Γ Sg C A N U) (hav : TAvoid (DD := DD) (Θ := Θ) A A₁ ab rb)
    (hΔ : DAvoid ΔN ab rb) (hR : R ∈ rb.map Prod.fst) : RegionFreshEnvs R Γ Sg C A₁ (N ∪ ΔN) U := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun h₁ => ?_, ?_, h.2.2.2.2.2⟩
  · cases hA : A R with
    | some _ => exact h.2.2.2.1 (by simp [AEnv.regionsOcc, hA])
    | none => exact hav.2 R h₁ hA hR
  · rintro ⟨l, hl | hl, rfl⟩
    · exact h.2.2.2.2.1 ⟨l, hl, rfl⟩
    · exact (hΔ l hl).2 hR

theorem agree_transfer {A A₁ : AEnv} {q : Pos} (h : ∃ o, AObs DD Θ A q o ∧ AObs DD Θ A₁ q o) :
    ∀ o, AObs DD Θ A q o → AObs DD Θ A₁ q o := by
  obtain ⟨o, h₁, h₂⟩ := h
  intro o' h'
  rw [AObs.functional h' h₁]; exact h₂

theorem mem_map_fst_of_sub {α : Type} {ab ab' : List (α × Expr)} (h : ∀ x ∈ ab', x ∈ ab) {a : α}
    (ha : a ∈ ab'.map Prod.fst) : a ∈ ab.map Prod.fst := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  exact List.mem_map_of_mem (h p hp)

theorem TAvoid.mono {A A₁ : AEnv} {ab ab' : List (Atom × Expr)} {rb rb' : List (Region × Expr)}
    (h : TAvoid (DD := DD) (Θ := Θ) A A₁ ab rb) (ha : ∀ x ∈ ab', x ∈ ab) (hr : ∀ x ∈ rb', x ∈ rb) :
    TAvoid (DD := DD) (Θ := Θ) A A₁ ab' rb' :=
  ⟨fun q o h₁ h₂ => let ⟨h₃, h₄⟩ := h.1 q o h₁ h₂
    ⟨fun h' => h₃ (mem_map_fst_of_sub hr h'), fun l e h' => h₄ l e (mem_map_fst_of_sub ha h')⟩,
   fun R h₁ h₂ h' => h.2 R h₁ h₂ (mem_map_fst_of_sub hr h')⟩

theorem DAvoid.mono {ΔN : LocSet} {ab ab' : List (Atom × Expr)} {rb rb' : List (Region × Expr)}
    (h : DAvoid ΔN ab rb) (ha : ∀ x ∈ ab', x ∈ ab) (hr : ∀ x ∈ rb', x ∈ rb) : DAvoid ΔN ab' rb' :=
  fun l hl => let ⟨h₁, h₂⟩ := h l hl
    ⟨fun h' => h₁ (mem_map_fst_of_sub ha h'), fun h' => h₂ (mem_map_fst_of_sub hr h')⟩

/-! ### The continuation step, generically -/

/-- The hypotheses the induction needs at a continuation premise, from the
rule's own and the top-level ones. -/
theorem cont_hyps {A A₁ Aop A₁op : AEnv} {W₀ MA : Set Pos} {ab ab' : List (Atom × Expr)}
    {rb rb' : List (Region × Expr)}
    (hW : ∀ q ∈ W₀, ∀ o, AObs DD Θ Aop q o ↔ AObs DD Θ A₁op q o)
    (hoff : ∀ q ∉ W₀, ∀ o, (AObs DD Θ Aop q o ↔ AObs DD Θ A q o) ∧ (AObs DD Θ A₁op q o ↔ AObs DD Θ A₁ q o))
    (hdef : ∀ q ∈ MA, ∃ o, AObs DD Θ Aop q o)
    (hag : ∀ q ∈ MA, q ∉ W₀ → ∃ o, AObs DD Θ A q o ∧ AObs DD Θ A₁ q o)
    (hav : TAvoid (DD := DD) (Θ := Θ) A A₁ ab rb) (ha : ∀ x ∈ ab', x ∈ ab) (hr : ∀ x ∈ rb', x ∈ rb)
    (hkeys : ∀ R, (A₁op R).isSome → Aop R = none → (A₁ R).isSome ∧ A R = none) :
    (∀ q ∈ MA, ∃ o, AObs DD Θ Aop q o ∧ AObs DD Θ A₁op q o) ∧ TAvoid (DD := DD) (Θ := Θ) Aop A₁op ab' rb' := by
  refine ⟨fun q hq => ?_, fun q o h₁ h₂ => ?_, fun R h₁ h₂ => ?_⟩
  · by_cases hw : q ∈ W₀
    · obtain ⟨o, ho⟩ := hdef q hq
      exact ⟨o, ho, (hW q hw o).1 ho⟩
    · obtain ⟨o, h₁, h₂⟩ := hag q hq hw
      exact ⟨o, ((hoff q hw o).1).2 h₁, ((hoff q hw o).2).2 h₂⟩
  · have hw : q ∉ W₀ := fun hw => h₂ ((hW q hw o).2 h₁)
    have := (hav.mono ha hr).1 q o (((hoff q hw o).2).1 h₁) (fun h => h₂ (((hoff q hw o).1).2 h))
    exact this
  · obtain ⟨h₃, h₄⟩ := hkeys R h₁ h₂
    exact (hav.mono ha hr).2 R h₃ h₄

/-- The output formula through a continuation rule. -/
theorem cont_out {A A₁ Aop A₁op A' A₁' : AEnv} {W₀ Wc : Set Pos}
    (hW : ∀ q ∈ W₀, ∀ o, AObs DD Θ Aop q o ↔ AObs DD Θ A₁op q o)
    (hoff : ∀ q ∉ W₀, ∀ o, (AObs DD Θ Aop q o ↔ AObs DD Θ A q o) ∧ (AObs DD Θ A₁op q o ↔ AObs DD Θ A₁ q o))
    (hnw : ∀ q ∉ Wc, ∀ o, AObs DD Θ A' q o ↔ AObs DD Θ Aop q o)
    (hk : ∀ R, ((A₁op R).isSome ∨ ((A' R).isSome ∧ Aop R = none)) ↔
      ((A₁ R).isSome ∨ ((A' R).isSome ∧ A R = none)))
    (ih : TOut (DD := DD) (Θ := Θ) Aop A' A₁op A₁' Wc) : TOut (DD := DD) (Θ := Θ) A A' A₁ A₁' (W₀ ∪ Wc) := by
  refine ⟨fun q hq o => ?_, fun q hq o => ?_, fun R => (ih.2.2 R).trans (hk R)⟩
  · by_cases hc : q ∈ Wc
    · exact ih.1 q hc o
    · have hw : q ∈ W₀ := hq.resolve_right hc
      exact (ih.2.1 q hc o).trans ((hW q hw o).symm.trans (hnw q hc o).symm)
  · have hw : q ∉ W₀ := fun h => hq (Or.inl h)
    have hc : q ∉ Wc := fun h => hq (Or.inr h)
    exact (ih.2.1 q hc o).trans ((hoff q hw o).2)

/-! ### Small facts the induction reads -/

theorem HasType.key_grows {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (R : Region) :
    (J.A R).isSome → (J.A' R).isSome := fun h => (lem_aenv_domain_grows D hcc).1 h

theorem PatType.awf_out' {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete)
    (h : AEnv.WF DD Θ J.A) : AEnv.WF DD Θ J.A' := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D => exact D.awf_out hcc h


theorem tracesW_pair (b₁ b₂ : Set AEvent) : tracesW {[b₁, b₂]} = blockKeys b₁ ∪ blockKeys b₂ := by
  ext q
  constructor
  · rintro ⟨t, ht, blk, hb, o, hw⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [Or.inl ⟨o, hw⟩, Or.inr ⟨o, hw⟩]
  · rintro (⟨o, hw⟩ | ⟨o, hw⟩)
    · exact ⟨_, rfl, b₁, by simp, o, hw⟩
    · exact ⟨_, rfl, b₂, by simp, o, hw⟩

theorem tracesW_single (b : Set AEvent) : tracesW {[b]} = blockKeys b := by
  ext q
  constructor
  · rintro ⟨t, ht, blk, hb, o, hw⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact ⟨o, hw⟩
  · rintro ⟨o, hw⟩; exact ⟨_, rfl, b, by simp, o, hw⟩

theorem tracesW_nil : tracesW ({[]} : Set (List (Set AEvent))) = ∅ := by
  ext q; simp [tracesW]

theorem union_diff_comm {N Δ X Y : LocSet} (h : ∀ l ∈ Δ, l ∉ Y) :
    ((N ∪ Δ) ∪ X) \ Y = ((N ∪ X) \ Y) ∪ Δ := by
  ext l
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨(h₁ | h₁) | h₁, h₂⟩
    · exact Or.inl ⟨Or.inl h₁, h₂⟩
    · exact Or.inr h₁
    · exact Or.inl ⟨Or.inr h₁, h₂⟩
  · rintro (⟨h₁ | h₁, h₂⟩ | h₁)
    · exact ⟨Or.inl (Or.inl h₁), h₂⟩
    · exact ⟨Or.inr h₁, h₂⟩
    · exact ⟨Or.inl (Or.inr h₁), h l h₁⟩

theorem union_sdiff_of_disj {N Δ Y : LocSet} (h : ∀ l ∈ Δ, l ∉ Y) : (N ∪ Δ) \ Y = (N \ Y) ∪ Δ := by
  ext l
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨h₁ | h₁, h₂⟩
    exacts [Or.inl ⟨h₁, h₂⟩, Or.inr h₁]
  · rintro (⟨h₁, h₂⟩ | h₁)
    exacts [⟨Or.inl h₁, h₂⟩, ⟨Or.inr h₁, h l h₁⟩]

theorem union_sdiff3 {N Δ S₁ S₂ S₃ : LocSet} (h : ∀ l ∈ Δ, l ∉ (S₁ ∪ S₂) ∪ S₃) :
    (((N ∪ Δ) \ S₁) \ S₂) \ S₃ = (((N \ S₁) \ S₂) \ S₃) ∪ Δ := by
  ext l
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨⟨⟨h₁ | h₁, h₂⟩, h₃⟩, h₄⟩
    exacts [Or.inl ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, Or.inr h₁]
  · rintro (⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ | h₁)
    · exact ⟨⟨⟨Or.inl h₁, h₂⟩, h₃⟩, h₄⟩
    · have := h l h₁
      simp only [Set.mem_union, not_or] at this
      exact ⟨⟨⟨Or.inr h₁, this.1.1⟩, this.1.2⟩, this.2⟩


/-! ### The induction -/

/-- The goal at an expression judgment. -/
def TGoal (ΔN : LocSet) (J : Judg) (D : HasType DD FD Θ J) : Prop :=
  ∀ A₁ : AEnv, D.ClauseComplete → AEnv.WF DD Θ A₁ →
    (∀ q ∈ D.mustAgree, ∃ o, AObs DD Θ J.A q o ∧ AObs DD Θ A₁ q o) →
    TAvoid (DD := DD) (Θ := Θ) J.A A₁ J.e.atomBinders J.e.regionBinders →
    (∀ l ∈ ΔN, l ∉ D.subtracted ∧ l.pos ∉ D.occupied ∧ l ∉ D.absent) →
    DAvoid ΔN J.e.atomBinders J.e.regionBinders →
    ∃ (A₁' : AEnv) (D' : HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, A₁, J.N ∪ ΔN, J.U, A₁', J.N' ∪ ΔN, J.U', J.e, J.t⟩),
      D'.ClauseComplete ∧ TOut (DD := DD) (Θ := Θ) J.A J.A' A₁ A₁' (tracesW D.traces)

/-- The goal at a clause judgment. -/
def PGoal (ΔN : LocSet) (J : PJudg) (D : PatType DD FD Θ J) : Prop :=
  ∀ A₁ : AEnv, D.ClauseComplete → AEnv.WF DD Θ A₁ →
    (∀ q ∈ D.mustAgree, ∃ o, AObs DD Θ J.A q o ∧ AObs DD Θ A₁ q o) →
    TAvoid (DD := DD) (Θ := Θ) J.A A₁ J.pat.atomBinders J.pat.regionBinders →
    (∀ l ∈ ΔN, l ∉ D.subtracted ∧ l.pos ∉ D.occupied ∧ l ∉ D.absent) →
    DAvoid ΔN J.pat.atomBinders J.pat.regionBinders →
    ∃ (A₁' : AEnv) (D' : PatType DD FD Θ
        ⟨J.scrut, J.Γ, J.Sg, J.C, A₁, J.N ∪ ΔN, J.U, A₁', J.N' ∪ ΔN, J.U', J.pat, J.t⟩),
      D'.ClauseComplete ∧ TOut (DD := DD) (Θ := Θ) J.A J.A' A₁ A₁' (tracesW D.traces)

theorem HasType.transport (hwf : WfDecl DD) (ΔN : LocSet) {J : Judg} (D : HasType DD FD Θ J) :
    TGoal ΔN J D := by
  refine HasType.rec (motive_1 := fun Θ J D => TGoal ΔN J D) (motive_2 := fun Θ J D => PGoal ΔN J D)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ A₁ hcc hwfA hag hav hΔ hΔa
    refine ⟨A₁, .tVar Γ Sg C A₁ (N ∪ ΔN) U x τ τR l hΓ hS hR hτ, trivial, ?_⟩
    refine ⟨fun q hq => ?_, fun q _ o => Iff.rfl,
      fun R => ⟨Or.inl, fun h => h.elim id (fun h' => by obtain ⟨h1, h2⟩ := h'; simp only at h1 h2; simp [h2] at h1)⟩⟩
    simp [HasType.traces, tracesW_nil] at hq
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ A₁ hcc hwfA hag hav hΔ hΔa
    refine ⟨A₁, .tLoc Γ Sg C A₁ (N ∪ ΔN) U τ τR l hS hR hτ, trivial, ?_⟩
    refine ⟨fun q hq => ?_, fun q _ o => Iff.rfl,
      fun R => ⟨Or.inl, fun h => h.elim id (fun h' => by obtain ⟨h1, h2⟩ := h'; simp only at h1 h2; simp [h2] at h1)⟩⟩
    simp [HasType.traces, tracesW_nil] at hq
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ih A₁ hcc hwfA hag hav hΔ hΔa
    have hA₁ := agree_transfer (hag lout.pos rfl) _ hA
    have hval := fun i => (Dargs i).val_any_AN trivial A₁ (N ∪ ΔN)
    have hN' : (N ∪ ΔN) \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧ l.pos = lout.pos.extend π''} =
        (N \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧ l.pos = lout.pos.extend π''}) ∪ ΔN :=
      union_sdiff_of_disj fun l hl => (hΔ l hl).1
    refine ⟨A₁, HasType.cast (by rw [hN']) (.tApp Γ Sg C A₁ (N ∪ ΔN) U f ts xs body locs vs lout τro hfun
      hshape hlocs hcons hout hR hτ (Or.inl hN) hlink hA₁ hlinks hsrcs (fun π'' hp hne l hl hpos => ?_)
      (fun i => Classical.choice (hval i).2.2.2)), ?_, ?_⟩
    · rcases hl with hl | hl
      · exact hothers π'' hp hne l hl hpos
      · exact absurd ⟨π'', hp, hne, hpos⟩ (hΔ l hl).2.1
    · exact HasType.cast_cc _ _ (fun i => HasType.cc_of_val _ trivial)
    · refine ⟨fun q hq => ?_, fun q _ o => Iff.rfl,
        fun R => ⟨Or.inl, fun h => h.elim id (fun h' => by obtain ⟨h1, h2⟩ := h'; simp only at h1 h2; simp [h2] at h1)⟩⟩
      simp only [HasType.traces, tracesW_single, blockKeys_read] at hq; simp at hq
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself A₁ hcc hwfA hag hav hΔ hΔa
    have htr := agree_transfer (hag ρ rfl)
    -- the entry at `ρ`, read under `A₁`
    obtain ⟨E, hE⟩ : ∃ E, AObs DD Θ A ρ (.loc E) := by
      rcases Nat.eq_zero_or_pos (τs.length - numFactored τs τ) with h | h
      · exact ⟨_, (hAentry.2 h).1⟩
      · exact ⟨_, hAentry.1 h⟩
    obtain ⟨F₁, hF₁, -⟩ := (htr _ hE).started
    have hAentry' : (τs.length - numFactored τs τ > 0 →
          AObs DD Θ A₁ ρ (.loc ⟨ls' (τs.length - numFactored τs τ - 1), ρ⟩)) ∧
        (τs.length - numFactored τs τ = 0 →
          AObs DD Θ A₁ ρ (.loc ⟨ls (numFactored τs τ), ρ⟩) ∧ (⟨ls (numFactored τs τ), ρ⟩ : Loc) ∈ N ∪ ΔN) :=
      ⟨fun h => htr _ (hAentry.1 h), fun h => ⟨htr _ (hAentry.2 h).1, Or.inl (hAentry.2 h).2⟩⟩
    have hvf := fun j => (Dfac j).val_any_AN trivial A₁ (N ∪ ΔN)
    have hvs := fun t => (Dself t).val_any_AN trivial A₁ (N ∪ ΔN)
    have hsub : ∀ l ∈ ΔN, l ∉ ({⟨L, ρ⟩} ∪ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) ∪
        {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} := fun l hl => (hΔ l hl).1
    have hN' : (((N ∪ ΔN) \ ({⟨L, ρ⟩} : LocSet)) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) \
          {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} =
        ((((N \ ({⟨L, ρ⟩} : LocSet)) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) \
          {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) ∪ ΔN) := by
      exact union_sdiff3 hsub
    refine ⟨A₁.set ρ.region (.started (famDescUpdate DD Θ F₁ ρ.region ρ.path L)),
      HasType.cast (by rw [hN']) (.tData Γ Sg C A₁ (N ∪ ΔN) U K L ρ vs τ τR τs ls ls' F₁ hK hR hτ hn hl₀
        hfac htags hafter (Or.inl hN) hlink (fun j h₁ h₂ => Or.inl (hNchain j h₁ h₂))
        (fun π' hp hne Lx hx => ?_) hAentry' hUfac hUself hF₁
        (fun j => Classical.choice (hvf j).2.2.2) (fun t => Classical.choice (hvs t).2.2.2)), ?_, ?_⟩
    · rcases hx with hx | hx
      · exact hbelow π' hp hne Lx hx
      · exact absurd ⟨π', hp, hne, rfl⟩ (hΔ _ hx).2.1
    · exact HasType.cast_cc _ _ ⟨fun j => HasType.cc_of_val _ trivial, fun t => HasType.cc_of_val _ trivial⟩
    · have hW : tracesW (HasType.tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags
          hafter hN hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself).traces = descKeys DD Θ ρ := by
        show tracesW {[{AEvent.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L]} = _
        rw [tracesW_pair, blockKeys_read, blockKeys_descWrites, Set.empty_union]
      rw [hW]
      refine ⟨fun q hq o => ?_, fun q hq o => ?_, fun R => ?_⟩
      · exact ((lem_write_fixed (DD := DD) (Θ := Θ)).2.2.2 A A₁ ρ F F₁ L hF hF₁ q hq o).symm
      · exact obs_desc_off hF₁ hq o
      · by_cases e : R = ρ.region
        · subst e; simp [AEnv.set, hF₁]
        · simp only [AEnv.set, Function.update_of_ne e]
          constructor
          · exact Or.inl
          · rintro (h | ⟨h₁, h₂⟩)
            · exact h
            · simp [h₂] at h₁
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR ih A₁ hcc hwfA hag hav hΔ hΔa
    -- the body is read at `Θ[R₀ ↦ τ]`, which agrees with `Θ` off `R₀`
    have hR₀rb : R₀ ∈ (Expr.letregion R₀ τ e).regionBinders.map Prod.fst := by
      simp [Expr.regionBinders]
    have hAR₀ : A R₀ = none := by
      cases h : A R₀ with
      | none => rfl
      | some _ => exact absurd (by simp [AEnv.regionsOcc, h]) hfresh.2.2.2.1
    have hA₁R₀ : A₁ R₀ = none := by
      cases h : A₁ R₀ with
      | none => rfl
      | some _ => exact absurd hR₀rb (hav.2 R₀ (by simp [h]) hAR₀)
    have conv : ∀ {X : AEnv} {q : Pos}, q.region ≠ R₀ → ∀ o,
        AObs DD (Function.update Θ R₀ (some τ)) (X.insertUnstarted R₀) q o ↔ AObs DD Θ X q o :=
      fun hq o => (AObs.theta_update_ne hq o).trans
        (aobs_congr_A (by simp [AEnv.insertUnstarted, Function.update_of_ne hq]) o)
    -- at `R₀` both inputs observe `φ` wherever either observes
    have atR₀ : ∀ {X Y : AEnv} {q : Pos}, q.region = R₀ → ∀ o,
        AObs DD (Function.update Θ R₀ (some τ)) (X.insertUnstarted R₀) q o →
        AObs DD (Function.update Θ R₀ (some τ)) (Y.insertUnstarted R₀) q o := by
      intro X Y q hq o ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      rcases h with ⟨_, rfl⟩ | ⟨F, L, hF, -⟩
      · exact Or.inl ⟨by simp [AEnv.insertUnstarted, hq], rfl⟩
      · simp [AEnv.insertUnstarted, hq] at hF
    have hagc : ∀ q ∈ D.mustAgree, ∃ o, AObs DD (Function.update Θ R₀ (some τ)) (A.insertUnstarted R₀) q o ∧
        AObs DD (Function.update Θ R₀ (some τ)) (A₁.insertUnstarted R₀) q o := by
      intro q hq
      by_cases hqR : q.region = R₀
      · obtain ⟨o, ho⟩ := D.mustAgree_defined hwf hcc q hq
        exact ⟨o, ho, atR₀ hqR o ho⟩
      · obtain ⟨o, h₁, h₂⟩ := hag q ⟨hq, hqR⟩
        exact ⟨o, (conv hqR o).2 h₁, (conv hqR o).2 h₂⟩
    have havc : TAvoid (DD := DD) (Θ := Function.update Θ R₀ (some τ)) (A.insertUnstarted R₀)
        (A₁.insertUnstarted R₀) e.atomBinders e.regionBinders := by
      refine ⟨fun q o h₁ h₂ => ?_, fun R h₁ h₂ => ?_⟩
      · have hqR : q.region ≠ R₀ := fun hq => h₂ (atR₀ hq o h₁)
        have := hav.1 q o ((conv hqR o).1 h₁) (fun h => h₂ ((conv hqR o).2 h))
        exact ⟨fun h => this.1 (by simp [Expr.regionBinders, h]),
          fun l hl h => this.2 l hl (by simpa [Expr.atomBinders] using h)⟩
      · have hR : R ≠ R₀ := by rintro rfl; simp [AEnv.insertUnstarted] at h₂
        simp only [AEnv.insertUnstarted, Function.update_of_ne hR] at h₁ h₂
        exact fun h => hav.2 R h₁ h₂ (by simp [Expr.regionBinders, h])
    obtain ⟨A₁', Dc', hccc, hout⟩ := ih (A₁.insertUnstarted R₀) hcc (hwfA.insertUnstarted_ext R₀ τ) hagc
      havc hΔ (hΔa.mono (fun x h => h) (fun x h => by simp [Expr.regionBinders, h]))
    refine ⟨A₁'.remove R₀, .tRegion Γ Sg C A₁ (N ∪ ΔN) U A₁' (N' ∪ ΔN) U' R₀ τ e t hdom
      (regionFresh_transport hfresh hav hΔa hR₀rb) Dc' hne
      (by
        rintro l (hl | hl)
        · exact hNR l hl
        · exact fun h => (hΔa l hl).2 (h ▸ hR₀rb)) hUR,
      by simp only [HasType.ClauseComplete]; exact hccc, ?_⟩
    show TOut A (A''.remove R₀) A₁ (A₁'.remove R₀) (tracesW {t | ∃ t' ∈ D.traces, t = traceErase R₀ t'})
    rw [tracesW_erase]
    have rm : ∀ {X : AEnv} {q : Pos}, q.region ≠ R₀ → ∀ o,
        AObs DD Θ (X.remove R₀) q o ↔ AObs DD (Function.update Θ R₀ (some τ)) X q o :=
      fun hq o => (aobs_congr_A (by simp [AEnv.remove, Function.update_of_ne hq]) o).trans
        (AObs.theta_update_ne hq o).symm
    refine ⟨fun q hq o => ?_, fun q hq o => ?_, fun R => ?_⟩
    · exact (rm hq.2 o).trans ((hout.1 q hq.1 o).trans (rm hq.2 o).symm)
    · by_cases hqR : q.region = R₀
      · refine iff_of_false (AObs.not_of_none (by simp [AEnv.remove, hqR]) o)
          (AObs.not_of_none (by rw [hqR]; exact hA₁R₀) o)
      · exact (rm hqR o).trans ((hout.2.1 q (fun h => hq ⟨h, hqR⟩) o).trans (conv hqR o))
    · by_cases eR : R = R₀
      · subst eR; simp [AEnv.remove, hA₁R₀]
      · simp only [AEnv.remove, Function.update_of_ne eR]
        have := hout.2.2 R
        simp only [AEnv.insertUnstarted, Function.update_of_ne eR] at this
        exact this
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih A₁ hcc hwfA hag hav hΔ hΔa
    have hA₁ := agree_transfer (hag ⟨R, []⟩ (Or.inl rfl)) _ hA
    have hAR : A R = some .unstarted := by
      rcases hA.2 with ⟨h, _⟩ | ⟨_, _, _, _, h⟩
      exacts [h, by cases h]
    have hA₁R : A₁ R = some .unstarted := by
      rcases hA₁.2 with ⟨h, _⟩ | ⟨_, _, _, _, h⟩
      exacts [h, by cases h]
    have hkeysop : ∀ R', (A₁.start DD Θ R L R').isSome → A.start DD Θ R L R' = none →
        (A₁ R').isSome ∧ A R' = none := by
      intro R' h₁ h₂
      by_cases eR : R' = R
      · subst eR; simp [AEnv.start] at h₂
      · simp only [AEnv.start, Function.update_of_ne eR] at h₁ h₂; exact ⟨h₁, h₂⟩
    have hW := fun q (hq : q ∈ famKeys DD Θ R) o =>
      (lem_write_fixed (DD := DD) (Θ := Θ)).2.1 A A₁ R L hAR hA₁R q hq o
    have hoff : ∀ q ∉ famKeys DD Θ R, ∀ o, (AObs DD Θ (A.start DD Θ R L) q o ↔ AObs DD Θ A q o) ∧
        (AObs DD Θ (A₁.start DD Θ R L) q o ↔ AObs DD Θ A₁ q o) :=
      fun q hq o => ⟨obs_start_off hq o, obs_start_off hq o⟩
    obtain ⟨hagc, havc⟩ := cont_hyps (ab' := e.atomBinders) (rb' := e.regionBinders) hW hoff
      (D.mustAgree_defined hwf hcc) (fun q hq hw => hag q (Or.inr ⟨hq, hw⟩)) hav
      (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]) hkeysop
    obtain ⟨A₁', Dc', hccc, hout⟩ := ih (A₁.start DD Θ R L) hcc (hwfA.start hτ L) hagc havc hΔ
      (hΔa.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]))
    have hLb : L ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).atomBinders.map Prod.fst := by
      simp [Expr.atomBinders, Loc.root]
    refine ⟨A₁', .tStart Γ Sg C A₁ (N ∪ ΔN) U A₁' (N'' ∪ ΔN) U' L R τ e t hA₁ hτ
      (atomFresh_transport hfresh hwfA hav hΔa hLb)
      (fun h => h.elim hN'' fun h => (hΔa _ h).1 hLb) hres
      (HasType.cast (by rw [Set.union_right_comm]) Dc'), ?_, ?_⟩
    · simp only [HasType.ClauseComplete]; exact HasType.cast_cc _ _ hccc
    · show TOut A A'' A₁ A₁' (tracesW {t | ∃ t' ∈ D.traces,
        t = {AEvent.read ⟨R, []⟩} :: famWritesLoc (DD := DD) (Θ := Θ) R L :: t'})
      rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_famWritesLoc, Set.empty_union]
      refine cont_out hW hoff (fun q hq o => D.obs_of_not_written hcc hq o) (fun R' => ?_) hout
      by_cases eR : R' = R
      · subst eR; simp [AEnv.start, hAR, hA₁R]
      · simp [AEnv.start, Function.update_of_ne eR]
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih A₁ hcc hwfA hag hav hΔ hΔa
    have hA₁ := agree_transfer (hag ρ (Or.inl rfl)) _ hA
    obtain ⟨F₁, hF₁, -⟩ := hA₁.started
    have hkeysop : ∀ R', (A₁.set ρ.region (.started (famUpdate F₁ ρ.path L)) R').isSome →
        A.set ρ.region (.started (famUpdate F ρ.path L)) R' = none → (A₁ R').isSome ∧ A R' = none := by
      intro R' h₁ h₂
      by_cases eR : R' = ρ.region
      · subst eR; simp [AEnv.set] at h₂
      · simp only [AEnv.set, Function.update_of_ne eR] at h₁ h₂; exact ⟨h₁, h₂⟩
    have hW : ∀ q ∈ ({ρ} : Set Pos), ∀ o, AObs DD Θ (A.set ρ.region (.started (famUpdate F ρ.path L))) q o ↔
        AObs DD Θ (A₁.set ρ.region (.started (famUpdate F₁ ρ.path L))) q o := by
      intro q hq o; rw [Set.mem_singleton_iff] at hq; subst hq
      exact (lem_write_fixed (DD := DD) (Θ := Θ)).2.2.1 A A₁ q F F₁ L hF hF₁ o
    have hoff : ∀ q ∉ ({ρ} : Set Pos), ∀ o,
        (AObs DD Θ (A.set ρ.region (.started (famUpdate F ρ.path L))) q o ↔ AObs DD Θ A q o) ∧
        (AObs DD Θ (A₁.set ρ.region (.started (famUpdate F₁ ρ.path L))) q o ↔ AObs DD Θ A₁ q o) :=
      fun q hq o => ⟨obs_point_off hF hq o, obs_point_off hF₁ hq o⟩
    obtain ⟨hagc, havc⟩ := cont_hyps (ab' := e.atomBinders) (rb' := e.regionBinders) hW hoff
      (D.mustAgree_defined hwf hcc) (fun q hq hw => hag q (Or.inr ⟨hq, hw⟩)) hav
      (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]) hkeysop
    obtain ⟨A₁', Dc', hccc, hout⟩ := ih _ hcc (hwfA.pointUpdate hF₁ hA.1 L) hagc havc hΔ
      (hΔa.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]))
    have hLb : L ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).atomBinders.map
        Prod.fst := by simp [Expr.atomBinders]
    have e' : ∀ {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J), D.ClauseComplete →
        (HasType.cast h D).ClauseComplete := fun h D hD => by subst h; exact hD
    refine ⟨A₁', .tAdvField Γ Sg C A₁ (N ∪ ΔN) U A₁' (N'' ∪ ΔN) U' L L' L₀ ρ K j τ' F₁ e t hA₁ (Or.inl hN)
      hS hU hty hchain (atomFresh_transport hfresh hwfA hav hΔa hLb)
      (fun h => h.elim hN'' fun h => (hΔa _ h).1 hLb) hres hF₁
      (HasType.cast (by rw [Set.union_right_comm]) Dc'),
      by simp only [HasType.ClauseComplete]; exact e' _ Dc' hccc, ?_⟩
    show TOut A A'' A₁ A₁' (tracesW {t | ∃ t' ∈ D.traces,
      t = {AEvent.read ρ} :: {AEvent.write ρ (.loc ⟨L, ρ⟩)} :: t'})
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_write, Set.empty_union]
    refine cont_out hW hoff (fun q hq o => D.obs_of_not_written hcc hq o) (fun R' => ?_) hout
    by_cases eR : R' = ρ.region
    · subst eR; simp [AEnv.set, hF, hF₁]
    · simp [AEnv.set, Function.update_of_ne eR]
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih A₁ hcc hwfA hag hav hΔ hΔa
    have hA₁ := agree_transfer (hag ρ (Or.inl rfl)) _ hA
    obtain ⟨F₁, hF₁, -⟩ := hA₁.started
    have hkeysop : ∀ R', (A₁.set ρ.region (.started (famDescUpdate DD Θ F₁ ρ.region ρ.path L)) R').isSome →
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)) R' = none →
        (A₁ R').isSome ∧ A R' = none := by
      intro R' h₁ h₂
      by_cases eR : R' = ρ.region
      · subst eR; simp [AEnv.set] at h₂
      · simp only [AEnv.set, Function.update_of_ne eR] at h₁ h₂; exact ⟨h₁, h₂⟩
    have hW := fun q (hq : q ∈ descKeys DD Θ ρ) o =>
      (lem_write_fixed (DD := DD) (Θ := Θ)).2.2.2 A A₁ ρ F F₁ L hF hF₁ q hq o
    have hoff : ∀ q ∉ descKeys DD Θ ρ, ∀ o,
        (AObs DD Θ (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) q o ↔ AObs DD Θ A q o) ∧
        (AObs DD Θ (A₁.set ρ.region (.started (famDescUpdate DD Θ F₁ ρ.region ρ.path L))) q o ↔
          AObs DD Θ A₁ q o) :=
      fun q hq o => ⟨obs_desc_off hF hq o, obs_desc_off hF₁ hq o⟩
    obtain ⟨hagc, havc⟩ := cont_hyps (ab' := e.atomBinders) (rb' := e.regionBinders) hW hoff
      (D.mustAgree_defined hwf hcc) (fun q hq hw => hag q (Or.inr ⟨hq, hw⟩)) hav
      (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]) hkeysop
    obtain ⟨A₁', Dc', hccc, hout⟩ := ih _ hcc (hwfA.descUpdate hF₁ ρ.path L) hagc havc
      (fun l hl => ⟨fun h => (hΔ l hl).1 (Or.inr h), fun h => (hΔ l hl).2.1 (Or.inr h), fun h => (hΔ l hl).2.2 h⟩)
      (hΔa.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]))
    have hLb : L ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).atomBinders.map Prod.fst := by
      simp [Expr.atomBinders]
    have e' : ∀ {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J), D.ClauseComplete →
        (HasType.cast h D).ClauseComplete := fun h D hD => by subst h; exact hD
    have hNeq := union_diff_comm (N := N) (Δ := ΔN)
      (X := {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path})
      (Y := {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
        PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'})
      (fun l hl h => (hΔ l hl).1 (Or.inl h))
    have hoth' : ∀ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') → ∀ Lx,
        (⟨Lx, ρ.extend (κ :: π')⟩ : Loc) ∈ N ∪ ΔN → Lx = L₀ ∧ κ.con ≠ K := by
      intro κ π' hp Lx hx
      rcases hx with hx | hx
      · exact hothers κ π' hp Lx hx
      · exact absurd (Or.inl ⟨κ, π', hp, rfl⟩) (hΔ _ hx).2.1
    refine ⟨A₁', .tAdvTags Γ Sg C A₁ (N ∪ ΔN) U A₁' (N'' ∪ ΔN) U' L L' L₀ ρ K τR τp τs F₁ e t hA₁ (Or.inl hN)
      hR hτp hK hself hroot hchain hoth'
      (atomFresh_transport hfresh hwfA hav hΔa hLb)
      (fun h => h.elim hN'' fun h => (hΔa _ h).1 hLb) hres hF₁
      (HasType.cast (by rw [hNeq]) Dc'), ?_, ?_⟩
    · simp only [HasType.ClauseComplete]; exact HasType.cast_cc _ _ hccc
    · show TOut A A'' A₁ A₁' (tracesW {t | ∃ t' ∈ D.traces,
        t = {AEvent.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'})
      rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites, Set.empty_union]
      refine cont_out hW hoff (fun q hq o => D.obs_of_not_written hcc hq o) (fun R' => ?_) hout
      by_cases eR : R' = ρ.region
      · subst eR; simp [AEnv.set, hF, hF₁]
      · simp [AEnv.set, Function.update_of_ne eR]
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih A₁ hcc hwfA hag hav hΔ hΔa
    have hA₁ := agree_transfer (hag ρ (Or.inl rfl)) _ hA
    obtain ⟨F₁, hF₁, -⟩ := hA₁.started
    have hkeysop : ∀ R', (A₁.set ρ.region (.started (famDescUpdate DD Θ F₁ ρ.region ρ.path L)) R').isSome →
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)) R' = none →
        (A₁ R').isSome ∧ A R' = none := by
      intro R' h₁ h₂
      by_cases eR : R' = ρ.region
      · subst eR; simp [AEnv.set] at h₂
      · simp only [AEnv.set, Function.update_of_ne eR] at h₁ h₂; exact ⟨h₁, h₂⟩
    have hW := fun q (hq : q ∈ descKeys DD Θ ρ) o =>
      (lem_write_fixed (DD := DD) (Θ := Θ)).2.2.2 A A₁ ρ F F₁ L hF hF₁ q hq o
    have hoff : ∀ q ∉ descKeys DD Θ ρ, ∀ o,
        (AObs DD Θ (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) q o ↔ AObs DD Θ A q o) ∧
        (AObs DD Θ (A₁.set ρ.region (.started (famDescUpdate DD Θ F₁ ρ.region ρ.path L))) q o ↔
          AObs DD Θ A₁ q o) :=
      fun q hq o => ⟨obs_desc_off hF hq o, obs_desc_off hF₁ hq o⟩
    obtain ⟨hagc, havc⟩ := cont_hyps (ab' := e.atomBinders) (rb' := e.regionBinders) hW hoff
      (D.mustAgree_defined hwf hcc) (fun q hq hw => hag q (Or.inr ⟨hq, hw⟩)) hav
      (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]) hkeysop
    obtain ⟨A₁', Dc', hccc, hout⟩ := ih _ hcc (hwfA.descUpdate hF₁ ρ.path L) hagc havc
      (fun l hl => ⟨(hΔ l hl).1, fun h => (hΔ l hl).2.1 (Or.inr h), fun h => (hΔ l hl).2.2 (Or.inr h)⟩)
      (hΔa.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]))
    have hLb : L ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).atomBinders.map Prod.fst := by
      simp [Expr.atomBinders]
    have e' : ∀ {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J), D.ClauseComplete →
        (HasType.cast h D).ClauseComplete := fun h D hD => by subst h; exact hD
    refine ⟨A₁', .tAfter Γ Sg C A₁ (N ∪ ΔN) U A₁' (N'' ∪ ΔN) U' L L' ρ τR τ' F₁ e t hA₁ hS hR hτ' hU
      (fun h => h.elim hN fun h => (hΔ _ h).2.2 (Or.inl rfl))
      (fun hp => let ⟨Lx, h⟩ := hnonroot hp; ⟨Lx, Or.inl h⟩)
      (fun πc hp hne l hl hpos => ?_)
      (atomFresh_transport hfresh hwfA hav hΔa hLb)
      (fun h => h.elim hN'' fun h => (hΔa _ h).1 hLb) hres hF₁
      (HasType.cast (by rw [Set.union_right_comm]) Dc'),
      by simp only [HasType.ClauseComplete]; exact e' _ Dc' hccc, ?_⟩
    · rcases hl with hl | hl
      · exact hbelow πc hp hne l hl hpos
      · exact (hΔ l hl).2.1 (Or.inl ⟨πc, hp, hne, hpos⟩)
    · show TOut A A'' A₁ A₁' (tracesW {t | ∃ t' ∈ D.traces,
        t = {AEvent.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'})
      rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites, Set.empty_union]
      refine cont_out hW hoff (fun q hq o => D.obs_of_not_written hcc hq o) (fun R' => ?_) hout
      by_cases eR : R' = ρ.region
      · subst eR; simp [AEnv.set, hF, hF₁]
      · simp [AEnv.set, Function.update_of_ne eR]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ A₁ hcc hwfA hag hav hΔ hΔa
    obtain ⟨hcc₁, hcc₂⟩ := hcc
    obtain ⟨A₁₁, D₁', hc₁, out₁⟩ := ih₁ A₁ hcc₁ hwfA (fun q hq => hag q (Or.inl hq))
      (hav.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]))
      (fun l hl => ⟨fun h => (hΔ l hl).1 (Or.inl h), fun h => (hΔ l hl).2.1 (Or.inl h), fun h => (hΔ l hl).2.2 (Or.inl h)⟩)
      (hΔa.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]))
    have hwf₁ : AEnv.WF DD Θ A₁₁ := D₁'.awf_out hc₁ hwfA
    have hag₂ : ∀ q ∈ D₂.mustAgree, ∃ o, AObs DD Θ A' q o ∧ AObs DD Θ A₁₁ q o := by
      intro q hq
      by_cases hw : q ∈ tracesW D₁.traces
      · obtain ⟨o, ho⟩ := D₂.mustAgree_defined hwf hcc₂ q hq
        exact ⟨o, ho, (out₁.1 q hw o).2 ho⟩
      · obtain ⟨o, h₁, h₂⟩ := hag q (Or.inr ⟨hq, hw⟩)
        exact ⟨o, (D₁.obs_of_not_written hcc₁ hw o).2 h₁, (out₁.2.1 q hw o).2 h₂⟩
    have hav₂ : TAvoid (DD := DD) (Θ := Θ) A' A₁₁ e₂.atomBinders e₂.regionBinders := by
      have hav' := hav.mono (ab' := e₂.atomBinders) (rb' := e₂.regionBinders)
        (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h])
      refine ⟨fun q o h₁ h₂ => ?_, fun R h₁ h₂ => ?_⟩
      · have hw : q ∉ tracesW D₁.traces := fun hw => h₂ ((out₁.1 q hw o).1 h₁)
        exact hav'.1 q o ((out₁.2.1 q hw o).1 h₁) (fun h => h₂ ((D₁.obs_of_not_written hcc₁ hw o).2 h))
      · rcases (out₁.2.2 R).1 h₁ with h | ⟨h, -⟩
        · refine hav'.2 R h ?_
          show A R = none
          cases hA : A R with
          | none => rfl
          | some _ => have := D₁.key_grows hcc₁ R (by simp [hA]); simp [h₂] at this
        · simp [h₂] at h
    obtain ⟨A₁₂, D₂', hc₂, out₂⟩ := ih₂ A₁₁ hcc₂ hwf₁ hag₂ hav₂
      (fun l hl => ⟨fun h => (hΔ l hl).1 (Or.inr h), fun h => (hΔ l hl).2.1 (Or.inr h), fun h => (hΔ l hl).2.2 (Or.inr h)⟩)
      (hΔa.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h]))
    refine ⟨A₁₂, .tLet Γ Sg C A₁ (N ∪ ΔN) U A₁₁ (N' ∪ ΔN) U' A₁₂ (N'' ∪ ΔN) U'' x τ₁ l e₁ e₂ t₂ D₁' D₂',
      ⟨hc₁, hc₂⟩, ?_⟩
    show TOut A A'' A₁ A₁₂ (tracesW {t | ∃ t₁ ∈ D₁.traces, ∃ t₂ ∈ D₂.traces, t = t₁ ++ t₂})
    rw [tracesW_append (D₁.traces_nonempty hcc₁) (D₂.traces_nonempty hcc₂)]
    refine ⟨fun q hq o => ?_, fun q hq o => ?_, fun R => ?_⟩
    · by_cases h₂ : q ∈ tracesW D₂.traces
      · exact out₂.1 q h₂ o
      · have h₁ : q ∈ tracesW D₁.traces := hq.resolve_right h₂
        exact (out₂.2.1 q h₂ o).trans ((out₁.1 q h₁ o).trans (D₂.obs_of_not_written hcc₂ h₂ o).symm)
    · have h₁ : q ∉ tracesW D₁.traces := fun h => hq (Or.inl h)
      have h₂ : q ∉ tracesW D₂.traces := fun h => hq (Or.inr h)
      exact (out₂.2.1 q h₂ o).trans (out₁.2.1 q h₁ o)
    · rw [out₂.2.2 R, out₁.2.2 R]
      have g₁ := D₁.key_grows hcc₁ R
      have g₂ := D₂.key_grows hcc₂ R
      simp only at g₁ g₂
      constructor
      · rintro ((h | ⟨h, h'⟩) | ⟨h, h'⟩)
        · exact Or.inl h
        · refine Or.inr ⟨g₂ h, h'⟩
        · refine Or.inr ⟨h, ?_⟩
          show A R = none
          cases hA : A R with
          | none => rfl
          | some _ => exact absurd (g₁ (by simp [hA])) (by simp only at h' ⊢; simp [h'])
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hA' : (A' R).isSome
          · exact Or.inl (Or.inr ⟨hA', h'⟩)
          · exact Or.inr ⟨h, by simpa using hA'⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp A₁ hcc hwfA hag hav hΔ hΔa
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have hpe := fun i : Fin pats.length => ihp i A₁ (hcl i) hwfA
      (fun q hq => hag q (Or.inl (Set.mem_iUnion.2 ⟨i, hq⟩)))
      (hav.mono (fun x h => by
          simp only [Expr.atomBinders, Pat.mem_listAtomBinders]; exact ⟨_, List.getElem_mem _, h⟩)
        (fun x h => by
          simp only [Expr.regionBinders, Pat.mem_listRegionBinders]; exact ⟨_, List.getElem_mem _, h⟩))
      (fun l hl => ⟨fun h => (hΔ l hl).1 (Set.mem_iUnion.2 ⟨i, h⟩),
        fun h => (hΔ l hl).2.1 (Set.mem_iUnion.2 ⟨i, h⟩),
        fun h => (hΔ l hl).2.2 (Set.mem_iUnion.2 ⟨i, h⟩)⟩)
      (hΔa.mono (fun x h => by
          simp only [Expr.atomBinders, Pat.mem_listAtomBinders]; exact ⟨_, List.getElem_mem _, h⟩)
        (fun x h => by
          simp only [Expr.regionBinders, Pat.mem_listRegionBinders]; exact ⟨_, List.getElem_mem _, h⟩))
    let A₁c := fun i => Classical.choose (hpe i)
    have hspec := fun i => Classical.choose_spec (Classical.choose_spec (hpe i))
    let Dp := fun i => Classical.choose (Classical.choose_spec (hpe i))
    -- every clause observes `A'` where some clause writes, `A₁` elsewhere
    have hcanon : ∀ i q o, AObs DD Θ (A₁c i) q o ↔
        (q ∈ (⋃ k, tracesW (Dpat k).traces) → AObs DD Θ A' q o) ∧
          (q ∉ (⋃ k, tracesW (Dpat k).traces) → AObs DD Θ A₁ q o) := by
      intro i q o
      obtain ⟨-, out⟩ := hspec i
      by_cases hw : q ∈ tracesW (Dpat i).traces
      · have hu : q ∈ (⋃ k, tracesW (Dpat k).traces) := Set.mem_iUnion.2 ⟨i, hw⟩
        rw [out.1 q hw o]; exact ⟨fun h => ⟨fun _ => h, fun h' => absurd hu h'⟩, fun h => h.1 hu⟩
      · rw [out.2.1 q hw o]
        by_cases hu : q ∈ (⋃ k, tracesW (Dpat k).traces)
        · -- an asymmetric position: `A₁` agrees with `A` there, and clause `i` is silent
          have hasym : q ∈ HasType.mustAgree (HasType.tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat) :=
            Or.inr ⟨hu, fun h => hw (Set.mem_iInter.1 h i)⟩
          have hsil := lem_silent_clause Dpat hcl i hw o
          have htr := agree_transfer (hag q hasym)
          obtain ⟨o₀, h₀, h₀'⟩ := hag q hasym
          constructor
          · intro h
            refine ⟨fun _ => ?_, fun h' => absurd hu h'⟩
            rw [AObs.functional h h₀']; exact (lem_silent_clause Dpat hcl i hw o₀).1 h₀
          · intro h
            have h' := h.1 hu
            exact htr _ (hsil.2 h')
        · exact ⟨fun h => ⟨fun h' => absurd h' hu, fun _ => h⟩, fun h => h.2 hu⟩
    have hwfc : ∀ i, AEnv.WF DD Θ (A₁c i) := fun i => (Dp i).awf_out' (hspec i).1 hwfA
    have heq : ∀ i, Classical.choose (hpe i) = Classical.choose (hpe ⟨0, h0⟩) := fun i =>
      AEnv.eq_of_obs (hwfc i) (hwfc _) (fun R => ((hspec i).2.2.2 R).trans ((hspec ⟨0, h0⟩).2.2.2 R).symm)
        (fun q o => (hcanon i q o).trans (hcanon ⟨0, h0⟩ q o).symm)
    have hval := Dv.val_any_AN trivial A₁ (N ∪ ΔN)
    refine ⟨A₁c ⟨0, h0⟩, .tCase Γ Sg C A₁ (N ∪ ΔN) U (A₁c ⟨0, h0⟩) (N' ∪ ΔN) U' v τs'' ls pats t
      (Classical.choice hval.2.2.2) hd hc (fun i => PatType.cast (by rw [heq i]) (Dp i)),
      by simp only [HasType.ClauseComplete]
         exact ⟨hne, HasType.cc_of_val _ trivial, fun i => PatType.cast_cc _ _ (hspec i).1⟩, ?_⟩
    show TOut A A' A₁ (A₁c ⟨0, h0⟩) (tracesW (⋃ i, (Dpat i).traces))
    rw [tracesW_iUnion]
    exact ⟨fun q hq o => ((hcanon _ q o).1 · |>.1 hq) |> fun f => ⟨f, fun h => (hcanon _ q o).2
        ⟨fun _ => h, fun h' => absurd hq h'⟩⟩,
      fun q hq o => ⟨fun h => ((hcanon _ q o).1 h).2 hq, fun h => (hcanon _ q o).2
        ⟨fun h' => absurd h' hq, fun _ => h⟩⟩,
      (hspec _).2.2.2⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih A₁ hcc hwfA hag
      hav hΔ hΔa
    obtain ⟨A₁', D', hc', out⟩ := ih A₁ hcc hwfA hag
      (hav.mono (fun x h => by simp [Pat.atomBinders, h]) (fun x h => by simp [Pat.regionBinders, h])) hΔ
      (hΔa.mono (fun x h => by simp [Pat.atomBinders, h]) (fun x h => by simp [Pat.regionBinders, h]))
    refine ⟨A₁', .tPat τs'' ls Γ Sg C A₁ (N ∪ ΔN) U A₁' (N' ∪ ΔN) U' K bs e t τs hK hn hbind
      (fun b hb => atomFresh_transport (hfresh b hb) hwfA hav hΔa (by
        simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, List.mem_map]
        exact Or.inl ⟨b, hb, rfl⟩)) hLd hxd hres D', by simp only [PatType.ClauseComplete]; exact hc', out⟩

/-- lem:transport (Allocation-environment and pending-location transport).
Let `⊢wfdecl`, `D` a clause-complete derivation
of `Γ;Σ;C;A;N;U ⊢ A';N';U';e : τ̂`, and `A₁` an allocation environment (of its
sort, `AEnv.WF`). Agreement: `A₁` and `A` observe the same at every position of
`MustAgree(D)`. Avoidance: every entry `q ↦ A₁(q)` that `A` does not share
avoids `e` (position and value), and so does every region `A₁` keys
and `A` does not. Pending-location extension: `Δ_N` is disjoint from every
location a rule of `D` subtracts (1), has no member at a position a premise
constrains (3), avoids `e` (4), and holds no single location T-LetLoc-After's
`∉ N` premise names (5); restriction (2) is not needed and is dropped.
Then `Γ;Σ;C;A₁;N ∪ Δ_N;U ⊢ A₁';N' ∪ Δ_N;U';e : τ̂` by a clause-complete
derivation, `A₁'` observing `A'` at `W(D)` and `A₁` elsewhere (`TOut`). -/
theorem lem_transport (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (A₁ : AEnv) (hwfA : AEnv.WF DD Θ A₁)
    (hag : ∀ q ∈ D.mustAgree, ∃ o, AObs DD Θ A q o ∧ AObs DD Θ A₁ q o)
    (hav : TAvoidEntries (DD := DD) (Θ := Θ) A A₁ e.atomBinders e.regionBinders)
    (hkey : ∀ R, (A₁ R).isSome → A R = none → R ∉ e.boundRegions)
    (ΔN : LocSet) (h₁ : ∀ l ∈ ΔN, l ∉ D.subtracted) (h₃ : ∀ l ∈ ΔN, l.pos ∉ D.occupied)
    (h₄ : ∀ l ∈ ΔN, l.Avoids e) (h₅ : ∀ l ∈ ΔN, l ∉ D.absent) :
    ∃ (A₁' : AEnv) (D' : HasType DD FD Θ ⟨Γ, Sg, C, A₁, N ∪ ΔN, U, A₁', N' ∪ ΔN, U', e, t⟩),
      D'.ClauseComplete ∧ TOut (DD := DD) (Θ := Θ) A A' A₁ A₁' (tracesW D.traces) :=
  D.transport hwf ΔN A₁ hcc hwfA hag ⟨hav, hkey⟩ (fun l hl => ⟨h₁ l hl, h₃ l hl, h₅ l hl⟩)
    (fun l hl => ⟨(h₄ l hl).1 _ rfl, (h₄ l hl).2 _ rfl⟩)

end SoCal
