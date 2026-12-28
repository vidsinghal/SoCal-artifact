/-
lem:located-coherent, lem:clause-complete-declared, lem:annotations-coherent.
-/
import SoCal.Adequacy.Finite
import SoCal.Results.SubstLoc

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The located type a value derivation concludes at: `Γ(x)` for a variable,
the location itself for a location value. -/
theorem HasType.val_result {J : Judg} (D : HasType DD FD Θ J) {v : Val} (hv : J.e = .val v) :
    (∃ x, v = .var x ∧ J.Γ x = some J.t) ∨ (∃ l, v = .locval l ∧ J.t.loc = l) := by
  cases D with
  | tVar Γ Sg C A N U x τ τR l hΓ =>
    simp only [Expr.val.injEq] at hv; subst hv; exact Or.inl ⟨x, rfl, hΓ⟩
  | tLoc Γ Sg C A N U τ τR l =>
    simp only [Expr.val.injEq] at hv; subst hv; exact Or.inr ⟨l, rfl, rfl⟩
  | _ => simp at hv

/-- A value derivation is clause-complete: it has no T-Case node. -/
theorem HasType.cc_of_val {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) : D.ClauseComplete := by
  cases D <;> first | trivial | simp [Expr.IsVal] at hv

/-- lem:located-coherent (A located result agrees with its position): at a
clause-complete derivation, the result `τ@L^{R.π}` has `τ = typeAt(τ_R, π)`
(both sides defined); the same at T-Pattern's clause judgment. (`⊢data` is not
needed and is dropped: a stronger statement.) -/
theorem lem_located_coherent {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∃ τR, Θ J.t.loc.pos.region = some τR ∧ TypeAt DD τR J.t.loc.pos.path J.t.ty := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete →
      ∃ τR, Θ J.t.loc.pos.region = some τR ∧ TypeAt DD τR J.t.loc.pos.path J.t.ty)
    (motive_2 := fun Θ J D => D.ClauseComplete →
      ∃ τR, Θ J.t.loc.pos.region = some τR ∧ TypeAt DD τR J.t.loc.pos.path J.t.ty)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intro Θ _ _ _ _ _ _ _ _ τR _ _ _ hR hτ _; exact ⟨τR, hR, hτ⟩
  case tLoc => intro Θ _ _ _ _ _ _ _ τR _ _ hR hτ _; exact ⟨τR, hR, hτ⟩
  case tLet => intros; rename_i ih₁ ih₂ hcc; exact ih₂ hcc.2
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    exact ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩)
  case tStart => intros; rename_i ih hcc; exact ih hcc
  case tAdvTags => intros; rename_i ih hcc; exact ih hcc
  case tAdvField => intros; rename_i ih hcc; exact ih hcc
  case tAfter => intros; rename_i ih hcc; exact ih hcc
  case tData =>
    intro Θ _ _ _ _ _ _ _ _ _ _ _ τR _ _ _ _ _ hR hτ
    intros
    exact ⟨τR, hR, hτ⟩
  case tApp =>
    intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ τro _ _ _ _ _ hR hτ
    intros
    exact ⟨τro, hR, hτ⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc
    obtain ⟨τR, h₁, h₂⟩ := ih hcc
    exact ⟨τR, by rwa [Function.update_of_ne (Ne.symm hne)] at h₁, h₂⟩
  case tPat => intros; rename_i ih hcc; exact ih hcc

/-- The pattern form of lem:located-coherent. -/
theorem lem_located_coherent_pat {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∃ τR, Θ J.t.loc.pos.region = some τR ∧ TypeAt DD τR J.t.loc.pos.path J.t.ty := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    exact lem_located_coherent D hcc

/-! ### lem:clause-complete-declared -/

/-- `Θ(R)` is a declared datatype wherever `Θ` is defined at `R`. -/
def DeclaredAt (DD : Decls) (Θ : Theta) (R : Region) : Prop := ∀ τ, Θ R = some τ → Declared DD τ

/-- A type reached from a declared one along a path is declared (items 1 and 2
of `⊢data`). -/
theorem TypeAt.declared (hwf : WfDecl DD) {τ : Ty} {π : Path} {τ' : Ty} (h : TypeAt DD τ π τ')
    (hd : Declared DD τ) : Declared DD τ' := by
  induction h with
  | nil => exact hd
  | cons τ τj τ' κ π hκ hty _ ih =>
    apply ih
    obtain ⟨σ, σs, ⟨d, hd', hn, hk⟩, -, -, hj⟩ := hty
    exact hwf.complete d hd' _ _ hk τj (List.mem_of_getElem? hj)

/-- A declared type has a constructor (item 5 of `⊢data`). -/
theorem Declared.ctor (hwf : WfDecl DD) {τ : Ty} (h : Declared DD τ) : ∃ K τs, InCtors DD τ K τs := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨⟨K, τs⟩, hk⟩ := List.exists_mem_of_ne_nil _ (hwf.inhabited d hd)
  exact ⟨K, τs, d, hd, rfl, hk⟩

theorem Pat.letregions_sub_list {p : Pat} {ps : List Pat} (h : p ∈ ps) :
    p.letregions ⊆ Pat.listLetregions ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listLetregions]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

theorem Pat.regions_of_list {p : Pat} {ps : List Pat} {v : Val} (hp : p ∈ ps) {R : Region}
    (h : R ∈ p.regions) : R ∈ (Expr.case v ps).regions := Pat.regions_sub_case hp h

/-- lem:clause-complete-declared (Clause-completeness from declared region
types). Under `⊢data`, a derivation such that `Θ(R)` is declared at every
region of `dom Θ` occurring in its subject or its variable environment (or, at
a clause judgment, its scrutinee's located type), and whose subject's
`letregion` annotations are declared, is clause-complete.
The hypothesis that every `letregion` annotation of the subject is declared is
`hlr`. A node under a binder `letregion R : τ_R` reads `Θ[R ↦ τ_R]`, and
`R ∉ dom Θ`, so declaredness at `Θ` says nothing about `τ_R`; adequacy
(`Expr.Adeq`) supplies it at every use. -/
theorem lem_clause_complete_declared (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J)
    (h : ∀ R, R ∈ J.e.regions ∨ R ∈ J.Γ.regions → DeclaredAt DD Θ R)
    (hlr : ∀ p ∈ J.e.letregions, Declared DD p.2) : D.ClauseComplete := by
  refine HasType.rec
    (motive_1 := fun Θ J D => (∀ p ∈ J.e.letregions, Declared DD p.2) →
      (∀ R, R ∈ J.e.regions ∨ R ∈ J.Γ.regions → DeclaredAt DD Θ R) → D.ClauseComplete)
    (motive_2 := fun Θ J D => (∀ p ∈ J.pat.letregions, Declared DD p.2) →
      (∀ R, R ∈ J.pat.regions ∨ R ∈ J.Γ.regions ∨ R = J.scrut.loc.pos.region →
      DeclaredAt DD Θ R) → D.ClauseComplete)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hlr h
  case tVar => intros; trivial
  case tLoc => intros; trivial
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hlr h
    have hl : l.pos.region ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      Expr.regions_mem_loc (by simp [Expr.locs])
    refine ⟨ih₁ (fun p hp => hlr p (by simp [Expr.letregions, hp]))
      fun R hR => h R (hR.imp_left Expr.regions_letE₁),
      ih₂ (fun p hp => hlr p (by simp [Expr.letregions, hp])) fun R hR => h R ?_⟩
    rcases hR with hR | hR
    · exact Or.inl (Expr.regions_letE₂ hR)
    · rcases TEnv.regions_update hR with hR | hR
      · exact Or.inr hR
      · rw [Set.mem_singleton_iff.1 hR]; exact Or.inl hl
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hlr h
    -- the scrutinee's region occurs in the subject or in Γ
    have hls : ls.pos.region ∈ (Expr.case v pats).regions ∨ ls.pos.region ∈ Γ.regions := by
      rcases Dv.val_result rfl with ⟨x, rfl, hx⟩ | ⟨l, rfl, hl⟩
      · exact Or.inr ⟨x, _, hx, rfl⟩
      · left
        simp only at hl
        subst hl
        exact Expr.regions_case_v (Expr.regions_mem_loc (by simp [Expr.locs, Val.locs]))
    refine ⟨?_, ihv (by simp [Expr.letregions]) fun R hR => h R (hR.imp_left Expr.regions_case_v),
      fun i => ihp i (fun p hp => hlr p (Pat.letregions_sub_list (List.getElem_mem i.2) hp))
        fun R hR => ?_⟩
    · -- a constructor at the scrutinee type
      obtain ⟨τR, hR, hτ⟩ := lem_located_coherent Dv (Dv.cc_of_val trivial)
      have hdecl := (h _ hls τR hR)
      obtain ⟨K, τs, hK⟩ := (hτ.declared hwf hdecl).ctor hwf
      obtain ⟨p, hp, -⟩ := hc K τs hK
      exact List.ne_nil_of_mem hp
    · rcases hR with hR | hR | hR
      · exact h R (Or.inl (Pat.regions_of_list (List.getElem_mem i.2) hR))
      · exact h R (Or.inr hR)
      · rw [hR]; exact h _ hls
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hlr h
    exact ih hlr fun R' hR => h R' (hR.imp_left Expr.regions_letloc_e)
  case tAdvTags =>
    intros; rename_i ih hlr h; exact ih hlr fun R' hR => h R' (hR.imp_left Expr.regions_letloc_e)
  case tAdvField =>
    intros; rename_i ih hlr h; exact ih hlr fun R' hR => h R' (hR.imp_left Expr.regions_letloc_e)
  case tAfter =>
    intros; rename_i ih hlr h; exact ih hlr fun R' hR => h R' (hR.imp_left Expr.regions_letloc_e)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself _ h
    have hsub : ∀ n R, R ∈ (Expr.val (vs.getD n (.var ⟨0⟩))).regions →
        R ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions := by
      intro n R hR
      by_cases hn' : n < vs.length
      · exact Expr.regions_datacon_arg (getD_mem hn' _) hR
      · have : vs.getD n (.var ⟨0⟩) = .var ⟨0⟩ := by simp [List.getD_eq_getElem?_getD, hn']
        rw [this] at hR
        simp [Expr.regions, Expr.locs, Val.locs, Expr.bareRegions, locRegions] at hR
    exact ⟨fun j => ihfac j (by simp [Expr.letregions]) fun R hR => h R (hR.imp_left (hsub _ R)),
      fun t => ihself t (by simp [Expr.letregions]) fun R hR => h R (hR.imp_left (hsub _ R))⟩
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs _ h
    exact fun i => ihargs i (by simp [Expr.letregions]) fun R hR =>
      h R (hR.imp_left (Expr.regions_app_arg (List.getElem_mem i.2)))
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hlr h
    -- the body reads `Θ[R ↦ τ]`: `τ` is declared by the annotation hypothesis
    refine ih (fun p hp => hlr p (by simp [Expr.letregions, hp])) fun R' hR => ?_
    by_cases hR' : R' = R
    · subst hR'
      intro τ' hτ'
      rw [Function.update_self, Option.some.injEq] at hτ'
      subst hτ'
      exact hlr (R', τ) (by simp [Expr.letregions])
    · intro τ' hτ'
      rw [Function.update_of_ne hR'] at hτ'
      exact h R' (hR.imp_left Expr.regions_letregion) τ' hτ'
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hlr h
    refine ih (fun p hp => hlr p (by simpa [Pat.letregions] using hp)) fun R hR => ?_
    rcases hR with hR | hR
    · exact h R (Or.inl (Pat.regions_mk_e hR))
    · rcases TEnv.regions_extend hR with hR | ⟨b, hb, rfl⟩
      · exact h _ (Or.inr (Or.inl hR))
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have := (hbind i hi (hn ▸ hi)).2
        refine h _ (Or.inr (Or.inr ?_))
        rw [this]; split_ifs <;> rfl

/-- The clause form of lem:clause-complete-declared. -/
theorem lem_clause_complete_declared_pat (hwf : WfDecl DD) {J : PJudg} (D : PatType DD FD Θ J)
    (h : ∀ R, R ∈ J.pat.regions ∨ R ∈ J.Γ.regions ∨ R = J.scrut.loc.pos.region → DeclaredAt DD Θ R)
    (hlr : ∀ p ∈ J.pat.letregions, Declared DD p.2) :
    D.ClauseComplete := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    refine lem_clause_complete_declared hwf D (hlr := fun p hp => hlr p (by simpa [Pat.letregions] using hp))
      fun R hR => ?_
    rcases hR with hR | hR
    · exact h R (Or.inl (Pat.regions_mk_e hR))
    · rcases TEnv.regions_extend hR with hR | ⟨b, hb, rfl⟩
      · exact h _ (Or.inr (Or.inl hR))
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have := (hbind i hi (hn ▸ hi)).2
        refine h _ (Or.inr (Or.inr ?_))
        rw [this]; split_ifs <;> rfl

/-! ### lem:annotations-coherent -/

/-- Under item 3 of `⊢data`, the fields of a constructor factored against its
type come first: field `i` is factored exactly when `i < m`. -/
theorem numFactored_split (hwf : WfDecl DD) {τ : Ty} {K : Con} {τs : List Ty}
    (hK : InCtors DD τ K τs) {i : ℕ} (hi : i < τs.length) :
    (i < numFactored τs τ → τs[i] ≠ τ) ∧ (numFactored τs τ ≤ i → τs[i] = τ) := by
  obtain ⟨d, hd, hn, hk⟩ := hK
  obtain ⟨m, hm, hlt, hge⟩ := hwf.ordered d hd K τs hk
  rw [hn] at hlt hge
  have hnum : numFactored τs τ = m := by
    have hsplit : τs = τs.take m ++ τs.drop m := (List.take_append_drop m τs).symm
    unfold numFactored
    rw [hsplit, List.filter_append, List.length_append]
    have h₁ : (τs.take m).filter (· ≠ τ) = τs.take m := by
      rw [List.filter_eq_self]
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      simp only [List.length_take] at hj
      simp only [List.getElem_take]
      simpa using hlt j (by omega) (by omega)
    have h₂ : (τs.drop m).filter (· ≠ τ) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      simp only [List.length_drop] at hj
      simp only [List.getElem_drop, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, not_not]
      exact hge (m + j) (by omega) (by omega)
    rw [h₁, h₂, List.length_take]; simp; omega
  rw [hnum]
  exact ⟨fun h => hlt i h hi, fun h => hge i h hi⟩

/-- A factored field below a coherent position is coherent. -/
theorem coherent_child (hwf : WfDecl DD) {τR τp τj : Ty} {R : Region} {π : Path} {K : Con} {j : ℕ}
    (hθ : Θ R = some τR) (ht : TypeAt DD τR π τp) (hfac : InFac DD τp ⟨K, j⟩)
    (hty : TypeOfField DD K j τj) :
    TypeAt DD τR (π ++ [⟨K, j⟩]) τj := by
  exact (ht.append [⟨K, j⟩] τj).2 (.cons _ _ _ _ _ hfac hty (.nil _))

theorem LTy.Coherent.of_typeAt {t : LTy} {τR : Ty} (hθ : Θ t.loc.pos.region = some τR)
    (ht : TypeAt DD τR t.loc.pos.path t.ty) : t.Coherent DD Θ := ⟨τR, hθ, ht.pathOf, ht⟩

/-- T-Pattern's binder annotations are coherent at a coherent scrutinee. -/
theorem binder_coherent (hwf : WfDecl DD) {τs'' : Ty} {ls : Loc} {K : Con} {τs : List Ty}
    (hK : InCtors DD τs'' K τs) {τR : Ty} (hθ : Θ ls.pos.region = some τR)
    (hts : TypeAt DD τR ls.pos.path τs'') {i : ℕ} (hi : i < τs.length) {l : Loc}
    (hl : l.pos = if i + 1 ≤ numFactored τs τs'' then ls.pos.child ⟨K, i + 1⟩ else ls.pos) :
    LTy.Coherent DD Θ ⟨τs[i], l⟩ := by
  obtain ⟨hf, hs⟩ := numFactored_split hwf hK hi
  split_ifs at hl with hc
  · have hne := hf (by omega)
    have hfac : InFac DD τs'' ⟨K, i + 1⟩ := ⟨τs, τs[i], hK, by simp, by simp, hne⟩
    have hty : TypeOfField DD K (i + 1) τs[i] :=
      ⟨τs'', τs, hK, fun τ₂ τs₂ h₂ => InCtors.unique hwf h₂ hK, by simp, by simp⟩
    refine LTy.Coherent.of_typeAt (τR := τR) (by rw [hl]; exact hθ) ?_
    rw [hl]
    exact coherent_child hwf hθ hts hfac hty
  · have heq := hs (by omega)
    refine LTy.Coherent.of_typeAt (τR := τR) (by rw [hl]; exact hθ) ?_
    rw [hl, heq]; exact hts

/-- T-LetLoc-Advance-Field's annotation is coherent, from its own premise
putting its location in `Σ` (item coh:senv) and `TypeOfField(K, j) = τ'`. -/
theorem advField_coherent {Sg : LocSet} (hS : ∀ l ∈ Sg, RegPath DD Θ l.pos.region l.pos.path)
    {L₀ : Atom} {ρ : Pos} {K : Con} {j : ℕ} {τ' : Ty}
    (hmem : (⟨L₀, ρ.child ⟨K, j⟩⟩ : Loc) ∈ Sg) (hty : TypeOfField DD K j τ') :
    LTy.Coherent DD Θ ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩ := by
  obtain ⟨τR, hθ, hp⟩ := hS _ hmem
  simp only [Pos.child] at hθ hp
  obtain ⟨τp, ht, hp'⟩ := hp.split
  cases hp' with
  | cons _ τj _ _ hfac hty' _ =>
    obtain rfl := TypeOfField.functional hty' hty
    exact LTy.Coherent.of_typeAt (τR := τR) hθ ((ht.append _ _).2 (.cons _ _ _ _ _ hfac hty' (.nil _)))

theorem CoherentCtx.update_tenv {Γ : TEnv} {Sg : LocSet} {C : CEnv} (h : CoherentCtx DD Θ Γ Sg C)
    {x : Var} {t : LTy} (ht : t.Coherent DD Θ) :
    CoherentCtx DD Θ (Function.update Γ x (some t)) (Sg ∪ {t.loc}) C := by
  refine ⟨fun y t' hy => ?_, fun l hl => ?_, h.2.2.1, h.2.2.2⟩
  · by_cases e : y = x
    · subst e; simp only [Function.update_self, Option.some.injEq] at hy; subst hy; exact ht
    · rw [Function.update_of_ne e] at hy; exact h.1 y t' hy
  · rcases hl with hl | hl
    · exact h.2.1 l hl
    · rw [Set.mem_singleton_iff.1 hl]; obtain ⟨τR, hθ, hp, -⟩ := ht; exact ⟨τR, hθ, hp⟩

theorem CoherentCtx.update_cenv {Γ : TEnv} {Sg : LocSet} {C : CEnv} (h : CoherentCtx DD Θ Γ Sg C)
    {l : Loc} {le : LocExpr} (hs : ∀ R τ, le = .start R τ → Θ R = some τ)
    (hl : ∀ t ∈ le.ltys, t.Coherent DD Θ) : CoherentCtx DD Θ Γ Sg (Function.update C l (some le)) := by
  refine ⟨h.1, h.2.1, fun l' R τ h' => ?_, fun l' le' h' => ?_⟩
  · by_cases e : l' = l
    · subst e; simp only [Function.update_self, Option.some.injEq] at h'; exact hs R τ h'
    · rw [Function.update_of_ne e] at h'; exact h.2.2.1 l' R τ h'
  · by_cases e : l' = l
    · subst e; simp only [Function.update_self, Option.some.injEq] at h'; subst h'; exact hl
    · rw [Function.update_of_ne e] at h'; exact h.2.2.2 l' le' h'

theorem CoherentCtx.extend {Γ : TEnv} {Sg : LocSet} {C : CEnv} (h : CoherentCtx DD Θ Γ Sg C)
    {bs : List (Var × LTy)} (hbs : ∀ b ∈ bs, b.2.Coherent DD Θ) :
    CoherentCtx DD Θ (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C := by
  refine ⟨fun y t hy => ?_, fun l hl => ?_, h.2.2.1, h.2.2.2⟩
  · rcases TEnv.extend_some Γ bs y t hy with hy | ⟨b, hb, rfl⟩
    · exact h.1 y t hy
    · exact hbs b hb
  · rcases hl with hl | ⟨b, hb, rfl⟩
    · exact h.2.1 l hl
    · obtain ⟨τR, hθ, hp, -⟩ := hbs b hb; exact ⟨τR, hθ, hp⟩

theorem Pat.ltys_sub_list {p : Pat} {ps : List Pat} (h : p ∈ ps) : p.ltys ⊆ Pat.listLtys ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listLtys]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

theorem Pat.starts_sub_list {p : Pat} {ps : List Pat} (h : p ∈ ps) : p.starts ⊆ Pat.listStarts ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listStarts]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

theorem Pat.mem_listLtys {t : LTy} {ps : List Pat} : t ∈ Pat.listLtys ps ↔ ∃ p ∈ ps, t ∈ p.ltys := by
  induction ps with
  | nil => simp [Pat.listLtys]
  | cons q ps ih => simp [Pat.listLtys, ih]

theorem Pat.mem_listStarts {Rτ : Region × Ty} {ps : List Pat} :
    Rτ ∈ Pat.listStarts ps ↔ ∃ p ∈ ps, Rτ ∈ p.starts := by
  induction ps with
  | nil => simp [Pat.listStarts]
  | cons q ps ih => simp [Pat.listStarts, ih]

/-! ### Reading annotations under `letregion` binders

A located type or a `start` written under a binder `letregion R : τ_R` is read
at `Θ[R ↦ τ_R]` (region-allocation extension): coherence at `Θ` is asked only
of those whose region no enclosing binder binds. -/

theorem LTy.Coherent.congr {Θ Θ' : Theta} {t : LTy} (h : t.Coherent DD Θ)
    (e : Θ t.loc.pos.region = Θ' t.loc.pos.region) : t.Coherent DD Θ' := by
  obtain ⟨τR, hθ, hp, ht⟩ := h; exact ⟨τR, e ▸ hθ, hp, ht⟩

theorem LTy.Coherent.ext {Θ Θ' : Theta} {t : LTy} (h : t.Coherent DD Θ) (e : Theta.Ext Θ Θ') :
    t.Coherent DD Θ' := by
  obtain ⟨τR, hθ, hp, ht⟩ := h; exact ⟨τR, e _ _ hθ, hp, ht⟩

theorem CoherentCtx.ext {Θ Θ' : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} (h : CoherentCtx DD Θ Γ Sg C)
    (e : Theta.Ext Θ Θ') : CoherentCtx DD Θ' Γ Sg C := by
  refine ⟨fun x t hx => (h.1 x t hx).ext e, fun l hl => ?_, fun l R τ hl => e _ _ (h.2.2.1 l R τ hl),
    fun l le hl t ht => (h.2.2.2 l le hl t ht).ext e⟩
  obtain ⟨τ, hτ, hp⟩ := h.2.1 l hl; exact ⟨τ, e _ _ hτ, hp⟩

theorem Theta.Ext.trans {Θ₁ Θ₂ Θ₃ : Theta} (h₁ : Theta.Ext Θ₁ Θ₂) (h₂ : Theta.Ext Θ₂ Θ₃) :
    Theta.Ext Θ₁ Θ₃ := fun R τ h => h₂ R τ (h₁ R τ h)

theorem Theta.Ext.refl (Θ : Theta) : Theta.Ext Θ Θ := fun _ _ h => h

theorem Theta.ext_update {Θ : Theta} {R : Region} (h : Θ R = none) (τ : Ty) :
    Theta.Ext Θ (Function.update Θ R (some τ)) := by
  intro R' τ' h'
  have : R' ≠ R := by rintro rfl; rw [h] at h'; cases h'
  rw [Function.update_of_ne this]; exact h'

/-- A located type is coherent at `Θ`, or at `Θ[R ↦ τ_R]` for one of the
binders `bs` at its own region. -/
def LTy.CoherentUnder (DD : Decls) (Θ : Theta) (bs : List (Region × Ty)) (t : LTy) : Prop :=
  t.Coherent DD Θ ∨ ∃ p ∈ bs, t.loc.pos.region = p.1 ∧ t.Coherent DD (Function.update Θ p.1 (some p.2))

/-- A `start R : τ` has `Θ(R) = τ`, or is written under a binder `letregion R : τ`
of `bs`. -/
def StartUnder (Θ : Theta) (bs : List (Region × Ty)) (Rτ : Region × Ty) : Prop :=
  Θ Rτ.1 = some Rτ.2 ∨ Rτ ∈ bs

theorem LTy.CoherentUnder.mono {Θ : Theta} {bs bs' : List (Region × Ty)} {t : LTy}
    (h : t.CoherentUnder DD Θ bs) (hs : bs ⊆ bs') : t.CoherentUnder DD Θ bs' := by
  rcases h with h | ⟨p, hp, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hs hp, h⟩

theorem StartUnder.mono {Θ : Theta} {bs bs' : List (Region × Ty)} {Rτ : Region × Ty}
    (h : StartUnder Θ bs Rτ) (hs : bs ⊆ bs') : StartUnder Θ bs' Rτ := h.imp_right (hs ·)

/-- Under a binder `letregion R : τ`, read the conclusions at `Θ`. -/
theorem LTy.CoherentUnder.letregion {Θ : Theta} {R : Region} {τ : Ty} {bs : List (Region × Ty)}
    {t : LTy} (h : t.CoherentUnder DD (Function.update Θ R (some τ)) bs) :
    t.CoherentUnder DD Θ ((R, τ) :: bs) := by
  rcases h with h | ⟨p, hp, hr, h⟩
  · by_cases e : t.loc.pos.region = R
    · exact Or.inr ⟨(R, τ), List.mem_cons_self, e, h⟩
    · exact Or.inl (h.congr (by rw [Function.update_of_ne e]))
  · refine Or.inr ⟨p, List.mem_cons_of_mem _ hp, hr, h.congr ?_⟩
    rw [hr]
    by_cases e : p.1 = R
    · rw [e, Function.update_self, Function.update_self]
    · rw [Function.update_self, Function.update_self]

theorem StartUnder.letregion {Θ : Theta} {R : Region} {τ : Ty} {bs : List (Region × Ty)}
    {Rτ : Region × Ty} (h : StartUnder (Function.update Θ R (some τ)) bs Rτ) :
    StartUnder Θ ((R, τ) :: bs) Rτ := by
  rcases h with h | h
  · by_cases e : Rτ.1 = R
    · rw [e, Function.update_self, Option.some.injEq] at h
      obtain ⟨R₁, τ₁⟩ := Rτ
      simp only at e h
      subst e h
      exact Or.inr List.mem_cons_self
    · rw [Function.update_of_ne e] at h; exact Or.inl h
  · exact Or.inr (List.mem_cons_of_mem _ h)

/-- lem:annotations-coherent, conclusions on the subject: at a coherent
triple and a clause-complete derivation, every located type occurring in the
subject is coherent and every `start R : τ` in it has `Θ(R) = τ`, each read at
`Θ` extended by the `letregion` binder of its own region, if one encloses it
(for a clause, at a coherent scrutinee).
The conclusions are read under the subject's binders (`LTy.CoherentUnder`,
`StartUnder`), not at `Θ` itself: under `letregion R : τ_R`, `R ∉ dom Θ`, so a
located type or `start` at `R` is coherent only at `Θ[R ↦ τ_R]`. -/
theorem HasType.annotations (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hctx : CoherentCtx DD Θ J.Γ J.Sg J.C) :
    (∀ t ∈ J.e.ltys, t.CoherentUnder DD Θ J.e.letregions) ∧
      (∀ Rτ ∈ J.e.starts, StartUnder Θ J.e.letregions Rτ) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → CoherentCtx DD Θ J.Γ J.Sg J.C →
      (∀ t ∈ J.e.ltys, t.CoherentUnder DD Θ J.e.letregions) ∧
        (∀ Rτ ∈ J.e.starts, StartUnder Θ J.e.letregions Rτ))
    (motive_2 := fun Θ J D => D.ClauseComplete → CoherentCtx DD Θ J.Γ J.Sg J.C →
      J.scrut.Coherent DD Θ →
      (∀ t ∈ J.pat.ltys, t.CoherentUnder DD Θ J.pat.letregions) ∧
        (∀ Rτ ∈ J.pat.starts, StartUnder Θ J.pat.letregions Rτ))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc hctx
  case tVar => intros; exact ⟨by simp [Expr.ltys], by simp [Expr.starts]⟩
  case tLoc => intros; exact ⟨by simp [Expr.ltys], by simp [Expr.starts]⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hctx
    obtain ⟨τR, hθ, ht⟩ := lem_located_coherent D₁ hcc.1
    have hc : LTy.Coherent DD Θ ⟨τ₁, l⟩ := LTy.Coherent.of_typeAt hθ ht
    obtain ⟨h₁, h₁'⟩ := ih₁ hcc.1 hctx
    obtain ⟨h₂, h₂'⟩ := ih₂ hcc.2 (hctx.update_tenv hc)
    have s₁ : e₁.letregions ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).letregions := by
      simp only [Expr.letregions]; exact List.subset_append_left _ _
    have s₂ : e₂.letregions ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).letregions := by
      simp only [Expr.letregions]; exact List.subset_append_right _ _
    refine ⟨fun t ht => ?_, fun Rτ h => ?_⟩
    · simp only [Expr.ltys, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht | ht
      exacts [Or.inl hc, (h₁ t ht).mono s₁, (h₂ t ht).mono s₂]
    · simp only [Expr.starts, List.mem_append] at h
      rcases h with h | h
      exacts [(h₁' Rτ h).mono s₁, (h₂' Rτ h).mono s₂]
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hctx
    obtain ⟨-, hccv, hccp⟩ := hcc
    obtain ⟨τR, hθ, ht⟩ := lem_located_coherent Dv hccv
    have hs : LTy.Coherent DD Θ ⟨τs'', ls⟩ := LTy.Coherent.of_typeAt hθ ht
    have hpat := fun i : Fin pats.length => ihp i (hccp i) hctx hs
    refine ⟨fun t' ht' => ?_, fun Rτ h => ?_⟩
    · simp only [Expr.ltys] at ht'
      obtain ⟨p, hp, hin⟩ := Pat.mem_listLtys.1 ht'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ((hpat ⟨i, hi⟩).1 t' hin).mono (Pat.letregions_sub_list hp)
    · simp only [Expr.starts] at h
      obtain ⟨p, hp, hin⟩ := Pat.mem_listStarts.1 h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ((hpat ⟨i, hi⟩).2 Rτ hin).mono (Pat.letregions_sub_list hp)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc hctx
    obtain ⟨h₁, h₂⟩ := ih hcc (hctx.update_cenv (fun R' τ' h => by cases h; exact hτ) (by simp [LocExpr.ltys]))
    refine ⟨fun t' ht' => ?_, fun Rτ h => ?_⟩
    · simp only [Expr.ltys, LocExpr.ltys, List.nil_append] at ht'; exact h₁ t' ht'
    · simp only [Expr.starts, LocExpr.starts, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl hτ
      · exact h₂ Rτ h
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hctx
    obtain ⟨h₁, h₂⟩ := ih hcc (hctx.update_cenv (fun _ _ h => by cases h) (by simp [LocExpr.ltys]))
    exact ⟨by simpa [Expr.ltys, LocExpr.ltys, Expr.letregions] using h₁,
      by simpa [Expr.starts, LocExpr.starts, Expr.letregions] using h₂⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hctx
    have hc := advField_coherent hctx.2.1 hS hty
    obtain ⟨h₁, h₂⟩ := ih hcc (hctx.update_cenv (fun _ _ h => by cases h)
      (by simpa [LocExpr.ltys] using hc))
    refine ⟨fun t' ht' => ?_, by simpa [Expr.starts, LocExpr.starts, Expr.letregions] using h₂⟩
    simp only [Expr.ltys, LocExpr.ltys, List.cons_append, List.nil_append, List.mem_cons] at ht'
    rcases ht' with rfl | ht'
    · exact Or.inl hc
    · exact h₁ t' ht'
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hctx
    have hc : LTy.Coherent DD Θ ⟨τ', ⟨L', ρ⟩⟩ := LTy.Coherent.of_typeAt (τR := τR) hR hτ'
    obtain ⟨h₁, h₂⟩ := ih hcc (hctx.update_cenv (fun _ _ h => by cases h)
      (by simpa [LocExpr.ltys] using hc))
    refine ⟨fun t' ht' => ?_, by simpa [Expr.starts, LocExpr.starts, Expr.letregions] using h₂⟩
    simp only [Expr.ltys, LocExpr.ltys, List.cons_append, List.nil_append, List.mem_cons] at ht'
    rcases ht' with rfl | ht'
    · exact Or.inl hc
    · exact h₁ t' ht'
  case tData => intros; exact ⟨by simp [Expr.ltys], by simp [Expr.starts]⟩
  case tApp => intros; exact ⟨by simp [Expr.ltys], by simp [Expr.starts]⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc hctx
    obtain ⟨h₁, h₂⟩ := ih hcc (hctx.ext (Theta.ext_update hdom τ))
    exact ⟨fun t' ht' => (h₁ t' (by simpa [Expr.ltys] using ht')).letregion,
      fun Rτ h => (h₂ Rτ (by simpa [Expr.starts] using h)).letregion⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hctx hs
    obtain ⟨τR, hθ, -, hts⟩ := hs
    have hbs : ∀ b ∈ bs, b.2.Coherent DD Θ := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨h1, h2⟩ := hbind i hi (hn ▸ hi)
      have := binder_coherent hwf hK hθ hts (hn ▸ hi) h2
      rw [← h1] at this
      exact this
    obtain ⟨h₁, h₂⟩ := ih hcc (hctx.extend hbs)
    refine ⟨fun t' ht' => ?_, by simpa [Pat.starts, Pat.letregions] using h₂⟩
    simp only [Pat.ltys, List.mem_append, List.mem_map] at ht'
    rcases ht' with ⟨b, hb, rfl⟩ | ht'
    · exact Or.inl (hbs b hb)
    · simpa [Pat.letregions] using h₁ t' ht'

/-- A judgment is read at a coherent triple (and, at a clause judgment, a
coherent scrutinee). -/
def DNode.Coh : DNode DD FD → Prop
  | .e Θ J _ => CoherentCtx DD Θ J.Γ J.Sg J.C
  | .p Θ J _ => CoherentCtx DD Θ J.Γ J.Sg J.C ∧ J.scrut.Coherent DD Θ

theorem DNode.child_coh (hwf : WfDecl DD) (n c : DNode DD FD) (hc : c ∈ n.children)
    (hcc : n.CC) (h : n.Coh) : c.Coh := by
  cases n with
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ τ₁ l _ _ _ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h
      · obtain ⟨τR, hθ, ht⟩ := lem_located_coherent D₁ hcc.1
        exact CoherentCtx.update_tenv (t := ⟨τ₁, l⟩) h (LTy.Coherent.of_typeAt hθ ht)
    | tCase _ _ _ _ _ _ _ _ _ v τs'' ls pats t Dv =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · exact h
      · obtain ⟨τR, hθ, ht⟩ := lem_located_coherent Dv hcc.2.1
        exact ⟨h, LTy.Coherent.of_typeAt (t := ⟨τs'', ls⟩) hθ ht⟩
    | tStart _ _ _ _ _ _ _ _ _ L R τ _ _ _ hτ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact CoherentCtx.update_cenv h (fun R' τ' e => by cases e; exact hτ) (by simp [LocExpr.ltys])
    | tAdvTags =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact CoherentCtx.update_cenv h (fun _ _ e => by cases e) (by simp [LocExpr.ltys])
    | tAdvField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ hty =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact CoherentCtx.update_cenv h (fun _ _ e => by cases e)
        (by simpa [LocExpr.ltys] using advField_coherent h.2.1 hS hty)
    | tAfter _ _ _ _ _ _ _ _ _ _ _ _ τR τ' _ _ _ _ _ hR hτ' =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact CoherentCtx.update_cenv h (fun _ _ e => by cases e)
        (by simpa [LocExpr.ltys] using LTy.Coherent.of_typeAt (τR := τR) hR hτ')
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact h
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact h
    | tRegion _ _ _ _ _ _ _ _ _ R τ _ _ hdom =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact h.ext (Theta.ext_update hdom τ)
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      obtain ⟨hctx, τR, hθ, -, hts⟩ := h
      refine hctx.extend fun b hb => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨h1, h2⟩ := hbind i hi (hn ▸ hi)
      have := binder_coherent hwf hK hθ hts (hn ▸ hi) h2
      rw [← h1] at this
      exact this

theorem DNode.coh_nodes (hwf : WfDecl DD) (root : DNode DD FD) (hcc : root.CC) (h : root.Coh) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n → n.Coh := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n hn
    simp only [DNode.subAt, Option.some.injEq] at hn
    subst hn; exact h
  | cons i a ih =>
    intro n hn
    simp only [DNode.subAt] at hn
    cases hc : root.children[i]? with
    | none => simp [hc] at hn
    | some c =>
      rw [hc, Option.bind_some] at hn
      have hmem : c ∈ root.children := List.mem_of_getElem? hc
      exact ih c ((DNode.child_facts root c hmem).1 hcc) (root.child_coh hwf c hmem hcc h) n hn

/-- lem:annotations-coherent (Annotation coherence), part 1: under `⊢data`, at
a coherent triple and a clause-complete derivation of
`Γ;Σ;C;A;N;U ⊢ A';N';U'; e : τ̂`, the result `τ̂` is coherent, every located
type occurring in `e` is coherent, every `start R : τ` in `e` has
`Θ(R) = τ` (each read at `Θ` extended by the binder of its own region, if a
`letregion` of `e` encloses it), and every judgment of the derivation is read at
a coherent triple (at its own `Θ`).
The second and third conclusions are read under the
binders (`LTy.CoherentUnder`, `StartUnder`); see `HasType.annotations`. -/
theorem lem_annotations_coherent (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hctx : CoherentCtx DD Θ J.Γ J.Sg J.C) :
    J.t.Coherent DD Θ ∧ (∀ t ∈ J.e.ltys, t.CoherentUnder DD Θ J.e.letregions) ∧
      (∀ Rτ ∈ J.e.starts, StartUnder Θ J.e.letregions Rτ) ∧
      ∀ (a : List ℕ) (n : DNode DD FD), (DNode.e _ J D).subAt a = some n → n.Coh := by
  obtain ⟨τR, hθ, ht⟩ := lem_located_coherent D hcc
  obtain ⟨h₁, h₂⟩ := D.annotations hwf hcc hctx
  exact ⟨LTy.Coherent.of_typeAt hθ ht, h₁, h₂, DNode.coh_nodes hwf (.e _ J D) hcc hctx⟩

/-- lem:annotations-coherent, part 2: the same four conclusions of a clause
judgment at a coherent scrutinee. -/
theorem lem_annotations_coherent_pat (hwf : WfDecl DD) {J : PJudg} (D : PatType DD FD Θ J)
    (hcc : D.ClauseComplete) (hctx : CoherentCtx DD Θ J.Γ J.Sg J.C) (hs : J.scrut.Coherent DD Θ) :
    J.t.Coherent DD Θ ∧ (∀ t ∈ J.pat.ltys, t.CoherentUnder DD Θ J.pat.letregions) ∧
      (∀ Rτ ∈ J.pat.starts, StartUnder Θ J.pat.letregions Rτ) ∧
      ∀ (a : List ℕ) (n : DNode DD FD), (DNode.p _ J D).subAt a = some n → n.Coh := by
  refine ⟨?_, ?_, ?_, DNode.coh_nodes hwf (.p _ J D) hcc ⟨hctx, hs⟩⟩
  · obtain ⟨τR, hθ, ht⟩ := lem_located_coherent_pat D hcc
    exact LTy.Coherent.of_typeAt hθ ht
  all_goals
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      obtain ⟨τR, hθ, -, hts⟩ := hs
      have hbs : ∀ b ∈ bs, b.2.Coherent DD Θ := by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨h1, h2⟩ := hbind i hi (hn ▸ hi)
        have := binder_coherent hwf hK hθ hts (hn ▸ hi) h2
        rw [← h1] at this
        exact this
      obtain ⟨h₁, h₂⟩ := D.annotations hwf hcc (hctx.extend hbs)
      first
        | (intro t' ht'
           simp only [Pat.ltys, List.mem_append, List.mem_map] at ht'
           rcases ht' with ⟨b, hb, rfl⟩ | ht'
           · exact Or.inl (hbs b hb)
           · simpa [Pat.letregions] using h₁ t' ht')
        | simpa [Pat.starts, Pat.letregions] using h₂

end SoCal
