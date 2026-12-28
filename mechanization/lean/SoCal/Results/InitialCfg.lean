/-
lem:initial-cfgwf (initial configuration well-formedness) and thm:type-safety
(`thm_type_safety`; `type_safety_of_admitted` from `Admitted`), which combines
it with lem:type-safety-general (`SoCal/Results/TypeSafety.lean`).

The initial configuration is `⟨Θ_{P;b}; ε; {L_b^{R_b} ↦ c₀}; e₀⟩` with
`Θ_{P;b} = programTheta P b`. Its zero cursor `c₀` is a hypothesis
(`IsZeroCursor P.decls b.τ c₀`); `⊢data` supplies one (`zeroCursor_exists`).
-/
import SoCal.Results.TypeSafety
import SoCal.Results.StoreStart
import SoCal.Results.AllocDomain
import SoCal.Results.Coherent
import SoCal.Adequacy.Finite
import SoCal.Admission

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### `letregion` binders and annotations -/

mutual
/-- A `letregion` binder of a term carries a `letregion` annotation. -/
theorem Expr.regionBinders_letregions : ∀ (e : Expr) (R : Region) (b : Expr), (R, b) ∈ e.regionBinders →
    ∃ τ, (R, τ) ∈ e.letregions
  | .val _, _, _, h => by simp [Expr.regionBinders] at h
  | .app .., _, _, h => by simp [Expr.regionBinders] at h
  | .datacon .., _, _, h => by simp [Expr.regionBinders] at h
  | .letE _ _ e₁ e₂, R, b, h => by
    simp only [Expr.regionBinders, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨τ, hτ⟩ := Expr.regionBinders_letregions e₁ R b h
      exact ⟨τ, by simp [Expr.letregions, hτ]⟩
    · obtain ⟨τ, hτ⟩ := Expr.regionBinders_letregions e₂ R b h
      exact ⟨τ, by simp [Expr.letregions, hτ]⟩
  | .letloc l le e, R, b, h => by
    simp only [Expr.regionBinders] at h
    obtain ⟨τ, hτ⟩ := Expr.regionBinders_letregions e R b h
    exact ⟨τ, by simp [Expr.letregions, hτ]⟩
  | .letregion R' τ' e, R, b, h => by
    simp only [Expr.regionBinders, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · exact ⟨τ', by simp [Expr.letregions]⟩
    · obtain ⟨τ, hτ⟩ := Expr.regionBinders_letregions e R b h
      exact ⟨τ, by simp [Expr.letregions, hτ]⟩
  | .case v ps, R, b, h => by
    simp only [Expr.regionBinders] at h
    obtain ⟨τ, hτ⟩ := Pat.listRegionBinders_letregions ps R b h
    exact ⟨τ, by simp [Expr.letregions, hτ]⟩
theorem Pat.listRegionBinders_letregions : ∀ (ps : List Pat) (R : Region) (b : Expr),
    (R, b) ∈ Pat.listRegionBinders ps → ∃ τ, (R, τ) ∈ Pat.listLetregions ps
  | [], _, _, h => by simp [Pat.listRegionBinders] at h
  | .mk K bs e :: ps, R, b, h => by
    simp only [Pat.listRegionBinders, Pat.regionBinders, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨τ, hτ⟩ := Expr.regionBinders_letregions e R b h
      exact ⟨τ, by simp [Pat.listLetregions, Pat.letregions, hτ]⟩
    · obtain ⟨τ, hτ⟩ := Pat.listRegionBinders_letregions ps R b h
      exact ⟨τ, by simp [Pat.listLetregions, hτ]⟩
end

/-! ### The output allocation environment's keys -/

/-- An output allocation key is an input key or a `letregion` binder of the
subject: only T-LetRegion adds a key. -/
theorem HasType.aenv_keys {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    J.A'.regions ⊆ J.A.regions ∪ {R | R ∈ J.e.regionBinders.map Prod.fst} := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete →
      J.A'.regions ⊆ J.A.regions ∪ {R | R ∈ J.e.regionBinders.map Prod.fst})
    (motive_2 := fun Θ J D => D.ClauseComplete →
      J.A'.regions ⊆ J.A.regions ∪ {R | R ∈ J.pat.regionBinders.map Prod.fst})
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact Set.subset_union_left
  case tLoc => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _; exact Set.subset_union_left
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R hR
    rcases ih₂ hcc.2 hR with h | h
    · rcases ih₁ hcc.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp only [Set.mem_setOf_eq, Expr.regionBinders, List.map_append,
          List.mem_append] at h ⊢; exact Or.inl h)
    · exact Or.inr (by simp only [Set.mem_setOf_eq, Expr.regionBinders, List.map_append,
        List.mem_append] at h ⊢; exact Or.inr h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R hR
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    rcases ihp ⟨0, h0⟩ (hcl _) hR with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      simp only [Set.mem_setOf_eq, List.mem_map] at h ⊢
      obtain ⟨p, hp, rfl⟩ := h
      exact ⟨p, by simpa [Expr.regionBinders] using Pat.rb_mem_list (List.getElem_mem h0) p hp, rfl⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc R' hR'
    have hs : (A R).isSome := by
      rcases hA.2 with ⟨h, -⟩ | ⟨F, L, h, -⟩ <;> simp [h]
    rcases ih hcc hR' with h | h
    · exact Or.inl (by rw [AEnv.regions_start hs] at h; exact h)
    · exact Or.inr (by simpa [Expr.regionBinders] using h)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc R' hR'
    rcases ih hcc hR' with h | h
    · exact Or.inl (by rw [AEnv.regions_set (by simp [hF])] at h; exact h)
    · exact Or.inr (by simpa [Expr.regionBinders] using h)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc R' hR'
    rcases ih hcc hR' with h | h
    · exact Or.inl (by rw [AEnv.regions_set (by simp [hF])] at h; exact h)
    · exact Or.inr (by simpa [Expr.regionBinders] using h)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc R' hR'
    rcases ih hcc hR' with h | h
    · exact Or.inl (by rw [AEnv.regions_set (by simp [hF])] at h; exact h)
    · exact Or.inr (by simpa [Expr.regionBinders] using h)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc R' hR'
    exact Or.inl (by rw [AEnv.regions_set (by simp [hF])] at hR'; exact hR')
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ih hcc
    exact Set.subset_union_left
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc R' hR'
    have e' : R' ≠ R := by
      rintro rfl; simp [AEnv.regions, AEnv.remove] at hR'
    have hR'' : R' ∈ AEnv.regions A'' := by
      simpa [AEnv.regions, AEnv.remove, Function.update_of_ne e'] using hR'
    rcases ih hcc hR'' with h | h
    · refine Or.inl ?_
      simpa [AEnv.regions, AEnv.insertUnstarted, Function.update_of_ne e'] using h
    · exact Or.inr (by simp only [Set.mem_setOf_eq, Expr.regionBinders, List.map_cons,
        List.mem_cons] at h ⊢; exact Or.inr h)
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc R' hR'
    rcases ih hcc hR' with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Pat.regionBinders] using h)


/-! ### Binder-sensitive adequacy of a typed subject

A clause-complete derivation read at a coherent triple, at a `Θ` whose every
value is declared and whose subject's `letregion` annotations are declared, has
an adequate subject: every location it writes is at a region its rule reads in
`Θ` (T-Concrete-Loc, T-Var and the location rules' own premises), every located
type is coherent (lem:located-coherent, lem:annotations-coherent), and a
`letregion R : τ_R` has `R ∉ dom Θ` (T-LetRegion's premise) with its body read
at `Θ[R ↦ τ_R]`. -/

/-- Every value of `Θ` is a declared datatype. -/
def AllDeclared (DD : Decls) (Θ : Theta) : Prop := ∀ R τ, Θ R = some τ → Declared DD τ

theorem AllDeclared.update {Θ : Theta} (h : AllDeclared DD Θ) {R : Region} {τ : Ty} (hτ : Declared DD τ) :
    AllDeclared DD (Function.update Θ R (some τ)) := by
  intro R' τ' h'
  by_cases e : R' = R
  · subst e; simp only [Function.update_self, Option.some.injEq] at h'; subst h'; exact hτ
  · rw [Function.update_of_ne e] at h'; exact h R' τ' h'

theorem LTy.Coherent.adeq {Θ : Theta} {t : LTy} (h : t.Coherent DD Θ) (hΘ : AllDeclared DD Θ) :
    LTyAdeq DD Θ t := by
  refine ⟨?_, h⟩
  obtain ⟨τR, hθ, -⟩ := h
  exact ⟨τR, hθ, hΘ _ _ hθ⟩

/-- A value derivation's value and result location are adequate. -/
theorem HasType.val_adeq {J : Judg} (D : HasType DD FD Θ J) (hΘ : AllDeclared DD Θ) {v : Val}
    (hv : J.e = .val v) : ValAdeq DD Θ v ∧ LocAdeq DD Θ J.t.loc := by
  cases D with
  | tVar Γ Sg C A N U x τ τR l hΓ hS hR =>
    simp only [Expr.val.injEq] at hv; subst hv
    exact ⟨trivial, τR, hR, hΘ _ _ hR⟩
  | tLoc Γ Sg C A N U τ τR l hS hR =>
    simp only [Expr.val.injEq] at hv; subst hv
    exact ⟨⟨τR, hR, hΘ _ _ hR⟩, τR, hR, hΘ _ _ hR⟩
  | _ => simp at hv

theorem Pat.listAdeq_of_mem {Θ : Theta} : ∀ {ps : List Pat}, (∀ p ∈ ps, Pat.adeq DD Θ p) →
    Pat.listAdeq DD Θ ps
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, Pat.listAdeq_of_mem fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- A typed subject is adequate, at a coherent triple, a `Θ` of
declared values, and declared `letregion` annotations. -/
theorem HasType.adeq (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hctx : CoherentCtx DD Θ J.Γ J.Sg J.C) (hΘ : AllDeclared DD Θ)
    (hlr : ∀ p ∈ J.e.letregions, Declared DD p.2) : Expr.Adeq DD Θ J.e := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → CoherentCtx DD Θ J.Γ J.Sg J.C → AllDeclared DD Θ →
      (∀ p ∈ J.e.letregions, Declared DD p.2) → Expr.Adeq DD Θ J.e)
    (motive_2 := fun Θ J D => D.ClauseComplete → CoherentCtx DD Θ J.Γ J.Sg J.C →
      J.scrut.Coherent DD Θ → AllDeclared DD Θ →
      (∀ p ∈ J.pat.letregions, Declared DD p.2) → Pat.adeq DD Θ J.pat)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc hctx hΘ hlr
  case tVar => intros; exact trivial
  case tLoc =>
    intro Θ _ _ _ _ _ _ _ τR l _ hR _ _ _ hΘ _
    exact ⟨τR, hR, hΘ _ _ hR⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hctx hΘ hlr
    obtain ⟨τR, hθ, ht⟩ := lem_located_coherent D₁ hcc.1
    have hc : LTy.Coherent DD Θ ⟨τ₁, l⟩ := LTy.Coherent.of_typeAt hθ ht
    exact ⟨hc.adeq hΘ, ih₁ hcc.1 hctx hΘ (fun p hp => hlr p (by simp [Expr.letregions, hp])),
      ih₂ hcc.2 (hctx.update_tenv hc) hΘ (fun p hp => hlr p (by simp [Expr.letregions, hp]))⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hctx hΘ hlr
    obtain ⟨-, hccv, hccp⟩ := hcc
    obtain ⟨τR, hθ, ht⟩ := lem_located_coherent Dv hccv
    have hs : LTy.Coherent DD Θ ⟨τs'', ls⟩ := LTy.Coherent.of_typeAt hθ ht
    refine ⟨(Dv.val_adeq hΘ rfl).1, Pat.listAdeq_of_mem fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩ (hccp _) hctx hs hΘ fun q hq =>
      hlr q (by simpa [Expr.letregions] using Pat.letregions_sub_list hp hq)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc hctx hΘ hlr
    exact ⟨⟨τ, hτ, hΘ _ _ hτ⟩, ⟨hτ, hΘ _ _ hτ⟩,
      ih hcc (hctx.update_cenv (fun R' τ' h => by cases h; exact hτ) (by simp [LocExpr.ltys])) hΘ
        (by simpa [Expr.letregions] using hlr)⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hctx hΘ hlr
    exact ⟨⟨τR, hR, hΘ _ _ hR⟩, ⟨τR, hR, hΘ _ _ hR⟩,
      ih hcc (hctx.update_cenv (fun _ _ h => by cases h) (by simp [LocExpr.ltys])) hΘ
        (by simpa [Expr.letregions] using hlr)⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hctx hΘ hlr
    have hc := advField_coherent hctx.2.1 hS hty
    obtain ⟨τR, hθ, -⟩ := hctx.2.1 _ hS
    have hl : ∀ L'' : Atom, LocAdeq DD Θ ⟨L'', ρ⟩ := fun _ => ⟨τR, hθ, hΘ _ _ hθ⟩
    exact ⟨hl L, ⟨hl L', hc.adeq hΘ⟩,
      ih hcc (hctx.update_cenv (fun _ _ h => by cases h) (by simpa [LocExpr.ltys] using hc)) hΘ
        (by simpa [Expr.letregions] using hlr)⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hctx hΘ hlr
    have hc : LTy.Coherent DD Θ ⟨τ', ⟨L', ρ⟩⟩ := LTy.Coherent.of_typeAt (τR := τR) hR hτ'
    exact ⟨⟨τR, hR, hΘ _ _ hR⟩, hc.adeq hΘ,
      ih hcc (hctx.update_cenv (fun _ _ h => by cases h) (by simpa [LocExpr.ltys] using hc)) hΘ
        (by simpa [Expr.letregions] using hlr)⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc hctx hΘ hlr
    refine ⟨⟨τR, hR, hΘ _ _ hR⟩, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hm : numFactored τs τ ≤ τs.length := List.length_filter_le _ _
    by_cases hif : i < numFactored τs τ
    · have := ((Dfac ⟨i, hif⟩).val_adeq hΘ rfl).1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
    · have hlt : i - numFactored τs τ < τs.length - numFactored τs τ := by omega
      have := ((Dself ⟨_, hlt⟩).val_adeq hΘ rfl).1
      have e : numFactored τs τ + (i - numFactored τs τ) = i := by omega
      simpa [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ih hcc hctx hΘ hlr
    refine ⟨fun l hl => ?_, fun v hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      by_cases hiv : i < vs.length
      · have := ((Dargs ⟨i, hiv⟩).val_adeq hΘ rfl).2
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
      · have e : i = vs.length := by omega
        subst e
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hout
        rw [hout]; exact ⟨τro, hR, hΘ _ _ hR⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ((Dargs ⟨i, hi⟩).val_adeq hΘ rfl).1
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc hctx hΘ hlr
    have hτ : Declared DD τ := hlr (R, τ) (by simp [Expr.letregions])
    exact ⟨hdom, hτ, ih hcc (hctx.ext (Theta.ext_update hdom τ)) (hΘ.update hτ)
      fun p hp => hlr p (by simp [Expr.letregions, hp])⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hctx hs
      hΘ hlr
    obtain ⟨τR, hθ, -, hts⟩ := hs
    have hbs : ∀ b ∈ bs, b.2.Coherent DD Θ := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨h1, h2⟩ := hbind i hi (hn ▸ hi)
      have := binder_coherent hwf hK hθ hts (hn ▸ hi) h2
      rw [← h1] at this
      exact this
    exact ⟨fun b hb => (hbs b hb).adeq hΘ,
      ih hcc (hctx.extend hbs) hΘ (by simpa [Pat.letregions] using hlr)⟩

/-! ### `Θ_{P;b}` -/

section
variable {P : Program} {b : Boot}

theorem programTheta_of (hcons : ConsistentAnnotations P b) {R : Region} {τ : Ty} (h : BRel P b R τ) :
    programTheta P b R = some τ := by
  have hex : ∃ τ, BRel P b R τ := ⟨τ, h⟩
  simp only [programTheta, dif_pos hex, Option.some.injEq]
  exact hcons R _ _ (Classical.choose_spec hex) h

theorem brel_of_programTheta {R : Region} {τ : Ty} (h : programTheta P b R = some τ) : BRel P b R τ := by
  unfold programTheta at h
  split_ifs at h with hex
  rw [← Option.some.inj h]; exact Classical.choose_spec hex

theorem programTheta_boot (hcons : ConsistentAnnotations P b) : programTheta P b b.R = some b.τ :=
  programTheta_of hcons (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Every value of `Θ_{P;b}` is declared (def:declared-annotations). -/
theorem programTheta_declared (hdecl : DeclaredAnnotations P b) (R : Region) :
    DeclaredAt P.decls (programTheta P b) R := by
  intro τ hτ
  obtain ⟨-, -, h3, h4⟩ := hdecl
  rcases brel_of_programTheta hτ with ⟨fd, hfd, -, rfl⟩ | ⟨fd, hfd, t, ht, -, rfl⟩ | ⟨-, rfl⟩
  · exact (h3 fd hfd).2
  · exact (h3 fd hfd).1 t ht
  · exact h4

theorem programTheta_finite : (programTheta P b).Finite := by
  have hfin : {R | ∃ τ, BRel P b R τ}.Finite := by
    have : {R | ∃ τ, BRel P b R τ} ⊆ {R | R ∈ P.funs.map (·.scheme.res.loc.pos.region) ∨
        R ∈ (P.funs.flatMap (·.scheme.args)).map (·.loc.pos.region) ∨ R = b.R} := by
      rintro R ⟨τ, ⟨fd, hfd, h, -⟩ | ⟨fd, hfd, t, ht, h, -⟩ | ⟨h, -⟩⟩
      · exact Or.inl (List.mem_map.2 ⟨fd, hfd, h⟩)
      · exact Or.inr (Or.inl (List.mem_map.2 ⟨t, List.mem_flatMap.2 ⟨fd, hfd, ht⟩, h⟩))
      · exact Or.inr (Or.inr h)
    refine Set.Finite.subset ?_ this
    exact (((P.funs.map (·.scheme.res.loc.pos.region)).finite_toSet.union
      ((P.funs.flatMap (·.scheme.args)).map (·.loc.pos.region)).finite_toSet).union
      (Set.finite_singleton b.R)) |>.subset fun R h => by
        rcases h with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  refine hfin.subset fun R hR => ?_
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hR
  exact ⟨τ, brel_of_programTheta hτ⟩

end

/-! ### The empty configuration, and one start -/

/-- Store well-formedness of the empty configuration with one region unstarted:
every clause vacuous. -/
theorem StoreWF.empty (R : Region) :
    StoreWF DD Θ ∅ (fun _ => none) (AEnv.insertUnstarted (fun _ => none) R) ∅ ∅ (fun _ => none) [] := by
  have hnoM : ∀ l, ¬ MDef DD Θ (fun _ => none) l := by
    rintro l ⟨c, π₀, π₁, τR, τ₀, c₀, h, -⟩; cases h
  have hnoObs : ∀ ρ E, ¬ AObs DD Θ (AEnv.insertUnstarted (fun _ => none) R) ρ (.loc E) := by
    rintro ρ E ⟨-, ⟨-, h⟩ | ⟨F, L, hF, -, -⟩⟩
    · cases h
    · by_cases hr : ρ.region = R
      · rw [hr] at hF; simp [AEnv.insertUnstarted] at hF
      · simp [AEnv.insertUnstarted, Function.update_of_ne hr] at hF
  exact
  { complete := fun l hl => absurd hl (Set.notMem_empty l)
    constraints := fun l le h => by cases h
    allocation := ⟨fun R' _ Lx π _ => hnoM _, fun ρ _ E hE => absurd hE (hnoObs ρ E)⟩
    nursery := fun l hl => absurd hl (Set.notMem_empty l)
    claimsWalk := fun l hl => absurd hl (Set.notMem_empty l)
    claimsCover := fun ρ ⟨Lx, hd⟩ => absurd hd (hnoM _)
    claimsDisjoint := fun l hl => absurd hl (Set.notMem_empty l)
    chains := ⟨fun _ _ _ h => absurd h (Set.notMem_empty _), fun l hl => absurd hl (Set.notMem_empty l),
      fun ρ E hE => absurd hE (hnoObs ρ E)⟩
    entryMax := fun ρ E hE => absurd hE (hnoObs ρ E)
    nodeOrder := fun l hl => absurd hl (Set.notMem_empty l)
    cursorCut := fun l hl => by rcases hl with h | h <;> exact absurd h (Set.notMem_empty l)
    straddler := fun ρ E hE => absurd hE (hnoObs ρ E)
    memberFront := fun ρ E hE => absurd hE (hnoObs ρ E)
    nurseryCross := fun _ _ _ h => absurd h (Set.notMem_empty _) }

theorem bootA_eq_start (R : Region) (L : Atom) :
    AEnv.start DD Θ (AEnv.insertUnstarted (fun _ => none) R) R L = bootA DD Θ R L := by
  funext R'
  by_cases h : R' = R
  · subst h; simp [AEnv.start, AEnv.insertUnstarted, bootA]
  · simp [AEnv.start, AEnv.insertUnstarted, bootA, Function.update_of_ne h, h]


/-! ### Declarations at `Θ_{P;b}` -/

section
variable {P : Program} {b : Boot}

/-- A scheme's regions are `B(P;b)` regions: its quantified locations are its
arguments' and its result's roots. -/
theorem scheme_regions_brel {fd : FunDecl} (hfd : fd ∈ P.funs) (hshape : fd.scheme.Shaped fd.params.length) :
    ∀ R ∈ locRegions fd.scheme.locs, ∃ τ, BRel P b R τ := by
  obtain ⟨hql, hal, hargs, hres⟩ := hshape
  have harg : ∀ t ∈ fd.scheme.args, ∃ τ, BRel P b t.loc.pos.region τ :=
    fun t ht => ⟨t.ty, Or.inr (Or.inl ⟨fd, hfd, t, ht, rfl, rfl⟩)⟩
  have hresR : ∃ τ, BRel P b fd.scheme.res.loc.pos.region τ :=
    ⟨fd.scheme.res.ty, Or.inl ⟨fd, hfd, rfl, rfl⟩⟩
  intro R hR
  simp only [locRegions, Scheme.locs, List.map_append, List.mem_append, List.mem_map, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with (⟨l, ⟨q, hq, rfl⟩, rfl⟩ | ⟨l, ⟨t, ht, rfl⟩, rfl⟩) | rfl
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    by_cases hin : i < fd.params.length
    · have e := hargs i hin (by omega) hi
      have := harg _ (List.getElem_mem (show i < fd.scheme.args.length by omega))
      rw [e] at this; exact this
    · have hi' : i = fd.params.length := by omega
      subst hi'
      have e := hres hi
      rw [e] at hresR; exact hresR
  · exact harg t ht
  · exact hresR

/-- The scheme regions of the declarations are `B(P;b)` regions. -/
theorem funs_scheme_regions_brel (hok : ∀ fd ∈ P.funs, Nonempty (FunOk P.decls P.funs (programTheta P b) fd)) :
    ∀ R ∈ locRegions (P.funs.flatMap (·.scheme.locs)), ∃ τ, BRel P b R τ := by
  intro R hR
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hR
  obtain ⟨fd, hfd, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨h⟩ := hok fd hfd
  have hshape : fd.scheme.Shaped fd.params.length := by cases h with | tFun _ _ hshape => exact hshape
  exact scheme_regions_brel hfd hshape _ (List.mem_map_of_mem hl)

/-- The coherent triple of T-FunctionDef's body judgment at `Θ_{P;b}`. -/
theorem funs_ctx (hcons : ConsistentAnnotations P b) {fd : FunDecl} (hfd : fd ∈ P.funs)
    (hshape : fd.scheme.Shaped fd.params.length) :
    CoherentCtx P.decls (programTheta P b) (paramEnv fd.params fd.scheme.args)
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} (fun _ => none) := by
  have hsch := scheme_regions_brel (b := b) hfd hshape
  refine ⟨fun x t hx => ?_, fun l hl => ?_, fun l R τ h => by simp at h, fun l le h => by simp at h⟩
  · have ht : t ∈ fd.scheme.args := by
      simp only [paramEnv, Option.map_eq_some_iff] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2
    obtain ⟨q, hq, hql'⟩ := paramEnv_loc hshape x t hx
    have hθ := programTheta_of hcons (Or.inr (Or.inl ⟨fd, hfd, t, ht, rfl, rfl⟩))
    refine ⟨t.ty, hθ, ?_, ?_⟩
    · rw [hql']; exact .nil _
    · rw [hql']; exact .nil _
  · obtain ⟨q, hq, rfl⟩ := hl
    obtain ⟨τ, hτ⟩ := hsch q.2 (by
      simp only [locRegions, Scheme.locs, List.map_append, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨_, ⟨q, List.mem_of_mem_take hq, rfl⟩, rfl⟩))
    exact ⟨τ, programTheta_of hcons hτ, .nil _⟩

/-- A declaration body at `Θ_{P;b}`: its derivation is clause-complete
(lem:clause-complete-declared, with the body's `letregion` annotations declared
by def:declared-annotations) and the body is adequate. -/
theorem funs_body (hcons : ConsistentAnnotations P b) (hdecl : DeclaredAnnotations P b)
    (hwf : WfDecl P.decls) {fd : FunDecl} (hfd : fd ∈ P.funs)
    (h : FunOk P.decls P.funs (programTheta P b) fd) :
    h.BodyCC ∧ Expr.Adeq P.decls (programTheta P b) fd.body := by
  have hdeclAt := programTheta_declared hdecl
  have hlr : ∀ p ∈ fd.body.letregions, Declared P.decls p.2 :=
    fun p hp => hdecl.1 p (List.mem_append_right _ (List.mem_flatMap.2 ⟨fd, hfd, hp⟩))
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    have hcc : D.ClauseComplete := lem_clause_complete_declared hwf D (fun R _ => hdeclAt R) hlr
    exact ⟨hcc, D.adeq hwf hcc (funs_ctx hcons hfd hshape) hdeclAt hlr⟩

end

/-! ### lem:initial-cfgwf -/

/-- lem:initial-cfgwf at its own witnesses: `Σ = U = ∅`, `C` the bootstrap
`start` entry, `A = bootA`, `N` the bootstrap root family, and T-Program's
main-expression derivation. `lem_initial_cfgwf` packs them into `CfgWF`. -/
theorem lem_initial_cfgwf_at {P : Program} {b : Boot} (hcons : ConsistentAnnotations P b)
    (hdecl : DeclaredAnnotations P b) (hsb : SinglyBound P.main P.funs b.L b.R)
    {A' : AEnv} {N' U' : LocSet} {τ : Ty} {lres : Loc}
    (Dp : ProgType (programTheta P b) P b.R b.L A' N' U' ⟨τ, lres⟩)
    {c₀ : Cursor} (hc₀ : IsZeroCursor P.decls b.τ c₀) :
    WfDecl P.decls ∧ (∀ fd ∈ P.funs, Nonempty (FunOk P.decls P.funs (programTheta P b) fd)) ∧
    ∃ (_D : HasType P.decls P.funs (programTheta P b)
        ⟨fun _ => none, ∅, Function.update (fun _ => none) (Loc.root b.L b.R) (some (.start b.R b.τ)),
        bootA P.decls (programTheta P b) b.R b.L, rootFamily P.decls (programTheta P b) b.L b.R, ∅,
        A', N', U', P.main, ⟨τ, lres⟩⟩),
      DischargedOutright (⟨fun _ => none, ∅, Function.update (fun _ => none) (Loc.root b.L b.R) (some (.start b.R b.τ)),
        bootA P.decls (programTheta P b) b.R b.L, rootFamily P.decls (programTheta P b) b.L b.R, ∅,
        A', N', U', P.main, ⟨τ, lres⟩⟩ : Judg) ∧
      SinglyBound P.main P.funs b.L b.R ∧
      Grounded P.funs (fun _ => none) ∅ (Function.update (fun _ => none) (Loc.root b.L b.R) (some (.start b.R b.τ)))
        (bootA P.decls (programTheta P b) b.R b.L) (rootFamily P.decls (programTheta P b) b.L b.R) ∅ (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) P.main ∧
      WfInv P.decls P.funs (programTheta P b) b (fun _ => none) ∅
        (Function.update (fun _ => none) (Loc.root b.L b.R) (some (.start b.R b.τ)))
        (bootA P.decls (programTheta P b) b.R b.L) (rootFamily P.decls (programTheta P b) b.L b.R) ∅ (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) [] P.main ∧
      Sorts P.decls (programTheta P b) ∅ (Function.update (fun _ => none) (Loc.root b.L b.R) (some (.start b.R b.τ)))
        (bootA P.decls (programTheta P b) b.R b.L) (rootFamily P.decls (programTheta P b) b.L b.R) ∅ (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) ∧
      ((Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) (Loc.root b.L b.R)).isSome ∧
      WriteLog (AllocPos P.decls (programTheta P b) (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀))) [] := by
  have hΘb := programTheta_boot hcons
  have hdeclAt := programTheta_declared hdecl
  have hW : ∀ W, WriteLog W ([] : Store) := fun W => ⟨fun e h => by simp at h, List.nodup_nil⟩
  cases Dp with
  | tProg τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
  obtain rfl : τR = b.τ := by rw [hΘb] at hR; exact (Option.some.inj hR).symm
  -- clause-completeness, derived (lem:clause-complete-declared): `Θ_{P;b}` is
  -- declared everywhere and the main expression's `letregion` annotations are declared
  have hlr : ∀ p ∈ P.main.letregions, Declared P.decls p.2 :=
    fun p hp => hdecl.1 p (List.mem_append_left _ hp)
  have hcc : D.ClauseComplete := lem_clause_complete_declared hwf D (fun R _ => hdeclAt R) hlr
  have hok : ∀ fd ∈ P.funs, Nonempty (FunOk P.decls P.funs (programTheta P b) fd) := by
    intro fd hfd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
    exact ⟨hfuns ⟨i, hi⟩⟩
  have hbody : ∀ fd ∈ P.funs, Expr.Adeq P.decls (programTheta P b) fd.body := fun fd hfd =>
    (funs_body hcons hdecl hwf hfd (Classical.choice (hok fd hfd))).2
  set M₀ : MEnv := Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀) with hM₀
  -- store and allocation well-formedness: one start from the empty configuration
  have hsw := StoreWF.start (StoreWF.empty (DD := P.decls) (Θ := programTheta P b) b.R) (hW _)
    (by simp [AEnv.insertUnstarted]) hΘb hc₀ (Lf := b.L)
    (by rintro ⟨l, h, -⟩; cases h) (by rintro ⟨l, h, -⟩; exact h) (by rintro ⟨l, le, h, -⟩; cases h)
    (by rintro ⟨R, F, π, h, -⟩; by_cases hr : R = b.R
        · subst hr; simp [AEnv.insertUnstarted] at h
        · simp [AEnv.insertUnstarted, Function.update_of_ne hr] at h)
    (by rintro ⟨l, h, -⟩; exact h) (by rintro ⟨l, h, -⟩; exact h)
  rw [bootA_eq_start, Set.empty_union] at hsw
  -- the location map's sort
  have hMwf : MEnv.WF P.decls (programTheta P b) M₀ := by
    refine ⟨?_, fun l c h => ?_, fun l₁ l₂ h₁ h₂ _ => ?_⟩
    · exact (Set.finite_singleton (Loc.root b.L b.R)).subset fun l hl => by
        by_contra hne; simp [hM₀, Function.update_of_ne hne] at hl
    · by_cases hk : l = Loc.root b.L b.R
      · subst hk; simp only [hM₀, Function.update_self, Option.some.injEq] at h; subst h
        exact ⟨b.τ, b.τ, hΘb, .nil _, hc₀.isCursor⟩
      · simp [hM₀, Function.update_of_ne hk] at h
    · have e : ∀ l, (M₀ l).isSome → l = Loc.root b.L b.R := fun l hl => by
        by_contra hne; simp [hM₀, Function.update_of_ne hne] at hl
      rw [e l₁ h₁, e l₂ h₂]
  have hMkey : (M₀ (Loc.root b.L b.R)).isSome := by simp [hM₀]
  have hMatom : b.L ∈ M₀.atoms := ⟨_, hMkey, rfl⟩
  have hMreg : b.R ∈ MEnv.regions M₀ := ⟨_, hMkey, rfl⟩
  -- the coherent triple at the main expression
  have hctx : CoherentCtx P.decls (programTheta P b) (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root b.L b.R) (some (.start b.R b.τ))) := by
    refine ⟨fun x t h => by simp at h, fun l hl => absurd hl (Set.notMem_empty l), fun l R τ' h => ?_,
      fun l le h t ht => ?_⟩
    · by_cases hk : l = Loc.root b.L b.R
      · subst hk; simp only [Function.update_self, Option.some.injEq, LocExpr.start.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact hΘb
      · simp [Function.update_of_ne hk] at h
    · by_cases hk : l = Loc.root b.L b.R
      · subst hk; simp only [Function.update_self, Option.some.injEq] at h; subst h
        simp [LocExpr.ltys] at ht
      · simp [Function.update_of_ne hk] at h
  have hmain : Expr.Adeq P.decls (programTheta P b) P.main := D.adeq hwf hcc hctx hdeclAt hlr
  -- coverage
  have hkeyR : ∀ R ∈ AEnv.regions (bootA P.decls (programTheta P b) b.R b.L), R = b.R := by
    intro R hR; by_contra hne; simp [AEnv.regions, bootA, hne] at hR
  have hcov : ∀ R ∈ (invScope b (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root b.L b.R) (some (.start b.R b.τ)))
      (bootA P.decls (programTheta P b) b.R b.L) (rootFamily P.decls (programTheta P b) b.L b.R) ∅ M₀ []
      P.main).compRegions P.funs, ∃ τ', BRel P b R τ' := by
    have hbR : ∃ τ', BRel P b b.R τ' := ⟨b.τ, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    rintro R (⟨Γ, hΓ, x, t, hx, -⟩ | ⟨X, hX, l, hl, rfl⟩ | ⟨C', hC', l, le, hle, hR⟩ |
      ⟨A₀, hA₀, hR⟩ | ⟨t, ht, -⟩ | ⟨S', hS', hR⟩ | ⟨M', hM', l, hl, rfl⟩ | hR)
    · simp only [invScope, List.mem_singleton] at hΓ; subst hΓ; cases hx
    · simp only [invScope, List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact absurd hl (Set.notMem_empty l)
      · rw [hl.2.1]; exact hbR
      · exact absurd hl (Set.notMem_empty l)
    · simp only [invScope, List.mem_singleton] at hC'; subst hC'
      by_cases hk : l = Loc.root b.L b.R
      · subst hk; simp only [Function.update_self, Option.some.injEq] at hle; subst hle
        rcases hR with rfl | h | h
        · exact hbR
        · simp [LocExpr.locs, locRegions] at h
        · simp only [LocExpr.bareRegions, List.mem_singleton] at h; subst h; exact hbR
      · simp [Function.update_of_ne hk] at hle
    · simp only [invScope, List.mem_singleton] at hA₀; subst hA₀
      rw [hkeyR R hR]; exact hbR
    · simp [invScope] at ht
    · simp only [invScope, List.mem_singleton] at hS'; subst hS'; simp [Store.regions] at hR
    · simp only [invScope, List.mem_singleton] at hM'; subst hM'
      have : l = Loc.root b.L b.R := by by_contra hne; simp [hM₀, Function.update_of_ne hne] at hl
      subst this; exact hbR
    · exact funs_scheme_regions_brel hok R hR
  refine ⟨hwf, hok, D, ⟨hdisch, hroot⟩, hsb, ?grounded,
    ⟨hW _, hwf, hsw, ?adequate⟩, ?sorts, hMkey, hW _⟩
  case grounded =>
    refine ⟨fun a ha => Or.inl (Or.inl ?_), fun R hR => Or.inl (Or.inl ?_)⟩
    · suffices a = b.L by rw [this]; exact hMatom
      rcases ha with (((((⟨x, t, h, -⟩ | ⟨l, hl, -⟩) | ⟨l, le, hle, h⟩) | ⟨R, F, π, hF, hπ⟩) | ⟨l, hl, rfl⟩) |
        ⟨l, hl, -⟩)
      · simp at h
      · exact absurd hl (Set.notMem_empty l)
      · by_cases hk : l = Loc.root b.L b.R
        · subst hk; simp only [Function.update_self, Option.some.injEq] at hle; subst hle
          rcases h with h | h
          · exact h.symm
          · simp [LocExpr.locs, locAtoms] at h
        · simp [Function.update_of_ne hk] at hle
      · by_cases hr : R = b.R
        · subst hr; simp only [bootA, if_true, Option.some.injEq, AState.started.injEq] at hF; subst hF
          simp only [constFam] at hπ; split_ifs at hπ; exact (Option.some.inj hπ).symm
        · simp [bootA, hr] at hF
      · exact hl.1
      · exact absurd hl (Set.notMem_empty l)
    · suffices R = b.R by rw [this]; exact hMreg
      rcases hR with (((((⟨x, t, h, -⟩ | ⟨l, hl, -⟩) | ⟨l, le, hle, h⟩) | h) | ⟨l, hl, rfl⟩) | ⟨l, hl, -⟩)
      · simp at h
      · exact absurd hl (Set.notMem_empty l)
      · by_cases hk : l = Loc.root b.L b.R
        · subst hk; simp only [Function.update_self, Option.some.injEq] at hle; subst hle
          rcases h with h | h | h
          · exact h.symm
          · simp [LocExpr.locs, locRegions] at h
          · simpa [LocExpr.bareRegions] using h
        · simp [Function.update_of_ne hk] at hle
      · exact hkeyR R h
      · exact hl.2.1
      · exact absurd hl (Set.notMem_empty l)
  case adequate =>
    refine ⟨fun R hR => ?_, fun bt hbt => ?_, ⟨fun e he => ?_, hbody⟩, fun Rτ hRτ => ?_, fun fd hfd => ?_,
      fun bt hbt => ?_, fun t ht => ?_, fun R hR => ?_, fun bt hbt => ?_⟩
    · obtain ⟨τ', h⟩ := hcov R hR; rw [programTheta_of hcons h]; rfl
    · simp only [invScope, Option.mem_def, Option.some.injEq] at hbt; subst hbt; rw [hΘb]; rfl
    · simp only [invScope, List.mem_singleton] at he; subst he; exact hmain
    · obtain ⟨C', hC', l, hl⟩ := hRτ
      simp only [invScope, List.mem_singleton] at hC'; subst hC'
      by_cases hk : l = Loc.root b.L b.R
      · subst hk; simp only [Function.update_self, Option.some.injEq, LocExpr.start.injEq] at hl
        obtain ⟨h1, h2⟩ := hl; rw [← h1, ← h2]; exact hΘb
      · simp [Function.update_of_ne hk] at hl
    · exact ⟨fun t ht => programTheta_of hcons (Or.inr (Or.inl ⟨fd, hfd, t, ht, rfl, rfl⟩)),
        programTheta_of hcons (Or.inl ⟨fd, hfd, rfl, rfl⟩)⟩
    · simp only [invScope, Option.mem_def, Option.some.injEq] at hbt; subst hbt; exact hΘb
    · rcases ht with ⟨Γ, hΓ, x, h⟩ | ⟨C', hC', l, le, hle, h⟩ | h
      · simp only [invScope, List.mem_singleton] at hΓ; subst hΓ; simp at h
      · simp only [invScope, List.mem_singleton] at hC'; subst hC'
        by_cases hk : l = Loc.root b.L b.R
        · subst hk; simp only [Function.update_self, Option.some.injEq] at hle; subst hle
          simp [LocExpr.ltys] at h
        · simp [Function.update_of_ne hk] at hle
      · simp [invScope] at h
    · obtain ⟨τ', h⟩ := hcov R hR
      exact ⟨τ', programTheta_of hcons h, hdeclAt R τ' (programTheta_of hcons h)⟩
    · simp only [invScope, Option.mem_def, Option.some.injEq] at hbt; subst hbt
      exact ⟨b.τ, hΘb, hdeclAt b.R b.τ hΘb⟩
  case sorts =>
    have hP : {π | RegPath P.decls (programTheta P b) b.R π}.Finite :=
      (pathOf_finite hwf b.τ).subset fun π ⟨τ', h1, h2⟩ => by rw [hΘb] at h1; cases h1; exact h2
    have hAwf : AEnv.WF P.decls (programTheta P b) (bootA P.decls (programTheta P b) b.R b.L) := by
      rw [← bootA_eq_start]
      refine AEnv.WF.start (fun R F h => ?_) hΘb b.L
      by_cases hr : R = b.R
      · subst hr; simp [AEnv.insertUnstarted] at h
      · simp [AEnv.insertUnstarted, Function.update_of_ne hr] at h
    refine ⟨programTheta_finite, hMwf, Set.finite_empty, ?_, ?_, fiber_finite b.L b.R hP, Set.finite_empty, hAwf⟩
    · exact (Set.finite_singleton (Loc.root b.L b.R)).subset fun l hl => by
        by_contra hne; simp [Function.update_of_ne hne] at hl
    · exact (Set.finite_singleton b.R).subset fun R hR => by
        by_contra hne; simp [bootA, hne] at hR


/-- lem:initial-cfgwf (Initial configuration well-formedness). For `P` with
consistent and declared annotations at `b`, binder discipline against the
bootstrap location, and a T-Program derivation read at `Θ_{P;b}` with
bootstrap region `b.R` and atom `b.L`, main-expression premise at `τ@lres`:
with `c₀ = zeroCursor(τ_b)`, `M₀ = {L^R ↦ c₀}` and `S₀ = ε`,
`⊢ ⟨Θ_{P;b}; S₀; M₀; e₀⟩ : τ`, and `S₀` is a write log at `AllocPos(M₀)`. -/
theorem lem_initial_cfgwf {P : Program} {b : Boot} (hcons : ConsistentAnnotations P b)
    (hdecl : DeclaredAnnotations P b) (hsb : SinglyBound P.main P.funs b.L b.R)
    {A' : AEnv} {N' U' : LocSet} {τ : Ty} {lres : Loc}
    (Dp : ProgType (programTheta P b) P b.R b.L A' N' U' ⟨τ, lres⟩)
    {c₀ : Cursor} (hc₀ : IsZeroCursor P.decls b.τ c₀) :
    CfgWF P.decls P.funs (programTheta P b) b [] (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀))
        P.main τ ∧
      WriteLog (AllocPos P.decls (programTheta P b) (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)))
        [] := by
  obtain ⟨hwf, hok, D, h1, h2, h3, h4, h5, h6, h7⟩ := lem_initial_cfgwf_at hcons hdecl hsb Dp hc₀
  exact ⟨⟨hwf, hok, ∅, _, _, _, ∅, A', N', U', lres, D, h1, h2, h3, h4, h5, h6⟩, h7⟩

/-- thm:type-safety (Type safety). Under lem:initial-cfgwf's hypotheses, with
`c₀ = zeroCursor(τ_b)`, `M₀ = {L^R ↦ c₀}` and `S₀ = ε`: every configuration
reached from `⟨S₀;M₀;e₀⟩` at `Θ_{P;b}` has `Θ_{P;b} ⊑ Θ_k`, is well typed at
`Θ_k` at the same `τ`, and is a value or steps, with `Θ_k ⊑ Θ_{k+1}`. -/
theorem thm_type_safety {P : Program} {b : Boot} (hcons : ConsistentAnnotations P b)
    (hdecl : DeclaredAnnotations P b) (hsb : SinglyBound P.main P.funs b.L b.R)
    {A' : AEnv} {N' U' : LocSet} {τ : Ty} {lres : Loc}
    (Dp : ProgType (programTheta P b) P b.R b.L A' N' U' ⟨τ, lres⟩)
    {c₀ : Cursor} (hc₀ : IsZeroCursor P.decls b.τ c₀)
    {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr}
    (hs : MultiStep P.decls P.funs (programTheta P b) []
      (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) P.main Θk Sk Mk ek) :
    Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧
      (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
        Theta.Ext Θk Θk₁ ∧ Nonempty (Step P.decls P.funs Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁)) :=
  lem_type_safety_general b (lem_initial_cfgwf hcons hdecl hsb Dp hc₀).1 hs

/-- thm:type-safety at an admitted program (`Admitted`, the source-admission
predicate of the region-allocation extension): its four conjuncts are exactly
`thm_type_safety`'s hypotheses on `P` and `b`, and the zero cursor `c₀` of `τ_b`
is the only other datum (`⊢data` supplies one, `zeroCursor_exists`). With
`M₀ = {L^R ↦ c₀}` and `S₀ = ε`, at the datatype `τ` of T-Program's
main-expression premise, the initial configuration is well formed and every
configuration reached from it extends `Θ_{P;b}`, is well typed at `τ`, and is a
value or steps. -/
theorem type_safety_of_admitted {P : Program} {b : Boot} (h : Admitted P b)
    {c₀ : Cursor} (hc₀ : IsZeroCursor P.decls b.τ c₀) :
    ∃ τ : Ty,
      CfgWF P.decls P.funs (programTheta P b) b [] (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀))
        P.main τ ∧
      ∀ {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr},
        MultiStep P.decls P.funs (programTheta P b) []
          (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) P.main Θk Sk Mk ek →
        Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧
          (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
            Theta.Ext Θk Θk₁ ∧ Nonempty (Step P.decls P.funs Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁)) := by
  obtain ⟨hcons, hdecl, hsb, A', N', U', ⟨τ, lres⟩, ⟨Dp⟩⟩ := h
  exact ⟨τ, (lem_initial_cfgwf hcons hdecl hsb Dp hc₀).1,
    fun hs => thm_type_safety hcons hdecl hsb Dp hc₀ hs⟩

end SoCal
