/-
lem:strengthen-region, strengthening for the region-allocation judgment: the
converse of fresh-region weakening.

For a set `Q` of regions that the subject does not mention (free or bound)
and at which `Σ` has no member, a derivation at `Θ₁` gives one at any `Θ₂`
agreeing with `Θ₁` off `Q` (so the keys of `Q` may be dropped from `Θ`), with
the keys of `Q` removed from the input allocation environment and the members
at `Q` removed from the input consumable set; the outputs are restricted the
same way, and `N`, `N'` are unchanged.

This lemma belongs to the safety development of the region-allocation calculus:
`lem_preservation_lr` uses `strengthen_aux` to remove the `letregion`'s bound
region `R` from the region typing environment of the reduct's derivation (in both
of its cases: `R` renamed to the fresh `R_f`, and `R` absent from the body). Admission compatibility does not use it: its translation
(`Region/Translate.lean`) performs the same strengthening inside its own
induction on the fixed-environment derivation.

`strengthen_dec` (expression judgment) and `strengthen_dec_pat` (clause
judgment) are the document's statement: `Q` has decidable membership (it may be
infinite) and the restricted environments are computed by the membership test.
`strengthen` and `strengthen_pat` are the same statements for an arbitrary `Q`,
the restriction of `A` chosen classically. Both judgments come from one mutual
induction (`strengthen_both`), whose minor premises `HasType.rec` and
`PatType.rec` share. lem:preservation-lr applies the lemma at one-region sets
`{R}`, through `strengthen_aux` with the masks at `{R}`; `strengthen_singleton`
is that instance stated through `strengthen_dec`.
-/
import SoCal.Region.Translate

namespace SoCal.RegionAlloc

open SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- What strengthening gives at an expression judgment `J` derived at `Θ₁`:
for every `Θ₂` agreeing with `Θ₁` off `Q`, a `Q` the subject does not mention
and at which `Σ` has no member, and masks of the inputs `A`, `U` and outputs
`A'`, `U'` off `Q`, a derivation at `Θ₂` with the masked environments. -/
def StrengthenE (DD : Decls) (FD : List FunDecl) (Θ₁ : Theta) (J : Judg) : Prop :=
  ∀ (Θ₂ : Theta) (Q : Set Region) (Am : AEnv) (Um : LocSet) (A'm : AEnv) (U'm : LocSet),
    (∀ R ∉ Q, Θ₂ R = Θ₁ R) → (∀ R ∈ Q, R ∉ J.e.regions) → (∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R) →
    MaskA (· ∈ Q) J.A Am → MaskU (· ∈ Q) J.U Um → MaskA (· ∈ Q) J.A' A'm → MaskU (· ∈ Q) J.U' U'm →
    Nonempty (HasType DD FD Θ₂ ⟨J.Γ, J.Sg, J.C, Am, J.N, Um, A'm, J.N', U'm, J.e, J.t⟩)

/-- The same at a clause judgment (T-Pattern), "occurs in the subject" read as
"occurs in the clause" (`patRegions`). -/
def StrengthenP (DD : Decls) (FD : List FunDecl) (Θ₁ : Theta) (J : PJudg) : Prop :=
  ∀ (Θ₂ : Theta) (Q : Set Region) (Am : AEnv) (Um : LocSet) (A'm : AEnv) (U'm : LocSet),
    (∀ R ∉ Q, Θ₂ R = Θ₁ R) → (∀ R ∈ Q, R ∉ patRegions J.pat) →
    (∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R) →
    MaskA (· ∈ Q) J.A Am → MaskU (· ∈ Q) J.U Um → MaskA (· ∈ Q) J.A' A'm → MaskU (· ∈ Q) J.U' U'm →
    Nonempty (PatType DD FD Θ₂ ⟨J.scrut, J.Γ, J.Sg, J.C, Am, J.N, Um, A'm, J.N', U'm, J.pat, J.t⟩)

set_option maxHeartbeats 1000000 in
/-- `strengthen`, both judgments, by one mutual induction: the twelve minor
premises below are shared by `HasType.rec` (the expression form, `.1`) and
`PatType.rec` (the clause form, `.2`). -/
theorem strengthen_both :
    (∀ (Θ₁ : Theta) (J : Judg), HasType DD FD Θ₁ J → StrengthenE DD FD Θ₁ J) ∧
    (∀ (Θ₁ : Theta) (J : PJudg), PatType DD FD Θ₁ J → StrengthenP DD FD Θ₁ J) := by
  refine ⟨@HasType.rec DD FD (fun Θ₁ J _ => StrengthenE DD FD Θ₁ J) (fun Θ₁ J _ => StrengthenP DD FD Θ₁ J)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat,
    @PatType.rec DD FD (fun Θ₁ J _ => StrengthenE DD FD Θ₁ J) (fun Θ₁ J _ => StrengthenP DD FD Θ₁ J)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat⟩
  case tVar =>
    intro Θ₁ Γ Sg C A N U x τ τR l hΓ hS hR hτ Θ₂ Q Am Um A'm U'm hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    obtain rfl := hA'm.unique hAm
    obtain rfl := hU'm.unique hUm
    exact ⟨HasType.tVar Γ Sg C A'm N U'm x τ τR l hΓ hS
      ((hΘ _ fun hq => hQs _ hq l hS rfl).trans hR) hτ⟩
  case tLoc =>
    intro Θ₁ Γ Sg C A N U τ τR l hS hR hτ Θ₂ Q Am Um A'm U'm hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    obtain rfl := hA'm.unique hAm
    obtain rfl := hU'm.unique hUm
    exact ⟨HasType.tLoc Γ Sg C A'm N U'm τ τR l hS
      ((hΘ _ fun hq => hQs _ hq l hS rfl).trans hR) hτ⟩
  case tLet =>
    intro Θ₁ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ Θ₂ Q Am Um A'm U'm
      hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    obtain ⟨D₁'⟩ := ih₁ Θ₂ Q Am Um (maskA (· ∈ Q) A') (maskU (· ∈ Q) U') hΘ
      (fun R hq h => hQe R hq (regions_letE₁ h)) hQs hAm hUm (maskA_spec _ _) (maskU_spec _ _)
    have hlE : l.pos.region ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      regions_of_loc (by simp [Expr.locs])
    obtain ⟨D₂'⟩ := ih₂ Θ₂ Q (maskA (· ∈ Q) A') (maskU (· ∈ Q) U') A'm U'm hΘ
      (fun R hq h => hQe R hq (regions_letE₂ h))
      (fun R hq m hm => by
        rcases hm with hm | hm
        · exact hQs R hq m hm
        · rw [Set.mem_singleton_iff] at hm; subst hm
          exact fun he => hQe R hq (he ▸ hlE))
      (maskA_spec _ _) (maskU_spec _ _) hA'm hU'm
    exact ⟨HasType.tLet Γ Sg C Am N Um _ N' _ A'm N'' U'm x τ₁ l e₁ e₂ t₂ D₁' D₂'⟩
  case tCase =>
    intro Θ₁ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp Θ₂ Q Am Um A'm U'm
      hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    obtain ⟨Dv'⟩ := ihv Θ₂ Q Am Um Am Um hΘ
      (fun R hq h => by
        obtain ⟨m, hm, rfl⟩ := val_regions h
        exact hQe _ hq (regions_of_loc (by simp [Expr.locs, hm])))
      hQs hAm hUm hAm hUm
    have hcl : ∀ i : Fin pats.length, Nonempty (PatType DD FD Θ₂
        ⟨⟨τs'', ls⟩, Γ, Sg, C, Am, N, Um, A'm, N', U'm, pats[i], t⟩) := fun i =>
      ihp i Θ₂ Q Am Um A'm U'm hΘ (fun R hq h => hQe R hq (regions_case (List.getElem_mem _) h))
        hQs hAm hUm hA'm hU'm
    exact ⟨HasType.tCase Γ Sg C Am N Um A'm N' U'm v τs'' ls pats t Dv' hd hc
      (fun i => Classical.choice (hcl i))⟩
  case tStart =>
    intro Θ₁ Γ Sg C A N U A'' N'' U' L R₀ τ e t hA hτ hfresh hN'' hres D ih Θ₂ Q Am Um A'm U'm
      hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    have hR₀e : R₀ ∈ (Expr.letloc (Loc.root L R₀) (.start R₀ τ) e).regions :=
      regions_of_loc (l := Loc.root L R₀) (by simp [Expr.locs])
    have hR₀Q : R₀ ∉ Q := fun hq => hQe R₀ hq hR₀e
    have hθ : Θ₂ R₀ = Θ₁ R₀ := hΘ R₀ hR₀Q
    have hAR : Am R₀ = A R₀ := (hAm R₀).2 hR₀Q
    obtain ⟨Db⟩ := ih Θ₂ Q (Function.update Am R₀ (some (.started (constFam DD Θ₁ R₀ L)))) Um A'm U'm
      hΘ (fun R hq h => hQe R hq (regions_letloc h)) hQs (hAm.update hR₀Q _) hUm hA'm hU'm
    have hfam : rootFamily DD Θ₁ L R₀ = rootFamily DD Θ₂ L R₀ := rootFamily_eq_of_theta hθ.symm L
    rw [hfam, constFam_congr hθ.symm] at Db
    exact ⟨HasType.tStart Γ Sg C Am N Um A'm N'' U'm L R₀ τ e t
      ((aobs_congr hθ.symm hAR.symm _).1 hA) (hθ.trans hτ) (atomFresh_mask hAm hUm hfresh) hN'' hres
      Db⟩
  case tAdvTags =>
    intro Θ₁ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih Θ₂ Q Am Um A'm U'm hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    have hρe : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hρQ : ρ.region ∉ Q := fun hq => hQe _ hq hρe
    have hθ : Θ₂ ρ.region = Θ₁ ρ.region := hΘ _ hρQ
    have hAρ : Am ρ.region = A ρ.region := (hAm ρ.region).2 hρQ
    obtain ⟨Db⟩ := ih Θ₂ Q
      (Function.update Am ρ.region (some (.started (famDescUpdate DD Θ₁ F ρ.region ρ.path L)))) Um
      A'm U'm hΘ (fun R hq h => hQe R hq (regions_letloc h)) hQs (hAm.update hρQ _) hUm hA'm hU'm
    have hid : InDesc DD Θ₁ ρ.region = InDesc DD Θ₂ ρ.region :=
      funext fun π => funext fun π' => propext (inDesc_congr hθ.symm π π')
    rw [famDescUpdate_congr hθ.symm, hid] at Db
    exact ⟨HasType.tAdvTags Γ Sg C Am N Um A'm N'' U'm L L' L₀ ρ K τR τp τs F e t
      ((aobs_congr hθ.symm hAρ.symm _).1 hA) hN (hθ.trans hR) hτp hK hself hroot hchain hothers
      (atomFresh_mask hAm hUm hfresh) hN'' hres (hAρ.trans hF) Db⟩
  case tAdvField =>
    intro Θ₁ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih Θ₂ Q Am Um A'm U'm hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    have hρe : ρ.region ∈
        (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hρQ : ρ.region ∉ Q := fun hq => hQe _ hq hρe
    have hθ : Θ₂ ρ.region = Θ₁ ρ.region := hΘ _ hρQ
    have hAρ : Am ρ.region = A ρ.region := (hAm ρ.region).2 hρQ
    obtain ⟨Db⟩ := ih Θ₂ Q (Function.update Am ρ.region (some (.started (famUpdate F ρ.path L)))) Um
      A'm U'm hΘ (fun R hq h => hQe R hq (regions_letloc h)) hQs (hAm.update hρQ _) hUm hA'm hU'm
    exact ⟨HasType.tAdvField Γ Sg C Am N Um A'm N'' U'm L L' L₀ ρ K j τ' F e t
      ((aobs_congr hθ.symm hAρ.symm _).1 hA) hN hS ((hUm _).2 ⟨hU, hρQ⟩) hty hchain
      (atomFresh_mask hAm hUm hfresh) hN'' hres (hAρ.trans hF) Db⟩
  case tAfter =>
    intro Θ₁ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih Θ₂ Q Am Um A'm U'm hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    have hρe : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hρQ : ρ.region ∉ Q := fun hq => hQe _ hq hρe
    have hθ : Θ₂ ρ.region = Θ₁ ρ.region := hΘ _ hρQ
    have hAρ : Am ρ.region = A ρ.region := (hAm ρ.region).2 hρQ
    obtain ⟨Db⟩ := ih Θ₂ Q
      (Function.update Am ρ.region (some (.started (famDescUpdate DD Θ₁ F ρ.region ρ.path L)))) Um
      A'm U'm hΘ (fun R hq h => hQe R hq (regions_letloc h)) hQs (hAm.update hρQ _) hUm hA'm hU'm
    have hid : InDesc DD Θ₁ ρ.region = InDesc DD Θ₂ ρ.region :=
      funext fun π => funext fun π' => propext (inDesc_congr hθ.symm π π')
    rw [famDescUpdate_congr hθ.symm, hid] at Db
    exact ⟨HasType.tAfter Γ Sg C Am N Um A'm N'' U'm L L' ρ τR τ' F e t
      ((aobs_congr hθ.symm hAρ.symm _).1 hA) hS (hθ.trans hR) hτ' ((hUm _).2 ⟨hU, hρQ⟩) hN hnonroot
      hbelow (atomFresh_mask hAm hUm hfresh) hN'' hres (hAρ.trans hF) Db⟩
  case tData =>
    intro Θ₁ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs Θ₂ Q Am Um A'm U'm hΘ hQe hQs hAm
      hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    have hρe : ρ.region ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hρQ : ρ.region ∉ Q := fun hq => hQe _ hq hρe
    have hθ : Θ₂ ρ.region = Θ₁ ρ.region := hΘ _ hρQ
    have hAρ : Am ρ.region = A ρ.region := (hAm ρ.region).2 hρQ
    have hvq : ∀ (i : ℕ), ∀ R ∈ Q, R ∉ (Expr.val (vs.getD i (.var ⟨0⟩))).regions := fun i R hq h => by
      obtain ⟨m, hm, rfl⟩ := val_regions h
      exact hQe _ hq (regions_of_loc (by
        simp only [Expr.locs, List.mem_cons]; exact Or.inr (val_getD_locs hm)))
    have Dfac' : ∀ j : Fin (numFactored τs τ), Nonempty (HasType DD FD Θ₂
        ⟨Γ, Sg, C, Am, N, Um, Am, N, Um, .val (vs.getD j (.var ⟨0⟩)),
          ⟨τs.getD j τ, ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩⟩⟩) := fun j =>
      ihf j Θ₂ Q Am Um Am Um hΘ (hvq j) hQs hAm hUm hAm hUm
    have Dself' : ∀ t : Fin (τs.length - numFactored τs τ), Nonempty (HasType DD FD Θ₂
        ⟨Γ, Sg, C, Am, N, Um, Am, N, Um, .val (vs.getD (numFactored τs τ + t) (.var ⟨0⟩)),
          ⟨τ, ⟨ls' t, ρ⟩⟩⟩) := fun t =>
      ihs t Θ₂ Q Am Um Am Um hΘ (hvq _) hQs hAm hUm hAm hUm
    have hA' := (hAm.update hρQ (some (.started (famDescUpdate DD Θ₁ F ρ.region ρ.path L)))).unique
      hA'm
    rw [famDescUpdate_congr hθ.symm] at hA'
    subst hA'
    obtain rfl := hUm.diff_union _ _ (l₀ := ⟨L, ρ⟩) hρQ hU'm
    have hAentry' : (τs.length - numFactored τs τ > 0 →
          AObs DD Θ₂ Am ρ (.loc ⟨ls' (τs.length - numFactored τs τ - 1), ρ⟩)) ∧
        (τs.length - numFactored τs τ = 0 →
          AObs DD Θ₂ Am ρ (.loc ⟨ls (numFactored τs τ), ρ⟩) ∧
            (⟨ls (numFactored τs τ), ρ⟩ : Loc) ∈ N) :=
      ⟨fun h => (aobs_congr hθ.symm hAρ.symm _).1 (hAentry.1 h),
        fun h => ⟨(aobs_congr hθ.symm hAρ.symm _).1 (hAentry.2 h).1, (hAentry.2 h).2⟩⟩
    exact ⟨HasType.tData Γ Sg C Am N Um K L ρ vs τ τR τs ls ls' F hK (hθ.trans hR) hτ hn hl₀ hfac
      htags hafter hN hlink hNchain hbelow hAentry'
      (fun j h1 h2 => (hUm _).2 ⟨hUfac j h1 h2, hρQ⟩) (fun t h => (hUm _).2 ⟨hUself t h, hρQ⟩)
      (hAρ.trans hF) (fun j => Classical.choice (Dfac' j)) (fun t => Classical.choice (Dself' t))⟩
  case tApp =>
    intro Θ₁ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih Θ₂ Q Am Um A'm U'm hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    have hlout : lout ∈ (Expr.app f locs vs).locs := by
      simp only [Expr.locs, List.mem_append]; exact Or.inl (List.mem_of_getElem? hout)
    have hQ : lout.pos.region ∉ Q := fun hq => hQe _ hq (regions_of_loc hlout)
    have hθ : Θ₂ lout.pos.region = Θ₁ lout.pos.region := hΘ _ hQ
    have hAl : Am lout.pos.region = A lout.pos.region := (hAm _).2 hQ
    have Dargs' : ∀ i : Fin vs.length, Nonempty (HasType DD FD Θ₂ ⟨Γ, Sg, C, Am, N, Um, Am, N, Um,
        .val (vs[i]), ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩⟩) := fun i =>
      ih i Θ₂ Q Am Um Am Um hΘ (fun R hq h => by
          obtain ⟨m, hm, rfl⟩ := val_regions h
          exact hQe _ hq (regions_of_loc (by
            simp only [Expr.locs, List.mem_append]
            exact Or.inr (List.mem_flatMap.2 ⟨_, List.getElem_mem _, hm⟩))))
        hQs hAm hUm hAm hUm
    obtain rfl := hA'm.unique hAm
    obtain rfl := hUm.union_single hQ hU'm
    exact ⟨HasType.tApp Γ Sg C A'm N Um f ts xs body locs vs lout τro hfun hshape hlocs hcons hout
      (hθ.trans hR) hτ hN hlink ((aobs_congr hθ.symm hAl.symm _).1 hA) hlinks hsrcs hothers
      (fun i => Classical.choice (Dargs' i))⟩
  case tRegion =>
    intro Θ₁ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih Θ₂ Q Am Um A'm U'm
      hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    have hRQ : R ∉ Q := fun hq => hQe R hq (regions_letregion_self R τ e)
    obtain ⟨Db⟩ := ih (Function.update Θ₂ R (some τ)) Q (Am.insertUnstarted R) Um
      (maskA (· ∈ Q) A'') (maskU (· ∈ Q) U')
      (fun R' hq => by
        by_cases h : R' = R
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hΘ R' hq)
      (fun R' hq h => hQe R' hq (regions_letregion h)) hQs (hAm.update hRQ _) hUm
      (maskA_spec _ _) (maskU_spec _ _)
    obtain rfl := hA'm.unique ((maskA_spec (· ∈ Q) A'').update hRQ none)
    have hU : U'm = {l | l ∈ maskU (· ∈ Q) U' ∧ l.pos.region ≠ R} :=
      hU'm.unique fun l => by simp only [maskU, Set.mem_ofPred_eq]; tauto
    subst hU
    exact ⟨HasType.tRegion Γ Sg C Am N Um (maskA (· ∈ Q) A'') N' (maskU (· ∈ Q) U') R τ e t
      ((hΘ R hRQ).trans hdom) (regionFresh_mask hAm hUm hfresh) Db hne hNR (fun l hl => hUR l hl.1)⟩
  case tPat =>
    intro Θ₁ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih Θ₂ Q Am
      Um A'm U'm hΘ hQe hQs hAm hUm hA'm hU'm
    dsimp only at hQe hQs hAm hUm hA'm hU'm ⊢
    obtain ⟨D'⟩ := ih Θ₂ Q Am Um A'm U'm hΘ (fun R hq h => hQe R hq (regions_pat h))
      (fun R hq m hm => by
        rcases hm with hm | ⟨b, hb, rfl⟩
        · exact hQs R hq m hm
        · exact fun he => hQe R hq (he ▸ patRegions_of_binder hb))
      hAm hUm hA'm hU'm
    exact ⟨PatType.tPat τs'' ls Γ Sg C Am N Um A'm N' U'm K bs e t τs hK hn hbind
      (fun b hb => atomFresh_mask hAm hUm (hfresh b hb)) hLd hxd hres D'⟩

/-- `strengthen`, the expression judgment, at given masks. -/
theorem strengthen_aux {Θ₁ : Theta} {J : Judg} (D : HasType DD FD Θ₁ J) :
    ∀ (Θ₂ : Theta) (Q : Set Region) (Am : AEnv) (Um : LocSet) (A'm : AEnv) (U'm : LocSet),
      (∀ R ∉ Q, Θ₂ R = Θ₁ R) → (∀ R ∈ Q, R ∉ J.e.regions) → (∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R) →
      MaskA (· ∈ Q) J.A Am → MaskU (· ∈ Q) J.U Um → MaskA (· ∈ Q) J.A' A'm → MaskU (· ∈ Q) J.U' U'm →
      Nonempty (HasType DD FD Θ₂ ⟨J.Γ, J.Sg, J.C, Am, J.N, Um, A'm, J.N', U'm, J.e, J.t⟩) :=
  strengthen_both.1 _ _ D

/-- `strengthen`, the clause judgment, at given masks. -/
theorem strengthen_aux_pat {Θ₁ : Theta} {J : PJudg} (D : PatType DD FD Θ₁ J) :
    ∀ (Θ₂ : Theta) (Q : Set Region) (Am : AEnv) (Um : LocSet) (A'm : AEnv) (U'm : LocSet),
      (∀ R ∉ Q, Θ₂ R = Θ₁ R) → (∀ R ∈ Q, R ∉ patRegions J.pat) →
      (∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R) →
      MaskA (· ∈ Q) J.A Am → MaskU (· ∈ Q) J.U Um → MaskA (· ∈ Q) J.A' A'm → MaskU (· ∈ Q) J.U' U'm →
      Nonempty (PatType DD FD Θ₂ ⟨J.scrut, J.Γ, J.Sg, J.C, Am, J.N, Um, A'm, J.N', U'm, J.pat, J.t⟩) :=
  strengthen_both.2 _ _ D

/-- **lem:strengthen-region, strengthening** (region-allocation judgment). Let `Q` be regions the subject
does not mention, free or bound (`hQe`), at which `Σ` has no member (`hQs`),
and `Θ₂` agree with `Θ₁` off `Q` (`hΘ`). A derivation at `Θ₁` gives one at
`Θ₂` whose inputs `A`, `U` and outputs `A'`, `U'` are restricted to regions
outside `Q`, with the same `Γ, Σ, C, N, N'`, subject and result. No hypothesis
on `N` is needed: every premise that reads `N` reads it at a position the
subject names. -/
theorem strengthen {Θ₁ Θ₂ : Theta} {Q : Set Region} {J : Judg} (D : HasType DD FD Θ₁ J)
    (hΘ : ∀ R ∉ Q, Θ₂ R = Θ₁ R) (hQe : ∀ R ∈ Q, R ∉ J.e.regions)
    (hQs : ∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R) :
    Nonempty (HasType DD FD Θ₂ ⟨J.Γ, J.Sg, J.C, maskA (· ∈ Q) J.A, J.N, maskU (· ∈ Q) J.U,
      maskA (· ∈ Q) J.A', J.N', maskU (· ∈ Q) J.U', J.e, J.t⟩) :=
  strengthen_aux D Θ₂ Q _ _ _ _ hΘ hQe hQs (maskA_spec _ _) (maskU_spec _ _) (maskA_spec _ _)
    (maskU_spec _ _)

/-- `A` restricted to the regions outside `Q`, for a `Q` with decidable
membership: the restriction is computed by the membership test (no choice
principle enters the definition). `Q` may be infinite. -/
def maskADec (Q : Set Region) [DecidablePred (· ∈ Q)] (A : AEnv) : AEnv :=
  fun R => if R ∈ Q then none else A R

theorem maskADec_spec (Q : Set Region) [DecidablePred (· ∈ Q)] (A : AEnv) :
    MaskA (· ∈ Q) A (maskADec Q A) := fun R =>
  ⟨fun h => by simp [maskADec, h], fun h => by simp [maskADec, h]⟩

/-- **lem:strengthen-region** as the document states it: `Q` is a set of
regions with decidable membership (possibly infinite) that the subject does
not mention, free or bound (`hQe`), at which `Σ` has no member (`hQs`), and
`Θ₂` agrees with `Θ₁` off `Q` (`hΘ`). A derivation at `Θ₁` gives one at `Θ₂`
whose inputs `A`, `U` and outputs `A'`, `U'` are restricted to the regions
outside `Q` (`maskADec`, and the members of `U`, `U'` standing outside `Q`),
with the same `Γ, Σ, C, N, N'`, subject and result. -/
theorem strengthen_dec {Θ₁ Θ₂ : Theta} {Q : Set Region} [DecidablePred (· ∈ Q)] {J : Judg}
    (D : HasType DD FD Θ₁ J)
    (hΘ : ∀ R ∉ Q, Θ₂ R = Θ₁ R) (hQe : ∀ R ∈ Q, R ∉ J.e.regions)
    (hQs : ∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R) :
    Nonempty (HasType DD FD Θ₂ ⟨J.Γ, J.Sg, J.C, maskADec Q J.A, J.N, {l | l ∈ J.U ∧ l.pos.region ∉ Q},
      maskADec Q J.A', J.N', {l | l ∈ J.U' ∧ l.pos.region ∉ Q}, J.e, J.t⟩) :=
  strengthen_aux D Θ₂ Q _ _ _ _ hΘ hQe hQs (maskADec_spec _ _) (fun _ => Iff.rfl) (maskADec_spec _ _)
    (fun _ => Iff.rfl)

/-- **lem:strengthen-region**, the clause judgment (T-Pattern) as the document
states it: `Q` with decidable membership (possibly infinite), no region of `Q`
occurs in the clause (`patRegions`: its binder annotations and its branch,
free or bound), `Σ` holds no location at a region of `Q`, and `Θ₂` agrees with
`Θ₁` off `Q`. The scrutinee's located type, `Γ`, `Σ`, `C`, `N`, `N'`, the
clause and the result are unchanged; `A`, `U`, `A'`, `U'` are restricted to
the regions outside `Q`. -/
theorem strengthen_dec_pat {Θ₁ Θ₂ : Theta} {Q : Set Region} [DecidablePred (· ∈ Q)] {J : PJudg}
    (D : PatType DD FD Θ₁ J)
    (hΘ : ∀ R ∉ Q, Θ₂ R = Θ₁ R) (hQe : ∀ R ∈ Q, R ∉ patRegions J.pat)
    (hQs : ∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R) :
    Nonempty (PatType DD FD Θ₂ ⟨J.scrut, J.Γ, J.Sg, J.C, maskADec Q J.A, J.N,
      {l | l ∈ J.U ∧ l.pos.region ∉ Q}, maskADec Q J.A', J.N', {l | l ∈ J.U' ∧ l.pos.region ∉ Q},
      J.pat, J.t⟩) :=
  strengthen_aux_pat D Θ₂ Q _ _ _ _ hΘ hQe hQs (maskADec_spec _ _) (fun _ => Iff.rfl) (maskADec_spec _ _)
    (fun _ => Iff.rfl)

/-- The clause judgment at an arbitrary `Q`, the restriction of `A` chosen
classically. -/
theorem strengthen_pat {Θ₁ Θ₂ : Theta} {Q : Set Region} {J : PJudg} (D : PatType DD FD Θ₁ J)
    (hΘ : ∀ R ∉ Q, Θ₂ R = Θ₁ R) (hQe : ∀ R ∈ Q, R ∉ patRegions J.pat)
    (hQs : ∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R) :
    Nonempty (PatType DD FD Θ₂ ⟨J.scrut, J.Γ, J.Sg, J.C, maskA (· ∈ Q) J.A, J.N, maskU (· ∈ Q) J.U,
      maskA (· ∈ Q) J.A', J.N', maskU (· ∈ Q) J.U', J.pat, J.t⟩) :=
  strengthen_aux_pat D Θ₂ Q _ _ _ _ hΘ hQe hQs (maskA_spec _ _) (maskU_spec _ _) (maskA_spec _ _)
    (maskU_spec _ _)

/-- The decidable restriction is the canonical one. -/
theorem maskADec_eq (Q : Set Region) [DecidablePred (· ∈ Q)] (A : AEnv) :
    maskADec Q A = maskA (· ∈ Q) A :=
  (maskADec_spec Q A).unique (maskA_spec _ A)

/-- lem:strengthen-region at a one-region set `{R}`, the instance
lem:preservation-lr applies: `A`'s entry at `R` is removed and the members of
`U` at `R` are dropped. -/
theorem strengthen_singleton {Θ₁ Θ₂ : Theta} {R : Region} {J : Judg} (D : HasType DD FD Θ₁ J)
    (hΘ : ∀ R' ≠ R, Θ₂ R' = Θ₁ R') (hRe : R ∉ J.e.regions)
    (hRs : ∀ l ∈ J.Sg, l.pos.region ≠ R) :
    Nonempty (HasType DD FD Θ₂ ⟨J.Γ, J.Sg, J.C, J.A.remove R, J.N, {l | l ∈ J.U ∧ l.pos.region ≠ R},
      J.A'.remove R, J.N', {l | l ∈ J.U' ∧ l.pos.region ≠ R}, J.e, J.t⟩) := by
  have h := strengthen_dec (Q := {R}) D (fun R' hR' => hΘ R' hR')
    (fun R' hR' => by rw [Set.mem_singleton_iff.1 hR']; exact hRe)
    (fun R' hR' l hl => by rw [Set.mem_singleton_iff.1 hR']; exact hRs l hl)
  have hA : ∀ A : AEnv, maskADec {R} A = A.remove R := fun A => by
    funext R'
    by_cases h' : R' = R
    · subst h'; simp [maskADec, AEnv.remove]
    · simp [maskADec, AEnv.remove, h']
  rw [hA, hA] at h
  exact h

end SoCal.RegionAlloc
