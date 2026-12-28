/-
lem:preservation-lr (Preservation: D-LetRegion).
-/
import SoCal.Results.PreservationLV
import SoCal.Results.RegionCensus
import SoCal.Results.WorldWeaken
import SoCal.Results.StrengthenA
import SoCal.Results.SubstLoc
import SoCal.Region.Strengthen

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Where the output pending and consumable locations stand -/

/-- In a clause-complete derivation, a location of the output pending-location
or consumable-value set is a member of the input set of either name, or
stands at a region the subject names (a `letloc`'s added family, a
constructor's destination, a call's output location). -/
theorem HasType.nuCensus {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ l, l ∈ J.N' ∨ l ∈ J.U' → l ∈ J.N ∨ l ∈ J.U ∨ l.pos.region ∈ J.e.regions := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete →
      ∀ l, l ∈ J.N' ∨ l ∈ J.U' → l ∈ J.N ∨ l ∈ J.U ∨ l.pos.region ∈ J.e.regions)
    (motive_2 := fun Θ J D => D.ClauseComplete →
      ∀ l, l ∈ J.N' ∨ l ∈ J.U' → l ∈ J.N ∨ l ∈ J.U ∨ l.pos.region ∈ J.pat.regions)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar =>
    intros; rename_i h; rcases h with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  case tLoc =>
    intros; rename_i h; rcases h with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc l' hl'
    have hsub₁ : ∀ R ∈ e₁.regions, R ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      fun R h => Expr.regions_letE₁ h
    have hsub₂ : ∀ R ∈ e₂.regions, R ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      fun R h => Expr.regions_letE₂ h
    rcases ih₂ hcc.2 l' hl' with h | h | h
    · rcases ih₁ hcc.1 l' (Or.inl h) with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (hsub₁ _ h))]
    · rcases ih₁ hcc.1 l' (Or.inr h) with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (hsub₁ _ h))]
    · exact Or.inr (Or.inr (hsub₂ _ h))
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc l' hl'
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have hm := List.getElem_mem h0 (l := pats)
    rcases ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) l' hl' with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Pat.regions_sub_case hm h))]
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc l' hl'
    rcases ih hcc l' hl' with (h | h) | h | h
    · exact Or.inl h
    · rw [h.2.1]; exact Or.inr (Or.inr (Expr.regions_letloc_l _ _ _))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Expr.regions_letloc_e h))
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc l' hl'
    rcases ih hcc l' hl' with ⟨h | h, -⟩ | h | h
    · exact Or.inl h
    · rw [h.2.1]; exact Or.inr (Or.inr (Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Expr.regions_letloc_e h))
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc l' hl'
    rcases ih hcc l' hl' with (h | h) | h | h
    · exact Or.inl h
    · rw [Set.mem_singleton_iff.1 h]; exact Or.inr (Or.inr (Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Expr.regions_letloc_e h))
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc l' hl'
    rcases ih hcc l' hl' with (h | h) | h | h
    · exact Or.inl h
    · rw [h.2.1]; exact Or.inr (Or.inr (Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Expr.regions_letloc_e h))
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l' hl'
    have hl : (⟨L, ρ⟩ : Loc) ∈ (Expr.datacon K ⟨L, ρ⟩ vs).locs := by simp [Expr.locs]
    rcases hl' with h | h | h
    · exact Or.inl h.1.1.1
    · exact Or.inr (Or.inl h.1.1)
    · rw [Set.mem_singleton_iff.1 h]; exact Or.inr (Or.inr (Expr.regions_mem_loc hl))
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout _ _ _ _ _ _ _ _ _ _
      _ l' hl'
    have hl : lout ∈ (Expr.app f locs vs).locs := by
      simp only [Expr.locs]; exact List.mem_append_left _ (List.mem_of_getElem? hout)
    rcases hl' with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h)
    · rw [Set.mem_singleton_iff.1 h]; exact Or.inr (Or.inr (Expr.regions_mem_loc hl))
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc l' hl'
    rcases ih hcc l' (hl'.imp id fun h => h.1) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Expr.regions_letregion h))
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc l' hl'
    rcases ih hcc l' hl' with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ?_)
      simp only [Pat.regions, Pat.locs, Pat.bareRegions, Expr.regions, locRegions, List.map_append,
        List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- In a clause-complete derivation, a member of the output consumable-value
set is an input member or a location of the subject (a constructor's
destination, a call's output location). -/
theorem HasType.uCensus {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ l ∈ J.U', l ∈ J.U ∨ l ∈ J.e.locs := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ l ∈ J.U', l ∈ J.U ∨ l ∈ J.e.locs)
    (motive_2 := fun Θ J D => D.ClauseComplete → ∀ l ∈ J.U', l ∈ J.U ∨ l ∈ J.pat.locs)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; rename_i h; exact Or.inl h
  case tLoc => intros; rename_i h; exact Or.inl h
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc l' hl'
    rcases ih₂ hcc.2 l' hl' with h | h
    · rcases ih₁ hcc.1 l' h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [Expr.locs, h])
    · exact Or.inr (by simp [Expr.locs, h])
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc l' hl'
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    rcases ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) l' hl' with h | h
    · exact Or.inl h
    · exact Or.inr (by
        simp only [Expr.locs, List.mem_append]
        exact Or.inr (Pat.locs_sub_list (List.getElem_mem h0) h))
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc l' hl'
    exact (ih hcc l' hl').imp id fun h => by simp [Expr.locs, h]
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc l' hl'
    exact (ih hcc l' hl').imp id fun h => by simp [Expr.locs, h]
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc l' hl'
    exact (ih hcc l' hl').imp id fun h => by simp [Expr.locs, h]
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc l' hl'
    exact (ih hcc l' hl').imp id fun h => by simp [Expr.locs, h]
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l' hl'
    rcases hl' with h | h
    · exact Or.inl h.1.1
    · rw [Set.mem_singleton_iff.1 h]; exact Or.inr (by simp [Expr.locs])
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout _ _ _ _ _ _ _ _ _ _
      _ l' hl'
    rcases hl' with h | h
    · exact Or.inl h
    · rw [Set.mem_singleton_iff.1 h]
      exact Or.inr (by simp only [Expr.locs]; exact List.mem_append_left _ (List.mem_of_getElem? hout))
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc l' hl'
    exact (ih hcc l' hl'.1).imp id fun h => by simpa [Expr.locs] using h
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc l' hl'
    exact (ih hcc l' hl').imp id fun h => by simp [Pat.locs, h]

/-- Every atom a family of `A` holds at `r` lies in `X`. -/
def FamIn (A : AEnv) (r : Region) (X : Set Atom) : Prop :=
  ∀ F π a, A r = some (.started F) → F π = some a → a ∈ X

theorem FamIn.mono {A : AEnv} {r : Region} {X Y : Set Atom} (h : FamIn A r X) (hXY : X ⊆ Y) :
    FamIn A r Y := fun F π a hA hF => hXY (h F π a hA hF)

/-- A family update at `ρ.region` whose every value is the old family's or `L`. -/
theorem FamIn.set {A : AEnv} {R r : Region} {F F' : Path → Option Atom} {L : Atom} {X : Set Atom}
    (h : FamIn A r X) (hF : A R = some (.started F)) (hF' : ∀ π a, F' π = some a → F π = some a ∨ a = L) :
    FamIn (A.set R (.started F')) r (X ∪ {L}) := by
  intro G π a hA hG
  by_cases hr : r = R
  · subst hr
    simp only [AEnv.set, Function.update_self, Option.some.injEq, AState.started.injEq] at hA
    subst hA
    rcases hF' π a hG with h' | h'
    · exact Or.inl (h F π a hF h')
    · exact Or.inr h'
  · simp only [AEnv.set, Function.update_of_ne hr] at hA
    exact Or.inl (h G π a hA hG)

/-- In a clause-complete derivation, the atoms a family of the output
allocation environment holds at a region are the input family's there, or
atoms the subject names (the `letloc` binders and constructor destinations
that write them). -/
theorem HasType.famCensus {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ (r : Region) (X : Set Atom), FamIn J.A r X → FamIn J.A' r (X ∪ {a | ∃ l ∈ J.e.locs, l.atom = a}) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ (r : Region) (X : Set Atom), FamIn J.A r X →
      FamIn J.A' r (X ∪ {a | ∃ l ∈ J.e.locs, l.atom = a}))
    (motive_2 := fun Θ J D => D.ClauseComplete → ∀ (r : Region) (X : Set Atom), FamIn J.A r X →
      FamIn J.A' r (X ∪ {a | ∃ l ∈ J.pat.locs, l.atom = a}))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; rename_i h; exact h.mono Set.subset_union_left
  case tLoc => intros; rename_i h; exact h.mono Set.subset_union_left
  case tApp => intros; rename_i h; exact h.mono Set.subset_union_left
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc r X h
    refine (ih₂ hcc.2 r _ (ih₁ hcc.1 r X h)).mono ?_
    rintro a ((ha | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨l', by simp [Expr.locs, hl'], rfl⟩
    · exact Or.inr ⟨l', by simp [Expr.locs, hl'], rfl⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc r X h
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    refine (ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) r X h).mono ?_
    rintro a (ha | ⟨l', hl', rfl⟩)
    · exact Or.inl ha
    · refine Or.inr ⟨l', ?_, rfl⟩
      simp only [Expr.locs, List.mem_append]
      exact Or.inr (Pat.locs_sub_list (List.getElem_mem h0) hl')
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc r X h
    have hs : FamIn (A.start DD Θ R L) r (X ∪ {L}) := by
      intro G π a hA' hG
      by_cases hr : r = R
      · subst hr
        simp only [AEnv.start, Function.update_self, Option.some.injEq, AState.started.injEq] at hA'
        subst hA'
        simp only [constFam] at hG
        split_ifs at hG
        exact Or.inr (Option.some.inj hG).symm
      · simp only [AEnv.start, Function.update_of_ne hr] at hA'
        exact Or.inl (h G π a hA' hG)
    refine (ih hcc r _ hs).mono ?_
    rintro a ((ha | rfl) | ⟨l', hl', rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨Loc.root a R, by simp [Expr.locs], rfl⟩
    · exact Or.inr ⟨l', by simp [Expr.locs, hl'], rfl⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc r X h
    refine (ih hcc r _ (h.set hF famDescUpdate_values)).mono ?_
    rintro a ((ha | rfl) | ⟨l', hl', rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨⟨a, ρ⟩, by simp [Expr.locs], rfl⟩
    · exact Or.inr ⟨l', by simp [Expr.locs, hl'], rfl⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc r X h
    refine (ih hcc r _ (h.set hF famUpdate_values)).mono ?_
    rintro a ((ha | rfl) | ⟨l', hl', rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨⟨a, ρ⟩, by simp [Expr.locs], rfl⟩
    · exact Or.inr ⟨l', by simp [Expr.locs, hl'], rfl⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc r X h
    refine (ih hcc r _ (h.set hF famDescUpdate_values)).mono ?_
    rintro a ((ha | rfl) | ⟨l', hl', rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨⟨a, ρ⟩, by simp [Expr.locs], rfl⟩
    · exact Or.inr ⟨l', by simp [Expr.locs, hl'], rfl⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc r X h
    refine (h.set hF famDescUpdate_values).mono ?_
    rintro a (ha | rfl)
    · exact Or.inl ha
    · exact Or.inr ⟨⟨a, ρ⟩, by simp [Expr.locs], rfl⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc r X h
    have hs : FamIn (A.insertUnstarted R) r X := by
      intro G π a hA' hG
      by_cases hr : r = R
      · subst hr; simp [AEnv.insertUnstarted] at hA'
      · simp only [AEnv.insertUnstarted, Function.update_of_ne hr] at hA'
        exact h G π a hA' hG
    intro G π a hA' hG
    by_cases hr : r = R
    · subst hr; simp [AEnv.remove] at hA'
    · simp only [AEnv.remove, Function.update_of_ne hr] at hA'
      rcases ih hcc r X hs G π a hA' hG with ha | ⟨l', hl', rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨l', by simpa [Expr.locs] using hl', rfl⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc r X h
    refine (ih hcc r X h).mono ?_
    rintro a (ha | ⟨l', hl', rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨l', by simp [Pat.locs, hl'], rfl⟩

/-! ### A region renaming fixes a term that does not name its region -/

theorem LTy.mapLoc_self {f : Loc → Loc} {t : LTy} (h : f t.loc = t.loc) : t.mapLoc f = t := by
  cases t; simp_all [LTy.mapLoc]

theorem Val.mapLocs_self {f : Loc → Loc} {v : Val} (h : ∀ l ∈ v.locs, f l = l) : v.mapLocs f = v := by
  cases v <;> simp_all [Val.mapLocs, Val.locs]

mutual
theorem Expr.mapLocs_self {f : Loc → Loc} {g : Region → Region} :
    ∀ e : Expr, (∀ l ∈ e.locs, f l = l) → (∀ r ∈ e.bareRegions, g r = r) → e.mapLocs f g = e
  | .val v, h, _ => by simp only [Expr.mapLocs]; rw [Val.mapLocs_self (by simpa [Expr.locs] using h)]
  | .app _ ls vs, h, _ => by
    simp only [Expr.mapLocs, Expr.locs, List.mem_append, List.mem_flatMap] at h ⊢
    congr 1
    · exact (List.map_congr_left (g := id) fun l hl => h l (Or.inl hl)).trans (List.map_id _)
    · exact (List.map_congr_left (g := id) fun v hv =>
        Val.mapLocs_self fun l hl => h l (Or.inr ⟨v, hv, hl⟩)).trans (List.map_id _)
  | .datacon _ l vs, h, _ => by
    simp only [Expr.mapLocs, Expr.locs, List.mem_cons, List.mem_flatMap] at h ⊢
    rw [h l (Or.inl rfl)]
    congr 1
    exact (List.map_congr_left (g := id)
      (fun v hv => Val.mapLocs_self fun l' hl' => h l' (Or.inr ⟨v, hv, hl'⟩))).trans (List.map_id _)
  | .letE x t e₁ e₂, h, hg => by
    simp only [Expr.mapLocs, Expr.locs, Expr.bareRegions, List.mem_cons, List.mem_append] at h hg ⊢
    rw [Expr.mapLocs_self e₁ (fun l hl => h l (Or.inr (Or.inl hl))) (fun r hr => hg r (Or.inl hr)),
      Expr.mapLocs_self e₂ (fun l hl => h l (Or.inr (Or.inr hl))) (fun r hr => hg r (Or.inr hr)),
      LTy.mapLoc_self (h t.loc (Or.inl rfl))]
  | .letloc l le e, h, hg => by
    simp only [Expr.mapLocs, Expr.locs, Expr.bareRegions, List.mem_cons, List.mem_append] at h hg ⊢
    rw [Expr.mapLocs_self e (fun l hl => h l (Or.inr (Or.inr hl))) (fun r hr => hg r (Or.inr hr)),
      h l (Or.inl rfl)]
    congr 1
    cases le <;> simp_all [LocExpr.mapLocs, LocExpr.locs, LocExpr.bareRegions, LTy.mapLoc]
  | .letregion R τ e, h, hg => by
    simp only [Expr.mapLocs, Expr.locs, Expr.bareRegions, List.mem_cons] at h hg ⊢
    rw [Expr.mapLocs_self e h (fun r hr => hg r (Or.inr hr)), hg R (Or.inl rfl)]
  | .case v ps, h, hg => by
    simp only [Expr.mapLocs, Expr.locs, Expr.bareRegions, List.mem_append] at h hg ⊢
    rw [Pat.listMapLocs_self ps (fun l hl => h l (Or.inr hl)) hg,
      Val.mapLocs_self (fun l hl => h l (Or.inl hl))]
theorem Pat.listMapLocs_self {f : Loc → Loc} {g : Region → Region} :
    ∀ ps : List Pat, (∀ l ∈ Pat.listLocs ps, f l = l) → (∀ r ∈ Pat.listBareRegions ps, g r = r) →
      Pat.listMapLocs f g ps = ps
  | [], _, _ => rfl
  | .mk K bs e :: ps, h, hg => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Pat.listLocs, Pat.locs, Pat.listBareRegions,
      Pat.bareRegions, List.mem_append, List.mem_map] at h hg ⊢
    rw [Expr.mapLocs_self e (fun l hl => h l (Or.inl (Or.inr hl))) (fun r hr => hg r (Or.inl hr)),
      Pat.listMapLocs_self ps (fun l hl => h l (Or.inr hl)) (fun r hr => hg r (Or.inr hr))]
    congr 2
    conv_rhs => rw [← List.map_id bs]
    exact List.map_congr_left fun b hb => by
      simp only [id]; rw [LTy.mapLoc_self (h b.2.loc (Or.inl (Or.inl ⟨b, hb, rfl⟩)))]
end

theorem RegRen.expr_self {R Rf : Region} {e : Expr} (h : R ∉ e.regions) : RegRen.expr R Rf e = e := by
  refine Expr.mapLocs_self e (fun l hl => ?_) (fun r hr => ?_)
  · have : l.pos.region ≠ R := fun he => h (he ▸ Expr.regions_mem_loc hl)
    simp [RegRen.loc, RegRen.pos, Region.rename, this]
  · have : r ≠ R := fun he => h (by simp only [Expr.regions, List.mem_append]; exact Or.inr (he ▸ hr))
    simp [Region.rename, this]

theorem RegRen.loc_self {R Rf : Region} {l : Loc} (h : l.pos.region ≠ R) : RegRen.loc R Rf l = l := by
  simp [RegRen.loc, RegRen.pos, Region.rename, h]

theorem RegRen.locSet_self {R Rf : Region} {X : LocSet} (h : ∀ l ∈ X, l.pos.region ≠ R) :
    RegRen.locSet R Rf X = X := by
  ext l
  constructor
  · rintro ⟨l', hl', rfl⟩; rwa [RegRen.loc_self (h l' hl')]
  · intro hl; exact ⟨l, hl, RegRen.loc_self (h l hl)⟩

/-! ### What `mapLocs` does to a term's names -/

section MapLocs
variable (f : Loc → Loc) (g : Region → Region)

theorem Val.locs_mapLocs' (v : Val) : (v.mapLocs f).locs = v.locs.map f := by
  cases v <;> simp [Val.mapLocs, Val.locs]

theorem LocExpr.locs_mapLocs' (le : LocExpr) : (le.mapLocs f g).locs = le.locs.map f := by
  cases le <;> simp [LocExpr.mapLocs, LocExpr.locs, LTy.mapLoc]

theorem LocExpr.bare_mapLocs' (le : LocExpr) : (le.mapLocs f g).bareRegions = le.bareRegions.map g := by
  cases le <;> simp [LocExpr.mapLocs, LocExpr.bareRegions]

theorem LocExpr.starts_mapLocs' (le : LocExpr) :
    (le.mapLocs f g).starts = le.starts.map (fun p => (g p.1, p.2)) := by
  cases le <;> simp [LocExpr.mapLocs, LocExpr.starts]

theorem LocExpr.ltys_mapLocs' (le : LocExpr) : (le.mapLocs f g).ltys = le.ltys.map (·.mapLoc f) := by
  cases le <;> simp [LocExpr.mapLocs, LocExpr.ltys]

theorem vals_flatMap_locs (vs : List Val) :
    (vs.map (Val.mapLocs f)).flatMap Val.locs = (vs.flatMap Val.locs).map f := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, ih, Val.locs_mapLocs']

mutual
theorem Expr.locs_mapLocs' : ∀ e : Expr, (e.mapLocs f g).locs = e.locs.map f
  | .val v => by simp [Expr.mapLocs, Expr.locs, Val.locs_mapLocs']
  | .app _ ls vs => by simp [Expr.mapLocs, Expr.locs, vals_flatMap_locs]
  | .datacon _ l vs => by simp [Expr.mapLocs, Expr.locs, vals_flatMap_locs]
  | .letE x t e₁ e₂ => by
    simp [Expr.mapLocs, Expr.locs, Expr.locs_mapLocs' e₁, Expr.locs_mapLocs' e₂, LTy.mapLoc]
  | .letloc l le e => by
    simp [Expr.mapLocs, Expr.locs, Expr.locs_mapLocs' e, LocExpr.locs_mapLocs']
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.locs, Expr.locs_mapLocs' e]
  | .case v ps => by
    simp [Expr.mapLocs, Expr.locs, Val.locs_mapLocs', Pat.listLocs_mapLocs' ps]
theorem Pat.listLocs_mapLocs' : ∀ ps : List Pat, (Pat.listLocs (Pat.listMapLocs f g ps)) = (Pat.listLocs ps).map f
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listLocs, Pat.locs, Expr.locs_mapLocs' e,
      Pat.listLocs_mapLocs' ps, LTy.mapLoc, Function.comp_def]
end

mutual
theorem Expr.bare_mapLocs' : ∀ e : Expr, (e.mapLocs f g).bareRegions = e.bareRegions.map g
  | .val v => rfl
  | .app _ ls vs => rfl
  | .datacon _ l vs => rfl
  | .letE x t e₁ e₂ => by simp [Expr.mapLocs, Expr.bareRegions, Expr.bare_mapLocs' e₁, Expr.bare_mapLocs' e₂]
  | .letloc l le e => by simp [Expr.mapLocs, Expr.bareRegions, Expr.bare_mapLocs' e, LocExpr.bare_mapLocs']
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.bareRegions, Expr.bare_mapLocs' e]
  | .case v ps => by simp [Expr.mapLocs, Expr.bareRegions, Pat.listBare_mapLocs' ps]
theorem Pat.listBare_mapLocs' : ∀ ps : List Pat,
    Pat.listBareRegions (Pat.listMapLocs f g ps) = (Pat.listBareRegions ps).map g
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listBareRegions, Pat.bareRegions, Expr.bare_mapLocs' e,
      Pat.listBare_mapLocs' ps]
end

mutual
theorem Expr.letregions_mapLocs' : ∀ e : Expr,
    (e.mapLocs f g).letregions = e.letregions.map (fun p => (g p.1, p.2))
  | .val v => rfl
  | .app _ ls vs => rfl
  | .datacon _ l vs => rfl
  | .letE x t e₁ e₂ => by
    simp [Expr.mapLocs, Expr.letregions, Expr.letregions_mapLocs' e₁, Expr.letregions_mapLocs' e₂]
  | .letloc l le e => by simp [Expr.mapLocs, Expr.letregions, Expr.letregions_mapLocs' e]
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.letregions, Expr.letregions_mapLocs' e]
  | .case v ps => by simp [Expr.mapLocs, Expr.letregions, Pat.listLetregions_mapLocs' ps]
theorem Pat.listLetregions_mapLocs' : ∀ ps : List Pat,
    Pat.listLetregions (Pat.listMapLocs f g ps) = (Pat.listLetregions ps).map (fun p => (g p.1, p.2))
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listLetregions, Pat.letregions, Expr.letregions_mapLocs' e,
      Pat.listLetregions_mapLocs' ps]
end

mutual
theorem Expr.starts_mapLocs' : ∀ e : Expr,
    (e.mapLocs f g).starts = e.starts.map (fun p => (g p.1, p.2))
  | .val v => rfl
  | .app _ ls vs => rfl
  | .datacon _ l vs => rfl
  | .letE x t e₁ e₂ => by
    simp [Expr.mapLocs, Expr.starts, Expr.starts_mapLocs' e₁, Expr.starts_mapLocs' e₂]
  | .letloc l le e => by simp [Expr.mapLocs, Expr.starts, Expr.starts_mapLocs' e, LocExpr.starts_mapLocs']
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.starts, Expr.starts_mapLocs' e]
  | .case v ps => by simp [Expr.mapLocs, Expr.starts, Pat.listStarts_mapLocs' ps]
theorem Pat.listStarts_mapLocs' : ∀ ps : List Pat,
    Pat.listStarts (Pat.listMapLocs f g ps) = (Pat.listStarts ps).map (fun p => (g p.1, p.2))
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listStarts, Pat.starts, Expr.starts_mapLocs' e,
      Pat.listStarts_mapLocs' ps]
end

mutual
theorem Expr.ltys_mapLocs' : ∀ e : Expr, (e.mapLocs f g).ltys = e.ltys.map (·.mapLoc f)
  | .val v => rfl
  | .app _ ls vs => rfl
  | .datacon _ l vs => rfl
  | .letE x t e₁ e₂ => by simp [Expr.mapLocs, Expr.ltys, Expr.ltys_mapLocs' e₁, Expr.ltys_mapLocs' e₂]
  | .letloc l le e => by simp [Expr.mapLocs, Expr.ltys, Expr.ltys_mapLocs' e, LocExpr.ltys_mapLocs']
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.ltys, Expr.ltys_mapLocs' e]
  | .case v ps => by simp [Expr.mapLocs, Expr.ltys, Pat.listLtys_mapLocs' ps]
theorem Pat.listLtys_mapLocs' : ∀ ps : List Pat,
    Pat.listLtys (Pat.listMapLocs f g ps) = (Pat.listLtys ps).map (·.mapLoc f)
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listLtys, Pat.ltys, Expr.ltys_mapLocs' e,
      Pat.listLtys_mapLocs' ps, Function.comp_def]
end

mutual
theorem Expr.regionBinders_mapLocs' : ∀ e : Expr,
    (e.mapLocs f g).regionBinders = e.regionBinders.map (fun p => (g p.1, p.2.mapLocs f g))
  | .val v => rfl
  | .app _ ls vs => rfl
  | .datacon _ l vs => rfl
  | .letE x t e₁ e₂ => by
    simp [Expr.mapLocs, Expr.regionBinders, Expr.regionBinders_mapLocs' e₁, Expr.regionBinders_mapLocs' e₂]
  | .letloc l le e => by simp [Expr.mapLocs, Expr.regionBinders, Expr.regionBinders_mapLocs' e]
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.regionBinders, Expr.regionBinders_mapLocs' e]
  | .case v ps => by simp [Expr.mapLocs, Expr.regionBinders, Pat.listRegionBinders_mapLocs' ps]
theorem Pat.listRegionBinders_mapLocs' : ∀ ps : List Pat,
    Pat.listRegionBinders (Pat.listMapLocs f g ps) =
      (Pat.listRegionBinders ps).map (fun p => (g p.1, p.2.mapLocs f g))
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listRegionBinders, Pat.regionBinders,
      Expr.regionBinders_mapLocs' e, Pat.listRegionBinders_mapLocs' ps]
end

variable {f} in
mutual
theorem Expr.atomBinders_mapLocs' (hf : ∀ l, (f l).atom = l.atom) : ∀ e : Expr,
    (e.mapLocs f g).atomBinders = e.atomBinders.map (fun p => (p.1, p.2.mapLocs f g))
  | .val v => rfl
  | .app _ ls vs => rfl
  | .datacon _ l vs => rfl
  | .letE x t e₁ e₂ => by
    simp [Expr.mapLocs, Expr.atomBinders, Expr.atomBinders_mapLocs' hf e₁, Expr.atomBinders_mapLocs' hf e₂]
  | .letloc l le e => by
    simp [Expr.mapLocs, Expr.atomBinders, Expr.atomBinders_mapLocs' hf e, hf]
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.atomBinders, Expr.atomBinders_mapLocs' hf e]
  | .case v ps => by simp [Expr.mapLocs, Expr.atomBinders, Pat.listAtomBinders_mapLocs' hf ps]
theorem Pat.listAtomBinders_mapLocs' (hf : ∀ l, (f l).atom = l.atom) : ∀ ps : List Pat,
    Pat.listAtomBinders (Pat.listMapLocs f g ps) =
      (Pat.listAtomBinders ps).map (fun p => (p.1, p.2.mapLocs f g))
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listAtomBinders, Pat.atomBinders,
      Expr.atomBinders_mapLocs' hf e, Pat.listAtomBinders_mapLocs' hf ps, LTy.mapLoc, hf, Function.comp_def]
end

end MapLocs

/-! ### A region binder's body names only regions of the term -/

theorem Expr.count_regionBinder_le : ∀ (e : Expr) (r : Region) (b : Expr), (r, b) ∈ e.regionBinders →
    ∀ x, b.regions.count x ≤ e.regions.count x := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ r b, (r, b) ∈ p.regionBinders →
      ∀ x, b.regions.count x ≤ (locRegions p.locs).count x + p.bareRegions.count x)
    (motive_3 := fun ps => ∀ r b, (r, b) ∈ Pat.listRegionBinders ps →
      ∀ x, b.regions.count x ≤ (locRegions (Pat.listLocs ps)).count x +
        (Pat.listBareRegions ps).count x) with
  | val v => intro r b h; simp [Expr.regionBinders] at h
  | app f ls vs => intro r b h; simp [Expr.regionBinders] at h
  | datacon K l vs => intro r b h; simp [Expr.regionBinders] at h
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro r b h y
    simp only [Expr.regionBinders, List.mem_append] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih₁ ih₂ ⊢
    rcases h with h | h
    · have := ih₁ r b h y; split_ifs <;> omega
    · have := ih₂ r b h y; split_ifs <;> omega
  | letloc l le e ih =>
    intro r b h y
    simp only [Expr.regionBinders] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih ⊢
    have := ih r b h y; split_ifs <;> omega
  | letregion R τ e ih =>
    intro r b h y
    simp only [Expr.regionBinders, List.mem_cons, Prod.mk.injEq] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.count_append, List.count_cons] at ih ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · first | omega | (split_ifs <;> omega)
    · have := ih r b h y; split_ifs <;> omega
  | case v ps ih =>
    intro r b h y
    simp only [Expr.regionBinders] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append,
      List.count_append] at ih ⊢
    have := ih r b h y; omega
  | mk K bs e ih =>
    rename_i r b h y
    simp only [Pat.regionBinders] at h
    simp only [Pat.locs, Pat.bareRegions, locRegions, List.map_append, List.count_append] at ih ⊢
    simp only [Expr.regions, locRegions, List.count_append] at ih ⊢
    have := ih r b h y; omega
  | nil => rename_i r b h y; simp [Pat.listRegionBinders] at h
  | cons p ps ihp ihps =>
    rename_i r b h y
    simp only [Pat.listRegionBinders, List.mem_append] at h
    simp only [Pat.listLocs, Pat.listBareRegions, locRegions, List.map_append,
      List.count_append] at ihp ihps ⊢
    rcases h with h | h
    · have := ihp r b h y; omega
    · have := ihps r b h y; omega

theorem Expr.regionBinder_body_sub {e : Expr} {r : Region} {b : Expr} (h : (r, b) ∈ e.regionBinders)
    {x : Region} (hx : x ∈ b.regions) : x ∈ e.regions := by
  have := Expr.count_regionBinder_le e r b h x
  rw [← List.count_pos_iff] at hx ⊢; omega

/-! ### A region renaming to a fresh region, read as a transposition -/

section Swap
variable {R Rf : Region}

theorem rename_eq_swap {r : Region} (h : r ≠ Rf) : Region.rename R Rf r = Equiv.swap R Rf r := by
  by_cases hr : r = R
  · subst hr; simp [Region.rename]
  · simp [Region.rename, hr, Equiv.swap_apply_of_ne_of_ne hr h]

theorem RegRen.expr_regions (e : Expr) (h : Rf ∉ e.regions) :
    (RegRen.expr R Rf e).regions = e.regions.map (Equiv.swap R Rf) := by
  have h' : (RegRen.expr R Rf e).regions = e.regions.map (Region.rename R Rf) := by
    simp only [RegRen.expr, Expr.regions, Expr.locs_mapLocs', Expr.bare_mapLocs', locRegions,
      List.map_map, List.map_append]
    rfl
  rw [h']
  exact List.map_congr_left fun r hr => rename_eq_swap (fun e => h (e ▸ hr))

theorem RegRen.expr_atoms (e : Expr) : (RegRen.expr R Rf e).atoms = e.atoms := by
  simp only [RegRen.expr, Expr.atoms, Expr.locs_mapLocs', locAtoms, List.map_map]
  rfl

theorem RegRen.expr_atomBinders (e : Expr) :
    (RegRen.expr R Rf e).atomBinders = e.atomBinders.map (fun p => (p.1, RegRen.expr R Rf p.2)) :=
  Expr.atomBinders_mapLocs' (f := RegRen.loc R Rf) (Region.rename R Rf) (fun _ => rfl) e

theorem RegRen.expr_regionBinders (e : Expr) :
    (RegRen.expr R Rf e).regionBinders =
      e.regionBinders.map (fun p => (Region.rename R Rf p.1, RegRen.expr R Rf p.2)) :=
  Expr.regionBinders_mapLocs' _ _ e

theorem FunDecl.boundRegions_sub (fd : FunDecl) {r : Region} (h : r ∈ fd.boundRegions) :
    r ∈ fd.regions := by
  simp only [FunDecl.boundRegions, List.mem_append, List.mem_map] at h
  simp only [FunDecl.regions, locRegions, List.map_append, List.mem_append, List.mem_map]
  rcases h with h | ⟨⟨r', b⟩, hb, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.dedup_subset _ h)
    refine Or.inl (Or.inl ⟨Loc.root q.1 q.2, ?_, rfl⟩)
    simp only [Scheme.locs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
  · exact Or.inr (Expr.regionBinders_sub _ _ _ hb)

/-- The D-LetRegion reduct keeps global binder uniqueness and scope discipline
(lem:preservation-lr, item rp:singly): the renaming is a transposition on every
name list involved, `R_f` occurring in none of them. -/
theorem SinglyBound.letRegion {τ : Ty} {e : Expr} {FD : List FunDecl} {L : Atom} {R₀ : Region}
    (hsb : SinglyBound (.letregion R τ e) FD L R₀) (hRe : Rf ∉ e.regions)
    (hRFD : Rf ∉ funsRegions FD) (hR₀ : Rf ≠ R₀) :
    SinglyBound (RegRen.expr R Rf e) FD L R₀ := by
  obtain ⟨hua, hur, hsa, hsr, hdecl⟩ := hsb
  have hwr : ∀ r, r ∈ e.regions → r ∈ (Expr.letregion R τ e).regions := fun r h =>
    Expr.regions_letregion h
  have hFD : ∀ r ∈ FD.flatMap FunDecl.boundRegions, r ≠ Rf := by
    intro r hr he; subst he
    obtain ⟨fd, hfd, hr⟩ := List.mem_flatMap.1 hr
    exact hRFD (List.mem_flatMap.2 ⟨fd, hfd, fd.boundRegions_sub hr⟩)
  simp only [Expr.regionBinders, List.map_cons, List.cons_append] at hur
  have hRnd := (List.nodup_cons.1 hur).1
  have hebR : ∀ r ∈ e.regionBinders.map Prod.fst, r ≠ R := fun r hr he =>
    hRnd (he ▸ List.mem_append_left _ (List.mem_append_left _ hr))
  have hFDR : ∀ r ∈ FD.flatMap FunDecl.boundRegions, r ≠ R := fun r hr he =>
    hRnd (he ▸ List.mem_append_left _ (List.mem_append_right _ hr))
  have hebRf : ∀ r ∈ e.regionBinders.map Prod.fst, r ≠ Rf := by
    rintro r hr rfl
    obtain ⟨⟨r', b⟩, hb, rfl⟩ := List.mem_map.1 hr
    exact hRe (Expr.regionBinders_mem_regions (List.mem_map.2 ⟨_, hb, rfl⟩))
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · -- atom uniqueness: the binders are the redex's
    rw [RegRen.expr_atomBinders, List.map_map]
    simpa [Expr.atomBinders, Function.comp_def] using hua
  · -- region uniqueness: the transposition's image of the redex's list, less `R`
    rw [RegRen.expr_regionBinders]
    have hl : ((e.regionBinders.map fun p => (Region.rename R Rf p.1, RegRen.expr R Rf p.2)).map
          Prod.fst ++ FD.flatMap FunDecl.boundRegions ++ [R₀]) =
        (e.regionBinders.map Prod.fst ++ FD.flatMap FunDecl.boundRegions ++ [R₀]).map
          (Equiv.swap R Rf) := by
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
      congr 1
      · congr 1
        · exact List.map_congr_left fun p hp =>
            rename_eq_swap (hebRf _ (List.mem_map.2 ⟨p, hp, rfl⟩))
        · exact (List.map_congr_left (g := id) fun r hr =>
            Equiv.swap_apply_of_ne_of_ne (hFDR r hr) (hFD r hr)).trans (List.map_id _) |>.symm
      · have h₀R : R₀ ≠ R := fun he => hRnd (he ▸ by simp)
        simp [Equiv.swap_apply_of_ne_of_ne h₀R (Ne.symm hR₀)]
    rw [hl, List.nodup_map_iff (Equiv.swap R Rf).injective]
    exact (List.nodup_cons.1 hur).2
  · -- atom scope
    intro ab hab
    rw [RegRen.expr_atomBinders] at hab
    obtain ⟨⟨a, b⟩, hb, rfl⟩ := List.mem_map.1 hab
    rw [RegRen.expr_atoms, RegRen.expr_atoms]
    simpa [Expr.atoms, Expr.locs] using hsa (a, b) (by simpa [Expr.atomBinders] using hb)
  · -- region scope: counts survive the transposition
    intro rb hrb
    rw [RegRen.expr_regionBinders] at hrb
    obtain ⟨⟨r, b⟩, hb, rfl⟩ := List.mem_map.1 hrb
    have hrRf : r ≠ Rf := hebRf r (List.mem_map.2 ⟨_, hb, rfl⟩)
    have hrR : r ≠ R := hebR r (List.mem_map.2 ⟨_, hb, rfl⟩)
    have hbRf : Rf ∉ b.regions := fun h => hRe (Expr.regionBinder_body_sub hb h)
    have h₁ := hsr (r, b) (by simp [Expr.regionBinders, hb])
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.count_append, List.count_cons,
      beq_iff_eq] at h₁
    simp only [Ne.symm hrR, ↓reduceIte, Nat.add_zero] at h₁
    simp only
    rw [RegRen.expr_regions e hRe, RegRen.expr_regions b hbRf, rename_eq_swap hrRf,
      List.count_map_of_injective _ _ (Equiv.swap R Rf).injective,
      List.count_map_of_injective _ _ (Equiv.swap R Rf).injective]
    simpa [Expr.regions, List.count_append] using h₁
  · obtain ⟨ha, hr, hba, hbr⟩ := hdecl i hi
    refine ⟨fun a hA => ⟨?_, (ha a hA).2⟩, fun r hR => ⟨?_, (hr r hR).2⟩, hba, hbr⟩
    · rw [RegRen.expr_atoms]; simpa [Expr.atoms, Expr.locs] using (ha a hA).1
    · have hrFD : r ∈ FD.flatMap FunDecl.boundRegions := List.mem_flatMap.2 ⟨_, List.getElem_mem hi, hR⟩
      intro hm
      rw [RegRen.expr_regions e hRe, List.mem_map] at hm
      obtain ⟨r', hr', he⟩ := hm
      have hr'r : r' = r := by
        have := congrArg (Equiv.swap R Rf) he
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne (hFDR r hrFD) (hFD r hrFD)] at this
      subst hr'r
      exact (hr r' hR).1 (hwr r' hr')

end Swap

/-! ### Adequacy at the D-LetRegion reduct -/

section Adeq
variable {R Rf : Region} {τ : Ty}

theorem invScope_regions_cases {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {M : MEnv} {S : Store} {e : Expr} {r : Region} (h : r ∈ (invScope b Γ Sg C A N U M S e).regions FD) :
    r ∈ e.regions ∨ r ∈ A.regionsOcc ∨
      ∀ e₀ A₀, r ∈ (invScope b Γ Sg C A₀ N U M S e₀).regions FD := by
  simp only [AdeqScope.regions, invScope, List.mem_singleton, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_left, Set.mem_ofPred_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr fun _ _ => by simp [AdeqScope.regions, invScope, h])
  · exact Or.inr (Or.inr fun _ _ => by
      simp only [AdeqScope.regions, invScope, Set.mem_ofPred_eq, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false]
      right; right; left; exact h)
  · exact Or.inr (Or.inr fun _ _ => by simp [AdeqScope.regions, invScope, h])
  · exact Or.inr (Or.inl h)
  · simp at h
  · exact Or.inr (Or.inr fun _ _ => by simp [AdeqScope.regions, invScope, h])
  · exact Or.inr (Or.inr fun _ _ => by simp [AdeqScope.regions, invScope, h])
  · exact Or.inr (Or.inr fun _ _ => by simp [AdeqScope.regions, invScope, h])

end Adeq

section AdeqMap
variable (g : Region → Region)

/-- The location map of a region map: each location moved to `g` of its region. -/
def locMapR (l : Loc) : Loc := ⟨l.atom, ⟨g l.pos.region, l.pos.path⟩⟩

variable {g} {X : Set Region} {Θ₁ Θ₂ : Theta}

theorem LocAdeq.map (hrel : ∀ r ∈ X, Θ₂ (g r) = Θ₁ r) {l : Loc} (hl : l.pos.region ∈ X)
    (h : LocAdeq DD Θ₁ l) : LocAdeq DD Θ₂ (locMapR g l) := by
  obtain ⟨τ, hτ, hd⟩ := h
  exact ⟨τ, by simp only [locMapR]; rw [hrel _ hl]; exact hτ, hd⟩

theorem LTyAdeq.map (hrel : ∀ r ∈ X, Θ₂ (g r) = Θ₁ r) {t : LTy} (hl : t.loc.pos.region ∈ X)
    (h : LTyAdeq DD Θ₁ t) : LTyAdeq DD Θ₂ (t.mapLoc (locMapR g)) := by
  obtain ⟨h1, τR, hθ, hp, ht⟩ := h
  exact ⟨LocAdeq.map hrel hl h1, τR, by simp only [LTy.mapLoc, locMapR]; rw [hrel _ hl]; exact hθ, hp, ht⟩

theorem ValAdeq.map (hrel : ∀ r ∈ X, Θ₂ (g r) = Θ₁ r) {v : Val} (hl : ∀ l ∈ v.locs, l.pos.region ∈ X)
    (h : ValAdeq DD Θ₁ v) : ValAdeq DD Θ₂ (v.mapLocs (locMapR g)) := by
  cases v with
  | var => trivial
  | locval l => exact LocAdeq.map hrel (hl l (by simp [Val.locs])) h

theorem LocExprAdeq.map (hrel : ∀ r ∈ X, Θ₂ (g r) = Θ₁ r) {le : LocExpr}
    (hl : ∀ l ∈ le.locs, l.pos.region ∈ X) (hb : ∀ r ∈ le.bareRegions, r ∈ X)
    (h : LocExprAdeq DD Θ₁ le) : LocExprAdeq DD Θ₂ (le.mapLocs (locMapR g) g) := by
  cases le with
  | start R τ => exact ⟨by rw [hrel _ (hb R (by simp [LocExpr.bareRegions]))]; exact h.1, h.2⟩
  | advTags l K => exact LocAdeq.map hrel (hl l (by simp [LocExpr.locs])) h
  | after t => exact LTyAdeq.map hrel (hl _ (by simp [LocExpr.locs])) h
  | advField l K j t =>
    exact ⟨LocAdeq.map hrel (hl l (by simp [LocExpr.locs])) h.1,
      LTyAdeq.map hrel (hl _ (by simp [LocExpr.locs])) h.2⟩

mutual
/-- Adequacy moves along a region map that is injective on the
regions named and carries `Θ₁` to `Θ₂` there; binders move with it. -/
theorem Expr.adeq_map : ∀ (e : Expr) {Θ₁ Θ₂ : Theta}, Set.InjOn g X → (∀ r ∈ X, Θ₂ (g r) = Θ₁ r) →
    (∀ l ∈ e.locs, l.pos.region ∈ X) → (∀ r ∈ e.bareRegions, r ∈ X) →
    Expr.Adeq DD Θ₁ e → Expr.Adeq DD Θ₂ (e.mapLocs (locMapR g) g)
  | .val v, _, _, _, hrel, hl, _, h => ValAdeq.map hrel hl h
  | .app _ ls vs, _, _, _, hrel, hl, _, h =>
    ⟨fun l' hl' => by
        obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 hl'
        exact LocAdeq.map hrel (hl l (by simp [Expr.locs, hlm])) (h.1 l hlm),
      fun v' hv' => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        exact ValAdeq.map hrel (fun l hlv => hl l (by
          simp only [Expr.locs, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨v, hv, hlv⟩)) (h.2 v hv)⟩
  | .datacon _ l vs, _, _, _, hrel, hl, _, h =>
    ⟨LocAdeq.map hrel (hl l (by simp [Expr.locs])) h.1,
      fun v' hv' => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        exact ValAdeq.map hrel (fun l' hlv => hl l' (by
          simp only [Expr.locs, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨v, hv, hlv⟩)) (h.2 v hv)⟩
  | .letE _ t e₁ e₂, _, _, hinj, hrel, hl, hb, h =>
    ⟨LTyAdeq.map hrel (hl _ (by simp [Expr.locs])) h.1,
      Expr.adeq_map e₁ hinj hrel (fun l h' => hl l (by simp [Expr.locs, h']))
        (fun r h' => hb r (by simp [Expr.bareRegions, h'])) h.2.1,
      Expr.adeq_map e₂ hinj hrel (fun l h' => hl l (by simp [Expr.locs, h']))
        (fun r h' => hb r (by simp [Expr.bareRegions, h'])) h.2.2⟩
  | .letloc l le e, _, _, hinj, hrel, hl, hb, h =>
    ⟨LocAdeq.map hrel (hl l (by simp [Expr.locs])) h.1,
      LocExprAdeq.map hrel (fun l' h' => hl l' (by simp [Expr.locs, h']))
        (fun r h' => hb r (by simp [Expr.bareRegions, h'])) h.2.1,
      Expr.adeq_map e hinj hrel (fun l' h' => hl l' (by simp [Expr.locs, h']))
        (fun r h' => hb r (by simp [Expr.bareRegions, h'])) h.2.2⟩
  | .letregion R τ e, Θ₁, Θ₂, hinj, hrel, hl, hb, h => by
    have hR : R ∈ X := hb R (by simp [Expr.bareRegions])
    refine ⟨by rw [hrel R hR]; exact h.1, h.2.1, Expr.adeq_map e hinj ?_
      (fun l h' => hl l (by simpa [Expr.locs] using h'))
      (fun r h' => hb r (by simp [Expr.bareRegions, h'])) h.2.2⟩
    intro r hr
    by_cases hrR : r = R
    · subst hrR; simp
    · have hne : g r ≠ g R := fun he => hrR (hinj hr hR he)
      rw [Function.update_of_ne hne, Function.update_of_ne hrR, hrel r hr]
  | .case v ps, _, _, hinj, hrel, hl, hb, h =>
    ⟨ValAdeq.map hrel (fun l h' => hl l (by simp [Expr.locs, h'])) h.1,
      Pat.listAdeq_map ps hinj hrel (fun l h' => hl l (by simp [Expr.locs, h']))
        (fun r h' => hb r (by simpa [Expr.bareRegions] using h')) h.2⟩
theorem Pat.listAdeq_map : ∀ (ps : List Pat) {Θ₁ Θ₂ : Theta}, Set.InjOn g X →
    (∀ r ∈ X, Θ₂ (g r) = Θ₁ r) → (∀ l ∈ Pat.listLocs ps, l.pos.region ∈ X) →
    (∀ r ∈ Pat.listBareRegions ps, r ∈ X) →
    Pat.listAdeq DD Θ₁ ps → Pat.listAdeq DD Θ₂ (Pat.listMapLocs (locMapR g) g ps)
  | [], _, _, _, _, _, _, _ => trivial
  | p :: ps, _, _, hinj, hrel, hl, hb, h =>
    ⟨Pat.adeq_map p hinj hrel (fun l h' => hl l (by simp [Pat.listLocs, h']))
        (fun r h' => hb r (by simp [Pat.listBareRegions, h'])) h.1,
      Pat.listAdeq_map ps hinj hrel (fun l h' => hl l (by simp [Pat.listLocs, h']))
        (fun r h' => hb r (by simp [Pat.listBareRegions, h'])) h.2⟩
theorem Pat.adeq_map : ∀ (p : Pat) {Θ₁ Θ₂ : Theta}, Set.InjOn g X → (∀ r ∈ X, Θ₂ (g r) = Θ₁ r) →
    (∀ l ∈ p.locs, l.pos.region ∈ X) → (∀ r ∈ p.bareRegions, r ∈ X) →
    Pat.adeq DD Θ₁ p → Pat.adeq DD Θ₂ (p.mapLocs (locMapR g) g)
  | .mk K bs e, _, _, hinj, hrel, hl, hb, h =>
    ⟨fun b' hb' => by
        obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hb'
        exact LTyAdeq.map hrel (hl _ (by
          simp only [Pat.locs, List.mem_append, List.mem_map]; exact Or.inl ⟨b, hbm, rfl⟩)) (h.1 b hbm),
      Expr.adeq_map e hinj hrel (fun l h' => hl l (by simp [Pat.locs, h']))
        (fun r h' => hb r (by simpa [Pat.bareRegions] using h')) h.2⟩
end

end AdeqMap

section Adeq2
variable {R Rf : Region} {τ : Ty}

theorem RegRen.loc_eq_locMapR : RegRen.loc R Rf = locMapR (Region.rename R Rf) := rfl

/-- Adequacy along the region renaming `R ↦ R_f`, `R_f` not named by `e`:
`Θ₂` answers at the renamed region as `Θ₁` at the original. -/
theorem Expr.adeq_regRen {e : Expr} {Θ₁ Θ₂ : Theta} (hRf : Rf ∉ e.regions)
    (hrel : ∀ r ∈ e.regions, Θ₂ (Region.rename R Rf r) = Θ₁ r) (h : Expr.Adeq DD Θ₁ e) :
    Expr.Adeq DD Θ₂ (RegRen.expr R Rf e) := by
  have hinj : Set.InjOn (Region.rename R Rf) {r | r ∈ e.regions} := by
    intro r hr r' hr' he
    have h1 : r ≠ Rf := fun h => hRf (h ▸ hr)
    have h2 : r' ≠ Rf := fun h => hRf (h ▸ hr')
    simp only [Region.rename] at he
    split_ifs at he <;> simp_all
  exact Expr.adeq_map e hinj hrel (fun l hl => sub_loc_regions hl)
    (fun r hr => List.mem_append_right _ hr) h

/-- Adequacy at a `Θ₂` agreeing with `Θ₁` at every region `e` names. -/
theorem Expr.adeq_congr {e : Expr} {Θ₁ Θ₂ : Theta} (hrel : ∀ r ∈ e.regions, Θ₂ r = Θ₁ r)
    (h : Expr.Adeq DD Θ₁ e) : Expr.Adeq DD Θ₂ e := by
  have hinj : Set.InjOn (id : Region → Region) {r | r ∈ e.regions} := fun _ _ _ _ h => h
  have := Expr.adeq_map e hinj hrel (fun l hl => sub_loc_regions hl)
    (fun r hr => List.mem_append_right _ hr) h
  rwa [Expr.mapLocs_self (f := locMapR id) (g := id) e (fun l _ => rfl) (fun r _ => rfl)] at this

theorem invScope_compRegions_cases {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {M : MEnv} {S : Store} {e : Expr} {r : Region}
    (h : r ∈ (invScope b Γ Sg C A N U M S e).compRegions FD) :
    r ∈ A.regionsOcc ∨ ∀ e₀ A₀, r ∈ (invScope b Γ Sg C A₀ N U M S e₀).compRegions FD := by
  simp only [AdeqScope.compRegions, invScope, List.mem_singleton, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_left, Set.mem_ofPred_eq] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inr fun _ _ => by simp [AdeqScope.compRegions, invScope, h]
  · exact Or.inr fun _ _ => by
      simp only [AdeqScope.compRegions, invScope, Set.mem_ofPred_eq, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false]
      right; left; exact h
  · exact Or.inr fun _ _ => by simp [AdeqScope.compRegions, invScope, h]
  · exact Or.inl h
  · simp at h
  · exact Or.inr fun _ _ => by simp [AdeqScope.compRegions, invScope, h]
  · exact Or.inr fun _ _ => by simp [AdeqScope.compRegions, invScope, h]
  · exact Or.inr fun _ _ => by simp [AdeqScope.compRegions, invScope, h]

/-- Adequacy at the D-LetRegion reduct (item rp:invariant's adequacy):
`Θ'' = Θ[R_f ↦ τ]` covers and declares every free region of the reduct's
scope (`R_f` at the annotation `τ`, which the redex's adequacy declares), and
the reduct `e[R_f/R]` is adequate at `Θ''` as `e` is at `Θ[R ↦ τ]`.
There is no root agreement at `R` (`R ∉ dom Θ` by T-LetRegion's premise);
`R`'s type is the annotation, read from the redex's binder-sensitive adequacy. -/
theorem Adequate.letRegion {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A A'' : AEnv} {N U : LocSet}
    {M : MEnv} {S : Store} {e : Expr}
    (h : Adequate DD FD Θ (invScope b Γ Sg C A N U M S (.letregion R τ e)))
    (hΘRf : Θ Rf = none) (hRRf : R ≠ Rf) (hRfe : Rf ∉ e.regions) (hRfF : Rf ∉ funsRegions FD)
    (hA'' : ∀ r, (A'' r).isSome → (A r).isSome ∨ r = Rf) :
    Adequate DD FD (Function.update Θ Rf (some τ))
      (invScope b Γ Sg C A'' N U M S (RegRen.expr R Rf e)) := by
  set Θ'' := Function.update Θ Rf (some τ)
  have hle : Theta.Ext Θ Θ'' := fun r τ' hr => by
    have : r ≠ Rf := fun he => by rw [he, hΘRf] at hr; cases hr
    simp [Θ'', Function.update_of_ne this, hr]
  have hRf'' : Θ'' Rf = some τ := by simp [Θ'']
  obtain ⟨h1, h2, ⟨h3s, h3f⟩, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨-, hdecl, hbody⟩ : Expr.Adeq DD Θ (.letregion R τ e) := h3s _ (by simp [invScope])
  -- the free regions of the reduct's scope: `R_f`, or the redex scope's
  have hreg : ∀ r ∈ (invScope b Γ Sg C A'' N U M S (RegRen.expr R Rf e)).compRegions FD,
      r = Rf ∨ r ∈ (invScope b Γ Sg C A N U M S (.letregion R τ e)).compRegions FD := by
    intro r hr
    rcases invScope_compRegions_cases hr with h | h
    · rcases hA'' r h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], h⟩))))
      · exact Or.inl h
    · exact Or.inr (h _ _)
  have hcoh : ∀ t, LTy.Coherent DD Θ t → LTy.Coherent DD Θ'' t := fun t ⟨τR, h, hp, ht⟩ =>
    ⟨τR, hle _ _ h, hp, ht⟩
  refine ⟨fun r hr => ?_, fun bb hb => ?_, ⟨fun e' he' => ?_, fun fd hfd => ?_⟩, fun Rτ hRτ => ?_,
    fun fd hfd => ⟨fun t ht => hle _ _ ((h5 fd hfd).1 t ht), hle _ _ (h5 fd hfd).2⟩,
    fun bb hb => hle _ _ (h6 bb hb), fun t ht => hcoh t (h7 t ht), fun r hr => ?_, fun bb hb => ?_⟩
  · rcases hreg r hr with rfl | h
    · simp [hRf'']
    · obtain ⟨τ', hτ'⟩ := Option.isSome_iff_exists.1 (h1 r h); simp [hle r τ' hτ']
  · obtain ⟨τ', hτ'⟩ := Option.isSome_iff_exists.1 (h2 bb hb); simp [hle _ τ' hτ']
  · -- the reduct: `e` at `Θ[R ↦ τ]`, renamed
    simp only [invScope, List.mem_singleton] at he'; subst he'
    refine Expr.adeq_regRen hRfe (fun r hr => ?_) hbody
    have hrRf : r ≠ Rf := fun h => hRfe (h ▸ hr)
    by_cases hrR : r = R
    · subst hrR; simp [Region.rename, hRf'']
    · simp [Region.rename, hrR, Θ'', Function.update_of_ne hrRf]
  · -- a declaration body, which does not name `R_f`
    have hfdRf : Rf ∉ fd.body.regions := fun h => hRfF (by
      simp only [funsRegions, List.mem_flatMap]
      refine ⟨fd, hfd, ?_⟩
      simp only [FunDecl.regions, List.mem_append, locRegions, List.map_append]
      simp only [Expr.regions, locRegions, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
    refine Expr.adeq_congr (fun r hr => ?_) (h3f fd hfd)
    have hrRf : r ≠ Rf := fun h => hfdRf (h ▸ hr)
    simp [Θ'', Function.update_of_ne hrRf]
  · exact hle _ _ (h4 Rτ hRτ)
  · rcases hreg r hr with rfl | h
    · exact ⟨τ, hRf'', hdecl⟩
    · obtain ⟨τ', hτ', hd⟩ := h8 r h; exact ⟨τ', hle _ _ hτ', hd⟩
  · obtain ⟨τ', hτ', hd⟩ := h9 bb hb; exact ⟨τ', hle _ _ hτ', hd⟩

end Adeq2

/-! ### A region renaming fixes the components that do not name its region -/

theorem mapKeys_self {α β : Type} {f : α → α} {g : β → β} {m : α → Option β}
    (hf : ∀ a, (m a).isSome → f a = a) (hg : ∀ a v, m a = some v → g v = v) : mapKeys f g m = m := by
  have hinj : ∀ a₁ a₂, (m a₁).isSome → (m a₂).isSome → f a₁ = f a₂ → a₁ = a₂ :=
    fun a₁ a₂ h₁ h₂ he => by rw [← hf a₁ h₁, ← hf a₂ h₂, he]
  funext a'
  cases h : m a' with
  | some v =>
    have := mapKeys_apply (g := g) hinj h
    rwa [hf a' (by simp [h]), hg a' v h] at this
  | none =>
    cases h' : mapKeys f g m a' with
    | none => rfl
    | some w =>
      obtain ⟨a, w', ha, hfa, -⟩ := (mapKeys_eq_some hinj).1 h'
      rw [hf a (by simp [ha])] at hfa
      subst hfa; rw [h] at ha; cases ha

section Self
variable {R Rf : Region}

theorem RegRen.tenv_self {Γ : TEnv} (h : R ∉ Γ.regions) : RegRen.tenv R Rf Γ = Γ := by
  funext x
  cases hx : Γ x with
  | none => simp [RegRen.tenv, hx]
  | some t =>
    have : t.loc.pos.region ≠ R := fun he => h ⟨x, t, hx, he⟩
    simp [RegRen.tenv, hx, RegRen.lty, LTy.mapLoc_self (RegRen.loc_self this)]

theorem RegRen.cenv_self {C : CEnv} (h : R ∉ C.regions) : RegRen.cenv R Rf C = C := by
  refine mapKeys_self (fun k hk => ?_) (fun k le hk => ?_)
  · obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hk
    exact RegRen.loc_self fun he => h ⟨k, le, hle, Or.inl he⟩
  · have hl : ∀ l ∈ le.locs, l.pos.region ≠ R := fun l hl he =>
      h ⟨k, le, hk, Or.inr (Or.inl (he ▸ List.mem_map.2 ⟨l, hl, rfl⟩))⟩
    have hb : ∀ r ∈ le.bareRegions, r ≠ R := fun r hr he => h ⟨k, le, hk, Or.inr (Or.inr (he ▸ hr))⟩
    cases le with
    | start R' τ => simp [LocExpr.mapLocs, Region.rename, hb R' (by simp [LocExpr.bareRegions])]
    | advTags l K => simp [LocExpr.mapLocs, RegRen.loc_self (hl l (by simp [LocExpr.locs]))]
    | after t => simp [LocExpr.mapLocs, LTy.mapLoc_self (RegRen.loc_self (hl t.loc (by simp [LocExpr.locs])))]
    | advField l K j t =>
      simp [LocExpr.mapLocs, RegRen.loc_self (hl l (by simp [LocExpr.locs])),
        LTy.mapLoc_self (RegRen.loc_self (hl t.loc (by simp [LocExpr.locs])))]

theorem RegRen.aenv_self {A : AEnv} (h : R ∉ A.regionsOcc) : RegRen.aenv R Rf A = A :=
  mapKeys_self (fun r hr => by
    have : r ≠ R := fun he => h (he ▸ hr)
    simp [Region.rename, this]) (fun _ _ _ => rfl)

theorem RegRen.aenv_insertUnstarted {A : AEnv} (hR : R ∉ A.regionsOcc) (hRf : Rf ∉ A.regionsOcc)
    (hne : R ≠ Rf) : RegRen.aenv R Rf (A.insertUnstarted R) = A.insertUnstarted Rf := by
  have hA : ∀ r, (A r).isSome → r ≠ Rf := fun r hr he => hRf (he ▸ hr)
  rw [AEnv.insertUnstarted, RegRen.aenv_update hA hne, RegRen.aenv_self hR]
  simp [AEnv.insertUnstarted, Region.rename]

end Self

/-! ### lem:preservation-lr -/

/-- The allocation environment lem:preservation-lr fixes:
`A` extended by `R_f ↦ φ` when `R` occurs in `e`, and `A` itself otherwise. -/
def lrA (A : AEnv) (R Rf : Region) (e : Expr) : AEnv :=
  if R ∈ e.regions then A.insertUnstarted Rf else A

theorem insertUnstarted_eq_restore (A : AEnv) (R : Region) : A.insertUnstarted R = A.restoreSet {R} := by
  funext r; by_cases h : r = R <;> simp [AEnv.insertUnstarted, AEnv.restoreSet, h, Function.update_of_ne]

/-- Where `R` does not occur in `e`, `A_o ∖ R` and `A_oρ` hold the same value at
every key but `R_f`. -/
theorem lr_key_eq {Ao : AEnv} {R Rf : Region} (hAoRf : ∀ r, (Ao r).isSome → r ≠ Rf) (hRRf : R ≠ Rf)
    {m : Region} (hm : m ≠ Rf) : Ao.remove R m = RegRen.aenv R Rf Ao m := by
  by_cases hmR : m = R
  · subst hmR
    rw [AEnv.remove, Function.update_self]
    symm
    cases h : RegRen.aenv m Rf Ao m with
    | none => rfl
    | some s =>
      obtain ⟨r, -, hr⟩ := (RegRen.aenv_eq_some hAoRf).1 h
      simp only [Region.rename] at hr
      split at hr
      · exact absurd hr.symm hRRf
      · rename_i h'; exact absurd hr h'
  · rw [AEnv.remove, Function.update_of_ne hmR]
    have := RegRen.aenv_apply (R := R) hAoRf hm
    rw [show Region.rename R Rf m = m by simp [Region.rename, hmR]] at this
    exact this.symm

/-- The cone clause at lr's non-occurring case: `A_o ∖ R` observes as `A_oρ`
everywhere but at `R_f`, where it observes nothing (the exemption the clause
states for D-LetRegion). -/
theorem lr_cone_remove {Θ' : Theta} {Ao : AEnv} {R Rf : Region} (hAoRf : ∀ r, (Ao r).isSome → r ≠ Rf)
    (hRRf : R ≠ Rf) (q : Pos) :
    (∀ o, AObs DD Θ' (Ao.remove R) q o ↔ AObs DD Θ' (RegRen.aenv R Rf Ao) q o) ∨
      (q.region = Rf ∧ ∀ o, ¬ AObs DD Θ' (Ao.remove R) q o) := by
  by_cases hq : q.region = Rf
  · refine Or.inr ⟨hq, fun o h => ?_⟩
    obtain ⟨-, ⟨h, -⟩ | ⟨F, L, h, -⟩⟩ := h <;>
    · rw [AEnv.remove, Function.update_of_ne (hq ▸ hRRf.symm : q.region ≠ R)] at h
      exact hAoRf _ (by simp [h]) hq
  · refine Or.inl fun o => ?_
    simp only [AObs, lr_key_eq hAoRf hRRf hq]

/-- The clauses of the D-LetRegion package that do not depend on which case
built item rp:typing's derivation: given that derivation (its output
consumable set `U_oρ ∪ V`, `V` the revealed members at `R_f`), `A''` (the
input's, or its `R_f ↦ φ` extension where `R` occurs in `e`) and the facts
about `A'''` its case supplies. -/
theorem lr_core (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {R : Region} {τr : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letregion R τr e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.letregion R τr e))
    (hset : DischargedAgainst N Ntgt Utgt)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.letregion R τr e)))
    (hsb : SinglyBound (.letregion R τr e) FD b.L b.R)
    {Rf : Region} (hfresh : FreshRegionDyn FD Θ S M (.letregion R τr e) Rf)
    (hWF : Rf ∉ (F.fill (.letregion R τr e)).regions)
    (hfreshR : RegionFreshEnvs R Γ Sg C A N U)
    {A'' A''' : AEnv} {V : LocSet} (hA'' : A'' = A ∨ (A'' = A.insertUnstarted Rf ∧ R ∈ e.regions))
    (D'' : HasType DD FD (Function.update Θ Rf (some τr)) ⟨Γ, Sg, C, A'', N, U, A''',
      (Renaming.region R Rf).locSet No, (Renaming.region R Rf).locSet Uo ∪ V, RegRen.expr R Rf e,
      (Renaming.region R Rf).lty t⟩)
    (hV : ∀ l ∈ V, l.pos.region = Rf ∧ l.pos.path = [] ∧ l.atom ∈ (Expr.letregion R τr e).atoms)
    (hUo : ∀ l ∈ Uo, l.pos.region ≠ R ∧ l.pos.region ≠ Rf)
    (hAoRf : (Renaming.region R Rf).aenv Ao Rf = none)
    (hag₁ : ∀ ρ₀, (∃ l ∈ (Renaming.region R Rf).locSet No, l.pos = ρ₀) →
      AgreeAt (DD := DD) (Function.update Θ Rf (some τr)) A''' ((Renaming.region R Rf).aenv Ao) ρ₀)
    (hag₂ : ∀ R', (A R').isSome →
      AgreeAt (DD := DD) (Function.update Θ Rf (some τr)) A''' ((Renaming.region R Rf).aenv Ao) ⟨R', []⟩)
    (hent : ∀ R' F π a, A''' R' = some (.started F) → F π = some a →
      a ∈ TEnv.atoms Γ ∨ a ∈ LocSet.atoms Sg ∨ a ∈ CEnv.atoms C ∨ a ∈ AEnv.atoms A ∨
        a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U ∨ a ∈ (Expr.letregion R τr e).atoms ∨ a ∈ ([] : List Atom))
    (hcone : ∀ q, ObsEq DD (Function.update Θ Rf (some τr)) A''' ((Renaming.region R Rf).aenv Ao) q ∨
      q.region = Rf)
    (hnew : ∀ R', (A''' R').isSome → (Renaming.region R Rf).aenv Ao R' = none → R' = Rf ∧
      ∀ F π a, A''' R' = some (.started F) → F π = some a → a ∈ (Expr.letregion R τr e).atoms) :
    ReductPackageAt b Θ _ D Ntgt Utgt S M (Function.update Θ Rf (some τr)) S M (RegRen.expr R Rf e) F .hole
      (.letregion R τr e) (RegRen.expr R Rf e) (.letRegion Θ S M R τr e Rf hfresh (hsb.openRegion_eq Rf).symm) Sg C A'' N U A''' V D'' := by
  set Θ'' := Function.update Θ Rf (some τr)
  obtain ⟨hwl, hwfd, hswf, hadq⟩ := hinv
  have hΘRf : Θ Rf = none := hfresh.2.2.2.2
  have hle : ThetaLe Θ Θ'' := fun r τ' hr => by
    have : r ≠ Rf := fun he => by rw [he, hΘRf] at hr; cases hr
    simp [Θ'', Function.update_of_ne this, hr]
  have hRfe : Rf ∉ e.regions := fun h => hfresh.2.2.1 (Expr.regions_letregion h)
  have hRRf : R ≠ Rf := fun h => hfresh.2.2.1 (h ▸ by simp [Expr.regions, Expr.bareRegions])
  have hfRf : RegionFreshEnvs Rf Γ Sg C A N U :=
    (lem_env_in_config (S := S) hgr).2.1 Rf ⟨hfresh.1, hfresh.2.1, hWF, hfresh.2.2.2.1⟩
  -- coverage of the runtime state and the components, for lem:world-weaken
  have hcov := hadq.1
  have hMc : ∀ l, (M l).isSome → (Θ l.pos.region).isSome := fun l hl =>
    hcov _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, by simp [invScope], ⟨l, hl, rfl⟩⟩)))))))
  have hAc : ∀ r, (A r).isSome → (Θ r).isSome := fun r hr =>
    hcov _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], hr⟩))))
  have hNc : ∀ l ∈ N, (Θ l.pos.region).isSome := fun l hl =>
    hcov _ (Or.inr (Or.inl ⟨N, by simp [invScope], ⟨l, hl, rfl⟩⟩))
  have hUc : ∀ l ∈ U, (Θ l.pos.region).isSome := fun l hl =>
    hcov _ (Or.inr (Or.inl ⟨U, by simp [invScope], ⟨l, hl, rfl⟩⟩))
  -- `ρ` fixes the five input components other than `A`
  have hSgρ : (Renaming.region R Rf).locSet Sg = Sg :=
    RegRen.locSet_self fun l hl he => hfreshR.2.1 ⟨l, hl, he⟩
  have hNρ : (Renaming.region R Rf).locSet N = N :=
    RegRen.locSet_self fun l hl he => hfreshR.2.2.2.2.1 ⟨l, hl, he⟩
  have hUρ : (Renaming.region R Rf).locSet U = U :=
    RegRen.locSet_self fun l hl he => hfreshR.2.2.2.2.2 ⟨l, hl, he⟩
  have hCρ : (Renaming.region R Rf).cenv C = C := RegRen.cenv_self hfreshR.2.2.1
  have hAρ : (Renaming.region R Rf).aenv A = A := RegRen.aenv_self hfreshR.2.2.2.1
  have hUoρ : (Renaming.region R Rf).locSet Uo = Uo := RegRen.locSet_self fun l hl => (hUo l hl).1
  -- `A''`: its location observations are `A`'s, and its keys are `A`'s and at most `R_f`
  have hARf : A Rf = none := by
    cases h : A Rf with
    | none => rfl
    | some s => exact absurd (by simp [AEnv.regionsOcc, h]) hfRf.2.2.2.1
  have hobs : ∀ q E, AObs DD Θ'' A'' q (.loc E) ↔ AObs DD Θ'' A q (.loc E) := by
    intro q E
    rcases hA'' with rfl | ⟨rfl, -⟩
    · rfl
    · rw [insertUnstarted_eq_restore]
      exact aobs_restore_loc (by simpa using hARf)
  have hkeys'' : ∀ r, (A'' r).isSome → (A r).isSome ∨ r = Rf := by
    intro r hr
    rcases hA'' with rfl | ⟨rfl, -⟩
    · exact Or.inl hr
    · by_cases h : r = Rf
      · exact Or.inr h
      · left; simpa [AEnv.insertUnstarted, Function.update_of_ne h] using hr
  -- `e''`'s names
  have hreg'' : (RegRen.expr R Rf e).regions = e.regions.map (Equiv.swap R Rf) := RegRen.expr_regions e hRfe
  have hwhole : ∀ r ∈ (Expr.letregion R τr e).regions, r = R ∨ r ∈ e.regions := by
    intro r hr
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.mem_append,
      List.mem_cons] at hr
    rcases hr with hr | hr | hr
    · exact Or.inr (List.mem_append_left _ hr)
    · exact Or.inl hr
    · exact Or.inr (List.mem_append_right _ hr)
  have hin'' : ∀ r ∈ e.regions, r ≠ R → r ∈ (RegRen.expr R Rf e).regions := by
    intro r hr hrR
    have hrRf : r ≠ Rf := fun he => hRfe (he ▸ hr)
    rw [hreg'']; exact List.mem_map.2 ⟨r, hr, Equiv.swap_apply_of_ne_of_ne hrR hrRf⟩
  have hatoms'' : (RegRen.expr R Rf e).atoms = (Expr.letregion R τr e).atoms := by
    rw [RegRen.expr_atoms]; simp [Expr.atoms, Expr.locs]
  have hbR : Rf ≠ b.R := by
    intro he
    obtain ⟨τb, hτb⟩ := Option.isSome_iff_exists.1 (hadq.2.1 b (by simp [invScope]))
    rw [← he, hΘRf] at hτb; cases hτb
  have hRfF : Rf ∉ funsRegions FD := hfresh.2.2.2.1
  simp only [ReductPackageAt, BStep.renaming]
  refine ⟨hle, fun l hl => ⟨by simp [BStep.lrFresh, (hV l hl).1], (hV l hl).2.1⟩, ?uoff, ?settled,
    ?grounded, SinglyBound.letRegion hsb hRfe hRfF hbR, ?inv, by rw [hSgρ], fun l le h => by rwa [hCρ] at h,
    ?newkey, hag₁, hag₂, hent, fun R' hR' => by simp only [BStep.lrFresh, List.mem_singleton] at hR'; subst hR'; exact hAoRf,
    fun q => (hcone q).elim Or.inl fun h => Or.inr (Or.inl (by simp [BStep.lrFresh, h])),
    fun _ _ h => by simp [BStep.callOut] at h, ?pend, ?fwd, ?loc⟩
  case uoff =>
    rw [hUoρ]; intro l hl; simpa [BStep.lrFresh] using (hUo l hl).2
  case settled =>
    refine ⟨?_, fun l hl => ?_⟩
    · ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hz ⟨z', hz', he⟩
      by_cases hr : z'.pos.region = R
      · -- the image stands at `R_f`, which `N` does not name
        have : z.pos.region = Rf := by
          rw [← he]; simp [Renaming.loc, RegRen.loc, RegRen.pos, Region.rename, hr]
        exact hfRf.2.2.2.2.1 ⟨z, hz, this⟩
      · have : z = z' := by rw [← he]; exact RegRen.loc_self hr
        subst this
        exact (Set.eq_empty_iff_forall_notMem.1 hset.1 z) ⟨hz, hz'⟩
    · rcases hl with ⟨l', hl', he⟩ | hl
      · rw [← he]; exact hset.2 l' hl'
      · exact (hV l hl).2.1
  case grounded =>
    have hsp := Grounded.split F (RegRen.expr R Rf e) hgr
    refine ⟨fun a ha => ?_, fun r hr => ?_⟩
    · have ha' : a ∈ Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U := by
        rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
        · refine Or.inl (Or.inl (Or.inr ?_))
          rcases hA'' with rfl | ⟨rfl, -⟩
          · exact ha
          · exact AEnv.atoms_insertUnstarted ha
        · exact Or.inl (Or.inr ha)
        · exact Or.inr ha
      rcases hsp.1 a ha' with ((h | h) | h) | ⟨h, -⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Ctx.atoms_fill' F (by show a ∈ (RegRen.expr R Rf e).atoms; rw [hatoms'']; exact h)))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · have hold : ∀ r, r ∈ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪
          LocSet.regions N ∪ LocSet.regions U → r ≠ R := by
        intro r h
        rcases h with ((((h | h) | h) | h) | h) | h
        · exact fun he => hfreshR.1 (he ▸ h)
        · exact fun he => hfreshR.2.1 (he ▸ h)
        · exact fun he => hfreshR.2.2.1 (he ▸ h)
        · exact fun he => hfreshR.2.2.2.1 (he ▸ h)
        · exact fun he => hfreshR.2.2.2.2.1 (he ▸ h)
        · exact fun he => hfreshR.2.2.2.2.2 (he ▸ h)
      have hfrom : ∀ r, r ∈ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪
          LocSet.regions N ∪ LocSet.regions U →
          r ∈ M.regions ∪ {x | x ∈ (F.fill (RegRen.expr R Rf e)).regions} ∪ {x | x ∈ funsRegions FD} := by
        intro r h
        rcases hsp.2 r h with ((h' | h') | h') | ⟨h', -⟩
        · exact Or.inl (Or.inl h')
        · rcases hwhole r h' with he | he
          · exact absurd he (hold r h)
          · exact Or.inl (Or.inr (Ctx.regions_fill' F (hin'' r he (hold r h))))
        · exact Or.inr h'
        · exact Or.inl (Or.inr h')
      rcases hr with ((((h | h) | h) | h) | h) | h
      · exact hfrom r (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact hfrom r (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact hfrom r (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · rcases hkeys'' r h with h | rfl
        · exact hfrom r (Or.inl (Or.inl (Or.inr h)))
        · rcases hA'' with rfl | ⟨-, hRe⟩
          · exact absurd h hfRf.2.2.2.1
          · refine Or.inl (Or.inr (Ctx.regions_fill' F ?_))
            show _ ∈ (RegRen.expr R _ e).regions
            rw [hreg'']; exact List.mem_map.2 ⟨R, hRe, Equiv.swap_apply_left R _⟩
      · exact hfrom r (Or.inl (Or.inr h))
      · exact hfrom r (Or.inr h)
  case inv =>
    have hswf'' : StoreWF DD Θ'' Sg C A N U M S := StoreWF.worldWeaken hle hMc hAc hNc hUc hswf
    refine ⟨by rw [allocPos_eq hle hMc]; exact hwl, hwfd, ?_, ?_⟩
    · rcases hA'' with rfl | ⟨rfl, -⟩
      · exact hswf''
      · rw [insertUnstarted_eq_restore]
        refine lem_inert_restore hswf'' (by simpa using hARf) ?_
        intro r hr Lx π _ hd
        simp only [Finset.mem_singleton] at hr; subst hr
        rw [mdef_eq hle hMc] at hd
        exact hfresh.2.1 (MDef.names hd).2
    · exact Adequate.letRegion hadq hΘRf hRRf hRfe hRfF hkeys''
  case newkey =>
    intro l le h h'
    rw [hCρ] at h'
    rw [h'] at h; cases h
  case pend =>
    intro DB DB'' h h''
    simp only [Ctx.depth, DNode.descendLet, Option.some.injEq] at h h''
    subst h h''
    rfl
  case fwd =>
    intro n ev hn hev
    rw [List.getElem?_eq_none hn] at hev; cases hev
  case loc =>
    rw [hSgρ, hNρ, hUρ, hCρ, hAρ]
    refine ⟨fun l hl => ⟨Or.inl (hV l hl).2.2, Or.inr (by simp [BStep.freshRegions, (hV l hl).1])⟩,
      fun l' h h' => absurd h h', fun l' h h' => absurd h h', fun l' h h' => absurd h h',
      fun l' le h h' => ?_, fun r h h' => ?_, fun ρ₀ l₁ l₂ h₁ h₂ hne => ?_,
      fun ρ₀ l₁ l₂ h₁ h₂ hne => ?_, fun r h h' => ?_⟩
    · rw [h'] at h; cases h
    · -- the one new region key is `R_f`, which this contraction freshens, with no atom
      rcases hkeys'' r h with h₀ | rfl
      · rw [Option.isSome_iff_exists] at h₀; obtain ⟨s, hs⟩ := h₀; rw [hs] at h'; cases h'
      · refine ⟨Or.inr (by simp [BStep.freshRegions]), fun F π a hF _ => ?_⟩
        rcases hA'' with rfl | ⟨rfl, -⟩
        · rw [hARf] at hF; cases hF
        · simp [AEnv.insertUnstarted] at hF
    · exact absurd (Obs.loc.inj (AObs.functional ((hobs ρ₀ l₁).1 h₁) h₂)) hne
    · -- off `R_f` the two observe alike; at `R_f`, `A_oρ` has no key
      rcases hcone ρ₀ with h | h
      · exact absurd (Obs.loc.inj (AObs.functional ((h _).1 h₁) h₂)) hne
      · obtain ⟨-, ⟨h', -⟩ | ⟨F, a, h', -, -⟩⟩ := h₂ <;> rw [h, hAoRf] at h' <;> cases h'
    · -- the revealed region `R_f`, with the atoms the body writes there
      obtain ⟨rfl, hat⟩ := hnew r h h'
      exact ⟨Or.inr (by simp [BStep.freshRegions]), fun F π a hF hFa => Or.inl (hat F π a hF hFa)⟩

/-! ### The observations of `A ∖ R` -/

theorem AObs.of_remove {A : AEnv} {R : Region} {q : Pos} {o : Obs} (h : AObs DD Θ (A.remove R) q o) :
    q.region ≠ R ∧ AObs DD Θ A q o := by
  have hq : q.region ≠ R := by
    intro he
    obtain ⟨-, ⟨h', -⟩ | ⟨F, a, h', -⟩⟩ := h <;> simp [AEnv.remove, he] at h'
  refine ⟨hq, ?_⟩
  obtain ⟨hp, h'⟩ := h
  simp only [AEnv.remove, Function.update_of_ne hq] at h'
  exact ⟨hp, h'⟩

theorem AObs.to_remove {A : AEnv} {R : Region} {q : Pos} {o : Obs} (h : AObs DD Θ A q o)
    (hq : q.region ≠ R) : AObs DD Θ (A.remove R) q o := by
  obtain ⟨hp, h'⟩ := h
  refine ⟨hp, ?_⟩
  simpa only [AEnv.remove, Function.update_of_ne hq] using h'

/-- The configuration's `Sorts` carried to the D-LetRegion reduct's input
components: `Θ'' = Θ[R_f ↦ τ]` finite, `M` of its sort at `Θ''`
(lem:world-weaken), `A''` finite and of its sort (the `φ` key adds no family). -/
theorem lr_sorts {Sg : LocSet} {C : CEnv} {A A'' : AEnv} {N U : LocSet} {M : MEnv} {Rf : Region} {τ : Ty}
    (hle : ThetaLe Θ (Function.update Θ Rf (some τ)))
    (hA'' : A'' = A ∨ A'' = A.insertUnstarted Rf) :
    Sorts DD Θ Sg C A N U M → Sorts DD (Function.update Θ Rf (some τ)) Sg C A'' N U M := by
  rintro ⟨hΘ, hM, hSg, hC, hA, hN, hU, hAw⟩
  have hins : ∀ {X : Region → Option AState}, {r | (X r).isSome}.Finite →
      {r | ((Function.update X Rf (some .unstarted)) r).isSome}.Finite := fun hX =>
    (hX.insert Rf).subset fun r hr => by
      by_cases h : r = Rf
      · exact Or.inl h
      · exact Or.inr (by simpa [Function.update_of_ne h] using hr)
  refine ⟨?_, MEnv.WF.worldWeaken hle hM, hSg, hC, ?_, hN, hU, ?_⟩
  · refine (Set.Finite.insert Rf hΘ).subset fun r hr => ?_
    by_cases h : r = Rf
    · exact Or.inl h
    · exact Or.inr (by simpa [Function.update_of_ne h] using hr)
  · rcases hA'' with rfl | rfl
    · exact hA
    · exact hins hA
  · rcases hA'' with rfl | rfl
    · exact AEnv.WF.worldWeaken hle hAw
    · exact (AEnv.WF.worldWeaken hle hAw).insertUnstarted Rf

/-- lem:preservation-lr (Preservation: D-LetRegion). At
`D_step` deriving `letregion R : τ in e`, under lem:preservation-lv's
configuration hypotheses, contracting by D-LetRegion with `R_f` fresh for `S`,
`M`, the lifted term, the declarations and `dom Θ`: the reduct package holds
with `ρ` the region renaming `R ↦ R_f` and `A'' = lrA A R R_f e` (`A` extended
by `R_f ↦ φ` when `R` occurs in `e`, `A` otherwise); `Σ'', C'', N'', U''` are
`Σ, C, N, U`.
`R`'s
type is the annotation `τ` (T-LetRegion reads the body at `Θ[R ↦ τ]`, with
`R ∉ dom Θ`), and the package carries the revealed members `V`: the body's
consumable members at `R`, renamed to `R_f` (masked from the redex's output
`U_o`), so rp:typing's output is `U_oρ ∪ V`; `A'''` is the body's output
renamed, which observes `R_f`'s final state where `A_oρ` has no key. Where `R`
occurs in `e` item rp:typing's derivation is lem:subst-reg's on the body,
strengthened off `R`; where it does not, the body strengthened off `R`
(its outputs are then the redex's) carried to `Θ''` by lem:world-weaken, with
`V = ∅` and `A''' = A_o`. -/
theorem lem_preservation_lr (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {R : Region} {τr : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letregion R τr e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.letregion R τr e))
    (hset : DischargedAgainst N Ntgt Utgt)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.letregion R τr e)))
    (_hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.letregion R τr e) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete)
    (hsort : AEnv.WF DD Θ Droot.1.A)
    (Rf : Region) (hfresh : FreshRegionDyn FD Θ S M (.letregion R τr e) Rf)
    (hWF : Rf ∉ (F.fill (.letregion R τr e)).regions) :
    ∃ (A''' : AEnv) (V : LocSet) (D'' : HasType DD FD (Function.update Θ Rf (some τr)) ⟨Γ, Sg, C,
        lrA A R Rf e, N, U, A''', (Renaming.region R Rf).locSet No, (Renaming.region R Rf).locSet Uo ∪ V,
        RegRen.expr R Rf e, (Renaming.region R Rf).lty t⟩),
      CasePackage b Θ _ D Ntgt Utgt S M (Function.update Θ Rf (some τr)) S M (RegRen.expr R Rf e) F .hole
        (.letregion R τr e) (RegRen.expr R Rf e) (.letRegion Θ S M R τr e Rf hfresh (hsb.openRegion_eq Rf).symm) Sg C (lrA A R Rf e) N U
        A''' V D'' := by
  have hccD : D.ClauseComplete := Rooted.cc hrt hcc
  replace hsort : AEnv.WF DD Θ A := Rooted.awf hrt hsort
  have hAo : AEnv.WF DD Θ Ao := D.awf_out hccD hsort
  -- definedness of `A_o` where item rp:aenv reads it (as in lem:preservation-lv)
  have hNpaths : ∀ l ∈ N, RegPath DD Θ l.pos.region l.pos.path := by
    intro l hl
    obtain ⟨c, ⟨π₀, π₁, τR, τ₀, c₀, -, hp, hθ, ht, hpo, -⟩, -⟩ := hinv.2.2.1.nursery l hl
    exact ⟨τR, hθ, hp ▸ PathOf.append ht hpo⟩
  have hNo : ∀ l ∈ No, ∃ o, AObs DD Θ Ao l.pos o := fun l hl =>
    ((cor_rooted_nursery_keyed hrt hcc).2.2 hsort).2 l hl (D.pending_paths hccD hNpaths l hl)
  have hkeys : ∀ R', (A R').isSome → ∃ o, AObs DD Θ Ao ⟨R', []⟩ o := by
    intro R' hR'
    have hθ : (Θ R').isSome :=
      hinv.2.2.2.1 R' (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], hR'⟩))))
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hθ
    exact AObs.defined (D.awf_out hccD hsort) ((lem_aenv_domain_grows D hccD).1 hR') ⟨τ, hτ, .nil τ⟩
  have hout := lem_output_atoms D hccD
  have hent₀ : ∀ R' F π a, Ao R' = some (.started F) → F π = some a →
      a ∈ TEnv.atoms Γ ∨ a ∈ LocSet.atoms Sg ∨ a ∈ CEnv.atoms C ∨ a ∈ AEnv.atoms A ∨
        a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U ∨ a ∈ (Expr.letregion R τr e).atoms ∨
          a ∈ ([] : List Atom) := by
    intro R' F π a hR hF
    rcases hout (Or.inl (Or.inl ⟨R', F, π, hR, hF⟩)) with ((((((h | h) | h) | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hΘRf : Θ Rf = none := hfresh.2.2.2.2
  have hle : ThetaLe Θ (Function.update Θ Rf (some τr)) := fun r τ' hr => by
    have : r ≠ Rf := fun he => by rw [he, hΘRf] at hr; cases hr
    simp [Function.update_of_ne this, hr]
  have hRfe : Rf ∉ e.regions := fun h => hfresh.2.2.1 (Expr.regions_letregion h)
  have hRRf : R ≠ Rf := fun h => hfresh.2.2.1 (h ▸ by simp [Expr.regions, Expr.bareRegions])
  have hfRf : RegionFreshEnvs Rf Γ Sg C A N U :=
    (lem_env_in_config (S := S) hgr).2.1 Rf ⟨hfresh.1, hfresh.2.1, hWF, hfresh.2.2.2.1⟩
  have hARf : A Rf = none := by
    cases h : A Rf with
    | none => rfl
    | some s => exact absurd (by simp [AEnv.regionsOcc, h]) hfRf.2.2.2.1
  cases D with
  | tRegion _ _ _ _ _ _ Ab _ Ub _ _ _ _ hdom hfreshR D₁ hne hNR hUR =>
  have hcc₁ : D₁.ClauseComplete := hccD
  have hAR : A R = none := by
    cases h : A R with
    | none => rfl
    | some s => exact absurd (by simp [AEnv.regionsOcc, h]) hfreshR.2.2.2.1
  -- the body's names stand off `R_f`
  have hin : ∀ r ∈ InputRegions Γ Sg C (A.insertUnstarted R) N U e.regions, r ≠ Rf := by
    intro r h he; subst he
    rcases h with ((((((h | h) | h) | h) | h) | h) | h)
    · exact hfRf.1 h
    · exact hfRf.2.1 h
    · exact hfRf.2.2.1 h
    · rcases AEnv.regionsOcc_update h with h | h
      · exact hfRf.2.2.2.1 h
      · exact hRRf (Set.mem_singleton_iff.1 h).symm
    · exact hfRf.2.2.2.2.1 h
    · exact hfRf.2.2.2.2.2 h
    · exact hRfe h
  have hAbRf : ∀ r, (Ab r).isSome → r ≠ Rf := fun r hr =>
    hin r ((D₁.outputNames hcc₁).1 (Or.inl (Or.inl (Or.inl hr))))
  have hNoRf : ∀ l ∈ No, l.pos.region ≠ Rf := fun l hl =>
    hin _ ((D₁.outputNames hcc₁).1 (Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))))
  have hUbRf : ∀ l ∈ Ub, l.pos.region ≠ Rf := fun l hl =>
    hin _ ((D₁.outputNames hcc₁).1 (Or.inl (Or.inr ⟨l, hl, rfl⟩)))
  -- `A_o = A_b ∖ R` names no `R`, so `ρ` fixes it, and it keys no `R_f`
  have hρAo : (Renaming.region R Rf).aenv (Ab.remove R) = Ab.remove R :=
    RegRen.aenv_self (by simp [AEnv.regionsOcc, AEnv.remove])
  have hAoRf' : (Ab.remove R) Rf = none := by
    rw [AEnv.remove, Function.update_of_ne hRRf.symm]
    cases h : Ab Rf with
    | none => rfl
    | some s => exact absurd rfl (hAbRf Rf (by simp [h]))
  have hAoRf : (Renaming.region R Rf).aenv (Ab.remove R) Rf = none := by rw [hρAo]; exact hAoRf'
  have hUo : ∀ l ∈ {l | l ∈ Ub ∧ l.pos.region ≠ R}, l.pos.region ≠ R ∧ l.pos.region ≠ Rf :=
    fun l hl => ⟨hl.2, hUbRf l hl.1⟩
  have hNoρ : (Renaming.region R Rf).locSet No = No := RegRen.locSet_self hNR
  have hent : ∀ R' F π a, (Ab.remove R) R' = some (.started F) → F π = some a → _ := hent₀
  have hagAo : ∀ q, q.region ≠ Rf → (∃ o, AObs DD Θ (Ab.remove R) q o) →
      AgreeAt (DD := DD) (Function.update Θ Rf (some τr)) (Ab.remove R)
        ((Renaming.region R Rf).aenv (Ab.remove R)) q := by
    rintro q - ⟨o, ho⟩
    rw [hρAo]; exact ⟨o, ho.weaken hle, ho.weaken hle⟩
  by_cases hRe : R ∈ e.regions
  · -- `R` occurs in `e`: lem:subst-reg on the body, then strengthening off `R`
    have hA'' : lrA A R Rf e = A.insertUnstarted Rf := by simp [lrA, hRe]
    rw [hA'']
    have hfd : RegRen.FreshD Rf (DNode.e _ _ D₁) := by
      refine DNode.freshD_of Rf _ hcc₁ fun h => ?_
      exact hin Rf (D₁.regionsIn_inputs hcc₁ h) rfl
    obtain ⟨D₂, -⟩ := D₁.substReg R Rf hfd
    have hJ : RegRen.judg R Rf ⟨Γ, Sg, C, A.insertUnstarted R, N, U, Ab, No, Ub, e, t⟩ =
        ⟨Γ, Sg, C, A.insertUnstarted Rf, N, U, RegRen.aenv R Rf Ab, (Renaming.region R Rf).locSet No,
          (Renaming.region R Rf).locSet Ub, RegRen.expr R Rf e, (Renaming.region R Rf).lty t⟩ := by
      simp only [RegRen.judg]
      rw [RegRen.tenv_self hfreshR.1, RegRen.cenv_self hfreshR.2.2.1,
        RegRen.aenv_insertUnstarted hfreshR.2.2.2.1 hfRf.2.2.2.1 hRRf,
        RegRen.locSet_self (fun l hl he => hfreshR.2.1 ⟨l, hl, he⟩),
        RegRen.locSet_self (fun l hl he => hfreshR.2.2.2.2.1 ⟨l, hl, he⟩),
        RegRen.locSet_self (fun l hl he => hfreshR.2.2.2.2.2 ⟨l, hl, he⟩)]
      rfl
    have D₂' := D₂.cast hJ
    -- `Θ''` agrees with `RegRen.theta R R_f Θ[R ↦ τ]` off `R`
    have hθ'' : ∀ r ∉ ({R} : Set Region),
        Function.update Θ Rf (some τr) r = RegRen.theta R Rf (Function.update Θ R (some τr)) r := by
      intro r hr
      simp only [Set.mem_singleton_iff] at hr
      by_cases hrRf : r = Rf
      · subst hrRf; simp [RegRen.theta]
      · simp [RegRen.theta, Function.update_of_ne hrRf, Function.update_of_ne hr]
    have hRe'' : R ∉ (RegRen.expr R Rf e).regions := by
      rw [RegRen.expr_regions e hRfe]
      intro h
      obtain ⟨r, hr, he⟩ := List.mem_map.1 h
      have : r = Rf := by
        have := congrArg (Equiv.swap R Rf) he
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hRfe (this ▸ hr)
    have hrenR : ∀ r, Region.rename R Rf r ≠ R := by
      intro r h; simp only [Region.rename] at h; split_ifs at h with h' <;> [exact hRRf h.symm; exact h' h]
    have hA'''R : RegRen.aenv R Rf Ab R = none := by
      cases h : RegRen.aenv R Rf Ab R with
      | none => rfl
      | some s =>
        obtain ⟨r, -, hr⟩ := (RegRen.aenv_eq_some hAbRf).1 h
        exact absurd hr (hrenR r)
    obtain ⟨D₃⟩ := RegionAlloc.strengthen_aux D₂' (Function.update Θ Rf (some τr)) {R}
      (A.insertUnstarted Rf) U (RegRen.aenv R Rf Ab) ((Renaming.region R Rf).locSet Ub) hθ''
      (fun r hr => by rw [Set.mem_singleton_iff.1 hr]; exact hRe'')
      (fun r hr l hl he => hfreshR.2.1 ⟨l, hl, he.trans (Set.mem_singleton_iff.1 hr)⟩)
      (fun r => ⟨fun hr => by
          rw [Set.mem_singleton_iff.1 hr]
          simp [AEnv.insertUnstarted, Function.update_of_ne hRRf, hAR], fun _ => rfl⟩)
      (fun l => ⟨fun h => ⟨h, fun hr => hfreshR.2.2.2.2.2 ⟨l, h, hr⟩⟩, fun h => h.1⟩)
      (fun r => ⟨fun hr => by rw [Set.mem_singleton_iff.1 hr]; exact hA'''R, fun _ => rfl⟩)
      (fun l => ⟨fun h => ⟨h, by
          obtain ⟨l', -, rfl⟩ := h
          exact hrenR _⟩, fun h => h.1⟩)
    -- `U_bρ` splits into `U_oρ` and the revealed members `V` at `R_f`
    set V : LocSet := {l | l ∈ (Renaming.region R Rf).locSet Ub ∧ l.pos.region = Rf} with hVdef
    have hsplit : (Renaming.region R Rf).locSet Ub =
        (Renaming.region R Rf).locSet {l | l ∈ Ub ∧ l.pos.region ≠ R} ∪ V := by
      ext l
      constructor
      · rintro ⟨l', hl', rfl⟩
        by_cases hr : l'.pos.region = R
        · right
          exact ⟨⟨l', hl', rfl⟩, by simp [Renaming.loc, RegRen.loc, RegRen.pos, Region.rename, hr]⟩
        · exact Or.inl ⟨l', ⟨hl', hr⟩, rfl⟩
      · rintro (⟨l', hl', rfl⟩ | h)
        · exact ⟨l', hl'.1, rfl⟩
        · exact h.1
    let D'' : HasType DD FD (Function.update Θ Rf (some τr)) ⟨Γ, Sg, C, A.insertUnstarted Rf, N, U,
        RegRen.aenv R Rf Ab, (Renaming.region R Rf).locSet No,
        (Renaming.region R Rf).locSet {l | l ∈ Ub ∧ l.pos.region ≠ R} ∪ V, RegRen.expr R Rf e,
        (Renaming.region R Rf).lty t⟩ := D₃.cast (by rw [← hsplit])
    -- the families of `A_b` at `R` hold atoms the body names
    have hfamR : FamIn Ab R {a | ∃ l ∈ e.locs, l.atom = a} := by
      have h0 : FamIn (A.insertUnstarted R) R ∅ := fun F π a h => by simp [AEnv.insertUnstarted] at h
      exact (D₁.famCensus hcc₁ R ∅ h0).mono (by rintro a (h | h); exact h.elim; exact h)
    have hlocAt : ∀ {a : Atom}, (∃ l ∈ e.locs, l.atom = a) → a ∈ (Expr.letregion R τr e).atoms := by
      rintro a ⟨l, hl, rfl⟩
      simp only [Expr.atoms, Expr.locs, locAtoms]; exact List.mem_map_of_mem hl
    -- the renamed body output agrees with `A_b ∖ R` off `R_f`
    have hval : ∀ r, r ≠ Rf → RegRen.aenv R Rf Ab r = (Ab.remove R) r := by
      intro r hr
      by_cases hrR : r = R
      · subst hrR; rw [hA'''R]; simp [AEnv.remove]
      · rw [AEnv.remove, Function.update_of_ne hrR]
        have := RegRen.aenv_apply (R := R) hAbRf hr
        rwa [show Region.rename R Rf r = r by simp [Region.rename, hrR]] at this
    have hobsA : ∀ q, q.region ≠ Rf → ∀ o, AObs DD (Function.update Θ Rf (some τr)) (RegRen.aenv R Rf Ab) q o ↔
        AObs DD (Function.update Θ Rf (some τr)) (Ab.remove R) q o :=
      fun q hq o => aobs_congr_A (hval _ hq) o
    -- `A'''`'s families: at `R_f` the body's own at `R`; elsewhere `A_o`'s
    have hfam : ∀ R' F, RegRen.aenv R Rf Ab R' = some (.started F) →
        (R' = Rf ∧ ∀ π a, F π = some a → a ∈ (Expr.letregion R τr e).atoms) ∨
          (R' ≠ Rf ∧ (Ab.remove R) R' = some (.started F)) := by
      intro R' F h
      obtain ⟨r, hr, hre⟩ := (RegRen.aenv_eq_some hAbRf).1 h
      by_cases hrR : r = R
      · subst hrR
        refine Or.inl ⟨by simpa [Region.rename] using hre.symm, fun π a hF => hlocAt (hfamR F π a hr hF)⟩
      · have hr' : R' = r := by simpa [Region.rename, hrR] using hre.symm
        subst hr'
        refine Or.inr ⟨hAbRf _ (by simp [hr]), ?_⟩
        rw [AEnv.remove, Function.update_of_ne hrR]; exact hr
    have hs₂ : AEnv.WF DD (Function.update Θ Rf (some τr)) (RegRen.aenv R Rf Ab) := by
      have hAbwf : AEnv.WF DD (Function.update Θ R (some τr)) Ab :=
        D₁.awf_out hcc₁ (hsort.insertUnstarted_ext R τr)
      have hAbRf' : Ab Rf = none := by
        cases h : Ab Rf with
        | none => rfl
        | some s => exact absurd rfl (hAbRf Rf (by simp [h]))
      have hw := hAbwf.regRen (R := R) hAbRf'
      intro R' F hR'
      obtain ⟨τ, hτ, hp⟩ := hw R' F hR'
      have hR'R : R' ≠ R := fun he => by rw [he, hA'''R] at hR'; cases hR'
      exact ⟨τ, by rw [hθ'' R' (by simpa using hR'R)]; exact hτ, hp⟩
    refine ⟨RegRen.aenv R Rf Ab, V, D'', lr_core b _ hinv hset hgr hsb hfresh hWF hfreshR
      (Or.inr ⟨rfl, hRe⟩) D'' ?_ hUo hAoRf ?_ ?_ ?_ ?_ ?_,
      (AEnv.WF.worldWeaken hle hsort).insertUnstarted Rf, hs₂, lr_sorts hle (Or.inr rfl)⟩
    · -- the revealed members: at `R_f`, roots, on atoms the body names
      rintro l ⟨⟨l', hl', rfl⟩, hlr⟩
      have hl'R : l'.pos.region = R := by
        by_contra h
        have : (Renaming.region R Rf).loc l' = l' := RegRen.loc_self h
        rw [this] at hlr; exact hUbRf l' hl' hlr
      refine ⟨hlr, hUR l' hl' hl'R, ?_⟩
      rcases D₁.uCensus hcc₁ l' hl' with h | h
      · exact absurd ⟨l', h, hl'R⟩ hfreshR.2.2.2.2.2
      · exact hlocAt ⟨l', h, rfl⟩
    · rintro ρ₀ ⟨l, ⟨l', hl', rfl⟩, rfl⟩
      have hl'ρ : (Renaming.region R Rf).loc l' = l' := RegRen.loc_self (hNR l' hl')
      rw [hl'ρ]
      obtain ⟨o, ho⟩ := hNo l' hl'
      obtain ⟨o', h₁, h₂⟩ := hagAo _ (hNoRf l' hl') ⟨o, ho⟩
      exact ⟨o', (hobsA _ (hNoRf l' hl') o').2 h₁, h₂⟩
    · intro R' hR'
      have hR'Rf : R' ≠ Rf := fun he => by rw [he, hARf] at hR'; cases hR'
      obtain ⟨o', h₁, h₂⟩ := hagAo ⟨R', []⟩ hR'Rf (hkeys R' hR')
      exact ⟨o', (hobsA _ hR'Rf o').2 h₁, h₂⟩
    · intro R' F π a hR hF
      rcases hfam R' F hR with ⟨-, hat⟩ | ⟨-, hR''⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hat π a hF)))))))
      · exact hent₀ R' F π a hR'' hF
    · intro q
      by_cases hq : q.region = Rf
      · exact Or.inr hq
      · left; intro o; rw [hρAo]; exact hobsA q hq o
    · intro R' hR' hR'o
      rw [hρAo] at hR'o
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hR'
      have hRf : R' = Rf := by
        by_contra hne'
        rw [hval R' hne', hR'o] at hs; cases hs
      refine ⟨hRf, fun F π a hF hFa => ?_⟩
      rcases hfam R' F hF with ⟨-, hat⟩ | ⟨hne', -⟩
      · exact hat π a hFa
      · exact absurd hRf hne'
  · -- `R` does not occur in `e`: the body strengthened off `R`, then lem:world-weaken
    have hA'' : lrA A R Rf e = A := by simp [lrA, hRe]
    rw [hA'']
    obtain ⟨D₃⟩ := RegionAlloc.strengthen_aux D₁ Θ {R} A U (Ab.remove R) {l | l ∈ Ub ∧ l.pos.region ≠ R}
      (fun r hr => by
        simp only [Set.mem_singleton_iff] at hr
        simp [Function.update_of_ne hr])
      (fun r hr => by rw [Set.mem_singleton_iff.1 hr]; exact hRe)
      (fun r hr l hl he => hfreshR.2.1 ⟨l, hl, he.trans (Set.mem_singleton_iff.1 hr)⟩)
      (fun r => ⟨fun hr => by rw [Set.mem_singleton_iff.1 hr]; exact hAR, fun hr => by
          simp [AEnv.insertUnstarted, Function.update_of_ne (show r ≠ R by simpa using hr)]⟩)
      (fun l => ⟨fun h => ⟨h, fun hr => hfreshR.2.2.2.2.2 ⟨l, h, hr⟩⟩, fun h => h.1⟩)
      (fun r => ⟨fun hr => by rw [Set.mem_singleton_iff.1 hr]; simp [AEnv.remove], fun hr => by
          simp [AEnv.remove, Function.update_of_ne (show r ≠ R by simpa using hr)]⟩)
      (fun l => ⟨fun h => h, fun h => h⟩)
    obtain ⟨D₄, -⟩ := HasType.worldWeaken hle D₃ (fun r hr hr' hb => by
      have hrRf : r = Rf := by
        by_contra h; simp [Function.update_of_ne h, hr] at hr'
      exact hRfe (hrRf ▸ Expr.regionBinders_mem_regions hb))
    have hUoρ : (Renaming.region R Rf).locSet {l | l ∈ Ub ∧ l.pos.region ≠ R} =
        {l | l ∈ Ub ∧ l.pos.region ≠ R} := RegRen.locSet_self fun l hl => hl.2
    have heρ : RegRen.expr R Rf e = e := RegRen.expr_self hRe
    have htρ : (Renaming.region R Rf).lty t = t := LTy.mapLoc_self (RegRen.loc_self (Ne.symm hne))
    let D'' : HasType DD FD (Function.update Θ Rf (some τr)) ⟨Γ, Sg, C, A, N, U, Ab.remove R,
        (Renaming.region R Rf).locSet No, (Renaming.region R Rf).locSet {l | l ∈ Ub ∧ l.pos.region ≠ R} ∪ ∅,
        RegRen.expr R Rf e, (Renaming.region R Rf).lty t⟩ :=
      D₄.cast (by rw [hNoρ, hUoρ, heρ, htρ, Set.union_empty])
    refine ⟨Ab.remove R, ∅, D'', lr_core b _ hinv hset hgr hsb hfresh hWF hfreshR (Or.inl rfl) D''
      (fun l hl => hl.elim) hUo hAoRf ?_ ?_ hent₀ (fun q => Or.inl fun o => by rw [hρAo]) ?_,
      AEnv.WF.worldWeaken hle hsort, AEnv.WF.worldWeaken hle hAo, lr_sorts hle (Or.inl rfl)⟩
    · rintro ρ₀ ⟨l, hl, rfl⟩
      rw [hNoρ] at hl
      exact hagAo _ (hNoRf l hl) (hNo l hl)
    · intro R' hR'
      have hR'Rf : R' ≠ Rf := fun he => by rw [he, hARf] at hR'; cases hR'
      exact hagAo ⟨R', []⟩ hR'Rf (hkeys R' hR')
    · intro R' hR' hR'o
      rw [hρAo] at hR'o
      rw [hR'o] at hR'; cases hR'

/-- lem:preservation-lr in the form the document states it (some `Σ'', C'',
N'', U'', A'''` and derivation, with `A''` fixed). Fixing `A''` to `A`
extended by `R_f ↦ φ` unconditionally is refuted
(`Findings.PreservationLR.Statement`).
The package carries the revealed set `V`. -/
theorem lem_preservation_lr_package (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {Ao : AEnv} {No Uo : LocSet} {R : Region} {τr : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letregion R τr e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.letregion R τr e))
    (hset : DischargedAgainst N Ntgt Utgt)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.letregion R τr e)))
    (hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.letregion R τr e) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete)
    (hsort : AEnv.WF DD Θ Droot.1.A)
    (Rf : Region) (hfresh : FreshRegionDyn FD Θ S M (.letregion R τr e) Rf)
    (hWF : Rf ∉ (F.fill (.letregion R τr e)).regions) :
    ∃ (Sg'' : LocSet) (C'' : CEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet)
      (D'' : HasType DD FD (Function.update Θ Rf (some τr))
        ⟨Γ, Sg'', C'', lrA A R Rf e, N'', U'', A''',
          (BStep.letRegion (DD := DD) (FD := FD) (whole := .letregion R τr e) Θ S M R τr e Rf
            hfresh (hsb.openRegion_eq Rf).symm).renaming.locSet No,
          (BStep.letRegion (DD := DD) (FD := FD) (whole := .letregion R τr e) Θ S M R τr e Rf
            hfresh (hsb.openRegion_eq Rf).symm).renaming.locSet Uo ∪ V,
          RegRen.expr R Rf e,
          (BStep.letRegion (DD := DD) (FD := FD) (whole := .letregion R τr e) Θ S M R τr e Rf
            hfresh (hsb.openRegion_eq Rf).symm).renaming.lty t⟩),
      ReductPackageAt b Θ _ D Ntgt Utgt S M (Function.update Θ Rf (some τr)) S M (RegRen.expr R Rf e)
        F .hole (.letregion R τr e) (RegRen.expr R Rf e) (.letRegion Θ S M R τr e Rf hfresh (hsb.openRegion_eq Rf).symm)
        Sg'' C'' (lrA A R Rf e) N'' U'' A''' V D'' :=
  let ⟨A''', V, D'', h⟩ := lem_preservation_lr b D hinv hset hgr hΓ hsb hrt hcc hsort Rf hfresh hWF
  ⟨Sg, C, N, U, A''', V, D'', h.1⟩

end SoCal
