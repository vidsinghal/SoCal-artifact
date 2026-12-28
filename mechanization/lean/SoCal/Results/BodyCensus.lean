/-
The census of a function body that binds regions (a function body may contain
`letregion` and `start`).

* An unstarted key of an output allocation environment is unstarted in the
  input (`HasType.unstarted_out`): no rule makes a key unstarted except
  T-LetRegion, whose own key is masked at its conclusion.
* A region a subject starts, or binds, is unstarted in the input or bound by
  the subject (`HasType.bare_bound`). A body's input allocation environment
  `{R ↦ F_L}` has no unstarted key, so every bare region of a body (and of
  its Freshen image) is one of its `letregion` binders (`funOk_bare_bound`).
* The census (`HasType.namedB`): at a clause-complete derivation whose inputs
  name only `NA ∪ BA` atoms and `NR` regions, whose atom binders are in `BA`
  and whose bare regions are in `BR`, every location of the subject and the
  result location name only `NA ∪ BA` atoms and `NR ∪ BR` regions. It is
  `HasType.named` (Results/ChainNames), which asks for no bare region at all,
  read with the subject's own regions allowed.
-/
import SoCal.Results.ChainNames
import SoCal.Results.SubstFreshRegion

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Unstarted keys -/

/-- An output's unstarted key is the input's. -/
theorem HasType.unstarted_out {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ R, J.A' R = some .unstarted → J.A R = some .unstarted := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ R, J.A' R = some .unstarted → J.A R = some .unstarted)
    (motive_2 := fun Θ J D => D.ClauseComplete → ∀ R, J.A' R = some .unstarted → J.A R = some .unstarted)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; assumption
  case tLoc => intros; assumption
  case tApp => intros; assumption
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R h
    exact ih₁ hcc.1 R (ih₂ hcc.2 R h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R h
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hcc.1
    exact ihp ⟨0, h0⟩ (hcc.2.2 _) R h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc R' h
    have h' := ih hcc R' h
    by_cases hR : R' = R
    · subst hR; simp [AEnv.start] at h'
    · simpa [AEnv.start, Function.update_of_ne hR] using h'
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc R' h
    have h' := ih hcc R' h
    by_cases hR : R' = ρ.region
    · subst hR; simp [AEnv.set] at h'
    · simpa [AEnv.set, Function.update_of_ne hR] using h'
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF
      D ih hcc R' h
    have h' := ih hcc R' h
    by_cases hR : R' = ρ.region
    · subst hR; simp [AEnv.set] at h'
    · simpa [AEnv.set, Function.update_of_ne hR] using h'
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc R' h
    have h' := ih hcc R' h
    by_cases hR : R' = ρ.region
    · subst hR; simp [AEnv.set] at h'
    · simpa [AEnv.set, Function.update_of_ne hR] using h'
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc R' h
    by_cases hR' : R' = ρ.region
    · subst hR'; simp [AEnv.set] at h
    · simpa [AEnv.set, Function.update_of_ne hR'] using h
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc R' h
    by_cases hR : R' = R
    · subst hR; simp [AEnv.remove] at h
    · simp only [AEnv.remove, Function.update_of_ne hR] at h
      have h' := ih hcc R' h
      simpa [AEnv.insertUnstarted, Function.update_of_ne hR] using h'
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc
    exact ih hcc

theorem Pat.listBare_mem' : ∀ {ps : List Pat} {r : Region}, r ∈ Pat.listBareRegions ps →
    ∃ i : Fin ps.length, r ∈ ps[i].bareRegions
  | [], _, h => by simp [Pat.listBareRegions] at h
  | p :: ps, r, h => by
    simp only [Pat.listBareRegions, List.mem_append] at h
    rcases h with h | h
    · exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · obtain ⟨i, hi⟩ := Pat.listBare_mem' h
      exact ⟨⟨i.1 + 1, by simp⟩, by simpa using hi⟩

/-- A region a subject names bare (a `start` form's, or a binder) is unstarted
in the input or bound by the subject. -/
theorem HasType.bare_bound {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ r ∈ J.e.bareRegions, J.A r = some .unstarted ∨ r ∈ J.e.boundRegions := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete →
      ∀ r ∈ J.e.bareRegions, J.A r = some .unstarted ∨ r ∈ J.e.boundRegions)
    (motive_2 := fun Θ J D => D.ClauseComplete →
      ∀ r ∈ J.pat.bareRegions, J.A r = some .unstarted ∨ r ∈ J.pat.regionBinders.map Prod.fst)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; simp_all [Expr.bareRegions]
  case tLoc => intros; simp_all [Expr.bareRegions]
  case tData => intros; simp_all [Expr.bareRegions]
  case tApp => intros; simp_all [Expr.bareRegions]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc r hr
    simp only [Expr.bareRegions, List.mem_append] at hr
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append]
    rcases hr with hr | hr
    · rcases ih₁ hcc.1 r hr with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases ih₂ hcc.2 r hr with h | h
      · exact Or.inl (D₁.unstarted_out hcc.1 r h)
      · exact Or.inr (Or.inr h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc r hr
    simp only [Expr.bareRegions] at hr
    obtain ⟨i, hi⟩ := Pat.listBare_mem' hr
    rcases ihp i (hcc.2.2 i) r hi with h | h
    · exact Or.inl h
    · right
      simp only [Expr.boundRegions, Expr.regionBinders]
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact List.mem_map_of_mem (Pat.mem_listRegionBinders.2 ⟨_, List.getElem_mem i.2, hx⟩)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc r hr
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | hr
    · rcases hA.2 with ⟨h, -⟩ | ⟨F, L', -, -, h⟩
      · exact Or.inl h
      · cases h
    · rcases ih hcc r hr with h | h
      · by_cases hR : r = R
        · subst hR; simp [AEnv.start] at h
        · exact Or.inl (by simpa [AEnv.start, Function.update_of_ne hR] using h)
      · exact Or.inr (by simpa [Expr.boundRegions, Expr.regionBinders] using h)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc r hr
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hr
    rcases ih hcc r hr with h | h
    · by_cases hR : r = ρ.region
      · subst hR; simp [AEnv.set] at h
      · exact Or.inl (by simpa [AEnv.set, Function.update_of_ne hR] using h)
    · exact Or.inr (by simpa [Expr.boundRegions, Expr.regionBinders] using h)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF
      D ih hcc r hr
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hr
    rcases ih hcc r hr with h | h
    · by_cases hR : r = ρ.region
      · subst hR; simp [AEnv.set] at h
      · exact Or.inl (by simpa [AEnv.set, Function.update_of_ne hR] using h)
    · exact Or.inr (by simpa [Expr.boundRegions, Expr.regionBinders] using h)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc r hr
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hr
    rcases ih hcc r hr with h | h
    · by_cases hR : r = ρ.region
      · subst hR; simp [AEnv.set] at h
      · exact Or.inl (by simpa [AEnv.set, Function.update_of_ne hR] using h)
    · exact Or.inr (by simpa [Expr.boundRegions, Expr.regionBinders] using h)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc r hr
    simp only [Expr.bareRegions, List.mem_cons] at hr
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons]
    rcases hr with rfl | hr
    · exact Or.inr (Or.inl rfl)
    · rcases ih hcc r hr with h | h
      · by_cases hR : r = R
        · exact Or.inr (Or.inl hR)
        · exact Or.inl (by simpa [AEnv.insertUnstarted, Function.update_of_ne hR] using h)
      · exact Or.inr (Or.inr h)
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc r hr
    rcases ih hcc r (by simpa [Pat.bareRegions] using hr) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Pat.regionBinders, Expr.boundRegions] using h)

/-- An input with no unstarted key: every bare region of the subject is one of
its binders. -/
theorem HasType.bare_sub_bound {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hA : ∀ R, J.A R ≠ some .unstarted) : ∀ r ∈ J.e.bareRegions, r ∈ J.e.boundRegions := fun r hr =>
  (D.bare_bound hcc r hr).resolve_left (hA r)

theorem bootA_ne_unstarted (R : Region) (L : Atom) (R' : Region) :
    bootA DD Θ R L R' ≠ some .unstarted := by
  simp only [bootA]; split_ifs <;> simp

/-! ### The census with bare regions -/

/-- `HasType.named_out` (Results/ChainNames) with the subject's bare regions
among `NR` in place of none. -/
theorem HasType.named_outB {NA BA : Set Atom} {NR : Set Region} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hbare : ∀ r ∈ J.e.bareRegions, r ∈ NR)
    (hin : NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U) (he : ∀ l ∈ J.e.locs, LocNamed NA BA NR l)
    {Γ' : TEnv} {Sg' : LocSet} (hΓ' : ∀ a ∈ Γ'.atoms, a ∈ J.Γ.atoms ∨ a ∈ NA ∨ a ∈ BA)
    (hSg' : ∀ a ∈ LocSet.atoms Sg', a ∈ J.Sg.atoms ∨ a ∈ NA ∨ a ∈ BA)
    (hΓr : ∀ R ∈ Γ'.regions, R ∈ J.Γ.regions ∨ R ∈ NR) (hSgr : ∀ R ∈ LocSet.regions Sg', R ∈ J.Sg.regions ∨ R ∈ NR) :
    NamedIn NA BA NR Γ' Sg' J.C J.A' J.N' J.U' := by
  have hout := lem_output_atoms D hcc
  have hreg := (D.outputNames hcc).1
  have hloca : ∀ a ∈ locAtoms J.e.locs, a ∈ NA ∨ a ∈ BA := by
    intro a ha; obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha; exact (he l hl).1
  have hInA : ∀ a ∈ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs, a ∈ NA ∨ a ∈ BA := by
    rintro a ((((((h | h) | h) | h) | h) | h) | h)
    · exact hin.atomOf (Or.inl h)
    · exact hin.atomOf (Or.inr (Or.inl h))
    · exact hin.atomOf (Or.inr (Or.inr (Or.inl h)))
    · exact hin.atomOf (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact hin.atomOf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact hin.atomOf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact hloca a h
  have hInR : ∀ R ∈ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions, R ∈ NR := by
    rintro R ((((((h | h) | h) | h) | h) | h) | h)
    · exact hin.2 (InputRegions.inΓ h)
    · exact hin.2 (InputRegions.inSg h)
    · exact hin.2 (InputRegions.inC h)
    · exact hin.2 (InputRegions.inA h)
    · exact hin.2 (InputRegions.inN h)
    · exact hin.2 (InputRegions.inU h)
    · simp only [Expr.regions, locRegions, Set.mem_setOf_eq, List.mem_append, List.mem_map] at h
      rcases h with ⟨l, hl, rfl⟩ | h
      · exact (he l hl).2
      · exact hbare R h
  refine ⟨fun a ha => ?_, fun R hR => ?_⟩
  · rcases EnvAtoms.elim ha with h | h | h | h | h | h
    · rcases hΓ' a h with h' | h'
      · exact hin.atomOf (Or.inl h')
      · exact h'
    · rcases hSg' a h with h' | h'
      · exact hin.atomOf (Or.inr (Or.inl h'))
      · exact h'
    · exact hin.atomOf (Or.inr (Or.inr (Or.inl h)))
    · exact hInA a (hout (Or.inl (Or.inl h)))
    · exact hInA a (hout (Or.inl (Or.inr h)))
    · exact hInA a (hout (Or.inr h))
  · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
    · rcases hΓr R h with h' | h'
      · exact hin.2 (InputRegions.inΓ h')
      · exact h'
    · rcases hSgr R h with h' | h'
      · exact hin.2 (InputRegions.inSg h')
      · exact h'
    · exact hin.2 (InputRegions.inC h)
    · exact hInR R (hreg (Or.inl (Or.inl (Or.inl h))))
    · exact hInR R (hreg (Or.inl (Or.inl (Or.inr h))))
    · exact hInR R (hreg (Or.inl (Or.inr h)))
    · simp at h


theorem HasType.namedB {NA BA : Set Atom} {NR : Set Region} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hbare : ∀ r ∈ J.e.bareRegions, r ∈ NR)
    (hB : ∀ a ∈ J.e.atomBinders.map Prod.fst, a ∈ BA)
    (hin : NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U) :
    ∀ l, (l ∈ J.e.locs ∨ l = J.t.loc) → LocNamed NA BA NR l := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → (∀ r ∈ J.e.bareRegions, r ∈ NR) →
      (∀ a ∈ J.e.atomBinders.map Prod.fst, a ∈ BA) → NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U →
      ∀ l, (l ∈ J.e.locs ∨ l = J.t.loc) → LocNamed NA BA NR l)
    (motive_2 := fun Θ J D => D.ClauseComplete → (∀ r ∈ J.pat.bareRegions, r ∈ NR) →
      (∀ a ∈ J.pat.atomBinders.map Prod.fst, a ∈ BA) → NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U →
      J.scrut.loc.pos.region ∈ NR →
      ∀ l, (l ∈ J.pat.locs ∨ l = J.t.loc) → LocNamed NA BA NR l)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc hbare hB hin
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ _ _ hin l' hl'
    rcases hl' with h | rfl
    · simp [Expr.locs, Val.locs] at h
    · exact hin.sg hS
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ _ _ hin l' hl'
    rcases hl' with h | rfl
    · simp only [Expr.locs, Val.locs, List.mem_singleton] at h; subst h; exact hin.sg hS
    · exact hin.sg hS
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hbare hB hin l' hl'
    have hb₁ : ∀ r ∈ e₁.bareRegions, r ∈ NR := fun r h => hbare r (by simp [Expr.bareRegions, h])
    have hb₂ : ∀ r ∈ e₂.bareRegions, r ∈ NR := fun r h => hbare r (by simp [Expr.bareRegions, h])
    simp only [Expr.atomBinders, List.map_append, List.mem_append] at hB
    have h₁ := ih₁ hcc.1 hb₁ (fun a h => hB a (Or.inl h)) hin
    have hl := h₁ l (Or.inr rfl)
    have hin₂ : NamedIn NA BA NR (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A' N' U' :=
      D₁.named_outB hcc.1 hb₁ hin (fun m hm => h₁ m (Or.inl hm))
        (fun a ha => (TEnv.atoms_update ha).elim Or.inl
          (fun h => Or.inr (by rw [Set.mem_singleton_iff.1 h]; exact hl.1)))
        (fun a ha => (LocSet.atoms_union ha).elim Or.inl
          (fun ⟨m, hm, he⟩ => Or.inr (by rw [← he, Set.mem_singleton_iff.1 hm]; exact hl.1)))
        (fun R hR => (TEnv.regions_update hR).elim Or.inl
          (fun h => Or.inr (by rw [Set.mem_singleton_iff.1 h]; exact hl.2)))
        (fun R hR => (LocSet.regions_union hR).elim Or.inl
          (fun ⟨m, hm, he⟩ => Or.inr (by rw [← he, Set.mem_singleton_iff.1 hm]; exact hl.2)))
    have h₂ := ih₂ hcc.2 hb₂ (fun a h => hB a (Or.inr h)) hin₂
    simp only [Expr.locs, List.mem_cons, List.mem_append] at hl'
    rcases hl' with (rfl | h | h) | rfl
    · exact hl
    · exact h₁ l' (Or.inl h)
    · exact h₂ l' (Or.inl h)
    · exact h₂ _ (Or.inr rfl)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hbare hB hin l' hl'
    obtain ⟨hne, hccv, hcl⟩ := hcc
    simp only [Expr.atomBinders] at hB
    obtain ⟨-, -, -, hS, -⟩ := Dv.val_facts rfl
    have hsc : ls.pos.region ∈ NR := (hin.sg hS).2
    have hcl' : ∀ i : Fin pats.length, ∀ m, (m ∈ pats[i].locs ∨ m = t.loc) → LocNamed NA BA NR m :=
      fun i => ihp i (hcl i) (fun R hR => hbare R (by
          simp only [Expr.bareRegions]; exact Pat.bareRegions_sub_list (List.getElem_mem i.2) hR))
        (fun a h => hB a (by
          obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 h
          exact List.mem_map.2 ⟨ab, Pat.mem_listAtomBinders_iff'.2 ⟨_, List.getElem_mem i.2, hab⟩, rfl⟩))
        hin hsc
    simp only [Expr.locs, List.mem_append] at hl'
    rcases hl' with (h | h) | rfl
    · exact Dv.val_named rfl hin l' (Or.inl h)
    · obtain ⟨p, hp, hlp⟩ := Pat.mem_listLocs_iff.1 h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact hcl' ⟨i, hi⟩ l' (Or.inl hlp)
    · exact hcl' ⟨0, List.length_pos_of_ne_nil hne⟩ _ (Or.inr rfl)
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hbare hB
      hin hsc l' hl'
    simp only [Pat.bareRegions] at hbare
    simp only [Pat.atomBinders, List.map_append, List.mem_append, List.map_map] at hB
    have hbs : ∀ b ∈ bs, LocNamed NA BA NR b.2.loc := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      refine ⟨Or.inr (hB _ (Or.inl (List.mem_map.2 ⟨bs[i], List.getElem_mem hi, rfl⟩))), ?_⟩
      rw [(hbind i hi (hn ▸ hi)).2]
      split_ifs <;> exact hsc
    have hin' : NamedIn NA BA NR (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h
        · rcases TEnv.atoms_extend h with h | ⟨b, hb, rfl⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr (hbs b hb).1
        · rcases LocSet.atoms_union h with h | ⟨m, ⟨b, hb, rfl⟩, rfl⟩
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr (hbs b hb).1
        · exact Or.inl (Or.inr (Or.inr h))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · rcases TEnv.regions_extend h with h | ⟨b, hb, rfl⟩
          · exact Or.inl (InputRegions.inΓ h)
          · exact Or.inr (hbs b hb).2
        · rcases LocSet.regions_union h with h | ⟨m, ⟨b, hb, rfl⟩, rfl⟩
          · exact Or.inl (InputRegions.inSg h)
          · exact Or.inr (hbs b hb).2
        · exact Or.inl (InputRegions.inC h)
        · exact Or.inl (InputRegions.inA h)
        · exact Or.inl (InputRegions.inN h)
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare (fun a h => hB a (Or.inr h)) hin'
    simp only [Pat.locs, List.mem_append, List.mem_map] at hl'
    rcases hl' with (⟨b, hb, rfl⟩ | h) | rfl
    · exact hbs b hb
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb R' τ e t hA hτ hfresh hN'' hres D ih hcc hbare hB hin l' hl'
    have hR' : R' ∈ NR := hbare R' (by simp [Expr.bareRegions, LocExpr.bareRegions])
    have hbare' : ∀ r ∈ e.bareRegions, r ∈ NR := fun r h => hbare r (by
      simp [Expr.bareRegions, LocExpr.bareRegions, h])
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hLb : Lb ∈ NA ∨ Lb ∈ BA := Or.inr (hB Lb (Or.inl rfl))
    have hin' : NamedIn NA BA NR Γ Sg (Function.update C (Loc.root Lb R') (some (.start R' τ)))
        (A.start DD Θ R' Lb) (N ∪ rootFamily DD Θ Lb R') U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases CEnv.atoms_update h with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · rw [h]; exact Or.inr hLb
          · simp [LocExpr.locs, locAtoms] at h
        · rcases AEnv.atoms_start h with h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hLb
        · rcases LocSet.atoms_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · rw [hm.1]; exact Or.inr hLb
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (InputRegions.inΓ h)
        · exact Or.inl (InputRegions.inSg h)
        · rcases CEnv.regions_update h with h | h | h | h
          · exact Or.inl (InputRegions.inC h)
          · rw [h]; exact Or.inr hR'
          · simp [LocExpr.locs, locRegions] at h
          · simp only [LocExpr.bareRegions, List.mem_singleton] at h; rw [h]; exact Or.inr hR'
        · rcases AEnv.regionsOcc_update h with h | h
          · exact Or.inl (InputRegions.inA h)
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hR'
        · rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (InputRegions.inN h)
          · rw [hm.2.1]; exact Or.inr hR'
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare' (fun a h => hB a (Or.inr h)) hin'
    simp only [Expr.locs, List.mem_cons, List.mem_append, LocExpr.locs, List.not_mem_nil, false_or] at hl'
    rcases hl' with (rfl | h) | rfl
    · exact ⟨hLb, hR'⟩
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs G e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hbare hB hin l' hl'
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hbare
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hLb : Lb ∈ NA ∨ Lb ∈ BA := Or.inr (hB Lb (Or.inl rfl))
    have hρ : ρ.region ∈ NR := hin.keyed (by simp [hF])
    have hL' := hin.n hN
    have hin' : NamedIn NA BA NR Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)))
        (A.set ρ.region (.started (famDescUpdate DD Θ G ρ.region ρ.path Lb)))
        ((N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases CEnv.atoms_update h with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · rw [h]; exact Or.inr hLb
          · simp only [LocExpr.locs, locAtoms, List.map_cons, List.map_nil, List.mem_singleton] at h
            rw [h]; exact Or.inr hL'.1
        · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hLb
        · rcases LocSet.atoms_union (LocSet.atoms_mono Set.sdiff_subset h) with h | ⟨m, hm, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · rw [hm.1]; exact Or.inr hLb
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (InputRegions.inΓ h)
        · exact Or.inl (InputRegions.inSg h)
        · rcases CEnv.regions_update h with h | h | h | h
          · exact Or.inl (InputRegions.inC h)
          · rw [h]; exact Or.inr hρ
          · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_singleton] at h
            rw [h]; exact Or.inr hL'.2
          · simp [LocExpr.bareRegions] at h
        · rcases AEnv.regionsOcc_set_of h with h | h
          · exact Or.inl (InputRegions.inA h)
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hρ
        · rcases LocSet.regions_union (LocSet.regions_mono Set.sdiff_subset h) with h | ⟨m, hm, rfl⟩
          · exact Or.inl (InputRegions.inN h)
          · rw [hm.2.1]; exact Or.inr hρ
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare (fun a h => hB a (Or.inr h)) hin'
    simp only [Expr.locs, List.mem_cons, List.mem_append, LocExpr.locs, List.not_mem_nil,
      or_false] at hl'
    rcases hl' with (rfl | rfl | h) | rfl
    · exact ⟨hLb, hρ⟩
    · exact hL'
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' G e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hbare hB hin l' hl'
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hbare
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hLb : Lb ∈ NA ∨ Lb ∈ BA := Or.inr (hB Lb (Or.inl rfl))
    have hρ : ρ.region ∈ NR := hin.keyed (by simp [hF])
    have hL' := hin.n hN
    have hL₀ := hin.sg hS
    have hin' : NamedIn NA BA NR Γ Sg
        (Function.update C ⟨Lb, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)))
        (A.set ρ.region (.started (famUpdate G ρ.path Lb))) (N ∪ {⟨Lb, ρ⟩}) U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases CEnv.atoms_update h with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · rw [h]; exact Or.inr hLb
          · simp only [LocExpr.locs, locAtoms, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · exact Or.inr hL'.1
            · exact Or.inr hL₀.1
        · rcases AEnv.atoms_set hF famUpdate_values h with h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hLb
        · rcases LocSet.atoms_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · rw [Set.mem_singleton_iff.1 hm]; exact Or.inr hLb
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (InputRegions.inΓ h)
        · exact Or.inl (InputRegions.inSg h)
        · rcases CEnv.regions_update h with h | h | h | h
          · exact Or.inl (InputRegions.inC h)
          · rw [h]; exact Or.inr hρ
          · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · exact Or.inr hL'.2
            · exact Or.inr hL₀.2
          · simp [LocExpr.bareRegions] at h
        · rcases AEnv.regionsOcc_set_of h with h | h
          · exact Or.inl (InputRegions.inA h)
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hρ
        · rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (InputRegions.inN h)
          · rw [Set.mem_singleton_iff.1 hm]; exact Or.inr hρ
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare (fun a h => hB a (Or.inr h)) hin'
    simp only [Expr.locs, List.mem_cons, List.mem_append, LocExpr.locs, List.not_mem_nil, or_false] at hl'
    rcases hl' with (rfl | (rfl | rfl) | h) | rfl
    · exact ⟨hLb, hρ⟩
    · exact hL'
    · exact hL₀
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' ρ τR τ' G e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hbare hB hin l' hl'
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hbare
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hLb : Lb ∈ NA ∨ Lb ∈ BA := Or.inr (hB Lb (Or.inl rfl))
    have hρ : ρ.region ∈ NR := hin.keyed (by simp [hF])
    have hL' := hin.sg hS
    have hin' : NamedIn NA BA NR Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)))
        (A.set ρ.region (.started (famDescUpdate DD Θ G ρ.region ρ.path Lb)))
        (N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases CEnv.atoms_update h with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · rw [h]; exact Or.inr hLb
          · simp only [LocExpr.locs, locAtoms, List.map_cons, List.map_nil, List.mem_singleton] at h
            rw [h]; exact Or.inr hL'.1
        · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hLb
        · rcases LocSet.atoms_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · rw [hm.1]; exact Or.inr hLb
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (InputRegions.inΓ h)
        · exact Or.inl (InputRegions.inSg h)
        · rcases CEnv.regions_update h with h | h | h | h
          · exact Or.inl (InputRegions.inC h)
          · rw [h]; exact Or.inr hρ
          · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_singleton] at h
            rw [h]; exact Or.inr hL'.2
          · simp [LocExpr.bareRegions] at h
        · rcases AEnv.regionsOcc_set_of h with h | h
          · exact Or.inl (InputRegions.inA h)
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hρ
        · rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (InputRegions.inN h)
          · rw [hm.2.1]; exact Or.inr hρ
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare (fun a h => hB a (Or.inr h)) hin'
    simp only [Expr.locs, List.mem_cons, List.mem_append, LocExpr.locs, List.not_mem_nil,
      or_false] at hl'
    rcases hl' with (rfl | rfl | h) | rfl
    · exact ⟨hLb, hρ⟩
    · exact hL'
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' G hK hR hτ hn hl₀ hfac htags hafter hNd hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc hbare hB hin l' hl'
    have hmf := numFactored_le τs τ
    have hval : ∀ v ∈ vs, ∀ m ∈ v.locs, LocNamed NA BA NR m := by
      intro v hv m hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hk' : vs[k] = vs.getD k (.var ⟨0⟩) := by simp [List.getD_eq_getElem?_getD, hk]
      by_cases hkm : k < numFactored τs τ
      · exact (Dfac ⟨k, hkm⟩).val_named rfl hin m (Or.inl (by rw [← hk']; exact hm))
      · have hk2 : k - numFactored τs τ < τs.length - numFactored τs τ := by omega
        have := (Dself ⟨k - numFactored τs τ, hk2⟩).val_named rfl hin m (Or.inl (by
          simp only [Expr.locs]
          have : numFactored τs τ + (k - numFactored τs τ) = k := by omega
          rw [this, ← hk']; exact hm))
        exact this
    simp only [Expr.locs, List.mem_cons, List.mem_flatMap] at hl'
    rcases hl' with (rfl | ⟨v, hv, hm⟩) | rfl
    · exact hin.n hNd
    · exact hval v hv l' hm
    · exact hin.n hNd
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih hcc hbare hB hin l' hl'
    have hlo := hin.n hN
    simp only [Expr.locs, List.mem_append, List.mem_flatMap] at hl'
    rcases hl' with (h | ⟨v, hv, hm⟩) | rfl
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
      by_cases hkn : k < vs.length
      · have := (Dargs ⟨k, hkn⟩).val_named rfl hin _ (Or.inr rfl)
        simpa [List.getD_eq_getElem?_getD, hk] using this
      · have hkeq : k = vs.length := by omega
        subst hkeq
        rw [List.getElem?_eq_getElem hk] at hout
        rw [Option.some.inj hout]; exact hlo
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact (Dargs ⟨k, hk⟩).val_named rfl hin l' (Or.inl hm)
    · exact hlo
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc hbare hB hin l' hl'
    have hR : R ∈ NR := hbare R (by simp [Expr.bareRegions])
    have hbare' : ∀ r ∈ e.bareRegions, r ∈ NR := fun r h => hbare r (by simp [Expr.bareRegions, h])
    have hin' : NamedIn NA BA NR Γ Sg C (A.insertUnstarted R) N U := by
      refine hin.to (fun a ha => ?_) (fun R' hR' => ?_)
      · rcases ha with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (AEnv.atoms_insertUnstarted_sub A R h)))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases hR' with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (InputRegions.inΓ h)
        · exact Or.inl (InputRegions.inSg h)
        · exact Or.inl (InputRegions.inC h)
        · rcases AEnv.regionsOcc_update h with h | h
          · exact Or.inl (InputRegions.inA h)
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hR
        · exact Or.inl (InputRegions.inN h)
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare' hB hin'
    simp only [Expr.locs] at hl'
    rcases hl' with h | rfl
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)


/-! ### The freshened body -/

theorem NamedIn.mono_R {NA BA : Set Atom} {NR NR' : Set Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} (h : NamedIn NA BA NR Γ Sg C A N U) (hR : NR ⊆ NR') :
    NamedIn NA BA NR' Γ Sg C A N U := ⟨h.1, h.2.trans hR⟩

/-- The freshened-body region census: at a derivation of `Freshen(e)`
whose input allocation environment has no unstarted key (a `⊢fun` body's
`{R ↦ F_L}`), every bare region of `Freshen(e)` is one of its `letregion`
binders, and each binder is a region of the supply. -/
theorem freshen_bare_supply {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hA : ∀ R, J.A R ≠ some .unstarted) {ρ : Ren} {s rest : Supply} {e : Expr}
    (hfr : freshenE ρ s e = some (J.e, rest)) :
    (∀ r ∈ J.e.bareRegions, r ∈ J.e.boundRegions) ∧ ∀ r ∈ J.e.boundRegions, r ∈ s.regions :=
  ⟨D.bare_sub_bound hcc hA, fun r hr => (freshenE_rb e ρ s hfr).1 r hr⟩

/-! ### A bound region's occurrences -/

mutual
/-- A region a term binds at most once and never names free occurs in the term
exactly at its binder and in its binder's body (the scope discipline's count,
read off the binders and the free regions). -/
theorem Expr.count_bound_scope : ∀ (e : Expr) (R : Region),
    (e.regionBinders.map Prod.fst).count R ≤ 1 → R ∉ e.freeRegs →
    (∀ b, (R, b) ∈ e.regionBinders → e.regions.count R = b.regions.count R + 1) ∧
    (R ∉ e.regionBinders.map Prod.fst → e.regions.count R = 0)
  | .val v, R, _, hf => by
    refine ⟨fun b hb => by simp [Expr.regionBinders] at hb, fun _ => ?_⟩
    simp only [Expr.freeRegs] at hf
    simpa [Expr.regions, Expr.locs, Expr.bareRegions, List.count_eq_zero] using hf
  | .app _ ls vs, R, _, hf => by
    refine ⟨fun b hb => by simp [Expr.regionBinders] at hb, fun _ => ?_⟩
    simp only [Expr.freeRegs] at hf
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.append_nil, List.count_eq_zero]
    simpa [locRegions] using hf
  | .datacon _ l vs, R, _, hf => by
    refine ⟨fun b hb => by simp [Expr.regionBinders] at hb, fun _ => ?_⟩
    simp only [Expr.freeRegs] at hf
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.append_nil, List.count_eq_zero]
    simpa [locRegions] using hf
  | .letE x t e₁ e₂, R, hc, hf => by
    simp only [Expr.freeRegs, List.mem_cons, List.mem_append, not_or] at hf
    obtain ⟨ht, hf₁, hf₂⟩ := hf
    simp only [Expr.regionBinders, List.map_append, List.count_append] at hc
    have ih₁ := Expr.count_bound_scope e₁ R (by omega) hf₁
    have ih₂ := Expr.count_bound_scope e₂ R (by omega) hf₂
    have hsplit : (Expr.letE x t e₁ e₂).regions.count R = e₁.regions.count R + e₂.regions.count R := by
      have ht' : (t.loc.pos.region == R) = false := by simp [Ne.symm ht]
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
        List.count_append, List.count_cons, ht', Bool.false_eq_true, ite_false]
      omega
    rw [hsplit]
    refine ⟨fun b hb => ?_, fun hn => ?_⟩
    · simp only [Expr.regionBinders, List.mem_append] at hb
      rcases hb with hb | hb
      · have h₁ : 0 < (e₁.regionBinders.map Prod.fst).count R :=
          List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hb)
        have := ih₂.2 (fun h => by have := List.count_pos_iff.2 h; omega)
        rw [ih₁.1 b hb, this]
      · have h₁ : 0 < (e₂.regionBinders.map Prod.fst).count R :=
          List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hb)
        have := ih₁.2 (fun h => by have := List.count_pos_iff.2 h; omega)
        rw [ih₂.1 b hb, this]; omega
    · simp only [Expr.regionBinders, List.map_append, List.mem_append, not_or] at hn
      rw [ih₁.2 hn.1, ih₂.2 hn.2]
  | .letloc l le e, R, hc, hf => by
    simp only [Expr.freeRegs, List.mem_cons, List.mem_append, not_or] at hf
    obtain ⟨hl, ⟨hle, hlb⟩, hfe⟩ := hf
    simp only [Expr.regionBinders] at hc
    have ih := Expr.count_bound_scope e R hc hfe
    have hsplit : (Expr.letloc l le e).regions.count R = e.regions.count R := by
      have hl' : (l.pos.region == R) = false := by simp [Ne.symm hl]
      have h₁ : (locRegions le.locs).count R = 0 := List.count_eq_zero.2 hle
      have h₂ : le.bareRegions.count R = 0 := List.count_eq_zero.2 hlb
      simp only [locRegions] at h₁
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
        List.count_append, List.count_cons, hl', Bool.false_eq_true, ite_false, h₁, h₂]
      omega
    rw [hsplit]
    exact ⟨fun b hb => ih.1 b (by simpa [Expr.regionBinders] using hb),
      fun hn => ih.2 (by simpa [Expr.regionBinders] using hn)⟩
  | .letregion R₂ τ e, R, hc, hf => by
    have hsplit : (Expr.letregion R₂ τ e).regions.count R =
        e.regions.count R + (if R₂ = R then 1 else 0) := by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.count_append, List.count_cons]
      split_ifs <;> simp_all <;> omega
    rw [hsplit]
    by_cases hRR : R₂ = R
    · subst hRR
      simp only [Expr.regionBinders, List.map_cons, List.count_cons, beq_self_eq_true, if_true] at hc
      have hnot : R₂ ∉ e.regionBinders.map Prod.fst := fun h => by
        have := List.count_pos_iff.2 h; omega
      refine ⟨fun b hb => ?_, fun hn => absurd (by simp [Expr.regionBinders]) hn⟩
      simp only [Expr.regionBinders, List.mem_cons, Prod.mk.injEq] at hb
      rcases hb with ⟨-, rfl⟩ | hb
      · simp
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) hb) hnot
    · have hf' : R ∉ e.freeRegs := fun h => hf (by
        simp only [Expr.freeRegs, List.mem_filter]; exact ⟨h, decide_eq_true (fun h' => hRR h'.symm)⟩)
      simp only [Expr.regionBinders, List.map_cons, List.count_cons, beq_iff_eq, hRR, if_false] at hc
      have ih := Expr.count_bound_scope e R (by simpa using hc) hf'
      refine ⟨fun b hb => ?_, fun hn => ?_⟩
      · simp only [Expr.regionBinders, List.mem_cons, Prod.mk.injEq] at hb
        rcases hb with ⟨h, -⟩ | hb
        · exact absurd h.symm hRR
        · rw [ih.1 b hb]; simp [hRR]
      · simp only [Expr.regionBinders, List.map_cons, List.mem_cons, not_or] at hn
        rw [ih.2 hn.2]; simp [hRR]
  | .case v ps, R, hc, hf => by
    simp only [Expr.freeRegs, List.mem_append, not_or] at hf
    simp only [Expr.regionBinders] at hc
    have ih := Pat.count_bound_scope ps R hc hf.2
    have hsplit : (Expr.case v ps).regions.count R = (Pat.listRegions ps).count R := by
      have h₁ : (locRegions v.locs).count R = 0 := List.count_eq_zero.2 hf.1
      simp only [locRegions] at h₁
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, Pat.listRegions, locRegions, List.map_append,
        List.count_append, h₁]
      omega
    rw [hsplit]
    exact ⟨fun b hb => ih.1 b (by simpa [Expr.regionBinders] using hb),
      fun hn => ih.2 (by simpa [Expr.regionBinders] using hn)⟩
theorem Pat.count_bound_scope : ∀ (ps : List Pat) (R : Region),
    ((Pat.listRegionBinders ps).map Prod.fst).count R ≤ 1 → R ∉ Pat.listFreeRegs ps →
    (∀ b, (R, b) ∈ Pat.listRegionBinders ps → (Pat.listRegions ps).count R = b.regions.count R + 1) ∧
    (R ∉ (Pat.listRegionBinders ps).map Prod.fst → (Pat.listRegions ps).count R = 0)
  | [], R, _, _ => ⟨fun b hb => by simp [Pat.listRegionBinders] at hb, fun _ => by simp [Pat.listRegions,
      Pat.listLocs, Pat.listBareRegions, locRegions]⟩
  | .mk K bs e :: ps, R, hc, hf => by
    simp only [Pat.listFreeRegs, Pat.freeRegs, List.mem_append, not_or] at hf
    obtain ⟨⟨hbs, hfe⟩, hfp⟩ := hf
    simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.count_append] at hc
    have ihe := Expr.count_bound_scope e R (by omega) hfe
    have ihp := Pat.count_bound_scope ps R (by omega) hfp
    have hsplit : (Pat.listRegions (.mk K bs e :: ps)).count R = e.regions.count R + (Pat.listRegions ps).count R := by
      have h₁ : (locRegions (bs.map (·.2.loc))).count R = 0 := List.count_eq_zero.2 hbs
      simp only [locRegions] at h₁
      simp only [Pat.listRegions, Expr.regions, Pat.listLocs, Pat.locs, Pat.listBareRegions, Pat.bareRegions,
        locRegions, List.map_append, List.count_append, h₁]
      omega
    rw [hsplit]
    refine ⟨fun b hb => ?_, fun hn => ?_⟩
    · simp only [Pat.listRegionBinders, Pat.regionBinders, List.mem_append] at hb
      rcases hb with hb | hb
      · have h₁ : 0 < (e.regionBinders.map Prod.fst).count R :=
          List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hb)
        have := ihp.2 (fun h => by have := List.count_pos_iff.2 h; omega)
        rw [ihe.1 b hb, this]
      · have h₁ : 0 < ((Pat.listRegionBinders ps).map Prod.fst).count R :=
          List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hb)
        have := ihe.2 (fun h => by have := List.count_pos_iff.2 h; omega)
        rw [ihp.1 b hb, this]; omega
    · simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.mem_append, not_or] at hn
      rw [ihe.2 hn.1, ihp.2 hn.2]
end

/-- A term whose binders are pairwise distinct and none free keeps the scope
discipline's count at every binder. -/
theorem Expr.scope_count {e : Expr} (hnd : e.boundRegions.Nodup) (hfree : ∀ R ∈ e.boundRegions, R ∉ e.freeRegs) :
    ∀ rb ∈ e.regionBinders, e.regions.count rb.1 = rb.2.regions.count rb.1 + 1 := by
  intro rb hrb
  have hm : rb.1 ∈ e.boundRegions := List.mem_map_of_mem hrb
  have hc : (e.regionBinders.map Prod.fst).count rb.1 ≤ 1 := by
    have := List.nodup_iff_count_le_one.1 hnd rb.1; simpa [Expr.boundRegions] using this
  exact (Expr.count_bound_scope e rb.1 hc (hfree _ hm)).1 rb.2 hrb

/-- Freshen's region binders are the supply regions it consumes, in order. -/
theorem freshenE_regionBinders_supply : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → s.regions = e'.regionBinders.map Prod.fst ++ s'.regions := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') → s.regions = e'.regionBinders.map Prod.fst ++ s'.regions)
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') →
        s.regions = (Pat.listRegionBinders ps').map Prod.fst ++ s'.regions) with
  | val v => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_val h; simp [Expr.regionBinders]
  | app f ls vs => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_app h; simp [Expr.regionBinders]
  | datacon K l vs => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_datacon h; simp [Expr.regionBinders]
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    obtain ⟨-, hr, -⟩ := Supply.takeVar_eq h₁
    simp only [Expr.regionBinders, List.map_append, List.append_assoc]
    rw [← hr, ih₁ _ _ _ _ h₂, ih₂ _ _ _ _ h₃]
  | letloc l le e ih =>
    intro ρ s s' e' h
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    obtain ⟨-, hr, -⟩ := Supply.takeAtom_eq h₁
    simp only [Expr.regionBinders]
    rw [← hr, ih _ _ _ _ h₂]
  | letregion R τ e ih =>
    intro ρ s s' e' h
    obtain ⟨R', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letregion h
    obtain ⟨hr, -, -⟩ := Supply.takeRegion_eq h₁
    simp only [Expr.regionBinders, List.map_cons, List.cons_append]
    rw [hr, ih _ _ _ _ h₂]
  | case v ps ih =>
    intro ρ s s' e' h
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    exact ih _ _ _ _ h₁
  | mk K bs e ih => rename_i ρ s s' e' h; exact ih ρ s s' e' h
  | nil =>
    rename_i ρ s s' ps' h
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Pat.listRegionBinders]
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    obtain ⟨-, -, -, hr⟩ := Supply.takeBinders_eq h₁
    simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.append_assoc]
    rw [← hr, ihp _ _ _ _ h₂, ihps _ _ _ _ h₃]

/-- A declaration's bound regions are declaration regions. -/
theorem FunDecl.boundRegions_funs {fd : FunDecl} (hfd : fd ∈ FD) {r : Region} (h : r ∈ fd.boundRegions) :
    r ∈ funsRegions FD := by
  simp only [funsRegions, List.mem_flatMap]
  refine ⟨fd, hfd, ?_⟩
  simp only [FunDecl.boundRegions, List.mem_append, List.mem_dedup] at h
  simp only [FunDecl.regions, locRegions, List.map_append, List.mem_append]
  rcases h with h | h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact Or.inl (Or.inl (List.mem_map.2 ⟨Loc.root q.1 q.2, by
      simp only [Scheme.locs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨q, hq, rfl⟩), rfl⟩))
  · exact Or.inr (Expr.boundRegions_bare _ h)

end SoCal
