/-
The name census (lem:name-census): where the atoms and regions a well-typed term names
come from. Every name of the subject is bound in it, or is read at some
judgment from `Σ`, `N`, `U` or a started family of `A`; a region can also be
one a `letloc` starts. Binders are fresh for the root's `C` (and a region
binder for its `A`), and `A` changes only at regions the subject names.
-/
import SoCal.Results.FreshOut
import SoCal.Results.CallDisjoint
import SoCal.Results.UnkeyedPending
import SoCal.Results.PreservationLV

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem CEnv.regions_mono {C C' : CEnv} (h : ∀ k e, C k = some e → C' k = some e) :
    C.regions ⊆ C'.regions := by
  rintro r ⟨l, le, hl, hr⟩; exact ⟨l, le, h l le hl, hr⟩

theorem CEnv.update_fresh_mono {C : CEnv} {k : Loc} {v : LocExpr} (hk : C k = none) :
    ∀ k' e, C k' = some e → Function.update C k (some v) k' = some e := by
  intro k' e h
  have : k' ≠ k := fun he => by rw [he, hk] at h; cases h
  rw [Function.update_of_ne this]; exact h

theorem CEnv.key_none_of_fresh {C : CEnv} {k : Loc} (h : k.atom ∉ C.atoms) : C k = none := by
  cases hk : C k with
  | none => rfl
  | some le => exact absurd ⟨k, le, hk, Or.inl rfl⟩ h

/-! ### Binders are fresh for the root's `C` and, for regions, its `A` -/

theorem Pat.listAtomBinders_mem' : ∀ {ps : List Pat} {a : Atom},
    a ∈ (Pat.listAtomBinders ps).map Prod.fst → ∃ i : Fin ps.length, a ∈ ps[i].atomBinders.map Prod.fst
  | [], _, h => by simp [Pat.listAtomBinders] at h
  | p :: ps, a, h => by
    simp only [Pat.listAtomBinders, List.map_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · obtain ⟨i, hi⟩ := Pat.listAtomBinders_mem' h
      exact ⟨⟨i.1 + 1, by simp⟩, by simpa using hi⟩

theorem Pat.listRegionBinders_mem' : ∀ {ps : List Pat} {r : Region},
    r ∈ (Pat.listRegionBinders ps).map Prod.fst → ∃ i : Fin ps.length, r ∈ ps[i].regionBinders.map Prod.fst
  | [], _, h => by simp [Pat.listRegionBinders] at h
  | p :: ps, r, h => by
    simp only [Pat.listRegionBinders, List.map_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · obtain ⟨i, hi⟩ := Pat.listRegionBinders_mem' h
      exact ⟨⟨i.1 + 1, by simp⟩, by simpa using hi⟩

/-- The census's binder facts at a judgment. -/
def BoundFresh (e : List (Atom × Expr)) (er : List (Region × Expr)) (C : CEnv) (A : AEnv) : Prop :=
  (∀ a ∈ e.map Prod.fst, a ∉ C.atoms) ∧ (∀ r ∈ er.map Prod.fst, r ∉ C.regions ∧ A r = none)

theorem aenv_none_of_update {A : AEnv} {R r : Region} {s : AState} (h : Function.update A R (some s) r = none) :
    A r = none ∧ r ≠ R := by
  by_cases hr : r = R
  · subst hr; simp at h
  · rw [Function.update_of_ne hr] at h; exact ⟨h, hr⟩

/-- The binder facts through a `letloc` continuation (`C` extended at the bound
key, `A` written at one region). -/
theorem bf_letloc {e : Expr} {C : CEnv} {A : AEnv} {k : Loc} {v : LocExpr} {R : Region} {s : AState}
    (hk : k.atom ∉ C.atoms)
    (h : BoundFresh e.atomBinders e.regionBinders (Function.update C k (some v)) (Function.update A R (some s))) :
    BoundFresh (Expr.letloc k v e).atomBinders (Expr.letloc k v e).regionBinders C A := by
  have hmono := CEnv.update_fresh_mono (v := v) (CEnv.key_none_of_fresh hk)
  refine ⟨fun a ha => ?_, fun r hr => ?_⟩
  · simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hk
    · exact fun h' => h.1 a ha (CEnv.atoms_mono hmono h')
  · simp only [Expr.regionBinders] at hr
    obtain ⟨h1, h2⟩ := h.2 r hr
    exact ⟨fun h' => h1 (CEnv.regions_mono hmono h'), (aenv_none_of_update h2).1⟩

theorem bound_fresh_rec :
    (∀ J (D : HasType DD FD Θ J), D.ClauseComplete →
      BoundFresh J.e.atomBinders J.e.regionBinders J.C J.A) ∧
    (∀ J (D : PatType DD FD Θ J), D.ClauseComplete →
      BoundFresh J.pat.atomBinders J.pat.regionBinders J.C J.A) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → BoundFresh J.e.atomBinders J.e.regionBinders J.C J.A)
      (motive_2 := fun Θ J D => D.ClauseComplete → BoundFresh J.pat.atomBinders J.pat.regionBinders J.C J.A)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → BoundFresh J.e.atomBinders J.e.regionBinders J.C J.A)
      (motive_2 := fun Θ J D => D.ClauseComplete → BoundFresh J.pat.atomBinders J.pat.regionBinders J.C J.A)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; exact ⟨by simp [Expr.atomBinders], by simp [Expr.regionBinders]⟩
  case tLoc => intros; exact ⟨by simp [Expr.atomBinders], by simp [Expr.regionBinders]⟩
  case tData => intros; exact ⟨by simp [Expr.atomBinders], by simp [Expr.regionBinders]⟩
  case tApp => intros; exact ⟨by simp [Expr.atomBinders], by simp [Expr.regionBinders]⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc
    obtain ⟨a₁, r₁⟩ := ih₁ hcc.1
    obtain ⟨a₂, r₂⟩ := ih₂ hcc.2
    have hgrow := (lem_aenv_domain_grows D₁ hcc.1).1
    refine ⟨fun a ha => ?_, fun r hr => ?_⟩
    · simp only [Expr.atomBinders, List.map_append, List.mem_append] at ha
      rcases ha with ha | ha
      exacts [a₁ a ha, a₂ a ha]
    · simp only [Expr.regionBinders, List.map_append, List.mem_append] at hr
      rcases hr with hr | hr
      · exact r₁ r hr
      · refine ⟨(r₂ r hr).1, ?_⟩
        show A r = none
        cases h : A r with
        | none => rfl
        | some s =>
          have := hgrow (show r ∈ A.regions by simp [AEnv.regions, h])
          have h2 : A' r = none := (r₂ r hr).2
          simp [AEnv.regions, h2] at this
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc
    obtain ⟨-, -, hcl⟩ := hcc
    refine ⟨fun a ha => ?_, fun r hr => ?_⟩
    · simp only [Expr.atomBinders] at ha
      obtain ⟨i, hi⟩ := Pat.listAtomBinders_mem' ha
      exact (ihp i (hcl i)).1 a hi
    · simp only [Expr.regionBinders] at hr
      obtain ⟨i, hi⟩ := Pat.listRegionBinders_mem' hr
      exact (ihp i (hcl i)).2 r hi
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc
    exact bf_letloc (k := Loc.root L R) hfresh.2.2.1 (ih hcc)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc
    exact bf_letloc (k := ⟨L, ρ⟩) hfresh.2.2.1 (ih hcc)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc
    exact bf_letloc (k := ⟨L, ρ⟩) hfresh.2.2.1 (ih hcc)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc
    exact bf_letloc (k := ⟨L, ρ⟩) hfresh.2.2.1 (ih hcc)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc
    obtain ⟨a₁, r₁⟩ := ih hcc
    refine ⟨fun a ha => a₁ a (by simpa [Expr.atomBinders] using ha), fun r hr => ?_⟩
    simp only [Expr.regionBinders, List.map_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · refine ⟨hfresh.2.2.1, ?_⟩
      show A r = none
      cases h : A r with
      | none => rfl
      | some s => exact absurd (by simp [AEnv.regionsOcc, h]) hfresh.2.2.2.1
    · exact ⟨(r₁ r hr).1, (aenv_none_of_update (r₁ r hr).2).1⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc
    obtain ⟨a₁, r₁⟩ := ih hcc
    refine ⟨fun a ha => ?_, fun r hr => r₁ r (by simpa [Pat.regionBinders] using hr)⟩
    simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (hfresh b hb).2.2.1
    · exact a₁ a ha

/-! ### `A` changes only at regions the subject names -/

theorem aFrame_rec :
    (∀ J (D : HasType DD FD Θ J), D.ClauseComplete → ∀ r, r ∉ J.e.regions → J.A' r = J.A r) ∧
    (∀ J (D : PatType DD FD Θ J), D.ClauseComplete → ∀ r, r ∉ J.pat.regions → J.A' r = J.A r) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ r, r ∉ J.e.regions → J.A' r = J.A r)
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ r, r ∉ J.pat.regions → J.A' r = J.A r)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ r, r ∉ J.e.regions → J.A' r = J.A r)
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ r, r ∉ J.pat.regions → J.A' r = J.A r)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; rfl
  case tLoc => intros; rfl
  case tApp => intros; rfl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc r hr
    show A'' r = A r
    have h₂ := ih₂ hcc.2 r fun h => hr (Expr.regions_letE₂ h)
    have h₁ := ih₁ hcc.1 r fun h => hr (Expr.regions_letE₁ h)
    dsimp only at h₁ h₂
    rw [h₂, h₁]
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc r hr
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    exact ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) r fun h => hr (Pat.regions_sub_case (List.getElem_mem h0) h)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc r hr
    have hrR : r ≠ R := fun he => hr (he ▸ Expr.regions_letloc_l (Loc.root L R) _ _)
    show A'' r = A r
    have h₁ := ih hcc r fun h => hr (Expr.regions_letloc_e h)
    dsimp only at h₁
    rw [h₁]
    simp [AEnv.start, Function.update_of_ne hrR]
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc r hr
    have hrR : r ≠ ρ.region := fun he => hr (he ▸ Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    show A'' r = A r
    have h₁ := ih hcc r fun h => hr (Expr.regions_letloc_e h)
    dsimp only at h₁
    rw [h₁]
    simp [AEnv.set, Function.update_of_ne hrR]
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc r hr
    have hrR : r ≠ ρ.region := fun he => hr (he ▸ Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    show A'' r = A r
    have h₁ := ih hcc r fun h => hr (Expr.regions_letloc_e h)
    dsimp only at h₁
    rw [h₁]
    simp [AEnv.set, Function.update_of_ne hrR]
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc r hr
    have hrR : r ≠ ρ.region := fun he => hr (he ▸ Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    show A'' r = A r
    have h₁ := ih hcc r fun h => hr (Expr.regions_letloc_e h)
    dsimp only at h₁
    rw [h₁]
    simp [AEnv.set, Function.update_of_ne hrR]
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hr
    have hrR : r ≠ ρ.region := fun he =>
      hr (he ▸ Expr.regions_mem_loc (e := .datacon K ⟨L, ρ⟩ vs) (l := ⟨L, ρ⟩) (by simp [Expr.locs]))
    simp [AEnv.set, Function.update_of_ne hrR]
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc r hr
    have hrR : r ≠ R := fun he => hr (he ▸ by simp [Expr.regions, Expr.bareRegions])
    show (A''.remove R) r = A r
    have h₁ := ih hcc r fun h => hr (Expr.regions_letregion h)
    dsimp only at h₁
    rw [AEnv.remove, Function.update_of_ne hrR, h₁]
    simp [AEnv.insertUnstarted, Function.update_of_ne hrR]
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc r hr
    refine ih hcc r fun h => hr ?_
    simp only [Pat.regions, Pat.locs, Pat.bareRegions, Expr.regions, locRegions, List.map_append,
      List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-! ### A region neither complete, pending, consumable nor started -/

/-- Its conclusion: the output starts it, or no output member and not the
result stands there. -/
def RegionOutConcl (r : Region) (A' : AEnv) (N' U' : LocSet) (t : LTy) : Prop :=
  A'.Started r ∨ (r ∉ LocSet.regions N' ∧ r ∉ LocSet.regions U' ∧ t.loc.pos.region ≠ r)

theorem notMem_regions_union {X Y : LocSet} {r : Region} (hX : r ∉ LocSet.regions X)
    (hY : ∀ l ∈ Y, l.pos.region ≠ r) : r ∉ LocSet.regions (X ∪ Y) := by
  intro h
  rcases LocSet.regions_union h with h | ⟨l, hl, rfl⟩
  exacts [hX h, hY l hl rfl]

theorem regionOut_rec :
    (∀ J (D : HasType DD FD Θ J), D.ClauseComplete → ∀ r, r ∉ LocSet.regions J.Sg →
      r ∉ LocSet.regions J.N → r ∉ LocSet.regions J.U → ¬ J.A.Started r →
      r ∉ J.e.regionBinders.map Prod.fst → RegionOutConcl r J.A' J.N' J.U' J.t) ∧
    (∀ J (D : PatType DD FD Θ J), D.ClauseComplete → ∀ r, r ∉ LocSet.regions J.Sg →
      r ∉ LocSet.regions J.N → r ∉ LocSet.regions J.U → ¬ J.A.Started r →
      r ∉ J.pat.regionBinders.map Prod.fst → J.scrut.loc.pos.region ≠ r →
      RegionOutConcl r J.A' J.N' J.U' J.t) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ r, r ∉ LocSet.regions J.Sg →
        r ∉ LocSet.regions J.N → r ∉ LocSet.regions J.U → ¬ J.A.Started r →
        r ∉ J.e.regionBinders.map Prod.fst → RegionOutConcl r J.A' J.N' J.U' J.t)
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ r, r ∉ LocSet.regions J.Sg →
        r ∉ LocSet.regions J.N → r ∉ LocSet.regions J.U → ¬ J.A.Started r →
        r ∉ J.pat.regionBinders.map Prod.fst → J.scrut.loc.pos.region ≠ r →
        RegionOutConcl r J.A' J.N' J.U' J.t)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ r, r ∉ LocSet.regions J.Sg →
        r ∉ LocSet.regions J.N → r ∉ LocSet.regions J.U → ¬ J.A.Started r →
        r ∉ J.e.regionBinders.map Prod.fst → RegionOutConcl r J.A' J.N' J.U' J.t)
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ r, r ∉ LocSet.regions J.Sg →
        r ∉ LocSet.regions J.N → r ∉ LocSet.regions J.U → ¬ J.A.Started r →
        r ∉ J.pat.regionBinders.map Prod.fst → J.scrut.loc.pos.region ≠ r →
        RegionOutConcl r J.A' J.N' J.U' J.t)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ r hSg hN hU _ _
    exact Or.inr ⟨hN, hU, fun he => hSg ⟨l, hS, he⟩⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ r hSg hN hU _ _
    exact Or.inr ⟨hN, hU, fun he => hSg ⟨l, hS, he⟩⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc r hSg hN hU hA hb
    simp only [Expr.regionBinders, List.map_append, List.mem_append, not_or] at hb
    by_cases hA' : A'.Started r
    · exact Or.inl (D₂.started_out hcc.2 r hA')
    · rcases ih₁ hcc.1 r hSg hN hU hA hb.1 with h | ⟨hN', hU', hl⟩
      · exact absurd h hA'
      · exact ih₂ hcc.2 r (notMem_regions_union hSg fun l' hl' he => by
          rw [Set.mem_singleton_iff.1 hl'] at he; exact hl he) hN' hU' hA' hb.2
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc r hSg hN hU hA hb
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    obtain ⟨-, -, -, hls, -⟩ := Dv.val_facts rfl
    refine ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) r hSg hN hU hA (fun h => hb ?_) (fun he => hSg ⟨_, hls, he⟩)
    simp only [Expr.regionBinders]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨x, Pat.listRegionBinders_mem (List.getElem_mem h0) hx, rfl⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D ih hcc r hSg hN hU hA hb
    by_cases hrR : R = r
    · subst hrR
      exact Or.inl (D.started_out hcc R ⟨constFam DD Θ R L, by simp [AEnv.start]⟩)
    · refine ih hcc r hSg (notMem_regions_union hN fun l hl he => hrR (hl.2.1 ▸ he)) hU ?_ hb
      simpa [AEnv.Started, AEnv.start, Function.update_of_ne (Ne.symm hrR)] using hA
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc r hSg hN hU hA hb
    have hρr : ρ.region ≠ r := fun he => hA ⟨F, he ▸ hF⟩
    refine ih hcc r hSg (fun h => ?_) hU ?_ (by simpa [Expr.regionBinders] using hb)
    · rcases LocSet.regions_union (LocSet.regions_mono Set.sdiff_subset h) with h | ⟨l, hl, he⟩
      exacts [hN h, hρr (hl.2.1 ▸ he)]
    · simpa [AEnv.Started, AEnv.set, Function.update_of_ne (Ne.symm hρr)] using hA
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS hU₀ hty hchain hfresh hN'' hres
      hF D ih hcc r hSg hN hU hA hb
    have hρr : ρ.region ≠ r := fun he => hA ⟨F, he ▸ hF⟩
    refine ih hcc r hSg (notMem_regions_union hN fun l hl he => hρr (by
      rw [Set.mem_singleton_iff.1 hl] at he; exact he)) hU ?_ (by simpa [Expr.regionBinders] using hb)
    simpa [AEnv.Started, AEnv.set, Function.update_of_ne (Ne.symm hρr)] using hA
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS hR hτ' hU₀ hN₀ hnonroot hbelow hfresh
      hN'' hres hF D ih hcc r hSg hN hU hA hb
    have hρr : ρ.region ≠ r := fun he => hA ⟨F, he ▸ hF⟩
    refine ih hcc r hSg (notMem_regions_union hN fun l hl he => hρr (hl.2.1 ▸ he)) hU ?_
      (by simpa [Expr.regionBinders] using hb)
    simpa [AEnv.Started, AEnv.set, Function.update_of_ne (Ne.symm hρr)] using hA
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ hN₀ _ _ _ _ _ _ _ _ _ _ _ _ r hSg hN hU _ _
    have hρr : ρ.region ≠ r := fun he => hN ⟨⟨L, ρ⟩, hN₀, he⟩
    refine Or.inr ⟨fun h => hN (LocSet.regions_mono (Set.sdiff_subset.trans
      (Set.sdiff_subset.trans Set.sdiff_subset)) h), fun h => ?_, hρr⟩
    rcases LocSet.regions_union h with h | ⟨l, hl, he⟩
    · exact hU (LocSet.regions_mono (Set.sdiff_subset.trans Set.sdiff_subset) h)
    · rw [Set.mem_singleton_iff.1 hl] at he; exact hρr he
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro _ _ _ _ _ _ _ hN₀ _ _ _ _ _ _ _ _ r hSg hN hU _ _
    have hρr : lout.pos.region ≠ r := fun he => hN ⟨lout, hN₀, he⟩
    refine Or.inr ⟨fun h => hN (LocSet.regions_mono Set.sdiff_subset h), fun h => ?_, hρr⟩
    rcases LocSet.regions_union h with h | ⟨l, hl, he⟩
    · exact hU h
    · rw [Set.mem_singleton_iff.1 hl] at he; exact hρr he
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc r hSg hN hU hA hb
    simp only [Expr.regionBinders, List.map_cons, List.mem_cons, not_or] at hb
    have hrR : r ≠ R := hb.1
    have h := ih hcc r hSg hN hU (fun ⟨F, hF⟩ => hA ⟨F, by
      simpa [AEnv.insertUnstarted, Function.update_of_ne hrR] using hF⟩) hb.2
    -- the masked outputs, off `R`
    rcases h with ⟨F, hF⟩ | ⟨h₁, h₂, h₃⟩
    · exact Or.inl ⟨F, by simpa [AEnv.remove, Function.update_of_ne hrR] using hF⟩
    · exact Or.inr ⟨h₁, fun h => h₂ (LocSet.regions_mono (fun l hl => hl.1) h), h₃⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc r hSg hN hU hA
      hb hls
    refine ih hcc r (fun h => ?_) hN hU hA (by simpa [Pat.regionBinders] using hb)
    rcases LocSet.regions_union h with h | ⟨l, ⟨b, hbm, rfl⟩, he⟩
    · exact hSg h
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbm
      have hp := (hbind i hi (by omega)).2
      apply hls
      rw [← he, hp]
      split_ifs <;> rfl

/-! ### The atom census -/

/-- Where an atom of the subject comes from. -/
def AtomFrom (a : Atom) (bound : List Atom) (Sg N U : LocSet) (A : AEnv) : Prop :=
  a ∈ bound ∨ a ∈ LocSet.atoms Sg ∨ a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U ∨ a ∈ A.atoms

theorem Pat.listLocs_mem : ∀ {ps : List Pat} {l : Loc}, l ∈ Pat.listLocs ps → ∃ i : Fin ps.length, l ∈ ps[i].locs
  | [], _, h => by simp [Pat.listLocs] at h
  | p :: ps, l, h => by
    simp only [Pat.listLocs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · obtain ⟨i, hi⟩ := Pat.listLocs_mem h
      exact ⟨⟨i.1 + 1, by simp⟩, by simpa using hi⟩

/-- A value premise's locations are complete. -/
theorem HasType.val_locs_sg {J : Judg} (D : HasType DD FD Θ J) {v : Val} (hv : J.e = .val v) :
    ∀ l ∈ v.locs, l ∈ J.Sg := by
  obtain ⟨-, -, -, hS, hl⟩ := D.val_facts hv
  intro l h; rw [hl l h]; exact hS

theorem atom_census_rec :
    (∀ J (D : HasType DD FD Θ J), D.ClauseComplete → ∀ l ∈ J.e.locs,
      AtomFrom l.atom (J.e.atomBinders.map Prod.fst) J.Sg J.N J.U J.A) ∧
    (∀ J (D : PatType DD FD Θ J), D.ClauseComplete → ∀ l ∈ J.pat.locs,
      AtomFrom l.atom (J.pat.atomBinders.map Prod.fst) J.Sg J.N J.U J.A) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ l ∈ J.e.locs,
        AtomFrom l.atom (J.e.atomBinders.map Prod.fst) J.Sg J.N J.U J.A)
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ l ∈ J.pat.locs,
        AtomFrom l.atom (J.pat.atomBinders.map Prod.fst) J.Sg J.N J.U J.A)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ l ∈ J.e.locs,
        AtomFrom l.atom (J.e.atomBinders.map Prod.fst) J.Sg J.N J.U J.A)
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ l ∈ J.pat.locs,
        AtomFrom l.atom (J.pat.atomBinders.map Prod.fst) J.Sg J.N J.U J.A)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hl; simp [Expr.locs, Val.locs] at hl
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l' hS _ _ _ l hl
    simp [Expr.locs, Val.locs] at hl; subst hl
    exact Or.inr (Or.inl ⟨_, hS, rfl⟩)
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc l' hl'
    have hb₁ : ∀ a ∈ e₁.atomBinders.map Prod.fst,
        a ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).atomBinders.map Prod.fst := by
      intro a ha; simp only [Expr.atomBinders, List.map_append]; exact List.mem_append_left _ ha
    have hb₂ : ∀ a ∈ e₂.atomBinders.map Prod.fst,
        a ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).atomBinders.map Prod.fst := by
      intro a ha; simp only [Expr.atomBinders, List.map_append]; exact List.mem_append_right _ ha
    -- what the first premise hands on is the input's, or bound in `e₁` (the output census)
    have hmid : ∀ a, (a ∈ A'.atoms ∨ a ∈ LocSet.atoms N' ∨ a ∈ LocSet.atoms U' ∨ a = l.atom) →
        AtomFrom a ((Expr.letE x ⟨τ₁, l⟩ e₁ e₂).atomBinders.map Prod.fst) Sg N U A := by
      intro a ha
      by_contra hno
      simp only [AtomFrom, not_or] at hno
      obtain ⟨hb, hS, hN, hU, hA⟩ := hno
      obtain ⟨o₁, o₂, o₃, o₄⟩ := freshOut_rec.1 _ D₁ hcc.1 a hA hN hU (fun h => hb (hb₁ a h))
      rcases ha with h | h | h | rfl
      · exact o₁ h
      · exact o₂ h
      · exact o₃ h
      · exact hS ⟨l, o₄ rfl, rfl⟩
    simp only [Expr.locs, List.mem_cons, List.mem_append] at hl'
    rcases hl' with rfl | hl' | hl'
    · exact hmid _ (Or.inr (Or.inr (Or.inr rfl)))
    · rcases ih₁ hcc.1 l' hl' with h | h | h | h | h
      · exact Or.inl (hb₁ _ h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases ih₂ hcc.2 l' hl' with h | h | h | h | h
      · exact Or.inl (hb₂ _ h)
      · rcases LocSet.atoms_union h with h | h
        · exact Or.inr (Or.inl h)
        · exact hmid _ (Or.inr (Or.inr (Or.inr (LocSet.atoms_of_atom
            (fun l'' hl'' => by rw [Set.mem_singleton_iff.1 hl'']) h))))
      · exact hmid _ (Or.inr (Or.inl h))
      · exact hmid _ (Or.inr (Or.inr (Or.inl h)))
      · exact hmid _ (Or.inl h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc l hl
    obtain ⟨-, -, hcl⟩ := hcc
    simp only [Expr.locs, List.mem_append] at hl
    rcases hl with hl | hl
    · exact Or.inr (Or.inl ⟨l, Dv.val_locs_sg rfl l hl, rfl⟩)
    · obtain ⟨i, hi⟩ := Pat.listLocs_mem hl
      rcases ihp i (hcl i) l hi with h | h
      · exact Or.inl (by
          simp only [Expr.atomBinders]
          exact (Pat.atomBinders_sublist_list (List.getElem_mem i.2)).subset h)
      · exact Or.inr h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D ih hcc l hl
    simp only [Expr.locs, LocExpr.locs, List.nil_append, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact Or.inl (by simp [Expr.atomBinders, Loc.root])
    · rcases ih hcc l hl with h | h | h | h | h
      · exact Or.inl (by simp only [Expr.atomBinders, List.map_cons]; exact List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl h)
      · rcases LocSet.atoms_union h with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (by
            rw [Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h)]
            simp [Expr.atomBinders, Loc.root])
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases AEnv.atoms_start h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inl (by rw [Set.mem_singleton_iff.1 h]; simp [Expr.atomBinders, Loc.root])
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc l hl
    simp only [Expr.locs, LocExpr.locs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | hl
    · exact Or.inl (by simp [Expr.atomBinders])
    · exact Or.inr (Or.inr (Or.inl ⟨_, hN₀, rfl⟩))
    · rcases ih hcc l hl with h | h | h | h | h
      · exact Or.inl (by simp only [Expr.atomBinders, List.map_cons]; exact List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl h)
      · rcases LocSet.atoms_union (LocSet.atoms_mono Set.sdiff_subset h) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (by
            rw [Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h)]
            simp [Expr.atomBinders])
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inl (by rw [Set.mem_singleton_iff.1 h]; simp [Expr.atomBinders])
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS hU₀ hty hchain hfresh hN'' hres
      hF D ih hcc l hl
    simp only [Expr.locs, LocExpr.locs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | (rfl | rfl) | hl
    · exact Or.inl (by simp [Expr.atomBinders])
    · exact Or.inr (Or.inr (Or.inl ⟨_, hN₀, rfl⟩))
    · exact Or.inr (Or.inl ⟨_, hS, rfl⟩)
    · rcases ih hcc l hl with h | h | h | h | h
      · exact Or.inl (by simp only [Expr.atomBinders, List.map_cons]; exact List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl h)
      · rcases LocSet.atoms_union h with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (by
            rw [Set.mem_singleton_iff.1 (LocSet.atoms_of_atom
              (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h)]
            simp [Expr.atomBinders])
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases AEnv.atoms_set hF famUpdate_values h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inl (by rw [Set.mem_singleton_iff.1 h]; simp [Expr.atomBinders])
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS hR hτ' hU₀ hN₀ hnonroot hbelow hfresh
      hN'' hres hF D ih hcc l hl
    simp only [Expr.locs, LocExpr.locs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | hl
    · exact Or.inl (by simp [Expr.atomBinders])
    · exact Or.inr (Or.inl ⟨_, hS, rfl⟩)
    · rcases ih hcc l hl with h | h | h | h | h
      · exact Or.inl (by simp only [Expr.atomBinders, List.map_cons]; exact List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl h)
      · rcases LocSet.atoms_union h with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (by
            rw [Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h)]
            simp [Expr.atomBinders])
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inl (by rw [Set.mem_singleton_iff.1 h]; simp [Expr.atomBinders])
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN₀ hlink hNchain hbelow
      hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc l hl
    simp only [Expr.locs, List.mem_cons, List.mem_flatMap] at hl
    rcases hl with rfl | ⟨v, hv, hl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨_, hN₀, rfl⟩))
    · refine Or.inr (Or.inl ⟨l, ?_, rfl⟩)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hmf := numFactored_le τs τ
      by_cases hkm : k < numFactored τs τ
      · exact (Dfac ⟨k, hkm⟩).val_locs_sg (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]) l hl
      · have ht : k - numFactored τs τ < τs.length - numFactored τs τ := by omega
        refine (Dself ⟨_, ht⟩).val_locs_sg ?_ l hl
        simp only
        rw [show numFactored τs τ + (k - numFactored τs τ) = k by omega]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink hA
      hlinks hsrcs hothers Dargs ih hcc l hl
    simp only [Expr.locs, List.mem_append, List.mem_flatMap] at hl
    rcases hl with hl | ⟨v, hv, hl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      by_cases hiv : i < vs.length
      · obtain ⟨-, -, -, hS, -⟩ := (Dargs ⟨i, hiv⟩).val_facts rfl
        refine Or.inr (Or.inl ⟨_, ?_, rfl⟩)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hS
      · have : i = vs.length := by omega
        subst this
        have he : locs[vs.length] = lout := by simpa [List.getElem?_eq_getElem hi] using hout
        exact Or.inr (Or.inr (Or.inl ⟨_, he ▸ hN₀, rfl⟩))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact Or.inr (Or.inl ⟨l, (Dargs ⟨i, hi⟩).val_locs_sg rfl l hl, rfl⟩)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc l hl
    rcases ih hcc l (by simpa [Expr.locs] using hl) with h | h | h | h | h
    · exact Or.inl (by simpa [Expr.atomBinders] using h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (AEnv.atoms_insertUnstarted h))))
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc l hl
    simp only [Pat.locs, List.mem_append, List.mem_map] at hl
    have hbnd : ∀ b ∈ bs, b.2.loc.atom ∈ (Pat.mk K bs e).atomBinders.map Prod.fst := fun b hb => by
      simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append]
      exact Or.inl (List.mem_map.2 ⟨b, hb, rfl⟩)
    rcases hl with ⟨b, hb, rfl⟩ | hl
    · exact Or.inl (hbnd b hb)
    · rcases ih hcc l hl with h | h | h | h | h
      · exact Or.inl (by
          simp only [Pat.atomBinders, List.map_append, List.mem_append]; exact Or.inr h)
      · rcases LocSet.atoms_union h with h | ⟨l', ⟨b, hb, rfl⟩, he⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl (he ▸ hbnd b hb)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ### The region census -/

theorem Pat.listBare_mem : ∀ {ps : List Pat} {r : Region}, r ∈ Pat.listBareRegions ps →
    ∃ i : Fin ps.length, r ∈ ps[i].bareRegions
  | [], _, h => by simp [Pat.listBareRegions] at h
  | p :: ps, r, h => by
    simp only [Pat.listBareRegions, List.mem_append] at h
    rcases h with h | h
    · exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · obtain ⟨i, hi⟩ := Pat.listBare_mem h
      exact ⟨⟨i.1 + 1, by simp⟩, by simpa using hi⟩

theorem regions_letE_inv {x : Var} {t : LTy} {e₁ e₂ : Expr} {r : Region}
    (h : r ∈ (Expr.letE x t e₁ e₂).regions) : r = t.loc.pos.region ∨ r ∈ e₁.regions ∨ r ∈ e₂.regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.mem_cons, List.mem_append] at h ⊢
  tauto

theorem regions_letloc_inv {l : Loc} {le : LocExpr} {e : Expr} {r : Region}
    (h : r ∈ (Expr.letloc l le e).regions) :
    r = l.pos.region ∨ r ∈ locRegions le.locs ∨ r ∈ le.bareRegions ∨ r ∈ e.regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.mem_cons, List.mem_append] at h ⊢
  tauto

theorem regions_letregion_inv {R : Region} {τ : Ty} {e : Expr} {r : Region}
    (h : r ∈ (Expr.letregion R τ e).regions) : r = R ∨ r ∈ e.regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_cons, List.mem_append] at h ⊢
  tauto

theorem regions_case_inv {v : Val} {ps : List Pat} {r : Region} (h : r ∈ (Expr.case v ps).regions) :
    r ∈ locRegions v.locs ∨ ∃ i : Fin ps.length, r ∈ ps[i].regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append,
    List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    obtain ⟨i, hi⟩ := Pat.listLocs_mem hl
    exact Or.inr ⟨i, by simp only [Pat.regions, List.mem_append]; exact Or.inl (List.mem_map.2 ⟨l, hi, rfl⟩)⟩
  · obtain ⟨i, hi⟩ := Pat.listBare_mem h
    exact Or.inr ⟨i, by simp only [Pat.regions, List.mem_append]; exact Or.inr hi⟩

/-- Where a region of the subject comes from. -/
def RegionFrom (r : Region) (bound : List Region) (Sg N U : LocSet) (A A' : AEnv) : Prop :=
  r ∈ bound ∨ r ∈ LocSet.regions Sg ∨ r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U ∨ A.Started r ∨
    A'.Started r

theorem region_census_rec :
    (∀ J (D : HasType DD FD Θ J), D.ClauseComplete → ∀ r ∈ J.e.regions,
      RegionFrom r (J.e.regionBinders.map Prod.fst) J.Sg J.N J.U J.A J.A') ∧
    (∀ J (D : PatType DD FD Θ J), D.ClauseComplete → ∀ r ∈ J.pat.regions,
      RegionFrom r (J.pat.regionBinders.map Prod.fst) J.Sg J.N J.U J.A J.A' ∨ r = J.scrut.loc.pos.region) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ r ∈ J.e.regions,
        RegionFrom r (J.e.regionBinders.map Prod.fst) J.Sg J.N J.U J.A J.A')
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ r ∈ J.pat.regions,
        RegionFrom r (J.pat.regionBinders.map Prod.fst) J.Sg J.N J.U J.A J.A' ∨ r = J.scrut.loc.pos.region)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ r ∈ J.e.regions,
        RegionFrom r (J.e.regionBinders.map Prod.fst) J.Sg J.N J.U J.A J.A')
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ r ∈ J.pat.regions,
        RegionFrom r (J.pat.regionBinders.map Prod.fst) J.Sg J.N J.U J.A J.A' ∨ r = J.scrut.loc.pos.region)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hr
    simp [Expr.regions, Expr.locs, Val.locs, Expr.bareRegions, locRegions] at hr
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS _ _ _ r hr
    simp [Expr.regions, Expr.locs, Val.locs, Expr.bareRegions, locRegions] at hr; subst hr
    exact Or.inr (Or.inl ⟨l, hS, rfl⟩)
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc r hr
    have hb₁ : ∀ r ∈ e₁.regionBinders.map Prod.fst,
        r ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regionBinders.map Prod.fst := by
      intro a ha; simp only [Expr.regionBinders, List.map_append]; exact List.mem_append_left _ ha
    have hb₂ : ∀ r ∈ e₂.regionBinders.map Prod.fst,
        r ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regionBinders.map Prod.fst := by
      intro a ha; simp only [Expr.regionBinders, List.map_append]; exact List.mem_append_right _ ha
    have hup : A'.Started r → A''.Started r := fun h => D₂.started_out hcc.2 r h
    -- what the first premise hands on (the output census for regions)
    have hmid : r = l.pos.region ∨ r ∈ LocSet.regions N' ∨ r ∈ LocSet.regions U' ∨ A'.Started r →
        RegionFrom r ((Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regionBinders.map Prod.fst) Sg N U A A'' := by
      intro hm
      by_contra hno
      simp only [RegionFrom, not_or] at hno
      obtain ⟨hb, hS, hN, hU, hA, hA''⟩ := hno
      rcases regionOut_rec.1 _ D₁ hcc.1 r hS hN hU hA (fun h => hb (hb₁ r h)) with h | ⟨hN', hU', hl⟩
      · exact hA'' (hup h)
      · rcases hm with rfl | h | h | h
        · exact hl rfl
        · exact hN' h
        · exact hU' h
        · exact hA'' (hup h)
    rcases regions_letE_inv hr with rfl | hr | hr
    · exact hmid (Or.inl rfl)
    · rcases ih₁ hcc.1 r hr with h | h | h | h | h | h
      · exact Or.inl (hb₁ r h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hmid (Or.inr (Or.inr (Or.inr h)))
    · rcases ih₂ hcc.2 r hr with h | h | h | h | h | h
      · exact Or.inl (hb₂ r h)
      · rcases LocSet.regions_union h with h | ⟨l', hl', he⟩
        · exact Or.inr (Or.inl h)
        · rw [Set.mem_singleton_iff.1 hl'] at he; exact hmid (Or.inl he.symm)
      · exact hmid (Or.inr (Or.inl h))
      · exact hmid (Or.inr (Or.inr (Or.inl h)))
      · exact hmid (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc r hr
    obtain ⟨-, -, hcl⟩ := hcc
    have hls : ls ∈ Sg := (Dv.val_facts rfl).2.2.2.1
    rcases regions_case_inv hr with hr | ⟨i, hr⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      exact Or.inr (Or.inl ⟨l, Dv.val_locs_sg rfl l hl, rfl⟩)
    · rcases ihp i (hcl i) r hr with h | h
      · rcases h with h | h
        · refine Or.inl ?_
          simp only [Expr.regionBinders]
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          exact List.mem_map.2 ⟨x, Pat.listRegionBinders_mem (List.getElem_mem i.2) hx, rfl⟩
        · exact Or.inr h
      · exact Or.inr (Or.inl ⟨ls, hls, h.symm⟩)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D ih hcc r hr
    have hRst : A''.Started R := D.started_out hcc R ⟨constFam DD Θ R L, by simp [AEnv.start]⟩
    rcases regions_letloc_inv hr with rfl | hr | hr | hr
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hRst))))
    · simp [LocExpr.locs, locRegions] at hr
    · simp only [LocExpr.bareRegions, List.mem_singleton] at hr; subst hr
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hRst))))
    · rcases ih hcc r hr with h | h | h | h | h | h
      · exact Or.inl (by simpa [Expr.regionBinders] using h)
      · exact Or.inr (Or.inl h)
      · rcases LocSet.regions_union h with h | ⟨l, hl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · rw [hl.2.1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hRst))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · by_cases hrR : r = R
        · subst hrR; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hRst))))
        · obtain ⟨F, hF⟩ := h
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨F, ?_⟩))))
          simpa [AEnv.start, Function.update_of_ne hrR] using hF
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc r hr
    have hst : A.Started ρ.region := ⟨F, hF⟩
    have hρ : ∀ r, r = ρ.region → RegionFrom r ((Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).regionBinders.map
        Prod.fst) Sg N U A A'' := fun r h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h ▸ hst)))))
    rcases regions_letloc_inv hr with rfl | hr | hr | hr
    · exact hρ _ rfl
    · simp [LocExpr.locs, locRegions] at hr; exact hρ _ hr
    · simp [LocExpr.bareRegions] at hr
    · rcases ih hcc r hr with h | h | h | h | h | h
      · exact Or.inl (by simpa [Expr.regionBinders] using h)
      · exact Or.inr (Or.inl h)
      · rcases LocSet.regions_union (LocSet.regions_mono Set.sdiff_subset h) with h | ⟨l, hl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · exact hρ _ hl.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · by_cases hrR : r = ρ.region
        · exact hρ _ hrR
        · obtain ⟨G, hG⟩ := h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, by simpa [AEnv.set, Function.update_of_ne hrR] using hG⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS hU₀ hty hchain hfresh hN'' hres
      hF D ih hcc r hr
    have hst : A.Started ρ.region := ⟨F, hF⟩
    have hρ : ∀ r, r = ρ.region → RegionFrom r ((Expr.letloc ⟨L, ρ⟩
        (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regionBinders.map Prod.fst) Sg N U A A'' :=
      fun r h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h ▸ hst)))))
    rcases regions_letloc_inv hr with rfl | hr | hr | hr
    · exact hρ _ rfl
    · simp [LocExpr.locs, locRegions, Pos.child] at hr
      first | exact hρ _ hr | (rcases hr with h | h <;> exact hρ _ h)
    · simp [LocExpr.bareRegions] at hr
    · rcases ih hcc r hr with h | h | h | h | h | h
      · exact Or.inl (by simpa [Expr.regionBinders] using h)
      · exact Or.inr (Or.inl h)
      · rcases LocSet.regions_union h with h | ⟨l, hl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · rw [Set.mem_singleton_iff.1 hl]; exact hρ _ rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · by_cases hrR : r = ρ.region
        · exact hρ _ hrR
        · obtain ⟨G, hG⟩ := h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, by simpa [AEnv.set, Function.update_of_ne hrR] using hG⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS hR hτ' hU₀ hN₀ hnonroot hbelow hfresh
      hN'' hres hF D ih hcc r hr
    have hst : A.Started ρ.region := ⟨F, hF⟩
    have hρ : ∀ r, r = ρ.region → RegionFrom r ((Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).regionBinders.map
        Prod.fst) Sg N U A A'' := fun r h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h ▸ hst)))))
    rcases regions_letloc_inv hr with rfl | hr | hr | hr
    · exact hρ _ rfl
    · simp [LocExpr.locs, locRegions] at hr; exact hρ _ hr
    · simp [LocExpr.bareRegions] at hr
    · rcases ih hcc r hr with h | h | h | h | h | h
      · exact Or.inl (by simpa [Expr.regionBinders] using h)
      · exact Or.inr (Or.inl h)
      · rcases LocSet.regions_union h with h | ⟨l, hl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · exact hρ _ hl.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · by_cases hrR : r = ρ.region
        · exact hρ _ hrR
        · obtain ⟨G, hG⟩ := h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, by simpa [AEnv.set, Function.update_of_ne hrR] using hG⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN₀ hlink hNchain hbelow
      hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc r hr
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ (Expr.datacon K ⟨L, ρ⟩ vs).locs, l.pos.region = r := by
      simp only [Expr.regions, Expr.bareRegions, List.append_nil, locRegions, List.mem_map] at hr
      exact hr
    simp only [Expr.locs, List.mem_cons, List.mem_flatMap] at hl
    rcases hl with rfl | ⟨v, hv, hl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨_, hN₀, rfl⟩))
    · refine Or.inr (Or.inl ⟨l, ?_, rfl⟩)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hmf := numFactored_le τs τ
      by_cases hkm : k < numFactored τs τ
      · exact (Dfac ⟨k, hkm⟩).val_locs_sg (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]) l hl
      · have ht : k - numFactored τs τ < τs.length - numFactored τs τ := by omega
        refine (Dself ⟨_, ht⟩).val_locs_sg ?_ l hl
        simp only
        rw [show numFactored τs τ + (k - numFactored τs τ) = k by omega]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink hA
      hlinks hsrcs hothers Dargs ih hcc r hr
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ (Expr.app f locs vs).locs, l.pos.region = r := by
      simp only [Expr.regions, Expr.bareRegions, List.append_nil, locRegions, List.mem_map] at hr
      exact hr
    simp only [Expr.locs, List.mem_append, List.mem_flatMap] at hl
    rcases hl with hl | ⟨v, hv, hl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      by_cases hiv : i < vs.length
      · obtain ⟨-, -, -, hS, -⟩ := (Dargs ⟨i, hiv⟩).val_facts rfl
        refine Or.inr (Or.inl ⟨_, ?_, rfl⟩)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hS
      · have : i = vs.length := by omega
        subst this
        have he : locs[vs.length] = lout := by simpa [List.getElem?_eq_getElem hi] using hout
        exact Or.inr (Or.inr (Or.inl ⟨_, he ▸ hN₀, rfl⟩))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact Or.inr (Or.inl ⟨l, (Dargs ⟨i, hi⟩).val_locs_sg rfl l hl, rfl⟩)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc r hr
    rcases regions_letregion_inv hr with rfl | hr
    · exact Or.inl (by simp [Expr.regionBinders])
    · rcases ih hcc r hr with h | h | h | h | h | h
      · exact Or.inl (by simp only [Expr.regionBinders, List.map_cons]; exact List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · by_cases hrR : r = R
        · exact Or.inl (by simp [Expr.regionBinders, hrR])
        · obtain ⟨G, hG⟩ := h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, by
            simpa [AEnv.insertUnstarted, Function.update_of_ne hrR] using hG⟩))))
      · by_cases hrR : r = R
        · exact Or.inl (by simp [Expr.regionBinders, hrR])
        · obtain ⟨G, hG⟩ := h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨G, by
            simpa [AEnv.remove, Function.update_of_ne hrR] using hG⟩))))
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc r hr
    have hbr : ∀ b ∈ bs, b.2.loc.pos.region = ls.pos.region := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      rw [(hbind i hi (by omega)).2]; split_ifs <;> rfl
    have body : ∀ r ∈ e.regions, RegionFrom r ((Pat.mk K bs e).regionBinders.map Prod.fst)
        Sg N U A A' ∨ r = ls.pos.region := by
      intro r hre
      rcases ih hcc r hre with h | h | h | h | h | h
      · exact Or.inl (Or.inl (by simpa [Pat.regionBinders] using h))
      · rcases LocSet.regions_union h with h | ⟨l', ⟨b, hb, rfl⟩, he⟩
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (he ▸ hbr b hb)
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    simp only [Pat.regions, Pat.locs, Pat.bareRegions, locRegions, List.map_append, List.mem_append,
      List.mem_map] at hr
    rcases hr with (⟨l, ⟨b, hb, rfl⟩, rfl⟩ | ⟨l, hl, rfl⟩) | hr
    · exact Or.inr (hbr b hb)
    · exact body _ (Expr.regions_mem_loc hl)
    · exact body r (by simp only [Expr.regions, List.mem_append]; exact Or.inr hr)

end SoCal
