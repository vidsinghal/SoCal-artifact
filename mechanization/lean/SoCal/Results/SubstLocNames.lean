/-
Regions of a judgment's outputs, and the names of its result location: in a
clause-complete derivation they occur in the subject or in the six inputs.
(Companions of lem:output-atoms, used by lem:subst-loc.)
-/
import SoCal.Results.RenameAtom

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The regions a judgment carries at its inputs: those of the six input
components and of a list of locations and bare regions (the subject's). -/
def InputRegions (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (rs : List Region) :
    Set Region :=
  Γ.regions ∪ Sg.regions ∪ C.regions ∪ A.regionsOcc ∪ N.regions ∪ U.regions ∪ {R | R ∈ rs}

section
variable {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {rs : List Region}

theorem InputRegions.inΓ : Γ.regions ⊆ InputRegions Γ Sg C A N U rs :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
theorem InputRegions.inSg : Sg.regions ⊆ InputRegions Γ Sg C A N U rs :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
theorem InputRegions.inC : C.regions ⊆ InputRegions Γ Sg C A N U rs :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem InputRegions.inA : A.regionsOcc ⊆ InputRegions Γ Sg C A N U rs :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))
theorem InputRegions.inN : N.regions ⊆ InputRegions Γ Sg C A N U rs :=
  fun _ h => Or.inl (Or.inl (Or.inr h))
theorem InputRegions.inU : U.regions ⊆ InputRegions Γ Sg C A N U rs :=
  fun _ h => Or.inl (Or.inr h)
theorem InputRegions.inRs {R : Region} (h : R ∈ rs) : R ∈ InputRegions Γ Sg C A N U rs := Or.inr h

theorem InputRegions.mono {Γ' : TEnv} {Sg' : LocSet} {C' : CEnv} {A' : AEnv} {N' U' : LocSet}
    {rs' : List Region} {R : Region}
    (hΓ : Γ'.regions ⊆ InputRegions Γ Sg C A N U rs)
    (hSg : Sg'.regions ⊆ InputRegions Γ Sg C A N U rs)
    (hC : C'.regions ⊆ InputRegions Γ Sg C A N U rs)
    (hA : A'.regionsOcc ⊆ InputRegions Γ Sg C A N U rs)
    (hN : N'.regions ⊆ InputRegions Γ Sg C A N U rs)
    (hU : U'.regions ⊆ InputRegions Γ Sg C A N U rs)
    (hrs : ∀ R ∈ rs', R ∈ InputRegions Γ Sg C A N U rs)
    (h : R ∈ InputRegions Γ' Sg' C' A' N' U' rs') : R ∈ InputRegions Γ Sg C A N U rs := by
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  exacts [hΓ h, hSg h, hC h, hA h, hN h, hU h, hrs R h]
end

/-! ### Regions of the environments under the rules' operations -/

theorem LocSet.regions_union {X Y : LocSet} : (X ∪ Y).regions ⊆ X.regions ∪ Y.regions := by
  rintro R ⟨l, hl | hl, rfl⟩
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr ⟨l, hl, rfl⟩

theorem LocSet.regions_mono {X Y : LocSet} (h : X ⊆ Y) : X.regions ⊆ Y.regions :=
  fun _ ⟨l, hl, e⟩ => ⟨l, h hl, e⟩

theorem LocSet.regions_of_region {X : LocSet} {R : Region} (h : ∀ l ∈ X, l.pos.region = R) :
    X.regions ⊆ {R} := by
  rintro _ ⟨l, hl, rfl⟩; exact h l hl

theorem TEnv.regions_update {Γ : TEnv} {x : Var} {t : LTy} :
    TEnv.regions (Function.update Γ x (some t)) ⊆ Γ.regions ∪ {t.loc.pos.region} := by
  rintro R ⟨y, t', h, rfl⟩
  by_cases hy : y = x
  · subst hy
    simp only [Function.update_self, Option.some.injEq] at h
    subst h
    exact Or.inr rfl
  · rw [Function.update_of_ne hy] at h
    exact Or.inl ⟨y, t', h, rfl⟩

theorem TEnv.regions_extend {Γ : TEnv} {bs : List (Var × LTy)} :
    TEnv.regions (TEnv.extend Γ bs) ⊆ Γ.regions ∪ {R | ∃ b ∈ bs, b.2.loc.pos.region = R} := by
  induction bs generalizing Γ with
  | nil => exact fun R h => Or.inl h
  | cons b bs ih =>
    intro R hR
    rcases ih hR with h | ⟨b', hb', rfl⟩
    · rcases TEnv.regions_update h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, List.mem_cons_self, (Set.mem_singleton_iff.1 h).symm⟩
    · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', rfl⟩

theorem CEnv.regions_update {C : CEnv} {l : Loc} {le : LocExpr} :
    CEnv.regions (Function.update C l (some le)) ⊆
      C.regions ∪ {R | R = l.pos.region ∨ R ∈ locRegions le.locs ∨ R ∈ le.bareRegions} := by
  rintro R ⟨l', le', h, hR⟩
  by_cases hl : l' = l
  · subst hl
    simp only [Function.update_self, Option.some.injEq] at h
    subst h
    rcases hR with rfl | hR | hR
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl hR))
    · exact Or.inr (Or.inr (Or.inr hR))
  · rw [Function.update_of_ne hl] at h
    exact Or.inl ⟨l', le', h, hR⟩

theorem AEnv.regionsOcc_update {A : AEnv} {R : Region} {s : AState} :
    AEnv.regionsOcc (Function.update A R (some s)) ⊆ A.regionsOcc ∪ {R} := by
  intro R' h
  by_cases hR : R' = R
  · exact Or.inr hR
  · simp only [AEnv.regionsOcc, Set.mem_setOf_eq, Function.update_of_ne hR] at h
    exact Or.inl h

theorem Pat.bareRegions_sub_list' {p : Pat} {ps : List Pat} (h : p ∈ ps) :
    p.bareRegions ⊆ Pat.listBareRegions ps := Pat.bareRegions_sub_list h

theorem Expr.regions_mem_loc {e : Expr} {l : Loc} (h : l ∈ e.locs) : l.pos.region ∈ e.regions := by
  simp only [Expr.regions, locRegions, List.mem_append, List.mem_map]
  exact Or.inl ⟨l, h, rfl⟩

theorem locRegions_sub {ls ls' : List Loc} (h : ls' ⊆ ls) {R : Region} (hR : R ∈ locRegions ls') :
    R ∈ locRegions ls := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hR
  exact List.mem_map_of_mem (h hl)


theorem Expr.regions_letloc_l (l : Loc) (le : LocExpr) (e : Expr) :
    l.pos.region ∈ (Expr.letloc l le e).regions := Expr.regions_mem_loc (by simp [Expr.locs])

theorem Expr.regions_letloc_le {l : Loc} {le : LocExpr} {e : Expr} {R : Region}
    (h : R ∈ locRegions le.locs ∨ R ∈ le.bareRegions) : R ∈ (Expr.letloc l le e).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.mem_append, List.mem_cons] at h ⊢
  tauto

theorem Expr.regions_letloc_e {l : Loc} {le : LocExpr} {e : Expr} {R : Region}
    (h : R ∈ e.regions) : R ∈ (Expr.letloc l le e).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.mem_append, List.mem_cons] at h ⊢
  tauto

theorem Expr.locs_letloc_e (l : Loc) (le : LocExpr) (e : Expr) : e.locs ⊆ (Expr.letloc l le e).locs := by
  simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem Expr.locs_letloc_le (l : Loc) (le : LocExpr) (e : Expr) : le.locs ⊆ (Expr.letloc l le e).locs := by
  simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)

/-- The region-side bookkeeping at a `letloc` rule: its continuation's inputs
extend the conclusion's by names its own subject carries. -/
theorem letloc_regions {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A A₁ : AEnv} {N N₁ U : LocSet}
    {l : Loc} {le : LocExpr} {e : Expr} {R : Region}
    (hA : A₁.regionsOcc ⊆ A.regionsOcc ∪ {l.pos.region})
    (hN : N₁.regions ⊆ N.regions ∪ {l.pos.region})
    (h : R ∈ InputRegions Γ Sg (Function.update C l (some le)) A₁ N₁ U e.regions) :
    R ∈ InputRegions Γ Sg C A N U (Expr.letloc l le e).regions := by
  have hl := InputRegions.inRs (Γ := Γ) (Sg := Sg) (C := C) (A := A) (N := N) (U := U)
    (Expr.regions_letloc_l l le e)
  refine InputRegions.mono InputRegions.inΓ InputRegions.inSg (fun R h => ?_) (fun R h => ?_)
    (fun R h => ?_) InputRegions.inU (fun R h => InputRegions.inRs (Expr.regions_letloc_e h)) h
  · rcases CEnv.regions_update h with h | h | h
    · exact InputRegions.inC h
    · rw [h]; exact hl
    · exact InputRegions.inRs (Expr.regions_letloc_le h)
  · rcases hA h with h | h
    · exact InputRegions.inA h
    · rw [Set.mem_singleton_iff.1 h]; exact hl
  · rcases hN h with h | h
    · exact InputRegions.inN h
    · rw [Set.mem_singleton_iff.1 h]; exact hl

theorem letloc_atoms {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A A₁ : AEnv} {N N₁ U : LocSet}
    {l : Loc} {le : LocExpr} {e : Expr} {a : Atom}
    (hA : A₁.atoms ⊆ A.atoms ∪ {l.atom})
    (hN : LocSet.atoms N₁ ⊆ LocSet.atoms N ∪ {l.atom})
    (h : a ∈ InputAtoms Γ Sg (Function.update C l (some le)) A₁ N₁ U e.locs) :
    a ∈ InputAtoms Γ Sg C A N U (Expr.letloc l le e).locs := by
  have hl : l.atom ∈ InputAtoms Γ Sg C A N U (Expr.letloc l le e).locs :=
    InputAtoms.loc (by simp [Expr.locs])
  refine InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg (fun b hb => ?_) (fun b hb => ?_)
    (fun b hb => ?_) InputAtoms.inU (fun b hb => InputAtoms.sub (Expr.locs_letloc_e l le e) hb) h
  · rcases CEnv.atoms_update hb with h | h | h
    · exact InputAtoms.inC h
    · rw [h]; exact hl
    · exact InputAtoms.sub (Expr.locs_letloc_le l le e) h
  · rcases hA hb with h | h
    · exact InputAtoms.inA h
    · rw [Set.mem_singleton_iff.1 h]; exact hl
  · rcases hN hb with h | h
    · exact InputAtoms.inN h
    · rw [Set.mem_singleton_iff.1 h]; exact hl

theorem LocSet.regions_diff_union {X Y Z : LocSet} {R : Region} (hY : ∀ l ∈ Y, l.pos.region = R) :
    ((X ∪ Y) \ Z).regions ⊆ X.regions ∪ {R} := fun R' h => by
  rcases LocSet.regions_union (LocSet.regions_mono Set.sdiff_subset h) with h | h
  · exact Or.inl h
  · exact Or.inr (LocSet.regions_of_region hY h)

theorem LocSet.atoms_diff_union {X Y Z : LocSet} {a : Atom} (hY : ∀ l ∈ Y, l.atom = a) :
    LocSet.atoms ((X ∪ Y) \ Z) ⊆ LocSet.atoms X ∪ {a} := fun a' h => by
  rcases LocSet.atoms_union (LocSet.atoms_mono Set.sdiff_subset h) with h | h
  · exact Or.inl h
  · exact Or.inr (LocSet.atoms_of_atom hY h)

theorem AEnv.regionsOcc_set_of {A : AEnv} {R : Region} {s : AState} :
    AEnv.regionsOcc (A.set R s) ⊆ A.regionsOcc ∪ {R} := AEnv.regionsOcc_update

set_option maxHeartbeats 400000 in
/-- The regions of the three outputs and of the result location, and the atom
of the result location, of a clause-complete derivation occur at its inputs or
in its subject. -/
theorem HasType.outputNames {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    (J.A'.regionsOcc ∪ J.N'.regions ∪ J.U'.regions ∪ {J.t.loc.pos.region} ⊆
      InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions) ∧
    J.t.loc.atom ∈ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete →
      (J.A'.regionsOcc ∪ J.N'.regions ∪ J.U'.regions ∪ {J.t.loc.pos.region} ⊆
        InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions) ∧
      J.t.loc.atom ∈ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs)
    (motive_2 := fun Θ J D => D.ClauseComplete →
      (J.A'.regionsOcc ∪ J.N'.regions ∪ J.U'.regions ∪ {J.t.loc.pos.region} ⊆
        InputRegions J.Γ J.Sg J.C J.A J.N J.U J.pat.regions) ∧
      J.t.loc.atom ∈ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _
    refine ⟨?_, InputAtoms.inΓ ⟨x, _, hΓ, rfl⟩⟩
    rintro R (((h | h) | h) | h)
    · exact InputRegions.inA h
    · exact InputRegions.inN h
    · exact InputRegions.inU h
    · rw [Set.mem_singleton_iff.1 h]; exact InputRegions.inΓ ⟨x, _, hΓ, rfl⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _
    refine ⟨?_, InputAtoms.loc (by simp [Expr.locs, Val.locs])⟩
    rintro R (((h | h) | h) | h)
    · exact InputRegions.inA h
    · exact InputRegions.inN h
    · exact InputRegions.inU h
    · rw [Set.mem_singleton_iff.1 h]
      exact InputRegions.inRs (Expr.regions_mem_loc (by simp [Expr.locs, Val.locs]))
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc
    obtain ⟨h₁r, -⟩ := ih₁ hcc.1
    obtain ⟨h₂r, h₂a⟩ := ih₂ hcc.2
    have ho₁ := lem_output_atoms D₁ hcc.1
    have hl : l ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by simp [Expr.locs]
    have hsub₁ : ∀ R ∈ e₁.regions, R ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions := fun R h => by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
        List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto
    have hsub₂ : ∀ R ∈ e₂.regions, R ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions := fun R h => by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
        List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto
    have hmid : ∀ R ∈ InputRegions Γ Sg C A N U e₁.regions,
        R ∈ InputRegions Γ Sg C A N U (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      fun R h => InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC
        InputRegions.inA InputRegions.inN InputRegions.inU (fun R h => InputRegions.inRs (hsub₁ R h)) h
    have hlr : l.pos.region ∈ InputRegions Γ Sg C A N U (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      InputRegions.inRs (Expr.regions_mem_loc hl)
    have hin : ∀ R ∈ InputRegions (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A' N' U' e₂.regions,
        R ∈ InputRegions Γ Sg C A N U (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions := by
      intro R h
      refine InputRegions.mono (fun R h => ?_) (fun R h => ?_) InputRegions.inC
        (fun R h => hmid R (h₁r (Or.inl (Or.inl (Or.inl h)))))
        (fun R h => hmid R (h₁r (Or.inl (Or.inl (Or.inr h)))))
        (fun R h => hmid R (h₁r (Or.inl (Or.inr h)))) (fun R h => InputRegions.inRs (hsub₂ R h)) h
      · rcases TEnv.regions_update h with h | h
        · exact InputRegions.inΓ h
        · rw [Set.mem_singleton_iff.1 h]; exact hlr
      · rcases LocSet.regions_union h with h | ⟨l', hl', rfl⟩
        · exact InputRegions.inSg h
        · rw [Set.mem_singleton_iff.1 hl']; exact hlr
    refine ⟨fun R h => hin R (h₂r h), ?_⟩
    have hsubl₁ : e₁.locs ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hsubl₂ : e₂.locs ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have hmida : ∀ a ∈ InputAtoms Γ Sg C A N U e₁.locs,
        a ∈ InputAtoms Γ Sg C A N U (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs :=
      fun a ha => InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC InputAtoms.inA
        InputAtoms.inN InputAtoms.inU (fun _ h => InputAtoms.sub hsubl₁ h) ha
    refine InputAtoms.mono (fun b hb => ?_) (fun b hb => ?_) InputAtoms.inC
      (fun b hb => hmida b (ho₁ (Or.inl (Or.inl hb))))
      (fun b hb => hmida b (ho₁ (Or.inl (Or.inr hb))))
      (fun b hb => hmida b (ho₁ (Or.inr hb)))
      (fun b hb => InputAtoms.sub hsubl₂ hb) h₂a
    · rcases TEnv.atoms_update hb with h | h
      · exact InputAtoms.inΓ h
      · rw [Set.mem_singleton_iff.1 h]; exact InputAtoms.loc hl
    · rcases LocSet.atoms_union hb with h | ⟨l', hl', rfl⟩
      · exact InputAtoms.inSg h
      · rw [Set.mem_singleton_iff.1 hl']; exact InputAtoms.loc hl
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have hm := List.getElem_mem h0 (l := pats)
    obtain ⟨hr, ha⟩ := ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩)
    refine ⟨fun R h => InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC
      InputRegions.inA InputRegions.inN InputRegions.inU
      (fun R h => InputRegions.inRs (Pat.regions_sub_case hm h)) (hr h), ?_⟩
    refine InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC InputAtoms.inA
      InputAtoms.inN InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) ha
    simp only [Expr.locs]
    exact fun _ hx => List.mem_append_right _ (Pat.locs_sub_list hm hx)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc
    obtain ⟨hr, ha⟩ := ih hcc
    have hA₁ : AEnv.regionsOcc (A.start DD Θ R L) ⊆ A.regionsOcc ∪ {(Loc.root L R).pos.region} :=
      AEnv.regionsOcc_update
    have hN₁ : (N ∪ rootFamily DD Θ L R).regions ⊆ N.regions ∪ {(Loc.root L R).pos.region} :=
      fun R' h => by
        rcases LocSet.regions_union h with h | h
        · exact Or.inl h
        · exact Or.inr (LocSet.regions_of_region (fun l hl => hl.2.1) h)
    refine ⟨fun R' h => letloc_regions hA₁ hN₁ (hr h), letloc_atoms (fun b hb => ?_) (fun b hb => ?_) ha⟩
    · rcases AEnv.atoms_start hb with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rcases LocSet.atoms_union hb with h | h
      · exact Or.inl h
      · exact Or.inr (LocSet.atoms_of_atom (fun l hl => hl.1) h)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc
    obtain ⟨hr, ha⟩ := ih hcc
    refine ⟨fun R' h => letloc_regions (l := ⟨L, ρ⟩) AEnv.regionsOcc_set_of
      (LocSet.regions_diff_union (fun l hl => hl.2.1)) (hr h),
      letloc_atoms (l := ⟨L, ρ⟩) (fun b hb => AEnv.atoms_set hF famDescUpdate_values hb)
      (LocSet.atoms_diff_union (fun l hl => hl.1)) ha⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc
    obtain ⟨hr, ha⟩ := ih hcc
    refine ⟨fun R' h => letloc_regions (l := ⟨L, ρ⟩) AEnv.regionsOcc_set_of
      (fun R' h => by
        rcases LocSet.regions_union h with h | h
        · exact Or.inl h
        · exact Or.inr (LocSet.regions_of_region (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h))
      (hr h),
      letloc_atoms (l := ⟨L, ρ⟩) (fun b hb => AEnv.atoms_set hF famUpdate_values hb)
      (fun b hb => by
        rcases LocSet.atoms_union hb with h | h
        · exact Or.inl h
        · exact Or.inr (LocSet.atoms_of_atom (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h))
      ha⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc
    obtain ⟨hr, ha⟩ := ih hcc
    refine ⟨fun R' h => letloc_regions (l := ⟨L, ρ⟩) AEnv.regionsOcc_set_of
      (fun R' h => by
        rcases LocSet.regions_union h with h | h
        · exact Or.inl h
        · exact Or.inr (LocSet.regions_of_region (fun l hl => hl.2.1) h))
      (hr h),
      letloc_atoms (l := ⟨L, ρ⟩) (fun b hb => AEnv.atoms_set hF famDescUpdate_values hb)
      (fun b hb => by
        rcases LocSet.atoms_union hb with h | h
        · exact Or.inl h
        · exact Or.inr (LocSet.atoms_of_atom (fun l hl => hl.1) h))
      ha⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF
    intros
    have hl : (⟨L, ρ⟩ : Loc) ∈ (Expr.datacon K ⟨L, ρ⟩ vs).locs := by simp [Expr.locs]
    have hlr := InputRegions.inRs (Γ := Γ) (Sg := Sg) (C := C) (A := A) (N := N) (U := U)
      (Expr.regions_mem_loc hl)
    refine ⟨?_, InputAtoms.loc hl⟩
    rintro R' (((h | h) | h) | h)
    · rcases AEnv.regionsOcc_set_of h with h | h
      · exact InputRegions.inA h
      · rw [Set.mem_singleton_iff.1 h]; exact hlr
    · exact InputRegions.inN (LocSet.regions_mono
        (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.sdiff_subset)) h)
    · rcases LocSet.regions_union h with h | h
      · exact InputRegions.inU (LocSet.regions_mono (Set.sdiff_subset.trans Set.sdiff_subset) h)
      · rw [LocSet.regions_of_region (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h]; exact hlr
    · rw [Set.mem_singleton_iff.1 h]; exact hlr
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout
    intros
    have hl : lout ∈ (Expr.app f locs vs).locs := by
      simp only [Expr.locs]; exact List.mem_append_left _ (List.mem_of_getElem? hout)
    have hlr := InputRegions.inRs (Γ := Γ) (Sg := Sg) (C := C) (A := A) (N := N) (U := U)
      (Expr.regions_mem_loc hl)
    refine ⟨?_, InputAtoms.loc hl⟩
    rintro R' (((h | h) | h) | h)
    · exact InputRegions.inA h
    · exact InputRegions.inN (LocSet.regions_mono Set.sdiff_subset h)
    · rcases LocSet.regions_union h with h | h
      · exact InputRegions.inU h
      · rw [LocSet.regions_of_region (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h]; exact hlr
    · rw [Set.mem_singleton_iff.1 h]; exact hlr
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc
    obtain ⟨hr, ha⟩ := ih hcc
    -- the masked outputs lie in the body's
    have hout : ∀ R', R' ∈ (A''.remove R).regionsOcc ∪ N'.regions ∪
        LocSet.regions {l | l ∈ U' ∧ l.pos.region ≠ R} ∪ {t.loc.pos.region} →
        R' ∈ A''.regionsOcc ∪ N'.regions ∪ U'.regions ∪ {t.loc.pos.region} := by
      rintro R' (((h | h) | h) | h)
      · refine Or.inl (Or.inl (Or.inl ?_))
        by_cases hR : R' = R
        · subst hR; simp [AEnv.regionsOcc, AEnv.remove] at h
        · simpa [AEnv.regionsOcc, AEnv.remove, Function.update_of_ne hR] using h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr (LocSet.regions_mono (fun l hl => hl.1) h))
      · exact Or.inr h
    refine ⟨fun R' h => InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC
      (fun R' h => ?_) InputRegions.inN InputRegions.inU
      (fun R' h => InputRegions.inRs (by simp [Expr.regions, Expr.bareRegions] at h ⊢; tauto))
      (hr (hout R' h)),
      InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC
        (fun b hb => InputAtoms.inA (AEnv.atoms_insertUnstarted hb)) InputAtoms.inN InputAtoms.inU
        (fun b hb => InputAtoms.sub (by simp [Expr.locs]) hb) ha⟩
    rcases AEnv.regionsOcc_update h with h | h
    · exact InputRegions.inA h
    · rw [Set.mem_singleton_iff.1 h]
      exact InputRegions.inRs (by simp [Expr.regions, Expr.bareRegions])
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc
    obtain ⟨hr, ha⟩ := ih hcc
    have hbs : ∀ b ∈ bs, b.2.loc ∈ (Pat.mk K bs e).locs := fun b hb => by
      simp only [Pat.locs]; exact List.mem_append_left _ (List.mem_map_of_mem hb)
    have hbr : ∀ b ∈ bs, b.2.loc.pos.region ∈ InputRegions Γ Sg C A N U (Pat.mk K bs e).regions :=
      fun b hb => InputRegions.inRs (by
        simp only [Pat.regions, List.mem_append]
        exact Or.inl (List.mem_map_of_mem (hbs b hb)))
    refine ⟨fun R' h => InputRegions.mono (fun R' h => ?_) (fun R' h => ?_) InputRegions.inC
      InputRegions.inA InputRegions.inN InputRegions.inU (fun R' h => InputRegions.inRs ?_) (hr h),
      InputAtoms.mono (fun b hb => ?_) (fun b hb => ?_) InputAtoms.inC InputAtoms.inA
        InputAtoms.inN InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) ha⟩
    · rcases TEnv.regions_extend h with h | ⟨b, hb, rfl⟩
      · exact InputRegions.inΓ h
      · exact hbr b hb
    · rcases LocSet.regions_union h with h | ⟨l, ⟨b, hb, rfl⟩, rfl⟩
      · exact InputRegions.inSg h
      · exact hbr b hb
    · simp only [Pat.regions, Expr.regions, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (locRegions_sub (by simp only [Pat.locs]; exact List.subset_append_right _ _) h)
      · right; simp only [Pat.bareRegions]; exact h
    · rcases TEnv.atoms_extend hb with h | ⟨b', hb', rfl⟩
      · exact InputAtoms.inΓ h
      · exact InputAtoms.loc (hbs b' hb')
    · rcases LocSet.atoms_union hb with h | ⟨l, ⟨b', hb', rfl⟩, rfl⟩
      · exact InputAtoms.inSg h
      · exact InputAtoms.loc (hbs b' hb')
    · simp only [Pat.locs]; exact List.subset_append_right _ _

end SoCal
