/-
lem:output-atoms: the output triple names no atom the judgment does not carry.
-/
import SoCal.StaticDefs

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Atoms of the environments under the rules' operations -/

theorem LocSet.atoms_mono {X Y : LocSet} (h : X ⊆ Y) : X.atoms ⊆ Y.atoms :=
  fun _ ⟨l, hl, e⟩ => ⟨l, h hl, e⟩

theorem LocSet.atoms_union {X Y : LocSet} : (X ∪ Y).atoms ⊆ X.atoms ∪ Y.atoms := by
  rintro a ⟨l, hl | hl, rfl⟩
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr ⟨l, hl, rfl⟩

theorem LocSet.atoms_of_atom {X : LocSet} {L : Atom} (h : ∀ l ∈ X, l.atom = L) :
    X.atoms ⊆ {L} := by
  rintro a ⟨l, hl, rfl⟩
  exact h l hl

theorem TEnv.atoms_update {Γ : TEnv} {x : Var} {t : LTy} :
    TEnv.atoms (Function.update Γ x (some t)) ⊆ Γ.atoms ∪ {t.loc.atom} := by
  rintro a ⟨y, t', h, rfl⟩
  by_cases hy : y = x
  · subst hy
    simp only [Function.update_self, Option.some.injEq] at h
    subst h
    exact Or.inr rfl
  · rw [Function.update_of_ne hy] at h
    exact Or.inl ⟨y, t', h, rfl⟩

theorem TEnv.atoms_extend {Γ : TEnv} {bs : List (Var × LTy)} :
    TEnv.atoms (TEnv.extend Γ bs) ⊆ Γ.atoms ∪ {a | ∃ b ∈ bs, b.2.loc.atom = a} := by
  induction bs generalizing Γ with
  | nil => exact fun a h => Or.inl h
  | cons b bs ih =>
    intro a ha
    rcases ih ha with h | ⟨b', hb', rfl⟩
    · rcases TEnv.atoms_update h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, List.mem_cons_self, (Set.mem_singleton_iff.1 h).symm⟩
    · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', rfl⟩

theorem CEnv.atoms_update {C : CEnv} {l : Loc} {le : LocExpr} :
    CEnv.atoms (Function.update C l (some le)) ⊆ C.atoms ∪ {a | a = l.atom ∨ a ∈ locAtoms le.locs} := by
  rintro a ⟨l', le', h, ha⟩
  by_cases hl : l' = l
  · subst hl
    simp only [Function.update_self, Option.some.injEq] at h
    subst h
    rcases ha with rfl | ha
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ha)
  · rw [Function.update_of_ne hl] at h
    exact Or.inl ⟨l', le', h, ha⟩

theorem AEnv.atoms_start {A : AEnv} {R : Region} {L : Atom} :
    (A.start DD Θ R L).atoms ⊆ A.atoms ∪ {L} := by
  rintro a ⟨R', F, π, h, hF⟩
  by_cases hR : R' = R
  · subst hR
    simp only [AEnv.start, Function.update_self, Option.some.injEq, AState.started.injEq] at h
    subst h
    simp only [constFam] at hF
    split_ifs at hF
    exact Or.inr (Option.some.inj hF).symm
  · simp only [AEnv.start, Function.update_of_ne hR] at h
    exact Or.inl ⟨R', F, π, h, hF⟩

theorem AEnv.atoms_remove {A : AEnv} {R : Region} : (A.remove R).atoms ⊆ A.atoms := by
  rintro a ⟨R', F, π, h, hF⟩
  by_cases hR : R' = R
  · subst hR; simp [AEnv.remove] at h
  · exact ⟨R', F, π, by simpa [AEnv.remove, Function.update_of_ne hR] using h, hF⟩

theorem AEnv.atoms_insertUnstarted {A : AEnv} {R : Region} :
    (A.insertUnstarted R).atoms ⊆ A.atoms := by
  rintro a ⟨R', F, π, h, hF⟩
  by_cases hR : R' = R
  · subst hR
    simp [AEnv.insertUnstarted] at h
  · simp only [AEnv.insertUnstarted, Function.update_of_ne hR] at h
    exact ⟨R', F, π, h, hF⟩

/-- A started family replaced by one whose every value is the old family's or
`L`. -/
theorem AEnv.atoms_set {A : AEnv} {R : Region} {F F' : Path → Option Atom} {L : Atom}
    (hA : A R = some (.started F)) (hF' : ∀ π a, F' π = some a → F π = some a ∨ a = L) :
    (A.set R (.started F')).atoms ⊆ A.atoms ∪ {L} := by
  rintro a ⟨R', G, π, h, hG⟩
  by_cases hR : R' = R
  · subst hR
    simp only [AEnv.set, Function.update_self, Option.some.injEq, AState.started.injEq] at h
    subst h
    rcases hF' π a hG with h | h
    · exact Or.inl ⟨R', F, π, hA, h⟩
    · exact Or.inr h
  · simp only [AEnv.set, Function.update_of_ne hR] at h
    exact Or.inl ⟨R', G, π, h, hG⟩

theorem famDescUpdate_values {F : Path → Option Atom} {R : Region} {π : Path} {L : Atom} :
    ∀ π' a, famDescUpdate DD Θ F R π L π' = some a → F π' = some a ∨ a = L := by
  intro π' a h
  simp only [famDescUpdate] at h
  split_ifs at h
  · exact Or.inr (Option.some.inj h).symm
  · exact Or.inl h

theorem famUpdate_values {F : Path → Option Atom} {π : Path} {L : Atom} :
    ∀ π' a, famUpdate F π L π' = some a → F π' = some a ∨ a = L := by
  intro π' a h
  by_cases hπ : π' = π
  · subst hπ
    simp only [famUpdate, Function.update_self, Option.some.injEq] at h
    exact Or.inr h.symm
  · simp only [famUpdate, Function.update_of_ne hπ] at h
    exact Or.inl h

theorem Pat.locs_sub_list {p : Pat} {ps : List Pat} (h : p ∈ ps) : p.locs ⊆ Pat.listLocs ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listLocs]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

/-! ### The statement -/

/-- The atoms a judgment carries at its inputs: those of the six input
components and of a list of locations (the subject's). -/
def InputAtoms (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (ls : List Loc) :
    Set Atom :=
  Γ.atoms ∪ Sg.atoms ∪ C.atoms ∪ A.atoms ∪ N.atoms ∪ U.atoms ∪ {a | a ∈ locAtoms ls}

/-- The atoms of an output triple. -/
def OutputAtoms (A : AEnv) (N U : LocSet) : Set Atom := A.atoms ∪ N.atoms ∪ U.atoms

theorem mem_locAtoms {l : Loc} {ls : List Loc} (h : l ∈ ls) : l.atom ∈ locAtoms ls :=
  List.mem_map_of_mem h

/-- The input atoms grow with their components. -/
theorem InputAtoms.mono {Γ Γ' : TEnv} {Sg Sg' : LocSet} {C C' : CEnv} {A A' : AEnv}
    {N N' U U' : LocSet} {ls ls' : List Loc} {a : Atom}
    (hΓ : Γ.atoms ⊆ InputAtoms Γ' Sg' C' A' N' U' ls')
    (hSg : Sg.atoms ⊆ InputAtoms Γ' Sg' C' A' N' U' ls')
    (hC : C.atoms ⊆ InputAtoms Γ' Sg' C' A' N' U' ls')
    (hA : A.atoms ⊆ InputAtoms Γ' Sg' C' A' N' U' ls')
    (hN : N.atoms ⊆ InputAtoms Γ' Sg' C' A' N' U' ls')
    (hU : U.atoms ⊆ InputAtoms Γ' Sg' C' A' N' U' ls')
    (hls : ∀ a ∈ locAtoms ls, a ∈ InputAtoms Γ' Sg' C' A' N' U' ls')
    (ha : a ∈ InputAtoms Γ Sg C A N U ls) : a ∈ InputAtoms Γ' Sg' C' A' N' U' ls' := by
  rcases ha with ((((((h | h) | h) | h) | h) | h) | h)
  · exact hΓ h
  · exact hSg h
  · exact hC h
  · exact hA h
  · exact hN h
  · exact hU h
  · exact hls a h

section
variable {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {ls : List Loc}

theorem InputAtoms.inΓ : Γ.atoms ⊆ InputAtoms Γ Sg C A N U ls :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
theorem InputAtoms.inSg : Sg.atoms ⊆ InputAtoms Γ Sg C A N U ls :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
theorem InputAtoms.inC : C.atoms ⊆ InputAtoms Γ Sg C A N U ls :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem InputAtoms.inA : A.atoms ⊆ InputAtoms Γ Sg C A N U ls :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))
theorem InputAtoms.inN : N.atoms ⊆ InputAtoms Γ Sg C A N U ls :=
  fun _ h => Or.inl (Or.inl (Or.inr h))
theorem InputAtoms.inU : U.atoms ⊆ InputAtoms Γ Sg C A N U ls :=
  fun _ h => Or.inl (Or.inr h)
theorem InputAtoms.inLs {a : Atom} (h : a ∈ locAtoms ls) : a ∈ InputAtoms Γ Sg C A N U ls :=
  Or.inr h
theorem InputAtoms.loc {l : Loc} (h : l ∈ ls) : l.atom ∈ InputAtoms Γ Sg C A N U ls :=
  Or.inr (mem_locAtoms h)
theorem InputAtoms.sub {ls' : List Loc} (h : ls' ⊆ ls) {a : Atom} (ha : a ∈ locAtoms ls') :
    a ∈ InputAtoms Γ Sg C A N U ls := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  exact InputAtoms.loc (h hl)
end

theorem OutputAtoms.sub {A : AEnv} {N U : LocSet} {X : Set Atom}
    (hA : A.atoms ⊆ X) (hN : N.atoms ⊆ X) (hU : U.atoms ⊆ X) : OutputAtoms A N U ⊆ X := by
  rintro a ((h | h) | h)
  · exact hA h
  · exact hN h
  · exact hU h

/-- lem:output-atoms (The output triple names no atom the judgment does not
carry). In a clause-complete derivation of `Γ;Σ;C;A;N;U ⊢ A_o;N_o;U_o; e : τ̂`,
every location atom occurring in `A_o`, `N_o` or `U_o` occurs in `e` or in one
of the six input components. (`wfdecl` is not needed and is dropped: a
stronger statement.) -/
theorem lem_output_atoms {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    OutputAtoms J.A' J.N' J.U' ⊆ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete →
      OutputAtoms J.A' J.N' J.U' ⊆ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs)
    (motive_2 := fun Θ J D => D.ClauseComplete →
      OutputAtoms J.A' J.N' J.U' ⊆ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar =>
    intros
    exact OutputAtoms.sub InputAtoms.inA InputAtoms.inN InputAtoms.inU
  case tLoc =>
    intros
    exact OutputAtoms.sub InputAtoms.inA InputAtoms.inN InputAtoms.inU
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc
    have h₁ := ih₁ hcc.1
    have h₂ := ih₂ hcc.2
    have hl : l.atom ∈ InputAtoms Γ Sg C A N U (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs :=
      InputAtoms.loc (by simp [Expr.locs])
    have hsub₁ : e₁.locs ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hsub₂ : e₂.locs ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    -- the first premise's output, placed
    have hmid : ∀ a ∈ InputAtoms Γ Sg C A N U e₁.locs,
        a ∈ InputAtoms Γ Sg C A N U (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs :=
      fun a ha => InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC InputAtoms.inA
        InputAtoms.inN InputAtoms.inU (fun _ h => InputAtoms.sub hsub₁ h) ha
    intro a ha
    refine InputAtoms.mono (fun b hb => ?_) (fun b hb => ?_) InputAtoms.inC
      (fun b hb => hmid b (h₁ (Or.inl (Or.inl hb))))
      (fun b hb => hmid b (h₁ (Or.inl (Or.inr hb))))
      (fun b hb => hmid b (h₁ (Or.inr hb)))
      (fun b hb => InputAtoms.sub hsub₂ hb) (h₂ ha)
    · rcases TEnv.atoms_update hb with h | h
      · exact InputAtoms.inΓ h
      · rw [Set.mem_singleton_iff.1 h]; exact hl
    · rcases LocSet.atoms_union hb with h | ⟨l', hl', rfl⟩
      · exact InputAtoms.inSg h
      · rw [Set.mem_singleton_iff.1 hl']; exact hl
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have h := ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩)
    intro a ha
    refine InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC InputAtoms.inA InputAtoms.inN
      InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) (h ha)
    simp only [Expr.locs]
    exact fun _ hx => List.mem_append_right _ (Pat.locs_sub_list (List.getElem_mem h0) hx)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc
    have h := ih hcc
    have hL : L ∈ InputAtoms Γ Sg C A N U (Expr.letloc (Loc.root L R) (.start R τ) e).locs :=
      InputAtoms.loc (l := Loc.root L R) (by simp [Expr.locs])
    intro a ha
    refine InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg (fun b hb => ?_) (fun b hb => ?_)
      (fun b hb => ?_) InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) (h ha)
    · rcases CEnv.atoms_update hb with h | h | h
      · exact InputAtoms.inC h
      · subst h; exact hL
      · simp [LocExpr.locs, locAtoms] at h
    · rcases AEnv.atoms_start hb with h | h
      · exact InputAtoms.inA h
      · rw [Set.mem_singleton_iff.1 h]; exact hL
    · rcases LocSet.atoms_union hb with h | h
      · exact InputAtoms.inN h
      · rw [Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h)]; exact hL
    · simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc
    have h := ih hcc
    have hL : L ∈ InputAtoms Γ Sg C A N U (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).locs :=
      InputAtoms.loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    intro a ha
    refine InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg (fun b hb => ?_) (fun b hb => ?_)
      (fun b hb => ?_) InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) (h ha)
    · rcases CEnv.atoms_update hb with h | h | h
      · exact InputAtoms.inC h
      · subst h; exact hL
      · exact InputAtoms.sub (by simp [Expr.locs, LocExpr.locs]) h
    · rcases AEnv.atoms_set hF famDescUpdate_values hb with h | h
      · exact InputAtoms.inA h
      · rw [Set.mem_singleton_iff.1 h]; exact hL
    · rcases LocSet.atoms_union (LocSet.atoms_mono Set.sdiff_subset hb) with h | h
      · exact InputAtoms.inN h
      · rw [Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h)]; exact hL
    · simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc
    have h := ih hcc
    have hL : L ∈ InputAtoms Γ Sg C A N U
        (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).locs :=
      InputAtoms.loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    intro a ha
    refine InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg (fun b hb => ?_) (fun b hb => ?_)
      (fun b hb => ?_) InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) (h ha)
    · rcases CEnv.atoms_update hb with h | h | h
      · exact InputAtoms.inC h
      · subst h; exact hL
      · exact InputAtoms.sub (by simp [Expr.locs, LocExpr.locs]) h
    · rcases AEnv.atoms_set hF famUpdate_values hb with h | h
      · exact InputAtoms.inA h
      · rw [Set.mem_singleton_iff.1 h]; exact hL
    · rcases LocSet.atoms_union hb with h | ⟨l', hl', rfl⟩
      · exact InputAtoms.inN h
      · rw [Set.mem_singleton_iff.1 hl']; exact hL
    · simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc
    have h := ih hcc
    have hL : L ∈ InputAtoms Γ Sg C A N U (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).locs :=
      InputAtoms.loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    intro a ha
    refine InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg (fun b hb => ?_) (fun b hb => ?_)
      (fun b hb => ?_) InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) (h ha)
    · rcases CEnv.atoms_update hb with h | h | h
      · exact InputAtoms.inC h
      · subst h; exact hL
      · exact InputAtoms.sub (by simp [Expr.locs, LocExpr.locs]) h
    · rcases AEnv.atoms_set hF famDescUpdate_values hb with h | h
      · exact InputAtoms.inA h
      · rw [Set.mem_singleton_iff.1 h]; exact hL
    · rcases LocSet.atoms_union hb with h | h
      · exact InputAtoms.inN h
      · rw [Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h)]; exact hL
    · simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF
    intros
    have hL : L ∈ InputAtoms Γ Sg C A N U (Expr.datacon K ⟨L, ρ⟩ vs).locs :=
      InputAtoms.loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    refine OutputAtoms.sub (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)
    · rcases AEnv.atoms_set hF famDescUpdate_values hb with h | h
      · exact InputAtoms.inA h
      · rw [Set.mem_singleton_iff.1 h]; exact hL
    · exact InputAtoms.inN (LocSet.atoms_mono
        (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.sdiff_subset)) hb)
    · rcases LocSet.atoms_union hb with h | h
      · exact InputAtoms.inU (LocSet.atoms_mono (Set.sdiff_subset.trans Set.sdiff_subset) h)
      · rw [Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => by rw [hl]) h)]; exact hL
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout
    intros
    have hl : lout.atom ∈ InputAtoms Γ Sg C A N U (Expr.app f locs vs).locs :=
      InputAtoms.loc (by
        simp only [Expr.locs]
        exact List.mem_append_left _ (List.mem_of_getElem? hout))
    refine OutputAtoms.sub InputAtoms.inA (fun b hb => InputAtoms.inN (LocSet.atoms_mono
      Set.sdiff_subset hb)) (fun b hb => ?_)
    rcases LocSet.atoms_union hb with h | ⟨l', hl', rfl⟩
    · exact InputAtoms.inU h
    · rw [Set.mem_singleton_iff.1 hl']; exact hl
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc
    have h := ih hcc
    intro a ha
    -- the masked outputs are contained in the body's
    have ha' : a ∈ OutputAtoms A'' N' U' := by
      rcases ha with ((h' | h') | ⟨l, hl, rfl⟩)
      · exact Or.inl (Or.inl (AEnv.atoms_remove h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨l, hl.1, rfl⟩
    exact InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC
      (fun b hb => InputAtoms.inA (AEnv.atoms_insertUnstarted hb)) InputAtoms.inN InputAtoms.inU
      (fun b hb => InputAtoms.sub (by simp [Expr.locs]) hb) (h ha')
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc
    have h := ih hcc
    have hbs : ∀ b ∈ bs, b.2.loc.atom ∈ InputAtoms Γ Sg C A N U (Pat.mk K bs e).locs :=
      fun b hb => InputAtoms.loc (by
        simp only [Pat.locs]
        exact List.mem_append_left _ (List.mem_map_of_mem hb))
    intro a ha
    refine InputAtoms.mono (fun b hb => ?_) (fun b hb => ?_) InputAtoms.inC InputAtoms.inA
      InputAtoms.inN InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) (h ha)
    · rcases TEnv.atoms_extend hb with h | ⟨b', hb', rfl⟩
      · exact InputAtoms.inΓ h
      · exact hbs b' hb'
    · rcases LocSet.atoms_union hb with h | ⟨l', ⟨b', hb', rfl⟩, rfl⟩
      · exact InputAtoms.inSg h
      · exact hbs b' hb'
    · simp only [Pat.locs]; exact List.subset_append_right _ _

/-- lem:output-atoms at T-Pattern's clause judgment: every location atom of the
outputs occurs in the six inputs or in the clause (its binders' locations and
its branch). Stronger than the statement's reading, which also admits the
scrutinee's located type. -/
theorem lem_output_atoms_pat {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete) :
    OutputAtoms J.A' J.N' J.U' ⊆ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    have h := lem_output_atoms D hcc
    have hbs : ∀ b ∈ bs, b.2.loc.atom ∈ InputAtoms Γ Sg C A N U (Pat.mk K bs e).locs :=
      fun b hb => InputAtoms.loc (by
        simp only [Pat.locs]
        exact List.mem_append_left _ (List.mem_map_of_mem hb))
    intro a ha
    refine InputAtoms.mono (fun b hb => ?_) (fun b hb => ?_) InputAtoms.inC InputAtoms.inA
      InputAtoms.inN InputAtoms.inU (fun b hb => InputAtoms.sub ?_ hb) (h ha)
    · rcases TEnv.atoms_extend hb with h | ⟨b', hb', rfl⟩
      · exact InputAtoms.inΓ h
      · exact hbs b' hb'
    · rcases LocSet.atoms_union hb with h | ⟨l', ⟨b', hb', rfl⟩, rfl⟩
      · exact InputAtoms.inSg h
      · exact hbs b' hb'
    · simp only [Pat.locs]; exact List.subset_append_right _ _

end SoCal
