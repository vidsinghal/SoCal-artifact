/-
Every region a premise names is named by its conclusion (at a clause-complete
derivation), so a region absent from the root's judgment is absent from every
judgment of the derivation (`FreshD`), which lem:subst-reg reads.
-/
import SoCal.Results.SubstReg
import SoCal.Results.SubstLocNames
import SoCal.Results.DerivStructure
import SoCal.Results.PreservationLV

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

section
variable {J : Judg} {R : Region}
theorem rin_Γ (h : R ∈ TEnv.regions J.Γ) : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_Sg (h : R ∈ LocSet.regions J.Sg) : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_C (h : R ∈ CEnv.regions J.C) : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_A (h : R ∈ AEnv.regionsOcc J.A) : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_N (h : R ∈ LocSet.regions J.N) : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_U (h : R ∈ LocSet.regions J.U) : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_A' (h : R ∈ AEnv.regionsOcc J.A') : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_N' (h : R ∈ LocSet.regions J.N') : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_U' (h : R ∈ LocSet.regions J.U') : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; tauto
theorem rin_e (h : R ∈ J.e.regions) : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; exact Or.inl (Or.inr h)
theorem rin_t (h : R = J.t.loc.pos.region) : R ∈ RegRen.Judg.regionsIn J := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union]; exact Or.inr h

theorem regionsIn_cases (h : R ∈ RegRen.Judg.regionsIn J) :
    R ∈ TEnv.regions J.Γ ∨ R ∈ LocSet.regions J.Sg ∨ R ∈ CEnv.regions J.C ∨ R ∈ AEnv.regionsOcc J.A ∨
    R ∈ LocSet.regions J.N ∨ R ∈ LocSet.regions J.U ∨ R ∈ AEnv.regionsOcc J.A' ∨
    R ∈ LocSet.regions J.N' ∨ R ∈ LocSet.regions J.U' ∨ R ∈ J.e.regions ∨ R = J.t.loc.pos.region := by
  simp only [RegRen.Judg.regionsIn, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at h; tauto

/-- Input regions (with the subject's) of a judgment lie in its `regionsIn`. -/
theorem InputRegions.rin (h : R ∈ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions) : R ∈ RegRen.Judg.regionsIn J := by
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  exacts [rin_Γ h, rin_Sg h, rin_C h, rin_A h, rin_N h, rin_U h, rin_e h]
end

/-- A clause-complete derivation's whole region set is its inputs' and its
subject's. -/
theorem HasType.regionsIn_inputs {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) {R : Region}
    (h : R ∈ RegRen.Judg.regionsIn J) : R ∈ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions := by
  have ho := (D.outputNames hcc).1
  rcases regionsIn_cases h with h | h | h | h | h | h | h | h | h | h | h
  · exact InputRegions.inΓ h
  · exact InputRegions.inSg h
  · exact InputRegions.inC h
  · exact InputRegions.inA h
  · exact InputRegions.inN h
  · exact InputRegions.inU h
  · exact ho (Or.inl (Or.inl (Or.inl h)))
  · exact ho (Or.inl (Or.inl (Or.inr h)))
  · exact ho (Or.inl (Or.inr h))
  · exact Or.inr h
  · exact ho (Or.inr h)

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem PatType.regionsIn_inputs {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete) {R : Region}
    (h : R ∈ RegRen.PJudg.regionsIn J) :
    R ∈ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.pat.regions ∨ R = J.scrut.loc.pos.region := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    have ho := (D.outputNames hcc).1
    have hsub : ∀ R, R ∈ InputRegions (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U e.regions →
        R ∈ InputRegions Γ Sg C A N U (Pat.mk K bs e).regions := by
      intro R hR
      have hbr : ∀ b ∈ bs, b.2.loc.pos.region ∈ (Pat.mk K bs e).regions := by
        intro b hb
        simp only [Pat.regions, Pat.locs, locRegions, List.map_append, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨b.2.loc, ⟨b, hb, rfl⟩, rfl⟩)
      rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
      · rcases TEnv.regions_extend h with h | ⟨b, hb, rfl⟩
        · exact InputRegions.inΓ h
        · exact InputRegions.inRs (hbr b hb)
      · rcases LocSet.regions_union h with h | ⟨l, ⟨b, hb, rfl⟩, rfl⟩
        · exact InputRegions.inSg h
        · exact InputRegions.inRs (hbr b hb)
      · exact InputRegions.inC h
      · exact InputRegions.inA h
      · exact InputRegions.inN h
      · exact InputRegions.inU h
      · refine InputRegions.inRs ?_
        simp only [Pat.regions, Pat.locs, Pat.bareRegions, locRegions, List.map_append, List.mem_append] at h ⊢
        simp only [Expr.regions, locRegions, List.mem_append, Set.mem_setOf_eq] at h
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    simp only [RegRen.PJudg.regionsIn, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq] at h
    rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h | h
    · exact Or.inl (InputRegions.inΓ h)
    · exact Or.inl (InputRegions.inSg h)
    · exact Or.inl (InputRegions.inC h)
    · exact Or.inl (InputRegions.inA h)
    · exact Or.inl (InputRegions.inN h)
    · exact Or.inl (InputRegions.inU h)
    · exact Or.inl (hsub _ (ho (Or.inl (Or.inl (Or.inl h)))))
    · exact Or.inl (hsub _ (ho (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (hsub _ (ho (Or.inl (Or.inr h))))
    · exact Or.inl (InputRegions.inRs h)
    · exact Or.inl (hsub _ (ho (Or.inr h)))
    · exact Or.inr h

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- From a child's inputs and subject to the parent's region set. -/
theorem child_of_inputs {Jp : Judg} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {rs : List Region}
    (hΓ : ∀ R ∈ TEnv.regions Γ, R ∈ RegRen.Judg.regionsIn Jp)
    (hSg : ∀ R ∈ LocSet.regions Sg, R ∈ RegRen.Judg.regionsIn Jp)
    (hC : ∀ R ∈ CEnv.regions C, R ∈ RegRen.Judg.regionsIn Jp)
    (hA : ∀ R ∈ AEnv.regionsOcc A, R ∈ RegRen.Judg.regionsIn Jp)
    (hN : ∀ R ∈ LocSet.regions N, R ∈ RegRen.Judg.regionsIn Jp)
    (hU : ∀ R ∈ LocSet.regions U, R ∈ RegRen.Judg.regionsIn Jp)
    (hrs : ∀ R ∈ rs, R ∈ RegRen.Judg.regionsIn Jp) :
    ∀ R ∈ InputRegions Γ Sg C A N U rs, R ∈ RegRen.Judg.regionsIn Jp := by
  rintro R ((((((h | h) | h) | h) | h) | h) | h)
  exacts [hΓ R h, hSg R h, hC R h, hA R h, hN R h, hU R h, hrs R h]

theorem sub_loc_regions {e : Expr} {l : Loc} (h : l ∈ e.locs) : l.pos.region ∈ e.regions :=
  List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) h)

theorem Judg.regionsIn_inputs_aux {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {rs : List Region} {R : Region} (h : R ∈ InputRegions Γ Sg C A N U rs) :
    R ∈ TEnv.regions Γ ∨ R ∈ LocSet.regions Sg ∨ R ∈ CEnv.regions C ∨ R ∈ AEnv.regionsOcc A ∨
      R ∈ LocSet.regions N ∨ R ∈ LocSet.regions U ∨ R ∈ rs := by
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) <;> tauto

/-- Every region a premise names is named by its conclusion. -/
theorem DNode.child_regions (n c : DNode DD FD) (hc : c ∈ n.children) (hcc : n.CC) :
    ∀ R ∈ c.regionsIn, R ∈ n.regionsIn := by
  have hccc := (DNode.child_facts n c hc).1 hcc
  cases n with
  | e Θ Jp Dp =>
    -- reduce to the child's inputs and subject
    have red : ∀ {Θ₁ : Theta} {J : Judg} (D : HasType DD FD Θ₁ J), D.ClauseComplete →
        (∀ R ∈ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions, R ∈ RegRen.Judg.regionsIn Jp) →
        ∀ R ∈ RegRen.Judg.regionsIn J, R ∈ RegRen.Judg.regionsIn Jp :=
      fun D hccD h R hR => h R (D.regionsIn_inputs hccD hR)
    cases Dp with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      have hle : ∀ R ∈ e₁.regions, R ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions := by
        intro R h; simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
          List.map_append, List.mem_cons, List.mem_append] at h ⊢; tauto
      have hle₂ : ∀ R ∈ e₂.regions, R ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions := by
        intro R h; simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
          List.map_append, List.mem_cons, List.mem_append] at h ⊢; tauto
      have hlr : l.pos.region ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
        sub_loc_regions (by simp [Expr.locs])
      have h₁ : ∀ R ∈ InputRegions Γ Sg C A N U e₁.regions,
          R ∈ RegRen.Judg.regionsIn ⟨Γ, Sg, C, A, N, U, A'', N'', U'', .letE x ⟨τ₁, l⟩ e₁ e₂, t₂⟩ :=
        child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) (fun R h => rin_C h)
          (fun R h => rin_A h) (fun R h => rin_N h) (fun R h => rin_U h) (fun R h => rin_e (hle R h))
      rcases hc with rfl | rfl
      · exact red D₁ hccc h₁
      · refine red D₂ hccc (child_of_inputs ?_ ?_ (fun R h => rin_C h) ?_ ?_ ?_ fun R h => rin_e (hle₂ R h))
        · intro R h
          rcases TEnv.regions_update h with h | h
          · exact rin_Γ h
          · rw [Set.mem_singleton_iff.1 h]; exact rin_e hlr
        · intro R h
          rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
          · exact rin_Sg h
          · rw [Set.mem_singleton_iff.1 hm]; exact rin_e hlr
        · exact fun R h => h₁ R ((D₁.outputNames hcc.1).1 (Or.inl (Or.inl (Or.inl h))))
        · exact fun R h => h₁ R ((D₁.outputNames hcc.1).1 (Or.inl (Or.inl (Or.inr h))))
        · exact fun R h => h₁ R ((D₁.outputNames hcc.1).1 (Or.inl (Or.inr h)))
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      obtain ⟨-, -, -, hS, -⟩ := Dv.val_facts rfl
      rcases hc with rfl | ⟨i, rfl⟩
      · refine red Dv hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) (fun R h => rin_C h)
          (fun R h => rin_A h) (fun R h => rin_N h) (fun R h => rin_U h) fun R h => rin_e ?_)
        simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append,
          List.mem_append, List.append_nil] at h ⊢
        exact Or.inl (Or.inl h)
      · intro R hR
        rcases (Dpat i).regionsIn_inputs hccc hR with h | h
        · refine child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) (fun R h => rin_C h)
            (fun R h => rin_A h) (fun R h => rin_N h) (fun R h => rin_U h) (fun R h => rin_e ?_) R h
          have hsub := Pat.locs_sub_list (List.getElem_mem i.2)
          simp only [Pat.regions, locRegions, List.mem_append, List.mem_map] at h
          simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append,
            List.mem_append, List.mem_map]
          rcases h with ⟨m, hm, rfl⟩ | h
          · exact Or.inl (Or.inr ⟨m, hsub hm, rfl⟩)
          · exact Or.inr (Pat.bareRegions_sub_list (List.getElem_mem i.2) h)
        · exact rin_Sg ⟨ls, hS, h.symm⟩
    | tStart Γ Sg C A N U A'' N'' U' L R' τ e t hA hτ hfresh hN'' hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have hR' : R' ∈ (Expr.letloc (Loc.root L R') (.start R' τ) e).regions := by
        simp [Expr.regions, Expr.bareRegions, LocExpr.bareRegions]
      refine red D hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) ?_ ?_ ?_
        (fun R h => rin_U h) fun R h => rin_e ?_)
      · intro R h
        rcases CEnv.regions_update h with h | h | h | h
        · exact rin_C h
        · rw [h]; exact rin_e hR'
        · simp [LocExpr.locs, locRegions] at h
        · simp only [LocExpr.bareRegions, List.mem_singleton] at h; rw [h]; exact rin_e hR'
      · intro R h
        rcases AEnv.regionsOcc_update h with h | h
        · exact rin_A h
        · rw [Set.mem_singleton_iff.1 h]; exact rin_e hR'
      · intro R h
        rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
        · exact rin_N h
        · rw [hm.2.1]; exact rin_e hR'
      · simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
          List.map_append, List.mem_cons, List.mem_append] at h ⊢; tauto
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
        hothers hfresh hN'' hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have hρ : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).regions :=
        sub_loc_regions (l := ⟨L, ρ⟩) (by simp [Expr.locs])
      refine red D hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) ?_ ?_ ?_
        (fun R h => rin_U h) fun R h => rin_e ?_)
      · intro R h
        rcases CEnv.regions_update h with h | h | h | h
        · exact rin_C h
        · rw [h]; exact rin_e hρ
        · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_singleton] at h
          rw [h]; exact rin_e hρ
        · simp [LocExpr.bareRegions] at h
      · intro R h
        rcases AEnv.regionsOcc_set_of h with h | h
        · exact rin_A h
        · rw [Set.mem_singleton_iff.1 h]; exact rin_e hρ
      · intro R h
        rcases LocSet.regions_union (LocSet.regions_mono Set.sdiff_subset h) with h | ⟨m, hm, rfl⟩
        · exact rin_N h
        · rw [hm.2.1]; exact rin_e hρ
      · simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
          List.map_append, List.mem_cons, List.mem_append] at h ⊢; tauto
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have hρ : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regions :=
        sub_loc_regions (l := ⟨L, ρ⟩) (by simp [Expr.locs])
      refine red D hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) ?_ ?_ ?_
        (fun R h => rin_U h) fun R h => rin_e ?_)
      · intro R h
        rcases CEnv.regions_update h with h | h | h | h
        · exact rin_C h
        · rw [h]; exact rin_e hρ
        · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact rin_e hρ
          · exact rin_e hρ
        · simp [LocExpr.bareRegions] at h
      · intro R h
        rcases AEnv.regionsOcc_set_of h with h | h
        · exact rin_A h
        · rw [Set.mem_singleton_iff.1 h]; exact rin_e hρ
      · intro R h
        rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
        · exact rin_N h
        · rw [Set.mem_singleton_iff.1 hm]; exact rin_e hρ
      · simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
          List.map_append, List.mem_cons, List.mem_append] at h ⊢; tauto
    | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
        hN'' hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have hρ : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).regions :=
        sub_loc_regions (l := ⟨L, ρ⟩) (by simp [Expr.locs])
      refine red D hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) ?_ ?_ ?_
        (fun R h => rin_U h) fun R h => rin_e ?_)
      · intro R h
        rcases CEnv.regions_update h with h | h | h | h
        · exact rin_C h
        · rw [h]; exact rin_e hρ
        · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_singleton] at h
          rw [h]; exact rin_e hρ
        · simp [LocExpr.bareRegions] at h
      · intro R h
        rcases AEnv.regionsOcc_set_of h with h | h
        · exact rin_A h
        · rw [Set.mem_singleton_iff.1 h]; exact rin_e hρ
      · intro R h
        rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
        · exact rin_N h
        · rw [hm.2.1]; exact rin_e hρ
      · simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
          List.map_append, List.mem_cons, List.mem_append] at h ⊢; tauto
    | tRegion Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine red D hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) (fun R h => rin_C h)
        ?_ (fun R h => rin_N h) (fun R h => rin_U h) fun R h => rin_e ?_)
      · intro R h
        rcases AEnv.regionsOcc_update h with h | h
        · exact rin_A h
        · rw [Set.mem_singleton_iff.1 h]; exact rin_e (by simp [Expr.regions, Expr.bareRegions])
      · simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_cons, List.mem_append] at h ⊢; tauto
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dfac Dself =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      have hv : ∀ n, ∀ R ∈ (Expr.val (vs.getD n (.var ⟨0⟩))).regions,
          R ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions := by
        intro n R h
        cases hg : vs.getD n (.var ⟨0⟩) with
        | var y => rw [hg] at h; simp [Expr.regions, Expr.locs, Expr.bareRegions, Val.locs, locRegions] at h
        | locval l =>
          rw [hg] at h
          simp only [Expr.regions, Expr.locs, Expr.bareRegions, Val.locs, locRegions, List.map_cons,
            List.map_nil, List.append_nil, List.mem_singleton] at h
          subst h
          have hl : Val.locval l ∈ vs := by
            by_cases hn : n < vs.length
            · rw [← hg]; exact getD_mem hn _
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hg; cases hg
          exact sub_loc_regions (by simp [Expr.locs]; exact Or.inr ⟨_, hl, by simp [Val.locs]⟩)
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩
      · exact red _ hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) (fun R h => rin_C h)
          (fun R h => rin_A h) (fun R h => rin_N h) (fun R h => rin_U h) fun R h => rin_e (hv _ R h))
      · exact red _ hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) (fun R h => rin_C h)
          (fun R h => rin_A h) (fun R h => rin_N h) (fun R h => rin_U h) fun R h => rin_e (hv _ R h))
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro _ _ _ _ _ _ _ _ _ _ _ _ _ Dargs =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      refine red _ hccc (child_of_inputs (fun R h => rin_Γ h) (fun R h => rin_Sg h) (fun R h => rin_C h)
          (fun R h => rin_A h) (fun R h => rin_N h) (fun R h => rin_U h) fun R h => rin_e ?_)
      cases hg : vs[i] with
      | var y => rw [hg] at h; simp [Expr.regions, Expr.locs, Expr.bareRegions, Val.locs, locRegions] at h
      | locval l =>
        rw [hg] at h
        simp only [Expr.regions, Expr.locs, Expr.bareRegions, Val.locs, locRegions, List.map_cons,
          List.map_nil, List.append_nil, List.mem_singleton] at h
        subst h
        exact sub_loc_regions (by
          simp only [Expr.locs, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨.locval l, hg ▸ List.getElem_mem i.2, by simp [Val.locs]⟩)
  | p Θ Jp Dp =>
    cases Dp with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      intro R hR
      have hbr : ∀ b ∈ bs, b.2.loc.pos.region ∈ (Pat.mk K bs e).regions := by
        intro b hb
        simp only [Pat.regions, Pat.locs, locRegions, List.map_append, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨b.2.loc, ⟨b, hb, rfl⟩, rfl⟩)
      have hP : ∀ R ∈ (Pat.mk K bs e).regions, R ∈ RegRen.PJudg.regionsIn
          ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', .mk K bs e, t⟩ := by
        intro R h; simp only [RegRen.PJudg.regionsIn, Set.mem_union, Set.mem_setOf_eq]
        exact Or.inl (Or.inr h)
      have hI : ∀ R ∈ InputRegions Γ Sg C A N U [], R ∈ RegRen.PJudg.regionsIn
          ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', .mk K bs e, t⟩ := by
        rintro R ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · simp at h
      rcases Judg.regionsIn_inputs_aux (D.regionsIn_inputs hcc hR) with h | h | h | h | h | h | h
      · rcases TEnv.regions_extend h with h | ⟨b, hb, rfl⟩
        · exact hI R (InputRegions.inΓ h)
        · exact hP _ (hbr b hb)
      · rcases LocSet.regions_union h with h | ⟨m, ⟨b, hb, rfl⟩, rfl⟩
        · exact hI R (InputRegions.inSg h)
        · exact hP _ (hbr b hb)
      · exact hI R (InputRegions.inC h)
      · exact hI R (InputRegions.inA h)
      · exact hI R (InputRegions.inN h)
      · exact hI R (InputRegions.inU h)
      · refine hP R ?_
        simp only [Pat.regions, Pat.locs, Pat.bareRegions, locRegions, List.map_append, List.mem_append]
        simp only [Expr.regions, locRegions, List.mem_append] at h
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A region absent from a clause-complete derivation's root judgment is
absent from every judgment of it. -/
theorem DNode.freshD_of (Rf : Region) (n : DNode DD FD) (hcc : n.CC) (h : Rf ∉ n.regionsIn) :
    RegRen.FreshD Rf n := by
  intro a
  induction a generalizing n with
  | nil =>
    intro m hm
    simp only [DNode.subAt, Option.some.injEq] at hm
    subst hm; exact h
  | cons i a ih =>
    intro m hm
    simp only [DNode.subAt] at hm
    cases hc : n.children[i]? with
    | none => simp [hc] at hm
    | some c =>
      rw [hc, Option.bind_some] at hm
      have hmem := List.mem_of_getElem? hc
      exact ih c ((DNode.child_facts n c hmem).1 hcc)
        (fun hR => h (DNode.child_regions n c hmem hcc Rf hR)) m hm

end SoCal
