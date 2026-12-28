/-
lem:phi-monotone (Monotonicity of started allocation regions),
lem:unkeyed-pending (A pending location in an unkeyed region is never removed)
and cor:unkeyed-not-settled.
-/
import SoCal.Results.AllocDomain
import SoCal.Results.DerivStructure

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `A(R)` is an allocation function. -/
def AEnv.Started (A : AEnv) (R : Region) : Prop := ∃ F, A R = some (.started F)

theorem AEnv.set_of_ne {A : AEnv} {R R' : Region} (h : R ≠ R') (ap : AState) :
    A.set R' ap R = A R := by simp [AEnv.set, Function.update_of_ne h]

theorem AEnv.start_of_ne {A : AEnv} {R R' : Region} (h : R ≠ R') (L : Atom) :
    A.start DD Θ R' L R = A R := by simp [AEnv.start, Function.update_of_ne h]

theorem AEnv.insertUnstarted_of_ne {A : AEnv} {R R' : Region} (h : R ≠ R') :
    A.insertUnstarted R' R = A R := by simp [AEnv.insertUnstarted, Function.update_of_ne h]

theorem AObs.keyed {A : AEnv} {ρ : Pos} {o : Obs} (h : AObs DD Θ A ρ o) : (A ρ.region).isSome := by
  obtain ⟨-, ⟨hA, -⟩ | ⟨F, L, hA, -⟩⟩ := h <;> simp [hA]

theorem AObs.phi_unstarted {A : AEnv} {ρ : Pos} (h : AObs DD Θ A ρ .phi) :
    A ρ.region = some .unstarted := by
  obtain ⟨-, ⟨hA, -⟩ | ⟨F, L, -, -, h'⟩⟩ := h
  · exact hA
  · cases h'

/-! ### lem:phi-monotone, outward -/

theorem AEnv.Started.set {A : AEnv} {R R' : Region} (h : A.Started R) (F' : Path → Option Atom) :
    (A.set R' (.started F')).Started R := by
  by_cases e : R = R'
  · subst e; exact ⟨F', by simp [AEnv.set]⟩
  · rw [AEnv.Started, AEnv.set_of_ne e]; exact h

/-- lem:phi-monotone, the outward part: along a clause-complete derivation, a
region started at the input is started at the output. (`⊢wfdecl` is not
needed.) -/
theorem HasType.started_out {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ R, J.A.Started R → J.A'.Started R := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ R, J.A.Started R → J.A'.Started R)
    (motive_2 := fun Θ J D => D.ClauseComplete → ∀ R, J.A.Started R → J.A'.Started R)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; assumption
  case tLoc => intros; assumption
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R h
    exact ih₂ hcc.2 R (ih₁ hcc.1 R h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R h
    obtain ⟨hne, -, hcl⟩ := hcc
    exact ihp ⟨0, List.length_pos_of_ne_nil hne⟩ (hcl _) R h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R' τ e t hA hτ hfresh hN'' hres D ih hcc R h
    refine ih hcc R ?_
    by_cases hRR : R = R'
    · subst hRR; exact ⟨constFam DD Θ R L, by simp [AEnv.start]⟩
    · obtain ⟨F, hF⟩ := h
      exact ⟨F, by simpa [AEnv.start, Function.update_of_ne hRR] using hF⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc R h
    exact ih hcc R (h.set _)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc R h
    exact ih hcc R (h.set _)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc R h
    exact ih hcc R (h.set _)
  case tData =>
    intros; rename_i h
    exact h.set _
  case tApp => intros; assumption
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc R h
    have hR : R ≠ R' := by
      rintro rfl
      obtain ⟨F, hF⟩ := h
      exact hfresh.2.2.2.1 (by simpa [AEnv.regionsOcc] using congrArg Option.isSome hF)
    obtain ⟨F', hF'⟩ := ih hcc R (by
      obtain ⟨F, hF⟩ := h
      exact ⟨F, by simpa [AEnv.insertUnstarted, Function.update_of_ne hR] using hF⟩)
    exact ⟨F', by simpa [AEnv.remove, Function.update_of_ne hR] using hF'⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc R h
    exact ih hcc R h

/-! ### lem:phi-monotone, inward -/

/-- From a node to a premise: the region set grows and started regions stay
started. -/
theorem DNode.child_phi (n c : DNode DD FD) (hc : c ∈ n.children) (hcc : n.CC) :
    n.inA.regions ⊆ c.inA.regions ∧ ∀ R, n.inA.Started R → c.inA.Started R := by
  cases n with
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨subset_rfl, fun _ h => h⟩
      · exact ⟨(lem_aenv_domain_grows D₁ hcc.1).1, D₁.started_out hcc.1⟩
    | tCase =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩ <;> exact ⟨subset_rfl, fun _ h => h⟩
    | tStart _ _ _ _ _ _ _ _ _ L R' _ _ _ hA =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine ⟨?_, fun R h => ?_⟩
      · simp only [DNode.inA]; rw [AEnv.regions_start hA.keyed]
      · by_cases hRR : R = R'
        · subst hRR; exact ⟨constFam DD Θ R L, by simp [DNode.inA, AEnv.start]⟩
        · obtain ⟨F, hF⟩ := h
          exact ⟨F, by simpa [DNode.inA, AEnv.start, Function.update_of_ne hRR] using hF⟩
    | tAdvTags _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine ⟨?_, fun R h => AEnv.Started.set h _⟩
      simp only [DNode.inA]; rw [AEnv.regions_set (by simp [hF])]
    | tAdvField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine ⟨?_, fun R h => AEnv.Started.set h _⟩
      simp only [DNode.inA]; rw [AEnv.regions_set (by simp [hF])]
    | tAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine ⟨?_, fun R h => AEnv.Started.set h _⟩
      simp only [DNode.inA]; rw [AEnv.regions_set (by simp [hF])]
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact ⟨subset_rfl, fun _ h => h⟩
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact ⟨subset_rfl, fun _ h => h⟩
    | tRegion _ _ _ _ _ _ _ _ _ R' _ _ _ _ hfresh =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine ⟨(AEnv.regions_insertUnstarted hfresh.2.2.2.1).1, fun R h => ?_⟩
      have hR : R ≠ R' := by
        rintro rfl
        obtain ⟨F, hF⟩ := h
        exact hfresh.2.2.2.1 (by simpa [AEnv.regionsOcc, DNode.inA] using congrArg Option.isSome hF)
      obtain ⟨F, hF⟩ := h
      exact ⟨F, by simpa [DNode.inA, AEnv.insertUnstarted, Function.update_of_ne hR] using hF⟩
  | p Θ J D =>
    cases D
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨subset_rfl, fun _ h => h⟩

theorem DNode.phi_mono (n : DNode DD FD) (hcc : n.CC) :
    ∀ (b : List ℕ) (m : DNode DD FD), n.subAt b = some m →
      n.inA.regions ⊆ m.inA.regions ∧ ∀ R, n.inA.Started R → m.inA.Started R := by
  intro b
  induction b generalizing n with
  | nil =>
    intro m hm
    simp only [DNode.subAt, Option.some.injEq] at hm
    subst hm; exact ⟨subset_rfl, fun _ h => h⟩
  | cons i b ih =>
    intro m hm
    simp only [DNode.subAt] at hm
    cases hc : n.children[i]? with
    | none => simp [hc] at hm
    | some c =>
      rw [hc, Option.bind_some] at hm
      have hmem : c ∈ n.children := List.mem_of_getElem? hc
      obtain ⟨h₁, h₂⟩ := DNode.child_phi n c hmem hcc
      obtain ⟨h₃, h₄⟩ := ih c ((DNode.child_facts n c hmem).1 hcc) m hm
      exact ⟨h₁.trans h₃, fun R h => h₄ R (h₂ R h)⟩

theorem DNode.cc_at (root : DNode DD FD) (hcc : root.CC) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n → n.CC := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n hn
    simp only [DNode.subAt, Option.some.injEq] at hn
    subst hn; exact hcc
  | cons i a ih =>
    intro n hn
    simp only [DNode.subAt] at hn
    cases hc : root.children[i]? with
    | none => simp [hc] at hn
    | some c =>
      rw [hc, Option.bind_some] at hn
      exact ih c ((DNode.child_facts root c (List.mem_of_getElem? hc)).1 hcc) n hn

/-- lem:phi-monotone (Monotonicity of started allocation regions). Let `J` be
a judgment of a clause-complete derivation of the expression judgment (the
node at address `a`) and `J'` a judgment of the subderivation rooted at one of
`J`'s premises (the node at `a ++ i :: b`). Then `regions(A_{J'}) ⊇ regions(A_J)`
and `A_{J'}(R)` is an allocation function wherever `A_J(R)` is one; and,
outward, at a clause-complete derivation, `A'(R)` is an allocation function
wherever `A(R)` is one. (`⊢wfdecl` is not needed: stronger.) -/
theorem lem_phi_monotone {Jr : Judg} (Dr : HasType DD FD Θ Jr) (hcc : Dr.ClauseComplete) :
    (∀ (a : List ℕ) (n : DNode DD FD), (DNode.e _ Jr Dr).subAt a = some n →
      ∀ (i : ℕ) (b : List ℕ) (m : DNode DD FD), n.subAt (i :: b) = some m →
        n.inA.regions ⊆ m.inA.regions ∧ ∀ R, n.inA.Started R → m.inA.Started R) ∧
    ∀ R, Jr.A.Started R → Jr.A'.Started R :=
  ⟨fun a n hn i b m hm => DNode.phi_mono n (DNode.cc_at (.e _ Jr Dr) hcc a n hn) (i :: b) m hm,
    Dr.started_out hcc⟩

/-! ### lem:unkeyed-pending -/

/-- lem:unkeyed-pending, item 1 (at both judgment forms): a pending location
at a region the input allocation environment does not key stays pending, and
its region stays unkeyed. -/
theorem HasType.unkeyed_stuck {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {l : Loc} (hl : l ∈ J.N) (hk : l.pos.region ∉ J.A.regions) :
    l.pos.region ∉ J.A'.regions ∧ l ∈ J.N' := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → l ∈ J.N → l.pos.region ∉ J.A.regions →
      l.pos.region ∉ J.A'.regions ∧ l ∈ J.N')
    (motive_2 := fun Θ J D => D.ClauseComplete → l ∈ J.N → l.pos.region ∉ J.A.regions →
      l.pos.region ∉ J.A'.regions ∧ l ∈ J.N')
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc hl hk
  case tVar => intros; exact ⟨‹_›, ‹_›⟩
  case tLoc => intros; exact ⟨‹_›, ‹_›⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l' e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hl hk
    obtain ⟨h₁, h₂⟩ := ih₁ hcc.1 hl hk
    exact ih₂ hcc.2 h₂ h₁
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hl hk
    obtain ⟨hne, -, hcl⟩ := hcc
    exact ihp ⟨0, List.length_pos_of_ne_nil hne⟩ (hcl _) hl hk
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R' τ e t hA hτ hfresh hN'' hres D ih hcc hl hk
    have hne : l.pos.region ≠ R' := fun h => hk (by rw [h]; exact hA.keyed)
    refine ih hcc (Or.inl hl) ?_
    simpa [AEnv.regions, AEnv.start_of_ne hne] using hk
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hl hk
    have hne : l.pos.region ≠ ρ.region := fun h => hk (by simp [AEnv.regions, h, hF])
    refine ih hcc ⟨Or.inl hl, fun h => hne h.2.1⟩ ?_
    simpa [AEnv.regions, AEnv.set_of_ne hne] using hk
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hl hk
    have hne : l.pos.region ≠ ρ.region := fun h => hk (by simp [AEnv.regions, h, hF])
    refine ih hcc (Or.inl hl) ?_
    simpa [AEnv.regions, AEnv.set_of_ne hne] using hk
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hl hk
    have hne : l.pos.region ≠ ρ.region := fun h => hk (by simp [AEnv.regions, h, hF])
    refine ih hcc (Or.inl hl) ?_
    simpa [AEnv.regions, AEnv.set_of_ne hne] using hk
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hNd hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc hl hk
    have hne : l.pos.region ≠ ρ.region := fun h => hk (by simp [AEnv.regions, h, hF])
    refine ⟨by simpa [AEnv.regions, AEnv.set_of_ne hne] using hk, ⟨⟨hl, ?_⟩, ?_⟩, ?_⟩
    · intro h; rw [Set.mem_singleton_iff.1 h] at hne; exact hne rfl
    · rintro ⟨j, -, -, rfl⟩; exact hne rfl
    · rintro ⟨-, h, -⟩; exact hne h
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih hcc hl hk
    refine ⟨hk, hl, ?_⟩
    rintro ⟨-, π'', -, hp⟩
    exact hk (by rw [hp]; exact hA.keyed)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc hl hk
    have hne' : l.pos.region ≠ R' := fun h => hfresh.2.2.2.2.1 ⟨l, hl, h⟩
    obtain ⟨h₁, h₂⟩ := ih hcc hl (by simpa [AEnv.regions, AEnv.insertUnstarted_of_ne hne'] using hk)
    exact ⟨by simpa [AEnv.regions, AEnv.remove, Function.update_of_ne hne'] using h₁, h₂⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hl hk
    exact ih hcc hl hk

/-- lem:unkeyed-pending, item 2: if every region `N` stands in is keyed by `A`,
every region `N_o` stands in is keyed by `A_o`. -/
theorem HasType.keyed_out {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hk : LocSet.regions J.N ⊆ J.A.regions) : LocSet.regions J.N' ⊆ J.A'.regions := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → LocSet.regions J.N ⊆ J.A.regions →
      LocSet.regions J.N' ⊆ J.A'.regions)
    (motive_2 := fun Θ J D => D.ClauseComplete → LocSet.regions J.N ⊆ J.A.regions →
      LocSet.regions J.N' ⊆ J.A'.regions)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc hk
  case tVar => intros; assumption
  case tLoc => intros; assumption
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l' e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hk
    exact ih₂ hcc.2 (ih₁ hcc.1 hk)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hk
    obtain ⟨hne, -, hcl⟩ := hcc
    exact ihp ⟨0, List.length_pos_of_ne_nil hne⟩ (hcl _) hk
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R' τ e t hA hτ hfresh hN'' hres D ih hcc hk
    refine ih hcc ?_
    rw [AEnv.regions_start hA.keyed]
    rintro R ⟨l, hl | hl, rfl⟩
    · exact hk ⟨l, hl, rfl⟩
    · rw [hl.2.1]; exact hA.keyed
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hk
    refine ih hcc ?_
    rw [AEnv.regions_set (by simp [hF])]
    rintro R ⟨l, ⟨hl | hl, -⟩, rfl⟩
    · exact hk ⟨l, hl, rfl⟩
    · show (A l.pos.region).isSome; rw [hl.2.1, hF]; rfl
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hk
    refine ih hcc ?_
    rw [AEnv.regions_set (by simp [hF])]
    rintro R ⟨l, hl | hl, rfl⟩
    · exact hk ⟨l, hl, rfl⟩
    · rw [Set.mem_singleton_iff.1 hl]; show (A ρ.region).isSome; rw [hF]; rfl
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hk
    refine ih hcc ?_
    rw [AEnv.regions_set (by simp [hF])]
    rintro R ⟨l, hl | hl, rfl⟩
    · exact hk ⟨l, hl, rfl⟩
    · show (A l.pos.region).isSome; rw [hl.2.1, hF]; rfl
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hNd hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc hk
    rw [AEnv.regions_set (by simp [hF])]
    rintro R ⟨l, hl, rfl⟩
    exact hk ⟨l, hl.1.1.1, rfl⟩
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih hcc hk
    rintro R ⟨l, hl, rfl⟩
    exact hk ⟨l, hl.1, rfl⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc hk
    -- no pending location at the masked region survives the body (T-LetRegion's premise)
    have h := ih hcc (hk.trans (AEnv.regions_insertUnstarted hfresh.2.2.2.1).1)
    rintro R ⟨l, hl, rfl⟩
    have hR := hNR l hl
    have := h ⟨l, hl, rfl⟩
    simpa [AEnv.regions, AEnv.remove, Function.update_of_ne hR] using this
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hk
    exact ih hcc hk

/-- lem:unkeyed-pending (A pending location in an unkeyed region is never
removed). (`⊢wfdecl` is not needed: stronger.) -/
theorem lem_unkeyed_pending {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    (∀ l ∈ J.N, l.pos.region ∉ J.A.regions → l.pos.region ∉ J.A'.regions ∧ l ∈ J.N') ∧
    (LocSet.regions J.N ⊆ J.A.regions → LocSet.regions J.N' ⊆ J.A'.regions) :=
  ⟨fun _ hl hk => D.unkeyed_stuck hcc hl hk, D.keyed_out hcc⟩

/-- cor:unkeyed-not-settled (Such a derivation is not discharged outright).
(`⊢wfdecl` is not needed: stronger.) -/
theorem cor_unkeyed_not_settled {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (h : ∃ l ∈ J.N, l.pos.region ∉ J.A.regions) : ¬ DischargedOutright J := by
  obtain ⟨l, hl, hk⟩ := h
  rintro ⟨hdis, -⟩
  have : l ∈ J.N ∩ J.N' := ⟨hl, (D.unkeyed_stuck hcc hl hk).2⟩
  rw [hdis] at this; exact this

end SoCal
