/-
lem:aenv-domain-grows: the allocation environment's region set is preserved
(region-allocation extension: T-LetRegion masks the key it adds).
-/
import SoCal.Results.LetlocRename

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The derivation carries a T-LetRegion node at some address. -/
def DNode.HasRegionNode (n : DNode DD FD) : Prop :=
  ∃ a m, n.subAt a = some m ∧ m.rule = .tRegion

/-- A T-LetRegion node stands at the root or inside one premise. -/
theorem DNode.HasRegionNode.cases {n : DNode DD FD} (h : n.HasRegionNode) :
    n.rule = .tRegion ∨ ∃ c ∈ n.children, c.HasRegionNode := by
  obtain ⟨a, m, hm, hr⟩ := h
  cases a with
  | nil =>
    simp only [DNode.subAt, Option.some.injEq] at hm
    subst hm; exact Or.inl hr
  | cons i a =>
    simp only [DNode.subAt] at hm
    cases hc : n.children[i]? with
    | none => rw [hc] at hm; simp at hm
    | some c =>
      rw [hc, Option.bind_some] at hm
      exact Or.inr ⟨c, List.mem_of_getElem? hc, a, m, hm, hr⟩

theorem AEnv.regions_set {A : AEnv} {R : Region} (h : (A R).isSome) (ap : AState) :
    (A.set R ap).regions = A.regions := by
  ext R'
  by_cases e : R' = R
  · subst e; simp [AEnv.regions, AEnv.set, h]
  · simp [AEnv.regions, AEnv.set, Function.update_of_ne e]

theorem AEnv.regions_start {A : AEnv} {R : Region} (h : (A R).isSome) (L : Atom) :
    (A.start DD Θ R L).regions = A.regions :=
  AEnv.regions_set h _

theorem AEnv.regions_insertUnstarted {A : AEnv} {R : Region} (h : R ∉ A.regionsOcc) :
    A.regions ⊂ (A.insertUnstarted R).regions := by
  refine Set.ssubset_iff_of_subset (fun R' hR' => ?_) |>.2 ⟨R, ?_, h⟩
  · by_cases e : R' = R
    · subst e; simp [AEnv.regions, AEnv.insertUnstarted]
    · simpa [AEnv.regions, AEnv.insertUnstarted, Function.update_of_ne e] using hR'
  · simp [AEnv.regions, AEnv.insertUnstarted]

theorem AEnv.regions_insertUnstarted_eq (A : AEnv) (R : Region) :
    (A.insertUnstarted R).regions = insert R A.regions := by
  ext R'
  by_cases e : R' = R
  · subst e; simp [AEnv.regions, AEnv.insertUnstarted]
  · simp [AEnv.regions, AEnv.insertUnstarted, Function.update_of_ne e, e]

theorem AEnv.regions_remove (A : AEnv) (R : Region) : (A.remove R).regions = A.regions \ {R} := by
  ext R'
  by_cases e : R' = R
  · subst e; simp [AEnv.regions, AEnv.remove]
  · simp [AEnv.regions, AEnv.remove, Function.update_of_ne e, e]

/-- lem:aenv-domain-grows, at the expression judgment: the output allocation
environment has exactly the input's region keys. -/
theorem HasType.aenv_regions_eq {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    J.A'.regions = J.A.regions := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → J.A'.regions = J.A.regions)
    (motive_2 := fun Θ J D => D.ClauseComplete → J.A'.regions = J.A.regions)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; rfl
  case tLoc => intros; rfl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc
    exact (ih₂ hcc.2).trans (ih₁ hcc.1)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc
    obtain ⟨hne, -, hcl⟩ := hcc
    exact ihp ⟨0, List.length_pos_of_ne_nil hne⟩ (hcl _)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc
    have hs : (A R).isSome := by
      rcases hA.2 with ⟨h, -⟩ | ⟨F, L, h, -⟩ <;> simp [h]
    exact (ih hcc).trans (AEnv.regions_start (DD := DD) (Θ := Θ) hs L)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc
    exact (ih hcc).trans (AEnv.regions_set (A := A) (R := ρ.region) (by simp [hF]) _)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc
    exact (ih hcc).trans (AEnv.regions_set (A := A) (R := ρ.region) (by simp [hF]) _)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc
    exact (ih hcc).trans (AEnv.regions_set (A := A) (R := ρ.region) (by simp [hF]) _)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc
    exact AEnv.regions_set (A := A) (R := ρ.region) (by simp [hF]) _
  case tApp => intros; rfl
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc
    -- the body adds the key `R`, the conclusion removes it; `A` has no key `R`
    have hR : R ∉ A.regions := hfresh.2.2.2.1
    show (A''.remove R).regions = A.regions
    rw [AEnv.regions_remove, ih hcc, AEnv.regions_insertUnstarted_eq, Set.insert_diff_self_of_notMem hR]
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc
    exact ih hcc

/-- lem:aenv-domain-grows (The allocation environment's region set).
For a clause-complete derivation, `regions(A') = regions(A)`, stated as the two
inclusions. `⊢wfdecl` is not assumed.
T-LetRegion removes its region's key at its conclusion (scope masking), so the
key set is exactly preserved. -/
theorem lem_aenv_domain_grows {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    J.A.regions ⊆ J.A'.regions ∧ J.A'.regions ⊆ J.A.regions := by
  rw [D.aenv_regions_eq hcc]; exact ⟨subset_rfl, subset_rfl⟩

end SoCal
