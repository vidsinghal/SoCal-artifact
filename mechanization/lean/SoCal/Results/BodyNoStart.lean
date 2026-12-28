/-
lem:body-no-start: a typed function body starts no region.
-/
import SoCal.Results.BodyNoLetregion
import SoCal.Results.DerivStructure
import SoCal.Results.WeakenGS
import SoCal.Results.AllocDomain

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `regions(A) = {R}` and `A(R)` an allocation function. -/
def AOnly (R : Region) (A : AEnv) : Prop :=
  A.regions = {R} ∧ ∃ F, A R = some (.started F)

theorem AOnly.not_phi {R : Region} {A : AEnv} (h : AOnly R A) {ρ : Pos} : ¬ AObs DD Θ A ρ .phi := by
  rintro ⟨-, ⟨hA, -⟩ | ⟨F, L, -, -, h'⟩⟩
  · have hmem : ρ.region ∈ A.regions := by simp [AEnv.regions, hA]
    rw [h.1, Set.mem_singleton_iff] at hmem
    obtain ⟨F, hF⟩ := h.2
    rw [hmem, hF] at hA; cases hA
  · cases h'

theorem AOnly.set {R R' : Region} {A : AEnv} (h : AOnly R A) {F F' : Path → Option Atom}
    (hF : A R' = some (.started F)) : AOnly R (A.set R' (.started F')) := by
  have hR' : R' = R := by
    have hmem : R' ∈ A.regions := by simp [AEnv.regions, hF]
    rwa [h.1, Set.mem_singleton_iff] at hmem
  subst hR'
  refine ⟨?_, F', by simp [AEnv.set]⟩
  rw [← h.1]
  ext R''
  by_cases hR : R'' = R'
  · subst hR; simp [AEnv.regions, AEnv.set, hF]
  · simp [AEnv.regions, AEnv.set, Function.update_of_ne hR]

theorem Pat.listStarts_nil {ps : List Pat} (h : ∀ p ∈ ps, p.starts = []) : Pat.listStarts ps = [] := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    simp only [Pat.listStarts, List.append_eq_nil_iff]
    exact ⟨h q List.mem_cons_self, ih fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

theorem Pat.regionBinders_nil_of_list {ps : List Pat} (h : Pat.listRegionBinders ps = []) {p : Pat}
    (hp : p ∈ ps) : p.regionBinders = [] := by
  rw [List.eq_nil_iff_forall_not_mem] at h ⊢
  exact fun x hx => h x (Pat.mem_listRegionBinders.2 ⟨p, hp, hx⟩)

/-- Along a clause-complete derivation whose subject binds no region, read at an
allocation environment `{R ↦ F}`: the output is one too, and the subject
carries no `start`. -/
theorem HasType.aonly {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) {R : Region}
    (hrb : J.e.regionBinders = []) (hA : AOnly R J.A) : AOnly R J.A' ∧ J.e.starts = [] := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → J.e.regionBinders = [] → AOnly R J.A →
      AOnly R J.A' ∧ J.e.starts = [])
    (motive_2 := fun Θ J D => D.ClauseComplete → J.pat.regionBinders = [] → AOnly R J.A →
      AOnly R J.A' ∧ J.pat.starts = [])
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc hrb hA
  case tVar => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA; exact ⟨hA, rfl⟩
  case tLoc => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA; exact ⟨hA, rfl⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hrb hA
    simp only [Expr.regionBinders, List.append_eq_nil_iff] at hrb
    obtain ⟨h₁, s₁⟩ := ih₁ hcc.1 hrb.1 hA
    obtain ⟨h₂, s₂⟩ := ih₂ hcc.2 hrb.2 h₁
    exact ⟨h₂, by simp [Expr.starts, s₁, s₂]⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hrb hA
    obtain ⟨hne, -, hcl⟩ := hcc
    simp only [Expr.regionBinders] at hrb
    have hi : ∀ i : Fin pats.length, AOnly R A' ∧ pats[i].starts = [] := fun i =>
      ihp i (hcl i) (Pat.regionBinders_nil_of_list hrb (List.getElem_mem i.2)) hA
    refine ⟨(hi ⟨0, List.length_pos_of_ne_nil hne⟩).1, ?_⟩
    simp only [Expr.starts]
    refine Pat.listStarts_nil fun p hp => ?_
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
    exact (hi ⟨i, hi'⟩).2
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R' τ e t hA' hτ hfresh hN'' hres D ih hcc hrb hA
    exact absurd hA' hA.not_phi
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hAo hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hrb hA
    obtain ⟨h, s⟩ := ih hcc hrb (hA.set hF)
    exact ⟨h, by simp [Expr.starts, LocExpr.starts, s]⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hAo hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hrb hA
    obtain ⟨h, s⟩ := ih hcc hrb (hA.set hF)
    exact ⟨h, by simp [Expr.starts, LocExpr.starts, s]⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hAo hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hrb hA
    obtain ⟨h, s⟩ := ih hcc hrb (hA.set hF)
    exact ⟨h, by simp [Expr.starts, LocExpr.starts, s]⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF _ _ _ _ _ _ hA
    exact ⟨hA.set hF, rfl⟩
  case tApp =>
    intros; rename_i hA
    exact ⟨hA, rfl⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc hrb hA
    simp [Expr.regionBinders] at hrb
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hrb hA
    exact ih hcc hrb hA

/-- The subject of a node binds no region. -/
def DNode.NoRB : DNode DD FD → Prop
  | .e _ J _ => J.e.regionBinders = []
  | .p _ J _ => J.pat.regionBinders = []

theorem DNode.child_aonly {R : Region} (n c : DNode DD FD) (hc : c ∈ n.children) (hcc : n.CC)
    (hrb : n.NoRB) (hA : AOnly R n.inA) : c.CC ∧ c.NoRB ∧ AOnly R c.inA := by
  refine ⟨(DNode.child_facts n c hc).1 hcc, ?_⟩
  cases n with
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
      simp only [DNode.NoRB, Expr.regionBinders, List.append_eq_nil_iff] at hrb
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨hrb.1, hA⟩
      · exact ⟨hrb.2, (D₁.aonly hcc.1 hrb.1 hA).1⟩
    | tCase _ _ _ _ _ _ _ _ _ v τs'' ls pats t Dv _ _ Dpat =>
      simp only [DNode.NoRB, Expr.regionBinders] at hrb
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · exact ⟨rfl, hA⟩
      · exact ⟨Pat.regionBinders_nil_of_list hrb (List.getElem_mem i.2), hA⟩
    | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA' =>
      exact absurd hA' hA.not_phi
    | tAdvTags _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact ⟨hrb, hA.set hF⟩
    | tAdvField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact ⟨hrb, hA.set hF⟩
    | tAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact ⟨hrb, hA.set hF⟩
    | tRegion =>
      simp [DNode.NoRB, Expr.regionBinders] at hrb
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact ⟨rfl, hA⟩
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact ⟨rfl, hA⟩
  | p Θ J D =>
    cases D
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨hrb, hA⟩

theorem DNode.aonly_nodes {R : Region} (root : DNode DD FD) (hcc : root.CC) (hrb : root.NoRB)
    (hA : AOnly R root.inA) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n → AOnly R n.inA ∧ n.rule ≠ .tStart := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n hn
    simp only [DNode.subAt, Option.some.injEq] at hn
    subst hn
    refine ⟨hA, fun hr => ?_⟩
    rcases root with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
    · cases D with
      | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA' => exact hA.not_phi hA'
      | _ => simp [DNode.rule] at hr
    · cases D; simp [DNode.rule] at hr
  | cons i a ih =>
    intro n hn
    simp only [DNode.subAt] at hn
    cases hc : root.children[i]? with
    | none => simp [hc] at hn
    | some c =>
      rw [hc, Option.bind_some] at hn
      obtain ⟨h₁, h₂, h₃⟩ := DNode.child_aonly root c (List.mem_of_getElem? hc) hcc hrb hA
      exact ih c h₁ h₂ h₃ n hn

/-! ### lem:body-local-regions

Every judgment of a derivation is read at an allocation environment whose
region keys are the root's together with the binders of the `letregion`s
enclosing the judgment; those are exactly the regions the judgment's `Θ` adds
to the root's (T-LetRegion reads its body at `Θ[R ↦ τ_R]` with `R ∉ dom Θ`,
and at input `A[R ↦ φ]`; every other rule keeps the key set, T-Let's second
premise by lem:aenv-domain-grows' equality). At a `⊢fun` body the root's keys
are the scheme's result region alone. -/

/-- One premise: its input keys are its conclusion's, and the region its `Θ`
adds (T-LetRegion's binder). -/
theorem DNode.child_keys (n c : DNode DD FD) (hc : c ∈ n.children) (hcc : n.CC) (R : Region) :
    (c.inA R).isSome ↔ (n.inA R).isSome ∨ (n.theta R = none ∧ (c.theta R).isSome) := by
  have hsame : c.theta = n.theta ∨ n.rule = .tRegion := by
    by_cases hr : n.rule = .tRegion
    · exact Or.inr hr
    · exact Or.inl (DNode.child_theta_of_ne hc hr)
  have hkeep : c.theta = n.theta → ((c.inA R).isSome ↔ (n.inA R).isSome) →
      ((c.inA R).isSome ↔ (n.inA R).isSome ∨ (n.theta R = none ∧ (c.theta R).isSome)) := by
    intro he h
    rw [he, h]
    constructor
    · exact Or.inl
    · rintro (h' | ⟨h₁, h₂⟩)
      · exact h'
      · rw [h₁] at h₂; cases h₂
  cases n with
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hkeep rfl Iff.rfl
      · refine hkeep rfl ?_
        have := D₁.aenv_regions_eq hcc.1
        simp only [DNode.inA]
        exact Set.ext_iff.1 this R
    | tCase _ _ _ _ _ _ _ _ _ v τs'' ls pats t Dv _ _ Dpat =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · exact hkeep rfl Iff.rfl
      · exact hkeep rfl Iff.rfl
    | tStart _ _ _ _ _ _ _ _ _ _ R' _ _ _ hA' =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine hkeep rfl ?_
      simp only [DNode.inA, AEnv.start]
      by_cases hr : R = R'
      · subst hr
        obtain ⟨-, ⟨h, -⟩ | ⟨F, L', h, -⟩⟩ := hA' <;> simp [h]
      · simp [Function.update_of_ne hr]
    | tAdvTags _ _ _ _ _ _ _ _ _ _ _ _ ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine hkeep rfl ?_
      simp only [DNode.inA, AEnv.set]
      by_cases hr : R = ρ.region
      · subst hr; simp [hF]
      · simp [Function.update_of_ne hr]
    | tAdvField _ _ _ _ _ _ _ _ _ _ _ _ ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine hkeep rfl ?_
      simp only [DNode.inA, AEnv.set]
      by_cases hr : R = ρ.region
      · subst hr; simp [hF]
      · simp [Function.update_of_ne hr]
    | tAfter _ _ _ _ _ _ _ _ _ _ _ ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine hkeep rfl ?_
      simp only [DNode.inA, AEnv.set]
      by_cases hr : R = ρ.region
      · subst hr; simp [hF]
      · simp [Function.update_of_ne hr]
    | tRegion _ _ _ _ _ _ _ _ _ R' τ' =>
      rename_i hdom _ _ _ _ _
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [DNode.inA, DNode.theta, AEnv.insertUnstarted]
      by_cases hr : R = R'
      · subst hr
        have h₀ : Θ R = none := by assumption
        simp [h₀]
      · simp [Function.update_of_ne hr]
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact hkeep rfl Iff.rfl
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact hkeep rfl Iff.rfl
  | p Θ J D =>
    cases D
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact hkeep rfl Iff.rfl

/-- lem:body-local-regions, general form: at every node of a clause-complete
derivation, the allocation environment's region keys are the root's and the
regions the node's `Θ` adds to the root's (the binders of the enclosing
`letregion`s). -/
theorem DNode.local_regions (root : DNode DD FD) (hcc : root.CC) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n → ∀ R,
      ((n.inA R).isSome ↔ (root.inA R).isSome ∨ (root.theta R = none ∧ (n.theta R).isSome)) := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n hn R
    simp only [DNode.subAt, Option.some.injEq] at hn
    subst hn
    constructor
    · exact Or.inl
    · rintro (h | ⟨h₁, h₂⟩)
      · exact h
      · rw [h₁] at h₂; cases h₂
  | cons i a ih =>
    intro n hn R
    simp only [DNode.subAt] at hn
    cases hc : root.children[i]? with
    | none => simp [hc] at hn
    | some c =>
      rw [hc, Option.bind_some] at hn
      have hmem := List.mem_of_getElem? hc
      have hccc := (DNode.child_facts root c hmem).1 hcc
      have hext := DNode.child_theta_ext hmem
      have hsub := DNode.subAt_theta_ext hn
      rw [ih c hccc n hn R, DNode.child_keys root c hmem hcc R]
      constructor
      · rintro ((h | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩)
        · exact Or.inl h
        · refine Or.inr ⟨h₁, ?_⟩
          obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h₂
          rw [hsub _ _ hτ]; rfl
        · refine Or.inr ⟨?_, h₂⟩
          cases h' : root.theta R with
          | none => rfl
          | some τ => rw [hext _ _ h'] at h₁; cases h₁
      · rintro (h | ⟨h₁, h₂⟩)
        · exact Or.inl (Or.inl h)
        · cases h' : c.theta R with
          | none => exact Or.inr ⟨rfl, h₂⟩
          | some τ => exact Or.inl (Or.inr ⟨h₁, rfl⟩)

/-- lem:body-local-regions. Let `⊢fun fd` hold at a clause-complete body
derivation, with scheme result region `R`. Every judgment of the body
derivation is read at an allocation environment whose region keys are `R`
together with the binders of the `letregion`s enclosing the judgment: the
regions the judgment's `Θ` adds to the declaration's `Θ`, each outside it. -/
theorem lem_body_local_regions {fd : FunDecl} (h : FunOk DD FD Θ fd) (hcc : h.BodyCC) :
    ∀ (a : List ℕ) (n : DNode DD FD), h.bodyNode.subAt a = some n → ∀ R,
      ((n.inA R).isSome ↔ R = fd.scheme.res.loc.pos.region ∨ (Θ R = none ∧ (n.theta R).isSome)) := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    intro a n hn R
    have := DNode.local_regions (DNode.e _ _ D) hcc a n hn R
    rw [this]
    simp only [DNode.inA, DNode.theta, bootA]
    split_ifs with hr <;> simp [hr]


/- A `⊢fun` body may open a local region and start it
(`SoCal.Examples.Legal.L21.funOk`, whose body is
`letregion R3 : U in letloc L7^R3 = start R3 : U in …`). Its judgments are then
not all read at an allocation environment `A_k` with `regions(A_k) = {R}`, `R`
the scheme's result region, and its derivation may carry T-LetLoc-Start nodes.
The helpers above (`HasType.aonly`, `DNode.aonly_nodes`) state that reading for
a subject that binds no region. -/

end SoCal
