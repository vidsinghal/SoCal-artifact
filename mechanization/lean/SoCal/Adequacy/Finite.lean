/-
Adequacy: the finiteness of the
environments, and the domain of allocation families.

The grammar's environments are finite listings (gr:env-core), and a family is
total on `paths(τ_R)` at its key (gr:env-ap). The encoding keeps the rules'
set comprehensions as predicates, so the typing relation itself does not ask
any component to be finite or well-sorted. This file states exactly what does
hold:

* `pathOf_finite`: under `⊢data`, `paths(τ)` is finite (def:pathsof's
  remark), so every set a rule adjoins is finite.
* `HasType.finite_out`, `HasType.awf_out`: at a clause-complete derivation,
  finite inputs give finite outputs, and a well-sorted allocation environment
  gives a well-sorted output one.
* `DNode.fin_nodes`: at a clause-complete derivation with finite, well-sorted
  inputs, every judgment of the derivation has finite, well-sorted inputs and
  outputs.
* `zero_clause_unbounded`: without clause-completeness this fails: a T-Case
  with no clauses concludes at outputs no premise constrains, infinite ones
  included, from finite inputs.
-/
import SoCal.Adequacy.Subst
import SoCal.Findings.RenameAtom
import SoCal.Results.DerivStructure

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Paths are finite -/

/-- The factored keys of a type are finitely many. -/
theorem inFac_finite (τ : Ty) : {κ | InFac DD τ κ}.Finite := by
  have hS : (⋃ d ∈ {d | d ∈ DD}, ⋃ c ∈ {c | c ∈ d.ctors},
      (fun j => (⟨c.1, j⟩ : Key)) '' {j | j ≤ c.2.length}).Finite :=
    Set.Finite.biUnion (List.finite_toSet DD) fun d _ =>
      Set.Finite.biUnion (List.finite_toSet d.ctors) fun c _ => (Set.finite_le_nat _).image _
  refine hS.subset fun κ h => ?_
  obtain ⟨τs, τj, ⟨d, hd, -, hc⟩, h1, hj, -⟩ := h
  have hlen : κ.idx ≤ τs.length := by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega
  exact Set.mem_biUnion hd (Set.mem_biUnion hc ⟨κ.idx, hlen, rfl⟩)

/-- def:pathsof: under `⊢data`, `paths(τ)` is finite. -/
theorem pathOf_finite (hwf : WfDecl DD) (τ : Ty) : {π | PathOf DD τ π}.Finite := by
  induction τ using (fieldTyOf_wf hwf).induction with
  | _ τ ih =>
    let T : Key → Set Ty := fun κ => {τj | TypeOfField DD κ.con κ.idx τj}
    refine Set.Finite.subset (({[]} : Set Path).toFinite.union
      (Set.Finite.biUnion (inFac_finite τ) fun κ hκ =>
        Set.Finite.biUnion (s := T κ) ?_ fun τj hτj =>
          ((ih τj ⟨κ, hκ, hτj⟩).image (List.cons κ)))) ?_
    · refine Set.Subsingleton.finite fun τ₁ h₁ τ₂ h₂ => TypeOfField.functional h₁ h₂
    · intro π hπ
      cases hπ with
      | nil => exact Or.inl rfl
      | cons _ τj κ π hκ hty hp =>
        exact Or.inr (Set.mem_biUnion hκ (Set.mem_biUnion hty ⟨π, hp, rfl⟩))

theorem regPath_finite (hwf : WfDecl DD) {R : Region} {τ : Ty} (h : Θ R = some τ) :
    {π | RegPath DD Θ R π}.Finite := by
  refine (pathOf_finite hwf τ).subset fun π ⟨τ', h', hp⟩ => ?_
  rw [h] at h'; cases h'; exact hp

theorem inDesc_finite (hwf : WfDecl DD) {R : Region} {τ : Ty} (h : Θ R = some τ) (π : Path) :
    {π' | InDesc DD Θ R π π'}.Finite := by
  refine (pathOf_finite hwf τ).subset fun π' ⟨τR, τp, πc, hθ, ht, hp, e⟩ => ?_
  rw [h] at hθ; cases hθ
  rw [e]; exact PathOf.append ht hp

/-- The locations on one atom at one region whose paths lie in a finite set. -/
theorem fiber_finite (a : Atom) (R : Region) {P : Path → Prop} (hP : {π | P π}.Finite) :
    {l : Loc | l.atom = a ∧ l.pos.region = R ∧ P l.pos.path}.Finite := by
  refine (hP.image fun π => (⟨a, ⟨R, π⟩⟩ : Loc)).subset ?_
  rintro ⟨a', ⟨R', π⟩⟩ ⟨h₁, h₂, h₃⟩
  simp only at h₁ h₂ h₃
  subst h₁ h₂
  exact ⟨π, h₃, rfl⟩

theorem MapFinite.update {α β : Type} [DecidableEq α] {m : α → Option β} (h : MapFinite m) (a : α)
    (v : Option β) : MapFinite (Function.update m a v) := by
  refine (h.union (Set.finite_singleton a)).subset fun a' ha' => ?_
  by_cases e : a' = a
  · exact Or.inr e
  · simp only [Set.mem_setOf_eq, Function.update_of_ne e] at ha'
    exact Or.inl ha'

theorem TEnv.extend_finite {Γ : TEnv} (h : MapFinite Γ) : ∀ bs : List (Var × LTy),
    MapFinite (TEnv.extend Γ bs)
  | [] => h
  | b :: bs => TEnv.extend_finite (h.update b.1 _) bs

/-! ### Finite inputs, finite outputs -/

/-- The six input components are finite. -/
def InputsFinite (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) : Prop :=
  MapFinite Γ ∧ Sg.Finite ∧ MapFinite C ∧ MapFinite A ∧ N.Finite ∧ U.Finite

/-- The three output components are finite. -/
def OutputsFinite (A' : AEnv) (N' U' : LocSet) : Prop := MapFinite A' ∧ N'.Finite ∧ U'.Finite

theorem HasType.finite_out (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (h : InputsFinite J.Γ J.Sg J.C J.A J.N J.U) :
    OutputsFinite J.A' J.N' J.U' := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → InputsFinite J.Γ J.Sg J.C J.A J.N J.U →
      OutputsFinite J.A' J.N' J.U')
    (motive_2 := fun Θ J D => D.ClauseComplete → InputsFinite J.Γ J.Sg J.C J.A J.N J.U →
      OutputsFinite J.A' J.N' J.U')
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc h
  case tVar => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, hA, hN, hU⟩; exact ⟨hA, hN, hU⟩
  case tLoc => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, hA, hN, hU⟩; exact ⟨hA, hN, hU⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc ⟨hΓ, hS, hC, hA, hN, hU⟩
    obtain ⟨hA', hN', hU'⟩ := ih₁ hcc.1 ⟨hΓ, hS, hC, hA, hN, hU⟩
    exact ih₂ hcc.2 ⟨hΓ.update _ _, hS.union (Set.finite_singleton l), hC, hA', hN', hU'⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc h
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    exact ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc ⟨hΓ, hS, hC, hA', hN, hU⟩
    exact ih hcc ⟨hΓ, hS, hC.update _ _, hA'.update _ _,
      hN.union (fiber_finite L R (regPath_finite hwf hτ)), hU⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc ⟨hΓ, hS, hC, hA', hN', hU⟩
    exact ih hcc ⟨hΓ, hS, hC.update _ _, hA'.update _ _,
      (hN'.union (fiber_finite L ρ.region (inDesc_finite hwf hR ρ.path))).subset Set.sdiff_subset, hU⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc ⟨hΓ, hS', hC, hA', hN', hU'⟩
    exact ih hcc ⟨hΓ, hS', hC.update _ _, hA'.update _ _, hN'.union (Set.finite_singleton _), hU'⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc ⟨hΓ, hS', hC, hA', hN', hU'⟩
    exact ih hcc ⟨hΓ, hS', hC.update _ _, hA'.update _ _,
      hN'.union (fiber_finite L ρ.region (inDesc_finite hwf hR ρ.path)), hU'⟩
  case tData =>
    intros
    rename_i hcc h
    obtain ⟨-, -, -, hA, hN, hU⟩ := h
    exact ⟨hA.update _ _, hN.subset (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.sdiff_subset)),
      (hU.union (Set.finite_singleton _)).subset (Set.union_subset_union_left _
        (Set.sdiff_subset.trans Set.sdiff_subset))⟩
  case tApp =>
    intros
    rename_i hcc h
    obtain ⟨-, -, -, hA, hN, hU⟩ := h
    exact ⟨hA, hN.subset Set.sdiff_subset, hU.union (Set.finite_singleton _)⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc ⟨hΓ, hS, hC, hA, hN, hU⟩
    obtain ⟨hA', hN', hU'⟩ := ih hcc ⟨hΓ, hS, hC, hA.update _ _, hN, hU⟩
    exact ⟨hA'.update _ _, hN', hU'.subset fun l hl => hl.1⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc
      ⟨hΓ, hS, hC, hA, hN, hU⟩
    refine ih hcc ⟨TEnv.extend_finite hΓ bs, hS.union ?_, hC, hA, hN, hU⟩
    refine ((List.finite_toSet bs).image fun b => b.2.loc).subset ?_
    rintro _ ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩

/-! ### Allocation families stay total on their region's paths -/

theorem AEnv.WF.set {A : AEnv} (h : AEnv.WF DD Θ A) {R : Region} {F G : Path → Option Atom}
    (hF : A R = some (.started F)) (hG : ∀ π, (G π).isSome → (F π).isSome) (hFG : ∀ π, (F π).isSome → (G π).isSome) :
    AEnv.WF DD Θ (A.set R (.started G)) := by
  intro R' G' h'
  by_cases e : R' = R
  · subst e
    simp only [AEnv.set, Function.update_self, Option.some.injEq, AState.started.injEq] at h'
    subst h'
    obtain ⟨τ, hτ, hdom⟩ := h R' F hF
    exact ⟨τ, hτ, fun π => ⟨fun hg => (hdom π).1 (hG π hg), fun hp => hFG π ((hdom π).2 hp)⟩⟩
  · simp only [AEnv.set, Function.update_of_ne e] at h'
    exact h R' G' h'

theorem inDesc_path {R : Region} {τ : Ty} (h : Θ R = some τ) {π π' : Path}
    (hd : InDesc DD Θ R π π') : PathOf DD τ π' := by
  obtain ⟨τR, τp, πc, hθ, ht, hp, rfl⟩ := hd
  rw [h] at hθ; cases hθ
  exact PathOf.append ht hp

theorem AEnv.WF.descUpdate {A : AEnv} (h : AEnv.WF DD Θ A) {R : Region} {F : Path → Option Atom}
    (hF : A R = some (.started F)) (π : Path) (L : Atom) :
    AEnv.WF DD Θ (A.set R (.started (famDescUpdate DD Θ F R π L))) := by
  obtain ⟨τ, hτ, hdom⟩ := h R F hF
  refine h.set hF (fun π' hg => ?_) (fun π' hf => ?_)
  · simp only [famDescUpdate] at hg
    split_ifs at hg with hd
    · exact (hdom π').2 (inDesc_path hτ hd)
    · exact hg
  · simp only [famDescUpdate]; split_ifs <;> simp_all

theorem AEnv.WF.pointUpdate {A : AEnv} (h : AEnv.WF DD Θ A) {R : Region} {F : Path → Option Atom}
    (hF : A R = some (.started F)) {π : Path} (hπ : RegPath DD Θ R π) (L : Atom) :
    AEnv.WF DD Θ (A.set R (.started (famUpdate F π L))) := by
  obtain ⟨τ, hτ, hdom⟩ := h R F hF
  refine h.set hF (fun π' hg => ?_) (fun π' hf => ?_)
  · by_cases e : π' = π
    · subst e
      obtain ⟨τ', hτ', hp⟩ := hπ
      rw [hτ] at hτ'; cases hτ'
      exact (hdom π').2 hp
    · simpa [famUpdate, Function.update_of_ne e] using hg
  · by_cases e : π' = π
    · subst e; simp [famUpdate]
    · simpa [famUpdate, Function.update_of_ne e] using hf

theorem AEnv.WF.start {A : AEnv} (h : AEnv.WF DD Θ A) {R : Region} {τ : Ty} (hτ : Θ R = some τ)
    (L : Atom) : AEnv.WF DD Θ (A.start DD Θ R L) := by
  intro R' G h'
  by_cases e : R' = R
  · subst e
    simp only [AEnv.start, Function.update_self, Option.some.injEq, AState.started.injEq] at h'
    subst h'
    refine ⟨τ, hτ, fun π => ?_⟩
    simp only [constFam]
    constructor
    · intro hs; split_ifs at hs with hr
      · obtain ⟨τ', hτ', hp⟩ := hr; rw [hτ] at hτ'; cases hτ'; exact hp
      · simp at hs
    · intro hp; rw [if_pos ⟨τ, hτ, hp⟩]; rfl
  · simp only [AEnv.start, Function.update_of_ne e] at h'
    exact h R' G h'

theorem AEnv.WF.insertUnstarted {A : AEnv} (h : AEnv.WF DD Θ A) (R : Region) :
    AEnv.WF DD Θ (A.insertUnstarted R) := by
  intro R' G h'
  by_cases e : R' = R
  · subst e; simp [AEnv.insertUnstarted] at h'
  · simp only [AEnv.insertUnstarted, Function.update_of_ne e] at h'
    exact h R' G h'

/-- T-LetRegion's body input is well sorted at the extended `Θ`. -/
theorem AEnv.WF.insertUnstarted_ext {A : AEnv} (h : AEnv.WF DD Θ A) (R : Region) (τ : Ty) :
    AEnv.WF DD (Function.update Θ R (some τ)) (A.insertUnstarted R) := by
  intro R' G h'
  by_cases e : R' = R
  · subst e; simp [AEnv.insertUnstarted] at h'
  · simp only [AEnv.insertUnstarted, Function.update_of_ne e] at h'
    rw [Function.update_of_ne e]
    exact h R' G h'

/-- T-LetRegion's masked output is well sorted at the unextended `Θ`. -/
theorem AEnv.WF.remove_of_update {A : AEnv} {R : Region} {τ : Ty}
    (h : AEnv.WF DD (Function.update Θ R (some τ)) A) : AEnv.WF DD Θ (A.remove R) := by
  intro R' G h'
  by_cases e : R' = R
  · subst e; simp [AEnv.remove] at h'
  · simp only [AEnv.remove, Function.update_of_ne e] at h'
    have := h R' G h'
    rwa [Function.update_of_ne e] at this

theorem AObs.regPath {A : AEnv} {q : Pos} {o : Obs} (h : AObs DD Θ A q o) : RegPath DD Θ q.region q.path :=
  h.1

theorem HasType.awf_out {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (h : AEnv.WF DD Θ J.A) : AEnv.WF DD Θ J.A' := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → AEnv.WF DD Θ J.A → AEnv.WF DD Θ J.A')
    (motive_2 := fun Θ J D => D.ClauseComplete → AEnv.WF DD Θ J.A → AEnv.WF DD Θ J.A')
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc h
  case tVar => intros; assumption
  case tLoc => intros; assumption
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc h
    exact ih₂ hcc.2 (ih₁ hcc.1 h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc h
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    exact ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc h
    exact ih hcc (h.start hτ L)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc h
    exact ih hcc (h.descUpdate hF ρ.path L)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc h
    exact ih hcc (h.pointUpdate hF hA.regPath L)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc h
    exact ih hcc (h.descUpdate hF ρ.path L)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF
    intros
    rename_i h
    exact h.descUpdate hF ρ.path L
  case tApp => intros; assumption
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc h
    exact (ih hcc (h.insertUnstarted_ext R τ)).remove_of_update
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc h
    exact ih hcc h

/-! ### Every judgment of a clause-complete derivation -/

theorem PatType.finite_out (hwf : WfDecl DD) {J : PJudg} (D : PatType DD FD Θ J)
    (hcc : D.ClauseComplete) (h : InputsFinite J.Γ J.Sg J.C J.A J.N J.U) :
    OutputsFinite J.A' J.N' J.U' ∧ (AEnv.WF DD Θ J.A → AEnv.WF DD Θ J.A') := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    obtain ⟨hΓ, hS, hC, hA, hN, hU⟩ := h
    refine ⟨D.finite_out hwf hcc ⟨TEnv.extend_finite hΓ bs, hS.union ?_, hC, hA, hN, hU⟩,
      D.awf_out hcc⟩
    refine ((List.finite_toSet bs).image fun b => b.2.loc).subset ?_
    rintro _ ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩

/-- A judgment's inputs are finite and its allocation environment well sorted. -/
def DNode.InFin : DNode DD FD → Prop
  | .e Θ J _ => InputsFinite J.Γ J.Sg J.C J.A J.N J.U ∧ AEnv.WF DD Θ J.A
  | .p Θ J _ => InputsFinite J.Γ J.Sg J.C J.A J.N J.U ∧ AEnv.WF DD Θ J.A

/-- A judgment's outputs are finite and its output allocation environment well
sorted. -/
def DNode.OutFin : DNode DD FD → Prop
  | .e Θ J _ => OutputsFinite J.A' J.N' J.U' ∧ AEnv.WF DD Θ J.A'
  | .p Θ J _ => OutputsFinite J.A' J.N' J.U' ∧ AEnv.WF DD Θ J.A'

theorem DNode.outFin (hwf : WfDecl DD) (n : DNode DD FD) (hcc : n.CC) (h : n.InFin) : n.OutFin := by
  cases n with
  | e Θ J D => exact ⟨D.finite_out hwf hcc h.1, D.awf_out hcc h.2⟩
  | p Θ J D =>
    obtain ⟨h₁, h₂⟩ := PatType.finite_out hwf D hcc h.1
    exact ⟨h₁, h₂ h.2⟩

theorem DNode.child_inFin (hwf : WfDecl DD) (n c : DNode DD FD) (hc : c ∈ n.children)
    (hcc : n.CC) (h : n.InFin) : c.InFin := by
  cases n with
  | e Θ J D =>
    obtain ⟨⟨hΓ, hS, hC, hA, hN, hU⟩, hw⟩ := h
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ l _ _ _ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨⟨hΓ, hS, hC, hA, hN, hU⟩, hw⟩
      · obtain ⟨hA', hN', hU'⟩ := D₁.finite_out hwf hcc.1 ⟨hΓ, hS, hC, hA, hN, hU⟩
        exact ⟨⟨hΓ.update _ _, hS.union (Set.finite_singleton l), hC, hA', hN', hU'⟩, D₁.awf_out hcc.1 hw⟩
    | tCase =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · exact ⟨⟨hΓ, hS, hC, hA, hN, hU⟩, hw⟩
      · exact ⟨⟨hΓ, hS, hC, hA, hN, hU⟩, hw⟩
    | tStart _ _ _ _ _ _ _ _ _ L R τ _ _ _ hτ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ⟨⟨hΓ, hS, hC.update _ _, hA.update _ _, hN.union (fiber_finite L R (regPath_finite hwf hτ)), hU⟩,
        hw.start hτ L⟩
    | tAdvTags _ _ _ _ _ _ _ _ _ L _ _ ρ _ _ _ _ F _ _ _ _ hR _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ⟨⟨hΓ, hS, hC.update _ _, hA.update _ _,
        (hN.union (fiber_finite L ρ.region (inDesc_finite hwf hR ρ.path))).subset Set.sdiff_subset, hU⟩,
        hw.descUpdate hF ρ.path L⟩
    | tAdvField _ _ _ _ _ _ _ _ _ L _ _ ρ _ _ _ F _ _ hA' _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ⟨⟨hΓ, hS, hC.update _ _, hA.update _ _, hN.union (Set.finite_singleton _), hU⟩,
        hw.pointUpdate hF hA'.regPath L⟩
    | tAfter _ _ _ _ _ _ _ _ _ L _ ρ _ _ F _ _ _ _ hR _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ⟨⟨hΓ, hS, hC.update _ _, hA.update _ _,
        hN.union (fiber_finite L ρ.region (inDesc_finite hwf hR ρ.path)), hU⟩, hw.descUpdate hF ρ.path L⟩
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨⟨hΓ, hS, hC, hA, hN, hU⟩, hw⟩
      · exact ⟨⟨hΓ, hS, hC, hA, hN, hU⟩, hw⟩
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact ⟨⟨hΓ, hS, hC, hA, hN, hU⟩, hw⟩
    | tRegion _ _ _ _ _ _ _ _ _ R τ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ⟨⟨hΓ, hS, hC, hA.update _ _, hN, hU⟩, hw.insertUnstarted_ext R τ⟩
  | p Θ J D =>
    obtain ⟨⟨hΓ, hS, hC, hA, hN, hU⟩, hw⟩ := h
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine ⟨⟨TEnv.extend_finite hΓ bs, hS.union ?_, hC, hA, hN, hU⟩, hw⟩
      refine ((List.finite_toSet bs).image fun b => b.2.loc).subset ?_
      rintro _ ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩

/-- Adequacy of the finite-environment representation: in a clause-complete
derivation whose conclusion has finite inputs and a well-sorted allocation
environment, under `⊢data`, every judgment has finite inputs and outputs and
well-sorted allocation environments, so every judgment is one of the
grammar's (for these components). -/
theorem DNode.fin_nodes (hwf : WfDecl DD) (root : DNode DD FD) (hcc : root.CC) (h : root.InFin) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n → n.InFin ∧ n.OutFin := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n hn
    simp only [DNode.subAt, Option.some.injEq] at hn
    subst hn
    exact ⟨h, root.outFin hwf hcc h⟩
  | cons i a ih =>
    intro n hn
    simp only [DNode.subAt] at hn
    cases hc : root.children[i]? with
    | none => simp [hc] at hn
    | some c =>
      rw [hc, Option.bind_some] at hn
      have hmem : c ∈ root.children := List.mem_of_getElem? hc
      exact ih c ((DNode.child_facts root c hmem).1 hcc) (root.child_inFin hwf c hmem hcc h) n hn

/-! ### Without clause-completeness the outputs are unconstrained -/

open Findings.RenameAtom in
/-- A zero-clause T-Case, at finite inputs, may conclude at an infinite output
pending-location set: the raw typing relation does not keep outputs finite. -/
theorem zero_clause_unbounded : ∃ (Sg : LocSet) (D : HasType DD₀ [] Θ₀
    ⟨fun _ => none, Sg, fun _ => none, fun _ => none, ∅, ∅, fun _ => none, Set.univ, ∅,
      .case (.locval m) [], ⟨τ, ⟨L, ρ⟩⟩⟩),
    InputsFinite (fun _ => none) Sg (fun _ => none) (fun _ => none) ∅ ∅ ∧
      ¬ OutputsFinite (fun _ => none) (Set.univ : LocSet) ∅ ∧ ¬ D.ClauseComplete := by
  refine ⟨{m}, .tCase _ _ _ _ _ _ _ _ _ (.locval m) τu m [] _
      (.tLoc _ _ _ _ _ _ τu τu m (by simp) (by simp [Θ₀, m]) (.nil _)) (by simp)
      (fun K' τs h => absurd h (not_inCtors_τu K' τs)) (fun i => Fin.elim0 i), ?_, ?_, ?_⟩
  · exact ⟨by simp [MapFinite], Set.finite_singleton _, by simp [MapFinite], by simp [MapFinite],
      Set.finite_empty, Set.finite_empty⟩
  · rintro ⟨-, h, -⟩
    refine Set.infinite_of_injective_forall_mem (s := (Set.univ : LocSet)) (f := fun n : ℕ => (⟨⟨n⟩, ρ⟩ : Loc)) ?_ (fun _ => Set.mem_univ _) h
    intro a b e; simpa using e
  · simp [HasType.ClauseComplete]

open Findings.RenameAtom in
/-- The declarations of that example satisfy `⊢data`: the failure is not a
failure of declaration well-formedness. -/
theorem wfDecl_DD₀ : WfDecl DD₀ := by
  refine ⟨by simp [DD₀], ?_, ?_, ?_, ?_⟩
  · intro d hd K τs hk τ' hτ'
    simp only [DD₀, List.mem_singleton] at hd; subst hd
    simp only [List.mem_singleton, Prod.mk.injEq] at hk; obtain ⟨-, rfl⟩ := hk
    simp at hτ'
  · intro d hd K τs hk
    simp only [DD₀, List.mem_singleton] at hd; subst hd
    simp only [List.mem_singleton, Prod.mk.injEq] at hk; obtain ⟨-, rfl⟩ := hk
    exact ⟨0, le_rfl, fun j hj => by omega, fun j _ h => by simp at h⟩
  · intro τ' h
    have key : ∀ a b, Packs DD₀ a b → False := by
      rintro a b ⟨K, τs, ⟨d, hd, -, hk⟩, hmem, -⟩
      simp only [DD₀, List.mem_singleton] at hd; subst hd
      simp only [List.mem_singleton, Prod.mk.injEq] at hk; obtain ⟨-, rfl⟩ := hk
      simp at hmem
    rcases h with h | ⟨_, h⟩
    · exact key _ _ h
    · exact key _ _ h
  · intro d hd
    simp only [DD₀, List.mem_singleton] at hd; subst hd
    simp

end SoCal
