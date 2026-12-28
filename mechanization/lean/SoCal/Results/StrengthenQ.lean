/-
lem:strengthen-a read as def:inert-restriction reads it: removing a set `Q` of
regions no subject names from every allocation environment of a derivation
leaves the `Q`-restriction, node by node (same rule, each node's judgment the
original's with the keys of `Q` removed from both allocation environments).
This is the structural interface lem:preservation-core reads at `D_1^-`; the
statement of lem:strengthen-a itself is `lem_strengthen_a`.
-/
import SoCal.Results.StrengthenA
import SoCal.Results.Restriction

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Removing a set of keys -/

theorem AEnv.removeSet_ne {A : AEnv} {Q : Finset Region} {R : Region} (h : R ∉ Q) :
    A.removeSet Q R = A R := by
  simp [AEnv.removeSet, h]

theorem AEnv.removeSet_update_comm {A : AEnv} {Q : Finset Region} {R' : Region} (h : R' ∉ Q)
    (v : Option AState) : AEnv.removeSet (Function.update A R' v) Q = Function.update (A.removeSet Q) R' v := by
  funext R
  by_cases hR : R = R'
  · subst hR; simp [AEnv.removeSet, h]
  · by_cases hQ : R ∈ Q <;> simp [AEnv.removeSet, Function.update_of_ne hR, hQ]

theorem AObs.removeSet_iff {A : AEnv} {Q : Finset Region} {q : Pos} (h : q.region ∉ Q) (o : Obs) :
    AObs DD Θ (A.removeSet Q) q o ↔ AObs DD Θ A q o := by
  simp only [AObs, AEnv.removeSet_ne h]

theorem AtomFreshEnvs.removeSet_A {a : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (h : AtomFreshEnvs a Γ Sg C A N U) (Q : Finset Region) :
    AtomFreshEnvs a Γ Sg C (A.removeSet Q) N U := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun ⟨R', F, π, hF, hπ⟩ => h.2.2.2.1 ⟨R', F, π, ?_, hπ⟩, h.2.2.2.2⟩
  by_cases hR : R' ∈ Q
  · simp [AEnv.removeSet, hR] at hF
  · rwa [AEnv.removeSet_ne hR] at hF

theorem RegionFreshEnvs.removeSet_A {R' : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (h : RegionFreshEnvs R' Γ Sg C A N U) (Q : Finset Region) :
    RegionFreshEnvs R' Γ Sg C (A.removeSet Q) N U := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun hR' => h.2.2.2.1 ?_, h.2.2.2.2⟩
  by_cases hR : R' ∈ Q
  · simp [AEnv.removeSet, AEnv.regionsOcc, hR] at hR'
  · simpa [AEnv.regionsOcc, AEnv.removeSet_ne hR] using hR'

/-! ### The node-by-node restriction relation -/

/-- `n'` is `n` with the keys of `Q` removed at every node: the second half of
`QRestriction`. -/
def DNode.Restr (Q : Finset Region) (n' n : DNode DD FD) : Prop :=
  ∀ a, match n'.subAt a, n.subAt a with
    | some m', some m => m'.rule = m.rule ∧ m'.Judgment = m.JudgR Q
    | none, none => True
    | _, _ => False

theorem DNode.Restr.of_children {Q : Finset Region} {n' n : DNode DD FD} (hr : n'.rule = n.rule)
    (hj : n'.Judgment = n.JudgR Q) (hl : n'.children.length = n.children.length)
    (hc : ∀ i (h' : i < n'.children.length) (h : i < n.children.length),
      DNode.Restr Q n'.children[i] n.children[i]) : DNode.Restr Q n' n := by
  intro a
  cases a with
  | nil => exact ⟨hr, hj⟩
  | cons i a =>
    simp only [DNode.subAt]
    by_cases hi : i < n'.children.length
    · have hi' : i < n.children.length := hl ▸ hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.bind_some, Option.bind_some]
      exact hc i hi hi' a
    · have hi' : ¬ i < n.children.length := hl ▸ hi
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simp

theorem DNode.Restr.leaf {Q : Finset Region} {n' n : DNode DD FD} (hr : n'.rule = n.rule)
    (hj : n'.Judgment = n.JudgR Q) (h₀' : n'.children = []) (h₀ : n.children = []) :
    DNode.Restr Q n' n :=
  DNode.Restr.of_children hr hj (by rw [h₀, h₀']) (fun i h => by simp [h₀'] at h)

theorem DNode.Restr.cast_left {Q : Finset Region} {n : DNode DD FD} {J J' : Judg} (h : J = J')
    {D : HasType DD FD Θ J} (hs : DNode.Restr Q (DNode.e _ J D) n) :
    DNode.Restr Q (DNode.e _ J' (HasType.cast h D)) n := by
  rw [DNode.e_hcast]; exact hs

theorem DNode.Restr.ofFn {Q : Finset Region} {n₁ : ℕ} {f₁ g₁ : Fin n₁ → DNode DD FD}
    (h₁ : ∀ j, DNode.Restr Q (f₁ j) (g₁ j)) :
    ∀ i (h : i < (List.ofFn f₁).length) (h' : i < (List.ofFn g₁).length),
      DNode.Restr Q (List.ofFn f₁)[i] (List.ofFn g₁)[i] := by
  intro i h h'
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact h₁ ⟨i, by simpa using h⟩

theorem DNode.Restr.ofFn_append {Q : Finset Region} {n₁ n₂ : ℕ} {f₁ g₁ : Fin n₁ → DNode DD FD}
    {f₂ g₂ : Fin n₂ → DNode DD FD}
    (h₁ : ∀ j, DNode.Restr Q (f₁ j) (g₁ j)) (h₂ : ∀ t, DNode.Restr Q (f₂ t) (g₂ t)) :
    ∀ i (h : i < (List.ofFn f₁ ++ List.ofFn f₂).length) (h' : i < (List.ofFn g₁ ++ List.ofFn g₂).length),
      DNode.Restr Q (List.ofFn f₁ ++ List.ofFn f₂)[i] (List.ofFn g₁ ++ List.ofFn g₂)[i] := by
  intro i h h'
  by_cases hi : i < n₁
  · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hi),
      List.getElem_append_left (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn, List.getElem_ofFn]
    exact h₁ ⟨i, hi⟩
  · simp only [List.length_append, List.length_ofFn] at h
    rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
      List.getElem_append_right (by rw [List.length_ofFn]; omega), List.getElem_ofFn, List.getElem_ofFn]
    simp only [List.length_ofFn]
    exact h₂ ⟨i - n₁, by omega⟩

/-- A value node's rule is fixed by the value's form, and it has no premises. -/
theorem HasType.val_node {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) :
    (DNode.e _ J D).children = [] ∧ (∀ x, J.e = .val (.var x) → (DNode.e _ J D).rule = .tVar) ∧
      (∀ l, J.e = .val (.locval l) → (DNode.e _ J D).rule = .tLoc) := by
  cases D <;> simp_all [DNode.children, DNode.rule, Expr.IsVal]

/-- A value premise re-derived at a restricted allocation environment is its
restriction: its rule is fixed by the value's form, and it has no premises. -/
theorem HasType.restr_val {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) (Q : Finset Region)
    (D' : HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A.removeSet Q, J.N, J.U, J.A.removeSet Q, J.N', J.U', J.e, J.t⟩) :
    DNode.Restr Q (DNode.e _ _ D') (DNode.e _ J D) := by
  obtain ⟨hA, -⟩ := D.val_any_A hv J.A
  obtain ⟨c, hx, hl⟩ := D.val_node hv
  obtain ⟨c', hx', hl'⟩ := D'.val_node hv
  refine DNode.Restr.leaf ?_ ?_ c' c
  · obtain ⟨v, hv'⟩ : ∃ v, J.e = .val v := by
      cases h : J.e <;> simp_all [Expr.IsVal]
    cases v with
    | var x => rw [hx x hv', hx' x hv']
    | locval l => rw [hl l hv', hl' l hv']
  · obtain ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ := J
    simp only at hA
    subst hA
    rfl

/-! ### strengthen-a, by restriction -/

set_option maxHeartbeats 1000000 in
/-- Removing a set `Q` of regions no subject names from every allocation
environment of `D` leaves its `Q`-restriction, node by node. -/
theorem HasType.strengthenQ (Q : Finset Region) {J : Judg} (D : HasType DD FD Θ J)
    (hQ : ∀ R ∈ Q, R ∉ J.e.regions) :
    ∃ D' : HasType DD FD Θ (J.restrict Q), DNode.Restr Q (DNode.e _ _ D') (DNode.e _ J D) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => (∀ R ∈ Q, R ∉ J.e.regions) → ∃ D' : HasType DD FD Θ (J.restrict Q),
        DNode.Restr Q (DNode.e _ _ D') (DNode.e _ J D))
    (motive_2 := fun Θ J D => (∀ R ∈ Q, R ∉ J.pat.regions) → ∃ D' : PatType DD FD Θ (J.restrict Q),
        DNode.Restr Q (DNode.p _ _ D') (DNode.p _ J D))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hQ
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _
    exact ⟨.tVar Γ Sg C (A.removeSet Q) N U x τ τR l hΓ hS hR hτ, DNode.Restr.leaf rfl rfl rfl rfl⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _
    exact ⟨.tLoc Γ Sg C (A.removeSet Q) N U τ τR l hS hR hτ, DNode.Restr.leaf rfl rfl rfl rfl⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hQ
    obtain ⟨D₁', s₁⟩ := ih₁ (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
        List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    obtain ⟨D₂', s₂⟩ := ih₂ (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
        List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    refine ⟨.tLet Γ Sg C (A.removeSet Q) N U (A'.removeSet Q) N' U' (A''.removeSet Q) N'' U'' x τ₁ l
      e₁ e₂ t₂ D₁' D₂', DNode.Restr.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact s₁
    | 1, _ => exact s₂
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hQ
    obtain ⟨-, ⟨Dv'⟩⟩ := Dv.val_any_A trivial (A.removeSet Q)
    have hsub : ∀ i : Fin pats.length, ∀ R ∈ Q, R ∉ pats[i].regions :=
      fun i R hR h => hQ R hR (Pat.regions_sub_case (List.getElem_mem i.2) h)
    refine ⟨.tCase Γ Sg C (A.removeSet Q) N U (A'.removeSet Q) N' U' v τs'' ls pats t Dv' hd hc
      fun i => Classical.choose (ihp i (hsub i)), DNode.Restr.of_children rfl rfl
        (by simp [DNode.children]) fun i h h' => ?_⟩
    cases i with
    | zero => exact HasType.restr_val Dv trivial Q Dv'
    | succ i =>
      have hi : i < pats.length := by simpa [DNode.children] using h
      simp only [DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
      exact Classical.choose_spec (ihp ⟨i, hi⟩ (hsub ⟨i, hi⟩))
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R' τ e t hA hτ hfresh hN'' hres D ih hQ
    have hne : R' ∉ Q := fun h => hQ R' h (by simp [Expr.regions, Expr.locs, locRegions, Loc.root])
    obtain ⟨D', s'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    have hc : (A.start DD Θ R' L).removeSet Q = (A.removeSet Q).start DD Θ R' L :=
      AEnv.removeSet_update_comm hne _
    have hA' : AObs DD Θ (A.removeSet Q) ⟨R', []⟩ .phi := (AObs.removeSet_iff hne _).2 hA
    exact ⟨.tStart Γ Sg C (A.removeSet Q) N U (A''.removeSet Q) N'' U' L R' τ e t hA' hτ
      (hfresh.removeSet_A Q) hN'' hres (HasType.cast (by simp only [Judg.restrict]; rw [hc]) D'),
      DNode.Restr.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.Restr.cast_left _ s'⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hQ
    have hne : ρ.region ∉ Q := fun h => hQ _ h (by simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D', s'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAdvTags Γ Sg C (A.removeSet Q) N U (A''.removeSet Q) N'' U' L L' L₀ ρ K τR τp τs F e t
      ((AObs.removeSet_iff hne _).2 hA) hN hR hτp hK hself hroot hchain hothers (hfresh.removeSet_A Q)
      hN'' hres (by rw [AEnv.removeSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restrict, Judg.mk.injEq, AEnv.set, AEnv.removeSet_update_comm hne, and_self]) D'),
      DNode.Restr.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.Restr.cast_left _ s'⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hQ
    have hne : ρ.region ∉ Q := fun h => hQ _ h (by simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D', s'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAdvField Γ Sg C (A.removeSet Q) N U (A''.removeSet Q) N'' U' L L' L₀ ρ K j τ' F e t
      ((AObs.removeSet_iff hne _).2 hA) hN hS hU hty hchain (hfresh.removeSet_A Q) hN'' hres
      (by rw [AEnv.removeSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restrict, Judg.mk.injEq, AEnv.set, AEnv.removeSet_update_comm hne, and_self]) D'),
      DNode.Restr.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.Restr.cast_left _ s'⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hQ
    have hne : ρ.region ∉ Q := fun h => hQ _ h (by simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D', s'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAfter Γ Sg C (A.removeSet Q) N U (A''.removeSet Q) N'' U' L L' ρ τR τ' F e t
      ((AObs.removeSet_iff hne _).2 hA) hS hR hτ' hU hN hnonroot hbelow (hfresh.removeSet_A Q) hN''
      hres (by rw [AEnv.removeSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restrict, Judg.mk.injEq, AEnv.set, AEnv.removeSet_update_comm hne, and_self]) D'),
      DNode.Restr.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.Restr.cast_left _ s'⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hQ
    have hne : ρ.region ∉ Q := fun h => hQ _ h (by simp [Expr.regions, Expr.locs, locRegions])
    have hAentry' := hAentry
    simp only [← AObs.removeSet_iff (A := A) (Q := Q) hne] at hAentry'
    let Dfac' := fun j => ((Dfac j).val_any_A trivial (A.removeSet Q)).2.some
    let Dself' := fun t => ((Dself t).val_any_A trivial (A.removeSet Q)).2.some
    let D' := HasType.tData Γ Sg C (A.removeSet Q) N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀
      hfac htags hafter hN hlink hNchain hbelow hAentry' hUfac hUself
      (by rw [AEnv.removeSet_ne hne]; exact hF) Dfac' Dself'
    have hc : (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))).removeSet Q =
        (A.removeSet Q).set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)) :=
      AEnv.removeSet_update_comm hne _
    refine ⟨HasType.cast (by simp only [Judg.restrict]; rw [hc]) D', DNode.Restr.cast_left _ ?_⟩
    refine DNode.Restr.of_children rfl (by simp only [DNode.Judgment, DNode.JudgR, Judg.restrict, hc])
      (by simp [D', DNode.children]) ?_
    exact DNode.Restr.ofFn_append (fun j => HasType.restr_val (Dfac j) trivial Q (Dfac' j))
      (fun t => HasType.restr_val (Dself t) trivial Q (Dself' t))
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs hQ
    have hne : lout.pos.region ∉ Q := fun h => hQ _ h (by
      simp only [Expr.regions, Expr.locs, locRegions, List.mem_append, List.mem_map]
      exact Or.inl ⟨lout, Or.inl (List.mem_of_getElem? hout), rfl⟩)
    let Dargs' := fun i => ((Dargs i).val_any_A trivial (A.removeSet Q)).2.some
    exact ⟨.tApp Γ Sg C (A.removeSet Q) N U f ts xs body locs vs lout τro hfun hshape hlocs hcons
      hout hR hτ hN hlink ((AObs.removeSet_iff hne _).2 hA) hlinks hsrcs hothers Dargs',
      DNode.Restr.of_children rfl rfl (by simp [DNode.children])
        (DNode.Restr.ofFn fun i => HasType.restr_val (Dargs i) trivial Q (Dargs' i))⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hQ
    have hne' : R' ∉ Q := fun h => hQ R' h (by simp [Expr.regions, Expr.bareRegions])
    obtain ⟨D', s'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    have hc : (A''.removeSet Q).remove R' = (A''.remove R').removeSet Q := by
      simp only [AEnv.remove]; exact (AEnv.removeSet_update_comm hne' none).symm
    exact ⟨HasType.cast (by dsimp only [Judg.restrict]; rw [hc])
      (.tRegion Γ Sg C (A.removeSet Q) N U (A''.removeSet Q) N' U' R' τ e t hdom (hfresh.removeSet_A Q)
        (HasType.cast (by simp only [Judg.restrict, AEnv.insertUnstarted, AEnv.removeSet_update_comm hne'])
          D') hne hNR hUR),
      DNode.Restr.cast_left _ (DNode.Restr.of_children rfl
        (by simp only [DNode.Judgment, DNode.JudgR, Judg.restrict, hc]) rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.Restr.cast_left _ s')⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hQ
    obtain ⟨D', s'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Pat.regions, Expr.regions, Pat.locs, Pat.bareRegions, locRegions, List.map_append,
        List.mem_append] at h ⊢
      tauto))
    exact ⟨.tPat τs'' ls Γ Sg C (A.removeSet Q) N U (A'.removeSet Q) N' U' K bs e t τs hK hn hbind
      (fun b hb => (hfresh b hb).removeSet_A Q) hLd hxd hres D',
      DNode.Restr.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩

/-- The `Q`-restriction of `D` against `M` (def:inert-restriction), given the
three items at every member of `Q`. -/
theorem HasType.qRestriction (Q : Finset Region) (M : MEnv) {J : Judg} (D : HasType DD FD Θ J)
    (hside : ∀ R ∈ Q, J.A R = some .unstarted ∧
      R ∉ J.e.regions ∧ R ∉ TEnv.regions J.Γ ∧ R ∉ LocSet.regions J.Sg ∧
      R ∉ CEnv.inertRegions J.C ∧ R ∉ LocSet.regions J.N ∧ R ∉ LocSet.regions J.U ∧
      R ≠ J.t.loc.pos.region ∧ ∀ L π, ¬ MDef DD Θ M ⟨L, ⟨R, π⟩⟩) :
    ∃ D' : HasType DD FD Θ (J.restrict Q), QRestriction Q M ⟨_, D'⟩ ⟨J, D⟩ := by
  obtain ⟨D', h⟩ := D.strengthenQ Q fun R hR => (hside R hR).2.1
  exact ⟨D', hside, h⟩

end SoCal
