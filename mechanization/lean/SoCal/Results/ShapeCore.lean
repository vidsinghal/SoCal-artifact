/-
The shape of a derivation and clause-completeness.

`DNode.Shape n n'` says that `n'` has `n`'s tree: the same addresses, and at
each address the same rule, except that a value leaf (T-Var or
T-Concrete-Loc) may stand where the other has a value leaf of the other kind
(value substitution replaces a variable leaf by a location-value leaf).
Clause-completeness depends only on that shape (`HasType.cc_of_shape`): it
says every T-Case node has a second premise, its first clause.
-/
import SoCal.DerivDefs

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ Θ' : Theta}

theorem DNode.e_cast {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J) :
    DNode.e _ J' (h ▸ D) = DNode.e _ J D := by subst h; rfl

theorem DNode.p_cast {J J' : PJudg} (h : J = J') (D : PatType DD FD Θ J) :
    DNode.p _ J' (h ▸ D) = DNode.p _ J D := by subst h; rfl

/-- The judgment a derivation derives, as an equation to rewrite one side of. -/
theorem HasType.judg_eq {J : Judg} (_D : HasType DD FD Θ J) : J = J := rfl
theorem PatType.judg_eq {J : PJudg} (_D : PatType DD FD Θ J) : J = J := rfl

/-- Transport a derivation along an equation of judgments. -/
def HasType.cast {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J) : HasType DD FD Θ J' := h ▸ D

def PatType.cast {J J' : PJudg} (h : J = J') (D : PatType DD FD Θ J) : PatType DD FD Θ J' := h ▸ D

@[simp] theorem DNode.e_hcast {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J) :
    DNode.e _ J' (HasType.cast h D) = DNode.e _ J D := by subst h; rfl

@[simp] theorem DNode.p_pcast {J J' : PJudg} (h : J = J') (D : PatType DD FD Θ J) :
    DNode.p _ J' (PatType.cast h D) = DNode.p _ J D := by subst h; rfl

theorem HasType.cast_cc {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    (HasType.cast h D).ClauseComplete := by subst h; exact hcc

theorem PatType.cast_cc {J J' : PJudg} (h : J = J') (D : PatType DD FD Θ J) (hcc : D.ClauseComplete) :
    (PatType.cast h D).ClauseComplete := by subst h; exact hcc

/-! ### Shape -/

/-- Two rules match: equal, or both value leaves. -/
def RuleMatch (r r' : Rule) : Prop := r = r' ∨ ((r = .tVar ∨ r = .tLoc) ∧ (r' = .tVar ∨ r' = .tLoc))

/-- `n'` has `n`'s shape. -/
def DNode.Shape (n : DNode DD FD) (n' : DNode DD FD) : Prop :=
  ∀ a, (∀ m, n.subAt a = some m → ∃ m', n'.subAt a = some m' ∧ RuleMatch m.rule m'.rule) ∧
    (∀ m', n'.subAt a = some m' → ∃ m, n.subAt a = some m)

theorem DNode.Shape.of_children {n : DNode DD FD} {n' : DNode DD FD} (hr : RuleMatch n.rule n'.rule)
    (hl : n.children.length = n'.children.length)
    (hc : ∀ i (h : i < n.children.length) (h' : i < n'.children.length),
      DNode.Shape n.children[i] n'.children[i]) : DNode.Shape n n' := by
  intro a
  cases a with
  | nil =>
    refine ⟨fun m hm => ?_, fun m' _ => ⟨n, rfl⟩⟩
    simp only [DNode.subAt, Option.some.injEq] at hm
    subst hm
    exact ⟨n', rfl, hr⟩
  | cons i a =>
    simp only [DNode.subAt]
    by_cases hi : i < n.children.length
    · have hi' : i < n'.children.length := hl ▸ hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.bind_some, Option.bind_some]
      exact hc i hi hi' a
    · have hi' : ¬ i < n'.children.length := hl ▸ hi
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simp

theorem DNode.Shape.leaf {n : DNode DD FD} {n' : DNode DD FD} (hr : RuleMatch n.rule n'.rule)
    (h₀ : n.children = []) (h₀' : n'.children = []) : DNode.Shape n n' :=
  DNode.Shape.of_children hr (by rw [h₀, h₀']) (fun i h => by simp [h₀] at h)

theorem DNode.Shape.ofFn {n₁ : ℕ} {f₁ : Fin n₁ → DNode DD FD} {g₁ : Fin n₁ → DNode DD FD}
    (h₁ : ∀ j, DNode.Shape (f₁ j) (g₁ j)) :
    ∀ i (h : i < (List.ofFn f₁).length) (h' : i < (List.ofFn g₁).length),
      DNode.Shape (List.ofFn f₁)[i] (List.ofFn g₁)[i] := by
  intro i h h'
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact h₁ ⟨i, by simpa using h⟩

theorem DNode.Shape.ofFn_append {n₁ n₂ : ℕ} {f₁ : Fin n₁ → DNode DD FD} {g₁ : Fin n₁ → DNode DD FD}
    {f₂ : Fin n₂ → DNode DD FD} {g₂ : Fin n₂ → DNode DD FD} (h₁ : ∀ j, DNode.Shape (f₁ j) (g₁ j))
    (h₂ : ∀ t, DNode.Shape (f₂ t) (g₂ t)) :
    ∀ i (h : i < (List.ofFn f₁ ++ List.ofFn f₂).length) (h' : i < (List.ofFn g₁ ++ List.ofFn g₂).length),
      DNode.Shape (List.ofFn f₁ ++ List.ofFn f₂)[i] (List.ofFn g₁ ++ List.ofFn g₂)[i] := by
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

/-- A cast node has the shape of the node it casts. -/
theorem DNode.Shape.cast_right {n : DNode DD FD} {J J' : Judg} (h : J = J') {D : HasType DD FD Θ' J}
    (hs : DNode.Shape n (DNode.e _ J D)) : DNode.Shape n (DNode.e _ J' (HasType.cast h D)) := by
  rw [DNode.e_hcast]; exact hs

theorem DNode.Shape.pcast_right {n : DNode DD FD} {J J' : PJudg} (h : J = J') {D : PatType DD FD Θ' J}
    (hs : DNode.Shape n (DNode.p _ J D)) : DNode.Shape n (DNode.p _ J' (PatType.cast h D)) := by
  rw [DNode.p_pcast]; exact hs

/-! ### Clause-completeness is a property of the shape -/

theorem DNode.subAt_snoc (n : DNode DD FD) (a : List ℕ) (i : ℕ) :
    n.subAt (a ++ [i]) = (n.subAt a).bind fun m => m.children[i]? := by
  induction a generalizing n with
  | nil => simp only [List.nil_append, DNode.subAt, Option.bind_some]; cases n.children[i]? <;> rfl
  | cons j a ih =>
    simp only [List.cons_append, DNode.subAt]
    cases n.children[j]? with
    | none => rfl
    | some c => simp only [Option.bind_some]; exact ih c

/-- Every T-Case node has a second premise (its first clause). -/
def DNode.CaseClauses (n : DNode DD FD) : Prop :=
  ∀ a m, n.subAt a = some m → m.rule = .tCase → (m.children[1]?).isSome

theorem DNode.caseClauses_iff (n : DNode DD FD) :
    n.CaseClauses ↔ (n.rule = .tCase → (n.children[1]?).isSome) ∧ ∀ c ∈ n.children, c.CaseClauses := by
  constructor
  · intro h
    refine ⟨h [] n rfl, fun c hc a m hm => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact h (i :: a) m (by simp [DNode.subAt, List.getElem?_eq_getElem hi, hm])
  · rintro ⟨h₀, h₁⟩ a m hm
    cases a with
    | nil => simp only [DNode.subAt, Option.some.injEq] at hm; subst hm; exact h₀
    | cons i a =>
      simp only [DNode.subAt] at hm
      cases hc : n.children[i]? with
      | none => rw [hc] at hm; simp at hm
      | some c =>
        rw [hc, Option.bind_some] at hm
        exact h₁ c (List.mem_of_getElem? hc) a m hm

theorem HasType.cc_val {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) : D.ClauseComplete := by
  cases D <;> first | trivial | simp [Expr.IsVal] at hv

theorem HasType.caseClauses_val {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) :
    (DNode.e _ J D).CaseClauses := by
  intro a m hm hr
  cases D with
  | tVar =>
    cases a with
    | nil => simp only [DNode.subAt, Option.some.injEq] at hm; subst hm; simp [DNode.rule] at hr
    | cons i a => simp [DNode.subAt, DNode.children] at hm
  | tLoc =>
    cases a with
    | nil => simp only [DNode.subAt, Option.some.injEq] at hm; subst hm; simp [DNode.rule] at hr
    | cons i a => simp [DNode.subAt, DNode.children] at hm
  | _ => simp [Expr.IsVal] at hv

/-- Clause-completeness is the shape property "every T-Case node has a
clause". -/
theorem HasType.cc_iff {J : Judg} (D : HasType DD FD Θ J) : D.ClauseComplete ↔ (DNode.e _ J D).CaseClauses := by
  refine HasType.rec (motive_1 := fun Θ J D => D.ClauseComplete ↔ (DNode.e _ J D).CaseClauses)
    (motive_2 := fun Θ J D => D.ClauseComplete ↔ (DNode.p _ J D).CaseClauses)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  all_goals intros
  all_goals rw [DNode.caseClauses_iff]
  case tVar => simp [HasType.ClauseComplete, DNode.children, DNode.rule]
  case tLoc => simp [HasType.ClauseComplete, DNode.children, DNode.rule]
  case tLet =>
    rename_i ih₁ ih₂
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, reduceCtorEq, false_implies, true_and, ih₁, ih₂]
  case tCase =>
    rename_i Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.mem_ofFn,
      forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff, true_implies, ← ihv, ← ihp,
      List.getElem?_cons_succ, List.getElem?_ofFn]
    constructor
    · rintro ⟨hne, hv, hp⟩
      have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
      exact ⟨by simp [h0], hv, hp⟩
    · rintro ⟨h0, hv, hp⟩
      refine ⟨fun he => ?_, hv, hp⟩
      subst he; simp at h0
  case tStart =>
    rename_i ih
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, reduceCtorEq, false_implies, true_and, ih]
  case tAdvTags =>
    rename_i ih
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, reduceCtorEq, false_implies, true_and, ih]
  case tAdvField =>
    rename_i ih
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, reduceCtorEq, false_implies, true_and, ih]
  case tAfter =>
    rename_i ih
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, reduceCtorEq, false_implies, true_and, ih]
  case tRegion =>
    rename_i ih
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, reduceCtorEq, false_implies, true_and, ih]
  case tPat =>
    rename_i ih
    simp only [PatType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, reduceCtorEq, false_implies, true_and, ih]
  case tData =>
    rename_i ihf ihs
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_append, List.mem_ofFn,
      reduceCtorEq, false_implies, true_and]
    constructor
    · rintro ⟨hf, hs⟩ c (⟨j, rfl⟩ | ⟨t, rfl⟩)
      exacts [(ihf j).1 (hf j), (ihs t).1 (hs t)]
    · intro h
      exact ⟨fun j => (ihf j).2 (h _ (Or.inl ⟨j, rfl⟩)), fun t => (ihs t).2 (h _ (Or.inr ⟨t, rfl⟩))⟩
  case tApp =>
    rename_i ih
    simp only [HasType.ClauseComplete, DNode.children, DNode.rule, List.mem_ofFn, reduceCtorEq,
      false_implies, true_and]
    constructor
    · rintro h c ⟨i, rfl⟩; exact (ih i).1 (h i)
    · intro h i; exact (ih i).2 (h _ ⟨i, rfl⟩)

theorem PatType.cc_iff {J : PJudg} (D : PatType DD FD Θ J) : D.ClauseComplete ↔ (DNode.p _ J D).CaseClauses := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    rw [DNode.caseClauses_iff]
    simp only [PatType.ClauseComplete, DNode.children, DNode.rule, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, reduceCtorEq, false_implies, true_and]
    exact D.cc_iff

/-- The shape carries the "every T-Case has a clause" property. -/
theorem DNode.Shape.caseClauses {n : DNode DD FD} {n' : DNode DD FD} (hs : DNode.Shape n n')
    (h : n.CaseClauses) : n'.CaseClauses := by
  intro a m' hm' hr'
  obtain ⟨m, hm⟩ := (hs a).2 m' hm'
  obtain ⟨m'', hm'', hrm⟩ := (hs a).1 m hm
  rw [hm'] at hm''; cases hm''
  have hr : m.rule = .tCase := by
    rcases hrm with h | ⟨-, h | h⟩
    · rw [h, hr']
    · rw [hr'] at h; cases h
    · rw [hr'] at h; cases h
  have h1 := h a m hm hr
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h1
  have hsub : n.subAt (a ++ [1]) = some c := by rw [DNode.subAt_snoc, hm, Option.bind_some, hc]
  obtain ⟨c', hc', -⟩ := (hs (a ++ [1])).1 c hsub
  rw [DNode.subAt_snoc, hm', Option.bind_some] at hc'
  simp [hc']

/-- A derivation of a clause-complete derivation's shape is clause-complete. -/
theorem HasType.cc_of_shape {J : Judg} {D : HasType DD FD Θ J} {J' : Judg} {D' : HasType DD FD Θ' J'}
    (hs : DNode.Shape (DNode.e _ J D) (DNode.e _ J' D')) (hcc : D.ClauseComplete) : D'.ClauseComplete :=
  (D'.cc_iff).2 (hs.caseClauses ((D.cc_iff).1 hcc))

theorem PatType.cc_of_shape {J : PJudg} {D : PatType DD FD Θ J} {J' : PJudg} {D' : PatType DD FD Θ' J'}
    (hs : DNode.Shape (DNode.p _ J D) (DNode.p _ J' D')) (hcc : D.ClauseComplete) : D'.ClauseComplete :=
  (D'.cc_iff).2 (hs.caseClauses ((D.cc_iff).1 hcc))

/-- Two value derivations have one shape: value leaves. -/
theorem HasType.shape_val {J : Judg} (D : HasType DD FD Θ J) {J' : Judg} (D' : HasType DD FD Θ' J')
    (hv : J.e.IsVal) (hv' : J'.e.IsVal) : DNode.Shape (DNode.e _ J D) (DNode.e _ J' D') := by
  have leafy : ∀ {Θ₀ : Theta} {J₀ : Judg} (D₀ : HasType DD FD Θ₀ J₀), J₀.e.IsVal →
      ((DNode.e _ J₀ D₀).rule = .tVar ∨ (DNode.e _ J₀ D₀).rule = .tLoc) ∧ (DNode.e _ J₀ D₀).children = [] := by
    intro Θ₀ J₀ D₀ h
    cases D₀ <;> simp_all [DNode.rule, DNode.children, Expr.IsVal]
  obtain ⟨r, c⟩ := leafy D hv
  obtain ⟨r', c'⟩ := leafy D' hv'
  exact DNode.Shape.leaf (Or.inr ⟨r, r'⟩) c c'

/-! ### Node-for-node correspondence

Several results (lem:subst-reg, lem:clause-complete-stable,
lem:mustagree-rename) speak of *the* derivation a transport builds: the tree
of the given derivation with every judgment rewritten. `DNode.Corr fe fp n n'`
says exactly that `n'` is such a tree for `n`: the two have the same
addresses, the same rule at every address, and the judgment of `n'` at each
address is the rewriting (`fe` for the expression judgment, `fp` for the
clause judgment) of `n`'s there. -/

/-- Two nodes' judgments correspond under the rewritings. -/
def DNode.JRel (fe : Judg → Judg) (fp : PJudg → PJudg) : DNode DD FD → DNode DD FD → Prop
  | .e _ J _, .e _ J' _ => J' = fe J
  | .p _ J _, .p _ J' _ => J' = fp J
  | _, _ => False

/-- `n'` is `n`'s tree with every judgment rewritten. -/
def DNode.Corr (fe : Judg → Judg) (fp : PJudg → PJudg) (n : DNode DD FD) (n' : DNode DD FD) :
    Prop :=
  ∀ a, (∀ m, n.subAt a = some m → ∃ m', n'.subAt a = some m' ∧ m.rule = m'.rule ∧ DNode.JRel fe fp m m') ∧
    (∀ m', n'.subAt a = some m' → ∃ m, n.subAt a = some m)

/-- The correspondence holds when it holds at the root and child by child. -/
theorem DNode.Corr.of_children {fe : Judg → Judg} {fp : PJudg → PJudg} {n : DNode DD FD}
    {n' : DNode DD FD} (hr : n.rule = n'.rule) (hj : DNode.JRel fe fp n n')
    (hl : n.children.length = n'.children.length)
    (hc : ∀ i (h : i < n.children.length) (h' : i < n'.children.length),
      DNode.Corr fe fp n.children[i] n'.children[i]) : DNode.Corr fe fp n n' := by
  intro a
  cases a with
  | nil =>
    refine ⟨fun m hm => ?_, fun m' _ => ⟨n, rfl⟩⟩
    simp only [DNode.subAt, Option.some.injEq] at hm
    subst hm
    exact ⟨n', rfl, hr, hj⟩
  | cons i a =>
    simp only [DNode.subAt]
    by_cases hi : i < n.children.length
    · have hi' : i < n'.children.length := hl ▸ hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.bind_some, Option.bind_some]
      exact hc i hi hi' a
    · have hi' : ¬ i < n'.children.length := hl ▸ hi
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simp

theorem DNode.Corr.ofFn_append {fe : Judg → Judg} {fp : PJudg → PJudg} {n₁ n₂ : ℕ}
    {f₁ : Fin n₁ → DNode DD FD} {g₁ : Fin n₁ → DNode DD FD} {f₂ : Fin n₂ → DNode DD FD}
    {g₂ : Fin n₂ → DNode DD FD} (h₁ : ∀ j, DNode.Corr fe fp (f₁ j) (g₁ j))
    (h₂ : ∀ t, DNode.Corr fe fp (f₂ t) (g₂ t)) :
    ∀ i (h : i < (List.ofFn f₁ ++ List.ofFn f₂).length) (h' : i < (List.ofFn g₁ ++ List.ofFn g₂).length),
      DNode.Corr fe fp (List.ofFn f₁ ++ List.ofFn f₂)[i] (List.ofFn g₁ ++ List.ofFn g₂)[i] := by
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

theorem DNode.Corr.ofFn {fe : Judg → Judg} {fp : PJudg → PJudg} {n₁ : ℕ}
    {f₁ : Fin n₁ → DNode DD FD} {g₁ : Fin n₁ → DNode DD FD} (h₁ : ∀ j, DNode.Corr fe fp (f₁ j) (g₁ j)) :
    ∀ i (h : i < (List.ofFn f₁).length) (h' : i < (List.ofFn g₁).length),
      DNode.Corr fe fp (List.ofFn f₁)[i] (List.ofFn g₁)[i] := by
  intro i h h'
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact h₁ ⟨i, by simpa using h⟩

/-- A leaf corresponds to a leaf at the rewritten judgment and the same rule. -/
theorem DNode.Corr.leaf {fe : Judg → Judg} {fp : PJudg → PJudg} {n : DNode DD FD}
    {n' : DNode DD FD} (hr : n.rule = n'.rule) (hj : DNode.JRel fe fp n n')
    (h₀ : n.children = []) (h₀' : n'.children = []) : DNode.Corr fe fp n n' :=
  DNode.Corr.of_children hr hj (by rw [h₀, h₀']) (fun i h => by simp [h₀] at h)

/-- A clause-complete derivation's corresponding tree is clause-complete: the
same rule at every node, and every T-Case node with as many clauses. -/
theorem DNode.Corr.rule_at {fe : Judg → Judg} {fp : PJudg → PJudg} {n : DNode DD FD}
    {n' : DNode DD FD} (h : DNode.Corr fe fp n n') {a : List ℕ} {m : DNode DD FD}
    (hm : n.subAt a = some m) : ∃ m', n'.subAt a = some m' ∧ m.rule = m'.rule :=
  let ⟨m', h₁, h₂, _⟩ := (h a).1 m hm; ⟨m', h₁, h₂⟩


/-- A correspondence is in particular a shape. -/
theorem DNode.Corr.shape {fe : Judg → Judg} {fp : PJudg → PJudg} {n : DNode DD FD}
    {n' : DNode DD FD} (h : DNode.Corr fe fp n n') : DNode.Shape n n' := fun a =>
  ⟨fun m hm => let ⟨m', h₁, h₂, _⟩ := (h a).1 m hm; ⟨m', h₁, Or.inl h₂⟩, (h a).2⟩

theorem DNode.Corr.cast_right {fe : Judg → Judg} {fp : PJudg → PJudg} {n : DNode DD FD}
    {J J' : Judg} (h : J = J') {D : HasType DD FD Θ' J}
    (hs : DNode.Corr fe fp n (DNode.e _ J D)) : DNode.Corr fe fp n (DNode.e _ J' (HasType.cast h D)) := by
  rw [DNode.e_hcast]; exact hs

theorem DNode.Corr.pcast_right {fe : Judg → Judg} {fp : PJudg → PJudg} {n : DNode DD FD}
    {J J' : PJudg} (h : J = J') {D : PatType DD FD Θ' J}
    (hs : DNode.Corr fe fp n (DNode.p _ J D)) : DNode.Corr fe fp n (DNode.p _ J' (PatType.cast h D)) := by
  rw [DNode.p_pcast]; exact hs


/-! ### Shapes that carry each node's allocation key

`DNode.key n` is the position at which `n`'s own rule reads or writes the
allocation environment (def:aenv-traces): a `letregion`'s or `start`'s region
root, a `letloc`'s or data constructor's position, an application's output
position; `none` at the other rules. `DNode.ShapeK f n n'` is a shape whose
nodes' keys correspond through `f`. -/

def DNode.key : DNode DD FD → Option Pos
  | .e _ _ (.tRegion (R := R) ..) => some ⟨R, []⟩
  | .e _ _ (.tStart (R := R) ..) => some ⟨R, []⟩
  | .e _ _ (.tAdvField (ρ := ρ) ..) => some ρ
  | .e _ _ (.tAdvTags (ρ := ρ) ..) => some ρ
  | .e _ _ (.tAfter (ρ := ρ) ..) => some ρ
  | .e _ _ (.tData (ρ := ρ) ..) => some ρ
  | .e _ _ (.tApp (lout := lout) ..) => some lout.pos
  | _ => none

/-- A T-LetRegion node's annotation `τ_R`, the datatype its body's `Θ` binds
the region to (region-allocation extension); `none` at the other rules. -/
def DNode.annot : DNode DD FD → Option Ty
  | .e _ _ (.tRegion (τ := τ) ..) => some τ
  | _ => none

/-- A keyed shape: corresponding nodes have matching rules, keys related by `f`,
and the same `letregion` annotation (so that the region typing environments of
corresponding nodes are related as their roots' are; region-allocation
extension). -/
def DNode.ShapeK (f : Pos → Pos) (n : DNode DD FD) (n' : DNode DD FD) : Prop :=
  ∀ a, (∀ m, n.subAt a = some m → ∃ m', n'.subAt a = some m' ∧ RuleMatch m.rule m'.rule ∧
      m'.key = m.key.map f ∧ m'.annot = m.annot) ∧
    (∀ m', n'.subAt a = some m' → ∃ m, n.subAt a = some m)

theorem DNode.ShapeK.shape {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (h : DNode.ShapeK f n n') : DNode.Shape n n' := fun a =>
  ⟨fun m hm => let ⟨m', h₁, h₂, _⟩ := (h a).1 m hm; ⟨m', h₁, h₂⟩, (h a).2⟩

theorem DNode.ShapeK.of_children {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (hr : RuleMatch n.rule n'.rule) (hk : n'.key = n.key.map f)
    (hl : n.children.length = n'.children.length)
    (hc : ∀ i (h : i < n.children.length) (h' : i < n'.children.length),
      DNode.ShapeK f n.children[i] n'.children[i])
    (ha : n'.annot = n.annot := by first | rfl | simp [DNode.annot]) : DNode.ShapeK f n n' := by
  intro a
  cases a with
  | nil =>
    refine ⟨fun m hm => ?_, fun m' _ => ⟨n, rfl⟩⟩
    simp only [DNode.subAt, Option.some.injEq] at hm
    subst hm
    exact ⟨n', rfl, hr, hk, ha⟩
  | cons i a =>
    simp only [DNode.subAt]
    by_cases hi : i < n.children.length
    · have hi' : i < n'.children.length := hl ▸ hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.bind_some, Option.bind_some]
      exact hc i hi hi' a
    · have hi' : ¬ i < n'.children.length := hl ▸ hi
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simp

theorem DNode.ShapeK.leaf {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (hr : RuleMatch n.rule n'.rule) (hk : n'.key = n.key.map f)
    (h₀ : n.children = []) (h₀' : n'.children = [])
    (ha : n'.annot = n.annot := by first | rfl | simp [DNode.annot]) : DNode.ShapeK f n n' :=
  DNode.ShapeK.of_children hr hk (by rw [h₀, h₀']) (fun i h => by simp [h₀] at h) ha

theorem DNode.ShapeK.ofFn {f : Pos → Pos} {n₁ : ℕ} {f₁ : Fin n₁ → DNode DD FD}
    {g₁ : Fin n₁ → DNode DD FD} (h₁ : ∀ j, DNode.ShapeK f (f₁ j) (g₁ j)) :
    ∀ i (h : i < (List.ofFn f₁).length) (h' : i < (List.ofFn g₁).length),
      DNode.ShapeK f (List.ofFn f₁)[i] (List.ofFn g₁)[i] := by
  intro i h h'
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact h₁ ⟨i, by simpa using h⟩

theorem DNode.ShapeK.ofFn_append {f : Pos → Pos} {n₁ n₂ : ℕ} {f₁ : Fin n₁ → DNode DD FD}
    {g₁ : Fin n₁ → DNode DD FD} {f₂ : Fin n₂ → DNode DD FD} {g₂ : Fin n₂ → DNode DD FD}
    (h₁ : ∀ j, DNode.ShapeK f (f₁ j) (g₁ j)) (h₂ : ∀ t, DNode.ShapeK f (f₂ t) (g₂ t)) :
    ∀ i (h : i < (List.ofFn f₁ ++ List.ofFn f₂).length) (h' : i < (List.ofFn g₁ ++ List.ofFn g₂).length),
      DNode.ShapeK f (List.ofFn f₁ ++ List.ofFn f₂)[i] (List.ofFn g₁ ++ List.ofFn g₂)[i] := by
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

theorem DNode.ShapeK.cast_right {f : Pos → Pos} {n : DNode DD FD} {J J' : Judg} (h : J = J')
    {D : HasType DD FD Θ' J} (hs : DNode.ShapeK f n (DNode.e _ J D)) :
    DNode.ShapeK f n (DNode.e _ J' (HasType.cast h D)) := by
  rw [DNode.e_hcast]; exact hs

theorem DNode.ShapeK.pcast_right {f : Pos → Pos} {n : DNode DD FD} {J J' : PJudg} (h : J = J')
    {D : PatType DD FD Θ' J} (hs : DNode.ShapeK f n (DNode.p _ J D)) :
    DNode.ShapeK f n (DNode.p _ J' (PatType.cast h D)) := by
  rw [DNode.p_pcast]; exact hs

theorem HasType.shapeK_val {f : Pos → Pos} {J : Judg} (D : HasType DD FD Θ J) {J' : Judg}
    (D' : HasType DD FD Θ' J') (hv : J.e.IsVal) (hv' : J'.e.IsVal) :
    DNode.ShapeK f (DNode.e _ J D) (DNode.e _ J' D') := by
  have leafy : ∀ {Θ₀ : Theta} {J₀ : Judg} (D₀ : HasType DD FD Θ₀ J₀), J₀.e.IsVal →
      ((DNode.e _ J₀ D₀).rule = .tVar ∨ (DNode.e _ J₀ D₀).rule = .tLoc) ∧ (DNode.e _ J₀ D₀).children = [] ∧
        (DNode.e _ J₀ D₀).key = none ∧ (DNode.e _ J₀ D₀).annot = none := by
    intro Θ₀ J₀ D₀ h
    cases D₀ <;> simp_all [DNode.rule, DNode.children, DNode.key, DNode.annot, Expr.IsVal]
  obtain ⟨r, c, k, an⟩ := leafy D hv
  obtain ⟨r', c', k', an'⟩ := leafy D' hv'
  exact DNode.ShapeK.leaf (Or.inr ⟨r, r'⟩) (by rw [k, k']; rfl) c c' (by rw [an, an'])

/-- A keyed shape descends to corresponding children. -/
theorem DNode.ShapeK.child {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (h : DNode.ShapeK f n n') {i : ℕ} {c : DNode DD FD} {c' : DNode DD FD}
    (hc : n.children[i]? = some c) (hc' : n'.children[i]? = some c') : DNode.ShapeK f c c' := by
  intro a
  have := h (i :: a)
  simp only [DNode.subAt, hc, hc', Option.bind_some] at this
  exact this

theorem DNode.ShapeK.root {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (h : DNode.ShapeK f n n') : RuleMatch n.rule n'.rule ∧ n'.key = n.key.map f := by
  obtain ⟨m', h₁, h₂, h₃, -⟩ := (h []).1 n rfl
  simp only [DNode.subAt, Option.some.injEq] at h₁
  subst h₁
  exact ⟨h₂, h₃⟩

theorem DNode.ShapeK.root_annot {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (h : DNode.ShapeK f n n') : n'.annot = n.annot := by
  obtain ⟨m', h₁, -, -, h₄⟩ := (h []).1 n rfl
  simp only [DNode.subAt, Option.some.injEq] at h₁
  subst h₁
  exact h₄

theorem DNode.ShapeK.length {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (h : DNode.ShapeK f n n') : n.children.length = n'.children.length := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨m, hm⟩ := (h [n.children.length]).2 n'.children[n.children.length] (by
      simp [DNode.subAt, List.getElem?_eq_getElem hlt])
    simp [DNode.subAt] at hm
  · obtain ⟨m', hm', -⟩ := (h [n'.children.length]).1 n.children[n'.children.length] (by
      simp [DNode.subAt, List.getElem?_eq_getElem hlt])
    simp [DNode.subAt] at hm'

/-! ### Keyed shapes with the same rule at every node

`DNode.ShapeKE f n n'`: a keyed shape in which every node has exactly the
other's rule (no leaf change): the relation for transformations that keep
every rule constructor. -/

def DNode.ShapeKE (f : Pos → Pos) (n : DNode DD FD) (n' : DNode DD FD) : Prop :=
  ∀ a, (∀ m, n.subAt a = some m → ∃ m', n'.subAt a = some m' ∧ m.rule = m'.rule ∧
      m'.key = m.key.map f ∧ m'.annot = m.annot) ∧
    (∀ m', n'.subAt a = some m' → ∃ m, n.subAt a = some m)

theorem DNode.ShapeKE.shapeK {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (h : DNode.ShapeKE f n n') : DNode.ShapeK f n n' := fun a =>
  ⟨fun m hm => let ⟨m', h₁, h₂, h₃⟩ := (h a).1 m hm; ⟨m', h₁, Or.inl h₂, h₃⟩, (h a).2⟩

theorem DNode.ShapeKE.of_children {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (hr : n.rule = n'.rule) (hk : n'.key = n.key.map f)
    (hl : n.children.length = n'.children.length)
    (hc : ∀ i (h : i < n.children.length) (h' : i < n'.children.length),
      DNode.ShapeKE f n.children[i] n'.children[i])
    (ha : n'.annot = n.annot := by first | rfl | simp [DNode.annot]) : DNode.ShapeKE f n n' := by
  intro a
  cases a with
  | nil =>
    refine ⟨fun m hm => ?_, fun m' _ => ⟨n, rfl⟩⟩
    simp only [DNode.subAt, Option.some.injEq] at hm
    subst hm
    exact ⟨n', rfl, hr, hk, ha⟩
  | cons i a =>
    simp only [DNode.subAt]
    by_cases hi : i < n.children.length
    · have hi' : i < n'.children.length := hl ▸ hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.bind_some, Option.bind_some]
      exact hc i hi hi' a
    · have hi' : ¬ i < n'.children.length := hl ▸ hi
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simp

theorem DNode.ShapeKE.leaf {f : Pos → Pos} {n : DNode DD FD} {n' : DNode DD FD}
    (hr : n.rule = n'.rule) (hk : n'.key = n.key.map f)
    (h₀ : n.children = []) (h₀' : n'.children = [])
    (ha : n'.annot = n.annot := by first | rfl | simp [DNode.annot]) : DNode.ShapeKE f n n' :=
  DNode.ShapeKE.of_children hr hk (by rw [h₀, h₀']) (fun i h => by simp [h₀] at h) ha

theorem DNode.ShapeKE.ofFn {f : Pos → Pos} {n₁ : ℕ} {f₁ : Fin n₁ → DNode DD FD}
    {g₁ : Fin n₁ → DNode DD FD} (h₁ : ∀ j, DNode.ShapeKE f (f₁ j) (g₁ j)) :
    ∀ i (h : i < (List.ofFn f₁).length) (h' : i < (List.ofFn g₁).length),
      DNode.ShapeKE f (List.ofFn f₁)[i] (List.ofFn g₁)[i] := by
  intro i h h'
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact h₁ ⟨i, by simpa using h⟩

theorem DNode.ShapeKE.ofFn_append {f : Pos → Pos} {n₁ n₂ : ℕ} {f₁ : Fin n₁ → DNode DD FD}
    {g₁ : Fin n₁ → DNode DD FD} {f₂ : Fin n₂ → DNode DD FD} {g₂ : Fin n₂ → DNode DD FD}
    (h₁ : ∀ j, DNode.ShapeKE f (f₁ j) (g₁ j)) (h₂ : ∀ t, DNode.ShapeKE f (f₂ t) (g₂ t)) :
    ∀ i (h : i < (List.ofFn f₁ ++ List.ofFn f₂).length) (h' : i < (List.ofFn g₁ ++ List.ofFn g₂).length),
      DNode.ShapeKE f (List.ofFn f₁ ++ List.ofFn f₂)[i] (List.ofFn g₁ ++ List.ofFn g₂)[i] := by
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

theorem DNode.ShapeKE.cast_right {f : Pos → Pos} {n : DNode DD FD} {J J' : Judg} (h : J = J')
    {D : HasType DD FD Θ' J} (hs : DNode.ShapeKE f n (DNode.e _ J D)) :
    DNode.ShapeKE f n (DNode.e _ J' (HasType.cast h D)) := by
  rw [DNode.e_hcast]; exact hs

theorem DNode.ShapeKE.pcast_right {f : Pos → Pos} {n : DNode DD FD} {J J' : PJudg} (h : J = J')
    {D : PatType DD FD Θ' J} (hs : DNode.ShapeKE f n (DNode.p _ J D)) :
    DNode.ShapeKE f n (DNode.p _ J' (PatType.cast h D)) := by
  rw [DNode.p_pcast]; exact hs

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-! ### The region typing environments of corresponding nodes

A premise's `Θ` is its conclusion's, except below T-LetRegion, where it is the
conclusion's extended by the node's key region at the node's annotation. So the
premises' `Θ` is read off the node's `Θ`, key and annotation, and a keyed shape
under `id` between derivations with one root `Θ` has one `Θ` at every pair of
corresponding nodes (region-allocation extension). -/

theorem DNode.rule_of_annot {m : DNode DD FD} {τ : Ty} (h : m.annot = some τ) : m.rule = .tRegion := by
  rcases m with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · cases D <;> first | rfl | simp [DNode.annot] at h
  · cases D; simp [DNode.annot] at h

/-- The region typing environment a node reads its premises at. -/
def DNode.childTheta (n : DNode DD FD) : Theta :=
  match n.annot, n.key with
  | some τ, some k => Function.update n.theta k.region (some τ)
  | _, _ => n.theta

theorem DNode.child_theta_eq {n c : DNode DD FD} (h : c ∈ n.children) : c.theta = n.childTheta := by
  rcases n with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · by_cases hr : (DNode.e Θ J D).rule = .tRegion
    · cases D <;> simp only [DNode.rule, reduceCtorEq] at hr
      simp only [DNode.children, List.mem_singleton] at h
      subst h; rfl
    · rw [DNode.child_theta_of_ne h hr]
      cases D <;> first | (simp [DNode.rule] at hr; done) | simp [DNode.childTheta, DNode.annot, DNode.theta]
  · cases D
    simp only [DNode.children, List.mem_singleton] at h
    subst h; rfl

/-- A relation between region typing environments that holds at the roots of a
keyed shape and passes from corresponding nodes to their premises holds at every
pair of corresponding nodes. -/
theorem DNode.ShapeK.theta_rel {f : Pos → Pos} (P : Theta → Theta → Prop) {n n' : DNode DD FD}
    (h : DNode.ShapeK f n n') (h₀ : P n.theta n'.theta)
    (hstep : ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → P m.theta m'.theta →
      P m.childTheta m'.childTheta) :
    ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → P m.theta m'.theta := by
  intro a
  induction a generalizing n n' with
  | nil =>
    intro m m' hm hm'
    simp only [DNode.subAt, Option.some.injEq] at hm hm'
    subst hm hm'; exact h₀
  | cons i a ih =>
    intro m m' hm hm'
    simp only [DNode.subAt] at hm hm'
    cases hc : n.children[i]? with
    | none => simp [hc] at hm
    | some c =>
      cases hc' : n'.children[i]? with
      | none => simp [hc'] at hm'
      | some c' =>
        rw [hc, Option.bind_some] at hm
        rw [hc', Option.bind_some] at hm'
        refine ih (h.child hc hc') ?_ (fun b k k' hk hk' => hstep (i :: b) k k'
          (by simp [DNode.subAt, hc, hk]) (by simp [DNode.subAt, hc', hk'])) m m' hm hm'
        rw [DNode.child_theta_eq (List.mem_of_getElem? hc), DNode.child_theta_eq (List.mem_of_getElem? hc')]
        exact hstep [] n n' rfl rfl h₀

/-- Under a keyed shape by `id`, corresponding nodes of derivations with one root
`Θ` have one `Θ`. -/
theorem DNode.ShapeK.theta_id {n n' : DNode DD FD} (h : DNode.ShapeK id n n')
    (h₀ : n'.theta = n.theta) :
    ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → m'.theta = m.theta := by
  intro a
  induction a generalizing n n' with
  | nil =>
    intro m m' hm hm'
    simp only [DNode.subAt, Option.some.injEq] at hm hm'
    subst hm hm'; exact h₀
  | cons i a ih =>
    intro m m' hm hm'
    simp only [DNode.subAt] at hm hm'
    cases hc : n.children[i]? with
    | none => simp [hc] at hm
    | some c =>
      cases hc' : n'.children[i]? with
      | none => simp [hc'] at hm'
      | some c' =>
        rw [hc, Option.bind_some] at hm
        rw [hc', Option.bind_some] at hm'
        refine ih (h.child hc hc') ?_ m m' hm hm'
        rw [DNode.child_theta_eq (List.mem_of_getElem? hc),
          DNode.child_theta_eq (List.mem_of_getElem? hc')]
        have hk := h.root.2
        have ha := h.root_annot
        simp only [Option.map_id, id] at hk
        simp only [DNode.childTheta, hk, ha, h₀]

end SoCal
