/-
The consumable-value flow order: lem:uenv-flow-facts.
-/
import SoCal.Results.Traces
import Mathlib.Data.List.Lex
import Mathlib.Order.Zorn

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The depth-first rank

The proof's own numbering: `In(J)` before `J`'s premises, `Out(J)` after
them, premises in index order. It is the lexicographic order on the key below:
the address, each index lifted, then `⊥` for `In` and `⊤` for `Out`. -/

abbrev Mark := WithBot (WithTop ℕ)

def Boundary.key (b : Boundary) : List Mark :=
  b.1.map (fun i => ((i : WithTop ℕ) : Mark)) ++ [if b.2 then ((⊤ : WithTop ℕ) : Mark) else ⊥]

theorem key_lt_of_prefix (a : List ℕ) (x y : Mark) (l₁ l₂ : List Mark) (h : x < y) :
    a.map (fun i => ((i : WithTop ℕ) : Mark)) ++ x :: l₁ <
      a.map (fun i => ((i : WithTop ℕ) : Mark)) ++ y :: l₂ := by
  induction a with
  | nil => exact List.Lex.rel h
  | cons i a ih => exact List.Lex.cons ih

theorem Mark.bot_lt_nat (i : ℕ) : (⊥ : Mark) < ((i : WithTop ℕ) : Mark) := WithBot.bot_lt_coe _
theorem Mark.nat_lt_top (i : ℕ) : ((i : WithTop ℕ) : Mark) < ((⊤ : WithTop ℕ) : Mark) :=
  WithBot.coe_lt_coe.2 (WithTop.coe_lt_top i)
theorem Mark.bot_lt_top : (⊥ : Mark) < ((⊤ : WithTop ℕ) : Mark) := WithBot.bot_lt_coe _
theorem Mark.nat_lt_nat {i j : ℕ} (h : i < j) : ((i : WithTop ℕ) : Mark) < ((j : WithTop ℕ) : Mark) :=
  WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 h)

/-- Every generator of `◁` strictly raises the depth-first rank. -/
theorem FlowEdge.key_lt {E : DNode DD FD} {b₁ b₂ : Boundary} (h : FlowEdge E b₁ b₂) :
    b₁.key < b₂.key := by
  obtain ⟨a, n, -, h⟩ := h
  rcases h with ⟨-, -, rfl, rfl⟩ | ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨-, i, hi, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · -- In(a) ◁ Out(a)
    simpa [Boundary.key] using key_lt_of_prefix a _ _ [] [] Mark.bot_lt_top
  · -- In(a) ◁ In(a.0)
    simpa [Boundary.key] using key_lt_of_prefix a _ _ [] [⊥] (Mark.bot_lt_nat 0)
  · -- Out(a.0) ◁ Out(a)
    simpa [Boundary.key] using key_lt_of_prefix a _ _ [(⊤ : WithTop ℕ)] [] (Mark.nat_lt_top 0)
  · simpa [Boundary.key] using key_lt_of_prefix a _ _ [] [⊥] (Mark.bot_lt_nat 0)
  · -- Out(a.0) ◁ In(a.1)
    simpa [Boundary.key] using key_lt_of_prefix a _ _ [(⊤ : WithTop ℕ)] [⊥]
      (Mark.nat_lt_nat Nat.zero_lt_one)
  · simpa [Boundary.key] using key_lt_of_prefix a _ _ [(⊤ : WithTop ℕ)] [] (Mark.nat_lt_top 1)
  · simpa [Boundary.key] using key_lt_of_prefix a _ _ [] [⊥] (Mark.bot_lt_nat i)
  · simpa [Boundary.key] using key_lt_of_prefix a _ _ [(⊤ : WithTop ℕ)] [] (Mark.nat_lt_top i)

theorem FlowLe.key_le {E : DNode DD FD} {b₁ b₂ : Boundary} (h : FlowLe E b₁ b₂) :
    b₁.key ≤ b₂.key := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (he.key_lt).le

theorem FlowLt.key_lt {E : DNode DD FD} {b₁ b₂ : Boundary}
    (h : Relation.TransGen (FlowEdge E) b₁ b₂) : b₁.key < b₂.key := by
  induction h with
  | single he => exact he.key_lt
  | tail _ he ih => exact ih.trans he.key_lt

/-- lem:uenv-flow-facts (1): `◁` is acyclic. -/
theorem flow_acyclic (E : DNode DD FD) (b : Boundary) : ¬ Relation.TransGen (FlowEdge E) b b :=
  fun h => lt_irrefl _ (FlowLt.key_lt h)

theorem FlowLe.antisymm {E : DNode DD FD} {b₁ b₂ : Boundary} (h₁ : FlowLe E b₁ b₂)
    (h₂ : FlowLe E b₂ b₁) : b₁ = b₂ := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h₁ with h | h
  · exact h.symm
  · exact absurd (lt_of_lt_of_le (FlowLt.key_lt h) (FlowLe.key_le h₂)) (lt_irrefl _)

/-! ### Addresses -/

theorem DNode.subAt_append (root : DNode DD FD) :
    ∀ (a : List ℕ) (i : ℕ) (n : DNode DD FD), root.subAt a = some n →
      root.subAt (a ++ [i]) = n.children[i]? := by
  intro a
  induction a generalizing root with
  | nil =>
    intro i n h
    simp only [DNode.subAt, Option.some.injEq] at h
    subst h
    simp only [List.nil_append, DNode.subAt]
    cases root.children[i]? <;> rfl
  | cons j a ih =>
    intro i n h
    simp only [DNode.subAt] at h ⊢
    rw [List.cons_append]
    cases hc : root.children[j]? with
    | none => simp [hc] at h
    | some c =>
      simp only [DNode.subAt, hc, Option.bind_some] at h ⊢
      exact ih c i n h

/-- A path from inside a set to outside takes an edge that leaves it. -/
theorem exit_edge {α : Type} {r : α → α → Prop} {P : α → Prop} {x y : α}
    (h : Relation.ReflTransGen r x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, r u v ∧ P u ∧ ¬ P v ∧ Relation.ReflTransGen r x u ∧ Relation.ReflTransGen r v y := by
  induction h with
  | refl => exact absurd hx hy
  | tail hxz hzy ih =>
    rename_i z w
    by_cases hz : P z
    · exact ⟨z, w, hzy, hz, hy, hxz, .refl⟩
    · obtain ⟨u, v, huv, hu, hv, hxu, hvz⟩ := ih hz
      exact ⟨u, v, huv, hu, hv, hxu, hvz.tail hzy⟩

/-- The boundaries at or below an address. -/
def InSubtree (p : List ℕ) (b : Boundary) : Prop := ∃ r, b.1 = p ++ r

theorem InSubtree.child {p x : List ℕ} {s s' : Bool} (k : ℕ) (h : InSubtree p (x, s)) :
    InSubtree p (x ++ [k], s') := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r ++ [k], by simp only at hr ⊢; rw [hr, List.append_assoc]⟩

/-- If `x.k` lies at or below `p` and `x` does not, then `x.k = p`. -/
theorem InSubtree.eq_of_parent_not {p x : List ℕ} {k : ℕ} {s s' : Bool}
    (h : InSubtree p (x ++ [k], s)) (hn : ¬ InSubtree p (x, s')) : x ++ [k] = p := by
  obtain ⟨r, hr⟩ := h
  simp only at hr
  rcases List.eq_nil_or_concat r with rfl | ⟨r', k', rfl⟩
  · simpa using hr
  · rw [List.concat_eq_append, ← List.append_assoc] at hr
    obtain ⟨rfl, -⟩ := List.append_inj' hr rfl
    exact absurd ⟨r', rfl⟩ hn

theorem DNode.subAt_functional {E : DNode DD FD} {a : List ℕ} {n n' : DNode DD FD}
    (h : E.subAt a = some n) (h' : E.subAt a = some n') : n = n' := by
  rw [h] at h'; exact Option.some.inj h'

/-- Below a T-Case node at `a`, the one edge leaving a clause's subtree is
`Out(a.i) ◁ Out(a)`, and the one entering it is `In(a) ◁ In(a.i)`. -/
theorem FlowEdge.cross {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hcase : n.rule = .tCase) {i : ℕ} {u v : Boundary} (he : FlowEdge E u v) :
    (InSubtree (a ++ [i]) u → ¬ InSubtree (a ++ [i]) v → u = (a ++ [i], true) ∧ v = (a, true)) ∧
    (¬ InSubtree (a ++ [i]) u → InSubtree (a ++ [i]) v → u = (a, false) ∧ v = (a ++ [i], false)) := by
  obtain ⟨a', n', hn', h⟩ := he
  -- the node at `a'`, where it is `a` itself, is the T-Case node
  have hat : a' = a → n'.rule = .tCase := fun e => by subst e; rw [DNode.subAt_functional hn' hn]; exact hcase
  rcases h with ⟨hr, -, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  -- one address: never crosses
  · exact ⟨fun h1 h2 => absurd h1 (by simpa [InSubtree] using h2),
      fun h1 h2 => absurd h2 (by simpa [InSubtree] using h1)⟩
  -- parent to child: never leaves; enters only at `a' = a`, a T-Case, not this rule
  · refine ⟨fun h1 h2 => absurd (h1.child 0) h2, fun h1 h2 => ?_⟩
    have e := h2.eq_of_parent_not h1
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    rw [hat rfl] at hr; simp at hr
  -- child to parent: leaves only at `a' = a`, not this rule
  · refine ⟨fun h1 h2 => ?_, fun h1 h2 => absurd (h2.child 0) h1⟩
    have e := h1.eq_of_parent_not h2
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    rw [hat rfl] at hr; simp at hr
  -- T-Let: parent to first premise
  · refine ⟨fun h1 h2 => absurd (h1.child 0) h2, fun h1 h2 => ?_⟩
    have e := h2.eq_of_parent_not h1
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    rw [hat rfl] at hr; simp at hr
  -- T-Let: first premise's output to the second's input (siblings)
  · refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · by_cases hp : InSubtree (a ++ [i]) (a', true)
      · exact absurd (hp.child 1) h2
      · have e := h1.eq_of_parent_not hp
        obtain ⟨rfl, -⟩ := List.append_inj' e rfl
        rw [hat rfl] at hr; simp at hr
    · by_cases hp : InSubtree (a ++ [i]) (a', true)
      · exact absurd (hp.child 0) h1
      · have e := h2.eq_of_parent_not hp
        obtain ⟨rfl, -⟩ := List.append_inj' e rfl
        rw [hat rfl] at hr; simp at hr
  -- T-Let: second premise to parent
  · refine ⟨fun h1 h2 => ?_, fun h1 h2 => absurd (h2.child 1) h1⟩
    have e := h1.eq_of_parent_not h2
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    rw [hat rfl] at hr; simp at hr
  -- T-Case: parent to a clause
  · refine ⟨fun h1 h2 => absurd (h1.child k) h2, fun h1 h2 => ?_⟩
    have e := h2.eq_of_parent_not h1
    obtain ⟨rfl, hki⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at hki
    subst hki
    exact ⟨rfl, rfl⟩
  -- T-Case: a clause to parent
  · refine ⟨fun h1 h2 => ?_, fun h1 h2 => absurd (h2.child k) h1⟩
    have e := h1.eq_of_parent_not h2
    obtain ⟨rfl, hki⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at hki
    subst hki
    exact ⟨rfl, rfl⟩

/-- lem:uenv-flow-facts (2): at one T-Case node, no boundary of one clause is
comparable with a boundary of another. -/
theorem flow_siblings_incomparable (E : DNode DD FD) {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) (hcase : n.rule = .tCase) {i κ : ℕ} (hne : i ≠ κ)
    {b₁ b₂ : Boundary} (h₁ : InSubtree (a ++ [i]) b₁) (h₂ : InSubtree (a ++ [κ]) b₂) :
    ¬ FlowLe E b₁ b₂ := by
  intro hle
  have hdisj : ¬ InSubtree (a ++ [i]) b₂ := by
    rintro ⟨r, hr⟩
    obtain ⟨r', hr'⟩ := h₂
    rw [hr'] at hr
    simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
      List.cons.injEq] at hr
    exact hne hr.1.symm
  -- leave clause `i`: through `Out(a.i) ◁ Out(a)`
  obtain ⟨u, v, huv, hu, hv, -, hvb⟩ := exit_edge hle h₁ hdisj
  obtain ⟨-, rfl⟩ := (FlowEdge.cross hn hcase huv).1 hu hv
  -- enter clause `κ`: through `In(a) ◁ In(a.κ)`
  have hout : ¬ InSubtree (a ++ [κ]) (a, true) := by
    rintro ⟨r, hr⟩; have := congrArg List.length hr; simp at this
  obtain ⟨u', v', huv', hu', hv', hvu', -⟩ :=
    exit_edge (P := fun b => ¬ InSubtree (a ++ [κ]) b) hvb hout (by simpa using h₂)
  obtain ⟨rfl, -⟩ := (FlowEdge.cross hn hcase huv').2 hu' (by simpa using hv')
  -- so `Out(a) ⪯ In(a)`, against the rank
  have := FlowLe.key_le hvu'
  have hlt : Boundary.key (a, false) < Boundary.key (a, true) := by
    simpa [Boundary.key] using key_lt_of_prefix a _ _ [] [] Mark.bot_lt_top
  exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)

/-! ### Item 3: sandwiching -/

/-- A value derivation concludes by T-Var or T-Concrete-Loc. -/
theorem HasType.rule_of_val {J : Judg} (D : HasType DD FD Θ J) (h : J.e.IsVal) :
    (DNode.e _ J D).rule = .tVar ∨ (DNode.e _ J D).rule = .tLoc := by
  cases D <;> simp_all [DNode.rule, Expr.IsVal]

/-- A value derivation has no premise. -/
theorem HasType.children_of_val {J : Judg} (D : HasType DD FD Θ J) (h : J.e.IsVal) :
    (DNode.e _ J D).children = [] := by
  cases D <;> simp_all [DNode.children, Expr.IsVal]

/-- A node at a value-premise address has no premise. -/
theorem DNode.children_of_valuePremise {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) (hv : E.IsValuePremiseAt a) : n.children = [] := by
  obtain ⟨a₀, i, rfl, n₀, hn₀, hr⟩ := hv
  rw [E.subAt_append a₀ i n₀ hn₀] at hn
  have hmem : n ∈ n₀.children := List.mem_of_getElem? hn
  cases n₀ with
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hr
    · -- T-Case, its scrutinee (index 0)
      rename_i Γ Sg C A N U A' N' U' v τs'' ls pats t hd hc Dv Dpat
      obtain ⟨-, rfl⟩ := hr
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact Dv.children_of_val trivial
    · -- T-DataConstructor, a field value
      rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dfac Dself
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hmem
      rcases hmem with ⟨j, rfl⟩ | ⟨t, rfl⟩
      · exact (Dfac j).children_of_val trivial
      · exact (Dself t).children_of_val trivial
    · -- T-App, an argument
      rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dargs
      simp only [DNode.children, List.mem_ofFn] at hmem
      obtain ⟨i, rfl⟩ := hmem
      exact (Dargs i).children_of_val trivial
  | p Θ J D => cases D; simp [DNode.rule] at hr

/-- A child address of a non-value parent is a value premise only as the
document places them. -/
theorem not_valuePremise_child {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) {k : ℕ}
    (hr : n.rule ≠ .tData ∧ n.rule ≠ .tApp ∧ (n.rule = .tCase → k ≠ 0)) :
    ¬ E.IsValuePremiseAt (a ++ [k]) := by
  rintro ⟨a₀, i, he, n₀, hn₀, hr₀⟩
  obtain ⟨rfl, hki⟩ := List.append_inj' he rfl
  simp only [List.cons.injEq, and_true] at hki
  subst hki
  obtain rfl := DNode.subAt_functional hn hn₀
  rcases hr₀ with h | h | ⟨h, rfl⟩
  · exact hr.1 h
  · exact hr.2.1 h
  · exact hr.2.2 h rfl

theorem not_valuePremise_root (E : DNode DD FD) : ¬ E.IsValuePremiseAt [] := by
  rintro ⟨a₀, i, h, -⟩; simp at h

/-- Fact A: at every non-value node of a clause-complete subderivation,
`In ⪯ Out`. -/
theorem flow_in_le_out (E : DNode DD FD) :
    ∀ (n : DNode DD FD) (a : List ℕ), E.subAt a = some n → ¬ E.IsValuePremiseAt a → n.CC →
      FlowLe E (a, false) (a, true) := by
  intro n
  -- recursion on the node's own derivation
  suffices hJ : (∀ (Θ : Theta) (J : Judg) (D : HasType DD FD Θ J) (a : List ℕ), E.subAt a = some (.e _ J D) →
      ¬ E.IsValuePremiseAt a → D.ClauseComplete → FlowLe E (a, false) (a, true)) ∧
    (∀ (Θ : Theta) (J : PJudg) (D : PatType DD FD Θ J) (a : List ℕ), E.subAt a = some (.p _ J D) →
      ¬ E.IsValuePremiseAt a → D.ClauseComplete → FlowLe E (a, false) (a, true)) by
    cases n with
    | e Θ J D => exact hJ.1 Θ J D
    | p Θ J D => exact hJ.2 Θ J D
  -- a single-continuation step: `In(a) ◁ In(a.0) ⪯ Out(a.0) ◁ Out(a)`
  have single : ∀ (a : List ℕ) (n : DNode DD FD), E.subAt a = some n →
      n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter, .tPat] →
      FlowLe E (a ++ [0], false) (a ++ [0], true) → FlowLe E (a, false) (a, true) := by
    intro a n hn hr hc
    have e₁ : FlowEdge E (a, false) (a ++ [0], false) :=
      ⟨a, n, hn, Or.inr (Or.inl ⟨hr, Or.inl ⟨rfl, rfl⟩⟩)⟩
    have e₂ : FlowEdge E (a ++ [0], true) (a, true) :=
      ⟨a, n, hn, Or.inr (Or.inl ⟨hr, Or.inr ⟨rfl, rfl⟩⟩)⟩
    exact ((Relation.ReflTransGen.single e₁).trans hc).tail e₂
  have part1 : ∀ (Θ : Theta) (J : Judg) (D : HasType DD FD Θ J) (a : List ℕ), E.subAt a = some (.e _ J D) →
      ¬ E.IsValuePremiseAt a → D.ClauseComplete → FlowLe E (a, false) (a, true) := by
    intro Θ J D
    refine HasType.rec
        (motive_1 := fun Θ J D => ∀ (a : List ℕ), E.subAt a = some (.e _ J D) →
          ¬ E.IsValuePremiseAt a → D.ClauseComplete → FlowLe E (a, false) (a, true))
        (motive_2 := fun Θ J D => ∀ (a : List ℕ), E.subAt a = some (.p _ J D) →
          ¬ E.IsValuePremiseAt a → D.ClauseComplete → FlowLe E (a, false) (a, true))
        ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
    case tVar =>
      intros; rename_i a ha hnv _
      exact .single ⟨a, _, ha, Or.inl ⟨by simp [DNode.rule], hnv, rfl, rfl⟩⟩
    case tLoc =>
      intros; rename_i a ha hnv _
      exact .single ⟨a, _, ha, Or.inl ⟨by simp [DNode.rule], hnv, rfl, rfl⟩⟩
    case tData =>
      intros; rename_i a ha hnv _
      exact .single ⟨a, _, ha, Or.inl ⟨by simp [DNode.rule], hnv, rfl, rfl⟩⟩
    case tApp =>
      intros; rename_i a ha hnv _
      exact .single ⟨a, _, ha, Or.inl ⟨by simp [DNode.rule], hnv, rfl, rfl⟩⟩
    case tLet =>
      intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ a ha hnv hcc
      have h₀ := E.subAt_append a 0 _ ha
      have h₁ := E.subAt_append a 1 _ ha
      simp only [DNode.children, List.getElem?_cons_zero, List.getElem?_cons_succ] at h₀ h₁
      have hr : (DNode.e _ _ (HasType.tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂)).rule
          = .tLet := rfl
      have nv : ∀ k, ¬ E.IsValuePremiseAt (a ++ [k]) := fun k =>
        not_valuePremise_child ha (by simp [hr])
      have c₀ := ih₁ _ h₀ (nv 0) hcc.1
      have c₁ := ih₂ _ h₁ (nv 1) hcc.2
      have e₁ : FlowEdge E (a, false) (a ++ [0], false) :=
        ⟨a, _, ha, Or.inr (Or.inr (Or.inl ⟨hr, Or.inl ⟨rfl, rfl⟩⟩))⟩
      have e₂ : FlowEdge E (a ++ [0], true) (a ++ [1], false) :=
        ⟨a, _, ha, Or.inr (Or.inr (Or.inl ⟨hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩
      have e₃ : FlowEdge E (a ++ [1], true) (a, true) :=
        ⟨a, _, ha, Or.inr (Or.inr (Or.inl ⟨hr, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))⟩
      exact (((((Relation.ReflTransGen.single e₁).trans c₀).tail e₂).trans c₁).tail e₃)
    case tCase =>
      intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp a ha hnv hcc
      obtain ⟨hne, -, hcl⟩ := hcc
      have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
      have h₁ := E.subAt_append a 1 _ ha
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at h₁
      have hr : (DNode.e _ _ (HasType.tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat)).rule
          = .tCase := rfl
      have hlen : 1 < (DNode.e _ _ (HasType.tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc
          Dpat)).children.length := by simp [DNode.children]; omega
      have c₁ := ihp ⟨0, h0⟩ (a ++ [1]) (by simpa [h0] using h₁)
        (not_valuePremise_child ha (by simp [hr])) (hcl ⟨0, h0⟩)
      have e₁ : FlowEdge E (a, false) (a ++ [1], false) :=
        ⟨a, _, ha, Or.inr (Or.inr (Or.inr ⟨hr, 1, le_rfl, hlen, Or.inl ⟨rfl, rfl⟩⟩))⟩
      have e₂ : FlowEdge E (a ++ [1], true) (a, true) :=
        ⟨a, _, ha, Or.inr (Or.inr (Or.inr ⟨hr, 1, le_rfl, hlen, Or.inr ⟨rfl, rfl⟩⟩))⟩
      exact ((Relation.ReflTransGen.single e₁).trans c₁).tail e₂
    case tStart =>
      intros; rename_i D ih a ha hnv hcc
      have h₀ := E.subAt_append a 0 _ ha
      simp only [DNode.children, List.getElem?_cons_zero] at h₀
      exact single a _ ha (by simp [DNode.rule])
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])) hcc)
    case tAdvTags =>
      intros; rename_i D ih a ha hnv hcc
      have h₀ := E.subAt_append a 0 _ ha
      simp only [DNode.children, List.getElem?_cons_zero] at h₀
      exact single a _ ha (by simp [DNode.rule])
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])) hcc)
    case tAdvField =>
      intros; rename_i D ih a ha hnv hcc
      have h₀ := E.subAt_append a 0 _ ha
      simp only [DNode.children, List.getElem?_cons_zero] at h₀
      exact single a _ ha (by simp [DNode.rule])
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])) hcc)
    case tAfter =>
      intros; rename_i D ih a ha hnv hcc
      have h₀ := E.subAt_append a 0 _ ha
      simp only [DNode.children, List.getElem?_cons_zero] at h₀
      exact single a _ ha (by simp [DNode.rule])
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])) hcc)
    case tRegion =>
      intros; rename_i D _ ih a ha hnv hcc
      have h₀ := E.subAt_append a 0 _ ha
      simp only [DNode.children, List.getElem?_cons_zero] at h₀
      exact single a _ ha (by simp [DNode.rule])
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])) hcc)
    case tPat =>
      intros; rename_i D ih a ha hnv hcc
      have h₀ := E.subAt_append a 0 _ ha
      simp only [DNode.children, List.getElem?_cons_zero] at h₀
      exact single a _ ha (by simp [DNode.rule])
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])) hcc)
  refine ⟨part1, fun Θ J D => ?_⟩
  intro a ha hnv hcc
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    have h₀ := E.subAt_append a 0 _ ha
    simp only [DNode.children, List.getElem?_cons_zero] at h₀
    exact single a _ ha (by simp [DNode.rule])
      (part1 _ _ D (a ++ [0]) h₀ (not_valuePremise_child ha (by simp [DNode.rule])) hcc)

theorem DNode.subAt_append_inv (root : DNode DD FD) (a : List ℕ) (k : ℕ) (n : DNode DD FD)
    (h : root.subAt (a ++ [k]) = some n) : ∃ n', root.subAt a = some n' ∧ n'.children[k]? = some n := by
  induction a generalizing root with
  | nil =>
    refine ⟨root, rfl, ?_⟩
    simp only [List.nil_append, DNode.subAt] at h
    cases hc : root.children[k]? with
    | none => simp [hc] at h
    | some c => simp only [hc, Option.bind_some] at h; rw [← h]
  | cons j a ih =>
    simp only [List.cons_append, DNode.subAt] at h ⊢
    cases hc : root.children[j]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h ⊢
      exact ih c h

/-- Fact B: a parent's `In` precedes a non-value child's `In`, and the child's
`Out` precedes the parent's `Out` (the parent clause-complete). -/
theorem flow_parent_child (E : DNode DD FD) {a : List ℕ} {n c : DNode DD FD} {k : ℕ}
    (hn : E.subAt a = some n) (hc : n.children[k]? = some c) (hnv : ¬ E.IsValuePremiseAt (a ++ [k]))
    (hcc : n.CC) :
    FlowLe E (a, false) (a ++ [k], false) ∧ FlowLe E (a ++ [k], true) (a, true) := by
  have hck : E.subAt (a ++ [k]) = some c := (E.subAt_append a k n hn).trans hc
  have hlen : k < n.children.length := (List.getElem?_eq_some_iff.1 hc).1
  have vp : ∀ r : Rule, n.rule = r → r = .tData ∨ r = .tApp ∨ (r = .tCase ∧ k = 0) →
      E.IsValuePremiseAt (a ++ [k]) := fun r hr h' => ⟨a, k, rfl, n, hn, by rw [hr]; exact h'⟩
  -- the single-continuation edges
  have single : n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter, .tPat] → k = 0 →
      FlowLe E (a, false) (a ++ [k], false) ∧ FlowLe E (a ++ [k], true) (a, true) := by
    rintro hr rfl
    exact ⟨.single ⟨a, n, hn, Or.inr (Or.inl ⟨hr, Or.inl ⟨rfl, rfl⟩⟩)⟩,
      .single ⟨a, n, hn, Or.inr (Or.inl ⟨hr, Or.inr ⟨rfl, rfl⟩⟩)⟩⟩
  cases n with
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hlen
    | tLoc => simp [DNode.children] at hlen
    | tData => exact absurd (vp _ rfl (Or.inl rfl)) hnv
    | tApp => exact absurd (vp _ rfl (Or.inr (Or.inl rfl))) hnv
    | tStart | tAdvTags | tAdvField | tAfter | tRegion =>
      exact single (by simp [DNode.rule]) (by simp [DNode.children] at hlen; omega)
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      have hr : (DNode.e _ _ (HasType.tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂)).rule
          = .tLet := rfl
      simp only [DNode.children, List.length_cons, List.length_nil] at hlen
      match k, hlen with
      | 0, _ =>
        -- out through the second premise: `Out(a.0) ◁ In(a.1) ⪯ Out(a.1) ◁ Out(a)`
        have h₁ : E.subAt (a ++ [1]) = some (.e _ _ D₂) := by
          rw [E.subAt_append a 1 _ hn]; rfl
        have c₁ := flow_in_le_out E (.e _ _ D₂) (a ++ [1]) h₁
          (not_valuePremise_child hn (by simp [hr])) hcc.2
        refine ⟨.single ⟨a, _, hn, Or.inr (Or.inr (Or.inl ⟨hr, Or.inl ⟨rfl, rfl⟩⟩))⟩, ?_⟩
        exact ((Relation.ReflTransGen.single
          (⟨a, _, hn, Or.inr (Or.inr (Or.inl ⟨hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩ : FlowEdge E _ _)).trans
            c₁).tail ⟨a, _, hn, Or.inr (Or.inr (Or.inl ⟨hr, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))⟩
      | 1, _ =>
        -- through the first premise: `In(a) ◁ In(a.0) ⪯ Out(a.0) ◁ In(a.1)`
        have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D₁) := by
          rw [E.subAt_append a 0 _ hn]; rfl
        have c₀ := flow_in_le_out E (.e _ _ D₁) (a ++ [0]) h₀
          (not_valuePremise_child hn (by simp [hr])) hcc.1
        refine ⟨?_, .single ⟨a, _, hn, Or.inr (Or.inr (Or.inl ⟨hr, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))⟩⟩
        exact ((Relation.ReflTransGen.single
          (⟨a, _, hn, Or.inr (Or.inr (Or.inl ⟨hr, Or.inl ⟨rfl, rfl⟩⟩))⟩ : FlowEdge E _ _)).trans
            c₀).tail ⟨a, _, hn, Or.inr (Or.inr (Or.inl ⟨hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat =>
      have hr : (DNode.e _ _ (HasType.tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat)).rule
          = .tCase := rfl
      have hk : k ≠ 0 := fun h => hnv (vp _ hr (Or.inr (Or.inr ⟨rfl, h⟩)))
      exact ⟨.single ⟨a, _, hn, Or.inr (Or.inr (Or.inr ⟨hr, k, by omega, hlen, Or.inl ⟨rfl, rfl⟩⟩))⟩,
        .single ⟨a, _, hn, Or.inr (Or.inr (Or.inr ⟨hr, k, by omega, hlen, Or.inr ⟨rfl, rfl⟩⟩))⟩⟩
  | p Θ J D =>
    cases D
    exact single (by simp [DNode.rule]) (by simp [DNode.children] at hlen; omega)

/-- lem:uenv-flow-facts (3): in a clause-complete derivation,
`In(E) ⪯ b ⪯ Out(E)` for every boundary `b`. -/
theorem flow_sandwich (E : DNode DD FD) (hcc : E.CC) :
    ∀ b ∈ Boundaries E, FlowLe E ([], false) b ∧ FlowLe E b ([], true) := by
  -- at every non-value node on the way down: `In(root) ⪯ In(a)` and `Out(a) ⪯ Out(root)`
  have down : ∀ (a : List ℕ) (n : DNode DD FD), E.subAt a = some n → ¬ E.IsValuePremiseAt a →
      FlowLe E ([], false) (a, false) ∧ FlowLe E (a, true) ([], true) := by
    intro a
    induction a using List.reverseRecOn with
    | nil => intros; exact ⟨.refl, .refl⟩
    | append_singleton a k ih =>
      intro n hn hnv
      obtain ⟨n', hn', hc⟩ := E.subAt_append_inv a k n hn
      have hnv' : ¬ E.IsValuePremiseAt a := fun h => by
        have := DNode.children_of_valuePremise hn' h
        rw [this] at hc; simp at hc
      obtain ⟨i₁, o₁⟩ := ih n' hn' hnv'
      obtain ⟨i₂, o₂⟩ := flow_parent_child E hn' hc hnv ((lem_claim_removal_at E hcc a n' hn').1)
      exact ⟨i₁.trans i₂, o₂.trans o₁⟩
  rintro ⟨a, s⟩ ⟨hdef, hnv⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hdef
  obtain ⟨hi, ho⟩ := down a n hn hnv
  have hio := flow_in_le_out E n a hn hnv ((lem_claim_removal_at E hcc a n hn).1)
  cases s
  · exact ⟨hi, hio.trans ho⟩
  · exact ⟨hi.trans hio, ho⟩

/-! ### Items 4 and 5: branches -/

/-- lem:uenv-flow-facts (5): two boundaries are comparable iff some branch
contains both. -/
theorem flow_comparable_iff_branch (E : DNode DD FD) {b₁ b₂ : Boundary}
    (h₁ : b₁ ∈ Boundaries E) (h₂ : b₂ ∈ Boundaries E) :
    FlowComparable E b₁ b₂ ↔ ∃ β, IsBranch E β ∧ b₁ ∈ β ∧ b₂ ∈ β := by
  constructor
  · intro hc
    let S : Set (Set Boundary) :=
      {B | B ⊆ Boundaries E ∧ (∀ x ∈ B, ∀ y ∈ B, FlowComparable E x y) ∧ b₁ ∈ B ∧ b₂ ∈ B}
    have hself : ∀ x, FlowComparable E x x := fun x => Or.inl .refl
    have hsym : ∀ x y, FlowComparable E x y → FlowComparable E y x := fun x y h => h.symm
    have hx : ({b₁, b₂} : Set Boundary) ∈ S := by
      refine ⟨by rintro x (rfl | rfl) <;> assumption, ?_, by simp, by simp⟩
      rintro x (rfl | rfl) y (rfl | rfl)
      · exact hself _
      · exact hc
      · exact hsym _ _ hc
      · exact hself _
    obtain ⟨m, -, hm⟩ := zorn_subset_nonempty S (by
      intro c hcS hch hne
      refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro x ⟨B, hB, hxB⟩; exact (hcS hB).1 hxB
      · rintro x ⟨B, hB, hxB⟩ y ⟨B', hB', hyB'⟩
        by_cases he : B = B'
        · subst he; exact (hcS hB).2.1 x hxB y hyB'
        · rcases hch hB hB' he with h | h
          · exact (hcS hB').2.1 x (h hxB) y hyB'
          · exact (hcS hB).2.1 x hxB y (h hyB')
      · obtain ⟨B, hB⟩ := hne; exact ⟨B, hB, (hcS hB).2.2.1⟩
      · obtain ⟨B, hB⟩ := hne; exact ⟨B, hB, (hcS hB).2.2.2⟩) _ hx
    refine ⟨m, ⟨hm.1.1, hm.1.2.1, fun B' hmB' hB' hch' => ?_⟩, hm.1.2.2.1, hm.1.2.2.2⟩
    exact Set.Subset.antisymm (hm.2 ⟨hB', hch', hmB' hm.1.2.2.1, hmB' hm.1.2.2.2⟩ hmB') hmB'
  · rintro ⟨β, hβ, hb₁, hb₂⟩
    exact hβ.2.1 b₁ hb₁ b₂ hb₂

/-- The edges out of a T-Case node's `In` enter its clauses. -/
theorem FlowEdge.from_case_in {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) (hcase : n.rule = .tCase) {v : Boundary}
    (he : FlowEdge E (a, false) v) : ∃ k, 1 ≤ k ∧ v = (a ++ [k], false) := by
  obtain ⟨a', n', hn', h⟩ := he
  rcases h with ⟨hr, -, h1, rfl⟩ | ⟨hr, (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ |
      ⟨hr, (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ | ⟨hr, k, hk, -, (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩
  all_goals simp only [Prod.mk.injEq, and_true, and_false, Bool.false_eq_true] at h1
  all_goals first
    | exact absurd h1 (by simp)
    | (subst h1; rw [DNode.subAt_functional hn' hn, hcase] at hr; simp at hr; done)
    | skip
  · subst h1
    exact ⟨k, hk, rfl⟩

/-- lem:uenv-flow-facts (4): in a clause-complete derivation, a branch
passing through a T-Case node (containing its `In`) selects exactly one of
its clauses. -/
theorem flow_branch_one_clause (E : DNode DD FD) (hcc : E.CC) {β : Set Boundary}
    (hβ : IsBranch E β) {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hcase : n.rule = .tCase) (hin : (a, false) ∈ β) :
    ∃ i, 1 ≤ i ∧ i < n.children.length ∧ (∃ b ∈ β, InSubtree (a ++ [i]) b) ∧
      ∀ κ, 1 ≤ κ → (∃ b ∈ β, InSubtree (a ++ [κ]) b) → κ = i := by
  have hncc : n.CC := (lem_claim_removal_at E hcc a n hn).1
  -- the first clause exists
  have hlen : 2 ≤ n.children.length := by
    cases n with
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hcase
      rename_i Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat
      have := List.length_pos_of_ne_nil hncc.1
      simp [DNode.children]; omega
    | p Θ J D => cases D; simp [DNode.rule] at hcase
  -- at most one clause (item 2)
  have atmost : ∀ i κ, (∃ b ∈ β, InSubtree (a ++ [i]) b) → (∃ b ∈ β, InSubtree (a ++ [κ]) b) →
      i = κ := by
    rintro i κ ⟨b, hb, hbi⟩ ⟨b', hb', hbκ⟩
    by_contra hne
    rcases hβ.2.1 b hb b' hb' with h | h
    · exact flow_siblings_incomparable E hn hcase hne hbi hbκ h
    · exact flow_siblings_incomparable E hn hcase (Ne.symm hne) hbκ hbi h
  -- at least one
  by_cases hsome : ∃ i, 1 ≤ i ∧ i < n.children.length ∧ ∃ b ∈ β, InSubtree (a ++ [i]) b
  · obtain ⟨i, hi1, hil, hb⟩ := hsome
    exact ⟨i, hi1, hil, hb, fun κ _ hκ => atmost κ i hκ hb⟩
  · exfalso
    -- the first clause's `In` would extend the branch
    obtain ⟨c₁, hc₁⟩ : ∃ c, n.children[1]? = some c :=
      ⟨n.children[1], List.getElem?_eq_getElem (by omega)⟩
    have hsub₁ : E.subAt (a ++ [1]) = some c₁ := (E.subAt_append a 1 n hn).trans hc₁
    have hnv₁ : ¬ E.IsValuePremiseAt (a ++ [1]) := not_valuePremise_child hn (by simp [hcase])
    have hbd : (a ++ [1], false) ∈ Boundaries E := ⟨by simp [hsub₁], hnv₁⟩
    have hnotin : (a ++ [1], false) ∉ β := fun h => hsome ⟨1, le_rfl, by omega, _, h, ⟨[], by simp⟩⟩
    have he₁ : FlowEdge E (a, false) (a ++ [1], false) :=
      ⟨a, n, hn, Or.inr (Or.inr (Or.inr ⟨hcase, 1, le_rfl, by omega, Or.inl ⟨rfl, rfl⟩⟩))⟩
    have hio₁ := flow_in_le_out E c₁ (a ++ [1]) hsub₁ hnv₁
      ((lem_claim_removal_at E hcc _ c₁ hsub₁).1)
    have heo₁ : FlowEdge E (a ++ [1], true) (a, true) :=
      ⟨a, n, hn, Or.inr (Or.inr (Or.inr ⟨hcase, 1, le_rfl, by omega, Or.inr ⟨rfl, rfl⟩⟩))⟩
    have hcomp : ∀ b ∈ β, FlowComparable E (a ++ [1], false) b := by
      intro b hb
      rcases hβ.2.1 (a, false) hin b hb with h | h
      · -- `In(a) ⪯ b`: either `b = In(a)`, or the path enters some clause first
        rcases Relation.ReflTransGen.cases_head h with rfl | ⟨v, hv, hvb⟩
        · exact Or.inr (.single he₁)
        · obtain ⟨k, hk, rfl⟩ := FlowEdge.from_case_in hn hcase hv
          by_cases hbk : InSubtree (a ++ [k]) b
          · -- then the branch holds a boundary of clause `k`, excluded
            have hkl : k < n.children.length := by
              obtain ⟨r, hr⟩ := hbk
              obtain ⟨hdef, -⟩ := hβ.1 hb
              rw [hr] at hdef
              obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hdef
              obtain ⟨m', hm'⟩ : ∃ m', E.subAt (a ++ [k]) = some m' := by
                clear hvb hr hb hdef
                induction r using List.reverseRecOn generalizing m with
                | nil => exact ⟨m, by simpa using hm⟩
                | append_singleton r j ihr =>
                  obtain ⟨m₀, hm₀, -⟩ := E.subAt_append_inv (a ++ [k] ++ r) j m (by simpa using hm)
                  exact ihr m₀ hm₀
              rw [E.subAt_append a k n hn] at hm'
              exact (List.getElem?_eq_some_iff.1 hm').1
            exact absurd ⟨k, hk, hkl, b, hb, hbk⟩ hsome
          · -- it leaves clause `k` through `Out(a)`, above the first clause's `Out`
            obtain ⟨u, w, huw, hu, hw, -, hwb⟩ := exit_edge hvb ⟨[], by simp⟩ hbk
            obtain ⟨-, rfl⟩ := (FlowEdge.cross hn hcase huw).1 hu hw
            exact Or.inl ((hio₁.tail heo₁).trans hwb)
      · exact Or.inr (h.tail he₁)
    have hext : β ∪ {(a ++ [1], false)} ⊆ Boundaries E := by
      rintro x (hx | rfl)
      · exact hβ.1 hx
      · exact hbd
    have hch : ∀ x ∈ β ∪ {(a ++ [1], false)}, ∀ y ∈ β ∪ {(a ++ [1], false)}, FlowComparable E x y := by
      rintro x (hx | rfl) y (hy | rfl)
      · exact hβ.2.1 x hx y hy
      · exact (hcomp x hx).symm
      · exact hcomp y hy
      · exact Or.inl .refl
    have := hβ.2.2 _ Set.subset_union_left hext hch
    exact hnotin (this ▸ Set.mem_union_right _ rfl)

/-- lem:uenv-flow-facts (Properties of the flow order), items 1–5 together. -/
theorem lem_uenv_flow_facts (E : DNode DD FD) :
    -- 1. acyclic
    (∀ b, ¬ Relation.TransGen (FlowEdge E) b b) ∧
    -- 2. sibling clauses are incomparable
    (∀ a n, E.subAt a = some n → n.rule = .tCase → ∀ i κ, i ≠ κ → ∀ b₁ b₂,
      InSubtree (a ++ [i]) b₁ → InSubtree (a ++ [κ]) b₂ → ¬ FlowLe E b₁ b₂) ∧
    -- 3. sandwiching (clause-complete)
    (E.CC → ∀ b ∈ Boundaries E, FlowLe E ([], false) b ∧ FlowLe E b ([], true)) ∧
    -- 4. one clause per branch (clause-complete)
    (E.CC → ∀ β, IsBranch E β → ∀ a n, E.subAt a = some n → n.rule = .tCase → (a, false) ∈ β →
      ∃ i, 1 ≤ i ∧ i < n.children.length ∧ (∃ b ∈ β, InSubtree (a ++ [i]) b) ∧
        ∀ κ, 1 ≤ κ → (∃ b ∈ β, InSubtree (a ++ [κ]) b) → κ = i) ∧
    -- 5. comparability is sharing a branch
    (∀ b₁ ∈ Boundaries E, ∀ b₂ ∈ Boundaries E,
      FlowComparable E b₁ b₂ ↔ ∃ β, IsBranch E β ∧ b₁ ∈ β ∧ b₂ ∈ β) :=
  ⟨flow_acyclic E, fun _ _ hn hc _ _ hne _ _ h₁ h₂ => flow_siblings_incomparable E hn hc hne h₁ h₂,
    fun hcc => flow_sandwich E hcc,
    fun hcc _ hβ _ _ hn hc hin => flow_branch_one_clause E hcc hβ hn hc hin,
    fun _ h₁ _ h₂ => flow_comparable_iff_branch E h₁ h₂⟩

end SoCal
