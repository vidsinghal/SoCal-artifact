/-
lem:claim-removal-branch: consumption along a derivation branch.
-/
import SoCal.Results.InertRestore

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Subtrees of the flow graph -/

theorem InSubtree.split {a : List ℕ} {x : Boundary} (h : InSubtree a x) :
    x.1 = a ∨ ∃ k, InSubtree (a ++ [k]) x := by
  obtain ⟨r, hr⟩ := h
  cases r with
  | nil => exact Or.inl (by simpa using hr)
  | cons k r => exact Or.inr ⟨k, r, by rw [hr]; simp⟩

theorem InSubtree.self (a : List ℕ) (s : Bool) : InSubtree a (a, s) := ⟨[], by simp⟩

theorem InSubtree.of_child {a : List ℕ} {k : ℕ} {x : Boundary} (h : InSubtree (a ++ [k]) x) :
    InSubtree a x := by
  obtain ⟨r, hr⟩ := h; exact ⟨k :: r, by rw [hr]; simp⟩

/-- A boundary below a child's address: the child exists and is no value
premise. -/
theorem boundary_child {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    {k : ℕ} {x : Boundary} (hx : x ∈ Boundaries E) (hk : InSubtree (a ++ [k]) x) :
    ∃ c, n.children[k]? = some c ∧ E.subAt (a ++ [k]) = some c ∧ ¬ E.IsValuePremiseAt (a ++ [k]) := by
  obtain ⟨r, hr⟩ := hk
  obtain ⟨hdef, hnv⟩ := hx
  rw [hr] at hdef hnv
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hdef
  rw [DNode.subAt_append_bind] at hm
  cases hc : E.subAt (a ++ [k]) with
  | none => rw [hc] at hm; simp at hm
  | some c =>
    rw [hc, Option.bind_some] at hm
    refine ⟨c, (E.subAt_append a k n hn).symm.trans hc, rfl, fun hv => ?_⟩
    have h₀ := DNode.children_of_valuePremise hc hv
    cases r with
    | nil => exact hnv (by simpa using hv)
    | cons j r => simp [DNode.subAt, h₀] at hm

/-- The only edge leaving a subtree leaves from its root's `Out`. -/
theorem FlowEdge.exit {E : DNode DD FD} {p : List ℕ} {u v : Boundary} (he : FlowEdge E u v)
    (hu : InSubtree p u) (hv : ¬ InSubtree p v) : u = (p, true) := by
  obtain ⟨a', n', -, h⟩ := he
  rcases h with ⟨-, -, rfl, rfl⟩ | ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨-, k, -, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact absurd (by simpa [InSubtree] using hu) hv
  · exact absurd (hu.child 0) hv
  · have e := hu.eq_of_parent_not hv; rw [e]
  · exact absurd (hu.child 0) hv
  · by_cases hp : InSubtree p (a', true)
    · exact absurd (hp.child 1) hv
    · have e := hu.eq_of_parent_not hp; rw [e]
  · have e := hu.eq_of_parent_not hv; rw [e]
  · exact absurd (hu.child k) hv
  · have e := hu.eq_of_parent_not hv; rw [e]

/-- The only edge entering a subtree enters at its root's `In`. -/
theorem FlowEdge.entry {E : DNode DD FD} {p : List ℕ} {u v : Boundary} (he : FlowEdge E u v)
    (hu : ¬ InSubtree p u) (hv : InSubtree p v) : v = (p, false) := by
  obtain ⟨a', n', -, h⟩ := he
  rcases h with ⟨-, -, rfl, rfl⟩ | ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨-, k, -, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact absurd (by simpa [InSubtree] using hv) hu
  · have e := hv.eq_of_parent_not hu; rw [e]
  · exact absurd (hv.child 0) hu
  · have e := hv.eq_of_parent_not hu; rw [e]
  · by_cases hp : InSubtree p (a', true)
    · exact absurd (hp.child 0) hu
    · have e := hv.eq_of_parent_not hp; rw [e]
  · exact absurd (hv.child 1) hu
  · have e := hv.eq_of_parent_not hu; rw [e]
  · exact absurd (hv.child k) hu

/-- Every boundary of a non-value node's subtree stands between the node's
`In` and `Out` (a clause-complete derivation). -/
theorem flow_subtree_sandwich {E : DNode DD FD} (hcc : E.CC) {p : List ℕ} {n : DNode DD FD}
    (hn : E.subAt p = some n) (hnv : ¬ E.IsValuePremiseAt p) {x : Boundary} (hx : x ∈ Boundaries E)
    (hpx : InSubtree p x) : FlowLe E (p, false) x ∧ FlowLe E x (p, true) := by
  have down : ∀ (r : List ℕ) (m : DNode DD FD), E.subAt (p ++ r) = some m →
      ¬ E.IsValuePremiseAt (p ++ r) → FlowLe E (p, false) (p ++ r, false) ∧ FlowLe E (p ++ r, true) (p, true) := by
    intro r
    induction r using List.reverseRecOn with
    | nil => intros; simp only [List.append_nil]; exact ⟨.refl, .refl⟩
    | append_singleton r k ih =>
      intro m hm hmv
      rw [← List.append_assoc] at hm hmv
      obtain ⟨m', hm', hc⟩ := E.subAt_append_inv (p ++ r) k m hm
      have hmv' : ¬ E.IsValuePremiseAt (p ++ r) := fun h => by
        have := DNode.children_of_valuePremise hm' h
        rw [this] at hc; simp at hc
      obtain ⟨i₁, o₁⟩ := ih m' hm' hmv'
      obtain ⟨i₂, o₂⟩ := flow_parent_child E hm' hc hmv ((lem_claim_removal_at E hcc _ m' hm').1)
      rw [← List.append_assoc]
      exact ⟨i₁.trans i₂, o₂.trans o₁⟩
  obtain ⟨r, hr⟩ := hpx
  obtain ⟨x₁, s⟩ := x
  simp only at hr
  subst hr
  obtain ⟨hdef, hxv⟩ := hx
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hdef
  obtain ⟨hi, ho⟩ := down r m hm hxv
  have hio := flow_in_le_out E m (p ++ r) hm hxv ((lem_claim_removal_at E hcc _ m hm).1)
  cases s
  · exact ⟨hi, hio.trans ho⟩
  · exact ⟨hi.trans hio, ho⟩

/-! ### Membership in a branch -/

/-- A boundary comparable with every member of a branch belongs to it. -/
theorem IsBranch.mem_of_comparable {E : DNode DD FD} {β : Set Boundary} (hβ : IsBranch E β)
    {y : Boundary} (hy : y ∈ Boundaries E) (hc : ∀ w ∈ β, FlowComparable E y w) : y ∈ β := by
  have hext : β ∪ {y} ⊆ Boundaries E := by
    rintro x (hx | rfl); exacts [hβ.1 hx, hy]
  have hch : ∀ x ∈ β ∪ {y}, ∀ z ∈ β ∪ {y}, FlowComparable E x z := by
    rintro x (hx | rfl) z (hz | rfl)
    · exact hβ.2.1 x hx z hz
    · exact (hc x hx).symm
    · exact hc z hz
    · exact Or.inl .refl
  have := hβ.2.2 _ Set.subset_union_left hext hch
  exact this ▸ Set.mem_union_right _ rfl

/-- The one successor of a branch member lies on the branch. -/
theorem IsBranch.succ_mem {E : DNode DD FD} {β : Set Boundary} (hβ : IsBranch E β) {x y : Boundary}
    (hx : x ∈ β) (hy : y ∈ Boundaries E) (hxy : FlowEdge E x y)
    (huniq : ∀ z, FlowEdge E x z → z = y) : y ∈ β := by
  refine hβ.mem_of_comparable hy fun w hw => ?_
  rcases hβ.2.1 x hx w hw with h | h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hz, hzw⟩
    · exact Or.inr (.single hxy)
    · exact Or.inl (huniq z hz ▸ hzw)
  · exact Or.inr (h.tail hxy)

/-- A branch holding a boundary of a subtree holds the subtree's `Out`. -/
theorem IsBranch.out_mem {E : DNode DD FD} (hcc : E.CC) {β : Set Boundary} (hβ : IsBranch E β)
    {p : List ℕ} {n : DNode DD FD} (hn : E.subAt p = some n) (hnv : ¬ E.IsValuePremiseAt p)
    {x : Boundary} (hx : x ∈ β) (hpx : InSubtree p x) : (p, true) ∈ β := by
  have hpb : (p, true) ∈ Boundaries E := ⟨by simp [hn], hnv⟩
  have hxo := (flow_subtree_sandwich hcc hn hnv (hβ.1 hx) hpx).2
  refine hβ.mem_of_comparable hpb fun w hw => ?_
  rcases hβ.2.1 x hx w hw with h | h
  · by_cases hpw : InSubtree p w
    · exact Or.inr (flow_subtree_sandwich hcc hn hnv (hβ.1 hw) hpw).2
    · obtain ⟨u, v, huv, hu, hv, -, hvw⟩ := exit_edge h hpx hpw
      obtain rfl := FlowEdge.exit huv hu hv
      exact Or.inl (hvw.head huv)
  · exact Or.inr (h.trans hxo)

/-- A branch holding a boundary of a subtree holds the subtree's `In`. -/
theorem IsBranch.in_mem {E : DNode DD FD} (hcc : E.CC) {β : Set Boundary} (hβ : IsBranch E β)
    {p : List ℕ} {n : DNode DD FD} (hn : E.subAt p = some n) (hnv : ¬ E.IsValuePremiseAt p)
    {x : Boundary} (hx : x ∈ β) (hpx : InSubtree p x) : (p, false) ∈ β := by
  have hpb : (p, false) ∈ Boundaries E := ⟨by simp [hn], hnv⟩
  have hix := (flow_subtree_sandwich hcc hn hnv (hβ.1 hx) hpx).1
  refine hβ.mem_of_comparable hpb fun w hw => ?_
  rcases hβ.2.1 x hx w hw with h | h
  · exact Or.inl (hix.trans h)
  · by_cases hpw : InSubtree p w
    · exact Or.inl (flow_subtree_sandwich hcc hn hnv (hβ.1 hw) hpw).1
    · obtain ⟨u, v, huv, hu, hv, hwu, -⟩ :=
        exit_edge (P := fun b => ¬ InSubtree p b) h hpw (by simpa using hpx)
      obtain rfl := FlowEdge.entry huv hu (by simpa using hv)
      exact Or.inr (hwu.tail huv)

/-! ### The edges out of a node's own boundaries -/

theorem FlowEdge.from_in {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    {z : Boundary} (he : FlowEdge E (a, false) z) :
    (n.rule ∈ [.tVar, .tLoc, .tData, .tApp] ∧ z = (a, true)) ∨
    ((n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter, .tPat] ∨ n.rule = .tLet) ∧
      z = (a ++ [0], false)) ∨
    (n.rule = .tCase ∧ ∃ k, 1 ≤ k ∧ z = (a ++ [k], false)) := by
  obtain ⟨a', n', hn', h⟩ := he
  rcases h with ⟨hr, -, h1, rfl⟩ | ⟨hr, (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ |
      ⟨hr, (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ | ⟨hr, k, hk, -, (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩
  all_goals simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true] at h1
  · subst h1; rw [DNode.subAt_functional hn' hn] at hr; exact Or.inl ⟨hr, rfl⟩
  · subst h1; rw [DNode.subAt_functional hn' hn] at hr; exact Or.inr (Or.inl ⟨Or.inl hr, rfl⟩)
  · subst h1; rw [DNode.subAt_functional hn' hn] at hr; exact Or.inr (Or.inl ⟨Or.inr hr, rfl⟩)
  · subst h1; rw [DNode.subAt_functional hn' hn] at hr; exact Or.inr (Or.inr ⟨hr, k, hk, rfl⟩)

theorem FlowEdge.from_out_child {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) {k : ℕ} {z : Boundary} (he : FlowEdge E (a ++ [k], true) z) :
    (n.rule = .tLet ∧ k = 0 ∧ z = (a ++ [1], false)) ∨ (z = (a, true) ∧ ¬ (n.rule = .tLet ∧ k = 0)) := by
  obtain ⟨a', n', hn', h⟩ := he
  rcases h with ⟨hr, -, h1, rfl⟩ | ⟨hr, (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ |
      ⟨hr, (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ | ⟨hr, j, hj, -, (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩
  all_goals simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, Bool.true_eq_false] at h1
  · obtain ⟨rfl, hk⟩ := List.append_inj' h1.symm rfl
    simp only [List.cons.injEq, and_true] at hk; subst hk
    rw [DNode.subAt_functional hn' hn] at hr
    refine Or.inr ⟨rfl, fun h => ?_⟩
    rw [h.1] at hr; simp at hr
  · obtain ⟨rfl, hk⟩ := List.append_inj' h1.symm rfl
    simp only [List.cons.injEq, and_true] at hk; subst hk
    rw [DNode.subAt_functional hn' hn] at hr
    exact Or.inl ⟨hr, rfl, rfl⟩
  · obtain ⟨rfl, hk⟩ := List.append_inj' h1.symm rfl
    simp only [List.cons.injEq, and_true] at hk; subst hk
    exact Or.inr ⟨rfl, fun h => by simp at h⟩
  · obtain ⟨rfl, hk⟩ := List.append_inj' h1.symm rfl
    simp only [List.cons.injEq, and_true] at hk; subst hk
    rw [DNode.subAt_functional hn' hn] at hr
    exact Or.inr ⟨rfl, fun h => by rw [h.1] at hr; simp at hr⟩

/-! ### The induction -/

theorem BoundaryU_at {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (s : Bool) :
    BoundaryU E (a, s) = if s then n.outU else n.inU := by
  simp [BoundaryU, hn]

/-- A T-LetRegion node of `E` at address `c` masking `l` on `β`, at or after
`x`: `l` stands in its body premise's output consumable set and not in its own,
it is the root of the node's region (`C.key = some l.pos`), and the body's
`Out` and the node's `Out` are on `β` (region-allocation extension: T-LetRegion
is a second exit from `U`). -/
def Masker (E : DNode DD FD) (β : Set Boundary) (l : Loc) (x : Boundary) : Prop :=
  ∃ c C, E.subAt c = some C ∧ C.rule = .tRegion ∧ C.key = some l.pos ∧ (c ++ [0], true) ∈ β ∧
    (c, true) ∈ β ∧ l ∈ BoundaryU E (c ++ [0], true) ∧ l ∉ C.outU ∧ FlowLe E x (c ++ [0], true)

/-- A T-DataConstructor of `E` on `β` consuming `l`, at or after `x`, or a
T-LetRegion masking it. -/
def Consumer (E : DNode DD FD) (β : Set Boundary) (l : Loc) (x : Boundary) : Prop :=
  (∃ c C, E.subAt c = some C ∧ C.rule = .tData ∧ (c, false) ∈ β ∧ (c, true) ∈ β ∧ l ∈ C.inU ∧
    l ∉ C.outU ∧ FlowLe E x (c, false)) ∨ Masker E β l x

theorem Consumer.pre {E : DNode DD FD} {β : Set Boundary} {l : Loc} {x y : Boundary} (h : FlowLe E x y)
    (hc : Consumer E β l y) : Consumer E β l x := by
  rcases hc with ⟨c, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ | ⟨c, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  · exact Or.inl ⟨c, C, h₁, h₂, h₃, h₄, h₅, h₆, h.trans h₇⟩
  · exact Or.inr ⟨c, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h.trans h₈⟩

/-- The claim at a node: from a boundary of the node's subtree on `β` holding
`l`, with `l` absent from the node's output, a consumer follows. -/
def BranchClaim (E : DNode DD FD) (β : Set Boundary) (l : Loc) (a : List ℕ) (n : DNode DD FD) : Prop :=
  ∀ x ∈ β, InSubtree a x → l ∈ BoundaryU E x → l ∉ n.outU → Consumer E β l x

section
variable {E : DNode DD FD} (hcc : E.CC) {β : Set Boundary} (hβ : IsBranch E β) {l : Loc}
include hcc hβ

/-- A node whose premises are all value premises (or which has none). -/
theorem claim_leaf {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (hnv : ¬ E.IsValuePremiseAt a)
    (hr : n.rule ∈ [.tVar, .tLoc, .tData, .tApp])
    (hvp : ∀ k, k < n.children.length → E.IsValuePremiseAt (a ++ [k]))
    (hU : n.rule ≠ .tData → n.inU ⊆ n.outU) : BranchClaim E β l a n := by
  intro x hx hax hl hout
  rcases hax.split with hxa | ⟨k, hk⟩
  · obtain ⟨x₁, s⟩ := x
    simp only at hxa; subst hxa
    rw [BoundaryU_at hn] at hl
    cases s
    · simp only [Bool.false_eq_true, if_false] at hl
      by_cases hd : n.rule = .tData
      · -- this node consumes `l`
        have hedge : FlowEdge E (x₁, false) (x₁, true) := ⟨x₁, n, hn, Or.inl ⟨hr, hnv, rfl, rfl⟩⟩
        have hout' := hβ.succ_mem hx ⟨by simp [hn], hnv⟩ hedge fun z hz => by
          rcases FlowEdge.from_in hn hz with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · rcases h with h | h <;> simp_all
          · simp_all
        exact Or.inl ⟨x₁, n, hn, hd, hx, hout', hl, hout, .refl⟩
      · exact absurd (hU hd hl) hout
    · simp only [if_true] at hl; exact absurd hl hout
  · obtain ⟨c, hc, -, hcv⟩ := boundary_child hn (hβ.1 hx) hk
    exact absurd (hvp k (List.getElem?_eq_some_iff.1 hc).1) hcv

/-- A node with one continuation premise, threading `U` through it. -/
theorem claim_unary {a : List ℕ} {n c : DNode DD FD} (hn : E.subAt a = some n)
    (hnv : ¬ E.IsValuePremiseAt a)
    (hr : n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter, .tPat]) (hch : n.children = [c])
    (hU : c.inU = n.inU) (hU' : c.outU = n.outU) (ih : BranchClaim E β l (a ++ [0]) c) :
    BranchClaim E β l a n := by
  have hca : E.subAt (a ++ [0]) = some c := by rw [E.subAt_append a 0 n hn, hch]; rfl
  have hcv : ¬ E.IsValuePremiseAt (a ++ [0]) := not_valuePremise_child hn (by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [h] at hr)
  intro x hx hax hl hout
  rcases hax.split with hxa | ⟨k, hk⟩
  · obtain ⟨x₁, s⟩ := x
    simp only at hxa; subst hxa
    rw [BoundaryU_at hn] at hl
    cases s
    · simp only [Bool.false_eq_true, if_false] at hl
      have hedge : FlowEdge E (x₁, false) (x₁ ++ [0], false) :=
        ⟨x₁, n, hn, Or.inr (Or.inl ⟨hr, Or.inl ⟨rfl, rfl⟩⟩)⟩
      have hin := hβ.succ_mem hx ⟨by simp [hca], hcv⟩ hedge fun z hz => by
        rcases FlowEdge.from_in hn hz with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with h | h | h | h <;> simp_all
        · exact h
        · simp_all
      refine Consumer.pre (.single hedge) (ih _ hin (InSubtree.self _ _) ?_ (hU' ▸ hout))
      rw [BoundaryU_at hca]; simpa [hU] using hl
    · simp only [if_true] at hl; exact absurd hl hout
  · obtain ⟨c', hc', -, -⟩ := boundary_child hn (hβ.1 hx) hk
    rw [hch] at hc'
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · simp at hc'
    subst hk0
    exact ih x hx hk hl (hU' ▸ hout)

/-- T-LetRegion: `U` threads through the body, and the conclusion masks the
body's members at the node's region, which are roots of it. -/
theorem claim_region {a : List ℕ} {n c : DNode DD FD} (hn : E.subAt a = some n)
    (hnv : ¬ E.IsValuePremiseAt a) (hr : n.rule = .tRegion) (hch : n.children = [c])
    (hU : c.inU = n.inU)
    (hkey : ∀ l, l ∈ c.outU → l ∉ n.outU → n.key = some l.pos)
    (ih : BranchClaim E β l (a ++ [0]) c) : BranchClaim E β l a n := by
  have hca : E.subAt (a ++ [0]) = some c := by rw [E.subAt_append a 0 n hn, hch]; rfl
  have hcv : ¬ E.IsValuePremiseAt (a ++ [0]) := not_valuePremise_child hn (by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [h] at hr)
  -- from a boundary of the body: the body consumes `l`, or the node masks it
  have body : ∀ x ∈ β, InSubtree (a ++ [0]) x → l ∈ BoundaryU E x → l ∉ n.outU →
      Consumer E β l x := by
    intro x hx hk hl hout
    by_cases hco : l ∈ c.outU
    · refine Or.inr ⟨a, n, hn, hr, hkey l hco hout, hβ.out_mem hcc hca hcv hx hk,
        hβ.out_mem hcc hn hnv hx (hk.of_child), by rw [BoundaryU_at hca]; simpa using hco, hout,
        (flow_subtree_sandwich hcc hca hcv (hβ.1 hx) hk).2⟩
    · exact ih x hx hk hl hco
  intro x hx hax hl hout
  rcases hax.split with hxa | ⟨k, hk⟩
  · obtain ⟨x₁, s⟩ := x
    simp only at hxa; subst hxa
    rw [BoundaryU_at hn] at hl
    cases s
    · simp only [Bool.false_eq_true, if_false] at hl
      have hedge : FlowEdge E (x₁, false) (x₁ ++ [0], false) :=
        ⟨x₁, n, hn, Or.inr (Or.inl ⟨by simp [hr], Or.inl ⟨rfl, rfl⟩⟩)⟩
      have hin := hβ.succ_mem hx ⟨by simp [hca], hcv⟩ hedge fun z hz => by
        rcases FlowEdge.from_in hn hz with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · simp [hr] at h
        · exact h
        · simp_all
      refine Consumer.pre (.single hedge) (body _ hin (InSubtree.self _ _) ?_ hout)
      rw [BoundaryU_at hca]; simpa [hU] using hl
    · simp only [if_true] at hl; exact absurd hl hout
  · obtain ⟨c', hc', -, -⟩ := boundary_child hn (hβ.1 hx) hk
    rw [hch] at hc'
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · simp at hc'
    subst hk0
    exact body x hx hk hl hout

/-- T-Let: `U` threads through the first premise into the second. -/
theorem claim_let {a : List ℕ} {n c₁ c₂ : DNode DD FD} (hn : E.subAt a = some n)
    (hnv : ¬ E.IsValuePremiseAt a) (hr : n.rule = .tLet) (hch : n.children = [c₁, c₂])
    (hU₁ : c₁.inU = n.inU) (hU₂ : c₂.inU = c₁.outU) (hU' : c₂.outU = n.outU)
    (ih₁ : BranchClaim E β l (a ++ [0]) c₁) (ih₂ : BranchClaim E β l (a ++ [1]) c₂) :
    BranchClaim E β l a n := by
  have h₀ : E.subAt (a ++ [0]) = some c₁ := by rw [E.subAt_append a 0 n hn, hch]; rfl
  have h₁ : E.subAt (a ++ [1]) = some c₂ := by rw [E.subAt_append a 1 n hn, hch]; rfl
  have nv : ∀ k, ¬ E.IsValuePremiseAt (a ++ [k]) := fun k => not_valuePremise_child hn (by simp [hr])
  -- from a boundary of the first premise
  have first : ∀ x ∈ β, InSubtree (a ++ [0]) x → l ∈ BoundaryU E x → l ∉ n.outU → Consumer E β l x := by
    intro x hx hk hl hout
    by_cases h₁o : l ∈ c₁.outU
    · have ho := hβ.out_mem hcc h₀ (nv 0) hx hk
      have hedge : FlowEdge E (a ++ [0], true) (a ++ [1], false) :=
        ⟨a, n, hn, Or.inr (Or.inr (Or.inl ⟨hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩
      have hin := hβ.succ_mem ho ⟨by simp [h₁], nv 1⟩ hedge fun z hz => by
        rcases FlowEdge.from_out_child hn hz with ⟨-, -, h⟩ | ⟨-, h⟩
        · exact h
        · exact absurd ⟨hr, rfl⟩ h
      have hxo := (flow_subtree_sandwich hcc h₀ (nv 0) (hβ.1 hx) hk).2
      refine Consumer.pre (hxo.tail hedge) (ih₂ _ hin (InSubtree.self _ _) ?_ (hU' ▸ hout))
      rw [BoundaryU_at h₁]; simpa [hU₂] using h₁o
    · exact ih₁ x hx hk hl h₁o
  intro x hx hax hl hout
  rcases hax.split with hxa | ⟨k, hk⟩
  · obtain ⟨x₁, s⟩ := x
    simp only at hxa; subst hxa
    rw [BoundaryU_at hn] at hl
    cases s
    · simp only [Bool.false_eq_true, if_false] at hl
      have hedge : FlowEdge E (x₁, false) (x₁ ++ [0], false) :=
        ⟨x₁, n, hn, Or.inr (Or.inr (Or.inl ⟨hr, Or.inl ⟨rfl, rfl⟩⟩))⟩
      have hin := hβ.succ_mem hx ⟨by simp [h₀], nv 0⟩ hedge fun z hz => by
        rcases FlowEdge.from_in hn hz with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · simp [hr] at h
        · exact h
        · simp [hr] at h
      refine Consumer.pre (.single hedge) (first _ hin (InSubtree.self _ _) ?_ hout)
      rw [BoundaryU_at h₀]; simpa [hU₁] using hl
    · simp only [if_true] at hl; exact absurd hl hout
  · obtain ⟨c, hc, -, -⟩ := boundary_child hn (hβ.1 hx) hk
    rw [hch] at hc
    match k, hc with
    | 0, _ => exact first x hx hk hl hout
    | 1, _ => exact ih₂ x hx hk hl (hU' ▸ hout)

/-- T-Case: one clause per branch, each at the rule's own `U` and `U'`. -/
theorem claim_case {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hnv : ¬ E.IsValuePremiseAt a) (hr : n.rule = .tCase)
    (hcl : ∀ k c, 1 ≤ k → n.children[k]? = some c →
      c.inU = n.inU ∧ c.outU = n.outU ∧ BranchClaim E β l (a ++ [k]) c) :
    BranchClaim E β l a n := by
  intro x hx hax hl hout
  rcases hax.split with hxa | ⟨k, hk⟩
  · obtain ⟨x₁, s⟩ := x
    simp only at hxa; subst hxa
    rw [BoundaryU_at hn] at hl
    cases s
    · simp only [Bool.false_eq_true, if_false] at hl
      obtain ⟨i, hi1, hil, ⟨b', hb', hbi⟩, -⟩ := flow_branch_one_clause E hcc hβ hn hr hx
      obtain ⟨c, hc⟩ : ∃ c, n.children[i]? = some c := ⟨_, List.getElem?_eq_getElem hil⟩
      have hci : E.subAt (x₁ ++ [i]) = some c := (E.subAt_append x₁ i n hn).trans hc
      have hcv : ¬ E.IsValuePremiseAt (x₁ ++ [i]) := not_valuePremise_child hn (by simp [hr]; omega)
      have hin := hβ.in_mem hcc hci hcv hb' hbi
      obtain ⟨hU, hU', ih⟩ := hcl i c hi1 hc
      have hedge : FlowEdge E (x₁, false) (x₁ ++ [i], false) :=
        ⟨x₁, n, hn, Or.inr (Or.inr (Or.inr ⟨hr, i, hi1, hil, Or.inl ⟨rfl, rfl⟩⟩))⟩
      refine Consumer.pre (.single hedge) (ih _ hin (InSubtree.self _ _) ?_ (hU' ▸ hout))
      rw [BoundaryU_at hci]; simpa [hU] using hl
    · simp only [if_true] at hl; exact absurd hl hout
  · obtain ⟨c, hc, -, hcv⟩ := boundary_child hn (hβ.1 hx) hk
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · exact absurd ⟨a, 0, rfl, n, hn, Or.inr (Or.inr ⟨hr, rfl⟩)⟩ hcv
      · exact h
    obtain ⟨-, hU', ih⟩ := hcl k c hk1 hc
    exact ih x hx hk hl (hU' ▸ hout)

/-- The claim at every non-value node of `E`. -/
theorem claim_nodes : ∀ (a : List ℕ) (n : DNode DD FD), E.subAt a = some n → ¬ E.IsValuePremiseAt a →
    BranchClaim E β l a n := by
  have part1 : ∀ (Θ : Theta) (J : Judg) (D : HasType DD FD Θ J) (a : List ℕ), E.subAt a = some (.e _ J D) →
      ¬ E.IsValuePremiseAt a → BranchClaim E β l a (.e _ J D) := by
    intro Θ J D
    refine HasType.rec
        (motive_1 := fun Θ J D => ∀ (a : List ℕ), E.subAt a = some (.e _ J D) →
          ¬ E.IsValuePremiseAt a → BranchClaim E β l a (.e _ J D))
        (motive_2 := fun Θ J D => ∀ (a : List ℕ), E.subAt a = some (.p _ J D) →
          ¬ E.IsValuePremiseAt a → BranchClaim E β l a (.p _ J D))
        ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
    case tVar =>
      intros; rename_i a ha hnv
      exact claim_leaf hcc hβ ha hnv (by simp [DNode.rule]) (fun k hk => by simp [DNode.children] at hk)
        (fun _ => subset_rfl)
    case tLoc =>
      intros; rename_i a ha hnv
      exact claim_leaf hcc hβ ha hnv (by simp [DNode.rule]) (fun k hk => by simp [DNode.children] at hk)
        (fun _ => subset_rfl)
    case tData =>
      intros; rename_i a ha hnv
      exact claim_leaf hcc hβ ha hnv (by simp [DNode.rule])
        (fun k _ => ⟨a, k, rfl, _, ha, Or.inl rfl⟩) (fun h => absurd rfl h)
    case tApp =>
      intros; rename_i a ha hnv
      exact claim_leaf hcc hβ ha hnv (by simp [DNode.rule])
        (fun k _ => ⟨a, k, rfl, _, ha, Or.inr (Or.inl rfl)⟩)
        (fun _ => Set.subset_union_left)
    case tLet =>
      intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l' e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ a ha hnv
      have hr : (DNode.e _ _ (HasType.tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l' e₁ e₂ t₂ D₁ D₂)).rule
          = .tLet := rfl
      have nv : ∀ k, ¬ E.IsValuePremiseAt (a ++ [k]) := fun k => not_valuePremise_child ha (by simp [hr])
      have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D₁) := by rw [E.subAt_append a 0 _ ha]; rfl
      have h₁ : E.subAt (a ++ [1]) = some (.e _ _ D₂) := by rw [E.subAt_append a 1 _ ha]; rfl
      exact claim_let hcc hβ ha hnv hr rfl rfl rfl rfl (ih₁ _ h₀ (nv 0)) (ih₂ _ h₁ (nv 1))
    case tCase =>
      intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp a ha hnv
      refine claim_case hcc hβ ha hnv rfl fun k c hk hc' => ?_
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc'
      by_cases hkl : k < pats.length
      · simp only [hkl, ↓reduceDIte, Option.some.injEq] at hc'
        subst hc'
        refine ⟨rfl, rfl, ihp ⟨k, hkl⟩ _ ?_ (not_valuePremise_child ha (by simp [DNode.rule]))⟩
        rw [E.subAt_append a (k + 1) _ ha]
        simp [DNode.children, List.getElem?_ofFn, hkl]
      · simp [hkl] at hc'
    case tStart =>
      intros; rename_i D ih a ha hnv
      have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D) := by rw [E.subAt_append a 0 _ ha]; rfl
      exact claim_unary hcc hβ ha hnv (by simp [DNode.rule]) rfl rfl rfl
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])))
    case tAdvTags =>
      intros; rename_i D ih a ha hnv
      have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D) := by rw [E.subAt_append a 0 _ ha]; rfl
      exact claim_unary hcc hβ ha hnv (by simp [DNode.rule]) rfl rfl rfl
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])))
    case tAdvField =>
      intros; rename_i D ih a ha hnv
      have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D) := by rw [E.subAt_append a 0 _ ha]; rfl
      exact claim_unary hcc hβ ha hnv (by simp [DNode.rule]) rfl rfl rfl
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])))
    case tAfter =>
      intros; rename_i D ih a ha hnv
      have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D) := by rw [E.subAt_append a 0 _ ha]; rfl
      exact claim_unary hcc hβ ha hnv (by simp [DNode.rule]) rfl rfl rfl
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])))
    case tRegion =>
      intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih a ha hnv
      have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D) := by rw [E.subAt_append a 0 _ ha]; rfl
      refine claim_region hcc hβ ha hnv rfl rfl rfl (fun l' hl' hno => ?_)
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])))
      -- a masked member stands at the node's region, at its root
      have hR : l'.pos.region = R := by
        by_contra h; exact hno ⟨hl', h⟩
      have hp := hUR l' hl' hR
      show some (⟨R, []⟩ : Pos) = some l'.pos
      have e : l'.pos = ⟨R, []⟩ := by
        obtain ⟨a', r, π⟩ := l'; simp only at hR hp; rw [hR, hp]
      rw [e]
    case tPat =>
      intros; rename_i D ih a ha hnv
      have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D) := by rw [E.subAt_append a 0 _ ha]; rfl
      exact claim_unary hcc hβ ha hnv (by simp [DNode.rule]) rfl rfl rfl
        (ih _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])))
  intro a n ha hnv
  cases n with
  | e Θ J D => exact part1 Θ J D a ha hnv
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      have h₀ : E.subAt (a ++ [0]) = some (.e _ _ D) := by rw [E.subAt_append a 0 _ ha]; rfl
      exact claim_unary hcc hβ ha hnv (by simp [DNode.rule]) rfl rfl rfl
        (part1 _ _ D _ h₀ (not_valuePremise_child ha (by simp [DNode.rule])))

end

/-- lem:claim-removal-branch (Consumption along a derivation branch). Let `E`
be a clause-complete derivation of the expression judgment or of a clause
judgment, `b` a boundary of `E`, `l = L_u^ρ ∈ U(b)` and `l ∉ U(Out(E))`. Then
every branch `β` of `E` containing `b` contains a T-DataConstructor `C` of `E`
(its `In` and its `Out` on `β`) consuming `l`: `l ∈ U(In(C))`,
`l ∉ U(Out(C))`, and `b ⪯ In(C)`; or a T-LetRegion `C` of `E` masking it: `l`
is the root of `C`'s region, `l` is in the output of `C`'s body premise and not
in `C`'s, both `Out`s are on `β`, and `b ⪯ Out(body)`.
The second alternative is T-LetRegion's: it removes its region's members from
`U` at its conclusion (scope masking), a second exit from `U` besides
T-DataConstructor. -/
theorem lem_claim_removal_branch (E : DNode DD FD) (hcc : E.CC) {b : Boundary} {l : Loc}
    (hl : l ∈ BoundaryU E b) (hout : l ∉ BoundaryU E ([], true)) :
    ∀ β, IsBranch E β → b ∈ β →
      (∃ c C, E.subAt c = some C ∧ C.rule = .tData ∧ (c, false) ∈ β ∧ (c, true) ∈ β ∧
        l ∈ C.inU ∧ l ∉ C.outU ∧ FlowLe E b (c, false)) ∨ Masker E β l b := by
  intro β hβ hb
  have hout' : l ∉ E.outU := by simpa [BoundaryU, DNode.subAt] using hout
  exact claim_nodes hcc hβ [] E rfl (not_valuePremise_root E) b hb ⟨b.1, rfl⟩ hl hout'

/-- A T-LetRegion node's own region is outside its `Θ` (its premise `R ∉ dom Θ`). -/
theorem DNode.tRegion_key_fresh {m : DNode DD FD} (hr : m.rule = .tRegion) {k : Pos}
    (hk : m.key = some k) : m.theta k.region = none := by
  rcases m with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · cases D <;> simp only [DNode.rule, reduceCtorEq] at hr
    case tRegion =>
      simp only [DNode.key, Option.some.injEq] at hk
      subst hk
      simp only [DNode.theta]
      assumption
  · cases D; simp [DNode.rule] at hr

/-- A T-LetRegion node's key is its region's root. -/
theorem DNode.tRegion_key_root {m : DNode DD FD} (hr : m.rule = .tRegion) {k : Pos}
    (hk : m.key = some k) : k.path = [] := by
  rcases m with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · cases D <;> simp only [DNode.rule, reduceCtorEq] at hr
    simp only [DNode.key, Option.some.injEq] at hk
    subst hk; rfl
  · cases D; simp [DNode.rule] at hr

/-- A masked member is a root. -/
theorem Masker.root {E : DNode DD FD} {β : Set Boundary} {l : Loc} {x : Boundary}
    (h : Masker E β l x) : l.pos.path = [] := by
  obtain ⟨c, C, -, hr, hk, -⟩ := h
  exact DNode.tRegion_key_root hr hk

/-- A masked member stands at a region outside the derivation's own `Θ`: the
T-LetRegion node masking it binds that region, and every node's `Θ` extends the
root's. -/
theorem Masker.region_not_dom {E : DNode DD FD} {β : Set Boundary} {l : Loc} {x : Boundary}
    (h : Masker E β l x) : E.theta l.pos.region = none := by
  obtain ⟨c, C, hC, hr, hk, -⟩ := h
  have hC' := DNode.tRegion_key_fresh hr hk
  cases hΘ : E.theta l.pos.region with
  | none => rfl
  | some τ => rw [DNode.subAt_theta_ext hC _ _ hΘ] at hC'; cases hC'

/-- lem:claim-removal-branch at a location whose region the derivation's `Θ`
covers, or which is no root: the consumer is a T-DataConstructor (the masking
exit is only at roots of regions bound inside the derivation). -/
theorem lem_claim_removal_branch_dom (E : DNode DD FD) (hcc : E.CC) {b : Boundary} {l : Loc}
    (hl : l ∈ BoundaryU E b) (hout : l ∉ BoundaryU E ([], true))
    (hreg : (E.theta l.pos.region).isSome ∨ l.pos.path ≠ []) :
    ∀ β, IsBranch E β → b ∈ β →
      ∃ c C, E.subAt c = some C ∧ C.rule = .tData ∧ (c, false) ∈ β ∧ (c, true) ∈ β ∧
        l ∈ C.inU ∧ l ∉ C.outU ∧ FlowLe E b (c, false) := by
  intro β hβ hb
  rcases lem_claim_removal_branch E hcc hl hout β hβ hb with h | h
  · exact h
  · rcases hreg with hreg | hreg
    · rw [h.region_not_dom] at hreg; cases hreg
    · exact absurd h.root hreg

end SoCal
