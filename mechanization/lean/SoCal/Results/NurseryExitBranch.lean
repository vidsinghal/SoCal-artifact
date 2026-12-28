/-
lem:nursery-exit-branch (pending-location removal on a derivation branch),
read along the branch as `first_consumer` reads lem:claim-removal-branch: the
`⪯`-least boundary of `β` after `b` without `x` has a predecessor on `β`
(`IsBranch.pred_mem`) that still holds it, and the edge between them removes
`x` at one of lem:nursery-exit's four forms (`FlowEdge.pending_exit`).
-/
import SoCal.Results.AfterConfined
import SoCal.Results.ClaimFirst

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `Post_N(B)` at a removal node at address `a`: its `Out` at
T-DataConstructor and T-App, its continuation's `In` at
T-LetLoc-Advance-Tags, where the `N_r` subtraction is read. -/
def DNode.postN (n : DNode DD FD) (a : List ℕ) : Boundary :=
  if n.rule = .tAdvTags then (a ++ [0], false) else (a, true)

theorem DNode.RemovesAs.rule {n : DNode DD FD} {x : Loc} (h : n.RemovesAs x) :
    n.rule = .tData ∨ n.rule = .tApp ∨ n.rule = .tAdvTags := by
  cases n with
  | p Θ J D => cases D; simp [DNode.RemovesAs] at h
  | e Θ J D => cases D <;> simp only [DNode.RemovesAs] at h <;> simp [DNode.rule]

/-- The one edge out of a removal node's `In` ends at `Post_N`. -/
theorem FlowEdge.from_removal {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) (hr : n.rule = .tData ∨ n.rule = .tApp ∨ n.rule = .tAdvTags)
    {w : Boundary} (he : FlowEdge E (a, false) w) : w = n.postN a := by
  obtain ⟨a', n', hn', h⟩ := he
  rcases h with ⟨hr', -, h1, rfl⟩ | ⟨hr', (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ |
      ⟨hr', (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ | ⟨hr', k, hk, -, (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩
  all_goals simp only [Prod.mk.injEq, and_true, and_false, Bool.false_eq_true] at h1
  all_goals subst h1; rw [DNode.subAt_functional hn' hn] at hr'
  · -- a leaf's own edge: `n` is T-DataConstructor or T-App
    have : n.rule ≠ .tAdvTags := by
      intro h; rw [h] at hr'; simp at hr'
    simp [DNode.postN, this]
  · -- a continuation edge: `n` is T-LetLoc-Advance-Tags
    have : n.rule = .tAdvTags := by
      rcases hr with h | h | h <;> rw [h] at hr' <;> simp at hr' ⊢; exact h
    simp [DNode.postN, this]
  · rcases hr with h | h | h <;> rw [h] at hr' <;> simp at hr'
  · rcases hr with h | h | h <;> rw [h] at hr' <;> simp at hr'

/-- The least removal of `x` on `β` after `b`, up to a boundary `w₀ ∈ β` after
`b` that does not hold `x`: the `⪯`-least boundary of `β` after `b` without `x`
has a predecessor on `β` holding `x` (`IsBranch.pred_mem`), and that edge
removes `x` at one of lem:nursery-exit's four forms. -/
theorem nursery_exit_branch_upto (E : DNode DD FD) {β : Set Boundary} (hβ : IsBranch E β)
    {b : Boundary} (hb : b ∈ β) {x : Loc} (hx : x ∈ BoundaryN E b)
    {w₀ : Boundary} (hw₀ : w₀ ∈ β) (hbw₀ : FlowLe E b w₀) (hxw₀ : x ∉ BoundaryN E w₀) :
    ∃ a B, E.subAt a = some B ∧ B.RemovesAs x ∧ (a, false) ∈ β ∧ FlowLe E b (a, false) ∧
      x ∈ BoundaryN E (a, false) ∧ x ∉ BoundaryN E (B.postN a) ∧
      FlowEdge E (a, false) (B.postN a) ∧ B.postN a ∈ β ∧ FlowLe E (B.postN a) w₀ ∧
      ∀ c ∈ β, FlowLe E b c → FlowLe E c (a, false) → x ∈ BoundaryN E c := by
  have hwf : Set.WellFoundedOn (Boundaries E) (Relation.TransGen (FlowEdge E)) :=
    Set.Finite.wellFoundedOn (Boundaries_finite E)
  let S : Set Boundary := {w | w ∈ β ∧ FlowLe E b w ∧ x ∉ BoundaryN E w}
  have hS₀ : w₀ ∈ S := ⟨hw₀, hbw₀, hxw₀⟩
  -- a `⪯`-minimal member of `S`
  have hmin : ∀ s ∈ Boundaries E, s ∈ S → ∃ m ∈ S, ∀ s' ∈ S, ¬ Relation.TransGen (FlowEdge E) s' m := by
    intro s hs
    refine hwf.induction hs (P := fun s => s ∈ S → ∃ m ∈ S, ∀ s' ∈ S, ¬ Relation.TransGen (FlowEdge E) s' m) ?_
    intro y _ ih hy
    by_cases h : ∃ s' ∈ S, Relation.TransGen (FlowEdge E) s' y
    · obtain ⟨s', hs', hs'y⟩ := h
      exact ih s' (hβ.1 hs'.1) hs'y hs'
    · exact ⟨y, hy, fun s' hs' h' => h ⟨s', hs', h'⟩⟩
  obtain ⟨w, ⟨hwβ, hbw, hxw⟩, hm⟩ := hmin _ (hβ.1 hw₀) hS₀
  have hbw' : b ≠ w := by rintro rfl; exact hxw hx
  -- its predecessor on the branch still holds `x`
  obtain ⟨u, huβ, hbu, huw⟩ := hβ.pred_mem hb hwβ hbw hbw'
  have hxu : x ∈ BoundaryN E u := by
    by_contra h
    exact hm u ⟨huβ, hbu, h⟩ (.single huw)
  obtain ⟨a, B, hB, rfl, hrem⟩ := huw.pending_exit hxu hxw
  have hpost := FlowEdge.from_removal hB hrem.rule huw
  subst hpost
  -- `Post_N(B)` is least in `S`, so at or before `w₀` (the two lie on one branch)
  have hw0 : FlowLe E (B.postN a) w₀ := by
    rcases hβ.2.1 _ hwβ _ hw₀ with h | h
    · exact h
    · by_cases he : w₀ = B.postN a
      · rw [he]; exact .refl
      · exact absurd (rtg_ne_transGen h he) (hm w₀ hS₀)
  refine ⟨a, B, hB, hrem, huβ, hbu, hxu, hxw, huw, hwβ, hw0, fun c hc hbc hca => ?_⟩
  -- continuity: a boundary without `x` before `In(B)` would precede `Post_N(B)` in `S`
  by_contra h
  exact hm c ⟨hc, hbc, h⟩ (Relation.TransGen.tail' hca huw)

/-- lem:nursery-exit-branch (Pending-location removal on a derivation branch).
Let `E` be clause-complete (expression judgment or T-Pattern's clause
judgment), `β` a branch of `E`, `b ∈ β`, and `x ∈ N(b)`, `x ∉ N(Out(E))`. Then
`β` contains the input `In(B) = (a, false)` of a node `B` of one of
lem:nursery-exit's four forms (`DNode.RemovesAs`), with `b ⪯ In(B)`,
`x ∈ N(In(B))`, `x ∉ N(Post_N(B))`, and `x ∈ N(c)` for every `c ∈ β` with
`b ⪯ c ⪯ In(B)`. Moreover `In(B) ◁ Post_N(B)` and `Post_N(B) ∈ β`. -/
theorem lem_nursery_exit_branch (E : DNode DD FD) (hcc : E.CC) {β : Set Boundary} (hβ : IsBranch E β)
    {b : Boundary} (hb : b ∈ β) {x : Loc} (hx : x ∈ BoundaryN E b)
    (hout : x ∉ BoundaryN E ([], true)) :
    ∃ a B, E.subAt a = some B ∧ B.RemovesAs x ∧ (a, false) ∈ β ∧ FlowLe E b (a, false) ∧
      x ∈ BoundaryN E (a, false) ∧ x ∉ BoundaryN E (B.postN a) ∧
      FlowEdge E (a, false) (B.postN a) ∧ B.postN a ∈ β ∧
      ∀ c ∈ β, FlowLe E b c → FlowLe E c (a, false) → x ∈ BoundaryN E c := by
  -- `Out(E)` lies on every branch
  have hOutB : (([], true) : Boundary) ∈ Boundaries E := ⟨rfl, fun ⟨a₀, i, h, _⟩ => by simp at h⟩
  have hOut : (([], true) : Boundary) ∈ β :=
    hβ.mem_of_comparable hOutB fun w hw => Or.inr (flow_sandwich E hcc w (hβ.1 hw)).2
  obtain ⟨a, B, h1, h2, h3, h4, h5, h6, h7, h8, -, h9⟩ :=
    nursery_exit_branch_upto E hβ hb hx hOut (flow_sandwich E hcc b (hβ.1 hb)).2 hout
  exact ⟨a, B, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end SoCal
