/-
lem:pair-conditions, item 1, at the derivation's own nodes: every location of
`N_o` is one `N` holds, or one a `letloc` rule of the derivation added, built on
the atom that rule binds.
-/
import SoCal.Results.PairConditions
import SoCal.Results.CallDisjoint

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A location entering the pending-location set on the edge leaving a
`letloc` node's `In` is one that rule adds (its where-clause addition,
`DNode.addedN`). -/
theorem FlowEdge.letloc_addedN {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} {v : Boundary}
    {x : Loc} (hn : E.subAt a = some n) {p : Loc × LocExpr} (hle : n.letlocEntry = some p)
    (he : FlowEdge E (a, false) v) (hu : x ∉ BoundaryN E (a, false)) (hv : x ∈ BoundaryN E v) :
    x ∈ n.addedN := by
  have hrl := n.letlocEntry_rule hle
  obtain ⟨a', n', hn', h⟩ := he
  rcases h with ⟨hr, -, h1, -⟩ | ⟨hr, (⟨h1, rfl⟩ | ⟨h1, -⟩)⟩ |
      ⟨hr, (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)⟩ | ⟨hr, k, hk, hkl, (⟨h1, -⟩ | ⟨h1, -⟩)⟩ <;>
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true] at h1
  · subst h1; rw [hn] at hn'; cases hn'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hrl
    rcases hr with h | h | h | h <;> rcases hrl with h' | h' | h' | h' | h' | h' <;> rw [h] at h' <;> cases h'
  · subst h1; rw [hn] at hn'; cases hn'
    rw [BoundaryN_at hn] at hu
    simp only [Bool.false_eq_true, ite_false] at hu
    cases n with
    | p Θ J D => cases D; simp [DNode.letlocEntry] at hle
    | e Θ J D =>
      cases D <;> simp only [DNode.letlocEntry, reduceCtorEq] at hle
      all_goals
        rw [BoundaryN_child hn (k := 0) (c := DNode.e _ _ ‹_›) rfl] at hv
        simp only [Bool.false_eq_true, ite_false] at hv
        exact ⟨hv, hu⟩
  · subst h1; rw [hn] at hn'; cases hn'; simp_all
  · subst h1; rw [hn] at hn'; cases hn'; simp_all

/-- lem:pair-conditions, item 1: a location of `N_o` not in `N` entered the
pending-location set on the edge leaving `In(n)` of a `letloc` node `n` of the
derivation, is one `n` adds (`DNode.addedN`), and is built on the atom `n` binds (at `n`'s own position or a
descendant of it). -/
theorem lem_pair_conditions_node {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ l ∈ J.N', l ∈ J.N ∨ ∃ a n b le, (DNode.e _ J D).subAt a = some n ∧ n.letlocEntry = some (b, le) ∧
      l ∈ n.addedN ∧ l.atom = b.atom ∧ l.pos.region = b.pos.region ∧ ∃ s, l.pos.path = b.pos.path ++ s := by
  intro l hl
  by_cases hN : l ∈ J.N
  · exact Or.inl hN
  right
  set E := DNode.e _ J D
  have hroot : E.subAt [] = some E := rfl
  have hb : (([], true) : Boundary) ∈ Boundaries E := ⟨by simp [hroot], fun ⟨a₀, i, h, _⟩ => by simp at h⟩
  have hflow := (flow_sandwich E hcc _ hb).1
  have h0 : l ∉ BoundaryN E ([], false) := by rw [BoundaryN_at hroot]; simpa [E, DNode.inN] using hN
  have h1 : l ∈ BoundaryN E ([], true) := by rw [BoundaryN_at hroot]; simpa [E, DNode.outN] using hl
  obtain ⟨u, v, huv, hu, hv, -, -⟩ := exit_edge (P := fun c => l ∉ BoundaryN E c) hflow h0 (by simpa using h1)
  obtain ⟨a, n, b, le, hn, rfl, hle, hxa, hreg, hpath⟩ := huv.pending_entry hu (by simpa using hv)
  exact ⟨a, n, b, le, hn, hle, huv.letloc_addedN hn hle hu (by simpa using hv), hxa, hreg, hpath⟩

end SoCal
