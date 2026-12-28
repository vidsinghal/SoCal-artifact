/-
lem:claim-removal at the document's strength (the rule-level sentences). The
consequences are `lem_claim_removal` and `lem_claim_removal_at`
(Results/DerivStructure); this file states the two rule-level claims they
follow from:

* no rule subtracts from `U` except T-DataConstructor, whose subtraction is
  exactly its where-clause's two sets (`DNode.subU`);
* only T-DataConstructor and T-App add to `U`, each its own location
  (`DNode.resLoc`: the destination, the output location).

"A rule subtracts `l`" / "adds `l`" is read along the rule's own edges of `◁`
(the reading lem:nursery-exit and lem:nursery use): `l` in `U` at the edge's
source and not at its target, or the reverse.
-/
import SoCal.Results.ClaimFirst

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- T-DataConstructor's where-clause subtraction from `U`: the factored-field
locations `L^{ρ.(K,j)}`, `1 ≤ j ≤ m`, and the chain locations `L'_t^ρ`. The
other rules' where-clauses subtract nothing from `U`. -/
def DNode.subU : DNode DD FD → LocSet
  | .e _ _ (.tData (K := K) (L := L) (ρ := ρ) (τ := τ) (τs := τs) (ls' := ls') ..) =>
      {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩} ∪
        {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}
  | _ => ∅

/-- Along an edge of `◁`, a member enters `U` only across a T-DataConstructor
or a T-App, and it is that rule's own location. -/
theorem FlowEdge.claim_add_step {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v) {l : Loc}
    (hl : l ∉ BoundaryU E u) (hl' : l ∈ BoundaryU E v) :
    ∃ a n, E.subAt a = some n ∧ (n.rule = .tData ∨ n.rule = .tApp) ∧ u = (a, false) ∧ v = (a, true) ∧
      l = n.resLoc := by
  obtain ⟨a, n, hn, h⟩ := he
  rcases h with ⟨hr, hnv, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, hkl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · -- a leaf
    rw [BoundaryU_at hn] at hl hl'
    simp only [Bool.false_eq_true, ite_false, ite_true] at hl hl'
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D with
      | tData =>
        refine ⟨a, _, hn, Or.inl rfl, rfl, rfl, ?_⟩
        simp only [DNode.outU, DNode.inU, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hl hl'
        rcases hl' with ⟨⟨h, -⟩, -⟩ | h
        · exact absurd h hl
        · exact h
      | tApp =>
        refine ⟨a, _, hn, Or.inr rfl, rfl, rfl, ?_⟩
        simp only [DNode.outU, DNode.inU, Set.mem_union, Set.mem_singleton_iff] at hl hl'
        rcases hl' with h | h
        · exact absurd h hl
        · exact h
      | tVar => exact absurd hl' hl
      | tLoc => exact absurd hl' hl
      | _ => simp [DNode.rule] at hr
  · -- into a continuation premise
    exfalso
    cases n with
    | p Θ J D =>
      cases D
      simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'
      exact hl hl'
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr <;>
        (simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'; exact hl hl')
  · -- a continuation premise's output is the rule's (T-LetRegion's is masked: a subset)
    exfalso
    cases n with
    | p Θ J D =>
      cases D
      simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'; exact hl hl'
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      case tRegion =>
        simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'
        exact hl hl'.1
      all_goals (simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'
                 exact hl hl')
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'; exact hl hl'
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl
      rw [BoundaryU_child hn (k := 1) (c := .e _ _ _) rfl] at hl'
      exact hl (by simpa [DNode.outU, DNode.inU] using hl')
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      simp only [BoundaryU_at hn, BoundaryU_child hn (k := 1) (c := .e _ _ _) rfl] at hl hl'; exact hl hl'
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    simp only [BoundaryU_at hn, BoundaryU_child hn hc] at hl hl'
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hl hl'
      · cases hc
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    simp only [BoundaryU_at hn, BoundaryU_child hn hc] at hl hl'
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hl hl'
      · cases hc

/-- T-DataConstructor's own `U` update: its output is its input less its
where-clause subtraction, with its destination added. -/
theorem DNode.tData_outU (n : DNode DD FD) (hr : n.rule = .tData) :
    n.outU = (n.inU \ n.subU) ∪ {n.resLoc} := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData =>
      simp only [DNode.outU, DNode.inU, DNode.subU, DNode.resLoc, Set.sdiff_sdiff]
    | _ => simp [DNode.rule] at hr

/-- T-App's own `U` update: its output location is added, nothing subtracted. -/
theorem DNode.tApp_outU (n : DNode DD FD) (hr : n.rule = .tApp) : n.outU = n.inU ∪ {n.resLoc} := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tApp => rfl
    | _ => simp [DNode.rule] at hr

/-- lem:claim-removal, the rule-level sentences, in any derivation `E`.
(1) A member leaves `U` only across a T-DataConstructor's own edge
`In ◁ Out`, and it is in that rule's where-clause subtraction, or across a
T-LetRegion's edge from its body's `Out` to its own `Out`, and it is the root of
that rule's region (the rule's key); (2) each
T-DataConstructor's subtraction is exactly that set (its output `U` is its
input less `subU`, with its destination added); (3) a member enters `U` only
across a T-DataConstructor's or a T-App's own edge, and it is that rule's own
location; (4) T-App's output `U` is its input with its output location
added. Clause-completeness is not needed (stronger). The two "Consequently"
sentences are `lem_claim_removal` and `lem_claim_removal_at`.
Sentence (1) has a T-LetRegion alternative: T-LetRegion is a second exit from
`U`, removing only members at its own region, all roots. -/
theorem lem_claim_removal_rules (E : DNode DD FD) :
    (∀ u v l, FlowEdge E u v → l ∈ BoundaryU E u → l ∉ BoundaryU E v →
      (∃ a n, E.subAt a = some n ∧ n.rule = .tData ∧ u = (a, false) ∧ v = (a, true) ∧ l ∈ n.subU) ∨
      (∃ a n, E.subAt a = some n ∧ n.rule = .tRegion ∧ n.key = some l.pos ∧ u = (a ++ [0], true) ∧
        v = (a, true))) ∧
    (∀ a n, E.subAt a = some n → n.rule = .tData → n.outU = (n.inU \ n.subU) ∪ {n.resLoc}) ∧
    (∀ u v l, FlowEdge E u v → l ∉ BoundaryU E u → l ∈ BoundaryU E v →
      ∃ a n, E.subAt a = some n ∧ (n.rule = .tData ∨ n.rule = .tApp) ∧ u = (a, false) ∧ v = (a, true) ∧
        l = n.resLoc) ∧
    (∀ a n, E.subAt a = some n → n.rule = .tApp → n.outU = n.inU ∪ {n.resLoc}) := by
  refine ⟨fun u v l he hl hl' => ?_, fun _ n _ hr => n.tData_outU hr,
    fun u v l he hl hl' => he.claim_add_step hl hl', fun _ n _ hr => n.tApp_outU hr⟩
  obtain ⟨a, n, hn, hr, rfl, rfl, hin, hout⟩ | h := he.consume_step hl hl'
  swap
  · exact Or.inr h
  refine Or.inl ⟨a, n, hn, hr, rfl, rfl, ?_⟩
  rw [n.tData_outU hr] at hout
  by_contra h
  exact hout (Or.inl ⟨hin, h⟩)

end SoCal
