/-
lem:inversion, the output-slot paragraph (the seven rules that copy a
premise's own outputs).
-/
import SoCal.Results.EntryFollows
import SoCal.Results.Nursery

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:inversion, the output slots of the six rules that compute nothing:
T-Let, the four `letloc` rules and T-Case copy their continuation premise's own
outputs (T-Let's second premise, a `letloc` rule's one premise, each of T-Case's
clauses) into the conclusion verbatim. (T-Var and T-Concrete-Loc repeat their
inputs, `lem_inversion`; T-DataConstructor's and T-App's equations are
`lem_claim_removal_local` and `DNode.tData_outU`/`DNode.tApp_outU`; T-LetRegion's
are `lem_inversion_outputs_region`.)
T-LetRegion is not among them: its conclusion masks its region instead of
copying its premise's outputs. -/
theorem lem_inversion_outputs (n : DNode DD FD)
    (hr : n.rule ∈ [.tLet, .tStart, .tAdvTags, .tAdvField, .tAfter, .tCase])
    {k : ℕ} {c : DNode DD FD} (hc : n.children[k]? = some c) (hlet : n.rule = .tLet → k = 1)
    (hcase : n.rule = .tCase → 1 ≤ k) :
    n.outA = c.outA ∧ n.outN = c.outN ∧ n.outU = c.outU := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tLet =>
      obtain rfl := hlet rfl
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc; exact ⟨rfl, rfl, rfl⟩
    | tCase =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hcase rfl; omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact ⟨rfl, rfl, rfl⟩
      · cases hc
    | tStart | tAdvTags | tAdvField | tAfter =>
      cases k with
      | zero =>
        simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc; exact ⟨rfl, rfl, rfl⟩
      | succ k => simp [DNode.children] at hc
    | _ => simp [DNode.rule] at hr

/-- lem:inversion, the output slots of T-LetRegion (region-allocation
extension): the conclusion's outputs are its body premise's, masked at the
node's region `R` (its key `R.ε`): `A''∖R`, `N''`, and `U''` without its
members at `R`. -/
theorem lem_inversion_outputs_region (n : DNode DD FD) (hr : n.rule = .tRegion) {c : DNode DD FD}
    (hc : c ∈ n.children) {k : Pos} (hk : n.key = some k) :
    n.outA = c.outA.remove k.region ∧ n.outN = c.outN ∧
      n.outU = {l | l ∈ c.outU ∧ l.pos.region ≠ k.region} := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D <;> simp only [DNode.rule, reduceCtorEq] at hr
    simp only [DNode.children, List.mem_singleton] at hc
    subst hc
    simp only [DNode.key, Option.some.injEq] at hk
    subst hk
    exact ⟨rfl, rfl, rfl⟩

end SoCal
