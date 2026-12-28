/-
cor:claim-removal-nominated, cor:claim-removal-first and
cor:claim-removal-reader-first: the first consumption of a consumable value
along a branch.
-/
import SoCal.Results.NonReintro

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem BoundaryU_child {E : DNode DD FD} {a : List ℕ} {n c : DNode DD FD} (hn : E.subAt a = some n)
    {k : ℕ} (hc : n.children[k]? = some c) (s : Bool) :
    BoundaryU E (a ++ [k], s) = if s then c.outU else c.inU :=
  BoundaryU_at ((E.subAt_append a k n hn).trans hc) s

/-- Along an edge of `◁`, a member leaves `U` only across a
T-DataConstructor instance consuming it, or across a T-LetRegion's conclusion
masking it (then it is the root of the node's region).
The second alternative is T-LetRegion's, a second exit from `U`. -/
theorem FlowEdge.consume_step {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v) {l : Loc}
    (hl : l ∈ BoundaryU E u) (hl' : l ∉ BoundaryU E v) :
    (∃ a n, E.subAt a = some n ∧ n.rule = .tData ∧ u = (a, false) ∧ v = (a, true) ∧
      l ∈ n.inU ∧ l ∉ n.outU) ∨
    (∃ a n, E.subAt a = some n ∧ n.rule = .tRegion ∧ n.key = some l.pos ∧ u = (a ++ [0], true) ∧
      v = (a, true)) := by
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
      | tData => exact Or.inl ⟨a, _, hn, rfl, rfl, rfl, hl, hl'⟩
      | tVar => exact absurd hl hl'
      | tLoc => exact absurd hl hl'
      | tApp => exact absurd (Or.inl hl) hl'
      | _ => simp [DNode.rule] at hr
  · -- into a continuation premise
    exfalso
    cases n with
    | p Θ J D =>
      cases D
      simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'
      exact hl' hl
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr <;>
        (simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'; exact hl' hl)
  · -- a continuation premise's output is the rule's (T-LetRegion's masked)
    cases n with
    | p Θ J D =>
      exfalso
      cases D
      simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'; exact hl' hl
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      case tRegion R τ e t hfresh hne hNR hUR hdom D =>
        simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ D) rfl] at hl hl'
        simp only [if_true, DNode.outU] at hl hl'
        have hR : l.pos.region = R := by by_contra h; exact hl' ⟨hl, h⟩
        refine Or.inr ⟨a, _, hn, rfl, ?_, rfl, rfl⟩
        show some (⟨R, []⟩ : Pos) = some l.pos
        have e : l.pos = ⟨R, []⟩ := by
          have hp := hUR _ hl hR
          obtain ⟨a', r, π⟩ := l; simp only at hR hp ⊢; rw [hR, hp]
        rw [e]
      all_goals exfalso
      all_goals (simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'
                 exact hl' hl)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      simp only [BoundaryU_at hn, BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl hl'; exact hl' hl
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryU_child hn (k := 0) (c := .e _ _ _) rfl] at hl
      rw [BoundaryU_child hn (k := 1) (c := .e _ _ _) rfl] at hl'
      exact hl' (by simpa [DNode.outU, DNode.inU] using hl)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      simp only [BoundaryU_at hn, BoundaryU_child hn (k := 1) (c := .e _ _ _) rfl] at hl hl'; exact hl' hl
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
      · cases hc; exact hl' hl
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
      · cases hc; exact hl' hl
      · cases hc

/-- `β` contains a T-DataConstructor `C` (at address `c`) consuming `l`:
`In(C), Out(C) ∈ β`, `l` in `C`'s input `U`, not in its output — the
consumer lem:claim-removal-branch produces. -/
def ConsumesOn (E : DNode DD FD) (β : Set Boundary) (l : Loc) (c : List ℕ) : Prop :=
  ∃ C, E.subAt c = some C ∧ C.rule = .tData ∧ (c, false) ∈ β ∧ (c, true) ∈ β ∧
    l ∈ C.inU ∧ l ∉ C.outU

/-- The shared content of cor:claim-removal-first and
cor:claim-removal-reader-first: from a branch boundary `b` holding `l` in
`U` (and `l ∉ U(Out(E))`), the consumers of `l` on `β` at or after `b` have a
`⪯`-least input boundary `In(C)`, and `l ∈ U(c)` at every boundary `c ∈ β`
with `b ⪯ c ⪯ In(C)`. -/
theorem first_consumer (E : DNode DD FD) (hcc : E.CC) {β : Set Boundary} (hβ : IsBranch E β)
    {b : Boundary} (hb : b ∈ β) {l : Loc} (hl : l ∈ BoundaryU E b) (hout : l ∉ BoundaryU E ([], true))
    (hreg : (E.theta l.pos.region).isSome ∨ l.pos.path ≠ []) :
    ∃ c, ConsumesOn E β l c ∧ FlowLe E b (c, false) ∧
      (∀ c', ConsumesOn E β l c' → FlowLe E b (c', false) → FlowLe E (c, false) (c', false)) ∧
      ∀ d ∈ β, FlowLe E b d → FlowLe E d (c, false) → l ∈ BoundaryU E d := by
  let S : Set Boundary := {s | ∃ c', ConsumesOn E β l c' ∧ FlowLe E b (c', false) ∧ s = (c', false)}
  have hSβ : S ⊆ β := by rintro _ ⟨c', ⟨C, -, -, hin, -⟩, -, rfl⟩; exact hin
  have hwf : Set.WellFoundedOn (Boundaries E) (Relation.TransGen (FlowEdge E)) :=
    Set.Finite.wellFoundedOn (Boundaries_finite E)
  -- `S` is nonempty (lem:claim-removal-branch)
  obtain ⟨c₀, C₀, hC₀, hr₀, hi₀, ho₀, hl₀, hl₀', hb₀⟩ := lem_claim_removal_branch_dom E hcc hl hout hreg β hβ hb
  have hS₀ : ((c₀, false) : Boundary) ∈ S := ⟨c₀, ⟨C₀, hC₀, hr₀, hi₀, ho₀, hl₀, hl₀'⟩, hb₀, rfl⟩
  -- a minimal member
  have hmin : ∀ s ∈ Boundaries E, s ∈ S → ∃ m ∈ S, ∀ s' ∈ S, ¬ Relation.TransGen (FlowEdge E) s' m := by
    intro s hs
    refine hwf.induction hs (P := fun s => s ∈ S → ∃ m ∈ S, ∀ s' ∈ S, ¬ Relation.TransGen (FlowEdge E) s' m) ?_
    intro y _ ih hy
    by_cases h : ∃ s' ∈ S, Relation.TransGen (FlowEdge E) s' y
    · obtain ⟨s', hs', hs'y⟩ := h
      exact ih s' (hβ.1 (hSβ hs')) hs'y hs'
    · exact ⟨y, hy, fun s' hs' h' => h ⟨s', hs', h'⟩⟩
  obtain ⟨m, ⟨c, hcons, hbc, rfl⟩, hm⟩ := hmin _ (hβ.1 (hSβ hS₀)) hS₀
  -- least: the members of `S` lie on one branch, so are comparable
  have hleast : ∀ c', ConsumesOn E β l c' → FlowLe E b (c', false) → FlowLe E (c, false) (c', false) := by
    intro c' hc' hbc'
    have hc'β := hSβ ⟨c', hc', hbc', rfl⟩
    rcases hβ.2.1 _ (hSβ ⟨c, hcons, hbc, rfl⟩) _ hc'β with h | h
    · exact h
    · by_cases he : ((c', false) : Boundary) = (c, false)
      · rw [he]; exact .refl
      · exact absurd (rtg_ne_transGen h he) (hm _ ⟨c', hc', hbc', rfl⟩)
  refine ⟨c, hcons, hbc, hleast, ?_⟩
  -- continuity, along the branch's predecessors
  intro d hd
  refine hwf.induction (hβ.1 hd)
    (P := fun d => d ∈ β → FlowLe E b d → FlowLe E d (c, false) → l ∈ BoundaryU E d) ?_ hd
  intro d _ ih hd hbd hdc
  by_cases hbd' : b = d
  · subst hbd'; exact hl
  obtain ⟨d', hd'β, hbd'', hd'd⟩ := hβ.pred_mem hb hd hbd hbd'
  have hl' := ih d' (hβ.1 hd'β) (.single hd'd) hd'β hbd'' (hdc.head hd'd)
  by_contra hno
  obtain ⟨a, n, hn, hr, rfl, rfl, hin, hnot⟩ | ⟨a, n, hn, hr, hk, -, -⟩ := hd'd.consume_step hl' hno
  swap
  · -- a masking exit is only at the root of a region bound inside `E`
    rcases hreg with hreg | hreg
    · have h₁ := DNode.tRegion_key_fresh hr hk
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hreg
      rw [DNode.subAt_theta_ext hn _ _ hτ] at h₁; cases h₁
    · exact absurd (DNode.tRegion_key_root hr hk) hreg
  -- a consumer strictly between `b` and `In(C)` would precede the least one
  have hca := hleast a ⟨n, hn, hr, hd'β, hd, hin, hnot⟩ hbd''
  have hac : FlowLe E (a, false) (c, false) := hdc.head hd'd
  have he := FlowLe.antisymm hca hac
  rw [he] at hdc
  exact flow_acyclic E _ (Relation.TransGen.head' hd'd hdc)

/-- The two introducing rules put their own location in their output `U`
(lem:claim-removal's account of T-DataConstructor and T-App). -/
theorem DNode.resLoc_outU (n : DNode DD FD) (hr : n.rule = .tData ∨ n.rule = .tApp) :
    n.resLoc ∈ n.outU := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hr <;> simp [DNode.resLoc, DNode.outU]

/-- cor:claim-removal-nominated (Removal after an introducing rule). Let `E` be
clause-complete, `B` (at address `p`) a T-DataConstructor of `E` at
destination `l = L_u^ρ` or a T-App of `E` at output location `l`, with
`l ∉ U(Out(E))`, and `β` a branch of `E` containing `In(B)`. Then `β` contains
a T-DataConstructor `C` consuming `l`, with `Out(B) ⪯ In(C)`.
`l`'s region is asked to be in `E`'s own `Θ`, or `l` to be no root (`hreg`);
otherwise `l` may leave `U` at a T-LetRegion's conclusion (masking, which
removes only roots of the node's own region, bound inside `E`), not at a
T-DataConstructor. -/
theorem cor_claim_removal_nominated (E : DNode DD FD) (hcc : E.CC) {p : List ℕ} {B : DNode DD FD}
    (hB : E.subAt p = some B) (hr : B.rule = .tData ∨ B.rule = .tApp) {l : Loc} (hlB : l = B.resLoc)
    (hout : l ∉ BoundaryU E ([], true)) (hreg : (E.theta l.pos.region).isSome ∨ l.pos.path ≠ []) {β : Set Boundary}
    (hβ : IsBranch E β) (hin : (p, false) ∈ β) :
    ∃ c, ConsumesOn E β l c ∧ FlowLe E (p, true) (c, false) := by
  have hnv : ¬ E.IsValuePremiseAt p := (hβ.1 hin).2
  have hpo : (p, true) ∈ β := hβ.out_mem hcc hB hnv hin (InSubtree.self p false)
  have hl : l ∈ BoundaryU E (p, true) := by
    rw [BoundaryU_at hB]; simpa [hlB] using B.resLoc_outU hr
  obtain ⟨c, C, hC, hrC, hi, ho, hlC, hlC', hle⟩ := lem_claim_removal_branch_dom E hcc hl hout hreg β hβ hpo
  exact ⟨c, ⟨C, hC, hrC, hi, ho, hlC, hlC'⟩, hle⟩

/-- cor:claim-removal-first (First consumption after introduction). In the
setting of cor:claim-removal-nominated, the set `S` of input boundaries
`In(C')` of T-DataConstructors `C'` on `β` consuming `l` with
`Out(B) ⪯ In(C')` has a `⪯`-least element `In(C)` (`C = first_β(l, B)`), and
`l ∈ U(c)` for every `c ∈ β` with `Out(B) ⪯ c ⪯ In(C)`.
`hreg` is asked as in cor:claim-removal-nominated. -/
theorem cor_claim_removal_first (E : DNode DD FD) (hcc : E.CC) {p : List ℕ} {B : DNode DD FD}
    (hB : E.subAt p = some B) (hr : B.rule = .tData ∨ B.rule = .tApp) {l : Loc} (hlB : l = B.resLoc)
    (hout : l ∉ BoundaryU E ([], true)) (hreg : (E.theta l.pos.region).isSome ∨ l.pos.path ≠ []) {β : Set Boundary}
    (hβ : IsBranch E β) (hin : (p, false) ∈ β) :
    ∃ c, ConsumesOn E β l c ∧ FlowLe E (p, true) (c, false) ∧
      (∀ c', ConsumesOn E β l c' → FlowLe E (p, true) (c', false) → FlowLe E (c, false) (c', false)) ∧
      ∀ d ∈ β, FlowLe E (p, true) d → FlowLe E d (c, false) → l ∈ BoundaryU E d := by
  have hnv : ¬ E.IsValuePremiseAt p := (hβ.1 hin).2
  have hpo : (p, true) ∈ β := hβ.out_mem hcc hB hnv hin (InSubtree.self p false)
  have hl : l ∈ BoundaryU E (p, true) := by
    rw [BoundaryU_at hB]; simpa [hlB] using B.resLoc_outU hr
  exact first_consumer E hcc hβ hpo hl hout hreg

/-- cor:claim-removal-reader-first (First consumption after a read boundary).
Let `E` be clause-complete, `b` a boundary of `E`, `l = L_u^ρ` with
`l ∈ U(b)` and `l ∉ U(Out(E))`, and `β` a branch with `b ∈ β`. The set `S` of
input boundaries `In(C')` of T-DataConstructors `C'` on `β` consuming `l` with
`b ⪯ In(C')` has a `⪯`-least element `In(C)` (`C = first_β(l, b)`), and
`l ∈ U(c)` for every `c ∈ β` with `b ⪯ c ⪯ In(C)`.
`hreg` is asked as in cor:claim-removal-nominated. -/
theorem cor_claim_removal_reader_first (E : DNode DD FD) (hcc : E.CC) {b : Boundary} {l : Loc}
    (hl : l ∈ BoundaryU E b) (hout : l ∉ BoundaryU E ([], true)) (hreg : (E.theta l.pos.region).isSome ∨ l.pos.path ≠ [])
    {β : Set Boundary} (hβ : IsBranch E β) (hb : b ∈ β) :
    ∃ c, ConsumesOn E β l c ∧ FlowLe E b (c, false) ∧
      (∀ c', ConsumesOn E β l c' → FlowLe E b (c', false) → FlowLe E (c, false) (c', false)) ∧
      ∀ d ∈ β, FlowLe E b d → FlowLe E d (c, false) → l ∈ BoundaryU E d :=
  first_consumer E hcc hβ hb hl hout hreg

end SoCal
