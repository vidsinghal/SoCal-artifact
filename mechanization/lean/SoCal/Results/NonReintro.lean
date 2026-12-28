/-
lem:nonreintro: a pending location absent at a branch boundary stays absent
while its atom stays present in the static components.
-/
import SoCal.Results.ClaimBranch
import SoCal.Results.Nursery
import SoCal.Results.StoreBasics
import Mathlib.Order.WellFoundedSet

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### A derivation has finitely many addresses -/

theorem DNode.addrs_finite_of_children (n : DNode DD FD)
    (h : ∀ c ∈ n.children, {a | (c.subAt a).isSome}.Finite) : {a | (n.subAt a).isSome}.Finite := by
  have hsub : {a | (n.subAt a).isSome} ⊆
      {[]} ∪ ⋃ (i : Fin n.children.length), (List.cons i.1) '' {a | (n.children[i].subAt a).isSome} := by
    intro a ha
    cases a with
    | nil => exact Or.inl rfl
    | cons i a =>
      simp only [Set.mem_ofPred_eq, DNode.subAt] at ha
      cases hc : n.children[i]? with
      | none => simp [hc] at ha
      | some c =>
        rw [hc, Option.bind_some] at ha
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
        exact Or.inr (Set.mem_iUnion.2 ⟨⟨i, hi⟩, a, ha, rfl⟩)
  refine Set.Finite.subset (Set.finite_singleton _ |>.union (Set.finite_iUnion fun i => ?_)) hsub
  exact (h _ (List.getElem_mem _)).image _

theorem DNode.addrs_finite (n : DNode DD FD) : {a | (n.subAt a).isSome}.Finite := by
  have key : (∀ Θ J (D : HasType DD FD Θ J), {a | ((DNode.e _ J D).subAt a).isSome}.Finite) ∧
      (∀ Θ J (D : PatType DD FD Θ J), {a | ((DNode.p _ J D).subAt a).isSome}.Finite) := by
    refine ⟨fun Θ J D => ?_, fun Θ J D => ?_⟩
    all_goals
    first
    | refine HasType.rec
        (motive_1 := fun Θ J D => {a | ((DNode.e _ J D).subAt a).isSome}.Finite)
        (motive_2 := fun Θ J D => {a | ((DNode.p _ J D).subAt a).isSome}.Finite)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D
    | refine PatType.rec
        (motive_1 := fun Θ J D => {a | ((DNode.e _ J D).subAt a).isSome}.Finite)
        (motive_2 := fun Θ J D => {a | ((DNode.p _ J D).subAt a).isSome}.Finite)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D
    all_goals
      intros
      apply DNode.addrs_finite_of_children
      simp only [DNode.children, List.mem_cons, List.mem_append, List.mem_ofFn, List.not_mem_nil,
        or_false, forall_eq, forall_exists_index, forall_apply_eq_imp_iff, or_imp,
        forall_and, false_imp_iff, implies_true]
      try exact ⟨by assumption, by assumption⟩
      try assumption
  cases n with
  | e Θ J D => exact key.1 Θ J D
  | p Θ J D => exact key.2 Θ J D

theorem Boundaries_finite (E : DNode DD FD) : (Boundaries E).Finite := by
  refine ((E.addrs_finite.image (fun a => (a, false))).union
    (E.addrs_finite.image (fun a => (a, true)))).subset ?_
  rintro ⟨a, s⟩ ⟨h, -⟩
  cases s
  · exact Or.inl ⟨a, h, rfl⟩
  · exact Or.inr ⟨a, h, rfl⟩

/-! ### Edges land on boundaries -/

theorem DNode.children_ne_nil_of_rule (n : DNode DD FD)
    (h : n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter, .tPat, .tLet, .tCase]) :
    n.children ≠ [] := by
  cases n with
  | e Θ J D => cases D <;> simp [DNode.rule, DNode.children] at h ⊢
  | p Θ J D => cases D; simp [DNode.children]

theorem DNode.children_len_unary (n : DNode DD FD)
    (h : n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter, .tPat]) : n.children.length = 1 := by
  cases n with
  | e Θ J D => cases D <;> simp [DNode.rule, DNode.children] at h ⊢
  | p Θ J D => cases D; simp [DNode.children]

theorem DNode.children_len_let (n : DNode DD FD) (h : n.rule = .tLet) : n.children.length = 2 := by
  cases n with
  | e Θ J D => cases D <;> simp [DNode.rule, DNode.children] at h ⊢
  | p Θ J D => cases D; simp [DNode.rule] at h

private theorem self_bdry {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hc : n.children ≠ []) (s : Bool) : (a, s) ∈ Boundaries E :=
  ⟨by simp [hn], fun hv => hc (DNode.children_of_valuePremise hn hv)⟩

private theorem child_bdry {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    {k : ℕ} (hk : k < n.children.length)
    (hr : n.rule ≠ .tData ∧ n.rule ≠ .tApp ∧ (n.rule = .tCase → k ≠ 0)) (s : Bool) :
    (a ++ [k], s) ∈ Boundaries E :=
  ⟨by simp [E.subAt_append a k n hn, List.getElem?_eq_getElem hk], not_valuePremise_child hn hr⟩

/-- The target of an edge of `◁` is a boundary. -/
theorem FlowEdge.target_mem {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v) :
    v ∈ Boundaries E := by
  obtain ⟨a, n, hn, h⟩ := he
  rcases h with ⟨hr, hnv, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, hkl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact ⟨by simp [hn], hnv⟩
  · refine child_bdry hn (by rw [n.children_len_unary hr]; omega) ?_ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> simp [h]
  · refine self_bdry hn (n.children_ne_nil_of_rule ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  · exact child_bdry hn (by rw [n.children_len_let hr]; omega) (by simp [hr]) _
  · exact child_bdry hn (by rw [n.children_len_let hr]; omega) (by simp [hr]) _
  · exact self_bdry hn (n.children_ne_nil_of_rule (by simp [hr])) _
  · exact child_bdry hn hkl (by simp [hr]; omega) _
  · exact self_bdry hn (n.children_ne_nil_of_rule (by simp [hr])) _

/-! ### The pending-location set along an edge -/

/-- The pending-location set at a boundary. -/
def BoundaryN (E : DNode DD FD) (b : Boundary) : LocSet :=
  match E.subAt b.1 with
  | some n => if b.2 then n.outN else n.inN
  | none => ∅

theorem BoundaryN_at {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (s : Bool) :
    BoundaryN E (a, s) = if s then n.outN else n.inN := by
  simp [BoundaryN, hn]

theorem BoundaryN_child {E : DNode DD FD} {a : List ℕ} {n c : DNode DD FD} (hn : E.subAt a = some n)
    {k : ℕ} (hc : n.children[k]? = some c) (s : Bool) :
    BoundaryN E (a ++ [k], s) = if s then c.outN else c.inN :=
  BoundaryN_at ((E.subAt_append a k n hn).trans hc) s

/-- An atom fresh for the six static components on one side of a node:
`Γ;Σ;C;A;N;U` at `In` (`s = false`), `Γ;Σ;C;A';N';U'` at `Out`. -/
def DNode.AtomFresh (a : Atom) : DNode DD FD → Bool → Prop
  | .e _ J _, false => AtomFreshEnvs a J.Γ J.Sg J.C J.A J.N J.U
  | .e _ J _, true => AtomFreshEnvs a J.Γ J.Sg J.C J.A' J.N' J.U'
  | .p _ J _, false => AtomFreshEnvs a J.Γ J.Sg J.C J.A J.N J.U
  | .p _ J _, true => AtomFreshEnvs a J.Γ J.Sg J.C J.A' J.N' J.U'

/-- A location built on atom `a` occurs in one of the six static components at
boundary `b`. -/
def BoundaryHasAtom (E : DNode DD FD) (b : Boundary) (a : Atom) : Prop :=
  match E.subAt b.1 with
  | some n => ¬ n.AtomFresh a b.2
  | none => False

theorem BoundaryHasAtom_at {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (s : Bool) (L : Atom) : BoundaryHasAtom E (a, s) L ↔ ¬ n.AtomFresh L s := by
  simp [BoundaryHasAtom, hn]

/-- The one-step content of lem:nonreintro: along an edge of `◁`, a location
enters the pending-location set only at a `letloc` rule's own entry, bound on
the atom that rule binds (lem:nursery (1)); that rule's freshness premise
(lem:pinned) excludes it when the atom occurs in the six components at the
edge's source. -/
theorem FlowEdge.pending_step {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v) {x : Loc}
    (hx : x ∉ BoundaryN E u) (hat : BoundaryHasAtom E u x.atom) : x ∉ BoundaryN E v := by
  obtain ⟨a, n, hn, h⟩ := he
  rcases h with ⟨hr, hnv, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, hkl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · -- a leaf: the output pending set is within the input's
    rw [BoundaryN_at hn] at hx ⊢
    simp only [Bool.false_eq_true, ite_false, ite_true] at hx ⊢
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr <;> simp only [DNode.outN, DNode.inN] at hx ⊢
      · exact hx
      · exact hx
      · exact fun h => hx h.1.1.1
      · exact fun h => hx h.1
  · -- into a continuation premise
    rw [BoundaryHasAtom_at hn] at hat
    cases n with
    | p Θ J D =>
      cases D
      rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at *
      exact hx
    | e Θ J D =>
      cases D with
      | tRegion =>
        rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at *
        exact hx
      | tStart Γ Sg C A N U A'' N'' U' L R₀ τ e t hA₀ hτ hfresh hN'' hres D =>
        rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inN, DNode.AtomFresh] at hx hat ⊢
        rintro (h | ⟨hxa, -⟩)
        · exact hx h
        · exact hat (hxa ▸ hfresh)
      | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρb K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
          hothers hfresh hN'' hres hF D =>
        rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inN, DNode.AtomFresh] at hx hat ⊢
        rintro ⟨h | ⟨hxa, -⟩, -⟩
        · exact hx h
        · exact hat (hxa ▸ hfresh)
      | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρb K j τ' F e t hA hN hS hU hty hchain hfresh hN''
          hres hF D =>
        rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inN, DNode.AtomFresh] at hx hat ⊢
        rintro (h | h)
        · exact hx h
        · rw [Set.mem_singleton_iff] at h; subst h; exact hat hfresh
      | tAfter Γ Sg C A N U A'' N'' U' L L' ρb τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
          hN'' hres hF D =>
        rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inN, DNode.AtomFresh] at hx hat ⊢
        rintro (h | ⟨hxa, -⟩)
        · exact hx h
        · exact hat (hxa ▸ hfresh)
      | _ => simp [DNode.rule] at hr
  · -- a continuation premise's output is the rule's
    cases n with
    | p Θ J D =>
      cases D
      rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hx
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr <;>
        (rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hx)
  · -- T-Let: into the first premise
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hx
  · -- T-Let: first premise's output to the second's input
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hx
      rw [BoundaryN_child hn (k := 1) (c := .e _ _ _) rfl]
      simpa [DNode.outN, DNode.inN] using hx
  · -- T-Let: the second premise's output
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryN_at hn, BoundaryN_child hn (k := 1) (c := .e _ _ _) rfl] at *; exact hx
  · -- T-Case: into a clause
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryN_at hn, BoundaryN_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hx
      · cases hc
  · -- T-Case: a clause's output is the rule's
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryN_at hn, BoundaryN_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hx
      · cases hc

/-! ### Predecessors on a branch -/

theorem rtg_ne_transGen {α : Type} {r : α → α → Prop} {x y : α} (h : Relation.ReflTransGen r x y)
    (hne : x ≠ y) : Relation.TransGen r x y := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hxz, hzy⟩
  · exact absurd rfl hne
  · exact Relation.TransGen.head' hxz hzy

instance flowLt_strictOrder (E : DNode DD FD) : IsStrictOrder Boundary (Relation.TransGen (FlowEdge E)) where
  irrefl := flow_acyclic E
  trans := fun _ _ _ => Relation.TransGen.trans

/-- The strictly-above order, a strict order on boundaries. -/
def FlowGt (E : DNode DD FD) (x y : Boundary) : Prop := Relation.TransGen (FlowEdge E) y x

instance flowGt_strictOrder (E : DNode DD FD) : IsStrictOrder Boundary (FlowGt E) where
  irrefl := fun b => flow_acyclic E b
  trans := fun _ _ _ h₁ h₂ => Relation.TransGen.trans h₂ h₁

/-- A member `c` of a branch strictly after another member `b` has an
immediate predecessor on the branch at or after `b`. -/
theorem IsBranch.pred_mem {E : DNode DD FD} {β : Set Boundary} (hβ : IsBranch E β) {b c : Boundary}
    (hb : b ∈ β) (hc : c ∈ β) (hbc : FlowLe E b c) (hne : b ≠ c) :
    ∃ c' ∈ β, FlowLe E b c' ∧ FlowEdge E c' c := by
  let S : Set Boundary := {d | d ∈ β ∧ FlowLe E b d ∧ Relation.TransGen (FlowEdge E) d c}
  have hSB : S ⊆ Boundaries E := fun d hd => hβ.1 hd.1
  -- a maximal member of `S`
  have hwf : Set.WellFoundedOn (Boundaries E) (FlowGt E) := Set.Finite.wellFoundedOn (Boundaries_finite E)
  have hmax : ∀ d ∈ Boundaries E, d ∈ S → ∃ m ∈ S, ∀ d' ∈ S, ¬ Relation.TransGen (FlowEdge E) m d' := by
    intro d hd
    refine hwf.induction hd (P := fun d => d ∈ S → ∃ m ∈ S, ∀ d' ∈ S, ¬ Relation.TransGen (FlowEdge E) m d') ?_
    intro y _ ih hy
    by_cases h : ∃ d' ∈ S, Relation.TransGen (FlowEdge E) y d'
    · obtain ⟨d', hd', hyd'⟩ := h
      exact ih d' (hSB hd') hyd' hd'
    · exact ⟨y, hy, fun d' hd' hyd' => h ⟨d', hd', hyd'⟩⟩
  have hbS : b ∈ S := ⟨hb, .refl, rtg_ne_transGen hbc hne⟩
  obtain ⟨m, ⟨hmβ, hbm, hmc⟩, hm⟩ := hmax b (hβ.1 hb) hbS
  obtain ⟨z, hmz, hzc⟩ := Relation.TransGen.head'_iff.1 hmc
  -- the successor `z` of `m` on the way to `c` lies on the branch
  have hzβ : z ∈ β := by
    refine hβ.mem_of_comparable hmz.target_mem fun w hw => ?_
    rcases hβ.2.1 w hw m hmβ with hwm | hmw
    · exact Or.inr (hwm.tail hmz)
    · rcases hβ.2.1 w hw c hc with hwc | hcw
      · by_cases hwc' : w = c
        · subst hwc'; exact Or.inl hzc
        by_cases hmw' : m = w
        · subst hmw'; exact Or.inr (.single hmz)
        exact absurd (rtg_ne_transGen hmw hmw')
          (hm w ⟨hw, hbm.trans hmw, rtg_ne_transGen hwc hwc'⟩)
      · exact Or.inl (hzc.trans hcw)
  by_cases hzc' : z = c
  · subst hzc'; exact ⟨m, hmβ, hbm, hmz⟩
  · exact absurd (Relation.TransGen.single hmz)
      (hm z ⟨hzβ, hbm.tail hmz, rtg_ne_transGen hzc hzc'⟩)

/-! ### lem:nonreintro -/

/-- lem:nonreintro (Non-reintroduction of a pending location). Let `E` be a
clause-complete derivation (of the expression judgment or of T-Pattern's
clause judgment), `β` a branch of `E`, `b, b' ∈ β` with `b ⪯ b'`, and
`x = L_x^{R.π} ∉ N(b)`. If a location built on `L_x` occurs in one of the six
static components at every boundary `c ∈ β` with `b ⪯ c ⪯ b'`, then
`x ∉ N(c)` for every such `c`. Clause-completeness, `b' ∈ β` and `b ⪯ b'` are
the document's hypotheses; the proof does not use them. -/
theorem lem_nonreintro (E : DNode DD FD) (_hcc : E.CC) {β : Set Boundary} (hβ : IsBranch E β)
    {b b' : Boundary} (hb : b ∈ β) (_hb' : b' ∈ β) (_hbb' : FlowLe E b b') {x : Loc}
    (hx : x ∉ BoundaryN E b)
    (hocc : ∀ c ∈ β, FlowLe E b c → FlowLe E c b' → BoundaryHasAtom E c x.atom) :
    ∀ c ∈ β, FlowLe E b c → FlowLe E c b' → x ∉ BoundaryN E c := by
  have hwf : Set.WellFoundedOn (Boundaries E) (Relation.TransGen (FlowEdge E)) :=
    Set.Finite.wellFoundedOn (Boundaries_finite E)
  intro c hc
  refine hwf.induction (hβ.1 hc)
    (P := fun c => c ∈ β → FlowLe E b c → FlowLe E c b' → x ∉ BoundaryN E c) ?_ hc
  intro c _ ih hc hbc hcb'
  by_cases hbc' : b = c
  · subst hbc'; exact hx
  obtain ⟨c', hc'β, hbc'', hc'c⟩ := hβ.pred_mem hb hc hbc hbc'
  have hc'b' : FlowLe E c' b' := hcb'.head hc'c
  exact hc'c.pending_step (ih c' (hβ.1 hc'β) (.single hc'c) hc'β hbc'' hc'b')
    (hocc c' hc'β hbc'' hc'b')

end SoCal
