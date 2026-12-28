/-
lem:root-atom-unbound: an atom on which D's root input
pending-location or consumable-value set holds a location, or which occurs in
D's root C, is bound by no `letloc` of D; for such an atom, pending membership
at any boundary is the root's, and absence persists along the flow order.
Collects the arguments of lem:claim-descends step A (`rootN_free`),
lem:claim-ascent Part B (`rootU_free`) and the root-`C` reading
(`freeAtom_of_rootC`, `free_pending_root`, `free_not_reenter`).
-/
import SoCal.Results.LivePrefix

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}
/-! ### Scope for the names a node's own term carries -/

/-- The atoms a node's own term names beyond its premises': a `letloc`'s
location expression, a T-DataConstructor's destination, a T-App's output
location. -/
def DNode.OwnNames (n : DNode DD FD) (x : Atom) : Prop :=
  (∃ l le, n.letlocEntry = some (l, le) ∧ x ∈ locAtoms le.locs) ∨
    ((n.rule = .tData ∨ n.rule = .tApp) ∧ x = n.resLoc.atom)

theorem DNode.OwnNames.subj {n : DNode DD FD} {x : Atom} (h : n.OwnNames x) : x ∈ n.subjAtoms := by
  rcases h with ⟨l, le, hle, hx⟩ | ⟨hr, rfl⟩
  · exact DNode.letloc_le_atoms hle hx
  · cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D with
      | tData => simp [DNode.subjAtoms, DNode.resLoc, Expr.atoms, locAtoms, Expr.locs]
      | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
          hlinks hsrcs hothers Dargs =>
        simp only [DNode.subjAtoms, DNode.resLoc, Expr.atoms, locAtoms, Expr.locs, List.map_append,
          List.mem_append, List.mem_map]
        exact Or.inl ⟨lout, List.mem_of_getElem? hout, rfl⟩
      | _ => simp [DNode.rule] at hr

theorem DNode.OwnNames.children {n : DNode DD FD} (hs : n.Scoped) {x : Atom} (h : n.OwnNames x) :
    ∀ c ∈ n.children, x ∉ c.boundList := by
  rcases h with ⟨l, le, hle, hx⟩ | ⟨hr, rfl⟩
  · exact fun c hc hy => (DNode.letloc_scope hs hle).2 c hc _ hy hx
  · cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D with
      | tData =>
        intro c hc
        simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
        rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [DNode.boundList, Expr.atomBinders]
      | tApp =>
        intro c hc
        simp only [DNode.children, List.mem_ofFn] at hc
        obtain ⟨k, rfl⟩ := hc
        simp [DNode.boundList, Expr.atomBinders]
      | _ => simp [DNode.rule] at hr

theorem DNode.OwnNames.not_self {n : DNode DD FD} (hs : n.Scoped) {b : Loc} (hb : n.binder = some b) :
    ¬ n.OwnNames b.atom := by
  obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
  rintro (⟨l, le', hle', hx⟩ | ⟨hr, -⟩)
  · rw [hle] at hle'
    simp only [Option.some.injEq, Prod.mk.injEq] at hle'
    obtain ⟨rfl, rfl⟩ := hle'
    exact (DNode.letloc_scope hs hle).1 hx
  · have := n.letlocEntry_rule hle
    rcases hr with h | h <;> rw [h] at this <;> simp at this

/-- Scope discipline for a node's own names: a node whose own term names an
atom a `letloc` `B` binds stands inside `B`'s continuation. -/
theorem DNode.scope_own : ∀ (a : List ℕ) (E B : DNode DD FD) {b : Loc}, E.Scoped →
    E.subAt a = some B → B.binder = some b →
    ∀ (a' : List ℕ) (B' : DNode DD FD), E.subAt a' = some B' → B'.OwnNames b.atom →
      ∃ r, a' = a ++ 0 :: r
  | [], E, B, b, hs, hB, hb, a', B', hB', hx => by
    simp only [DNode.subAt, Option.some.injEq] at hB; subst hB
    obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
    cases a' with
    | nil =>
      simp only [DNode.subAt, Option.some.injEq] at hB'; subst hB'
      exact absurd hx (DNode.OwnNames.not_self hs hb)
    | cons i r =>
      have hlen := E.children_len_unary (E.letlocEntry_rule hle)
      simp only [DNode.subAt, Option.bind_eq_some_iff] at hB'
      obtain ⟨c, hc, -⟩ := hB'
      have := (List.getElem?_eq_some_iff.1 hc).1
      exact ⟨r, by simp only [List.nil_append, List.cons.injEq, and_true]; omega⟩
  | i :: a, E, B, b, hs, hB, hb, a', B', hB', hx => by
    simp only [DNode.subAt, Option.bind_eq_some_iff] at hB
    obtain ⟨ci, hci, hB⟩ := hB
    have hxb : b.atom ∈ ci.boundList := DNode.binder_mem_bound a ci B hB hb
    cases a' with
    | nil =>
      simp only [DNode.subAt, Option.some.injEq] at hB'; subst hB'
      exact absurd hxb (DNode.OwnNames.children hs hx ci (List.mem_of_getElem? hci))
    | cons j r =>
      simp only [DNode.subAt, Option.bind_eq_some_iff] at hB'
      obtain ⟨cj, hcj, hB'⟩ := hB'
      by_cases hij : i = j
      · subst hij
        rw [hci] at hcj; cases hcj
        obtain ⟨r', hr'⟩ := DNode.scope_own a ci B (DNode.child_scoped hs (List.mem_of_getElem? hci)) hB hb
          r B' hB' hx
        exact ⟨r', by rw [hr']; rfl⟩
      · exact absurd (DNode.sub_subjAtoms r cj B' hB' _ hx.subj) (DNode.sibling_scope hs hij hci hcj hxb)

/-! ### Step A: an atom pending at `D`'s input is bound by no `letloc` -/

/-- A node inside a `letloc`'s continuation cannot remove a location from `N`
along an edge ending at or before that `letloc`'s input. -/
theorem inside_before_absurd (E : DNode DD FD) (hcc : E.CC) {aB : List ℕ} {B : DNode DD FD}
    (hB : E.subAt aB = some B) (hlet : B.rule ∈ [.tStart, .tAdvTags, .tAdvField, .tAfter]) {r : List ℕ}
    {n : DNode DD FD} (hn : E.subAt (aB ++ 0 :: r) = some n) (hnv : ¬ E.IsValuePremiseAt (aB ++ 0 :: r))
    {v : Boundary} (he : FlowEdge E (aB ++ 0 :: r, false) v) (hv : FlowLe E v (aB, false)) : False := by
  have hedge : FlowEdge E (aB, false) (aB ++ [0], false) :=
    ⟨aB, B, hB, Or.inr (Or.inl ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hlet ⊢; tauto,
      Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hn' : E.subAt (aB ++ [0] ++ r) = some n := by simpa using hn
  have hfl := (flow_below E hcc r n hn' (by simpa using hnv)).1
  have hin : FlowLe E (aB, false) (aB ++ 0 :: r, false) := by
    have h := (Relation.ReflTransGen.single hedge).trans hfl
    rw [List.append_assoc, List.singleton_append] at h
    exact h
  exact flow_acyclic E _ (Relation.TransGen.head' he (hv.trans hin))

/-- lem:claim-descends, step A: a location atom with a
location in `E`'s input `N` is bound by no `letloc` of `E`. Its location would
leave `N` before the binder's input (freshness), at one of lem:nursery-exit's
four forms; each names the atom in the removing rule's own term, or reads an
entry that is the root `C`'s (against freshness) or a `letloc`'s naming the
atom, and scope puts that rule inside the binder's continuation. -/
theorem rootN_free (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {x : Loc} (hx : x ∈ E.inN) : FreeAtom E x.atom := by
  rintro ⟨aB, B, b, hB, hb, hba⟩
  obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
  have hfr := B.letlocEntry_atomFresh hle
  have hlet := B.letlocEntry_rule hle
  have hlet' : B.rule ∈ [.tStart, .tAdvTags, .tAdvField, .tAfter] := by
    have := DNode.binder_mem_own hb
    cases B with
    | p Θ J D => cases D; simp [DNode.binder] at hb
    | e Θ J D => cases D <;> simp_all [DNode.binder, DNode.rule, DNode.letlocEntry]
  have hBnv : ¬ E.IsValuePremiseAt aB := fun hv => by
    rcases DNode.rule_of_valuePremise hB hv with h | h <;> rw [h] at hlet' <;> simp at hlet'
  have hBb : ((aB, false) : Boundary) ∈ Boundaries E := ⟨by simp [hB], hBnv⟩
  have h0 : x ∈ BoundaryN E ([], false) := by rw [BoundaryN_at (rfl : E.subAt [] = some E)]; exact hx
  have h1 : x ∉ BoundaryN E (aB, false) := by
    rw [BoundaryN_at hB]; exact hfr.not_inN hba.symm
  obtain ⟨u', v', -, he, hv, hu, hv'⟩ := (flow_sandwich E hcc _ hBb).1.pending_leaves h0 h1
  obtain ⟨a₀, n, hn, rfl, hrem⟩ := he.pending_exit hu hv'
  have hnnv : ¬ E.IsValuePremiseAt a₀ := fun hvp => by
    have := hrem.rule
    rcases DNode.rule_of_valuePremise hn hvp with h | h <;> rw [h] at this <;> simp at this
  -- a rule whose own names include the atom stands inside `B`'s continuation
  have own : n.OwnNames b.atom → False := fun ho => by
    obtain ⟨r, rfl⟩ := DNode.scope_own aB E B hsc hB hb a₀ n hn ho
    exact inside_before_absurd E hcc hB hlet' hn hnnv he hv
  -- an entry the rule reads, keyed by or naming the atom
  have entry : ∀ (k : Loc) (e : LocExpr), n.inC k = some e →
      (k.atom = b.atom ∨ b.atom ∈ locAtoms e.locs) → False := by
    intro k e hk hk'
    rcases E.inC_decomp a₀ n hn k e hk with hroot | ⟨a₂, r, B₂, hca, hr, hB₂, hBe⟩
    · exact hfr.inC ⟨k, e, E.inC_mono aB B hB k e hroot, by rcases hk' with h | h; exact Or.inl h; exact Or.inr h⟩
    · -- the recording `letloc`, and the rule reading the entry, stand inside `B`'s continuation
      obtain ⟨r₂, hr₂⟩ : ∃ r₂, a₂ = aB ++ 0 :: r₂ ∨ a₂ = aB := by
        rcases hk' with h | h
        · have := DNode.binder_unique a₂ aB E B₂ B hnd hB₂ hB (DNode.letlocEntry_binder hBe) hb h
          exact ⟨[], Or.inr this⟩
        · obtain ⟨r₂, h₂⟩ := DNode.scope_own aB E B hsc hB hb a₂ B₂ hB₂ (Or.inl ⟨k, e, hBe, h⟩)
          exact ⟨r₂, Or.inl h₂⟩
      subst hca
      obtain ⟨r₃, hr₃⟩ : ∃ r₃, a₂ ++ r = aB ++ 0 :: r₃ := by
        rcases hr₂ with h2 | h2
        · exact ⟨r₂ ++ r, by rw [h2]; simp⟩
        · rw [h2] at hn ⊢
          obtain ⟨k₀, r'', rfl⟩ : ∃ k₀ r'', r = k₀ :: r'' := by
            cases r with
            | nil => exact absurd rfl hr
            | cons k₀ r'' => exact ⟨k₀, r'', rfl⟩
          have hlen := B.children_len_unary (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hlet' ⊢; tauto)
          rw [show aB ++ k₀ :: r'' = aB ++ [k₀] ++ r'' by simp, DNode.subAt_append_bind,
            E.subAt_append aB k₀ B hB] at hn
          cases hc : B.children[k₀]? with
          | none => simp [hc] at hn
          | some c₀ =>
            have := (List.getElem?_eq_some_iff.1 hc).1
            obtain rfl : k₀ = 0 := by omega
            exact ⟨r'', rfl⟩
      rw [hr₃] at hn hnnv he
      exact inside_before_absurd E hcc hB hlet' hn hnnv he hv
  cases n with
  | p Θ J D => cases D; simp [DNode.RemovesAs] at hrem
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
        hbelow hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.RemovesAs] at hrem
      rcases hrem with h | ⟨j, hj1, hj2, h⟩ | ⟨hat, -⟩
      · exact own (Or.inr ⟨Or.inl rfl, by rw [hba, h]; rfl⟩)
      · have hlt : j - 1 < τs.length := by have := numFactored_le τs τ; omega
        have hC := hfac j hj1 hj2 τs[j - 1] (List.getElem?_eq_getElem hlt)
        exact entry _ _ hC (Or.inl (by rw [hba, h]))
      · exact own (Or.inr ⟨Or.inl rfl, by rw [hba, hat]; rfl⟩)
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [DNode.RemovesAs] at hrem
      exact own (Or.inr ⟨Or.inr rfl, by rw [hba, hrem.1]; rfl⟩)
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
        hothers hfresh hN'' hres hF D =>
      simp only [DNode.RemovesAs] at hrem
      obtain ⟨hat, -⟩ := hrem
      have hroot' := hroot
      obtain ⟨-, -, k, ls, h0, hk, hlinks⟩ := hroot'
      cases k with
      | zero =>
        simp only at hk h0
        exact own (Or.inl ⟨_, _, rfl, by rw [hba, hat, ← h0, hk]; simp [LocExpr.locs, locAtoms]⟩)
      | succ k =>
        obtain ⟨K₁, k₁, t₁, hC⟩ := hlinks 1 le_rfl (by omega)
        simp only at hC h0
        exact entry _ _ hC (Or.inr (by rw [hba, hat, ← h0]; simp [LocExpr.locs, locAtoms]))
    | _ => simp [DNode.RemovesAs] at hrem
/-! ### Introduced locations and the depth-first rank (region-allocation extension) -/

/-- A property of some subderivation of a premise holds of some subderivation of
its conclusion. -/
theorem DNode.lift_child {P : DNode DD FD → Prop} {n c : DNode DD FD} (hc : c ∈ n.children)
    (h : ∃ a m, c.subAt a = some m ∧ P m) : ∃ a m, n.subAt a = some m ∧ P m := by
  obtain ⟨a, m, hm, hP⟩ := h
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  exact ⟨i :: a, m, by simp [DNode.subAt, List.getElem?_eq_getElem hi, hci, hm], hP⟩

/-- Every location a derivation introduces is the destination or call output
of one of its T-DataConstructor or T-App nodes. -/
theorem HasType.introduced_site {J : Judg} (D : HasType DD FD Θ J) :
    ∀ l ∈ D.introduced, ∃ a m, (DNode.e _ _ D).subAt a = some m ∧
      ((m.rule = .tData ∨ m.rule = .tApp) ∧ m.resLoc = l) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ l ∈ D.introduced, ∃ a m, (DNode.e _ _ D).subAt a = some m ∧
      ((m.rule = .tData ∨ m.rule = .tApp) ∧ m.resLoc = l))
    (motive_2 := fun Θ J D => ∀ l ∈ D.introduced, ∃ a m, (DNode.p _ _ D).subAt a = some m ∧
      ((m.rule = .tData ∨ m.rule = .tApp) ∧ m.resLoc = l)) ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags
    ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tLet =>
    intros; rename_i ih₁ ih₂ l hl
    rcases hl with hl | hl
    · exact DNode.lift_child (by simp [DNode.children]) (ih₁ l hl)
    · exact DNode.lift_child (by simp [DNode.children]) (ih₂ l hl)
  case tCase =>
    intros; rename_i ihp l hl
    obtain ⟨i, hl⟩ := Set.mem_iUnion.1 hl
    exact DNode.lift_child (by simp only [DNode.children, List.mem_cons, List.mem_ofFn]; exact Or.inr ⟨i, rfl⟩) (ihp i l hl)
  all_goals try (intros; rename_i ih l hl
                 exact DNode.lift_child (by simp [DNode.children]) (ih l hl))
  all_goals intros
  all_goals rename_i l hl
  all_goals simp only [HasType.introduced, Set.mem_singleton_iff] at hl
  all_goals first
    | exact absurd hl (Set.notMem_empty _)
    | (subst hl; exact ⟨[], _, rfl, by simp [DNode.rule], rfl⟩)

/-- Every location a node introduces is the destination or call output of one
of its T-DataConstructor or T-App subderivations. -/
theorem DNode.introduced_site (n : DNode DD FD) :
    ∀ l ∈ n.introduced, ∃ a m, n.subAt a = some m ∧
      ((m.rule = .tData ∨ m.rule = .tApp) ∧ m.resLoc = l) := by
  cases n with
  | e Θ J D => exact D.introduced_site
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs _ _ _ _ _ _ _ D =>
      exact fun l hl => DNode.lift_child (by simp [DNode.children]) (D.introduced_site l hl)

/-- In the depth-first rank, a node's `Out` comes after the `In` of every node
on its branch (an ancestor, itself, or a descendant). -/
theorem Boundary.key_in_lt_out {p q x y : List ℕ} (h : p ++ x = q ++ y) :
    Boundary.key (q, false) < Boundary.key (p, true) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, -⟩ | ⟨c', rfl, -⟩
  · cases a' with
    | nil => simpa [Boundary.key] using key_lt_of_prefix p _ _ [] [] Mark.bot_lt_top
    | cons i t =>
      simpa [Boundary.key] using key_lt_of_prefix p _ _ (t.map (fun i => ((i : WithTop ℕ) : Mark)) ++ [⊥]) [] (Mark.nat_lt_top i)
  · cases c' with
    | nil => simpa [Boundary.key] using key_lt_of_prefix q _ _ [] [] Mark.bot_lt_top
    | cons i t =>
      simpa [Boundary.key] using key_lt_of_prefix q _ _ [] (t.map (fun i => ((i : WithTop ℕ) : Mark)) ++ [⊤]) (Mark.bot_lt_nat i)

/-- Between two boundaries of `⪯`, a location in `U` at the first and not at
the second leaves along some edge between them. -/
theorem FlowLe.consumable_leaves {E : DNode DD FD} {u w : Boundary} (h : FlowLe E u w) {y : Loc}
    (hy : y ∈ BoundaryU E u) (hy' : y ∉ BoundaryU E w) :
    ∃ u' v', FlowLe E u u' ∧ FlowEdge E u' v' ∧ FlowLe E v' w ∧ y ∈ BoundaryU E u' ∧ y ∉ BoundaryU E v' := by
  induction h with
  | refl => exact absurd hy hy'
  | tail hc he ih =>
    rename_i c w
    by_cases hc' : y ∈ BoundaryU E c
    · exact ⟨c, w, hc, he, .refl, hc', hy'⟩
    · obtain ⟨u', v', h₁, h₂, h₃, h₄, h₅⟩ := ih hc'
      exact ⟨u', v', h₁, h₂, h₃.tail he, h₄, h₅⟩

/-- lem:claim-ascent, Part B: a location atom with a location
in `E`'s input `U` is bound by no `letloc` of `E`. Its location would leave `U`
before the binder's input (freshness), at a T-DataConstructor
(lem:claim-removal): at the factored-field site that rule names the atom, and at
the chain site it reads an entry keyed by the location, the root `C`'s (against
freshness) or the binder's own; either way scope or lem:cenv puts the rule
inside the binder's continuation. A T-LetRegion's exit masking the location
(region-allocation extension) needs the body to have introduced it (`R` is
fresh for the body's input `U`), at a node naming its atom: again inside the
binder's continuation, against the order. -/
theorem rootU_free (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {x : Loc} (hx : x ∈ E.inU) : FreeAtom E x.atom := by
  rintro ⟨aB, B, b, hB, hb, hba⟩
  obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
  have hfr := B.letlocEntry_atomFresh hle
  have hlet' : B.rule ∈ [.tStart, .tAdvTags, .tAdvField, .tAfter] := by
    cases B with
    | p Θ J D => cases D; simp [DNode.binder] at hb
    | e Θ J D => cases D <;> simp_all [DNode.binder, DNode.rule, DNode.letlocEntry]
  have hBnv : ¬ E.IsValuePremiseAt aB := fun hv => by
    rcases DNode.rule_of_valuePremise hB hv with h | h <;> rw [h] at hlet' <;> simp at hlet'
  have hBb : ((aB, false) : Boundary) ∈ Boundaries E := ⟨by simp [hB], hBnv⟩
  have h0 : x ∈ BoundaryU E ([], false) := by rw [BoundaryU_at (rfl : E.subAt [] = some E)]; exact hx
  have h1 : x ∉ BoundaryU E (aB, false) := by
    rw [BoundaryU_at hB]; simp only [Bool.false_eq_true, ite_false]
    exact fun h => hfr.inU ⟨x, h, hba.symm⟩
  obtain ⟨u', v', -, he, hv, hu, hv'⟩ := (flow_sandwich E hcc _ hBb).1.consumable_leaves h0 h1
  rcases he.consume_step hu hv' with ⟨a₀, n, hn, hrn, rfl, rfl, hin, hout⟩ |
    ⟨a₀, n, hn, hrn, hkey, rfl, rfl⟩
  case inr =>
    -- a T-LetRegion's exit masking the location (region-allocation extension): the
    -- location is not in the body's input `U` (freshness of `R`), so the body
    -- introduced it, at a T-DataConstructor or T-App naming its atom; scope puts
    -- that node inside the binder's continuation, which the order forbids
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hrn
    | e Θn J D =>
      cases D with
      | tRegion Γ Sg C A N U A'' N' U' R τ e t hdom hfresh Db hne hNR hUR =>
        simp only [DNode.key, Option.some.injEq] at hkey
        have hc : E.subAt (a₀ ++ [0]) = some (.e _ _ Db) :=
          (E.subAt_append a₀ 0 _ hn).trans (by simp [DNode.children])
        rw [BoundaryU_at hc] at hu
        simp only [ite_true] at hu
        have hccn := (lem_claim_removal_at E hcc a₀ _ hn).1
        have hccb : (DNode.e _ _ Db).CC :=
          (DNode.child_facts _ _ (by simp [DNode.children])).1 hccn
        rcases DNode.claim_out _ hccb x hu with h | h
        · exact hfresh.2.2.2.2.2 ⟨x, h, by rw [← hkey]⟩
        · obtain ⟨a₁, m, hm, hr, hres⟩ := DNode.introduced_site _ x h
          have hm' : E.subAt (a₀ ++ [0] ++ a₁) = some m := by
            rw [DNode.subAt_append_bind, hc]; exact hm
          obtain ⟨r, hr'⟩ := DNode.scope_own aB E B hsc hB hb _ m hm'
            (Or.inr ⟨hr, by rw [hba, ← hres]⟩)
          exact lt_irrefl _ (lt_of_le_of_lt hv.key_le
            (Boundary.key_in_lt_out (p := a₀) (q := aB) (x := [0] ++ a₁) (y := 0 :: r)
              (by simpa using hr')))
      | _ => simp [DNode.rule] at hrn
  have hnnv : ¬ E.IsValuePremiseAt a₀ := fun hvp => by
    rcases DNode.rule_of_valuePremise hn hvp with h | h <;> rw [h] at hrn <;> cases hrn
  have hs := lem_claim_site n hrn hin hout
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hrn
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
        hbelow hAentry hUfac hUself hF Dfac Dself =>
      rcases hs.1 with ⟨⟨hxa, -⟩, -⟩ | ⟨⟨-, t, -, hxt, hCs⟩, -⟩
      · -- the factored-field site: the rule's destination names the atom
        obtain ⟨r, rfl⟩ := DNode.scope_own aB E B hsc hB hb a₀ _ hn
          (Or.inr ⟨Or.inl rfl, by rw [hba, hxa]; rfl⟩)
        exact inside_before_absurd E hcc hB hlet' hn hnnv he hv
      · -- the chain site: the entry keyed by the location
        obtain ⟨e, he'⟩ := Option.isSome_iff_exists.1 hCs
        rcases E.inC_decomp a₀ (DNode.e _ _ _) hn x e he' with hroot | ⟨a₂, r, B₂, hca, hr, hB₂, hBe⟩
        · exact hfr.inC ⟨x, e, E.inC_mono aB B hB x e hroot, Or.inl hba.symm⟩
        · have hsame := DNode.binder_unique a₂ aB E B₂ B hnd hB₂ hB (DNode.letlocEntry_binder hBe) hb
            hba.symm
          subst hsame hca
          obtain ⟨k₀, r'', rfl⟩ : ∃ k₀ r'', r = k₀ :: r'' := by
            cases r with
            | nil => exact absurd rfl hr
            | cons k₀ r'' => exact ⟨k₀, r'', rfl⟩
          have hlen := B.children_len_unary (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlet' ⊢; tauto)
          have hn2 := hn
          rw [show a₂ ++ k₀ :: r'' = a₂ ++ [k₀] ++ r'' by simp, DNode.subAt_append_bind,
            E.subAt_append a₂ k₀ B hB] at hn2
          cases hc : B.children[k₀]? with
          | none => simp [hc] at hn2
          | some c₀ =>
            have := (List.getElem?_eq_some_iff.1 hc).1
            obtain rfl : k₀ = 0 := by omega
            exact inside_before_absurd E hcc hB hlet' hn hnnv he hv
    | _ => simp [DNode.rule] at hrn


/-- lem:root-atom-unbound. Let `D` be clause-complete with its term under global
binder uniqueness and scope discipline. (1) An atom with a location in `D`'s
root input `N` or `U`, or occurring in `D`'s root `C`, is bound by no `letloc`
of `D`. (2) For an atom no `letloc` binds, a location on it pending at any
boundary of `D` is pending at `D`'s input, and one absent from the
pending-location set at a boundary stays absent at every later one. -/
theorem lem_root_atom_unbound (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup)
    (hsc : E.Scoped) :
    (∀ x : Atom, ((∃ l ∈ E.inN, l.atom = x) ∨ (∃ l ∈ E.inU, l.atom = x) ∨ x ∈ E.inC.atoms) →
      FreeAtom E x) ∧
    (∀ l : Loc, FreeAtom E l.atom →
      (∀ b ∈ Boundaries E, l ∈ BoundaryN E b → l ∈ E.inN) ∧
      (∀ b b', FlowLe E b b' → l ∉ BoundaryN E b → l ∉ BoundaryN E b')) := by
  refine ⟨?_, fun l hl => ⟨fun b hb hlb => ?_, fun b b' h hlb => free_not_reenter E hl h hlb⟩⟩
  · rintro x (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | hx)
    · exact rootN_free E hcc hnd hsc hl
    · exact rootU_free E hcc hnd hsc hl
    · exact freeAtom_of_rootC E hx
  · have := free_pending_root E hcc hl hb hlb
    rwa [BoundaryN_at (rfl : E.subAt [] = some E)] at this

end SoCal
