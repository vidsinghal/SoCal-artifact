/-
lem:call-disjoint: call-output descendants are absent from the input
consumable-value set.
-/
import SoCal.Results.ClaimFirst
import SoCal.Results.ClaimSite
import SoCal.Results.Paths

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The location-constraint environment along a derivation (lem:cenv) -/

theorem DNode.childC_of_inC (n : DNode DD FD) {k : Loc} {e : LocExpr} (h : n.inC k = some e) :
    n.childC k = some e := by
  cases hle : n.letlocEntry with
  | none => simpa [DNode.childC, hle] using h
  | some p =>
    obtain ⟨l, le⟩ := p
    simp only [DNode.childC, hle, Function.update_apply]
    split_ifs with hk
    · subst hk; rw [n.letlocEntry_fresh hle] at h; cases h
    · exact h

/-- Entries of the root's `C` stand in the `C` of every judgment. -/
theorem DNode.inC_mono (root : DNode DD FD) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n →
      ∀ k e, root.inC k = some e → n.inC k = some e := by
  intro a
  induction a generalizing root with
  | nil => intro n h; simp only [DNode.subAt, Option.some.injEq] at h; subst h; exact fun _ _ h => h
  | cons i a ih =>
    intro n h k e hk
    simp only [DNode.subAt] at h
    cases hc : root.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      refine ih c n h k e ?_
      rw [root.children_inC (List.mem_of_getElem? hc)]
      exact root.childC_of_inC hk

/-- An entry of a judgment's `C` is the root's, or was recorded by a `letloc`
binder strictly enclosing that judgment (lem:cenv's "and nothing besides"). -/
theorem DNode.inC_decomp (root : DNode DD FD) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n → ∀ k e, n.inC k = some e →
      root.inC k = some e ∨
        ∃ a₀ r B, a = a₀ ++ r ∧ r ≠ [] ∧ root.subAt a₀ = some B ∧ B.letlocEntry = some (k, e) := by
  intro a
  induction a generalizing root with
  | nil => intro n h; simp only [DNode.subAt, Option.some.injEq] at h; subst h; exact fun _ _ h => Or.inl h
  | cons i a ih =>
    intro n h k e hk
    simp only [DNode.subAt] at h
    cases hc : root.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      rcases ih c n h k e hk with h' | ⟨a₀, r, B, rfl, hr, hB, hBe⟩
      · rw [root.children_inC (List.mem_of_getElem? hc)] at h'
        cases hle : root.letlocEntry with
        | none => exact Or.inl (by simpa [DNode.childC, hle] using h')
        | some p =>
          obtain ⟨l, le⟩ := p
          simp only [DNode.childC, hle, Function.update_apply] at h'
          split_ifs at h' with hkl
          · cases h'; subst hkl
            exact Or.inr ⟨[], i :: a, root, rfl, by simp, rfl, hle⟩
          · exact Or.inl h'
      · exact Or.inr ⟨i :: a₀, r, B, rfl, hr, by simp [DNode.subAt, hc, hB], hBe⟩

/-- A `letloc` rule's bound atom is fresh for the six components of its input. -/
theorem DNode.letlocEntry_atomFresh (n : DNode DD FD) {l : Loc} {le : LocExpr}
    (h : n.letlocEntry = some (l, le)) : n.AtomFresh l.atom false := by
  cases n with
  | e Θ J D =>
    cases D with
    | tStart _ _ _ _ _ _ _ _ _ L R τ e t _ _ hfresh =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hfresh
    | tAdvTags _ _ _ _ _ _ _ _ _ L L' L₀ ρ K τR τp τs F e t _ _ _ _ _ _ _ _ _ hfresh =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hfresh
    | tAdvField _ _ _ _ _ _ _ _ _ L L' L₀ ρ K j τ' F e t _ _ _ _ _ _ hfresh =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hfresh
    | tAfter _ _ _ _ _ _ _ _ _ L L' ρ τR τ' F e t _ _ _ _ _ _ _ _ hfresh =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hfresh
    | _ => simp [DNode.letlocEntry] at h
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h

theorem DNode.AtomFresh.inC {n : DNode DD FD} {a : Atom} (h : n.AtomFresh a false) : a ∉ n.inC.atoms := by
  cases n with
  | e Θ J D => exact h.2.2.1
  | p Θ J D => exact h.2.2.1

theorem CEnv.atoms_mono {C C' : CEnv} (h : ∀ k e, C k = some e → C' k = some e) : C.atoms ⊆ C'.atoms := by
  rintro a ⟨l, le, hl, ha⟩
  exact ⟨l, le, h l le hl, ha⟩

/-- lem:pinned read through lem:cenv: an atom occurring in the root's `C` is
bound by no `letloc` rule of the derivation. -/
theorem letloc_not_rootC (root : DNode DD FD) {a : List ℕ} {B : DNode DD FD} (hB : root.subAt a = some B)
    {l : Loc} {le : LocExpr} (h : B.letlocEntry = some (l, le)) : l.atom ∉ root.inC.atoms :=
  fun hm => (B.letlocEntry_atomFresh h).inC (CEnv.atoms_mono (root.inC_mono a B hB) hm)

/-- An entry of a judgment's `C` at a key whose atom occurs in the root's `C`
is the root's own. -/
theorem root_entry (root : DNode DD FD) {a : List ℕ} {n : DNode DD FD} (hn : root.subAt a = some n)
    {k : Loc} {e : LocExpr} (hk : n.inC k = some e) (hat : k.atom ∈ root.inC.atoms) : root.inC k = some e := by
  rcases root.inC_decomp a n hn k e hk with h | ⟨a₀, r, B, -, -, hB, hBe⟩
  · exact h
  · exact absurd hat (letloc_not_rootC root hB hBe)

/-! ### Where a location enters the pending-location set -/

/-- Along an edge of `◁`, a location enters `N` only at a `letloc` rule's own
entry into its continuation, on the atom the rule binds and at the bound
position or a descendant of it (lem:nursery (1)). -/
theorem FlowEdge.pending_entry {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v) {x : Loc}
    (hu : x ∉ BoundaryN E u) (hv : x ∈ BoundaryN E v) :
    ∃ a n l le, E.subAt a = some n ∧ u = (a, false) ∧ n.letlocEntry = some (l, le) ∧
      x.atom = l.atom ∧ x.pos.region = l.pos.region ∧ ∃ s, x.pos.path = l.pos.path ++ s := by
  obtain ⟨a, n, hn, h⟩ := he
  rcases h with ⟨hr, hnv, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, hkl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · -- a leaf: the output pending set is within the input's
    exfalso
    rw [BoundaryN_at hn] at hu hv
    simp only [Bool.false_eq_true, ite_false, ite_true] at hu hv
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr <;> simp only [DNode.outN, DNode.inN] at hu hv
      · exact hu hv
      · exact hu hv
      · exact hu hv.1.1.1
      · exact hu hv.1
  · -- into a continuation premise
    cases n with
    | p Θ J D =>
      cases D
      simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hu hv
      exact absurd hv hu
    | e Θ J D =>
      cases D with
      | tRegion =>
        simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hu hv
        exact absurd hv hu
      | tStart Γ Sg C A N U A'' N'' U' L R₀ τ e t hA₀ hτ hfresh hN'' hres D =>
        simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at hu hv
        simp only [Bool.false_eq_true, ite_false, DNode.inN] at hu hv
        rcases hv with h | ⟨hxa, hxr, -⟩
        · exact absurd h hu
        · exact ⟨a, _, _, _, hn, rfl, rfl, hxa, hxr, x.pos.path, by simp [Loc.root]⟩
      | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρb K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
          hothers hfresh hN'' hres hF D =>
        simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at hu hv
        simp only [Bool.false_eq_true, ite_false, DNode.inN] at hu hv
        rcases hv with ⟨h | ⟨hxa, hxr, hd⟩, -⟩
        · exact absurd h hu
        · obtain ⟨-, -, πc, -, -, -, hp⟩ := hd
          exact ⟨a, _, _, _, hn, rfl, rfl, hxa, hxr, πc, hp⟩
      | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρb K j τ' F e t hA hN hS hU hty hchain hfresh hN''
          hres hF D =>
        simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at hu hv
        simp only [Bool.false_eq_true, ite_false, DNode.inN] at hu hv
        rcases hv with h | h
        · exact absurd h hu
        · rw [Set.mem_singleton_iff] at h; subst h
          exact ⟨a, _, _, _, hn, rfl, rfl, rfl, rfl, [], by simp⟩
      | tAfter Γ Sg C A N U A'' N'' U' L L' ρb τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
          hN'' hres hF D =>
        simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at hu hv
        simp only [Bool.false_eq_true, ite_false, DNode.inN] at hu hv
        rcases hv with h | ⟨hxa, hxr, hd⟩
        · exact absurd h hu
        · obtain ⟨-, -, πc, -, -, -, hp⟩ := hd
          exact ⟨a, _, _, _, hn, rfl, rfl, hxa, hxr, πc, hp⟩
      | _ => simp [DNode.rule] at hr
  · -- a continuation premise's output is the rule's
    exfalso
    cases n with
    | p Θ J D =>
      cases D
      simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hu hv; exact hu hv
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr <;>
        (simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hu hv; exact hu hv)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      simp only [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hu hv; exact hu hv
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hu
      rw [BoundaryN_child hn (k := 1) (c := .e _ _ _) rfl] at hv
      exact hu (by simpa [DNode.outN, DNode.inN] using hv)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      simp only [BoundaryN_at hn, BoundaryN_child hn (k := 1) (c := .e _ _ _) rfl] at hu hv; exact hu hv
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryN_at hn] at hu; rw [BoundaryN_child hn hc] at hv
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hu hv
      · cases hc
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryN_child hn hc] at hu; rw [BoundaryN_at hn] at hv
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hu hv
      · cases hc

/-- Along any `⪯`-chain, a location on an atom that no `letloc` rule of the
derivation binds can only leave `N`: membership at the end is membership at
the start. -/
theorem pending_back (E : DNode DD FD) {u v : Boundary} (h : FlowLe E u v) {x : Loc}
    (hv : x ∈ BoundaryN E v)
    (hno : ∀ a n l le, E.subAt a = some n → n.letlocEntry = some (l, le) → l.atom ≠ x.atom) :
    x ∈ BoundaryN E u := by
  by_contra hu
  obtain ⟨u', v', he, hu', hv', -, -⟩ :=
    exit_edge (P := fun b => x ∉ BoundaryN E b) h hu (by simpa using hv)
  obtain ⟨a, n, l, le, hn, -, hle, hxa, -⟩ := he.pending_entry hu' (by simpa using hv')
  exact hno a n l le hn hle hxa.symm

/-- A member of `U` at a boundary puts its atom among that boundary's six
components. -/
theorem BoundaryU.hasAtom {E : DNode DD FD} {d : Boundary} (hd : d ∈ Boundaries E) {l : Loc}
    (hl : l ∈ BoundaryU E d) : BoundaryHasAtom E d l.atom := by
  obtain ⟨hdef, -⟩ := hd
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hdef
  obtain ⟨a, s⟩ := d
  rw [BoundaryHasAtom_at hn]
  rw [BoundaryU_at hn] at hl
  intro hf
  cases n with
  | e Θ J D => cases s <;> simp only [DNode.AtomFresh, Bool.false_eq_true, ite_false, ite_true, DNode.inU, DNode.outU] at hf hl <;> exact hf.2.2.2.2.2 ⟨l, hl, rfl⟩
  | p Θ J D => cases s <;> simp only [DNode.AtomFresh, Bool.false_eq_true, ite_false, ite_true, DNode.inU, DNode.outU] at hf hl <;> exact hf.2.2.2.2.2 ⟨l, hl, rfl⟩

/-! ### Small structural facts -/

/-- A node at a value-premise address concludes by T-Var or T-Concrete-Loc. -/
theorem DNode.rule_of_valuePremise {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) (hv : E.IsValuePremiseAt a) : n.rule = .tVar ∨ n.rule = .tLoc := by
  obtain ⟨a₀, i, rfl, n₀, hn₀, hr⟩ := hv
  rw [E.subAt_append a₀ i n₀ hn₀] at hn
  have hmem : n ∈ n₀.children := List.mem_of_getElem? hn
  cases n₀ with
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hr
    · rename_i Γ Sg C A N U A' N' U' v τs'' ls pats t hd hc Dv Dpat
      obtain ⟨-, rfl⟩ := hr
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact Dv.rule_of_val trivial
    · rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dfac Dself
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hmem
      rcases hmem with ⟨j, rfl⟩ | ⟨t, rfl⟩
      · exact (Dfac j).rule_of_val trivial
      · exact (Dself t).rule_of_val trivial
    · rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dargs
      simp only [DNode.children, List.mem_ofFn] at hmem
      obtain ⟨i, rfl⟩ := hmem
      exact (Dargs i).rule_of_val trivial
  | p Θ J D => cases D; simp [DNode.rule] at hr

theorem DNode.AtomFresh.inN {n : DNode DD FD} {a : Atom} (h : n.AtomFresh a false) :
    a ∉ LocSet.atoms n.inN := by
  cases n with
  | e Θ J D => exact h.2.2.2.2.1
  | p Θ J D => exact h.2.2.2.2.1

theorem DNode.AtomFresh.inU {n : DNode DD FD} {a : Atom} (h : n.AtomFresh a false) :
    a ∉ LocSet.atoms n.inU := by
  cases n with
  | e Θ J D => exact h.2.2.2.2.2
  | p Θ J D => exact h.2.2.2.2.2

theorem DNode.letlocEntry_rule (n : DNode DD FD) {l : Loc} {le : LocExpr} (h : n.letlocEntry = some (l, le)) :
    n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter, .tPat] := by
  cases n with
  | e Θ J D => cases D <;> simp_all [DNode.letlocEntry, DNode.rule]
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h

/-- The `C` a `letloc` rule hands its continuation carries its own entry. -/
theorem DNode.childC_entry (n : DNode DD FD) {l : Loc} {le : LocExpr} (h : n.letlocEntry = some (l, le)) :
    n.childC l = some le := by
  simp [DNode.childC, h]

/-! ### lem:call-disjoint: the two pieces of the chain-site case -/

/-- No `letloc` binder of `E` recorded the `C` entry at the consumed chain
location `x` (on `L'_out`, strictly below `ρ`): if `J` lies inside the
binder, `L'_out^ρ` could not have become pending before `J`; if outside,
the binder's input lies on `β` in the interval where `x ∈ U`, against its
freshness premise. -/
theorem binder_absurd (E : DNode DD FD) (hcc : E.CC) {β : Set Boundary} (hβ : IsBranch E β)
    {p : List ℕ} {J : DNode DD FD} (hJ : E.subAt p = some J) (hnvJ : ¬ E.IsValuePremiseAt p)
    {lout : Loc} (hN : lout ∈ J.inN) {c : List ℕ} (hciβ : (c, false) ∈ β)
    (hJc : FlowLe E (p, true) (c, false)) {x : Loc} (hxa : x.atom = lout.atom) {π' : Path}
    (hne : π' ≠ []) (hxp : x.pos = lout.pos.extend π')
    (hcont : ∀ d ∈ β, FlowLe E (p, true) d → FlowLe E d (c, false) → x ∈ BoundaryU E d)
    {a₀ r : List ℕ} {B : DNode DD FD} {e : LocExpr} (hc : c = a₀ ++ r) (hB : E.subAt a₀ = some B)
    (hBe : B.letlocEntry = some (x, e)) : False := by
  subst hc
  have hBf := B.letlocEntry_atomFresh hBe
  have hBnv : ¬ E.IsValuePremiseAt a₀ := by
    intro hv
    refine B.children_ne_nil_of_rule ?_ (DNode.children_of_valuePremise hB hv)
    have := B.letlocEntry_rule hBe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  have hcin : InSubtree a₀ (a₀ ++ r, false) := ⟨r, rfl⟩
  by_cases hpin : InSubtree a₀ (p, false)
  · -- `J` inside `B`: `L'_out^ρ` could not become pending there
    have hbp : (p, false) ∈ Boundaries E := ⟨by simp [hJ], hnvJ⟩
    have h0 : lout ∉ BoundaryN E (a₀, false) := by
      rw [BoundaryN_at hB]
      intro h
      exact hBf.inN ⟨lout, h, hxa.symm⟩
    have h1 : lout ∈ BoundaryN E (p, false) := by rw [BoundaryN_at hJ]; exact hN
    have hle : FlowLe E (a₀, false) (p, false) := (flow_subtree_sandwich hcc hB hBnv hbp hpin).1
    obtain ⟨u', v', he, hu', hv', h0u, hvp⟩ :=
      exit_edge (P := fun b => lout ∉ BoundaryN E b) hle h0 (by simpa using h1)
    obtain ⟨a', n', l', le', hn', rfl, hle', hat, -, s', hs'⟩ := he.pending_entry hu' (by simpa using hv')
    by_cases ha' : a' = a₀
    · subst ha'
      obtain rfl := DNode.subAt_functional hB hn'
      rw [hBe] at hle'
      simp only [Option.some.injEq, Prod.mk.injEq] at hle'
      obtain ⟨rfl, -⟩ := hle'
      rw [hxp] at hs'
      simp only [Pos.extend, List.append_assoc] at hs'
      have := congrArg List.length hs'
      simp only [List.length_append] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
    · have hin : InSubtree a₀ (a', false) := by
        by_contra hno
        obtain ⟨u'', v'', he'', hu'', hv'', -, hv''a⟩ :=
          exit_edge (P := InSubtree a₀) h0u (InSubtree.self a₀ false) hno
        obtain rfl := FlowEdge.exit he'' hu'' hv''
        have hp_out : FlowLe E (p, false) (a₀, true) := (flow_subtree_sandwich hcc hB hBnv hbp hpin).2
        exact flow_acyclic E _ (Relation.TransGen.head' he'' ((hv''a.tail he).trans (hvp.trans hp_out)))
      obtain ⟨r', hr'⟩ := hin
      simp only at hr'
      subst hr'
      obtain ⟨k, r'', rfl⟩ : ∃ k r'', r' = k :: r'' := by
        cases r' with
        | nil => simp at ha'
        | cons k r'' => exact ⟨k, r'', rfl⟩
      rw [show a₀ ++ k :: r'' = a₀ ++ [k] ++ r'' by simp, DNode.subAt_append_bind,
        E.subAt_append a₀ k B hB] at hn'
      cases hc₀ : B.children[k]? with
      | none => simp [hc₀] at hn'
      | some c₀ =>
        simp only [hc₀, Option.bind_some] at hn'
        have hc₀C : c₀.inC x = some e := by
          rw [B.children_inC (List.mem_of_getElem? hc₀)]; exact B.childC_entry hBe
        have hn'C := c₀.inC_mono r'' n' hn' _ _ hc₀C
        exact (n'.letlocEntry_atomFresh hle').inC ⟨_, _, hn'C, Or.inl (hxa.trans hat)⟩
  · -- `J` outside `B`: `In(B)` lies on `β` in the interval, where `x ∈ U`
    obtain ⟨u'', v'', he'', hu'', hv'', hpu, hvc⟩ :=
      exit_edge (P := fun b => ¬ InSubtree a₀ b) hJc (fun h => hpin h) (by simpa using hcin)
    obtain rfl := FlowEdge.entry he'' hu'' (by simpa using hv'')
    have hB0β : (a₀, false) ∈ β := hβ.in_mem hcc hB hBnv hciβ hcin
    have hxB := hcont (a₀, false) hB0β (hpu.tail he'') hvc
    rw [BoundaryU_at hB] at hxB
    exact hBf.inU ⟨_, hxB, rfl⟩

/-- Down a constructor's self-recursive chain: if the entry at `L'_t` stands
in the root's `C` and each `L'_{k+1}`'s entry is `after` naming `L'_k`, every
entry down to `L'_0` stands there (an atom occurring in the root's `C` is bound
by no `letloc` rule, lem:pinned with lem:cenv). -/
theorem chain_down (E : DNode DD FD) {c : List ℕ} {Cn : DNode DD FD} (hC : E.subAt c = some Cn)
    {ls' : ℕ → Atom} {ρC : Pos} {τ : Ty} {eC : ℕ → LocExpr}
    (hlink : ∀ k, eC (k + 1) = .after ⟨τ, ⟨ls' k, ρC⟩⟩) {t : ℕ}
    (hCk : ∀ k, k ≤ t → Cn.inC ⟨ls' k, ρC⟩ = some (eC k)) (hbase : E.inC ⟨ls' t, ρC⟩ = some (eC t)) :
    ∀ i, i ≤ t → E.inC ⟨ls' (t - i), ρC⟩ = some (eC (t - i)) := by
  intro i
  induction i with
  | zero => intro _; simpa using hbase
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hk1 : t - i = (t - (i + 1)) + 1 := by omega
    rw [hk1, hlink] at hprev
    have hat : (⟨ls' (t - (i + 1)), ρC⟩ : Loc).atom ∈ E.inC.atoms :=
      ⟨_, _, hprev, Or.inr (by simp [LocExpr.locs, locAtoms])⟩
    exact root_entry E hC (hCk _ (by omega)) hat

/-- The value `C` holds at a T-DataConstructor's `k`-th chain location:
`advanceTags(L_m^ρ, K)` at `k = 0`, `after(τ@L'_{k-1}^ρ)` above. -/
def chainEntry (ls ls' : ℕ → Atom) (m : ℕ) (ρ : Pos) (K : Con) (τ : Ty) : ℕ → LocExpr
  | 0 => .advTags ⟨ls m, ρ⟩ K
  | k + 1 => .after ⟨τ, ⟨ls' k, ρ⟩⟩

/-! ### lem:call-disjoint -/

/-- lem:call-disjoint at a T-App node `J`, given its components: input `U`,
`N`, output `U ∪ {L'_out^ρ}`, `N` minus the output family, the rule's
pending-location and sole-occupancy premises. -/
theorem call_disjoint_core (E : DNode DD FD) (hcc : E.CC) (hout : ∀ l ∈ E.outU, l.pos.path = [])
    {p : List ℕ} {J : DNode DD FD} (hJ : E.subAt p = some J) (hrJ : J.rule = .tApp)
    {U N : LocSet} {lout : Loc} {τ : Ty} (hUo : J.outU = U ∪ {lout}) (hNi : J.inN = N)
    (hNo : J.outN = N \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD τ π'' ∧ l.pos = lout.pos.extend π''})
    (hN : lout ∈ N)
    (hothers : ∀ π'', PathOf DD τ π'' → π'' ≠ [] → ∀ l ∈ N,
      l.pos = lout.pos.extend π'' → l = ⟨lout.atom, lout.pos.extend π''⟩)
    {π' : Path} (hπ' : PathOf DD τ π') (hne : π' ≠ []) : (⟨lout.atom, lout.pos.extend π'⟩ : Loc) ∉ U := by
  intro hxU
  -- `J` is not a value premise, so its two boundaries are boundaries of `E`
  have hnvJ : ¬ E.IsValuePremiseAt p := fun hv => by
    rcases DNode.rule_of_valuePremise hJ hv with h | h <;> rw [hrJ] at h <;> cases h
  have hbo : (p, true) ∈ Boundaries E := ⟨by simp [hJ], hnvJ⟩
  have hedge : FlowEdge E (p, false) (p, true) := ⟨p, _, hJ, Or.inl ⟨by simp [hrJ], hnvJ, rfl, rfl⟩⟩
  obtain ⟨β, hβ, hpβ, -⟩ := (flow_comparable_iff_branch E hbo hbo).1 (Or.inl .refl)
  have hxo : (⟨lout.atom, lout.pos.extend π'⟩ : Loc) ∈ BoundaryU E (p, true) := by
    rw [BoundaryU_at hJ]; simp only [ite_true, hUo]; exact Or.inl hxU
  have hxE : (⟨lout.atom, lout.pos.extend π'⟩ : Loc) ∉ BoundaryU E ([], true) := by
    intro h
    have h' := hout _ (by simpa [BoundaryU, DNode.subAt] using h)
    simp only [Pos.extend, List.append_eq_nil_iff] at h'
    exact hne h'.2
  -- the first consumer on `β` after `Out(J)` (cor:claim-removal-reader-first)
  obtain ⟨c, ⟨Cn, hC, hrC, hciβ, -, hxC, hxC'⟩, hJc, -, hcont⟩ :=
    cor_claim_removal_reader_first E hcc hxo hxE (Or.inr (by simp [Pos.extend, hne])) hβ hpβ
  -- the interval fact (lem:nonreintro)
  have hint : ∀ π'', PathOf DD τ π'' → ∀ d ∈ β, FlowLe E (p, true) d → FlowLe E d (c, false) →
      (⟨lout.atom, lout.pos.extend π''⟩ : Loc) ∉ BoundaryN E d := by
    intro π'' hπ'' d hd h1 h2
    refine lem_nonreintro E hcc hβ hpβ hciβ hJc ?_ ?_ d hd h1 h2
    · rw [BoundaryN_at hJ]
      simp only [ite_true, hNo]
      rintro ⟨-, h⟩
      exact h ⟨rfl, π'', hπ'', rfl⟩
    · intro d' hd' h1' h2'
      have := BoundaryU.hasAtom (hβ.1 hd') (hcont d' hd' h1' h2')
      exact this
  have hJin : FlowLe E (p, false) (c, false) := hJc.head hedge
  have hNJ : lout ∈ J.inN := hNi ▸ hN
  have hs := lem_claim_site Cn hrC hxC hxC'
  cases Cn with
  | p Θ JC DC => cases DC; simp [DNode.rule] at hrC
  | e Θ JC DC =>
    cases DC with
    | tData Γc Sgc Cc Ac Nc Uc K L ρC vsC τC τRC τs ls ls' F hK hRC hτC hnC hl₀ hfac htags hafter hNC
        hlinkC hNchain hbelow hAentry hUfac hUself hFC Dfac Dself =>
      have hNc : BoundaryN E (c, false) = Nc := by rw [BoundaryN_at hC]; rfl
      rcases hs.1 with ⟨⟨hxa, j, hj1, hjm, hxp⟩, -⟩ | ⟨⟨hxp, t, ht, hxt, -⟩, -⟩
      · -- the factored-field site: `C`'s destination is `L'_out^{ρ.π''}` with `π' = π''.(K,j)`
        simp only at hxa hxp
        obtain ⟨π'', κ, rfl⟩ : ∃ π'' κ, π' = π'' ++ [κ] := by
          rcases List.eq_nil_or_concat π' with h | ⟨π'', κ, h⟩
          · exact absurd h hne
          · exact ⟨π'', κ, by rw [h, List.concat_eq_append]⟩
        have hρC : ρC = lout.pos.extend π'' := by
          obtain ⟨hreg, hpath⟩ : lout.pos.region = ρC.region ∧
              lout.pos.path ++ (π'' ++ [κ]) = ρC.path ++ [⟨K, j⟩] := by
            simpa [Pos.extend, Pos.child] using hxp
          rw [← List.append_assoc] at hpath
          obtain ⟨hp, -⟩ := List.append_inj' hpath rfl
          cases ρC; simp_all [Pos.extend]
        have hπ'' : PathOf DD τ π'' := by
          obtain ⟨τ₀, h₀, -⟩ := PathOf.split hπ'
          exact h₀.pathOf
        refine hint π'' hπ'' (c, false) hciβ hJc .refl ?_
        rw [hNc, ← hρC, hxa]
        exact hNC
      · -- the self-recursive chain site
        simp only [Loc.mk.injEq] at hxp hxt
        obtain ⟨hxa, -⟩ := hxt
        have hCk : ∀ k, k ≤ t → Cc ⟨ls' k, ρC⟩ =
            some (chainEntry ls ls' (numFactored τs τC) ρC K τC k) := by
          intro k hk
          cases k with
          | zero => exact htags (by omega)
          | succ k => exact hafter (k + 1) (by omega) (by omega)
        -- the entry at `L'_t` stands in `E`'s input `C`
        have hbase : E.inC ⟨ls' t, ρC⟩ = some (chainEntry ls ls' (numFactored τs τC) ρC K τC t) := by
          rcases E.inC_decomp c _ hC _ _ (hCk t le_rfl) with h | ⟨a₀, r, B, hca, -, hB, hBe⟩
          · exact h
          · exact (binder_absurd E hcc hβ hJ hnvJ hNJ hciβ hJc (x := ⟨ls' t, ρC⟩) hxa.symm hne hxp.symm
              (fun d hd h1 h2 => by simpa [hxp, hxa] using hcont d hd h1 h2) hca hB hBe).elim
        have htag := chain_down E hC (fun _ => rfl) hCk hbase t le_rfl
        simp only [Nat.sub_self, chainEntry] at htag
        have hatm : ls (numFactored τs τC) ∈ E.inC.atoms :=
          ⟨_, _, htag, Or.inr (by simp [LocExpr.locs, locAtoms])⟩
        have hno : ∀ a n l le, E.subAt a = some n → n.letlocEntry = some (l, le) →
            l.atom ≠ ls (numFactored τs τC) :=
          fun a n l le hn hle heq => letloc_not_rootC E hn hle (heq ▸ hatm)
        -- `L_m^{ρ.π'}` is pending at `In(C)`, hence at `In(J)`
        have hy : (⟨ls (numFactored τs τC), ρC⟩ : Loc) ∈ Nc := by
          rcases Nat.eq_zero_or_pos (numFactored τs τC) with h0 | h0
          · rw [h0, hl₀]; exact hNC
          · exact hNchain _ h0 le_rfl
        have hyJ := pending_back E hJin (by rw [hNc]; exact hy) hno
        rw [BoundaryN_at hJ] at hyJ
        simp only [Bool.false_eq_true, ite_false, hNi] at hyJ
        have heq := hothers π' hπ' hne _ hyJ (by simp [hxp])
        have hyC := hint π' hπ' (c, false) hciβ hJc .refl
        rw [hNc, ← heq] at hyC
        exact hyC hy
    | _ => simp [DNode.rule] at hrC

/-- The conclusion of lem:call-disjoint at a T-App instance with output
location `L'_out^ρ` and result type `τ`: for every non-empty `π' ∈ paths(τ)`,
`L'_out^{ρ.π'} ∉ U(In(J))`. Other rules: no content. -/
def CallDisjoint : DNode DD FD → Prop
  | .e _ _ (.tApp (U := U) (ts := ts) (lout := lout) ..) =>
    ∀ π', PathOf DD ts.res.ty π' → π' ≠ [] → (⟨lout.atom, lout.pos.extend π'⟩ : Loc) ∉ U
  | _ => True

/-- lem:call-disjoint (Call-output descendants are absent from the input
consumable-value set). Let `E` be a clause-complete derivation (of the
expression judgment or of T-Pattern's clause judgment) whose output
consumable-value set holds only locations at empty paths, and `J` a T-App
instance of `E` (at address `p`). Then `CallDisjoint J`. `⊢wfdecl` is not
used and is dropped (stronger). -/
theorem lem_call_disjoint (E : DNode DD FD) (hcc : E.CC) (hout : ∀ l ∈ E.outU, l.pos.path = [])
    {p : List ℕ} {J : DNode DD FD} (hJ : E.subAt p = some J) : CallDisjoint J := by
  cases J with
  | p Θ JJ D => cases D; trivial
  | e Θ JJ D =>
    cases D with
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout' hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      exact fun π' hπ' hne => call_disjoint_core E hcc hout hJ rfl rfl rfl rfl hN hothers hπ' hne
    | _ => trivial

end SoCal
