/-
lem:straddle-back (two-position pending membership reaches the derivation
input), with the node-level binder accounting it reads: the atoms bound in a
node's subject are the node's own binders followed by its premises', so two
`letloc` nodes binding one atom in a derivation whose subject binds each atom
once are one node.
-/
import SoCal.Results.NonReintro
import SoCal.Results.CallDisjoint

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Binders at the nodes of a derivation -/

/-- The atoms bound in a node's subject (an expression's, or a clause's). -/
def DNode.boundList : DNode DD FD → List Atom
  | .e _ J _ => J.e.atomBinders.map Prod.fst
  | .p _ J _ => J.pat.atomBinders.map Prod.fst

/-- The atoms a node's own rule binds: a `letloc`'s atom, a clause's
annotation atoms. -/
def DNode.ownList : DNode DD FD → List Atom
  | .e _ _ (.tStart (L := L) ..) => [L]
  | .e _ _ (.tAdvTags (L := L) ..) => [L]
  | .e _ _ (.tAdvField (L := L) ..) => [L]
  | .e _ _ (.tAfter (L := L) ..) => [L]
  | .p _ _ (.tPat (bs := bs) ..) => bs.map (·.2.loc.atom)
  | _ => []

theorem Pat.listAtomBinders_fst (ps : List Pat) :
    (Pat.listAtomBinders ps).map Prod.fst = ps.flatMap fun p => p.atomBinders.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Pat.listAtomBinders, ih]

theorem DNode.boundList_split (n : DNode DD FD) :
    n.boundList = n.ownList ++ n.children.flatMap DNode.boundList := by
  cases n with
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp [DNode.boundList, DNode.ownList, DNode.children, Pat.atomBinders, Function.comp_def]
  | e Θ J D =>
    cases D with
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hdist hcov Dpat =>
      simp only [DNode.boundList, DNode.ownList, DNode.children, Expr.atomBinders, List.nil_append,
        List.flatMap_cons, Pat.listAtomBinders_fst]
      rw [List.map_nil, List.nil_append]
      conv_lhs => rw [← List.ofFn_getElem (xs := pats)]
      simp only [List.flatMap, List.map_ofFn]; rfl
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain hbelow
        hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.boundList, DNode.ownList, DNode.children, Expr.atomBinders, List.map_nil,
        List.nil_append]
      symm
      rw [List.flatMap_eq_nil_iff]
      intro c hc
      simp only [List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> rfl
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [DNode.boundList, DNode.ownList, DNode.children, Expr.atomBinders, List.map_nil,
        List.nil_append]
      symm
      rw [List.flatMap_eq_nil_iff]
      intro c hc
      simp only [List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc; rfl
    | _ => simp [DNode.boundList, DNode.ownList, DNode.children, Expr.atomBinders, Loc.root]

theorem DNode.binder_mem_own {n : DNode DD FD} {b : Loc} (h : n.binder = some b) : b.atom ∈ n.ownList := by
  cases n with
  | p Θ J D => cases D; simp [DNode.binder] at h
  | e Θ J D =>
    cases D <;> simp [DNode.binder] at h <;> subst h <;> simp [DNode.ownList, Loc.root]

theorem DNode.boundList_child {n c : DNode DD FD} (hc : c ∈ n.children) {a : Atom} (ha : a ∈ c.boundList) :
    a ∈ n.boundList := by
  rw [n.boundList_split]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, ha⟩)

/-- A `letloc` node's atom is bound in the subject of every node above it. -/
theorem DNode.binder_mem_bound : ∀ (a : List ℕ) (E n : DNode DD FD) {b : Loc},
    E.subAt a = some n → n.binder = some b → b.atom ∈ E.boundList
  | [], E, n, b, h, hb => by
    simp only [DNode.subAt, Option.some.injEq] at h; subst h
    rw [DNode.boundList_split]; exact List.mem_append_left _ (DNode.binder_mem_own hb)
  | i :: a, E, n, b, h, hb => by
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    exact DNode.boundList_child (List.mem_of_getElem? hc) (DNode.binder_mem_bound a c n h hb)

/-- In a derivation whose subject binds each atom once, two `letloc` nodes
binding one atom are one node. -/
theorem DNode.binder_unique : ∀ (a₁ a₂ : List ℕ) (E n₁ n₂ : DNode DD FD) {b₁ b₂ : Loc},
    E.boundList.Nodup → E.subAt a₁ = some n₁ → E.subAt a₂ = some n₂ →
    n₁.binder = some b₁ → n₂.binder = some b₂ → b₁.atom = b₂.atom → a₁ = a₂
  | [], [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | [], j :: a₂, E, n₁, n₂, b₁, b₂, hnd, h₁, h₂, hb₁, hb₂, he => by
    exfalso
    simp only [DNode.subAt, Option.some.injEq] at h₁; subst h₁
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h₂
    obtain ⟨c, hc, h₂⟩ := h₂
    rw [DNode.boundList_split] at hnd
    have hin₁ := DNode.binder_mem_own hb₁
    have hin₂ : b₁.atom ∈ E.children.flatMap DNode.boundList :=
      List.mem_flatMap.2 ⟨c, List.mem_of_getElem? hc, he ▸ DNode.binder_mem_bound a₂ c n₂ h₂ hb₂⟩
    exact (List.nodup_append.1 hnd).2.2 _ hin₁ _ hin₂ rfl
  | i :: a₁, [], E, n₁, n₂, b₁, b₂, hnd, h₁, h₂, hb₁, hb₂, he => by
    exfalso
    simp only [DNode.subAt, Option.some.injEq] at h₂; subst h₂
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h₁
    obtain ⟨c, hc, h₁⟩ := h₁
    rw [DNode.boundList_split] at hnd
    have hin₁ := DNode.binder_mem_own hb₂
    have hin₂ : b₂.atom ∈ E.children.flatMap DNode.boundList :=
      List.mem_flatMap.2 ⟨c, List.mem_of_getElem? hc, he ▸ DNode.binder_mem_bound a₁ c n₁ h₁ hb₁⟩
    exact (List.nodup_append.1 hnd).2.2 _ hin₁ _ hin₂ rfl
  | i :: a₁, j :: a₂, E, n₁, n₂, b₁, b₂, hnd, h₁, h₂, hb₁, hb₂, he => by
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨c₁, hc₁, h₁⟩ := h₁
    obtain ⟨c₂, hc₂, h₂⟩ := h₂
    rw [E.boundList_split] at hnd
    have hfl := (List.nodup_append.1 hnd).2.1
    rw [List.nodup_flatMap] at hfl
    by_cases hij : i = j
    · subst hij
      rw [hc₁] at hc₂; cases hc₂
      rw [DNode.binder_unique a₁ a₂ c₁ n₁ n₂ (hfl.1 c₁ (List.mem_of_getElem? hc₁)) h₁ h₂ hb₁ hb₂ he]
    · exfalso
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc₁
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hc₂
      have hm₁ := DNode.binder_mem_bound a₁ _ n₁ h₁ hb₁
      have hm₂ := DNode.binder_mem_bound a₂ _ n₂ h₂ hb₂
      rw [he] at hm₁
      rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
      · exact (List.pairwise_iff_getElem.1 hfl.2 i j hi hj hlt) hm₁ hm₂
      · exact (List.pairwise_iff_getElem.1 hfl.2 j i hj hi hlt) hm₂ hm₁

/-! ### Where a pending location enters -/

/-- A position `ρ'` extends `ρ` (reflexively). -/
def Pos.Extends (ρ ρ' : Pos) : Prop := ρ'.region = ρ.region ∧ ∃ π₁, ρ'.path = ρ.path ++ π₁

/-- A `letloc` node's entry names the location its binder is. -/
theorem DNode.letlocEntry_binder {n : DNode DD FD} {l : Loc} {le : LocExpr}
    (h : n.letlocEntry = some (l, le)) : n.binder = some l := by
  cases n with
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h
  | e Θ J D =>
    cases D <;> simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      (obtain ⟨rfl, -⟩ := h; rfl)

/-- Between two boundaries of `⪯`, a location absent at the first and present at
the second enters along some edge between them. -/
theorem FlowLe.pending_enters {E : DNode DD FD} {u w : Boundary} (h : FlowLe E u w) {y : Loc}
    (hy : y ∉ BoundaryN E u) (hy' : y ∈ BoundaryN E w) :
    ∃ u' v', FlowLe E u u' ∧ FlowEdge E u' v' ∧ FlowLe E v' w ∧ y ∉ BoundaryN E u' ∧ y ∈ BoundaryN E v' := by
  induction h with
  | refl => exact absurd hy' hy
  | tail hc he ih =>
    rename_i c w
    by_cases hc' : y ∈ BoundaryN E c
    · obtain ⟨u', v', h₁, h₂, h₃, h₄, h₅⟩ := ih hc'
      exact ⟨u', v', h₁, h₂, h₃.tail he, h₄, h₅⟩
    · exact ⟨c, w, hc, he, .refl, hc', hy'⟩

theorem DNode.AtomFresh.not_inN {n : DNode DD FD} {L : Atom} (h : n.AtomFresh L false) {z : Loc}
    (hz : z.atom = L) : z ∉ n.inN := by
  intro hm
  cases n with
  | e Θ J D => exact h.2.2.2.2.1 ⟨z, hm, hz⟩
  | p Θ J D => exact h.2.2.2.2.1 ⟨z, hm, hz⟩

/-- A value premise's input static components are its parent's. -/
theorem DNode.valuePremise_fresh {n₀ m : DNode DD FD} {i : ℕ}
    (hr : n₀.rule = .tData ∨ n₀.rule = .tApp ∨ (n₀.rule = .tCase ∧ i = 0))
    (hm : n₀.children[i]? = some m) (L : Atom) : m.AtomFresh L false ↔ n₀.AtomFresh L false := by
  have hmem : m ∈ n₀.children := List.mem_of_getElem? hm
  cases n₀ with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hr
    · subst hr
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm; exact Iff.rfl
    · simp only [DNode.children, List.mem_append, List.mem_ofFn] at hmem
      rcases hmem with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact Iff.rfl
    · simp only [DNode.children, List.mem_ofFn] at hmem
      obtain ⟨j, rfl⟩ := hmem; exact Iff.rfl

/-- A value premise's input pending-location set is its parent's. -/
theorem DNode.valuePremise_inN_eq {n₀ m : DNode DD FD} {i : ℕ}
    (hr : n₀.rule = .tData ∨ n₀.rule = .tApp ∨ (n₀.rule = .tCase ∧ i = 0))
    (hm : n₀.children[i]? = some m) : m.inN = n₀.inN := by
  have hmem : m ∈ n₀.children := List.mem_of_getElem? hm
  cases n₀ with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hr
    · subst hr
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm; rfl
    · simp only [DNode.children, List.mem_append, List.mem_ofFn] at hmem
      rcases hmem with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> rfl
    · simp only [DNode.children, List.mem_ofFn] at hmem
      obtain ⟨j, rfl⟩ := hmem; rfl

/-- No edge of `◁` leaves a value premise's boundary (it has none of its own). -/
theorem FlowEdge.not_from_valuePremise {E : DNode DD FD} {a : List ℕ} {v : Boundary}
    (he : FlowEdge E (a, false) v) (hv : E.IsValuePremiseAt a) : False := by
  obtain ⟨a', n, hn, h⟩ := he
  rcases h with ⟨hr, hnv, h1, -⟩ | ⟨hr, (⟨h1, -⟩ | ⟨h1, -⟩)⟩ |
      ⟨hr, (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)⟩ | ⟨hr, k, hk, hkl, (⟨h1, -⟩ | ⟨h1, -⟩)⟩ <;>
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true] at h1
  · subst h1; exact hnv hv
  all_goals
    subst h1
    rcases DNode.rule_of_valuePremise hn hv with h | h <;> simp_all

/-- `⪯` is antisymmetric (`◁` is acyclic). -/
theorem FlowLe.antisymm_eq {E : DNode DD FD} {x y : Boundary} (h₁ : FlowLe E x y) (h₂ : FlowLe E y x) :
    x = y := by
  rcases Relation.ReflTransGen.cases_head h₁ with rfl | ⟨z, hz, hzy⟩
  · rfl
  · exact absurd (Relation.TransGen.head' hz (hzy.trans h₂)) (flow_acyclic E x)

/-- The core of lem:straddle-back, at a `K` that is not a value premise.
 lem:straddle-back (Two-position pending membership reaches the derivation
input). Let `E` be clause-complete (expression judgment or T-Pattern's clause
judgment), its subject binding each atom once (`E.boundList.Nodup`, the
uniqueness clause of def:singlybound read at `E`'s subject), and its input `A`
holding a location at `R.ε`. Let `K` (at `aK`) and `K'` (at `aK'`) be judgments
of `E` with `In(K) ⪯ In(K')` (`FlowLe` between their input boundaries); let
`L_x^{R.π}` stand in `K`'s input `N` and `L_x^{R.π'}` in `K'`'s, `π ≠ π'`; let a
location on `L_x` occur in the six input components of every judgment `J` with
`In(K) ⪯ In(J) ⪯ In(K')`; and let no `letloc` of
`E` bind `L_x` at a position of which both `R.π` and `R.π'` are (reflexive)
extensions. Then both stand in `E`'s input `N`. -/
theorem straddle_back_core (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup) {R : Region}
    {aK aK' : List ℕ}
    (hb : (aK, false) ∈ Boundaries E) (hbb' : FlowLe E (aK, false) (aK', false))
    {Lx : Atom} {π π' : Path} (hx : (⟨Lx, ⟨R, π⟩⟩ : Loc) ∈ BoundaryN E (aK, false))
    (hx' : (⟨Lx, ⟨R, π'⟩⟩ : Loc) ∈ BoundaryN E (aK', false))
    (hocc : ∀ a n, E.subAt a = some n → FlowLe E (aK, false) (a, false) → FlowLe E (a, false) (aK', false) →
      ¬ n.AtomFresh Lx false)
    (hnob : ∀ a n b, E.subAt a = some n → n.binder = some b → b.atom = Lx →
      ¬ (Pos.Extends b.pos ⟨R, π⟩ ∧ Pos.Extends b.pos ⟨R, π'⟩)) :
    (⟨Lx, ⟨R, π⟩⟩ : Loc) ∈ BoundaryN E ([], false) ∧ (⟨Lx, ⟨R, π'⟩⟩ : Loc) ∈ BoundaryN E ([], false) := by
  -- from `K'` back to `K`: no letloc between them binds `L_x` (lem:pinned, through `pending_step`)
  have back : ∀ c, FlowLe E (aK, false) c → FlowLe E c (aK', false) → ∀ y : Loc, y.atom = Lx →
      y ∈ BoundaryN E c → y ∈ BoundaryN E (aK, false) := by
    intro c hc
    induction hc with
    | refl => intro _ y _ hy; exact hy
    | tail hc₀ he ih =>
      rename_i c₀ c
      intro hcb y hya hy
      have hc₀b : FlowLe E c₀ (aK', false) := hcb.head he
      by_contra hn
      have hy₀ : y ∉ BoundaryN E c₀ := fun h => hn (ih hc₀b y hya h)
      -- `y` enters on this edge only at a `letloc`'s `In`: a judgment, where `L_x` occurs
      obtain ⟨a, n, -, -, hn', rfl, -⟩ := he.pending_entry hy₀ hy
      have hat : BoundaryHasAtom E (a, false) y.atom := by
        rw [BoundaryHasAtom_at hn']; exact hya ▸ hocc a n hn' hc₀ hc₀b
      exact he.pending_step hy₀ hat hy
  have hx'K : (⟨Lx, ⟨R, π'⟩⟩ : Loc) ∈ BoundaryN E (aK, false) := back _ hbb' .refl _ rfl hx'
  -- from `K` back to the root: a location entering on the way enters at a letloc binding `L_x`,
  -- and then so does the other (`CallDisjoint`'s `FlowEdge.pending_entry`); one binder
  -- (uniqueness) at a common prefix, refused
  have hroot : FlowLe E ([], false) (aK, false) := (flow_sandwich E hcc _ hb).1
  have claim : ∀ y z : Loc, y.atom = Lx → z.atom = Lx → y ∈ BoundaryN E (aK, false) →
      z ∈ BoundaryN E (aK, false) → y ∉ BoundaryN E ([], false) →
      ∃ a n b, E.subAt a = some n ∧ n.binder = some b ∧ b.atom = Lx ∧
        Pos.Extends b.pos y.pos ∧ Pos.Extends b.pos z.pos := by
    intro y z hya hza hy hz hy₀
    obtain ⟨u₁, v₁, hru₁, he₁, hv₁K, hyu₁, hyv₁⟩ := hroot.pending_enters hy₀ hy
    obtain ⟨a₁, n₁, b₁, le₁, hn₁, rfl, hle₁, hyb₁, hyr₁, s₁, hys₁⟩ := he₁.pending_entry hyu₁ hyv₁
    have hb₁ := DNode.letlocEntry_binder hle₁
    have hfr₁ := n₁.letlocEntry_atomFresh hle₁
    have hext₁ : Pos.Extends b₁.pos y.pos := ⟨hyr₁, s₁, hys₁⟩
    have hzu₁ : z ∉ BoundaryN E (a₁, false) := by
      rw [BoundaryN_at hn₁]; simp only [Bool.false_eq_true, ite_false]
      exact hfr₁.not_inN (hza.trans (hya.symm.trans hyb₁))
    have hu₁K : FlowLe E (a₁, false) (aK, false) := hv₁K.head he₁
    obtain ⟨u₂, v₂, -, he₂, -, hzu₂, hzv₂⟩ := hu₁K.pending_enters hzu₁ hz
    obtain ⟨a₂, n₂, b₂, le₂, hn₂, rfl, hle₂, hzb₂, hzr₂, s₂, hzs₂⟩ := he₂.pending_entry hzu₂ hzv₂
    have hb₂ := DNode.letlocEntry_binder hle₂
    have hext₂ : Pos.Extends b₂.pos z.pos := ⟨hzr₂, s₂, hzs₂⟩
    have hsame := DNode.binder_unique a₁ a₂ E n₁ n₂ hnd hn₁ hn₂ hb₁ hb₂ (hyb₁.symm.trans (hya.trans
      (hza.symm.trans hzb₂)))
    subst hsame
    rw [hn₁] at hn₂; cases hn₂
    rw [hb₁] at hb₂; cases hb₂
    exact ⟨a₁, n₁, b₁, hn₁, hb₁, hyb₁.symm.trans hya, hext₁, hext₂⟩
  constructor
  · by_contra h
    obtain ⟨a, n, b, hn, hb', hba, h₁, h₂⟩ := claim _ _ rfl rfl hx hx'K h
    exact hnob a n b hn hb' hba ⟨h₁, h₂⟩
  · by_contra h
    obtain ⟨a, n, b, hn, hb', hba, h₁, h₂⟩ := claim _ _ rfl rfl hx'K hx h
    exact hnob a n b hn hb' hba ⟨h₂, h₁⟩

/-- lem:straddle-back (Two-position pending membership reaches the derivation
input). Let `E` be clause-complete (expression judgment or T-Pattern's clause
judgment), its subject binding each atom once (`E.boundList.Nodup`, the
uniqueness clause of def:singlybound read at `E`'s subject), and its input `A`
holding a location at `R.ε`. Let `K` (at `aK`) and `K'` (at `aK'`) be judgments
of `E` with `In(K) ⪯ In(K')` (`FlowLe` between their input boundaries); let
`L_x^{R.π}` stand in `K`'s input `N` and `L_x^{R.π'}` in `K'`'s, `π ≠ π'`; let a
location on `L_x` occur in the six input components of every judgment `J` with
`In(K) ⪯ In(J) ⪯ In(K')`; and let no `letloc` of
`E` bind `L_x` at a position of which both `R.π` and `R.π'` are (reflexive)
extensions. Then both stand in `E`'s input `N`.
Occurrence of `L_x` is asked at each node `J` between them (`FlowLe` from `In(K)`
to `In(J)` and from `In(J)` to `In(K')`), of its six input components. `K` may be a value premise (then
`K' = K`, and its input is its parent's). -/
theorem lem_straddle_back (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup) {R : Region}
    (_hA : ∃ l, AObs DD E.theta E.inA ⟨R, []⟩ (.loc l)) {aK aK' : List ℕ}
    (hK : (E.subAt aK).isSome) (hbb' : FlowLe E (aK, false) (aK', false))
    {Lx : Atom} {π π' : Path} (hx : (⟨Lx, ⟨R, π⟩⟩ : Loc) ∈ BoundaryN E (aK, false))
    (hx' : (⟨Lx, ⟨R, π'⟩⟩ : Loc) ∈ BoundaryN E (aK', false)) (_hne : π ≠ π')
    (hocc : ∀ a n, E.subAt a = some n → FlowLe E (aK, false) (a, false) → FlowLe E (a, false) (aK', false) →
      ¬ n.AtomFresh Lx false)
    (hnob : ∀ a n b, E.subAt a = some n → n.binder = some b → b.atom = Lx →
      ¬ (Pos.Extends b.pos ⟨R, π⟩ ∧ Pos.Extends b.pos ⟨R, π'⟩)) :
    (⟨Lx, ⟨R, π⟩⟩ : Loc) ∈ BoundaryN E ([], false) ∧ (⟨Lx, ⟨R, π'⟩⟩ : Loc) ∈ BoundaryN E ([], false) := by
  by_cases hv : E.IsValuePremiseAt aK
  · -- a value premise `K`: `K' = K`, and `K`'s input is its parent's
    have hKK : aK' = aK := by
      rcases Relation.ReflTransGen.cases_head hbb' with h | ⟨z, hz, -⟩
      · exact (Prod.mk.inj h).1.symm
      · exact (FlowEdge.not_from_valuePremise hz hv).elim
    subst hKK
    obtain ⟨a₀, i, rfl, n₀, hn₀, hr₀⟩ := hv
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hK
    have hc : n₀.children[i]? = some m := by rw [← E.subAt_append a₀ i n₀ hn₀]; exact hm
    have hn₀v : ¬ E.IsValuePremiseAt a₀ := fun h => by
      have := DNode.children_of_valuePremise hn₀ h
      rw [this] at hc; simp at hc
    have hN : BoundaryN E (a₀ ++ [i], false) = BoundaryN E (a₀, false) := by
      rw [BoundaryN_at hm, BoundaryN_at hn₀]; simp [DNode.valuePremise_inN_eq hr₀ hc]
    rw [hN] at hx hx'
    refine straddle_back_core E hcc hnd ⟨by simp [hn₀], hn₀v⟩ .refl hx hx' (fun a n hn h₁ h₂ => ?_) hnob
    obtain ⟨rfl⟩ : a = a₀ := (Prod.mk.inj (FlowLe.antisymm_eq h₁ h₂)).1.symm
    rw [hn₀] at hn; cases hn
    exact (DNode.valuePremise_fresh hr₀ hc Lx).not.1 (hocc _ m hm .refl .refl)
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hK
    exact straddle_back_core E hcc hnd ⟨by simp [hm], hv⟩ hbb' hx hx' hocc hnob

/-- lem:straddle-back at an expression judgment's derivation, binder
uniqueness read from def:singlybound. -/
theorem lem_straddle_back_expr {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) {R : Region}
    (hA : ∃ l, AObs DD Θ J.A ⟨R, []⟩ (.loc l)) {aK aK' : List ℕ}
    (hK : ((DNode.e _ J D).subAt aK).isSome) (hbb' : FlowLe (DNode.e _ J D) (aK, false) (aK', false))
    {Lx : Atom} {π π' : Path} (hx : (⟨Lx, ⟨R, π⟩⟩ : Loc) ∈ BoundaryN (DNode.e _ J D) (aK, false))
    (hx' : (⟨Lx, ⟨R, π'⟩⟩ : Loc) ∈ BoundaryN (DNode.e _ J D) (aK', false)) (hne : π ≠ π')
    (hocc : ∀ a n, (DNode.e _ J D).subAt a = some n → FlowLe (DNode.e _ J D) (aK, false) (a, false) →
      FlowLe (DNode.e _ J D) (a, false) (aK', false) → ¬ n.AtomFresh Lx false)
    (hnob : ∀ a n b, (DNode.e _ J D).subAt a = some n → n.binder = some b → b.atom = Lx →
      ¬ (Pos.Extends b.pos ⟨R, π⟩ ∧ Pos.Extends b.pos ⟨R, π'⟩)) :
    (⟨Lx, ⟨R, π⟩⟩ : Loc) ∈ BoundaryN (DNode.e _ J D) ([], false) ∧
      (⟨Lx, ⟨R, π'⟩⟩ : Loc) ∈ BoundaryN (DNode.e _ J D) ([], false) :=
  lem_straddle_back (DNode.e _ J D) hcc (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1 hA hK hbb'
    hx hx' hne hocc hnob

end SoCal
