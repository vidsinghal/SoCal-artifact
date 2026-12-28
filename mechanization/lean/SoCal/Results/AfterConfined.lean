/-
lem:after-confined (confinement of an after-bound location atom), read along
the flow order: a pending location on the bound atom at a judgment below the
continuation either stood at the continuation's input, or entered along an edge
at a `letloc` binding that atom (`FlowEdge.pending_entry`), which binder
uniqueness makes `R_f` itself, whose own entry edge precedes the continuation
(`FlowLe.antisymm`).
-/
import SoCal.Results.NurseryExit

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The seeded family of a `letloc` binding `L_f^{R.π}`: the locations on `L_f`
at `desc_R(π)`, which T-LetLoc-After's where-clause adds to `N`. -/
def Seeded (DD : Decls) (Θ : Theta) (lf : Loc) : LocSet :=
  {l | l.atom = lf.atom ∧ l.pos.region = lf.pos.region ∧
    InDesc DD Θ lf.pos.region lf.pos.path l.pos.path}

/-- A T-LetLoc-After node has one premise, its continuation, whose input `N` is
the rule's own with the seeded family added. -/
theorem DNode.after_child {n : DNode DD FD} (hr : n.rule = .tAfter) {lf : Loc} {le : LocExpr}
    (hle : n.letlocEntry = some (lf, le)) :
    ∃ c, n.children = [c] ∧ c.inN = n.inN ∪ Seeded DD n.theta lf := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hr
    simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at hle
    obtain ⟨rfl, rfl⟩ := hle
    exact ⟨_, rfl, rfl⟩

/-- A value premise carries its parent's input `N` at both of its sides. -/
theorem DNode.valuePremise_N {n₀ m : DNode DD FD} {i : ℕ}
    (hr : n₀.rule = .tData ∨ n₀.rule = .tApp ∨ (n₀.rule = .tCase ∧ i = 0))
    (hm : n₀.children[i]? = some m) : m.inN = n₀.inN ∧ m.outN = n₀.inN := by
  have hmem : m ∈ n₀.children := List.mem_of_getElem? hm
  cases n₀ with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hr
    · subst hr
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm; exact ⟨rfl, rfl⟩
    · simp only [DNode.children, List.mem_append, List.mem_ofFn] at hmem
      rcases hmem with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · simp only [DNode.children, List.mem_ofFn] at hmem
      obtain ⟨j, rfl⟩ := hmem; exact ⟨rfl, rfl⟩

/-- What a T-DataConstructor or T-App instance records at its own position: the
destination `L^ρ` (T-DataConstructor's chain root, `L₀ = L`, and its output
atom) and the chain locations `L_j^ρ` for `1 ≤ j ≤ m`; a call's output
location. -/
def DNode.Records : DNode DD FD → Loc → Prop
  | .e _ _ (.tData (L := L) (ρ := ρ) (τ := τ) (τs := τs) (ls := ls) ..), x =>
      x = ⟨L, ρ⟩ ∨ ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ x = ⟨ls j, ρ⟩
  | .e _ _ (.tApp (lout := lout) ..), x => x = lout
  | _, _ => False

/-- Each rule asks what it records to stand in its input `N`. -/
theorem DNode.Records.inN {n : DNode DD FD} {x : Loc} (h : n.Records x) : x ∈ n.inN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.Records] at h
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain hbelow
        hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.Records] at h
      rcases h with rfl | ⟨j, h1, h2, rfl⟩
      · exact hN
      · exact hNchain j h1 h2
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [DNode.Records] at h; subst h; exact hN
    | _ => simp [DNode.Records] at h

/-- `In(c) ⪯ In(c.r)` and `Out(c.r) ⪯ Out(c)` at every non-value node below
`c` (lem:uenv-flow-facts (3), read from an inner node). -/
theorem flow_below (E : DNode DD FD) (hcc : E.CC) {c : List ℕ} :
    ∀ (r : List ℕ) (m : DNode DD FD), E.subAt (c ++ r) = some m → ¬ E.IsValuePremiseAt (c ++ r) →
      FlowLe E (c, false) (c ++ r, false) ∧ FlowLe E (c ++ r, true) (c, true) := by
  intro r
  induction r using List.reverseRecOn with
  | nil => intros; simp only [List.append_nil]; exact ⟨.refl, .refl⟩
  | append_singleton r k ih =>
    intro m hm hmv
    rw [← List.append_assoc] at hm hmv ⊢
    obtain ⟨n', hn', hc⟩ := E.subAt_append_inv (c ++ r) k m hm
    have hnv' : ¬ E.IsValuePremiseAt (c ++ r) := fun h => by
      have := DNode.children_of_valuePremise hn' h
      rw [this] at hc; simp at hc
    obtain ⟨i₁, o₁⟩ := ih n' hn' hnv'
    obtain ⟨i₂, o₂⟩ := flow_parent_child E hn' hc hmv ((lem_claim_removal_at E hcc _ n' hn').1)
    exact ⟨i₁.trans i₂, o₂.trans o₁⟩

/-- lem:after-confined's first conclusion along the flow order: at every
boundary `⪯`-after the continuation's input, a pending location on `L_f` is a
member of the seeded family. An entry on `L_f` after `In(J_c)` would be at a
`letloc` binding `L_f` (`FlowEdge.pending_entry`), which binder uniqueness makes
`R_f` itself, whose own entry edge precedes `In(J_c)`. -/
theorem after_confined_flow (E : DNode DD FD) (hnd : E.boundList.Nodup)
    {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (hr : n.rule = .tAfter)
    {lf : Loc} {le : LocExpr} (hle : n.letlocEntry = some (lf, le)) :
    ∀ b, FlowLe E (a ++ [0], false) b → ∀ x : Loc, x.atom = lf.atom →
      x ∈ BoundaryN E b → x ∈ Seeded DD n.theta lf := by
  obtain ⟨c, hch, hcN⟩ := DNode.after_child hr hle
  have hc : E.subAt (a ++ [0]) = some c := by rw [E.subAt_append a 0 n hn, hch]; rfl
  have hfr := n.letlocEntry_atomFresh hle
  have hlfb := DNode.letlocEntry_binder hle
  have hedge : FlowEdge E (a, false) (a ++ [0], false) :=
    ⟨a, n, hn, Or.inr (Or.inl ⟨by rw [hr]; simp, Or.inl ⟨rfl, rfl⟩⟩)⟩
  intro b hb x hx hxb
  by_cases h0 : x ∈ BoundaryN E (a ++ [0], false)
  · rw [BoundaryN_at hc] at h0
    simp only [Bool.false_eq_true, ite_false] at h0
    rw [hcN] at h0
    rcases h0 with h | h
    · exact absurd h (hfr.not_inN hx)
    · exact h
  · exfalso
    obtain ⟨u', v', hu', he', -, hxu, hxv⟩ := hb.pending_enters h0 hxb
    obtain ⟨a', n', l', le', hn', rfl, hle', hxl, -⟩ := he'.pending_entry hxu hxv
    have hsame := DNode.binder_unique a' a E n' n hnd hn' hn (DNode.letlocEntry_binder hle') hlfb
      (hxl.symm.trans hx)
    subst hsame
    have := FlowLe.antisymm hu' (.single hedge)
    simp at this

/-- lem:after-confined (Confinement of an after-bound location atom). Let `E`
be clause-complete, its subject binding each atom once (`E.boundList.Nodup`,
the uniqueness clause of def:singlybound), and let the node `n` at `a` be
T-LetLoc-After, binding `lf = L_f^{R.π}` with entry `le`; its continuation `J_c`
stands at `a ++ [0]`. Then:
1. at `In(J_c)` the pending locations on `L_f` are exactly the seeded family,
   and at every judgment of `J_c`'s subderivation (input and output sides,
   value premises included) they are within it;
2. at every such judgment the entry `lf ↦ le` stands in `C`, and it is the only
   entry keyed by a location on `L_f`;
3. no T-DataConstructor or T-App instance of that subderivation records a
   location on `L_f` (`DNode.Records`) at a proper ancestor of `R.π`. -/
theorem lem_after_confined (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup)
    {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (hr : n.rule = .tAfter)
    {lf : Loc} {le : LocExpr} (hle : n.letlocEntry = some (lf, le)) :
    ((∀ x : Loc, x.atom = lf.atom → (x ∈ BoundaryN E (a ++ [0], false) ↔ x ∈ Seeded DD n.theta lf)) ∧
      ∀ r m, E.subAt (a ++ [0] ++ r) = some m → ∀ x : Loc, x.atom = lf.atom →
        x ∈ m.inN ∨ x ∈ m.outN → x ∈ Seeded DD n.theta lf) ∧
    (∀ r m, E.subAt (a ++ [0] ++ r) = some m →
      m.inC lf = some le ∧ ∀ k e, m.inC k = some e → k.atom = lf.atom → k = lf ∧ e = le) ∧
    (∀ r m, E.subAt (a ++ [0] ++ r) = some m → ∀ x : Loc, m.Records x → x.atom = lf.atom →
      ¬ (x.pos.region = lf.pos.region ∧ ∃ s, s ≠ [] ∧ lf.pos.path = x.pos.path ++ s)) := by
  obtain ⟨c, hch, hcN⟩ := DNode.after_child hr hle
  have hc : E.subAt (a ++ [0]) = some c := by rw [E.subAt_append a 0 n hn, hch]; rfl
  have hfr := n.letlocEntry_atomFresh hle
  have hlfb := DNode.letlocEntry_binder hle
  -- item 1 at the continuation's input: `R_f`'s freshness premise keeps `L_f` out of its own `N`
  have seed : ∀ x : Loc, x.atom = lf.atom →
      (x ∈ BoundaryN E (a ++ [0], false) ↔ x ∈ Seeded DD n.theta lf) := by
    intro x hx
    rw [BoundaryN_at hc]
    simp only [Bool.false_eq_true, ite_false]
    rw [hcN]
    constructor
    · rintro (h | h)
      · exact absurd h (hfr.not_inN hx)
      · exact h
    · exact Or.inr
  have flow1 := after_confined_flow E hnd hn hr hle
  -- item 1 at every judgment of the subderivation
  have item1 : ∀ r m, E.subAt (a ++ [0] ++ r) = some m → ∀ x : Loc, x.atom = lf.atom →
      x ∈ m.inN ∨ x ∈ m.outN → x ∈ Seeded DD n.theta lf := by
    have nv : ∀ r m, E.subAt (a ++ [0] ++ r) = some m → ¬ E.IsValuePremiseAt (a ++ [0] ++ r) →
        ∀ x : Loc, x.atom = lf.atom → x ∈ m.inN ∨ x ∈ m.outN → x ∈ Seeded DD n.theta lf := by
      intro r m hm hmv x hx hxm
      obtain ⟨hi, -⟩ := flow_below E hcc r m hm hmv
      have hio := flow_in_le_out E m _ hm hmv ((lem_claim_removal_at E hcc _ m hm).1)
      rcases hxm with h | h
      · exact flow1 _ hi x hx (by rw [BoundaryN_at hm]; exact h)
      · exact flow1 _ (hi.trans hio) x hx (by rw [BoundaryN_at hm]; exact h)
    intro r m hm x hx hxm
    by_cases hmv : E.IsValuePremiseAt (a ++ [0] ++ r)
    · obtain ⟨a₀, i, he, n₀, hn₀, hr₀⟩ := hmv
      rcases List.eq_nil_or_concat r with rfl | ⟨r₀, j, rfl⟩
      · -- `J_c` continues a `letloc`, so it is no value premise
        exfalso
        rw [List.append_nil] at he
        exact not_valuePremise_child hn (k := 0) (by rw [hr]; simp) ⟨a₀, i, he, n₀, hn₀, hr₀⟩
      · have he2 : (a ++ [0] ++ r₀) ++ [j] = a₀ ++ [i] := by
          rw [List.append_assoc (a ++ [0])]; simpa only [List.concat_eq_append] using he
        obtain ⟨rfl, hji⟩ := List.append_inj' he2 rfl
        simp only [List.cons.injEq, and_true] at hji
        subst hji
        rw [List.concat_eq_append, ← List.append_assoc, E.subAt_append _ j n₀ hn₀] at hm
        obtain ⟨h1, h2⟩ := DNode.valuePremise_N hr₀ hm
        have hn₀v : ¬ E.IsValuePremiseAt (a ++ [0] ++ r₀) := fun h => by
          have := DNode.children_of_valuePremise hn₀ h
          rw [this] at hm; simp at hm
        refine nv r₀ n₀ hn₀ hn₀v x hx (Or.inl ?_)
        rcases hxm with h | h
        · rwa [h1] at h
        · rwa [h2] at h
    · exact nv r m hm hmv x hx hxm
  -- item 2: lem:cenv's decomposition; an enclosing `letloc` on `L_f` would be `R_f` again
  have item2 : ∀ r m, E.subAt (a ++ [0] ++ r) = some m →
      m.inC lf = some le ∧ ∀ k e, m.inC k = some e → k.atom = lf.atom → k = lf ∧ e = le := by
    intro r m hm
    rw [DNode.subAt_append_bind, hc, Option.bind_some] at hm
    have hcC : c.inC = Function.update n.inC lf (some le) := by
      rw [n.children_inC (by rw [hch]; simp)]; simp [DNode.childC, hle]
    refine ⟨c.inC_mono r m hm lf le (by rw [hcC]; simp), fun k e hk hka => ?_⟩
    rcases c.inC_decomp r m hm k e hk with h | ⟨a₀, r', B, -, -, hB, hBe⟩
    · rw [hcC, Function.update_apply] at h
      split_ifs at h with hkl
      · cases h; exact ⟨hkl, rfl⟩
      · exact absurd (show lf.atom ∈ n.inC.atoms from ⟨k, e, h, Or.inl hka⟩) hfr.inC
    · exfalso
      have hB' : E.subAt (a ++ [0] ++ a₀) = some B := by
        rw [DNode.subAt_append_bind, hc, Option.bind_some]; exact hB
      have := DNode.binder_unique _ a E B n hnd hB' hn (DNode.letlocEntry_binder hBe) hlfb hka
      have hl := congrArg List.length this
      simp only [List.length_append, List.length_singleton] at hl
      omega
  refine ⟨⟨seed, item1⟩, item2, fun r m hm x hrec hx ⟨_, s, hs, hpath⟩ => ?_⟩
  -- item 3: what the rule records stands in its input `N`, so in the seeded family
  obtain ⟨-, -, τR, τp, πc, -, -, -, hπ⟩ := item1 r m hm x hx (Or.inl hrec.inN)
  rw [hπ] at hpath
  have := congrArg List.length hpath
  simp only [List.length_append] at this
  exact hs (List.eq_nil_of_length_eq_zero (by omega))

/-- lem:after-confined at an expression judgment's derivation, binder
uniqueness read from def:singlybound. The seeded family is read at the
T-LetLoc-After node's own `Θ`: it is `Seeded DD n.theta lf`, not
`Seeded DD Θ lf` at the root's `Θ`. Under a `letregion` binding `lf`'s region
the root's `Θ` does not cover that region, and the seeded family is read where
the rule reads it. -/
theorem lem_after_confined_expr {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀)
    {a : List ℕ} {n : DNode DD FD} (hn : (DNode.e _ J D).subAt a = some n) (hr : n.rule = .tAfter)
    {lf : Loc} {le : LocExpr} (hle : n.letlocEntry = some (lf, le)) :
    ((∀ x : Loc, x.atom = lf.atom →
        (x ∈ BoundaryN (DNode.e _ J D) (a ++ [0], false) ↔ x ∈ Seeded DD n.theta lf)) ∧
      ∀ r m, (DNode.e _ J D).subAt (a ++ [0] ++ r) = some m → ∀ x : Loc, x.atom = lf.atom →
        x ∈ m.inN ∨ x ∈ m.outN → x ∈ Seeded DD n.theta lf) ∧
    (∀ r m, (DNode.e _ J D).subAt (a ++ [0] ++ r) = some m →
      m.inC lf = some le ∧ ∀ k e, m.inC k = some e → k.atom = lf.atom → k = lf ∧ e = le) ∧
    (∀ r m, (DNode.e _ J D).subAt (a ++ [0] ++ r) = some m → ∀ x : Loc, m.Records x →
      x.atom = lf.atom →
      ¬ (x.pos.region = lf.pos.region ∧ ∃ s, s ≠ [] ∧ lf.pos.path = x.pos.path ++ s)) := by
  have h := lem_after_confined (DNode.e _ J D) hcc (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1 hn hr hle
  exact h

end SoCal
