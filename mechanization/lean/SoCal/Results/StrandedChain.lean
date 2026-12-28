/-
lem:stranded-chain (exclusion of a consumption succession without a parent
pending site). The succession descends in a rank fixed once for `D` (step B of
the proof): a location whose atom no `letloc` of `D` binds is ranked by
`(0, μ)`, `μ` the sum of `M`'s cursor indices over its position's paths; a
location a `letloc` binds is ranked by `(1, ·)`, the length of that binder's
address. Each `C` entry's argument ranks below its key (step C), so a
consumption at the self-recursive chain site hands the succession to a member
of lower rank, and well-founded induction on the rank replaces the proof's
"last member" (steps D and E).
-/
import SoCal.Results.Stranded
import SoCal.Results.ChainForward
import SoCal.Results.FreshenScope
import SoCal.Results.SubstFresh
import SoCal.Adequacy.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Prod.Lex

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### One link strictly raises the index at some path (step C, root entries) -/

theorem Cursor.ix_tagNext_nil (c : Cursor) : c.tagNext.ix [] = c.ix [] + 1 := by
  obtain ⟨i, s⟩ := c
  simp [Cursor.ix, Cursor.rootAt, Cursor.proj, Cursor.tagNext, Cursor.idx]

theorem VWF.ix_lt_nil {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : c.ix [] < c'.ix [] := by
  obtain ⟨n, n', h, h', -, hlt⟩ := lem_vwf_forward D [] (.nil _)
  simp [Cursor.ix, h, h', hlt rfl]

/-- A successor link raises the index strictly at some path of the position's
type: at `ε` for `advanceTags` (`tagNext`) and `after` (lem:vwf-forward), at
the replaced key for `advanceField`. -/
theorem IsSucc.ix_strict {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M) (hM : MEnv.WF DD Θ M)
    {l' l : Loc} (h : IsSucc C l' l) {τ : Ty} (hτ : PosTy DD Θ l.pos τ) {c c' : Cursor}
    (hc : MRes DD Θ M l c) (hc' : MRes DD Θ M l' c') : ∃ π, PathOf DD τ π ∧ c.ix π < c'.ix π := by
  obtain ⟨-, hform⟩ := h
  obtain ⟨τR, hR, hτp⟩ := hτ
  have hcur : IsCursor DD τ c := MRes.isCursor hM hc hR hτp
  rcases hform with ⟨K, hK⟩ | ⟨τ₀, hτ₀⟩ | ⟨K, k, t, hK⟩
  · have := ((hcr l' _ hK).2.2.2.1 l K rfl).2 c' c hc' hc
    subst this
    exact ⟨[], .nil _, by rw [Cursor.ix_tagNext_nil]; omega⟩
  · obtain ⟨D⟩ := ((hcr l' _ hτ₀).2.2.2.2.1 ⟨τ₀, l⟩ rfl).2 c' c hc' hc
    exact ⟨[], .nil _, D.ix_lt_nil⟩
  · obtain ⟨cK, g, hcK, ⟨D⟩, rfl⟩ := ((hcr l' _ hK).2.2.2.2.2 l K k t rfl).2 c' c hc' hc
    refine ⟨[⟨K, k⟩], ?_, ?_⟩
    · cases hcur with
      | mk _ i s fty hdom hfty hsub =>
        have hs : s ⟨K, k⟩ = some cK := by simpa [Cursor.proj] using hcK
        exact .cons _ _ _ _ ((hdom _).1 (by simp [hs])) (hfty _ _ hs) (.nil _)
    · rw [Cursor.ix_replace_self, Cursor.ix_sub hcK]
      exact D.ix_lt_nil

/-! ### The measure `μ` of a root location (step B) -/

open Classical in
/-- `μ(L) = Σ_{π ∈ paths(typeAt(τ_R, π_L))} M(L)(π)`, where `M` resolves `L`
and its position has a type; `0` otherwise. -/
noncomputable def muLoc (hwf : WfDecl DD) (M : MEnv) (l : Loc) : ℕ :=
  if h : (∃ c, MRes DD Θ M l c) ∧ ∃ τ, PosTy DD Θ l.pos τ then
    ∑ π ∈ (pathOf_finite hwf (Classical.choose h.2)).toFinset, (Classical.choose h.1).ix π
  else 0

theorem PosTy.functional {ρ : Pos} {τ₁ τ₂ : Ty} (h₁ : PosTy DD Θ ρ τ₁) (h₂ : PosTy DD Θ ρ τ₂) : τ₁ = τ₂ := by
  obtain ⟨τR, hR, h₁⟩ := h₁
  obtain ⟨τR', hR', h₂⟩ := h₂
  rw [hR] at hR'; cases hR'
  exact h₁.functional h₂

/-- A successor link raises `μ` strictly (step C, both root locations). -/
theorem IsSucc.mu_lt (hwf : WfDecl DD) {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M)
    (hM : MEnv.WF DD Θ M) {l' l : Loc} (h : IsSucc C l' l) (hd : MDef DD Θ M l) (hd' : MDef DD Θ M l')
    {τ : Ty} (hτ : PosTy DD Θ l.pos τ) : muLoc (Θ := Θ) hwf M l < muLoc (Θ := Θ) hwf M l' := by
  have hτ' : PosTy DD Θ l'.pos τ := h.1 ▸ hτ
  have h₁ : (∃ c, MRes DD Θ M l c) ∧ ∃ τ, PosTy DD Θ l.pos τ := ⟨hd, τ, hτ⟩
  have h₂ : (∃ c, MRes DD Θ M l' c) ∧ ∃ τ, PosTy DD Θ l'.pos τ := ⟨hd', τ, hτ'⟩
  rw [muLoc, dite_cond_eq_true (eq_true h₁), muLoc, dite_cond_eq_true (eq_true h₂)]
  have e₁ : Classical.choose h₁.2 = τ := PosTy.functional (Classical.choose_spec h₁.2) hτ
  have e₂ : Classical.choose h₂.2 = τ := PosTy.functional (Classical.choose_spec h₂.2) hτ'
  have hc := Classical.choose_spec h₁.1
  have hc' := Classical.choose_spec h₂.1
  have hfin : ∀ (τ₁ : Ty) (hf : {π | PathOf DD τ₁ π}.Finite), τ₁ = τ →
      ∀ π, π ∈ hf.toFinset ↔ PathOf DD τ π := by
    rintro τ₁ hf rfl π; simp
  have hs : (pathOf_finite hwf (Classical.choose h₂.2)).toFinset =
      (pathOf_finite hwf (Classical.choose h₁.2)).toFinset := by
    ext π; rw [hfin _ _ e₂, hfin _ _ e₁]
  rw [hs]
  refine Finset.sum_lt_sum (fun π hπ => ?_) ?_
  · exact IsSucc.ix_le hcr hM l' l h τ hτ π ((hfin _ _ e₁ π).1 hπ) _ _ hc hc'
  · obtain ⟨π, hπ, hlt⟩ := IsSucc.ix_strict hcr hM h hτ hc hc'
    exact ⟨π, (hfin _ _ e₁ π).2 hπ, hlt⟩

/-! ### Scope discipline at the nodes of a derivation (step C, two `letloc` binders) -/

/-- A node's subject satisfies the scope discipline (def:singlybound's
main-expression scope, with uniqueness among its own binders). -/
def DNode.Scoped : DNode DD FD → Prop
  | .e _ J _ => ScopeA J.e
  | .p _ J _ => ScopeAP J.pat

/-- The atoms occurring in a node's subject. -/
def DNode.subjAtoms : DNode DD FD → List Atom
  | .e _ J _ => J.e.atoms
  | .p _ J _ => J.pat.atoms

theorem ScopeA.letregion {R : Region} {τ : Ty} {e : Expr} (h : ScopeA (.letregion R τ e)) : ScopeA e := by
  simpa [ScopeA, Expr.atomBinders, Expr.atoms, Expr.locs] using h

theorem DNode.child_scoped {n c : DNode DD FD} (hs : n.Scoped) (hc : c ∈ n.children) : c.Scoped := by
  cases n with
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact (ScopeAP.mk hs).1
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨h1, h2, -, -⟩ := ScopeA.letE hs
      rcases hc with rfl | rfl
      · exact h1
      · exact h2
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · exact scopeA_val v
      · exact (ScopeA.case hs i.1 i.2).1
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain hbelow
        hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact scopeA_val _
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc; exact scopeA_val _
    | tRegion =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ScopeA.letregion hs
    | tStart =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact (ScopeA.letloc hs).1
    | tAdvTags =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact (ScopeA.letloc hs).1
    | tAdvField =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact (ScopeA.letloc hs).1
    | tAfter =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact (ScopeA.letloc hs).1

theorem Val.getD_locs_sub {vs : List Val} {j : ℕ} {v₀ : Var} {l : Loc}
    (h : l ∈ (vs.getD j (.var v₀)).locs) : l ∈ vs.flatMap Val.locs := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hv : vs[j]? with
  | none => rw [hv] at h; simp [Val.locs] at h
  | some v =>
    rw [hv] at h
    exact List.mem_flatMap.2 ⟨v, List.mem_of_getElem? hv, h⟩

theorem Pat.locs_sub_listLocs {p : Pat} {ps : List Pat} (hp : p ∈ ps) {l : Loc} (hl : l ∈ p.locs) :
    l ∈ Pat.listLocs ps := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [List.mem_cons] at hp
    simp only [Pat.listLocs, List.mem_append]
    rcases hp with rfl | hp
    · exact Or.inl hl
    · exact Or.inr (ih hp)

/-- A premise's subject occurs in its conclusion's. -/
theorem DNode.child_subjAtoms {n c : DNode DD FD} (hc : c ∈ n.children) {x : Atom}
    (hx : x ∈ c.subjAtoms) : x ∈ n.subjAtoms := by
  cases n with
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [DNode.subjAtoms, Expr.atoms, Pat.atoms, locAtoms, List.mem_map, Pat.locs,
        List.mem_append] at hx ⊢
      obtain ⟨l, hl, rfl⟩ := hx; exact ⟨l, Or.inr hl, rfl⟩
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [DNode.subjAtoms, Expr.atoms, locAtoms, List.mem_map, Expr.locs, List.mem_cons,
          List.mem_append] at hx ⊢ <;>
        obtain ⟨l', hl, rfl⟩ := hx
      · exact ⟨l', Or.inr (Or.inl hl), rfl⟩
      · exact ⟨l', Or.inr (Or.inr hl), rfl⟩
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩ <;>
        simp only [DNode.subjAtoms, Expr.atoms, Pat.atoms, locAtoms, List.mem_map, Expr.locs,
          List.mem_append] at hx ⊢ <;>
        obtain ⟨l', hl, rfl⟩ := hx
      · exact ⟨l', Or.inl hl, rfl⟩
      · exact ⟨l', Or.inr (Pat.locs_sub_listLocs (List.getElem_mem i.2) hl), rfl⟩
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain hbelow
        hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;>
        simp only [DNode.subjAtoms, Expr.atoms, locAtoms, List.mem_map, Expr.locs, List.mem_cons] at hx ⊢ <;>
        obtain ⟨l', hl, rfl⟩ := hx <;>
        exact ⟨l', Or.inr (Val.getD_locs_sub hl), rfl⟩
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      simp only [DNode.subjAtoms, Expr.atoms, locAtoms, List.mem_map, Expr.locs, List.mem_append] at hx ⊢
      obtain ⟨l', hl, rfl⟩ := hx
      exact ⟨l', Or.inr (List.mem_flatMap.2 ⟨_, List.getElem_mem i.2, hl⟩), rfl⟩
    | tRegion =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simpa [DNode.subjAtoms, Expr.atoms, Expr.locs] using hx
    | tStart | tAdvTags | tAdvField | tAfter =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [DNode.subjAtoms, Expr.atoms, locAtoms, List.mem_map, Expr.locs, List.mem_cons,
        List.mem_append] at hx ⊢
      obtain ⟨l', hl, rfl⟩ := hx
      exact ⟨l', Or.inr (Or.inr hl), rfl⟩

theorem DNode.sub_subjAtoms : ∀ (r : List ℕ) (n m : DNode DD FD), n.subAt r = some m →
    ∀ x, x ∈ m.subjAtoms → x ∈ n.subjAtoms
  | [], n, m, h, x, hx => by simp only [DNode.subAt, Option.some.injEq] at h; subst h; exact hx
  | i :: r, n, m, h, x, hx => by
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    exact DNode.child_subjAtoms (List.mem_of_getElem? hc) (DNode.sub_subjAtoms r c m h x hx)

/-- A `letloc`'s location expression occurs in its subject. -/
theorem DNode.letloc_le_atoms {n : DNode DD FD} {l : Loc} {le : LocExpr} (h : n.letlocEntry = some (l, le))
    {x : Atom} (hx : x ∈ locAtoms le.locs) : x ∈ n.subjAtoms := by
  cases n with
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h
  | e Θ J D =>
    cases D <;> simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      (obtain ⟨rfl, rfl⟩ := h
       simp only [DNode.subjAtoms, Expr.atoms, locAtoms, List.mem_map, Expr.locs, List.mem_cons,
         List.mem_append] at hx ⊢
       obtain ⟨l', hl, rfl⟩ := hx
       exact ⟨l', Or.inr (Or.inl hl), rfl⟩)

theorem DNode.binder_letlocEntry {n : DNode DD FD} {b : Loc} (h : n.binder = some b) :
    ∃ le, n.letlocEntry = some (b, le) := by
  cases n with
  | p Θ J D => cases D; simp [DNode.binder] at h
  | e Θ J D => cases D <;> simp [DNode.binder] at h <;> subst h <;> exact ⟨_, rfl⟩

/-- At a `letloc` node: its bound atom is not named by its own location
expression, and no atom its body binds is either (`ScopeA.letloc`). -/
theorem DNode.letloc_scope {n : DNode DD FD} (hs : n.Scoped) {l : Loc} {le : LocExpr}
    (h : n.letlocEntry = some (l, le)) :
    l.atom ∉ locAtoms le.locs ∧ ∀ c ∈ n.children, ∀ x ∈ c.boundList, x ∉ locAtoms le.locs := by
  cases n with
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h
  | e Θ J D =>
    cases D <;> simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      (obtain ⟨rfl, rfl⟩ := h
       obtain ⟨-, -, h1, h2⟩ := ScopeA.letloc hs
       refine ⟨h1, fun c hc x hx => ?_⟩
       simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
       exact (h2 x hx).1)

/-- Two premises of one rule: an atom bound in one occurs in the other's
subject nowhere. -/
theorem DNode.sibling_scope {n ci cj : DNode DD FD} (hs : n.Scoped) {i j : ℕ} (hij : i ≠ j)
    (hi : n.children[i]? = some ci) (hj : n.children[j]? = some cj) {x : Atom} (hx : x ∈ ci.boundList) :
    x ∉ cj.subjAtoms := by
  have hvb : ∀ {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J) (v : Val), J.e = .val v → (DNode.e _ J D).boundList = [] := by
    intro _ J D v hv; simp [DNode.boundList, hv, Expr.atomBinders]
  cases n with
  | p Θ J D =>
    cases D
    simp only [DNode.children] at hi hj
    have := (List.getElem?_eq_some_iff.1 hi).1; have := (List.getElem?_eq_some_iff.1 hj).1
    simp at *; omega
  | e Θ J D =>
    cases D with
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      obtain ⟨-, -, h12, h21⟩ := ScopeA.letE hs
      match i, j, hi, hj with
      | 0, 0, _, _ => exact absurd rfl hij
      | 1, 1, _, _ => exact absurd rfl hij
      | 0, 1, hi, hj =>
        simp only [DNode.children, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hi hj
        subst hi hj
        exact (h12 x hx).1
      | 1, 0, hi, hj =>
        simp only [DNode.children, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hi hj
        subst hi hj
        exact (h21 x hx).1
      | k + 2, _, hi, _ => simp [DNode.children] at hi
      | _, k + 2, _, hj => simp [DNode.children] at hj
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat =>
      cases i with
      | zero =>
        simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        simp [DNode.boundList, Expr.atomBinders] at hx
      | succ i =>
        simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hi
        obtain ⟨hi', rfl⟩ : ∃ h : i < pats.length, DNode.p _ _ (Dpat ⟨i, h⟩) = ci := by
          by_cases h : i < pats.length
          · simp [h] at hi; exact ⟨h, hi⟩
          · simp [h] at hi
        obtain ⟨-, hsc⟩ := ScopeA.case hs i hi'
        have hx' := hsc x hx
        cases j with
        | zero =>
          simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
          simpa [DNode.subjAtoms, Expr.atoms, Expr.locs] using hx'.1
        | succ j =>
          simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hj
          by_cases h : j < pats.length
          · simp [h] at hj; subst hj
            exact hx'.2 j h (by omega)
          · simp [h] at hj
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain hbelow
        hAentry hUfac hUself hF Dfac Dself =>
      have hmem := List.mem_of_getElem? hi
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hmem
      rcases hmem with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [DNode.boundList, Expr.atomBinders] at hx
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      have hmem := List.mem_of_getElem? hi
      simp only [DNode.children, List.mem_ofFn] at hmem
      obtain ⟨k, rfl⟩ := hmem
      simp [DNode.boundList, Expr.atomBinders] at hx
    | _ =>
      simp only [DNode.children] at hi hj
      have := (List.getElem?_eq_some_iff.1 hi).1; have := (List.getElem?_eq_some_iff.1 hj).1
      simp at * <;> omega

/-- Scope discipline at a derivation's nodes: a `letloc` whose location
expression names an atom a `letloc` `B` binds stands inside `B`'s
continuation (def:singlybound's main-expression scope). -/
theorem DNode.scope_below : ∀ (a : List ℕ) (E B : DNode DD FD) {b : Loc}, E.Scoped →
    E.subAt a = some B → B.binder = some b →
    ∀ (a' : List ℕ) (B' : DNode DD FD) {l' : Loc} {le' : LocExpr}, E.subAt a' = some B' →
      B'.letlocEntry = some (l', le') → b.atom ∈ locAtoms le'.locs → ∃ r, a' = a ++ 0 :: r
  | [], E, B, b, hs, hB, hb, a', B', l', le', hB', hle', hx => by
    simp only [DNode.subAt, Option.some.injEq] at hB; subst hB
    obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
    cases a' with
    | nil =>
      simp only [DNode.subAt, Option.some.injEq] at hB'; subst hB'
      rw [hle] at hle'
      simp only [Option.some.injEq, Prod.mk.injEq] at hle'
      obtain ⟨rfl, rfl⟩ := hle'
      exact absurd hx (DNode.letloc_scope hs hle).1
    | cons i r =>
      have hlen := E.children_len_unary (E.letlocEntry_rule hle)
      simp only [DNode.subAt, Option.bind_eq_some_iff] at hB'
      obtain ⟨c, hc, -⟩ := hB'
      have := (List.getElem?_eq_some_iff.1 hc).1
      exact ⟨r, by simp only [List.nil_append, List.cons.injEq, and_true]; omega⟩
  | i :: a, E, B, b, hs, hB, hb, a', B', l', le', hB', hle', hx => by
    simp only [DNode.subAt, Option.bind_eq_some_iff] at hB
    obtain ⟨ci, hci, hB⟩ := hB
    have hxb : b.atom ∈ ci.boundList := DNode.binder_mem_bound a ci B hB hb
    cases a' with
    | nil =>
      simp only [DNode.subAt, Option.some.injEq] at hB'; subst hB'
      exact absurd hx ((DNode.letloc_scope hs hle').2 ci (List.mem_of_getElem? hci) _ hxb)
    | cons j r =>
      simp only [DNode.subAt, Option.bind_eq_some_iff] at hB'
      obtain ⟨cj, hcj, hB'⟩ := hB'
      by_cases hij : i = j
      · subst hij
        rw [hci] at hcj; cases hcj
        obtain ⟨r', hr'⟩ := DNode.scope_below a ci B (DNode.child_scoped hs (List.mem_of_getElem? hci)) hB hb
          r B' hB' hle' hx
        exact ⟨r', by rw [hr']; rfl⟩
      · exact absurd (DNode.sub_subjAtoms r cj B' hB' _ (DNode.letloc_le_atoms hle' hx))
          (DNode.sibling_scope hs hij hci hcj hxb)

/-! ### The rank (step B) and the link lemma (step C) -/

open Classical in
/-- The rank of a location, fixed once for `E`: `(1, |a|)` when the `letloc` at
address `a` binds its atom, `(0, μ)` otherwise. -/
noncomputable def rankLoc (E : DNode DD FD) (hwf : WfDecl DD) (M : MEnv) (l : Loc) : ℕ ×ₗ ℕ :=
  if h : ∃ a B b, E.subAt a = some B ∧ B.binder = some b ∧ b.atom = l.atom then
    toLex (1, (Classical.choose h).length)
  else toLex (0, muLoc (Θ := E.theta) hwf M l)

theorem rankLoc_bound {E : DNode DD FD} (hnd : E.boundList.Nodup) (hwf : WfDecl DD) (M : MEnv)
    {a : List ℕ} {B : DNode DD FD} {b : Loc} (hB : E.subAt a = some B) (hb : B.binder = some b)
    {l : Loc} (hl : b.atom = l.atom) : rankLoc E hwf M l = toLex (1, a.length) := by
  have h : ∃ a B b, E.subAt a = some B ∧ B.binder = some b ∧ b.atom = l.atom := ⟨a, B, b, hB, hb, hl⟩
  rw [rankLoc, dite_cond_eq_true (eq_true h)]
  obtain ⟨B', b', hB', hb', hl'⟩ := Classical.choose_spec h
  rw [DNode.binder_unique _ a E B' B hnd hB' hB hb' hb (hl'.trans hl.symm)]

theorem rankLoc_free {E : DNode DD FD} (hwf : WfDecl DD) (M : MEnv) {l : Loc}
    (h : ¬ ∃ a B b, E.subAt a = some B ∧ B.binder = some b ∧ b.atom = l.atom) :
    rankLoc E hwf M l = toLex (0, muLoc (Θ := E.theta) hwf M l) := by
  rw [rankLoc, dite_cond_eq_false (eq_false h)]

/-- Step C: at any judgment of `E`, a `C` entry's argument ranks strictly below
its key. Root entries: `μ` rises (lem:chain-forward, one link, strict at some
path); a `letloc`'s entry over a root argument: first component; two `letloc`
binders: the recording one stands inside the other's continuation
(`DNode.scope_below`). -/
theorem rank_link (hwf : WfDecl DD) (E : DNode DD FD) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {S : Store} {M : MEnv} (hcr : CReal DD E.theta S E.inC M) (hM : MEnv.WF DD E.theta M)
    {p : List ℕ} {n : DNode DD FD} (hn : E.subAt p = some n) {k' k : Loc} (hs : IsSucc n.inC k' k) :
    rankLoc E hwf M k < rankLoc E hwf M k' := by
  obtain ⟨e, he, hpred⟩ : ∃ e, n.inC k' = some e ∧ e.pred = some k := by
    rcases hs.2 with ⟨K, h⟩ | ⟨τ₀, h⟩ | ⟨K, j, t, h⟩ <;> exact ⟨_, h, rfl⟩
  have hkat : k.atom ∈ locAtoms e.locs := by
    cases e <;> simp only [LocExpr.pred, Option.some.injEq, reduceCtorEq] at hpred <;> subst hpred <;>
      simp [LocExpr.locs, locAtoms]
  rcases E.inC_decomp p n hn k' e he with hroot | ⟨a₀, r, B', -, -, hB', hBe⟩
  · -- a root entry: no `letloc` of `E` binds either atom (lem:pinned through lem:cenv)
    have free : ∀ l : Loc, l.atom ∈ E.inC.atoms →
        ¬ ∃ a B b, E.subAt a = some B ∧ B.binder = some b ∧ b.atom = l.atom := by
      rintro l hl ⟨a, B, b, hB, hb, hbl⟩
      obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
      exact letloc_not_rootC E hB hle (hbl ▸ hl)
    rw [rankLoc_free hwf M (free k ⟨k', e, hroot, Or.inr hkat⟩),
      rankLoc_free hwf M (free k' ⟨k', e, hroot, Or.inl rfl⟩)]
    have hs' : IsSucc E.inC k' k := by
      refine ⟨hs.1, ?_⟩
      have h := hs.2
      rw [he] at h; rw [hroot]; exact h
    -- the predecessor's position is typed at `E`'s `Θ` (M resolves it there)
    have hτ : ∃ τ, PosTy DD E.theta k.pos τ := by
      obtain ⟨c, π₀, π₁, τR, τ₀, c₀, -, hpath, hθ, ht, hpo, -⟩ := (hcr k' e hroot).2.1 k hpred
      obtain ⟨τ', ht'⟩ := hpo.typeAt
      exact ⟨τ', τR, hθ, hpath ▸ (ht.append π₁ τ').2 ht'⟩
    obtain ⟨τ, hτ⟩ := hτ
    have hlt := IsSucc.mu_lt hwf hcr hM hs' ((hcr k' e hroot).2.1 k hpred) (hcr k' e hroot).1 hτ
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩)
  · -- the key is bound by the `letloc` `B'` recording the entry
    rw [rankLoc_bound hnd hwf M hB' (DNode.letlocEntry_binder hBe) rfl]
    by_cases hb : ∃ a B b, E.subAt a = some B ∧ B.binder = some b ∧ b.atom = k.atom
    · obtain ⟨a, B, b, hB, hbB, hba⟩ := hb
      rw [rankLoc_bound hnd hwf M hB hbB hba]
      obtain ⟨r', hr'⟩ := DNode.scope_below a E B hsc hB hbB a₀ B' hB' hBe (hba ▸ hkat)
      subst hr'
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by simp⟩)
    · rw [rankLoc_free hwf M hb]
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl Nat.zero_lt_one)

/-! ### lem:stranded-chain -/

/-- A successor stands at its predecessor's position. -/
theorem ConsSucc.pos {E : DNode DD FD} {l l' : Loc} (h : ConsSucc E l l') : l'.pos = l.pos := by
  obtain ⟨a, n, -, hm⟩ := h
  cases n with
  | p Θ J D => cases D; exact hm.elim
  | e Θ J D =>
    cases D <;> try exact hm.elim
    obtain ⟨rfl, t, -, rfl⟩ := hm
    rfl

/-- A value premise carries its parent's input `U`. -/
theorem DNode.valuePremise_inU {n₀ m : DNode DD FD} {i : ℕ}
    (hr : n₀.rule = .tData ∨ n₀.rule = .tApp ∨ (n₀.rule = .tCase ∧ i = 0))
    (hm : n₀.children[i]? = some m) : m.inU = n₀.inU := by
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

/-- The core of lem:stranded-chain: no member of the succession stands in the
consumable-value set at any boundary. By well-founded induction on the rank:
a member in `U` is consumed on a branch (cor:claim-removal-reader-first); its
factored-field site is refused by the hypothesis; at its chain site the
consuming rule's destination is a successor of lower rank (its chain of `C`
entries, step D) standing in that rule's output `U`. -/
theorem stranded_chain_core (hwf : WfDecl DD) (E : DNode DD FD) (hcc : E.CC)
    (hout : ∀ l ∈ E.outU, l.pos.path = []) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {S : Store} {M : MEnv} (hcr : CReal DD E.theta S E.inC M) (hM : MEnv.WF DD E.theta M)
    {ρ0 : Pos} {κ : Key} {l₀ : Loc} (hl₀ : l₀.pos = ρ0.child κ)
    (hyp : ∀ l ∈ ConsSuccession E l₀, ∀ c Cn, E.subAt c = some Cn → Cn.rule = .tData →
      l ∈ Cn.inU → l ∉ Cn.outU → (⟨l.atom, ρ0⟩ : Loc) ∉ Cn.inN) :
    ∀ l ∈ ConsSuccession E l₀, ∀ b ∈ Boundaries E, l ∉ BoundaryU E b := by
  -- every member stands at `ρ0.κ`
  have hposm : ∀ l ∈ ConsSuccession E l₀, l.pos = ρ0.child κ := by
    intro l hl
    induction hl with
    | refl => exact hl₀
    | tail _ h ih => rw [h.pos, ih]
  suffices H : ∀ r : ℕ ×ₗ ℕ, ∀ l ∈ ConsSuccession E l₀, rankLoc E hwf M l = r →
      ∀ b ∈ Boundaries E, l ∉ BoundaryU E b from fun l hl => H _ l hl rfl
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
  intro l hl hr b hb hlb
  have hlp := hposm l hl
  have hxE : l ∉ BoundaryU E ([], true) := by
    intro h
    have h' := hout _ (by simpa [BoundaryU, DNode.subAt] using h)
    rw [hlp] at h'; simp [Pos.child] at h'
  obtain ⟨β, hβ, hbβ, -⟩ := (flow_comparable_iff_branch E hb hb).1 (Or.inl .refl)
  obtain ⟨c, ⟨Cn, hCn, hrC, -, hcoβ, hxC, hxC'⟩, -, -, -⟩ :=
    cor_claim_removal_reader_first E hcc hlb hxE (Or.inr (by rw [hlp]; simp [Pos.child])) hβ hbβ
  have hs := lem_claim_site Cn hrC hxC hxC'
  have hno := hyp l hl c Cn hCn hrC hxC hxC'
  cases Cn with
  | p Θ JC DC => cases DC; simp [DNode.rule] at hrC
  | e Θ JC DC =>
    cases DC with
    | tData Γc Sgc Cc Ac Nc Uc K L ρC vsC τC τRC τs ls ls' F hK hRC hτC hnC hl₀' hfac htags hafter hNC
        hlinkC hNchain hbelow hAentry hUfac hUself hFC Dfac Dself =>
      rcases hs.1 with ⟨⟨hxa, j, -, -, hxp⟩, -⟩ | ⟨⟨-, t, ht, hxt, -⟩, -⟩
      · -- the factored-field site: `C`'s destination is `L_x^{ρ0}`, pending at `In(C)`
        have hρ : ρ0 = ρC := by
          rw [hlp] at hxp
          simp only [Pos.child, Pos.mk.injEq] at hxp
          obtain ⟨hreg, hpath⟩ := hxp
          obtain ⟨hp, -⟩ := List.append_inj' hpath rfl
          obtain ⟨R₁, p₁⟩ := ρ0
          obtain ⟨R₂, p₂⟩ := ρC
          simp only at hreg hp
          subst hreg; subst hp; rfl
        apply hno
        rw [hρ, hxa]
        exact hNC
      · -- the self-recursive chain site: the destination is a successor of lower rank
        have link : ∀ k' k : Atom, IsSucc Cc ⟨k', ρC⟩ ⟨k, ρC⟩ →
            rankLoc E hwf M ⟨k, ρC⟩ < rankLoc E hwf M ⟨k', ρC⟩ :=
          fun k' k h => rank_link hwf E hnd hsc hcr hM (n := .e _ _ _) hCn h
        set m := numFactored τs τC with hm
        have hmle : m ≤ τs.length := numFactored_le τs τC
        -- along the field links: `L = L₀, L₁, …, L_m`
        have fields : ∀ i, i ≤ m → rankLoc E hwf M ⟨ls 0, ρC⟩ ≤ rankLoc E hwf M ⟨ls i, ρC⟩ := by
          intro i
          induction i with
          | zero => intro _; exact le_rfl
          | succ i ih =>
            intro hi
            have hlt : i < τs.length := by omega
            have hf := hfac (i + 1) (by omega) hi τs[i] (by simp [List.getElem?_eq_getElem hlt])
            have := link (ls (i + 1)) (ls i) ⟨rfl, Or.inr (Or.inr ⟨K, i + 1, _, by simpa using hf⟩)⟩
            exact (ih (by omega)).trans this.le
        -- `L'_0` records `advanceTags(L_m, K)`
        have hp : τs.length - m > 0 := by omega
        have htag := link (ls' 0) (ls m) ⟨rfl, Or.inl ⟨K, htags hp⟩⟩
        -- along the chain: `L'_0, …, L'_t`
        have chain : ∀ k, k ≤ t → rankLoc E hwf M ⟨ls' 0, ρC⟩ ≤ rankLoc E hwf M ⟨ls' k, ρC⟩ := by
          intro k
          induction k with
          | zero => intro _; exact le_rfl
          | succ k ih =>
            intro hk
            have ha := hafter (k + 1) (by omega) (by omega)
            have := link (ls' (k + 1)) (ls' k) ⟨rfl, Or.inr (Or.inl ⟨τC, by simpa using ha⟩)⟩
            exact (ih (by omega)).trans this.le
        have hlt : rankLoc E hwf M ⟨L, ρC⟩ < rankLoc E hwf M l := by
          rw [hxt, ← hl₀']
          exact lt_of_le_of_lt (fields m le_rfl) (lt_of_lt_of_le htag (chain t le_rfl))
        have hsucc : ConsSucc E l ⟨L, ρC⟩ := ⟨c, _, hCn, rfl, t, ht, hxt⟩
        refine ih _ (hr ▸ hlt) ⟨L, ρC⟩ (hl.tail hsucc) rfl (c, true) (hβ.1 hcoβ) ?_
        rw [BoundaryU_at hCn]
        simp [DNode.outU]
    | _ => simp [DNode.rule] at hrC

/-- lem:stranded-chain at any clause-complete derivation node, of the expression
judgment or of T-Pattern's clause judgment; binder uniqueness and scope
discipline of its term are `E.boundList.Nodup` and `E.Scoped`, as for
lem:root-atom-unbound. -/
theorem lem_stranded_chain_node (hwf : WfDecl DD) (E : DNode DD FD) (hcc : E.CC)
    (hout : ∀ l ∈ E.outU, l.pos.path = []) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {S : Store} {M : MEnv} (hcr : CReal DD E.theta S E.inC M) (hM : MEnv.WF DD E.theta M)
    {ρ0 : Pos} {κ : Key} {l₀ : Loc} (hl₀ : l₀.pos = ρ0.child κ)
    (hyp : ∀ l ∈ ConsSuccession E l₀, ∀ c Cn, E.subAt c = some Cn → Cn.rule = .tData →
      l ∈ Cn.inU → l ∉ Cn.outU → (⟨l.atom, ρ0⟩ : Loc) ∉ Cn.inN)
    {p : List ℕ} {Jn : DNode DD FD} (hJ : E.subAt p = some Jn) : l₀ ∉ Jn.inU := by
  have core := stranded_chain_core hwf E hcc hout hnd hsc hcr hM hl₀ hyp l₀ .refl
  by_cases hv : E.IsValuePremiseAt p
  · obtain ⟨a₀, i, rfl, n₀, hn₀, hr₀⟩ := hv
    rw [E.subAt_append a₀ i n₀ hn₀] at hJ
    have hn₀v : ¬ E.IsValuePremiseAt a₀ := fun h => by
      have := DNode.children_of_valuePremise hn₀ h
      rw [this] at hJ; simp at hJ
    have := core (a₀, false) ⟨by simp [hn₀], hn₀v⟩
    rw [BoundaryU_at hn₀] at this
    simpa [DNode.valuePremise_inU hr₀ hJ] using this
  · have := core (p, false) ⟨by simp [hJ], hv⟩
    rw [BoundaryU_at hJ] at this
    simpa using this

/-- lem:stranded-chain (Exclusion of a consumption succession without a parent
pending site). Let `⊢wfdecl` hold, `D` be clause-complete with every member of
its output `U` at the empty path, its term under global binder uniqueness and
scope discipline, its input `C` realized by `M` over `S` (clause
swf:constraints, `CReal`) with `M` of its sort. Fix `ρ0`, a key `κ`, and
`L_succ,0` at `ρ0.κ`. If no member of `L_succ,0`'s consumption succession has,
on its own atom, `ρ0` in the input `N` of a T-DataConstructor of `D` that
consumes it, then no judgment of `D` (value premises included) holds
`L_succ,0` in its input `U`. -/
theorem lem_stranded_chain (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hout : ∀ l ∈ J.U', l.pos.path = []) {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀)
    {S : Store} {M : MEnv} (hcr : CReal DD Θ S J.C M) (hM : MEnv.WF DD Θ M)
    {ρ0 : Pos} {κ : Key} {l₀ : Loc} (hl₀ : l₀.pos = ρ0.child κ)
    (hyp : ∀ l ∈ ConsSuccession (DNode.e _ J D) l₀, ∀ c Cn, (DNode.e _ J D).subAt c = some Cn →
      Cn.rule = .tData → l ∈ Cn.inU → l ∉ Cn.outU → (⟨l.atom, ρ0⟩ : Loc) ∉ Cn.inN)
    {p : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt p = some Jn) : l₀ ∉ Jn.inU := by
  set E := DNode.e _ J D
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  exact lem_stranded_chain_node hwf E hcc hout hnd hsc hcr hM hl₀ hyp hJ

end SoCal
