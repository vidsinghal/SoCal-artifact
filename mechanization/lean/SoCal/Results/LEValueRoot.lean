/-
lem:preservation-le, the value restriction, read at `D_root` (steps V0–V2 of
`Results/LEValue`): the structural facts the reading needs.

* A `C` entry at a key whose atom no `letloc` binds is the root's own
  (lem:cenv read along a path).
* A let-descendant's term sits in its root's under a `let` context.
* An atom occurring in both halves of a `let` of the root term is bound by no
  binder of it (def:singlybound's scope counts).
* A node of a `Q`-restriction is a node of the restricted derivation, with the
  same rule and judgment up to `A`.
* Only a value node stands at a value premise.
-/
import SoCal.Results.LEValueAscent
import SoCal.Results.LEKeyRestrict
import SoCal.Results.LESingly
import SoCal.Results.RootNode
import SoCal.Results.CallCone

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### `C` at a free key -/

/-- lem:cenv at a key whose atom no `letloc` of the root binds: every judgment
reads the root's entry there. -/
theorem DNode.cAlong_free : ∀ (a : List ℕ) (root : DNode DD FD) {k : Loc},
    FreeAtom root k.atom → root.cAlong a k = root.inC k
  | [], root, k, _ => rfl
  | i :: a, root, k, hf => by
    simp only [DNode.cAlong]
    cases hc : root.children[i]? with
    | none => rfl
    | some c =>
      simp only
      have hfc : FreeAtom c k.atom := FreeAtom.child hc hf
      rw [DNode.cAlong_free a c hfc, root.children_inC (List.mem_of_getElem? hc), DNode.childC]
      cases hl : root.letlocEntry with
      | none => rfl
      | some p =>
        obtain ⟨l, le⟩ := p
        simp only
        have hkl : k ≠ l := by
          rintro rfl
          exact hf ⟨[], root, k, rfl, DNode.letlocEntry_binder hl, rfl⟩
        rw [Function.update_of_ne hkl]

/-- A node's own `C` at a free key is the root's. -/
theorem DNode.inC_free {root : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : root.subAt a = some n)
    {k : Loc} (hf : FreeAtom root k.atom) : n.inC k = root.inC k := by
  rw [DNode.inC_cAlong root a n hn, DNode.cAlong_free a root hf]

/-! ### Only values at value premises -/

theorem HasType.val_rule {J : Judg} (D : HasType DD FD Θ J) {v : Val} (hv : J.e = .val v) :
    (DNode.e _ J D).rule = .tVar ∨ (DNode.e _ J D).rule = .tLoc := by
  cases D <;> first | exact Or.inl rfl | exact Or.inr rfl | simp at hv

theorem DNode.valuePremise_rule {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hv : E.IsValuePremiseAt a) : n.rule = .tVar ∨ n.rule = .tLoc := by
  obtain ⟨a₀, i, rfl, m, hm, hr⟩ := hv
  have hc : m.children[i]? = some n := by rw [← E.subAt_append a₀ i m hm]; exact hn
  cases m with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
        hbelow hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.children, List.getElem?_append, List.getElem?_ofFn] at hc
      split_ifs at hc
      all_goals first
        | (simp only [Option.some.injEq] at hc; subst hc; exact HasType.val_rule _ rfl)
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [DNode.children, List.getElem?_ofFn] at hc
      split_ifs at hc
      simp only [Option.some.injEq] at hc; subst hc; exact HasType.val_rule _ rfl
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat =>
      simp only [DNode.rule, reduceCtorEq, false_or, true_and] at hr
      subst hr
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc; exact HasType.val_rule _ rfl
    | _ => simp [DNode.rule] at hr

theorem DNode.boundary_of_rule {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hr : n.rule ≠ .tVar ∧ n.rule ≠ .tLoc) (s : Bool) : (a, s) ∈ Boundaries E :=
  ⟨by simp [hn], fun hv => (DNode.valuePremise_rule hn hv).elim hr.1 hr.2⟩

/-! ### The root term around a let-descendant -/

theorem LetDescends.ctx {d root : Node Θ DD FD} (h : LetDescends Θ DD FD d root) :
    ∃ G : Ctx, root.1.e = G.fill d.1.e := by
  induction h with
  | refl => exact ⟨.hole, rfl⟩
  | step Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ _ ih =>
    obtain ⟨G, hG⟩ := ih
    exact ⟨.letC x ⟨τ₁, l⟩ G e₂, by simp only [Ctx.fill]; rw [← hG]⟩

/-- The binders standing in a `let` context's continuations. -/
def Ctx.boundAtomsList : Ctx → List (Atom × Expr)
  | .hole => []
  | .letC _ _ G e₂ => G.boundAtomsList ++ e₂.atomBinders

/-- A binder standing in a `let` context occurs in the filled term once more
than in its body, plus the filler's occurrences. -/
theorem Ctx.count_binder (G : Ctx) (X : Expr) {a : Atom} {b : Expr} (h : (a, b) ∈ G.boundAtomsList) :
    b.atoms.count a + 1 + X.atoms.count a ≤ (G.fill X).atoms.count a := by
  induction G with
  | hole => simp [Ctx.boundAtomsList] at h
  | letC y t G e₂ ih =>
    simp only [Ctx.boundAtomsList, List.mem_append] at h
    have hX := Ctx.count_fill_atoms G X a
    simp only [Ctx.fill, Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
      List.count_cons, List.count_append] at hX ih ⊢
    rcases h with h | h
    · have := ih h; split_ifs <;> omega
    · have := Expr.count_atomBinder e₂ a b h
      simp only [Expr.atoms, locAtoms] at this
      split_ifs <;> omega

theorem Ctx.atomBinders_fill_cases (G : Ctx) (X : Expr) {p : Atom × Expr} (h : p ∈ (G.fill X).atomBinders) :
    p ∈ X.atomBinders ∨ p ∈ G.boundAtomsList := by
  induction G with
  | hole => exact Or.inl h
  | letC y t G e₂ ih =>
    simp only [Ctx.fill, Expr.atomBinders, List.mem_append, Ctx.boundAtomsList] at h ⊢
    rcases h with h | h
    · rcases ih h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- An atom occurring in both halves of a `let` of the root term is bound by
no binder of it. -/
theorem singlyBound_both_free {G : Ctx} {x : Var} {t : LTy} {e₁ e₂ : Expr} {L₀ : Atom} {R₀ : Region}
    (hsb : SinglyBound (G.fill (.letE x t e₁ e₂)) FD L₀ R₀) {a : Atom} (h₁ : a ∈ e₁.atoms)
    (h₂ : a ∈ e₂.atoms) : a ∉ (G.fill (.letE x t e₁ e₂)).boundAtoms := by
  intro hb
  obtain ⟨⟨a', b⟩, hab, he⟩ := List.mem_map.1 hb
  simp only at he; subst he
  have hscope := hsb.2.2.1 _ hab
  simp only at hscope
  have hlet := Ctx.count_fill_atoms G (.letE x t e₁ e₂) a'
  have hc₁ := List.count_pos_iff.2 h₁
  have hc₂ := List.count_pos_iff.2 h₂
  have hlet' : e₁.atoms.count a' + e₂.atoms.count a' ≤ (Expr.letE x t e₁ e₂).atoms.count a' := by
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_append,
      List.count_cons]
    omega
  rcases Ctx.atomBinders_fill_cases G _ hab with h | h
  · simp only [Expr.atomBinders, List.mem_append] at h
    rcases h with h | h
    · exact (singlyBound_let_scope_atom hsb G rfl h).1 h₂
    · have := Expr.count_atomBinder e₂ a' b h
      omega
  · have := Ctx.count_binder G (.letE x t e₁ e₂) h
    omega

/-! ### Nodes of a restriction -/

theorem QRestriction.exists_node {Q : Finset Region} {M : MEnv} {D D₀ : Node Θ DD FD} (h : QRestriction Q M D D₀)
    {a : List ℕ} {n : DNode DD FD} (hn : (DNode.e _ _ D.2).subAt a = some n) :
    ∃ n₀, (DNode.e _ _ D₀.2).subAt a = some n₀ ∧ n.rule = n₀.rule ∧ n.Judgment = n₀.JudgR Q := by
  have := h.2 a
  rw [hn] at this
  cases h₀ : (DNode.e _ _ D₀.2).subAt a with
  | none => rw [h₀] at this; exact this.elim
  | some n₀ => rw [h₀] at this; exact ⟨n₀, rfl, this⟩

/-! ### Field links, monotonically -/

theorem InFieldLinks.mono {C C' : CEnv} (hsub : ∀ k le, C k = some le → C' k = some le) {l : Loc}
    (h : InFieldLinks C l) : InFieldLinks C' l := by
  obtain ⟨le, h₁, h₂⟩ := h; exact ⟨le, hsub _ _ h₁, h₂⟩

end SoCal
