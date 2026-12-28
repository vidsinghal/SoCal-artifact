/-
lem:nursery (Introduction of pending locations) and lem:ctor-out-pending
(Pending locations after construction).
-/
import SoCal.Results.AllocDomain

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A node's output pending-location set. -/
def DNode.outN : DNode DD FD → LocSet
  | .e _ J _ => J.N'
  | .p _ J _ => J.N'

/-- The location a `letloc` rule binds; the other rules bind none. -/
def DNode.binder : DNode DD FD → Option Loc
  | .e _ _ (.tStart (L := L) (R := R) ..) => some (Loc.root L R)
  | .e _ _ (.tAdvTags (L := L) (ρ := ρ) ..) => some ⟨L, ρ⟩
  | .e _ _ (.tAdvField (L := L) (ρ := ρ) ..) => some ⟨L, ρ⟩
  | .e _ _ (.tAfter (L := L) (ρ := ρ) ..) => some ⟨L, ρ⟩
  | _ => none

/-- The rule at `n` adds `x` to the pending-location set: `x` stands in a
premise's input or in the conclusion's output, yet neither in the rule's own
input nor in any premise's output, the two sources a rule may pass members
on from. -/
def DNode.Adds (n : DNode DD FD) (x : Loc) : Prop :=
  x ∉ n.inN ∧ (∀ c ∈ n.children, x ∉ c.outN) ∧ (x ∈ n.outN ∨ ∃ c ∈ n.children, x ∈ c.inN)

/-- What a node's addition satisfies: part 1 (built on the bound atom, at a
descendant of the bound position, and only at a `letloc` rule) and part 2
(no location on that atom in the rule's input `U`). -/
def DNode.AddOk (n : DNode DD FD) (x : Loc) : Prop :=
  ∃ b, n.binder = some b ∧ x.atom = b.atom ∧ x.pos.region = b.pos.region ∧
    InDesc DD n.theta b.pos.region b.pos.path x.pos.path ∧ ∀ u ∈ n.inU, u.atom ≠ x.atom

private theorem inDesc_self {ρ : Pos} {τR τ : Ty} (hR : Θ ρ.region = some τR)
    (hτ : TypeAt DD τR ρ.path τ) : InDesc DD Θ ρ.region ρ.path ρ.path :=
  ⟨τR, τ, [], hR, hτ, .nil _, by simp⟩

private theorem regPath_typeAt {R : Region} {π : Path} (h : RegPath DD Θ R π) :
    ∃ τR τ, Θ R = some τR ∧ TypeAt DD τR π τ := by
  obtain ⟨τR, hR, hp⟩ := h
  obtain ⟨τ, hτ⟩ := hp.typeAt
  exact ⟨τR, τ, hR, hτ⟩

private theorem fresh_U {L : Atom} {U : LocSet} (h : L ∉ LocSet.atoms U) {x : Loc} (hx : x.atom = L) :
    ∀ u ∈ U, u.atom ≠ x.atom := by
  rintro u hu e; exact h ⟨u, hu, e.trans hx⟩

/-- The rule-local content of lem:nursery, at one node of a clause-complete
derivation. -/
theorem DNode.nursery_local (n : DNode DD FD) (hcc : n.CC) (x : Loc) (h : n.Adds x) : n.AddOk x := by
  obtain ⟨hxN, hout, hin⟩ := h
  cases n with
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs _ _ _ _ _ _ _ D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left,
        DNode.outN, DNode.inN] at hout hin hxN
      rcases hin with h | h <;> exact absurd h (by assumption)
  | e Θ J D =>
    cases D with
    | tVar =>
      simp only [DNode.children, List.not_mem_nil, false_and, exists_false, or_false, DNode.outN,
        DNode.inN] at hin hxN
      exact absurd hin hxN
    | tLoc =>
      simp only [DNode.children, List.not_mem_nil, false_and, exists_false, or_false, DNode.outN,
        DNode.inN] at hin hxN
      exact absurd hin hxN
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        exists_eq_or_imp, exists_eq_left, DNode.outN, DNode.inN] at hout hin hxN
      rcases hin with h | h | h
      exacts [(hout.2 h).elim, (hxN h).elim, (hout.1 h).elim]
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat =>
      obtain ⟨hne, -, -⟩ := hcc
      have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
      simp only [DNode.children, List.mem_cons, List.mem_ofFn, forall_eq_or_imp, forall_exists_index,
        forall_apply_eq_imp_iff, exists_eq_or_imp, exists_exists_eq_and, DNode.outN, DNode.inN] at hout hin hxN
      rcases hin with h | h | ⟨i, h⟩
      exacts [(hout.2 ⟨0, h0⟩ h).elim, (hxN h).elim, (hxN h).elim]
    | tStart Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left,
        DNode.outN, DNode.inN] at hout hin hxN
      rcases hin with h | h
      · exact absurd h hout
      rcases h with h | ⟨hxa, hxr, hxp⟩
      · exact absurd h hxN
      obtain ⟨τR, hR, hp⟩ := hxp
      refine ⟨_, rfl, hxa, hxr, ⟨τR, τR, x.pos.path, hR, .nil _, hp, by simp [Loc.root]⟩,
        fresh_U hfresh.2.2.2.2.2 hxa⟩
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
        hothers hfresh hN'' hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left,
        DNode.outN, DNode.inN] at hout hin hxN
      rcases hin with h | ⟨h | ⟨hxa, hxr, hxp⟩, -⟩
      · exact absurd h hout
      · exact absurd h hxN
      exact ⟨_, rfl, hxa, hxr, hxr ▸ hxp, fresh_U hfresh.2.2.2.2.2 hxa⟩
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN''
        hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left,
        DNode.outN, DNode.inN] at hout hin hxN
      rcases hin with h | h | h
      · exact absurd h hout
      · exact absurd h hxN
      rw [Set.mem_singleton_iff] at h
      subst h
      obtain ⟨τR, τ, hR, hτ⟩ := regPath_typeAt hA.1
      exact ⟨_, rfl, rfl, rfl, inDesc_self hR hτ, fresh_U hfresh.2.2.2.2.2 rfl⟩
    | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
        hN'' hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left,
        DNode.outN, DNode.inN] at hout hin hxN
      rcases hin with h | h | ⟨hxa, hxr, hxp⟩
      · exact absurd h hout
      · exact absurd h hxN
      exact ⟨_, rfl, hxa, hxr, hxr ▸ hxp, fresh_U hfresh.2.2.2.2.2 hxa⟩
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn, DNode.outN, DNode.inN] at hin hxN
      rcases hin with h | ⟨c, (⟨j, rfl⟩ | ⟨j, rfl⟩), h⟩
      · exact absurd h.1.1.1 hxN
      · exact absurd h hxN
      · exact absurd h hxN
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro =>
      simp only [DNode.children, List.mem_ofFn, DNode.outN, DNode.inN] at hin hxN
      rcases hin with h | ⟨c, ⟨i, rfl⟩, h⟩
      · exact absurd h.1 hxN
      · exact absurd h hxN
    | tRegion Γ Sg C A N U A'' N' U' R τ e t hfresh D hne =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left,
        DNode.outN, DNode.inN] at hout hin hxN
      rcases hin with h | h <;> exact absurd h (by assumption)

/-- The members a rule adds to the pending-location set, read off its own
where-clause: a prefix rule's continuation input less its own input, and a
leaf rule's output less its input. T-Let, T-Case and T-Pattern hand the set
between their premises and the conclusion and add nothing of their own. -/
def DNode.addedN : DNode DD FD → LocSet
  | .e _ _ (.tRegion (N := N) (D := D) ..) => (DNode.e _ _ D).inN \ N
  | .e _ _ (.tStart (N := N) (D := D) ..) => (DNode.e _ _ D).inN \ N
  | .e _ _ (.tAdvTags (N := N) (D := D) ..) => (DNode.e _ _ D).inN \ N
  | .e _ _ (.tAdvField (N := N) (D := D) ..) => (DNode.e _ _ D).inN \ N
  | .e _ _ (.tAfter (N := N) (D := D) ..) => (DNode.e _ _ D).inN \ N
  | n@(.e _ _ (.tVar ..)) => n.outN \ n.inN
  | n@(.e _ _ (.tLoc ..)) => n.outN \ n.inN
  | n@(.e _ _ (.tData ..)) => n.outN \ n.inN
  | n@(.e _ _ (.tApp ..)) => n.outN \ n.inN
  | _ => ∅

/-- Every `DNode.Adds` member is a where-clause addition (`addedN` is the
larger set: it also holds an addition that survives to the continuation's
output). -/
theorem DNode.adds_addedN (n : DNode DD FD) (hcc : n.CC) (x : Loc) (h : n.Adds x) : x ∈ n.addedN := by
  have := n.nursery_local hcc x h
  obtain ⟨hxN, hout, hin⟩ := h
  obtain ⟨b, hb, -⟩ := this
  cases n with
  | p Θ J D => cases D; simp [DNode.binder] at hb
  | e Θ J D =>
    cases D <;> simp [DNode.binder] at hb <;>
      (simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left,
        DNode.outN, DNode.inN] at hout hin hxN;
       rcases hin with h | h
       · exact absurd h hout
       · exact ⟨h, hxN⟩)

/-- The rule-local content of lem:nursery at a where-clause addition. -/
theorem DNode.nursery_added (n : DNode DD FD) (x : Loc) (h : x ∈ n.addedN) : n.AddOk x := by
  cases n with
  | p Θ J D => cases D; exact absurd h (by simp [DNode.addedN])
  | e Θ J D =>
    cases D with
    | tVar => exact absurd h.1 h.2
    | tLoc => exact absurd h.1 h.2
    | tLet => exact absurd h (by simp [DNode.addedN])
    | tCase => exact absurd h (by simp [DNode.addedN])
    | tRegion => exact absurd h.1 h.2
    | tData => exact absurd h.1.1.1.1 h.2
    | tApp => exact absurd h.1.1 h.2
    | tStart Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D =>
      obtain ⟨h | ⟨hxa, hxr, hxp⟩, hxN⟩ := h
      · exact absurd h hxN
      obtain ⟨τR, hR, hp⟩ := hxp
      exact ⟨_, rfl, hxa, hxr, ⟨τR, τR, x.pos.path, hR, .nil _, hp, by simp [Loc.root]⟩,
        fresh_U hfresh.2.2.2.2.2 hxa⟩
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
        hothers hfresh hN'' hres hF D =>
      obtain ⟨⟨h | ⟨hxa, hxr, hxp⟩, -⟩, hxN⟩ := h
      · exact absurd h hxN
      exact ⟨_, rfl, hxa, hxr, hxr ▸ hxp, fresh_U hfresh.2.2.2.2.2 hxa⟩
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN''
        hres hF D =>
      obtain ⟨h | h, hxN⟩ := h
      · exact absurd h hxN
      rw [Set.mem_singleton_iff] at h
      subst h
      obtain ⟨τR, τ, hR, hτ⟩ := regPath_typeAt hA.1
      exact ⟨_, rfl, rfl, rfl, inDesc_self hR hτ, fresh_U hfresh.2.2.2.2.2 rfl⟩
    | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
        hN'' hres hF D =>
      obtain ⟨h | ⟨hxa, hxr, hxp⟩, hxN⟩ := h
      · exact absurd h hxN
      exact ⟨_, rfl, hxa, hxr, hxr ▸ hxp, fresh_U hfresh.2.2.2.2.2 hxa⟩

/-- lem:nursery (Introduction of pending locations). At every node of a
clause-complete derivation of the expression judgment, every member the rule's
own where-clause adds to `N` (`DNode.addedN`: a prefix rule's continuation
input less its input, a leaf's output less its input; T-Let, T-Case and
T-Pattern add none): (1) the rule is one of the four `letloc` rules (not
T-Pattern), and the member is built on the atom it binds, at a descendant of
the position it binds at; and (2) no member of the rule's input `U` is built on
that atom. Clause-completeness is not needed (stronger). -/
theorem lem_nursery {J : Judg} (D : HasType DD FD Θ J) (_hcc : D.ClauseComplete) :
    ∀ (a : List ℕ) (n : DNode DD FD), (DNode.e _ J D).subAt a = some n → ∀ x ∈ n.addedN, n.AddOk x :=
  fun _ n _ x hx => n.nursery_added x hx

/-- lem:nursery in the edge form the flow lemmas read (`DNode.Adds`). -/
theorem lem_nursery_adds {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ (a : List ℕ) (n : DNode DD FD), (DNode.e _ J D).subAt a = some n → ∀ x, n.Adds x → n.AddOk x :=
  fun a n hn x hx => n.nursery_local (lem_claim_removal_at (DNode.e _ J D) hcc a n hn).1 x hx

/-- lem:ctor-out-pending (Pending locations after construction), at a
T-DataConstructor instance at destination `L^{R.π}` with
`π' ∈ paths(typeAt(τ_R, π))`: (1) `A'(R.π.π') = L^{R.π.π'}`; (2)
`L^{R.π.π'} ∉ N'`; (3) for non-empty `π'`, no member of `N'` at
`R.π.π'`. Neither `⊢wfdecl` nor clause-completeness is needed. -/
theorem lem_ctor_out_pending {J : Judg} (D : HasType DD FD Θ J) {K : Con} {l : Loc} {vs : List Val}
    (he : J.e = .datacon K l vs) {τR τ : Ty} (hR : Θ l.pos.region = some τR)
    (hτ : TypeAt DD τR l.pos.path τ) {π' : Path} (hπ' : PathOf DD τ π') :
    AObs DD Θ J.A' (l.pos.extend π') (.loc ⟨l.atom, l.pos.extend π'⟩) ∧
      (⟨l.atom, l.pos.extend π'⟩ : Loc) ∉ J.N' ∧
      (π' ≠ [] → ∀ x ∈ J.N', x.pos ≠ l.pos.extend π') := by
  refine ⟨?_, ?_, fun hne => lem_constructor_nursery_clear D he hR hτ hπ' hne⟩
  · cases D with
    | tData Γ Sg C A N U K' L ρ vs' τ' τR' τs ls ls' F hK hR' hτ' =>
      simp only [Expr.datacon.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨⟨τR, hR, PathOf.append hτ hπ'⟩, Or.inr ⟨famDescUpdate DD Θ F ρ.region ρ.path L, L, by simp [AEnv.set, Pos.extend], ?_, rfl⟩⟩
      have hd : InDesc DD Θ ρ.region ρ.path (ρ.path ++ π') := ⟨τR, τ, π', hR, hτ, hπ', rfl⟩
      simp [famDescUpdate, Pos.extend, hd]
    | _ => simp_all
  · cases D with
    | tData Γ Sg C A N U K' L ρ vs' τ' τR' τs ls ls' F hK hR' hτ' _ _ _ _ _ _ _ _ hbelow =>
      simp only [Expr.datacon.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [hR] at hR'
      cases hR'
      have hτeq := hτ'.functional hτ
      subst hτeq
      intro hx
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_exists, not_and] at hx
      obtain ⟨⟨⟨hxN, hx0⟩, -⟩, hxr⟩ := hx
      cases π' with
      | nil => exact hx0 (by simp [Pos.extend])
      | cons κ π'' =>
        by_cases hκ : κ.con = K'
        · obtain ⟨-, κ', π₂, e, hκ'⟩ := hbelow _ hπ' (by simp) L hxN
          simp only [List.cons.injEq] at e
          exact hκ' (e.1 ▸ hκ)
        · exact hxr trivial rfl κ π'' hπ' hκ rfl
    | _ => simp_all

end SoCal
