/-
lem:entry-follows: allocation-entry replacement along a derivation.

The proof follows the consumable-value boundary order edge by edge: every edge
of `◁` either threads the allocation environment unchanged or crosses the one
rule that writes it, and that rule's write is one production of
def:aenv-replacement.
-/
import SoCal.Results.ClaimBranch

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

def DNode.outA : DNode DD FD → AEnv
  | .e _ J _ => J.A'
  | .p _ J _ => J.A'

/-- The allocation environment threaded at a boundary. -/
noncomputable def BoundaryA (E : DNode DD FD) (b : Boundary) : AEnv :=
  match E.subAt b.1 with
  | some n => if b.2 then n.outA else n.inA
  | none => fun _ => none

theorem BoundaryA_at {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (s : Bool) :
    BoundaryA E (a, s) = if s then n.outA else n.inA := by
  simp [BoundaryA, hn]

theorem BoundaryA_child {E : DNode DD FD} {a : List ℕ} {n c : DNode DD FD} (hn : E.subAt a = some n)
    {k : ℕ} (hc : n.children[k]? = some c) (s : Bool) :
    BoundaryA E (a ++ [k], s) = if s then c.outA else c.inA :=
  BoundaryA_at ((E.subAt_append a k n hn).trans hc) s

/-- The replacement relation's body at one rule instance (def:aenv-replacement),
as `Replaces` reads it. -/
def RepBy (ρ : Pos) (l' l : Loc) : DNode DD FD → Prop
  | .e _ _ (.tAdvField (L := L) (L' := L') (ρ := ρb) ..) => ρb = ρ ∧ L = l.atom ∧ L' = l'.atom
  | .e Θ _ (.tAdvTags (A := A) (L := L) (L' := L') (ρ := ρb) ..) =>
      (ρb = ρ ∧ L = l.atom ∧ L' = l'.atom) ∨
      (L = l.atom ∧ ρb.region = ρ.region ∧ (∃ π₁, π₁ ≠ [] ∧ ρ.path = ρb.path ++ π₁) ∧
        InDesc DD Θ ρ.region ρb.path ρ.path ∧ AObs DD Θ A ρ (.loc l'))
  | .e Θ _ (.tAfter (A := A) (L := L) (L' := L') (ρ := ρb) ..) =>
      (ρb = ρ ∧ L = l.atom ∧ L' = l'.atom) ∨
      (L = l.atom ∧ ρb.region = ρ.region ∧ (∃ π₁, π₁ ≠ [] ∧ ρ.path = ρb.path ++ π₁) ∧
        InDesc DD Θ ρ.region ρb.path ρ.path ∧ AObs DD Θ A ρ (.loc l'))
  | .e Θ _ (.tData (A := A) (L := L) (ρ := ρb) ..) =>
      (ρb = ρ ∧ L = l.atom ∧ AObs DD Θ A ρ (.loc l')) ∨
      (L = l.atom ∧ ρb.region = ρ.region ∧ (∃ π₁, π₁ ≠ [] ∧ ρ.path = ρb.path ++ π₁) ∧
        InDesc DD Θ ρ.region ρb.path ρ.path ∧ AObs DD Θ A ρ (.loc l'))
  | _ => False

theorem replaces_iff {E : DNode DD FD} {ρ : Pos} {l' l : Loc} :
    Replaces E ρ l' l ↔ l.pos = ρ ∧ l'.pos = ρ ∧ ∃ a n, E.subAt a = some n ∧ RepBy ρ l' l n := Iff.rfl

/-- The side facts of one replacement (the lemma's two bullets). A `letloc`
replacement installs the atom its rule binds, fresh for the rule's six input
components; a T-DataConstructor replacement installs the rule's destination
atom, which stands in the rule's input `N` at the rule's own position, and the
installed location is not in the rule's output `N`; where the rule stands at a
strict prefix (the installed location is not its destination), its output `N`
has no member at the replaced position at all (lem:constructor-nursery-clear). -/
def StepFactsRule (l : Loc) : DNode DD FD → Prop
  | .e _ _ (.tAdvField (Γ := Γ) (Sg := Sg) (C := C) (A := A) (N := N) (U := U) (L := L) ..) =>
      l.atom = L ∧ AtomFreshEnvs L Γ Sg C A N U
  | .e _ _ (.tAdvTags (Γ := Γ) (Sg := Sg) (C := C) (A := A) (N := N) (U := U) (L := L) ..) =>
      l.atom = L ∧ AtomFreshEnvs L Γ Sg C A N U
  | .e _ _ (.tAfter (Γ := Γ) (Sg := Sg) (C := C) (A := A) (N := N) (U := U) (L := L) ..) =>
      l.atom = L ∧ AtomFreshEnvs L Γ Sg C A N U
  | .e _ _ (.tData (N := N) (L := L) (ρ := ρb) ..) => l.atom = L ∧ (⟨L, ρb⟩ : Loc) ∈ N
  | _ => False

def StepFacts (l : Loc) (n : DNode DD FD) : Prop :=
  StepFactsRule l n ∧ (n.rule = .tData → l ∉ n.outN) ∧
    (n.rule = .tData → l ≠ n.resLoc → ∀ x ∈ n.outN, x.pos ≠ l.pos)

theorem AObs.loc_functional {A : AEnv} {ρ : Pos} {l₁ l₂ : Loc} (h₁ : AObs DD Θ A ρ (.loc l₁))
    (h₂ : AObs DD Θ A ρ (.loc l₂)) : l₁ = l₂ := by
  obtain ⟨-, ⟨-, h⟩ | ⟨F₁, L₁, hF₁, hL₁, e₁⟩⟩ := h₁
  · cases h
  obtain ⟨-, ⟨-, h⟩ | ⟨F₂, L₂, hF₂, hL₂, e₂⟩⟩ := h₂
  · cases h
  rw [hF₁] at hF₂; cases hF₂
  rw [hL₁] at hL₂; cases hL₂
  cases e₁; cases e₂; rfl

theorem AObs.pos {A : AEnv} {ρ : Pos} {l : Loc} (h : AObs DD Θ A ρ (.loc l)) : l.pos = ρ := by
  obtain ⟨-, ⟨-, h⟩ | ⟨F, L, -, -, e⟩⟩ := h
  · cases h
  · cases e; rfl

/-- A write at another region leaves the observation. -/
theorem AObs.update_other {A : AEnv} {ρ : Pos} {l : Loc} (h : AObs DD Θ A ρ (.loc l)) {R : Region}
    (hR : R ≠ ρ.region) (v : Option AState) : AObs DD Θ (Function.update A R v) ρ (.loc l) := by
  obtain ⟨hp, h⟩ := h
  exact ⟨hp, by simpa [Function.update_of_ne (Ne.symm hR)] using h⟩

theorem AObs.started {A : AEnv} {ρ : Pos} {l : Loc} (h : AObs DD Θ A ρ (.loc l)) :
    ∃ F, A ρ.region = some (.started F) ∧ F ρ.path = some l.atom := by
  obtain ⟨-, ⟨-, h⟩ | ⟨F, L, hF, hL, e⟩⟩ := h
  · cases h
  · cases e; exact ⟨F, hF, hL⟩

/-- A descendant-set update: at a position it covers, the observation is the
update's atom; elsewhere it is unchanged. -/
theorem AObs.descUpdate {A : AEnv} {ρ ρb : Pos} {F : Path → Option Atom} {L : Atom} {l : Loc}
    (h : AObs DD Θ A ρ (.loc l)) (hF : A ρb.region = some (.started F)) :
    let A' := A.set ρb.region (.started (famDescUpdate DD Θ F ρb.region ρb.path L))
    (ρb.region = ρ.region ∧ InDesc DD Θ ρb.region ρb.path ρ.path ∧ AObs DD Θ A' ρ (.loc ⟨L, ρ⟩)) ∨
      (¬ (ρb.region = ρ.region ∧ InDesc DD Θ ρb.region ρb.path ρ.path) ∧ AObs DD Θ A' ρ (.loc l)) := by
  intro A'
  by_cases hr : ρb.region = ρ.region
  · obtain ⟨F₀, hF₀, hl⟩ := h.started
    rw [← hr, hF] at hF₀; cases hF₀
    by_cases hd : InDesc DD Θ ρb.region ρb.path ρ.path
    · refine Or.inl ⟨hr, hd, h.1, Or.inr ⟨famDescUpdate DD Θ F ρb.region ρb.path L, L, by simp [A', AEnv.set, hr], ?_, rfl⟩⟩
      simp only [famDescUpdate]; rw [if_pos hd]
    · refine Or.inr ⟨fun h' => hd h'.2, h.1, Or.inr ⟨famDescUpdate DD Θ F ρb.region ρb.path L, l.atom, by simp [A', AEnv.set, hr], ?_, ?_⟩⟩
      · simp only [famDescUpdate]; rw [if_neg hd]; exact hl
      · rw [← h.pos]
  · exact Or.inr ⟨fun h' => hr h'.1, h.update_other hr _⟩

/-- A point update: at its own position, its atom; elsewhere unchanged. -/
theorem AObs.pointUpdate {A : AEnv} {ρ ρb : Pos} {F : Path → Option Atom} {L : Atom} {l : Loc}
    (h : AObs DD Θ A ρ (.loc l)) (hF : A ρb.region = some (.started F)) :
    let A' := A.set ρb.region (.started (famUpdate F ρb.path L))
    (ρb = ρ ∧ AObs DD Θ A' ρ (.loc ⟨L, ρ⟩)) ∨ (ρb ≠ ρ ∧ AObs DD Θ A' ρ (.loc l)) := by
  intro A'
  by_cases hr : ρb.region = ρ.region
  · obtain ⟨F₀, hF₀, hl⟩ := h.started
    rw [← hr, hF] at hF₀; cases hF₀
    by_cases hp : ρb.path = ρ.path
    · have e : ρb = ρ := by cases ρb; cases ρ; simp_all
      subst e
      exact Or.inl ⟨rfl, h.1, Or.inr ⟨famUpdate F ρb.path L, L, by simp [A', AEnv.set], by simp [famUpdate], rfl⟩⟩
    · refine Or.inr ⟨fun e => hp (e ▸ rfl), h.1, Or.inr ⟨famUpdate F ρb.path L, l.atom, by simp [A', AEnv.set, hr], ?_, ?_⟩⟩
      · simp only [famUpdate]; rw [Function.update_of_ne (Ne.symm hp)]; exact hl
      · rw [← h.pos]
  · exact Or.inr ⟨fun e => hr (e ▸ rfl), h.update_other hr _⟩

/-- The one-step content: an edge of `◁` either threads the observation at
`ρ` or crosses the rule at the edge's source that makes one replacement. -/
theorem FlowEdge.entry_step {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v) {ρ : Pos} {l : Loc}
    (hl : AObs DD E.theta (BoundaryA E u) ρ (.loc l)) :
    AObs DD E.theta (BoundaryA E v) ρ (.loc l) ∨
      ∃ a n l₁, E.subAt a = some n ∧ u = (a, false) ∧ RepBy ρ l l₁ n ∧ StepFacts l₁ n ∧
        l₁.pos = ρ ∧ AObs DD E.theta (BoundaryA E v) ρ (.loc l₁) := by
  obtain ⟨a, n, hn, h⟩ := he
  have hlp := hl.pos
  rcases h with ⟨hr, hnv, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, hkl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · -- a leaf: only T-DataConstructor writes
    rw [BoundaryA_at hn] at hl ⊢
    simp only [Bool.false_eq_true, if_false, if_true] at hl ⊢
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      -- the node's `Θ` extends the root's, and agrees with it at `ρ`'s region
      have hΘρ := hl.theta_ext_eq (DNode.subAt_theta_ext hn)
      simp only [AObs.theta_congr hΘρ] at hl ⊢
      cases D with
      | tVar => exact Or.inl hl
      | tLoc => exact Or.inl hl
      | tApp => exact Or.inl hl
      | tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
          hbelow hAentry hUfac hUself hF Dfac Dself =>
        simp only [DNode.inA, DNode.outA] at hl ⊢
        rcases AObs.descUpdate (L := L) hl hF with ⟨hreg, hd, hnew⟩ | ⟨-, hold⟩
        · refine Or.inr ⟨a, _, ⟨L, ρ⟩, hn, rfl, ?_, ⟨⟨rfl, hN⟩, fun _ => ?_, fun _ hne => ?_⟩, rfl, hnew⟩
          · obtain ⟨τR', τp, πc, hR', hτp, hπc, hpath⟩ := hd
            by_cases hπ : πc = []
            · subst hπ
              have e : ρb = ρ := by cases ρb; cases ρ; simp_all
              exact Or.inl ⟨e, rfl, e ▸ hl⟩
            · exact Or.inr ⟨rfl, hreg, ⟨πc, hπ, hpath⟩, hreg ▸ ⟨τR', τp, πc, hR', hτp, hπc, hpath⟩, hl⟩
          · -- the installed location leaves the pending-location set
            obtain ⟨τR', τp, πc, hR', hτp, hπc, hpath⟩ := hd
            by_cases hπ : πc = []
            · subst hπ
              have e : ρb = ρ := by cases ρb; cases ρ; simp_all
              subst e
              simp [DNode.outN]
            · have hclear := lem_constructor_nursery_clear
                (HasType.tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN
                  hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself) rfl hR' hτp hπc hπ
              intro hm
              simp only [DNode.outN] at hm
              exact hclear _ hm (by cases ρb; cases ρ; simp_all [Pos.extend])
          · -- at a strict prefix, no member of the output `N` at `ρ` at all
            obtain ⟨τR', τp, πc, hR', hτp, hπc, hpath⟩ := hd
            by_cases hπ : πc = []
            · subst hπ
              have e : ρb = ρ := by cases ρb; cases ρ; simp_all
              subst e
              exact absurd rfl hne
            · have hclear := lem_constructor_nursery_clear
                (HasType.tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN
                  hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself) rfl hR' hτp hπc hπ
              intro x hx
              simp only [DNode.outN] at hx
              have := hclear x hx
              intro hxp
              apply this
              rw [hxp]
              cases ρb; cases ρ; simp_all [Pos.extend]
        · exact Or.inl hold
      | _ => simp [DNode.rule] at hr
  · -- a continuation premise's input
    cases n with
    | p Θ J D =>
      cases D with
      | tPat =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *
        exact Or.inl hl
    | e Θ J D =>
      -- the node's `Θ` extends the root's, and agrees with it at `ρ`'s region
      have hΘρ := hl.theta_ext_eq (DNode.subAt_theta_ext hn)
      simp only [AObs.theta_congr hΘρ] at hl ⊢
      cases D with
      | tRegion Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, if_false, DNode.inA] at hl ⊢
        have hR₀ : R₀ ≠ ρ.region := fun h => hfresh.2.2.2.1 (by
          obtain ⟨F, hF, -⟩ := hl.started; simp [AEnv.regionsOcc, h, hF])
        exact Or.inl (hl.update_other hR₀ _)
      | tStart Γ Sg C A N U A'' N'' U' L R₀ τ e t hA₀ hτ hfresh hN'' hres D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, if_false, DNode.inA] at hl ⊢
        have hR₀ : R₀ ≠ ρ.region := fun h => by
          obtain ⟨F, hF, -⟩ := hl.started
          rcases hA₀.2 with ⟨hu, _⟩ | ⟨_, _, _, _, h'⟩
          · simp only at hu; rw [h, hF] at hu; cases hu
          · cases h'
        exact Or.inl (hl.update_other hR₀ _)
      | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρb K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
          hothers hfresh hN'' hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, if_false, DNode.inA] at hl ⊢
        rcases AObs.descUpdate (L := L) hl hF with ⟨hreg, hd, hnew⟩ | ⟨-, hold⟩
        · refine Or.inr ⟨a, _, ⟨L, ρ⟩, hn, rfl, ?_, ⟨⟨rfl, hfresh⟩, fun h => by simp [DNode.rule] at h, fun h => by simp [DNode.rule] at h⟩, rfl, hnew⟩
          obtain ⟨τR', τp', πc, hR', hτp', hπc, hpath⟩ := hd
          by_cases hπ : πc = []
          · subst hπ
            have e : ρb = ρ := by cases ρb; cases ρ; simp_all
            subst e
            exact Or.inl ⟨rfl, rfl, by rw [hl.loc_functional hA]⟩
          · exact Or.inr ⟨rfl, hreg, ⟨πc, hπ, hpath⟩, hreg ▸ ⟨τR', τp', πc, hR', hτp', hπc, hpath⟩, hl⟩
        · exact Or.inl hold
      | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρb K j τ' F e t hA hN hS hU hty hchain hfresh hN''
          hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, if_false, DNode.inA] at hl ⊢
        rcases AObs.pointUpdate (L := L) hl hF with ⟨rfl, hnew⟩ | ⟨-, hold⟩
        · exact Or.inr ⟨a, _, ⟨L, ρb⟩, hn, rfl, ⟨rfl, rfl, by rw [hl.loc_functional hA]⟩, ⟨⟨rfl, hfresh⟩, fun h => by simp [DNode.rule] at h, fun h => by simp [DNode.rule] at h⟩,
            rfl, hnew⟩
        · exact Or.inl hold
      | tAfter Γ Sg C A N U A'' N'' U' L L' ρb τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
          hN'' hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, if_false, DNode.inA] at hl ⊢
        rcases AObs.descUpdate (L := L) hl hF with ⟨hreg, hd, hnew⟩ | ⟨-, hold⟩
        · refine Or.inr ⟨a, _, ⟨L, ρ⟩, hn, rfl, ?_, ⟨⟨rfl, hfresh⟩, fun h => by simp [DNode.rule] at h, fun h => by simp [DNode.rule] at h⟩, rfl, hnew⟩
          obtain ⟨τR', τp', πc, hR', hτp', hπc, hpath⟩ := hd
          by_cases hπ : πc = []
          · subst hπ
            have e : ρb = ρ := by cases ρb; cases ρ; simp_all
            subst e
            exact Or.inl ⟨rfl, rfl, by rw [hl.loc_functional hA]⟩
          · exact Or.inr ⟨rfl, hreg, ⟨πc, hπ, hpath⟩, hreg ▸ ⟨τR', τp', πc, hR', hτp', hπc, hpath⟩, hl⟩
        · exact Or.inl hold
      | _ => simp [DNode.rule] at hr
  · -- a continuation premise's output is the rule's
    cases n with
    | p Θ J D =>
      cases D with
      | tPat => rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact Or.inl hl
    | e Θ J D =>
      -- the node's `Θ` extends the root's, and agrees with it at `ρ`'s region
      have hΘρ := hl.theta_ext_eq (DNode.subAt_theta_ext hn)
      simp only [AObs.theta_congr hΘρ] at hl ⊢
      cases D <;> simp [DNode.rule] at hr
      case tRegion R₀ τ e t hfresh hne hNR hUR hdom D =>
        -- the masked key `R₀` is not in `dom Θ`, so it is not `ρ`'s region
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [if_true, DNode.outA] at hl ⊢
        have hR₀ : R₀ ≠ ρ.region := fun h => by
          obtain ⟨⟨τ', hτ', -⟩, -⟩ := hl; simp only [DNode.theta] at hτ'; rw [← h, hdom] at hτ'; cases hτ'
        exact Or.inl (hl.update_other hR₀ _)
      all_goals (rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact Or.inl hl)
  · -- T-Let: into the first premise
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      -- the node's `Θ` extends the root's, and agrees with it at `ρ`'s region
      have hΘρ := hl.theta_ext_eq (DNode.subAt_theta_ext hn)
      simp only [AObs.theta_congr hΘρ] at hl ⊢
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact Or.inl hl
  · -- T-Let: first premise's output to the second's input
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      -- the node's `Θ` extends the root's, and agrees with it at `ρ`'s region
      have hΘρ := hl.theta_ext_eq (DNode.subAt_theta_ext hn)
      simp only [AObs.theta_congr hΘρ] at hl ⊢
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at hl
      rw [BoundaryA_child hn (k := 1) (c := .e _ _ _) rfl]
      exact Or.inl (by simpa [DNode.outA, DNode.inA] using hl)
  · -- T-Let: the second premise's output
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      -- the node's `Θ` extends the root's, and agrees with it at `ρ`'s region
      have hΘρ := hl.theta_ext_eq (DNode.subAt_theta_ext hn)
      simp only [AObs.theta_congr hΘρ] at hl ⊢
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_at hn, BoundaryA_child hn (k := 1) (c := .e _ _ _) rfl] at *; exact Or.inl hl
  · -- T-Case: into a clause
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryA_at hn, BoundaryA_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      -- the node's `Θ` extends the root's, and agrees with it at `ρ`'s region
      have hΘρ := hl.theta_ext_eq (DNode.subAt_theta_ext hn)
      simp only [AObs.theta_congr hΘρ] at hl ⊢
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact Or.inl hl
      · cases hc
  · -- T-Case: a clause's output is the rule's
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryA_at hn, BoundaryA_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      -- the node's `Θ` extends the root's, and agrees with it at `ρ`'s region
      have hΘρ := hl.theta_ext_eq (DNode.subAt_theta_ext hn)
      simp only [AObs.theta_congr hΘρ] at hl ⊢
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact Or.inl hl
      · cases hc

theorem rtg_mono {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)


/-- Every replacement of def:aenv-replacement's productions carries
lem:entry-follows' side facts, from the producing rule's own premises: so a
sequence of such replacements (`EntrySeq`) is every witnessing sequence, not a
sub-family of them. -/
theorem RepBy.stepFacts {ρ : Pos} {l' l : Loc} {n : DNode DD FD} (h : RepBy ρ l' l n) (hlρ : l.pos = ρ) :
    StepFacts l n := by
  match n, h with
  | .e _ _ (.tAdvField (hfresh := hfresh) ..), h =>
    exact ⟨⟨h.2.1.symm, hfresh⟩, fun h' => by simp [DNode.rule] at h', fun h' => by simp [DNode.rule] at h'⟩
  | .e _ _ (.tAdvTags (hfresh := hfresh) ..), h =>
    refine ⟨⟨?_, hfresh⟩, fun h' => by simp [DNode.rule] at h', fun h' => by simp [DNode.rule] at h'⟩
    rcases h with h | h
    · exact h.2.1.symm
    · exact h.1.symm
  | .e _ _ (.tAfter (hfresh := hfresh) ..), h =>
    refine ⟨⟨?_, hfresh⟩, fun h' => by simp [DNode.rule] at h', fun h' => by simp [DNode.rule] at h'⟩
    rcases h with h | h
    · exact h.2.1.symm
    · exact h.1.symm
  | .e _ _ (.tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
        hbelow hAentry hUfac hUself hF Dfac Dself), h =>
    obtain ⟨La, ρa⟩ := l
    simp only at hlρ; subst hlρ
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, hreg, ⟨π₁, hπ₁, hpath⟩, hd, -⟩
    · exact ⟨⟨rfl, hN⟩, fun _ => by simp [DNode.outN], fun _ hne => absurd rfl hne⟩
    · obtain ⟨τR', τp, πc, hR', hτp, hπc, hpathc⟩ := hd
      have hπ : πc ≠ [] := by
        rintro rfl
        simp only [List.append_nil] at hpathc
        rw [hpathc] at hpath
        exact hπ₁ (by simpa using hpath)
      have hclear := lem_constructor_nursery_clear
        (HasType.tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN
          hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself) rfl (by simpa [hreg] using hR') hτp hπc hπ
      refine ⟨⟨rfl, hN⟩, fun _ hm => ?_, fun _ _ x hx hxp => ?_⟩
      · simp only [DNode.outN] at hm
        exact hclear _ hm (by cases ρb; cases ρa; simp_all [Pos.extend])
      · simp only [DNode.outN] at hx
        apply hclear x hx
        rw [hxp]
        cases ρb; cases ρa; simp_all [Pos.extend]
  | .e _ _ (.tVar ..), h | .e _ _ (.tLoc ..), h | .e _ _ (.tLet ..), h | .e _ _ (.tCase ..), h
  | .e _ _ (.tStart ..), h | .e _ _ (.tApp ..), h | .e _ _ (.tRegion ..), h | .p _ _ _, h =>
    simp [RepBy] at h

/-- One replacement of the witnessing sequence, produced by a rule of `E`
whose input boundary stands between `K` and `K'`, with its side facts. -/
def EntryStep (E : DNode DD FD) (K K' : Boundary) (ρ : Pos) (l' l : Loc) : Prop :=
  l.pos = ρ ∧ l'.pos = ρ ∧ ∃ a n, E.subAt a = some n ∧ RepBy ρ l' l n ∧ StepFacts l n ∧
    FlowLe E K (a, false) ∧ FlowLe E (a, false) K'

/-- lem:entry-follows (Allocation-entry replacement along a derivation). Let
`K ⪯ K'` be boundaries of `E` and let the allocation environment threaded at
`K` hold `l` at `ρ`. Then the one threaded at `K'` holds some `l'` at `ρ`, and
a witnessing sequence `l = l₀ ≺ l₁ ≺ … ≺ l_m = l'` exists whose every
replacement is produced by a rule of `E` whose input boundary stands between
`K` and `K'`, with the two bullets' side facts (`StepFacts`); in particular
`l ⪯_A^{ρ} l'` (def:aenv-replacement). Clause-completeness is not needed
(stronger). -/
theorem lem_entry_follows (E : DNode DD FD) {K K' : Boundary} (hle : FlowLe E K K') {ρ : Pos} {l : Loc}
    (hl : AObs DD E.theta (BoundaryA E K) ρ (.loc l)) :
    ∃ l', AObs DD E.theta (BoundaryA E K') ρ (.loc l') ∧ Relation.ReflTransGen (EntryStep E K K' ρ) l l' ∧
      ReplacesStar E ρ l l' := by
  suffices h : ∃ l', AObs DD E.theta (BoundaryA E K') ρ (.loc l') ∧ Relation.ReflTransGen (EntryStep E K K' ρ) l l' by
    obtain ⟨l', h₁, h₂⟩ := h
    refine ⟨l', h₁, h₂, rtg_mono (fun x y (h : EntryStep E K K' ρ x y) => by
      obtain ⟨hy, hx, a, n, hn, hr, -⟩ := h
      exact ⟨hy, hx, a, n, hn, hr⟩) h₂⟩
  induction hle with
  | refl => exact ⟨l, hl, .refl⟩
  | tail hle' he ih =>
    rename_i K₁ K₂
    obtain ⟨l₁, hl₁, hch⟩ := ih
    have hch' : Relation.ReflTransGen (EntryStep E K K₂ ρ) l l₁ :=
      rtg_mono (fun x y (h : EntryStep E K K₁ ρ x y) => by
        obtain ⟨hy, hx, a, n, hn, hr, hs, h₁, h₂⟩ := h
        exact ⟨hy, hx, a, n, hn, hr, hs, h₁, h₂.tail he⟩) hch
    rcases he.entry_step hl₁ with h | ⟨a, n, l₂, hn, rfl, hr, hs, hp, h⟩
    · exact ⟨l₁, h, hch'⟩
    · exact ⟨l₂, h, hch'.tail ⟨hp, hl₁.pos, a, n, hn, hr, hs, hle', .single he⟩⟩

end SoCal
