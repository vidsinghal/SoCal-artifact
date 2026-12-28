/-
Freshen, read constructor by constructor (for lem:subst-fresh): what each
binder takes from the supply, the renaming in force in its scope, and what the
supply keeps afterwards.
-/
import SoCal.Results.FreshenScope

namespace SoCal

/-! ### What remains of a supply -/

/-- `s'` is what remains of `s` after some names were taken: a suffix of each
of its three lists. -/
def Supply.Rest (s' s : Supply) : Prop :=
  (∃ k, s'.atoms = s.atoms.drop k) ∧ (∃ k, s'.regions = s.regions.drop k) ∧ (∃ k, s'.vars = s.vars.drop k)

theorem Supply.Rest.refl (s : Supply) : s.Rest s := ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩

theorem Supply.Rest.trans {s'' s' s : Supply} (h₁ : s''.Rest s') (h₂ : s'.Rest s) : s''.Rest s := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h₁
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := h₂
  exact ⟨⟨a' + a, by rw [ha, ha', List.drop_drop]⟩, ⟨b' + b, by rw [hb, hb', List.drop_drop]⟩,
    ⟨c' + c, by rw [hc, hc', List.drop_drop]⟩⟩

theorem Supply.Rest.atoms_sub {s' s : Supply} (h : s'.Rest s) : s'.atoms ⊆ s.atoms := by
  obtain ⟨⟨k, hk⟩, -⟩ := h; rw [hk]; exact List.drop_subset _ _

theorem Supply.Rest.vars_sub {s' s : Supply} (h : s'.Rest s) : s'.vars ⊆ s.vars := by
  obtain ⟨-, -, ⟨k, hk⟩⟩ := h; rw [hk]; exact List.drop_subset _ _

theorem Supply.Rest.atoms_nodup {s' s : Supply} (h : s'.Rest s) (hs : s.atoms.Nodup) : s'.atoms.Nodup := by
  obtain ⟨⟨k, hk⟩, -⟩ := h; rw [hk]; exact hs.sublist (List.drop_sublist _ _)

theorem Supply.Rest.vars_nodup {s' s : Supply} (h : s'.Rest s) (hs : s.vars.Nodup) : s'.vars.Nodup := by
  obtain ⟨-, -, ⟨k, hk⟩⟩ := h; rw [hk]; exact hs.sublist (List.drop_sublist _ _)

theorem Supply.takeAtom_eq {s s₁ : Supply} {a : Atom} (h : s.takeAtom = some (a, s₁)) :
    s.atoms = a :: s₁.atoms ∧ s₁.regions = s.regions ∧ s₁.vars = s.vars := by
  obtain ⟨as, rs, xs⟩ := s
  cases as with
  | nil => simp [Supply.takeAtom] at h
  | cons b bs =>
    simp only [Supply.takeAtom, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

theorem Supply.takeVar_eq {s s₁ : Supply} {x : Var} (h : s.takeVar = some (x, s₁)) :
    s.vars = x :: s₁.vars ∧ s₁.regions = s.regions ∧ s₁.atoms = s.atoms := by
  obtain ⟨as, rs, xs⟩ := s
  cases xs with
  | nil => simp [Supply.takeVar] at h
  | cons b bs =>
    simp only [Supply.takeVar, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

theorem Supply.takeRegion_eq {s s₁ : Supply} {r : Region} (h : s.takeRegion = some (r, s₁)) :
    s.regions = r :: s₁.regions ∧ s₁.atoms = s.atoms ∧ s₁.vars = s.vars := by
  obtain ⟨as, rs, xs⟩ := s
  cases rs with
  | nil => simp [Supply.takeRegion] at h
  | cons b bs =>
    simp only [Supply.takeRegion, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

theorem Supply.Rest.of_takeAtom {s s₁ : Supply} {a : Atom} (h : s.takeAtom = some (a, s₁)) : s₁.Rest s := by
  obtain ⟨h₁, h₂, h₃⟩ := Supply.takeAtom_eq h
  exact ⟨⟨1, by rw [h₁]; rfl⟩, ⟨0, by rw [h₂]; rfl⟩, ⟨0, by rw [h₃]; rfl⟩⟩

theorem Supply.Rest.of_takeVar {s s₁ : Supply} {x : Var} (h : s.takeVar = some (x, s₁)) : s₁.Rest s := by
  obtain ⟨h₁, h₂, h₃⟩ := Supply.takeVar_eq h
  exact ⟨⟨0, by rw [h₃]; rfl⟩, ⟨0, by rw [h₂]; rfl⟩, ⟨1, by rw [h₁]; rfl⟩⟩

theorem Supply.Rest.of_takeRegion {s s₁ : Supply} {r : Region} (h : s.takeRegion = some (r, s₁)) :
    s₁.Rest s := by
  obtain ⟨h₁, h₂, h₃⟩ := Supply.takeRegion_eq h
  exact ⟨⟨0, by rw [h₂]; rfl⟩, ⟨1, by rw [h₁]; rfl⟩, ⟨0, by rw [h₃]; rfl⟩⟩

/-- A clause's binder names: one variable and one atom per binder, taken in
order; the supply keeps the rest. -/
theorem Supply.takeBinders_eq : ∀ {s s₁ : Supply} {bs : List (Var × LTy)} {names : List (Var × Atom)},
    s.takeBinders bs = some (names, s₁) →
      names.length = bs.length ∧ s.vars = names.map Prod.fst ++ s₁.vars ∧
        s.atoms = names.map Prod.snd ++ s₁.atoms ∧ s₁.regions = s.regions
  | s, s₁, [], names, h => by
    simp only [Supply.takeBinders, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | s, s₁, b :: bs, names, h => by
    simp only [Supply.takeBinders, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, s₂⟩, hx, ⟨a, s₃⟩, ha, ⟨r, s₄⟩, hr, rfl, rfl⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := Supply.takeVar_eq hx
    obtain ⟨h₄, h₅, h₆⟩ := Supply.takeAtom_eq ha
    obtain ⟨l₁, l₂, l₃, l₄⟩ := Supply.takeBinders_eq hr
    refine ⟨by simp [l₁], ?_, ?_, ?_⟩
    · rw [h₁, ← h₆, l₂]; rfl
    · rw [← h₃, h₄, l₃]; rfl
    · rw [l₄, h₅, h₂]

theorem Supply.Rest.of_takeBinders {s s₁ : Supply} {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (h : s.takeBinders bs = some (names, s₁)) : s₁.Rest s := by
  obtain ⟨-, h₂, h₃, h₄⟩ := Supply.takeBinders_eq h
  exact ⟨⟨names.length, by rw [h₃]; simp⟩, ⟨0, by rw [h₄]; rfl⟩, ⟨names.length, by rw [h₂]; simp⟩⟩

/-! ### Freshen, constructor by constructor -/

theorem freshenE_val {ρ : Ren} {s s' : Supply} {v : Val} {e' : Expr}
    (h : freshenE ρ s (.val v) = some (e', s')) : e' = .val (ρ.val v) ∧ s' = s := by
  simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem freshenE_app {ρ : Ren} {s s' : Supply} {fn : Var} {ls : List Loc} {vs : List Val} {e' : Expr}
    (h : freshenE ρ s (.app fn ls vs) = some (e', s')) :
    e' = .app fn (ls.map ρ.loc) (vs.map ρ.val) ∧ s' = s := by
  simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem freshenE_datacon {ρ : Ren} {s s' : Supply} {K : Con} {l : Loc} {vs : List Val} {e' : Expr}
    (h : freshenE ρ s (.datacon K l vs) = some (e', s')) :
    e' = .datacon K (ρ.loc l) (vs.map ρ.val) ∧ s' = s := by
  simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem freshenE_letE {ρ : Ren} {s s' : Supply} {x : Var} {t : LTy} {e₁ e₂ e' : Expr}
    (h : freshenE ρ s (.letE x t e₁ e₂) = some (e', s')) :
    ∃ x' s₁ e₁' s₂ e₂', s.takeVar = some (x', s₁) ∧ freshenE ρ s₁ e₁ = some (e₁', s₂) ∧
      freshenE { ρ with var := Function.update ρ.var x x' } s₂ e₂ = some (e₂', s') ∧
      e' = .letE x' (ρ.lty t) e₁' e₂' := by
  simp only [freshenE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨x', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, ⟨e₂', s₃⟩, h₃, rfl, rfl⟩ := h
  exact ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩

theorem freshenE_letloc {ρ : Ren} {s s' : Supply} {l : Loc} {le : LocExpr} {e e' : Expr}
    (h : freshenE ρ s (.letloc l le e) = some (e', s')) :
    ∃ a' s₁ e₁', s.takeAtom = some (a', s₁) ∧
      freshenE { ρ with atom := Function.update ρ.atom l.atom a' } s₁ e = some (e₁', s') ∧
      e' = .letloc ⟨a', (ρ.loc l).pos⟩ (ρ.locExpr le) e₁' := by
  simp only [freshenE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨a', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, rfl, rfl⟩ := h
  exact ⟨a', s₁, e₁', h₁, h₂, rfl⟩

theorem freshenE_letregion {ρ : Ren} {s s' : Supply} {R : Region} {τ : Ty} {e e' : Expr}
    (h : freshenE ρ s (.letregion R τ e) = some (e', s')) :
    ∃ R' s₁ e₁', s.takeRegion = some (R', s₁) ∧
      freshenE { ρ with region := Function.update ρ.region R R' } s₁ e = some (e₁', s') ∧
      e' = .letregion R' τ e₁' := by
  simp only [freshenE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨R', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, rfl, rfl⟩ := h
  exact ⟨R', s₁, e₁', h₁, h₂, rfl⟩

theorem freshenE_case {ρ : Ren} {s s' : Supply} {v : Val} {ps : List Pat} {e' : Expr}
    (h : freshenE ρ s (.case v ps) = some (e', s')) :
    ∃ ps', freshenPats ρ s ps = some (ps', s') ∧ e' = .case (ρ.val v) ps' := by
  simp only [freshenE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨ps', s₁⟩, h₁, rfl, rfl⟩ := h
  exact ⟨ps', h₁, rfl⟩

/-- The renaming in force in a clause's branch. -/
def Ren.clause (ρ : Ren) (bs : List (Var × LTy)) (names : List (Var × Atom)) : Ren :=
  { ρ with
    var := fun y => ((bs.zip names).find? (·.1.1 = y)).map (·.2.1) |>.getD (ρ.var y)
    atom := fun a => ((bs.zip names).find? (·.1.2.loc.atom = a)).map (·.2.2) |>.getD (ρ.atom a) }

/-- A clause's new binders. -/
def Ren.clauseBinders (ρ : Ren) (bs : List (Var × LTy)) (names : List (Var × Atom)) : List (Var × LTy) :=
  (bs.zip names).map fun (b, n) => (n.1, (⟨b.2.ty, ⟨n.2, (ρ.loc b.2.loc).pos⟩⟩ : LTy))

theorem freshenPats_cons {ρ : Ren} {s s' : Supply} {K : Con} {bs : List (Var × LTy)} {e : Expr}
    {ps : List Pat} {ps' : List Pat} (h : freshenPats ρ s (.mk K bs e :: ps) = some (ps', s')) :
    ∃ names s₁ e' s₂ ps₁, s.takeBinders bs = some (names, s₁) ∧
      freshenE (ρ.clause bs names) s₁ e = some (e', s₂) ∧ freshenPats ρ s₂ ps = some (ps₁, s') ∧
      ps' = .mk K (ρ.clauseBinders bs names) e' :: ps₁ := by
  simp only [freshenPats, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨names, s₁⟩, h₁, ⟨e', s₂⟩, h₂, ⟨ps₁, s₃⟩, h₃, rfl, rfl⟩ := h
  exact ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩

def Pat.body : Pat → Expr
  | .mk _ _ e => e

/-- Freshen only takes from the supply. -/
theorem freshenE_rest : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → s'.Rest s := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') → s'.Rest s)
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') → s'.Rest s) with
  | val v => intro ρ s s' e' h; rw [(freshenE_val h).2]; exact .refl _
  | app f ls vs => intro ρ s s' e' h; rw [(freshenE_app h).2]; exact .refl _
  | datacon K l vs => intro ρ s s' e' h; rw [(freshenE_datacon h).2]; exact .refl _
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, -⟩ := freshenE_letE h
    exact (ih₂ _ _ _ _ h₃).trans ((ih₁ _ _ _ _ h₂).trans (.of_takeVar h₁))
  | letloc l le e ih =>
    intro ρ s s' e' h
    obtain ⟨a', s₁, e₁', h₁, h₂, -⟩ := freshenE_letloc h
    exact (ih _ _ _ _ h₂).trans (.of_takeAtom h₁)
  | letregion R τ e ih =>
    intro ρ s s' e' h
    obtain ⟨R', s₁, e₁', h₁, h₂, -⟩ := freshenE_letregion h
    exact (ih _ _ _ _ h₂).trans (.of_takeRegion h₁)
  | case v ps ih =>
    intro ρ s s' e' h
    obtain ⟨ps', h₁, -⟩ := freshenE_case h
    exact ih _ _ _ _ h₁
  | mk K bs e ih => rename_i ρ s s' e' h; exact ih ρ s s' e' h
  | nil =>
    rename_i ρ s s' ps' h
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact .refl _
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, -⟩ := freshenPats_cons h
    exact (ihps _ _ _ _ h₃).trans ((ihp _ _ _ _ h₂).trans (.of_takeBinders h₁))

theorem freshenPats_rest {ρ : Ren} {s s' : Supply} {ps ps' : List Pat}
    (h : freshenPats ρ s ps = some (ps', s')) : s'.Rest s := by
  have : freshenE ρ s (.case (.var ⟨0⟩) ps) = some (.case (ρ.val (.var ⟨0⟩)) ps', s') := by
    simp [freshenE, h]
  exact freshenE_rest _ _ _ _ _ this

/-- Freshen at one clause. -/
def freshenPat (ρ : Ren) (s : Supply) : Pat → Option (Pat × Supply)
  | .mk K bs e => do
    let (names, s) ← s.takeBinders bs
    let (e', s) ← freshenE (ρ.clause bs names) s e
    return (.mk K (ρ.clauseBinders bs names) e', s)

theorem freshenPat_mk {ρ : Ren} {s s' : Supply} {K : Con} {bs : List (Var × LTy)} {e : Expr} {p' : Pat}
    (h : freshenPat ρ s (.mk K bs e) = some (p', s')) :
    ∃ names s₁ e', s.takeBinders bs = some (names, s₁) ∧
      freshenE (ρ.clause bs names) s₁ e = some (e', s') ∧ p' = .mk K (ρ.clauseBinders bs names) e' := by
  simp only [freshenPat, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨names, s₁⟩, h₁, ⟨e', s₂⟩, h₂, rfl, rfl⟩ := h
  exact ⟨names, s₁, e', h₁, h₂, rfl⟩

theorem freshenPats_cons' {ρ : Ren} {s s' : Supply} {p : Pat} {ps ps' : List Pat}
    (h : freshenPats ρ s (p :: ps) = some (ps', s')) :
    ∃ p' s₁ ps₁, freshenPat ρ s p = some (p', s₁) ∧ freshenPats ρ s₁ ps = some (ps₁, s') ∧
      ps' = p' :: ps₁ := by
  obtain ⟨K, bs, e⟩ := p
  obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
  exact ⟨_, s₂, ps₁, by simp [freshenPat, h₁, h₂], h₃, rfl⟩

theorem freshenPat_rest {ρ : Ren} {s s' : Supply} {p p' : Pat} (h : freshenPat ρ s p = some (p', s')) :
    s'.Rest s := by
  obtain ⟨K, bs, e⟩ := p
  obtain ⟨names, s₁, e', h₁, h₂, -⟩ := freshenPat_mk h
  exact (freshenE_rest _ _ _ _ _ h₂).trans (.of_takeBinders h₁)

/-- Freshen of a clause list, clause by clause: the `i`-th freshened clause is
the `i`-th clause freshened at a supply between the whole list's. -/
theorem freshenPats_nth : ∀ {ρ : Ren} {s s' : Supply} {ps ps' : List Pat},
    freshenPats ρ s ps = some (ps', s') → ∃ hl : ps'.length = ps.length,
      ∀ i (hi : i < ps.length), ∃ sᵢ sᵢ', freshenPat ρ sᵢ ps[i] = some (ps'[i]'(hl ▸ hi), sᵢ') ∧
        sᵢ.Rest s ∧ s'.Rest sᵢ'
  | ρ, s, s', [], ps', h => by
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | ρ, s, s', p :: ps, ps', h => by
    obtain ⟨p', s₁, ps₁, h₁, h₂, rfl⟩ := freshenPats_cons' h
    obtain ⟨hl, ih⟩ := freshenPats_nth h₂
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨s, s₁, by simpa using h₁, .refl _, freshenPats_rest h₂⟩
    | succ i =>
      obtain ⟨sᵢ, sᵢ', h₃, h₄, h₅⟩ := ih i (by simpa using hi)
      exact ⟨sᵢ, sᵢ', by simpa using h₃, h₄.trans (freshenPat_rest h₁), h₅⟩

end SoCal
