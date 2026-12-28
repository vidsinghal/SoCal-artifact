/-
lem:preservation-ap, item rp:singly: the reduct satisfies global binder
uniqueness and scope discipline. Its binder atoms are Freshen's picks; a pick
occurs in the freshened body only as its binding occurrence and inside that
binder's body (every other atom there is an image of the body's atoms under
the renaming in force, and no image is a pick); `σ` and the substitution move
no pick and bring none in.
-/
import SoCal.Results.ApPackage

namespace SoCal

/-! ### Freshen: the atoms of the freshened term, and the picks' counts -/

theorem Ren.val_locs (ρ : Ren) (v : Val) : (ρ.val v).locs = v.locs.map ρ.loc := by
  cases v <;> rfl

theorem Ren.vals_locs (ρ : Ren) (vs : List Val) :
    (vs.map ρ.val).flatMap Val.locs = (vs.flatMap Val.locs).map ρ.loc := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, Ren.val_locs, ih]

theorem Ren.locExpr_locs (ρ : Ren) (le : LocExpr) : (ρ.locExpr le).locs = le.locs.map ρ.loc := by
  cases le <;> rfl

theorem Ren.locAtoms_map (ρ : Ren) (ls : List Loc) : locAtoms (ls.map ρ.loc) = (locAtoms ls).map ρ.atom := by
  simp [locAtoms, Ren.loc, Function.comp_def]

theorem Ren.clause_atom (ρ : Ren) (bs : List (Var × LTy)) (names : List (Var × Atom)) (a : Atom) :
    (ρ.clause bs names).atom a ∈ names.map Prod.snd ∨ (ρ.clause bs names).atom a = ρ.atom a := by
  simp only [Ren.clause]
  cases h : (bs.zip names).find? (·.1.2.loc.atom = a) with
  | none => right; simp
  | some p =>
    left
    have hp := (List.of_mem_zip (List.mem_of_find?_eq_some h)).2
    simpa using ⟨p.2.1, hp⟩

theorem Ren.clauseBinders_atoms (ρ : Ren) {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (hl : names.length = bs.length) :
    (ρ.clauseBinders bs names).map (·.2.loc.atom) = names.map Prod.snd := by
  have hz : (bs.zip names).map Prod.snd = names := List.map_snd_zip (by omega)
  conv_rhs => rw [← hz]
  simp [Ren.clauseBinders, Function.comp_def]

/-- What Freshen gives of the atoms: each atom of the freshened term is an image
of one of the body's atoms under the renaming in force, or one of the term's
own binders; and each binder's atom occurs in the term once more than in the
binder's body. -/
def FreshCount (e e' : Expr) (ρ : Ren) : Prop :=
  (∀ y ∈ e'.atoms, (∃ x ∈ e.atoms, y = ρ.atom x) ∨ y ∈ e'.atomBinders.map Prod.fst) ∧
  (∀ ab ∈ e'.atomBinders, e'.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1)

def FreshCountP (ps ps' : List Pat) (ρ : Ren) : Prop :=
  (∀ y ∈ locAtoms (Pat.listLocs ps'), (∃ x ∈ locAtoms (Pat.listLocs ps), y = ρ.atom x) ∨
      y ∈ (Pat.listAtomBinders ps').map Prod.fst) ∧
  (∀ ab ∈ Pat.listAtomBinders ps', (locAtoms (Pat.listLocs ps')).count ab.1 = ab.2.atoms.count ab.1 + 1)

theorem freshenPats_atomBinders {ρ : Ren} {s s' : Supply} {ps ps' : List Pat}
    (h : freshenPats ρ s ps = some (ps', s')) :
    s.atoms = (Pat.listAtomBinders ps').map Prod.fst ++ s'.atoms := by
  have : freshenE ρ s (.case (.var ⟨0⟩) ps) = some (.case (ρ.val (.var ⟨0⟩)) ps', s') := by
    simp [freshenE, h]
  simpa [Expr.atomBinders] using freshenE_atomBinders _ _ _ _ _ this

/-- An atom neither an image nor a binder does not occur. -/
theorem count_zero_of {l : List Atom} {bs : List Atom} {img : Set Atom} {y : Atom}
    (h : ∀ z ∈ l, z ∈ img ∨ z ∈ bs) (h₁ : y ∉ img) (h₂ : y ∉ bs) : l.count y = 0 :=
  List.count_eq_zero.2 fun hy => (h y hy).elim h₁ h₂

theorem freshenE_count : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → s.atoms.Nodup → (∀ x ∈ e.atoms, ρ.atom x ∉ s.atoms) →
      FreshCount e e' ρ := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') → s.atoms.Nodup → (∀ x ∈ p.body.atoms, ρ.atom x ∉ s.atoms) →
        FreshCount p.body e' ρ)
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') → s.atoms.Nodup →
        (∀ x ∈ locAtoms (Pat.listLocs ps), ρ.atom x ∉ s.atoms) → FreshCountP ps ps' ρ) with
  | val v =>
    intro ρ s s' e' h _ _
    obtain ⟨rfl, rfl⟩ := freshenE_val h
    refine ⟨fun y hy => Or.inl ?_, by simp [Expr.atomBinders]⟩
    simp only [Expr.atoms, Expr.locs, Ren.val_locs, Ren.locAtoms_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩
  | app f ls vs =>
    intro ρ s s' e' h _ _
    obtain ⟨rfl, rfl⟩ := freshenE_app h
    refine ⟨fun y hy => Or.inl ?_, by simp [Expr.atomBinders]⟩
    simp only [Expr.atoms, Expr.locs, Ren.vals_locs, ← List.map_append, Ren.locAtoms_map,
      List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩
  | datacon K l vs =>
    intro ρ s s' e' h _ _
    obtain ⟨rfl, rfl⟩ := freshenE_datacon h
    refine ⟨fun y hy => Or.inl ?_, by simp [Expr.atomBinders]⟩
    simp only [Expr.atoms, Expr.locs, Ren.vals_locs, ← List.map_cons, Ren.locAtoms_map,
      List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h hnd himg
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    obtain ⟨-, -, ha⟩ := Supply.takeVar_eq h₁
    have hs₁ := freshenE_atomBinders _ _ _ _ _ h₂
    have hs₂ := freshenE_atomBinders _ _ _ _ _ h₃
    rw [ha] at hs₁
    have hA : ∀ z, z ∈ e₁.atoms ∨ z ∈ e₂.atoms ∨ z = t.loc.atom → z ∈ (Expr.letE x t e₁ e₂).atoms := by
      rintro z (hz | hz | rfl) <;> simp_all [Expr.atoms, Expr.locs, locAtoms]
    have hnd₂ : s₂.atoms.Nodup := (List.nodup_append.1 (hs₁ ▸ hnd)).2.1
    have hsub₂ : ∀ z ∈ s₂.atoms, z ∈ s.atoms := fun z hz => hs₁ ▸ List.mem_append_right _ hz
    obtain ⟨p₁, c₁⟩ := ih₁ ρ s₁ s₂ e₁' h₂ (ha ▸ hnd) (fun z hz => ha ▸ himg z (hA z (Or.inl hz)))
    obtain ⟨p₂, c₂⟩ := ih₂ _ s₂ s' e₂' h₃ hnd₂
      (fun z hz hm => himg z (hA z (Or.inr (Or.inl hz))) (hsub₂ _ hm))
    have hdisj : ∀ z ∈ e₁'.atomBinders.map Prod.fst, z ∉ s₂.atoms :=
      fun z hz hz' => (List.nodup_append.1 (hs₁ ▸ hnd)).2.2 z hz z hz' rfl
    have hb₁ : ∀ z ∈ e₁'.atomBinders.map Prod.fst, z ∈ s.atoms := fun z hz => hs₁ ▸ List.mem_append_left _ hz
    have hb₂ : ∀ z ∈ e₂'.atomBinders.map Prod.fst, z ∈ s₂.atoms := fun z hz => hs₂ ▸ List.mem_append_left _ hz
    -- an image of the body's atoms is no supply atom
    have hnimg : ∀ z ∈ s.atoms, ∀ w ∈ (Expr.letE x t e₁ e₂).atoms, z ≠ ρ.atom w :=
      fun z hz w hw e => himg w hw (e ▸ hz)
    have hcount : ∀ z, (Expr.letE x' (ρ.lty t) e₁' e₂').atoms.count z =
        (if ρ.atom t.loc.atom = z then 1 else 0) + e₁'.atoms.count z + e₂'.atoms.count z := by
      intro z
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
        List.count_append, Ren.lty, Ren.loc, beq_iff_eq]
      split_ifs <;> omega
    refine ⟨fun y hy => ?_, fun ab hab => ?_⟩
    · simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append] at hy
      simp only [Expr.atomBinders, List.map_append, List.mem_append]
      rcases hy with rfl | hy | hy
      · exact Or.inl ⟨t.loc.atom, hA _ (Or.inr (Or.inr rfl)), rfl⟩
      · rcases p₁ y hy with ⟨z, hz, rfl⟩ | hy
        · exact Or.inl ⟨z, hA z (Or.inl hz), rfl⟩
        · exact Or.inr (Or.inl hy)
      · rcases p₂ y hy with ⟨z, hz, rfl⟩ | hy
        · exact Or.inl ⟨z, hA z (Or.inr (Or.inl hz)), rfl⟩
        · exact Or.inr (Or.inr hy)
    · simp only [Expr.atomBinders, List.mem_append] at hab
      rw [hcount]
      rcases hab with hab | hab
      · have hm : ab.1 ∈ e₁'.atomBinders.map Prod.fst := List.mem_map_of_mem hab
        have ht : ¬ ρ.atom t.loc.atom = ab.1 := fun e =>
          hnimg _ (hb₁ _ hm) t.loc.atom (hA _ (Or.inr (Or.inr rfl))) e.symm
        have h0 : e₂'.atoms.count ab.1 = 0 :=
          count_zero_of (img := {y | ∃ z ∈ e₂.atoms, y = ρ.atom z}) p₂
            (fun ⟨z, hz, e⟩ => hnimg _ (hb₁ _ hm) z (hA z (Or.inr (Or.inl hz))) e)
            (fun h => hdisj _ hm (hb₂ _ h))
        rw [if_neg ht, h0, c₁ ab hab]; omega
      · have hm : ab.1 ∈ e₂'.atomBinders.map Prod.fst := List.mem_map_of_mem hab
        have ht : ¬ ρ.atom t.loc.atom = ab.1 := fun e =>
          hnimg _ (hsub₂ _ (hb₂ _ hm)) t.loc.atom (hA _ (Or.inr (Or.inr rfl))) e.symm
        have h0 : e₁'.atoms.count ab.1 = 0 :=
          count_zero_of (img := {y | ∃ z ∈ e₁.atoms, y = ρ.atom z}) p₁
            (fun ⟨z, hz, e⟩ => hnimg _ (hsub₂ _ (hb₂ _ hm)) z (hA z (Or.inl hz)) e)
            (fun h => hdisj _ h (hb₂ _ hm))
        rw [if_neg ht, h0, c₂ ab hab]; omega
  | letloc l le e ih =>
    intro ρ s s' e' h hnd himg
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    obtain ⟨ha, -, -⟩ := Supply.takeAtom_eq h₁
    have hs₁ := freshenE_atomBinders _ _ _ _ _ h₂
    rw [ha] at hnd himg
    obtain ⟨ha's, hnd₁⟩ := List.nodup_cons.1 hnd
    have hA : ∀ z, z ∈ locAtoms le.locs ∨ z ∈ e.atoms ∨ z = l.atom → z ∈ (Expr.letloc l le e).atoms := by
      rintro z (hz | hz | rfl) <;> simp_all [Expr.atoms, Expr.locs, locAtoms]
    have hnimg : ∀ z ∈ a' :: s₁.atoms, ∀ w ∈ (Expr.letloc l le e).atoms, z ≠ ρ.atom w :=
      fun z hz w hw e => himg w hw (e ▸ hz)
    obtain ⟨p₁, c₁⟩ := ih _ s₁ s' e₁' h₂ hnd₁ (fun z hz => by
      by_cases hz' : z = l.atom
      · subst hz'; simpa using ha's
      · simp only [Function.update_of_ne hz']
        exact fun hm => himg z (hA z (Or.inr (Or.inl hz))) (List.mem_cons_of_mem _ hm))
    have hb₁ : ∀ z ∈ e₁'.atomBinders.map Prod.fst, z ∈ s₁.atoms := fun z hz => hs₁ ▸ List.mem_append_left _ hz
    have hle : ∀ z ∈ a' :: s₁.atoms, (locAtoms (ρ.locExpr le).locs).count z = 0 := by
      intro z hz
      rw [Ren.locExpr_locs, Ren.locAtoms_map]
      exact List.count_eq_zero.2 fun hm => by
        obtain ⟨w, hw, e⟩ := List.mem_map.1 hm
        exact hnimg z hz w (hA w (Or.inl hw)) e.symm
    have hcount : ∀ z, (Expr.letloc ⟨a', (ρ.loc l).pos⟩ (ρ.locExpr le) e₁').atoms.count z =
        (if a' = z then 1 else 0) + (locAtoms (ρ.locExpr le).locs).count z + e₁'.atoms.count z := by
      intro z
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
        List.count_append, beq_iff_eq]
      split_ifs <;> omega
    refine ⟨fun y hy => ?_, fun ab hab => ?_⟩
    · simp only [Expr.atomBinders, List.map_cons, List.mem_cons]
      simp only [Expr.atoms, Expr.locs, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append, locAtoms] at hy
      rcases hy with rfl | hy | hy
      · exact Or.inr (Or.inl rfl)
      · have hy' : y ∈ locAtoms (ρ.locExpr le).locs := hy
        rw [Ren.locExpr_locs, Ren.locAtoms_map] at hy'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy'
        exact Or.inl ⟨w, hA w (Or.inl hw), rfl⟩
      · rcases p₁ y hy with ⟨z, hz, rfl⟩ | hy
        · by_cases hz' : z = l.atom
          · subst hz'; exact Or.inr (Or.inl (by simp))
          · exact Or.inl ⟨z, hA z (Or.inr (Or.inl hz)), by simp [Function.update_of_ne hz']⟩
        · exact Or.inr (Or.inr hy)
    · simp only [Expr.atomBinders, List.mem_cons] at hab
      rw [hcount]
      rcases hab with rfl | hab
      · simp only [if_true]
        rw [hle a' (List.mem_cons_self ..)]; omega
      · have hm := hb₁ _ (List.mem_map_of_mem hab)
        have hne : ¬ a' = ab.1 := fun e => ha's (e ▸ hm)
        rw [if_neg hne, hle _ (List.mem_cons_of_mem _ hm), c₁ ab hab]; omega
  | letregion R τ e ih =>
    intro ρ s s' e' h hnd himg
    obtain ⟨R', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letregion h
    obtain ⟨-, ha, -⟩ := Supply.takeRegion_eq h₁
    obtain ⟨p₁, c₁⟩ := ih _ s₁ s' e₁' h₂ (by rw [ha]; exact hnd) (by rw [ha]; exact himg)
    exact ⟨p₁, c₁⟩
  | case v ps ih =>
    intro ρ s s' e' h hnd himg
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    have hA : ∀ z ∈ locAtoms (Pat.listLocs ps), z ∈ (Expr.case v ps).atoms := by
      intro z hz; simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append]
      exact Or.inr hz
    have hs₁ := freshenPats_atomBinders h₁
    obtain ⟨p₁, c₁⟩ := ih ρ s s' ps' h₁ hnd (fun z hz => himg z (hA z hz))
    have hAv : ∀ w ∈ locAtoms v.locs, w ∈ (Expr.case v ps).atoms := by
      intro w hw; simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append]
      exact Or.inl hw
    have hv : ∀ z ∈ (Pat.listAtomBinders ps').map Prod.fst, (locAtoms (ρ.val v).locs).count z = 0 := by
      intro z hz
      rw [Ren.val_locs, Ren.locAtoms_map]
      refine List.count_eq_zero.2 fun hm => ?_
      obtain ⟨w, hw, e⟩ := List.mem_map.1 hm
      exact himg w (hAv w hw) (e ▸ hs₁ ▸ List.mem_append_left _ hz)
    refine ⟨fun y hy => ?_, fun ab hab => ?_⟩
    · simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append] at hy
      simp only [Expr.atomBinders]
      rcases hy with hy | hy
      · have hy' : y ∈ locAtoms (ρ.val v).locs := hy
        rw [Ren.val_locs, Ren.locAtoms_map] at hy'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy'
        exact Or.inl ⟨w, hAv w hw, rfl⟩
      · rcases p₁ y hy with ⟨z, hz, rfl⟩ | hy
        · exact Or.inl ⟨z, hA z hz, rfl⟩
        · exact Or.inr hy
    · simp only [Expr.atomBinders] at hab
      have h0 := hv _ (List.mem_map_of_mem hab)
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.count_append] at h0 ⊢
      have := c₁ ab hab
      simp only [Expr.atoms, locAtoms] at this
      omega
  | mk K bs e ih => rename_i ρ s s' e' h hnd himg; exact ih ρ s s' e' h hnd himg
  | nil =>
    rename_i ρ s s' ps' h _ _
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Pat.listLocs, locAtoms], by simp [Pat.listAtomBinders]⟩
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h hnd himg
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e₁', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    obtain ⟨hl, -, ha, -⟩ := Supply.takeBinders_eq h₁
    have hs₁ := freshenE_atomBinders _ _ _ _ _ h₂
    have hs₂ := freshenPats_atomBinders h₃
    rw [ha] at hnd himg
    have hnd₁ : s₁.atoms.Nodup := (List.nodup_append.1 hnd).2.1
    have hdN : ∀ z ∈ names.map Prod.snd, z ∉ s₁.atoms :=
      fun z hz hz' => (List.nodup_append.1 hnd).2.2 z hz z hz' rfl
    rw [hs₁] at hnd₁
    have hnd₂ : s₂.atoms.Nodup := (List.nodup_append.1 hnd₁).2.1
    have hd₁ : ∀ z ∈ e₁'.atomBinders.map Prod.fst, z ∉ s₂.atoms :=
      fun z hz hz' => (List.nodup_append.1 hnd₁).2.2 z hz z hz' rfl
    have hsub₁ : ∀ z ∈ s₁.atoms, z ∈ names.map Prod.snd ++ s₁.atoms := fun z hz => List.mem_append_right _ hz
    have hsub₂ : ∀ z ∈ s₂.atoms, z ∈ s₁.atoms := fun z hz => hs₁ ▸ List.mem_append_right _ hz
    have hb₁ : ∀ z ∈ e₁'.atomBinders.map Prod.fst, z ∈ s₁.atoms := fun z hz => hs₁ ▸ List.mem_append_left _ hz
    have hb₂ : ∀ z ∈ (Pat.listAtomBinders ps₁).map Prod.fst, z ∈ s₂.atoms :=
      fun z hz => hs₂ ▸ List.mem_append_left _ hz
    -- the clause's atoms and the rest's are the whole's
    have hAe : ∀ z ∈ e.atoms, z ∈ locAtoms (Pat.listLocs (.mk K bs e :: ps)) := by
      intro z hz
      simp only [Pat.listLocs, Pat.locs, locAtoms, List.map_append, List.mem_append]
      exact Or.inl (Or.inr hz)
    have hAp : ∀ z ∈ locAtoms (Pat.listLocs ps), z ∈ locAtoms (Pat.listLocs (.mk K bs e :: ps)) := by
      intro z hz
      simp only [Pat.listLocs, Pat.locs, locAtoms, List.map_append, List.mem_append]
      exact Or.inr hz
    have hnimg : ∀ z ∈ names.map Prod.snd ++ s₁.atoms, ∀ w ∈ locAtoms (Pat.listLocs (.mk K bs e :: ps)),
        z ≠ ρ.atom w := fun z hz w hw e => himg w hw (e ▸ hz)
    obtain ⟨p₁, c₁⟩ := ihp _ s₁ s₂ e₁' h₂ (hs₁ ▸ hnd₁) (fun z hz hm => by
      rcases Ren.clause_atom ρ bs names z with hc | hc
      · exact hdN _ hc hm
      · rw [hc] at hm; exact himg z (hAe z hz) (hsub₁ _ hm))
    obtain ⟨p₂, c₂⟩ := ihps ρ s₂ s' ps₁ h₃ hnd₂ (fun z hz hm =>
      himg z (hAp z hz) (hsub₁ _ (hsub₂ _ hm)))
    have hcb := Ren.clauseBinders_atoms ρ (bs := bs) hl
    -- the pieces of the new clause list
    have hlocs : ∀ z, (locAtoms (Pat.listLocs (Pat.mk K (ρ.clauseBinders bs names) e₁' :: ps₁))).count z =
        (names.map Prod.snd).count z + e₁'.atoms.count z + (locAtoms (Pat.listLocs ps₁)).count z := by
      intro z
      simp only [Pat.listLocs, Pat.locs, locAtoms, List.map_append, List.count_append, List.map_map]
      rw [← hcb]; simp [Function.comp_def, Expr.atoms, locAtoms]
    have hmem : ∀ y, y ∈ locAtoms (Pat.listLocs (Pat.mk K (ρ.clauseBinders bs names) e₁' :: ps₁)) ↔
        y ∈ names.map Prod.snd ∨ y ∈ e₁'.atoms ∨ y ∈ locAtoms (Pat.listLocs ps₁) := by
      intro y
      rw [← List.count_pos_iff, hlocs, ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff]
      omega
    have hab : ∀ ab, ab ∈ Pat.listAtomBinders (Pat.mk K (ρ.clauseBinders bs names) e₁' :: ps₁) ↔
        (ab.1 ∈ names.map Prod.snd ∧ ab.2 = e₁') ∨ ab ∈ e₁'.atomBinders ∨ ab ∈ Pat.listAtomBinders ps₁ := by
      intro ab
      simp only [Pat.listAtomBinders, Pat.atomBinders, List.mem_append]
      rw [← hcb]
      constructor
      · rintro ((h | h) | h)
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
          exact Or.inl ⟨List.mem_map_of_mem hb, rfl⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (⟨h, h'⟩ | h | h)
        · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
          exact Or.inl (Or.inl (List.mem_map.2 ⟨b, hb, by obtain ⟨a₁, a₂⟩ := ab; simp_all⟩))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    -- the rest's atoms: images or its binders, which lie in `s₂`
    have hr0 : ∀ z ∈ names.map Prod.snd ++ s₁.atoms, z ∉ s₂.atoms → (locAtoms (Pat.listLocs ps₁)).count z = 0 :=
      fun z hz hz₂ => count_zero_of (img := {y | ∃ w ∈ locAtoms (Pat.listLocs ps), y = ρ.atom w}) p₂
        (fun ⟨w, hw, e⟩ => hnimg z hz w (hAp w hw) e) (fun h => hz₂ (hb₂ _ h))
    have hnd' := hnd
    refine ⟨fun y hy => ?_, fun ab hab' => ?_⟩
    · rcases (hmem y).1 hy with hy | hy | hy
      · exact Or.inr (List.mem_map.2 ⟨(y, e₁'), (hab _).2 (Or.inl ⟨hy, rfl⟩), rfl⟩)
      · rcases p₁ y hy with ⟨z, hz, rfl⟩ | hy
        · rcases Ren.clause_atom ρ bs names z with hc | hc
          · exact Or.inr (List.mem_map.2 ⟨(_, e₁'), (hab _).2 (Or.inl ⟨hc, rfl⟩), rfl⟩)
          · rw [hc]; exact Or.inl ⟨z, hAe z hz, rfl⟩
        · obtain ⟨ab, h, rfl⟩ := List.mem_map.1 hy
          exact Or.inr (List.mem_map.2 ⟨ab, (hab _).2 (Or.inr (Or.inl h)), rfl⟩)
      · rcases p₂ y hy with ⟨z, hz, rfl⟩ | hy
        · exact Or.inl ⟨z, hAp z hz, rfl⟩
        · obtain ⟨ab, h, rfl⟩ := List.mem_map.1 hy
          exact Or.inr (List.mem_map.2 ⟨ab, (hab _).2 (Or.inr (Or.inr h)), rfl⟩)
    · rw [hlocs]
      rcases (hab ab).1 hab' with ⟨hn, he⟩ | h | h
      · -- a clause binder: once among the names, not in the rest
        rw [List.count_eq_one_of_mem (List.nodup_append.1 hnd).1 hn, he,
          hr0 _ (List.mem_append_left _ hn) (fun h => hdN _ hn (hsub₂ _ h))]
        omega
      · have hm := hb₁ _ (List.mem_map_of_mem h)
        rw [List.count_eq_zero.2 (fun h => hdN _ h hm),
          hr0 _ (List.mem_append_right _ hm) (hd₁ _ (List.mem_map_of_mem h)), c₁ ab h]
        omega
      · have hm := hb₂ _ (List.mem_map_of_mem h)
        have h0 : e₁'.atoms.count ab.1 = 0 :=
          count_zero_of (img := {y | ∃ z ∈ e.atoms, y = (ρ.clause bs names).atom z}) p₁
            (fun ⟨z, hz, e⟩ => by
              rcases Ren.clause_atom ρ bs names z with hc | hc
              · exact hdN _ (e ▸ hc) (hsub₂ _ hm)
              · exact hnimg _ (List.mem_append_right _ (hsub₂ _ hm)) z (hAe z hz) (e.trans hc))
            (fun h => hd₁ _ h hm)
        rw [List.count_eq_zero.2 (fun h => hdN _ h (hsub₂ _ hm)), h0, c₂ ab h]
        omega

/-! ### `σ` and the substitution: the binders and the picks' counts -/

mutual
/-- A binder of a relocated term is a binder of the term, its atom moved with
its location and its body relocated. -/
theorem Expr.ab_mapLocs (f : Loc → Loc) (g : Region → Region) : ∀ (e : Expr),
    ∀ ab ∈ (e.mapLocs f g).atomBinders, ∃ ab₀ ∈ e.atomBinders, ∃ l ∈ e.locs, l.atom = ab₀.1 ∧
      ab.1 = (f l).atom ∧ ab.2 = ab₀.2.mapLocs f g
  | .val _, ab, h => by simp [Expr.mapLocs, Expr.atomBinders] at h
  | .app _ _ _, ab, h => by simp [Expr.mapLocs, Expr.atomBinders] at h
  | .datacon _ _ _, ab, h => by simp [Expr.mapLocs, Expr.atomBinders] at h
  | .letE x t e₁ e₂, ab, h => by
    simp only [Expr.mapLocs, Expr.atomBinders, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨ab₀, h₀, l, hl, h₁, h₂, h₃⟩ := Expr.ab_mapLocs f g e₁ ab h
      exact ⟨ab₀, by simp [Expr.atomBinders, h₀], l, by simp [Expr.locs, hl], h₁, h₂, h₃⟩
    · obtain ⟨ab₀, h₀, l, hl, h₁, h₂, h₃⟩ := Expr.ab_mapLocs f g e₂ ab h
      exact ⟨ab₀, by simp [Expr.atomBinders, h₀], l, by simp [Expr.locs, hl], h₁, h₂, h₃⟩
  | .letloc l le e, ab, h => by
    simp only [Expr.mapLocs, Expr.atomBinders, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(l.atom, e), by simp [Expr.atomBinders], l, by simp [Expr.locs], rfl, rfl, rfl⟩
    · obtain ⟨ab₀, h₀, l', hl, h₁, h₂, h₃⟩ := Expr.ab_mapLocs f g e ab h
      exact ⟨ab₀, by simp [Expr.atomBinders, h₀], l', by simp [Expr.locs, hl], h₁, h₂, h₃⟩
  | .letregion R τ e, ab, h => by
    simp only [Expr.mapLocs, Expr.atomBinders] at h
    obtain ⟨ab₀, h₀, l, hl, h₁, h₂, h₃⟩ := Expr.ab_mapLocs f g e ab h
    exact ⟨ab₀, by simpa [Expr.atomBinders] using h₀, l, by simpa [Expr.locs] using hl, h₁, h₂, h₃⟩
  | .case v ps, ab, h => by
    simp only [Expr.mapLocs, Expr.atomBinders] at h
    obtain ⟨ab₀, h₀, l, hl, h₁, h₂, h₃⟩ := Pat.ab_listMapLocs f g ps ab h
    exact ⟨ab₀, by simpa [Expr.atomBinders] using h₀, l, by simp [Expr.locs, hl], h₁, h₂, h₃⟩
theorem Pat.ab_listMapLocs (f : Loc → Loc) (g : Region → Region) : ∀ (ps : List Pat),
    ∀ ab ∈ Pat.listAtomBinders (Pat.listMapLocs f g ps), ∃ ab₀ ∈ Pat.listAtomBinders ps,
      ∃ l ∈ Pat.listLocs ps, l.atom = ab₀.1 ∧ ab.1 = (f l).atom ∧ ab.2 = ab₀.2.mapLocs f g
  | [], ab, h => by simp [Pat.listMapLocs, Pat.listAtomBinders] at h
  | .mk K bs e :: ps, ab, h => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Pat.listAtomBinders, Pat.atomBinders, List.mem_append,
      List.map_map] at h
    rcases h with (h | h) | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      refine ⟨(b.2.loc.atom, e), ?_, b.2.loc, ?_, rfl, rfl, rfl⟩
      · simp only [Pat.listAtomBinders, Pat.atomBinders, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨b, hb, rfl⟩)
      · simp only [Pat.listLocs, Pat.locs, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨b, hb, rfl⟩)
    · obtain ⟨ab₀, h₀, l, hl, h₁, h₂, h₃⟩ := Expr.ab_mapLocs f g e ab h
      exact ⟨ab₀, by simp [Pat.listAtomBinders, Pat.atomBinders, h₀], l,
        by simp [Pat.listLocs, Pat.locs, hl], h₁, h₂, h₃⟩
    · obtain ⟨ab₀, h₀, l, hl, h₁, h₂, h₃⟩ := Pat.ab_listMapLocs f g ps ab h
      exact ⟨ab₀, by simp [Pat.listAtomBinders, h₀], l, by simp [Pat.listLocs, hl], h₁, h₂, h₃⟩
end

/-- A location map that keeps an atom and sends no other atom to it keeps
that atom's count. -/
theorem Expr.count_mapLocs {f : Loc → Loc} {g : Region → Region} {p : Atom}
    (hf : ∀ l : Loc, (f l).atom = p ↔ l.atom = p) (e : Expr) :
    (e.mapLocs f g).atoms.count p = e.atoms.count p := by
  simp only [Expr.atoms, locAtoms, Expr.locs_mapLocs', List.map_map]
  induction e.locs with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.count_cons, Function.comp_apply, beq_iff_eq, hf l] at ih ⊢
    rw [ih]

theorem vecSubst_valLocs {xs : List Var} {vs : List Val} {l : Loc} (h : l ∈ ValLocs (vecSubst xs vs)) :
    l ∈ vs.flatMap Val.locs := by
  obtain ⟨y, v, hv, hl⟩ := h
  simp only [vecSubst, Option.map_eq_some_iff] at hv
  obtain ⟨p, hp, rfl⟩ := hv
  exact List.mem_flatMap.2 ⟨p.2, (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2, hl⟩

/-- The substitution adds no pick. -/
theorem Expr.count_substV_atoms {e : Expr} {s : Var → Option Val} {p : Atom}
    (h : ∀ l ∈ ValLocs s, l.atom ≠ p) : (e.substV s).atoms.count p = e.atoms.count p := by
  simpa [Expr.atoms, locAtoms] using Expr.count_substV (fun l : Loc => l.atom) p e s h

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem boundAtoms_funsAtoms {fd : FunDecl} (hfd : fd ∈ FD) {a : Atom} (ha : a ∈ fd.boundAtoms) :
    a ∈ funsAtoms FD := by
  simp only [funsAtoms, List.mem_flatMap]
  refine ⟨fd, hfd, ?_⟩
  simp only [FunDecl.boundAtoms, List.mem_append] at ha
  simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
  rcases ha with ha | ha
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    exact Or.inl (List.mem_map.2 ⟨Loc.root q.1 q.2, by
      simp only [Scheme.locs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨q, hq, rfl⟩), rfl⟩)
  · obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 ha
    exact Or.inr (Expr.mem_atoms_of_binder hab)

/-- lem:preservation-ap, item rp:singly. The reduct's binder atoms are Freshen's
picks: distinct, fresh for the declarations, and not the bootstrap atom, which
`M` binds (item cfgwf:boot) and the picks avoid. Each pick occurs in the
reduct once more than in its binder's body (Freshen's count, kept by `σ`, which
moves no pick and sends no atom to one, and by the substitution, whose values
carry the caller's atoms). The reduct names no atom or region a declaration
binds: its locations carry picks or the call's atoms at the call's regions, and
the arguments' locations are the call's. Its region binders are Freshen's
supply regions, pairwise distinct, fresh for the declarations and for `M`, and
never free in it, so each keeps the scope discipline's count.

A body may bind regions: `hbare`/`hrb` ask every bare region and every binder
of the reduct to be a supply region, `hnamed` admits a location at a supply
region, and `hfreeR` asks that no free region of the reduct be a supply region
(the reduct is typed at `Θ`, whose domain the supply regions avoid). -/
theorem ap_singly {f : Var} {locs : List Loc} {vs : List Val} {L : Atom} {R : Region}
    (hsb : SinglyBound (.app f locs vs) FD L R) {M : MEnv} (hboot : (M (Loc.root L R)).isSome)
    {ts : Scheme} {xs : List Var} {body e₀ : Expr} {S : Store} {s rest : Supply}
    (hfun : FunctionLookup FD f ts xs body) (hs : s.FreshFor FD Θ S M (.app f locs vs))
    (hfr : freshenE Ren.id s body = some (e₀, rest))
    (hbare : ∀ R ∈ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).bareRegions, R ∈ s.regions)
    (hrb : ∀ R ∈ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).boundRegions, R ∈ s.regions)
    (hfreeR : ∀ r ∈ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).freeRegs, r ∉ s.regions)
    (hnamed : ∀ l ∈ (LocSubst.expr ⟨ts.quant, locs⟩ e₀).locs,
      (l.atom ∈ s.atoms ∨ l.atom ∈ locAtoms locs) ∧
        (l.pos.region ∈ locRegions locs ∨ l.pos.region ∈ s.regions)) :
    SinglyBound ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs) FD L R := by
  obtain ⟨fd, hfd, -, hts, -, hbody, -⟩ := hfun
  set σ : LocSubst := ⟨ts.quant, locs⟩ with hσ
  have hPs : ∀ a ∈ s.atoms, FreshAtomDyn FD M (.app f locs vs) a := hs.2.2.2.1
  have hwl : ∀ l ∈ locs, l.atom ∈ (Expr.app f locs vs).atoms := fun l hl => by
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append]
    exact Or.inl (List.mem_map_of_mem hl)
  have hwv : ∀ l ∈ ValLocs (vecSubst xs vs), l ∈ (Expr.app f locs vs).locs := fun l hl => by
    simp only [Expr.locs, List.mem_append]; exact Or.inr (vecSubst_valLocs hl)
  have hqF : ∀ q ∈ ts.quant, q.1 ∈ funsAtoms FD := fun q hq =>
    boundAtoms_funsAtoms hfd (by rw [FunDecl.boundAtoms, hts]; exact List.mem_append_left _ (List.mem_map_of_mem hq))
  -- `σ` keeps each pick and sends no other atom to it
  have hσp : ∀ p ∈ s.atoms, ∀ l : Loc, (σ.loc l).atom = p ↔ l.atom = p := by
    intro p hp l
    have hnr : p ∉ σ.roots.map Prod.fst := fun h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      exact (hPs _ hp).2.2 (hqF q hq)
    constructor
    · intro h
      rcases LocSubst.loc_atom σ l with e | e
      · rw [← e]; exact h
      · rw [e] at h
        rcases LocSubst.atomMap_cases σ l.pos.region l.atom with e' | ⟨x, hx, -, e'⟩
        · rw [← e']; exact h
        · rw [e'] at h
          have hx₂ : x.2 ∈ locs := (List.of_mem_zip hx).2
          exact absurd (h ▸ hwl _ hx₂) (hPs _ hp).2.1
    · intro h
      rcases LocSubst.loc_atom σ l with e | e
      · rw [e]; exact h
      · rw [e, h]; exact LocSubst.atomMap_other hnr
  have hvp : ∀ p ∈ s.atoms, ∀ l ∈ ValLocs (vecSubst xs vs), l.atom ≠ p := fun p hp l hl e =>
    (hPs _ hp).2.1 (e ▸ List.mem_map_of_mem (hwv l hl))
  -- the binders
  have hbind := freshenE_atomBinders _ _ _ _ _ hfr
  have hB₀ : ∀ a ∈ e₀.atomBinders.map Prod.fst, a ∈ s.atoms := fun a ha => by
    rw [hbind]; exact List.mem_append_left _ ha
  have hab : ((σ.expr e₀).substVec xs vs).atomBinders.map Prod.fst = e₀.atomBinders.map Prod.fst := by
    rw [Expr.substVec, Expr.abFst_substV]
    exact Expr.abFst_mapLocs σ.loc id e₀ fun l _ ha => (hσp _ (hB₀ _ ha) l).2 rfl
  have hbodyF : ∀ x ∈ body.atoms, x ∈ funsAtoms FD := fun x hx => by
    simp only [funsAtoms, List.mem_flatMap]
    refine ⟨fd, hfd, ?_⟩
    simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
    exact Or.inr (hbody ▸ hx)
  obtain ⟨-, hcnt⟩ := freshenE_count body Ren.id s rest e₀ hfr hs.1
    (fun x hx hm => (hPs _ hm).2.2 (hbodyF x hx))
  -- the redex's own discipline
  obtain ⟨hu₁, hu₂, -, -, hdecl⟩ := hsb
  simp only [Expr.atomBinders, Expr.regionBinders, List.map_nil, List.nil_append] at hu₁ hu₂
  have hLM : L ∈ M.atoms := ⟨Loc.root L R, hboot, rfl⟩
  have hbF : ∀ a ∈ FD.flatMap FunDecl.boundAtoms, a ∈ funsAtoms FD := fun a ha => by
    obtain ⟨fd', hfd', ha'⟩ := List.mem_flatMap.1 ha
    exact boundAtoms_funsAtoms hfd' ha'
  -- the reduct's region binders: Freshen's, pairwise distinct supply regions
  have hPr : ∀ r ∈ s.regions, FreshRegionDyn FD Θ S M (.app f locs vs) r := hs.2.2.2.2.1
  have hrbeq : ((σ.expr e₀).substVec xs vs).regionBinders.map Prod.fst = e₀.regionBinders.map Prod.fst := by
    rw [Expr.substVec, Expr.rb_substV]
    have := Expr.rb_mapLocs e₀ σ.loc id
    simpa [LocSubst.expr] using this
  have hrbnd : (((σ.expr e₀).substVec xs vs).regionBinders.map Prod.fst).Nodup := by
    rw [hrbeq]
    have h := freshenE_regionBinders_supply _ _ _ _ _ hfr
    have hnd := hs.2.1
    rw [h] at hnd
    exact (List.nodup_append.1 hnd).1
  have hbRF : ∀ r ∈ FD.flatMap FunDecl.boundRegions, r ∈ funsRegions FD := fun r hr => by
    obtain ⟨fd', hfd', hr'⟩ := List.mem_flatMap.1 hr
    exact FunDecl.boundRegions_funs hfd' hr'
  have hRM : R ∈ M.regions := ⟨Loc.root L R, hboot, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · -- uniqueness
    rw [hab, List.append_assoc]
    refine List.nodup_append.2 ⟨(List.nodup_append.1 (hbind ▸ hs.1)).1, hu₁, fun a ha b hb e => ?_⟩
    subst e
    have hp := hB₀ a ha
    rcases List.mem_append.1 hb with hb | hb
    · exact (hPs _ hp).2.2 (hbF a hb)
    · rw [List.mem_singleton.1 hb] at hp; exact (hPs _ hp).1 hLM
  · rw [List.append_assoc]
    refine List.nodup_append.2 ⟨hrbnd, hu₂, fun a ha b hb e => ?_⟩
    subst e
    have hp := hrb a ha
    rcases List.mem_append.1 hb with hb | hb
    · exact (hPr _ hp).2.2.2.1 (hbRF a hb)
    · rw [List.mem_singleton.1 hb] at hp; exact (hPr _ hp).2.1 hRM
  · -- main-expression scope for atoms
    intro ab hab'
    obtain ⟨ab₀, hab₀, s', hs', h₁, h₂⟩ := Expr.ab_substV _ _ ab hab'
    obtain ⟨ab₁, hab₁, l, -, hl₁, h₃, h₄⟩ := Expr.ab_mapLocs σ.loc id e₀ ab₀ hab₀
    have hp : ab₁.1 ∈ s.atoms := hB₀ _ (List.mem_map_of_mem hab₁)
    have hab1 : ab.1 = ab₁.1 := by rw [h₁, h₃]; exact (hσp _ hp l).2 hl₁
    rw [h₂, h₄, hab1, Expr.substVec, Expr.count_substV_atoms (hvp _ hp),
      Expr.count_substV_atoms (fun l hl => hvp _ hp l (hs' hl))]
    show (e₀.mapLocs σ.loc id).atoms.count _ = _
    rw [Expr.count_mapLocs (hσp _ hp), Expr.count_mapLocs (hσp _ hp)]
    exact hcnt ab₁ hab₁
  · exact Expr.scope_count hrbnd fun r hr hf => hfreeR r hf (hrb r hr)
  · -- declaration scope
    obtain ⟨hA, hR, hc₁, hc₂⟩ := hdecl i hi
    have hFi : FD[i] ∈ FD := List.getElem_mem hi
    have hrF : ∀ r ∈ FD[i].boundRegions, r ∉ s.regions := fun r hr hs' =>
      (hPr _ hs').2.2.2.1 (FunDecl.boundRegions_funs hFi hr)
    refine ⟨fun a ha => ⟨fun hae => ?_, (hA a ha).2⟩, fun r hr => ⟨fun hre => ?_, (hR r hr).2⟩, hc₁, hc₂⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hae
      rcases Expr.locs_substV_sub _ _ l hl with hl | hl
      · rcases (hnamed l hl).1 with h | h
        · exact (hPs _ h).2.2 (boundAtoms_funsAtoms hFi ha)
        · obtain ⟨l', hl', he⟩ := List.mem_map.1 h
          exact (hA _ ha).1 (he ▸ hwl l' hl')
      · exact (hA _ ha).1 (List.mem_map_of_mem (hwv l hl))
    · simp only [Expr.regions, Expr.substVec, Expr.bareRegions_substV, List.mem_append] at hre
      rcases hre with hre | hre
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hre
        rcases Expr.locs_substV_sub _ _ l hl with hl | hl
        · rcases (hnamed l hl).2 with h | h
          · obtain ⟨l', hl', he⟩ := List.mem_map.1 h
            apply (hR _ hr).1
            simp only [Expr.regions, Expr.locs, locRegions, List.map_append, List.mem_append]
            exact Or.inl (Or.inl (he ▸ List.mem_map_of_mem hl'))
          · exact hrF _ hr h
        · apply (hR _ hr).1
          simp only [Expr.regions, List.mem_append]
          exact Or.inl (List.mem_map_of_mem (hwv l hl))
      · exact hrF _ hr (hbare _ (by simpa [Expr.substVec, Expr.bareRegions_substV] using hre))

end SoCal
