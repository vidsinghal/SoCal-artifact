/-
The declaration scope discipline of a body, read on its atom binders, and
what it gives each part of the body (for lem:subst-fresh).

`ScopeA e`: `e`'s atom binders bind pairwise distinct atoms, and each binder's
atom occurs in `e` exactly once more than in the binder's own body (its
binding occurrence): def:singlybound's declaration scope, read at the body
(`SinglyBound`'s own count form). From it: a binder's atom occurs nowhere in
`e` outside its body, so not in a sibling, an annotation or a location form.
-/
import SoCal.Results.FreshenRen

namespace SoCal

def ScopeA (e : Expr) : Prop :=
  (e.atomBinders.map Prod.fst).Nodup ∧ ∀ ab ∈ e.atomBinders, e.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1

def Pat.atoms (p : Pat) : List Atom := locAtoms p.locs

def ScopeAP (p : Pat) : Prop :=
  (p.atomBinders.map Prod.fst).Nodup ∧ ∀ ab ∈ p.atomBinders, p.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1

theorem Pat.listLocs_count_atoms_le {p : Pat} {ps : List Pat} (hp : p ∈ ps) (a : Atom) :
    (locAtoms p.locs).count a ≤ (locAtoms (Pat.listLocs ps)).count a := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [Pat.listLocs, locAtoms, List.map_append, List.count_append] at ih ⊢
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · have := ih hp; omega

/-- A binder's atom occurs in the term once more than in the binder's body. -/
theorem Expr.count_atomBinder : ∀ (e : Expr) (a : Atom) (b : Expr), (a, b) ∈ e.atomBinders →
    b.atoms.count a + 1 ≤ e.atoms.count a := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ a b, (a, b) ∈ p.atomBinders →
      b.atoms.count a + 1 ≤ (locAtoms p.locs).count a)
    (motive_3 := fun ps => ∀ a b, (a, b) ∈ Pat.listAtomBinders ps →
      b.atoms.count a + 1 ≤ (locAtoms (Pat.listLocs ps)).count a) with
  | val v => intro a b h; simp [Expr.atomBinders] at h
  | app f ls vs => intro a b h; simp [Expr.atomBinders] at h
  | datacon K l vs => intro a b h; simp [Expr.atomBinders] at h
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro a b h
    simp only [Expr.atomBinders, List.mem_append] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih₁ ih₂ ⊢
    rcases h with h | h
    · have := ih₁ a b h; split_ifs <;> omega
    · have := ih₂ a b h; split_ifs <;> omega
  | letloc l le e ih =>
    intro a b h
    simp only [Expr.atomBinders, List.mem_cons, Prod.mk.injEq] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · simp only [Expr.atoms, locAtoms, beq_self_eq_true, if_true]; omega
    · have := ih a b h; split_ifs <;> omega
  | letregion R τ e ih =>
    intro a b h
    simp only [Expr.atomBinders] at h
    simp only [Expr.atoms, Expr.locs] at ih ⊢
    exact ih a b h
  | case v ps ih =>
    intro a b h
    simp only [Expr.atomBinders] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.count_append] at ih ⊢
    have := ih a b h; omega
  | mk K bs e ih =>
    rename_i a b h
    simp only [Pat.atomBinders, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    simp only [Pat.locs, locAtoms, List.map_append, List.count_append, Expr.atoms] at ih ⊢
    rcases h with ⟨b', hb', rfl, rfl⟩ | h
    · have : 0 < ((bs.map (·.2.loc)).map (·.atom)).count b'.2.loc.atom :=
        List.count_pos_iff.2 (List.mem_map.2 ⟨b'.2.loc, List.mem_map_of_mem hb', rfl⟩)
      simp only [Expr.atoms, locAtoms, List.map_map] at this ⊢; omega
    · have := ih a b h; omega
  | nil => rename_i a b h; simp [Pat.listAtomBinders] at h
  | cons p ps ihp ihps =>
    rename_i a b h
    simp only [Pat.listAtomBinders, List.mem_append] at h
    simp only [Pat.listLocs, locAtoms, List.map_append, List.count_append] at ihp ihps ⊢
    rcases h with h | h
    · have := ihp a b h; omega
    · have := ihps a b h; omega

theorem Expr.mem_atoms_of_binder {e : Expr} {a : Atom} {b : Expr} (h : (a, b) ∈ e.atomBinders) :
    a ∈ e.atoms := List.count_pos_iff.1 (by have := Expr.count_atomBinder e a b h; omega)

theorem Expr.boundAtoms_mem {e : Expr} {a : Atom} (h : a ∈ e.boundAtoms) : ∃ b, (a, b) ∈ e.atomBinders := by
  simp only [Expr.boundAtoms, List.mem_map] at h
  obtain ⟨⟨a', b⟩, hb, rfl⟩ := h
  exact ⟨b, hb⟩

/-! ### The discipline, part by part -/

theorem ScopeA.letE {x : Var} {t : LTy} {e₁ e₂ : Expr} (h : ScopeA (.letE x t e₁ e₂)) :
    ScopeA e₁ ∧ ScopeA e₂ ∧
      (∀ a ∈ e₁.boundAtoms, a ∉ e₂.atoms ∧ a ≠ t.loc.atom) ∧
      (∀ a ∈ e₂.boundAtoms, a ∉ e₁.atoms ∧ a ≠ t.loc.atom) := by
  obtain ⟨hnd, hc⟩ := h
  simp only [Expr.atomBinders, List.map_append] at hnd hc
  have hcount : ∀ a, (Expr.letE x t e₁ e₂).atoms.count a =
      (if t.loc.atom == a then 1 else 0) + e₁.atoms.count a + e₂.atoms.count a := by
    intro a
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
      List.count_append]
    split_ifs <;> simp_all <;> omega
  have side₁ : ∀ ab ∈ e₁.atomBinders, e₂.atoms.count ab.1 = 0 ∧ t.loc.atom ≠ ab.1 ∧
      e₁.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1 := by
    intro ab hab
    have h₁ := hc ab (List.mem_append_left _ hab)
    have h₂ := Expr.count_atomBinder e₁ ab.1 ab.2 hab
    rw [hcount] at h₁
    split_ifs at h₁ with ht
    · omega
    · refine ⟨by omega, fun e => ht (by simp [e]), by omega⟩
  have side₂ : ∀ ab ∈ e₂.atomBinders, e₁.atoms.count ab.1 = 0 ∧ t.loc.atom ≠ ab.1 ∧
      e₂.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1 := by
    intro ab hab
    have h₁ := hc ab (List.mem_append_right _ hab)
    have h₂ := Expr.count_atomBinder e₂ ab.1 ab.2 hab
    rw [hcount] at h₁
    split_ifs at h₁ with ht
    · omega
    · refine ⟨by omega, fun e => ht (by simp [e]), by omega⟩
  refine ⟨⟨(List.nodup_append.1 hnd).1, fun ab hab => (side₁ ab hab).2.2⟩,
    ⟨(List.nodup_append.1 hnd).2.1, fun ab hab => (side₂ ab hab).2.2⟩, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb⟩ := Expr.boundAtoms_mem ha
    obtain ⟨h₁, h₂, -⟩ := side₁ (a, b) hb
    exact ⟨fun h => by rw [List.count_eq_zero] at h₁; exact h₁ h, fun e => h₂ e.symm⟩
  · obtain ⟨b, hb⟩ := Expr.boundAtoms_mem ha
    obtain ⟨h₁, h₂, -⟩ := side₂ (a, b) hb
    exact ⟨fun h => by rw [List.count_eq_zero] at h₁; exact h₁ h, fun e => h₂ e.symm⟩

theorem ScopeA.letloc {l : Loc} {le : LocExpr} {e : Expr} (h : ScopeA (.letloc l le e)) :
    ScopeA e ∧ l.atom ∉ e.boundAtoms ∧ l.atom ∉ locAtoms le.locs ∧
      ∀ a ∈ e.boundAtoms, a ∉ locAtoms le.locs ∧ a ≠ l.atom := by
  obtain ⟨hnd, hc⟩ := h
  simp only [Expr.atomBinders, List.map_cons, List.nodup_cons] at hnd
  have hcount : ∀ a, (Expr.letloc l le e).atoms.count a =
      (if l.atom == a then 1 else 0) + (locAtoms le.locs).count a + e.atoms.count a := by
    intro a
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
      List.count_append]
    split_ifs <;> simp_all <;> omega
  have hL := hc (l.atom, e) (by simp [Expr.atomBinders])
  rw [hcount] at hL
  simp only [beq_self_eq_true, if_true] at hL
  have side : ∀ ab ∈ e.atomBinders, (locAtoms le.locs).count ab.1 = 0 ∧ l.atom ≠ ab.1 ∧
      e.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1 := by
    intro ab hab
    have h₁ := hc ab (by simp [Expr.atomBinders, hab])
    have h₂ := Expr.count_atomBinder e ab.1 ab.2 hab
    rw [hcount] at h₁
    split_ifs at h₁ with ht
    · omega
    · refine ⟨by omega, fun e => ht (by simp [e]), by omega⟩
  refine ⟨⟨hnd.2, fun ab hab => (side ab hab).2.2⟩, hnd.1, fun h => ?_, fun a ha => ?_⟩
  · have := List.count_pos_iff.2 h; omega
  · obtain ⟨b, hb⟩ := Expr.boundAtoms_mem ha
    obtain ⟨h₁, h₂, -⟩ := side (a, b) hb
    exact ⟨fun h => by rw [List.count_eq_zero] at h₁; exact h₁ h, fun e => h₂ e.symm⟩

theorem Pat.count_atomBinder (p : Pat) (a : Atom) (b : Expr) (h : (a, b) ∈ p.atomBinders) :
    b.atoms.count a + 1 ≤ p.atoms.count a := by
  obtain ⟨K, bs, e⟩ := p
  simp only [Pat.atomBinders, List.mem_append, List.mem_map, Prod.mk.injEq] at h
  simp only [Pat.atoms, Pat.locs, locAtoms, List.map_append, List.count_append]
  rcases h with ⟨b', hb', rfl, rfl⟩ | h
  · have : 0 < ((bs.map (·.2.loc)).map (·.atom)).count b'.2.loc.atom :=
      List.count_pos_iff.2 (List.mem_map.2 ⟨b'.2.loc, List.mem_map_of_mem hb', rfl⟩)
    simp only [Expr.atoms, locAtoms] at this ⊢; omega
  · have := Expr.count_atomBinder e a b h
    simp only [Expr.atoms, locAtoms] at this ⊢; omega

theorem Pat.listLocs_count_two {ps : List Pat} {i j : ℕ} (hi : i < ps.length) (hj : j < ps.length) (hij : i ≠ j)
    (a : Atom) : ps[i].atoms.count a + ps[j].atoms.count a ≤ (locAtoms (Pat.listLocs ps)).count a := by
  induction ps generalizing i j with
  | nil => simp at hi
  | cons q ps ih =>
    simp only [Pat.listLocs, locAtoms, List.map_append, List.count_append]
    have hle : ∀ k (hk : k < ps.length), ps[k].atoms.count a ≤ (locAtoms (Pat.listLocs ps)).count a :=
      fun k hk => Pat.listLocs_count_atoms_le (List.getElem_mem hk) a
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j =>
        have := hle j (by simpa using hj)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Pat.atoms, locAtoms] at this ⊢; omega
    | succ i =>
      cases j with
      | zero =>
        have := hle i (by simpa using hi)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Pat.atoms, locAtoms] at this ⊢; omega
      | succ j =>
        have := ih (by simpa using hi) (by simpa using hj) (fun e => hij (by rw [e]))
        simp only [List.getElem_cons_succ, locAtoms] at this ⊢; omega

theorem Pat.mem_listAtomBinders_iff {ab : Atom × Expr} {ps : List Pat} :
    ab ∈ Pat.listAtomBinders ps ↔ ∃ p ∈ ps, ab ∈ p.atomBinders := by
  induction ps with
  | nil => simp [Pat.listAtomBinders]
  | cons q ps ih => simp [Pat.listAtomBinders, ih]

theorem ScopeA.case {v : Val} {ps : List Pat} (h : ScopeA (.case v ps)) (i : ℕ) (hi : i < ps.length) :
    ScopeAP ps[i] ∧ ∀ a ∈ ps[i].atomBinders.map Prod.fst,
      a ∉ locAtoms v.locs ∧ ∀ j (hj : j < ps.length), j ≠ i → a ∉ ps[j].atoms := by
  obtain ⟨hnd, hc⟩ := h
  simp only [Expr.atomBinders] at hnd hc
  have hmem : ps[i] ∈ ps := List.getElem_mem hi
  have hsub : ∀ ab ∈ ps[i].atomBinders, ab ∈ Pat.listAtomBinders ps :=
    fun ab hab => Pat.mem_listAtomBinders_iff.2 ⟨_, hmem, hab⟩
  have hcount : ∀ a, (Expr.case v ps).atoms.count a =
      (locAtoms v.locs).count a + (locAtoms (Pat.listLocs ps)).count a := by
    intro a; simp [Expr.atoms, Expr.locs, locAtoms]
  have side : ∀ ab ∈ ps[i].atomBinders, (locAtoms v.locs).count ab.1 = 0 ∧
      (∀ j (hj : j < ps.length), j ≠ i → ps[j].atoms.count ab.1 = 0) ∧
      ps[i].atoms.count ab.1 = ab.2.atoms.count ab.1 + 1 := by
    intro ab hab
    have h₁ := hc ab (hsub ab hab)
    have h₂ := Pat.count_atomBinder _ ab.1 ab.2 hab
    have h₃ := Pat.listLocs_count_atoms_le hmem ab.1
    rw [hcount] at h₁
    refine ⟨by simp only [Pat.atoms] at h₂ h₃; omega, fun j hj hji => ?_, by simp only [Pat.atoms] at h₂ h₃ ⊢; omega⟩
    have h₄ := Pat.listLocs_count_two hi hj (Ne.symm hji) ab.1
    omega
  refine ⟨⟨?_, fun ab hab => (side ab hab).2.2⟩, fun a ha => ?_⟩
  · -- the binders of one clause are among the whole list's
    have hsl : ∀ (ps : List Pat) (i : ℕ) (hi : i < ps.length),
        (ps[i].atomBinders).Sublist (Pat.listAtomBinders ps) := by
      intro ps
      induction ps with
      | nil => intro i hi; simp at hi
      | cons q ps ih =>
        intro i hi
        cases i with
        | zero => exact List.sublist_append_left _ _
        | succ i => exact (ih i (by simpa using hi)).trans (List.sublist_append_right _ _)
    exact List.Nodup.sublist (List.Sublist.map Prod.fst (hsl ps i hi)) hnd
  · obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h₁, h₂, -⟩ := side ab hab
    exact ⟨fun h => by rw [List.count_eq_zero] at h₁; exact h₁ h,
      fun j hj hji h => by have := h₂ j hj hji; rw [List.count_eq_zero] at this; exact this h⟩

theorem ScopeAP.mk {K : Con} {bs : List (Var × LTy)} {e : Expr} (h : ScopeAP (.mk K bs e)) :
    ScopeA e ∧ (bs.map (·.2.loc.atom)).Nodup ∧ (∀ b ∈ bs, b.2.loc.atom ∉ e.boundAtoms) ∧
      ∀ a ∈ e.boundAtoms, a ∉ bs.map (·.2.loc.atom) := by
  obtain ⟨hnd, hc⟩ := h
  simp only [Pat.atomBinders, List.map_append, List.map_map] at hnd hc
  have hcount : ∀ a, (Pat.mk K bs e).atoms.count a =
      (bs.map (·.2.loc.atom)).count a + e.atoms.count a := by
    intro a; simp [Pat.atoms, Pat.locs, locAtoms, Expr.atoms, List.map_map, Function.comp_def]
  have side : ∀ ab ∈ e.atomBinders, (bs.map (·.2.loc.atom)).count ab.1 = 0 ∧
      e.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1 := by
    intro ab hab
    have h₁ := hc ab (List.mem_append_right _ hab)
    have h₂ := Expr.count_atomBinder e ab.1 ab.2 hab
    rw [hcount] at h₁
    omega
  have hnd' := List.nodup_append.1 hnd
  refine ⟨⟨hnd'.2.1, fun ab hab => (side ab hab).2⟩, by simpa [Function.comp_def] using hnd'.1,
    fun b hb h => ?_, fun a ha h => ?_⟩
  · obtain ⟨b', hb'⟩ := Expr.boundAtoms_mem h
    have := (side _ hb').1
    rw [List.count_eq_zero] at this
    exact this (List.mem_map.2 ⟨b, hb, rfl⟩)
  · obtain ⟨b', hb'⟩ := Expr.boundAtoms_mem ha
    have := (side _ hb').1
    rw [List.count_eq_zero] at this
    exact this h

end SoCal
