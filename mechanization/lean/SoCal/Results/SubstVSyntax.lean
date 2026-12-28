/-
Syntactic facts about capture-avoiding variable-for-value substitution
(`Expr.substV`), as the D-Let-Val case of Preservation reads them: the
locations of the result are the term's own and the substituted values', every
location of the term survives, and the binders, annotations, bare regions,
`letregion`s and `start`s are the term's own.
-/
import SoCal.Results.RegionBinders
import SoCal.Results.FreshenScope

namespace SoCal

/-- The locations the values a substitution sends variables to carry. -/
def ValLocs (s : Var → Option Val) : Set Loc := {l | ∃ y v, s y = some v ∧ l ∈ v.locs}

theorem renameBinders_length (avoid cap : List Var) :
    ∀ xs : List Var, (renameBinders avoid cap xs).1.length = xs.length
  | [] => rfl
  | x :: xs => by
    unfold renameBinders
    split_ifs
    · simp [renameBinders_length _ cap xs]
    · simp [renameBinders_length _ cap xs]

theorem renameBinders_var (avoid cap : List Var) :
    ∀ (xs : List Var) (y : Var) (v : Val), (renameBinders avoid cap xs).2 y = some v → v.locs = []
  | [], y, v, h => by simp [renameBinders] at h
  | x :: xs, y, v, h => by
    unfold renameBinders at h
    split_ifs at h with hx
    · simp only at h
      split_ifs at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · exact renameBinders_var _ cap xs y v h
    · simp only at h
      split_ifs at h
      exact renameBinders_var _ cap xs y v h

theorem ValLocs.dropVars {s : Var → Option Val} {xs : List Var} :
    ValLocs (dropVars s xs) ⊆ ValLocs s := by
  rintro l ⟨y, v, h, hl⟩
  simp only [SoCal.dropVars] at h
  split_ifs at h
  exact ⟨y, v, h, hl⟩

theorem ValLocs.overlay {r s : Var → Option Val} (hr : ∀ y v, r y = some v → v.locs = []) :
    ValLocs (overlay r s) ⊆ ValLocs s := by
  rintro l ⟨y, v, h, hl⟩
  simp only [SoCal.overlay] at h
  cases hry : r y with
  | none => rw [hry] at h; exact ⟨y, v, h, hl⟩
  | some w =>
    rw [hry] at h
    simp only [Option.orElse, Option.some.injEq] at h
    subst h
    rw [hr y w hry] at hl; simp at hl

/-- The substitutions the traversal reaches under a binder carry no location the
outer one does not. -/
theorem ValLocs.inner {s : Var → Option Val} {avoid cap xs ys : List Var} :
    ValLocs (SoCal.overlay (renameBinders avoid cap xs).2 (SoCal.dropVars s ys)) ⊆ ValLocs s :=
  (ValLocs.overlay (renameBinders_var avoid cap xs)).trans ValLocs.dropVars

theorem Val.locs_substV (s : Var → Option Val) (v : Val) :
    (∀ l ∈ (v.substV s).locs, l ∈ v.locs ∨ l ∈ ValLocs s) ∧ v.locs ⊆ (v.substV s).locs := by
  cases v with
  | var y =>
    refine ⟨fun l hl => ?_, by simp [Val.locs]⟩
    simp only [Val.substV] at hl
    cases hs : s y with
    | none => rw [hs] at hl; simp [Val.locs] at hl
    | some w => rw [hs] at hl; exact Or.inr ⟨y, w, hs, hl⟩
  | locval l => exact ⟨fun l' h => Or.inl (by simpa [Val.substV] using h), by simp [Val.substV]⟩

theorem Val.count_substV {β : Type} [DecidableEq β] (f : Loc → β) (b : β) {s : Var → Option Val}
    (h : ∀ l ∈ ValLocs s, f l ≠ b) (v : Val) :
    ((v.substV s).locs.map f).count b = (v.locs.map f).count b := by
  cases v with
  | var y =>
    simp only [Val.substV, Val.locs, List.map_nil, List.count_nil]
    cases hs : s y with
    | none => simp [Val.locs]
    | some w =>
      simp only [Option.getD_some]
      rw [List.count_eq_zero]
      intro hm
      obtain ⟨l, hl, hlb⟩ := List.mem_map.1 hm
      exact h l ⟨y, w, hs, hl⟩ hlb
  | locval l => rfl

theorem map_loc_zip {xs : List Var} {bs : List (Var × LTy)} (h : xs.length = bs.length) :
    (xs.zip (bs.map (·.2))).map (fun x => x.2.loc) = bs.map (fun x => x.2.loc) := by
  have := List.map_snd_zip (l₁ := xs) (l₂ := bs.map (·.2)) (by simp [h])
  calc (xs.zip (bs.map (·.2))).map (fun x => x.2.loc)
      = ((xs.zip (bs.map (·.2))).map Prod.snd).map LTy.loc := by simp [List.map_map]
    _ = bs.map (fun x => x.2.loc) := by rw [this]; simp [List.map_map]

theorem map_lty_zip {xs : List Var} {bs : List (Var × LTy)} (h : xs.length = bs.length) :
    (xs.zip (bs.map (·.2))).map (·.2) = bs.map (·.2) :=
  List.map_snd_zip (by simp [h])

theorem List.count_flatMap_congr {α β : Type} [BEq β] (g g' : α → List β) (b : β) :
    ∀ (xs : List α), (∀ x ∈ xs, (g x).count b = (g' x).count b) →
      (xs.flatMap g).count b = (xs.flatMap g').count b
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.count_append]
    rw [h x List.mem_cons_self, List.count_flatMap_congr g g' b xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-! ### Locations -/

mutual
theorem Expr.locs_substV_sub : ∀ (e : Expr) (s : Var → Option Val),
    ∀ l ∈ (e.substV s).locs, l ∈ e.locs ∨ l ∈ ValLocs s
  | .val v, s, l, h => by
    simp only [Expr.substV, Expr.locs] at h ⊢; exact (Val.locs_substV s v).1 l h
  | .app f ls vs, s, l, h => by
    simp only [Expr.substV, Expr.locs, List.mem_append, List.mem_flatMap, List.mem_map] at h ⊢
    rcases h with h | ⟨_, ⟨v, hv, rfl⟩, hl⟩
    · exact Or.inl (Or.inl h)
    · rcases (Val.locs_substV s v).1 l hl with h | h
      · exact Or.inl (Or.inr ⟨v, hv, h⟩)
      · exact Or.inr h
  | .datacon K l₀ vs, s, l, h => by
    simp only [Expr.substV, Expr.locs, List.mem_cons, List.mem_flatMap, List.mem_map] at h ⊢
    rcases h with h | ⟨_, ⟨v, hv, rfl⟩, hl⟩
    · exact Or.inl (Or.inl h)
    · rcases (Val.locs_substV s v).1 l hl with h | h
      · exact Or.inl (Or.inr ⟨v, hv, h⟩)
      · exact Or.inr h
  | .letE x t e₁ e₂, s, l, h => by
    simp only [Expr.substV, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Expr.locs_substV_sub e₁ s l h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
    · rcases Expr.locs_substV_sub e₂ _ l h with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (ValLocs.inner h)
  | .letloc l₀ le e, s, l, h => by
    simp only [Expr.substV, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · rcases Expr.locs_substV_sub e s l h with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  | .letregion R τ e, s, l, h => by
    simp only [Expr.substV, Expr.locs] at h ⊢; exact Expr.locs_substV_sub e s l h
  | .case v ps, s, l, h => by
    simp only [Expr.substV, Expr.locs, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases (Val.locs_substV s v).1 l h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases Pat.locs_listSubstV_sub ps s l h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
theorem Pat.locs_listSubstV_sub : ∀ (ps : List Pat) (s : Var → Option Val),
    ∀ l ∈ Pat.listLocs (Pat.listSubstV s ps), l ∈ Pat.listLocs ps ∨ l ∈ ValLocs s
  | [], s, l, h => by simp [Pat.listSubstV, Pat.listLocs] at h
  | .mk K bs e :: ps, s, l, h => by
    simp only [Pat.listSubstV, Pat.substV, Pat.listLocs, Pat.locs, List.mem_append] at h ⊢
    have hlen := renameBinders_length ((bs.map (·.1)) ++ e.allVars ++
      rangeVars (dropVars s (bs.map (·.1))) e.freeVars)
      (rangeVars (dropVars s (bs.map (·.1))) e.freeVars) (bs.map (·.1))
    rcases h with (h | h) | h
    · refine Or.inl (Or.inl (Or.inl ?_))
      rwa [map_loc_zip (by simpa using hlen)] at h
    · rcases Expr.locs_substV_sub e _ l h with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (ValLocs.inner h)
    · rcases Pat.locs_listSubstV_sub ps s l h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
end

mutual
theorem Expr.locs_substV_sup : ∀ (e : Expr) (s : Var → Option Val), e.locs ⊆ (e.substV s).locs
  | .val v, s => by simp only [Expr.substV, Expr.locs]; exact (Val.locs_substV s v).2
  | .app f ls vs, s => by
    intro l h
    simp only [Expr.substV, Expr.locs, List.mem_append, List.mem_flatMap, List.mem_map] at h ⊢
    rcases h with h | ⟨v, hv, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨v, hv, rfl⟩, (Val.locs_substV s v).2 hl⟩
  | .datacon K l₀ vs, s => by
    intro l h
    simp only [Expr.substV, Expr.locs, List.mem_cons, List.mem_flatMap, List.mem_map] at h ⊢
    rcases h with h | ⟨v, hv, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨v, hv, rfl⟩, (Val.locs_substV s v).2 hl⟩
  | .letE x t e₁ e₂, s => by
    intro l h
    simp only [Expr.substV, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Expr.locs_substV_sup e₁ s h))
    · exact Or.inr (Or.inr (Expr.locs_substV_sup e₂ _ h))
  | .letloc l₀ le e, s => by
    intro l h
    simp only [Expr.substV, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Expr.locs_substV_sup e s h))
  | .letregion R τ e, s => by simp only [Expr.substV, Expr.locs]; exact Expr.locs_substV_sup e s
  | .case v ps, s => by
    intro l h
    simp only [Expr.substV, Expr.locs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl ((Val.locs_substV s v).2 h)
    · exact Or.inr (Pat.locs_listSubstV_sup ps s h)
theorem Pat.locs_listSubstV_sup : ∀ (ps : List Pat) (s : Var → Option Val),
    Pat.listLocs ps ⊆ Pat.listLocs (Pat.listSubstV s ps)
  | [], s => by simp [Pat.listSubstV, Pat.listLocs]
  | .mk K bs e :: ps, s => by
    intro l h
    simp only [Pat.listSubstV, Pat.substV, Pat.listLocs, Pat.locs, List.mem_append] at h ⊢
    have hlen := renameBinders_length ((bs.map (·.1)) ++ e.allVars ++
      rangeVars (dropVars s (bs.map (·.1))) e.freeVars)
      (rangeVars (dropVars s (bs.map (·.1))) e.freeVars) (bs.map (·.1))
    rcases h with (h | h) | h
    · refine Or.inl (Or.inl ?_)
      rwa [map_loc_zip (by simpa using hlen)]
    · exact Or.inl (Or.inr (Expr.locs_substV_sup e _ h))
    · exact Or.inr (Pat.locs_listSubstV_sup ps s h)
end

/-! ### Counts -/

theorem count_map_flatMap_vals {β : Type} [DecidableEq β] (f : Loc → β) (b : β)
    {s : Var → Option Val} (h : ∀ l ∈ ValLocs s, f l ≠ b) :
    ∀ vs : List Val, (((vs.map (Val.substV s)).flatMap Val.locs).map f).count b =
      ((vs.flatMap Val.locs).map f).count b
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.count_append]
    rw [Val.count_substV f b h v, count_map_flatMap_vals f b h vs]

mutual
theorem Expr.count_substV {β : Type} [DecidableEq β] (f : Loc → β) (b : β) :
    ∀ (e : Expr) (s : Var → Option Val), (∀ l ∈ ValLocs s, f l ≠ b) →
      ((e.substV s).locs.map f).count b = (e.locs.map f).count b
  | .val v, s, h => by simp only [Expr.substV, Expr.locs]; exact Val.count_substV f b h v
  | .app _ ls vs, s, h => by
    simp only [Expr.substV, Expr.locs, List.map_append, List.count_append]
    rw [count_map_flatMap_vals f b h vs]
  | .datacon _ l vs, s, h => by
    simp only [Expr.substV, Expr.locs, List.map_cons, List.count_cons]
    rw [count_map_flatMap_vals f b h vs]
  | .letE x t e₁ e₂, s, h => by
    simp only [Expr.substV, Expr.locs, List.map_cons, List.map_append, List.count_cons,
      List.count_append]
    rw [Expr.count_substV f b e₁ s h,
      Expr.count_substV f b e₂ _ (fun l hl => h l (ValLocs.inner hl))]
  | .letloc l le e, s, h => by
    simp only [Expr.substV, Expr.locs, List.map_cons, List.map_append, List.count_cons,
      List.count_append]
    rw [Expr.count_substV f b e s h]
  | .letregion R τ e, s, h => by simp only [Expr.substV, Expr.locs]; exact Expr.count_substV f b e s h
  | .case v ps, s, h => by
    simp only [Expr.substV, Expr.locs, List.map_append, List.count_append]
    rw [Val.count_substV f b h v, Pat.count_listSubstV f b ps s h]
theorem Pat.count_listSubstV {β : Type} [DecidableEq β] (f : Loc → β) (b : β) :
    ∀ (ps : List Pat) (s : Var → Option Val), (∀ l ∈ ValLocs s, f l ≠ b) →
      ((Pat.listLocs (Pat.listSubstV s ps)).map f).count b = ((Pat.listLocs ps).map f).count b
  | [], s, h => rfl
  | .mk K bs e :: ps, s, h => by
    have hlen := renameBinders_length ((bs.map (·.1)) ++ e.allVars ++
      rangeVars (dropVars s (bs.map (·.1))) e.freeVars)
      (rangeVars (dropVars s (bs.map (·.1))) e.freeVars) (bs.map (·.1))
    simp only [Pat.listSubstV, Pat.substV, Pat.listLocs, Pat.locs, List.map_append, List.count_append]
    rw [map_loc_zip (by simpa using hlen),
      Expr.count_substV f b e _ (fun l hl => h l (ValLocs.inner hl)), Pat.count_listSubstV f b ps s h]
end

/-! ### Bare regions, `letregion`s, `start`s and annotations -/

mutual
theorem Expr.bareRegions_substV : ∀ (e : Expr) (s : Var → Option Val),
    (e.substV s).bareRegions = e.bareRegions
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, s => by
    simp only [Expr.substV, Expr.bareRegions]; rw [Expr.bareRegions_substV e₁, Expr.bareRegions_substV e₂]
  | .letloc _ _ e, s => by simp only [Expr.substV, Expr.bareRegions]; rw [Expr.bareRegions_substV e]
  | .letregion R τ e, s => by simp only [Expr.substV, Expr.bareRegions]; rw [Expr.bareRegions_substV e]
  | .case _ ps, s => by simp only [Expr.substV, Expr.bareRegions]; exact Pat.bareRegions_listSubstV ps s
theorem Pat.bareRegions_listSubstV : ∀ (ps : List Pat) (s : Var → Option Val),
    Pat.listBareRegions (Pat.listSubstV s ps) = Pat.listBareRegions ps
  | [], _ => rfl
  | .mk K bs e :: ps, s => by
    simp only [Pat.listSubstV, Pat.substV, Pat.listBareRegions, Pat.bareRegions]
    rw [Expr.bareRegions_substV e, Pat.bareRegions_listSubstV ps s]
end

mutual
theorem Expr.letregions_substV : ∀ (e : Expr) (s : Var → Option Val),
    (e.substV s).letregions = e.letregions
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, s => by
    simp only [Expr.substV, Expr.letregions]; rw [Expr.letregions_substV e₁, Expr.letregions_substV e₂]
  | .letloc _ _ e, s => by simp only [Expr.substV, Expr.letregions]; rw [Expr.letregions_substV e]
  | .letregion R τ e, s => by simp only [Expr.substV, Expr.letregions]; rw [Expr.letregions_substV e]
  | .case _ ps, s => by simp only [Expr.substV, Expr.letregions]; exact Pat.letregions_listSubstV ps s
theorem Pat.letregions_listSubstV : ∀ (ps : List Pat) (s : Var → Option Val),
    Pat.listLetregions (Pat.listSubstV s ps) = Pat.listLetregions ps
  | [], _ => rfl
  | .mk K bs e :: ps, s => by
    simp only [Pat.listSubstV, Pat.substV, Pat.listLetregions, Pat.letregions]
    rw [Expr.letregions_substV e, Pat.letregions_listSubstV ps s]
end

mutual
theorem Expr.starts_substV : ∀ (e : Expr) (s : Var → Option Val), (e.substV s).starts = e.starts
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, s => by
    simp only [Expr.substV, Expr.starts]; rw [Expr.starts_substV e₁, Expr.starts_substV e₂]
  | .letloc _ _ e, s => by simp only [Expr.substV, Expr.starts]; rw [Expr.starts_substV e]
  | .letregion R τ e, s => by simp only [Expr.substV, Expr.starts]; rw [Expr.starts_substV e]
  | .case _ ps, s => by simp only [Expr.substV, Expr.starts]; exact Pat.starts_listSubstV ps s
theorem Pat.starts_listSubstV : ∀ (ps : List Pat) (s : Var → Option Val),
    Pat.listStarts (Pat.listSubstV s ps) = Pat.listStarts ps
  | [], _ => rfl
  | .mk K bs e :: ps, s => by
    simp only [Pat.listSubstV, Pat.substV, Pat.listStarts, Pat.starts]
    rw [Expr.starts_substV e, Pat.starts_listSubstV ps s]
end

mutual
theorem Expr.ltys_substV : ∀ (e : Expr) (s : Var → Option Val), (e.substV s).ltys = e.ltys
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, s => by
    simp only [Expr.substV, Expr.ltys]; rw [Expr.ltys_substV e₁, Expr.ltys_substV e₂]
  | .letloc _ _ e, s => by simp only [Expr.substV, Expr.ltys]; rw [Expr.ltys_substV e]
  | .letregion R τ e, s => by simp only [Expr.substV, Expr.ltys]; rw [Expr.ltys_substV e]
  | .case _ ps, s => by simp only [Expr.substV, Expr.ltys]; exact Pat.ltys_listSubstV ps s
theorem Pat.ltys_listSubstV : ∀ (ps : List Pat) (s : Var → Option Val),
    Pat.listLtys (Pat.listSubstV s ps) = Pat.listLtys ps
  | [], _ => rfl
  | .mk K bs e :: ps, s => by
    have hlen := renameBinders_length ((bs.map (·.1)) ++ e.allVars ++
      rangeVars (dropVars s (bs.map (·.1))) e.freeVars)
      (rangeVars (dropVars s (bs.map (·.1))) e.freeVars) (bs.map (·.1))
    simp only [Pat.listSubstV, Pat.substV, Pat.listLtys, Pat.ltys]
    rw [map_lty_zip (by simpa using hlen), Expr.ltys_substV e, Pat.ltys_listSubstV ps s]
end

/-! ### Binders -/

mutual
theorem Expr.ab_substV : ∀ (e : Expr) (s : Var → Option Val),
    ∀ ab ∈ (e.substV s).atomBinders, ∃ ab₀ ∈ e.atomBinders, ∃ s' : Var → Option Val,
      ValLocs s' ⊆ ValLocs s ∧ ab.1 = ab₀.1 ∧ ab.2 = ab₀.2.substV s'
  | .val _, _, ab, h => by simp [Expr.substV, Expr.atomBinders] at h
  | .app _ _ _, _, ab, h => by simp [Expr.substV, Expr.atomBinders] at h
  | .datacon _ _ _, _, ab, h => by simp [Expr.substV, Expr.atomBinders] at h
  | .letE x t e₁ e₂, s, ab, h => by
    simp only [Expr.substV, Expr.atomBinders, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨ab₀, h₀, s', hs', h₁, h₂⟩ := Expr.ab_substV e₁ s ab h
      exact ⟨ab₀, Or.inl h₀, s', hs', h₁, h₂⟩
    · obtain ⟨ab₀, h₀, s', hs', h₁, h₂⟩ := Expr.ab_substV e₂ _ ab h
      exact ⟨ab₀, Or.inr h₀, s', hs'.trans ValLocs.inner, h₁, h₂⟩
  | .letloc l le e, s, ab, h => by
    simp only [Expr.substV, Expr.atomBinders, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨(l.atom, e), Or.inl rfl, s, subset_rfl, rfl, rfl⟩
    · obtain ⟨ab₀, h₀, s', hs', h₁, h₂⟩ := Expr.ab_substV e s ab h
      exact ⟨ab₀, Or.inr h₀, s', hs', h₁, h₂⟩
  | .letregion R τ e, s, ab, h => by
    simp only [Expr.substV, Expr.atomBinders] at h ⊢; exact Expr.ab_substV e s ab h
  | .case v ps, s, ab, h => by
    simp only [Expr.substV, Expr.atomBinders] at h ⊢; exact Pat.ab_listSubstV ps s ab h
theorem Pat.ab_listSubstV : ∀ (ps : List Pat) (s : Var → Option Val),
    ∀ ab ∈ Pat.listAtomBinders (Pat.listSubstV s ps), ∃ ab₀ ∈ Pat.listAtomBinders ps,
      ∃ s' : Var → Option Val, ValLocs s' ⊆ ValLocs s ∧ ab.1 = ab₀.1 ∧ ab.2 = ab₀.2.substV s'
  | [], _, ab, h => by simp [Pat.listSubstV, Pat.listAtomBinders] at h
  | .mk K bs e :: ps, s, ab, h => by
    simp only [Pat.listSubstV, Pat.substV, Pat.listAtomBinders, Pat.atomBinders,
      List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      obtain ⟨b₀, hb₀, hb₀e⟩ := List.mem_map.1 (List.of_mem_zip hb).2
      refine ⟨(b₀.2.loc.atom, e), Or.inl (Or.inl (List.mem_map.2 ⟨b₀, hb₀, rfl⟩)), _,
        ValLocs.inner, by simp [hb₀e], rfl⟩
    · obtain ⟨ab₀, h₀, s', hs', h₁, h₂⟩ := Expr.ab_substV e _ ab h
      exact ⟨ab₀, Or.inl (Or.inr h₀), s', hs'.trans ValLocs.inner, h₁, h₂⟩
    · obtain ⟨ab₀, h₀, s', hs', h₁, h₂⟩ := Pat.ab_listSubstV ps s ab h
      exact ⟨ab₀, Or.inr h₀, s', hs', h₁, h₂⟩
end

mutual
theorem Expr.abFst_substV : ∀ (e : Expr) (s : Var → Option Val),
    (e.substV s).atomBinders.map Prod.fst = e.atomBinders.map Prod.fst
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, s => by
    simp only [Expr.substV, Expr.atomBinders, List.map_append]
    rw [Expr.abFst_substV e₁, Expr.abFst_substV e₂]
  | .letloc l _ e, s => by
    simp only [Expr.substV, Expr.atomBinders, List.map_cons]; rw [Expr.abFst_substV e s]
  | .letregion R τ e, s => by simp only [Expr.substV, Expr.atomBinders]; exact Expr.abFst_substV e s
  | .case _ ps, s => by simp only [Expr.substV, Expr.atomBinders]; exact Pat.abFst_listSubstV ps s
theorem Pat.abFst_listSubstV : ∀ (ps : List Pat) (s : Var → Option Val),
    (Pat.listAtomBinders (Pat.listSubstV s ps)).map Prod.fst = (Pat.listAtomBinders ps).map Prod.fst
  | [], _ => rfl
  | .mk K bs e :: ps, s => by
    have hlen := renameBinders_length ((bs.map (·.1)) ++ e.allVars ++
      rangeVars (dropVars s (bs.map (·.1))) e.freeVars)
      (rangeVars (dropVars s (bs.map (·.1))) e.freeVars) (bs.map (·.1))
    simp only [Pat.listSubstV, Pat.substV, Pat.listAtomBinders, Pat.atomBinders, List.map_append,
      List.map_map]
    rw [Expr.abFst_substV e, Pat.abFst_listSubstV ps s]
    have := congrArg (List.map Loc.atom) (map_loc_zip (bs := bs) (by simpa using hlen))
    simp only [List.map_map] at this
    simpa [Function.comp_def] using this
end

mutual
theorem Expr.rbody_substV : ∀ (e : Expr) (s : Var → Option Val),
    ∀ rb ∈ (e.substV s).regionBinders, ∃ rb₀ ∈ e.regionBinders, ∃ s' : Var → Option Val,
      ValLocs s' ⊆ ValLocs s ∧ rb.1 = rb₀.1 ∧ rb.2 = rb₀.2.substV s'
  | .val _, _, rb, h => by simp [Expr.substV, Expr.regionBinders] at h
  | .app _ _ _, _, rb, h => by simp [Expr.substV, Expr.regionBinders] at h
  | .datacon _ _ _, _, rb, h => by simp [Expr.substV, Expr.regionBinders] at h
  | .letE x t e₁ e₂, s, rb, h => by
    simp only [Expr.substV, Expr.regionBinders, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨rb₀, h₀, s', hs', h₁, h₂⟩ := Expr.rbody_substV e₁ s rb h
      exact ⟨rb₀, Or.inl h₀, s', hs', h₁, h₂⟩
    · obtain ⟨rb₀, h₀, s', hs', h₁, h₂⟩ := Expr.rbody_substV e₂ _ rb h
      exact ⟨rb₀, Or.inr h₀, s', hs'.trans ValLocs.inner, h₁, h₂⟩
  | .letloc l le e, s, rb, h => by
    simp only [Expr.substV, Expr.regionBinders] at h ⊢; exact Expr.rbody_substV e s rb h
  | .letregion R τ e, s, rb, h => by
    simp only [Expr.substV, Expr.regionBinders, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨(R, e), Or.inl rfl, s, subset_rfl, rfl, rfl⟩
    · obtain ⟨rb₀, h₀, s', hs', h₁, h₂⟩ := Expr.rbody_substV e s rb h
      exact ⟨rb₀, Or.inr h₀, s', hs', h₁, h₂⟩
  | .case v ps, s, rb, h => by
    simp only [Expr.substV, Expr.regionBinders] at h ⊢; exact Pat.rbody_listSubstV ps s rb h
theorem Pat.rbody_listSubstV : ∀ (ps : List Pat) (s : Var → Option Val),
    ∀ rb ∈ Pat.listRegionBinders (Pat.listSubstV s ps), ∃ rb₀ ∈ Pat.listRegionBinders ps,
      ∃ s' : Var → Option Val, ValLocs s' ⊆ ValLocs s ∧ rb.1 = rb₀.1 ∧ rb.2 = rb₀.2.substV s'
  | [], _, rb, h => by simp [Pat.listSubstV, Pat.listRegionBinders] at h
  | .mk K bs e :: ps, s, rb, h => by
    simp only [Pat.listSubstV, Pat.substV, Pat.listRegionBinders, Pat.regionBinders,
      List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨rb₀, h₀, s', hs', h₁, h₂⟩ := Expr.rbody_substV e _ rb h
      exact ⟨rb₀, Or.inl h₀, s', hs'.trans ValLocs.inner, h₁, h₂⟩
    · obtain ⟨rb₀, h₀, s', hs', h₁, h₂⟩ := Pat.rbody_listSubstV ps s rb h
      exact ⟨rb₀, Or.inr h₀, s', hs', h₁, h₂⟩
end

/-- A `letregion`'s region occurs in the term once more than in its body. -/
theorem Expr.count_regionBinder : ∀ (e : Expr) (r : Region) (b : Expr), (r, b) ∈ e.regionBinders →
    b.regions.count r + 1 ≤ e.regions.count r := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ r b, (r, b) ∈ p.regionBinders →
      b.regions.count r + 1 ≤ (locRegions p.locs).count r + p.bareRegions.count r)
    (motive_3 := fun ps => ∀ r b, (r, b) ∈ Pat.listRegionBinders ps →
      b.regions.count r + 1 ≤ (locRegions (Pat.listLocs ps)).count r +
        (Pat.listBareRegions ps).count r) with
  | val v => intro r b h; simp [Expr.regionBinders] at h
  | app f ls vs => intro r b h; simp [Expr.regionBinders] at h
  | datacon K l vs => intro r b h; simp [Expr.regionBinders] at h
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro r b h
    simp only [Expr.regionBinders, List.mem_append] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih₁ ih₂ ⊢
    rcases h with h | h
    · have := ih₁ r b h; split_ifs <;> omega
    · have := ih₂ r b h; split_ifs <;> omega
  | letloc l le e ih =>
    intro r b h
    simp only [Expr.regionBinders] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih ⊢
    have := ih r b h; split_ifs <;> omega
  | letregion R τ e ih =>
    intro r b h
    simp only [Expr.regionBinders, List.mem_cons, Prod.mk.injEq] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.count_append, List.count_cons] at ih ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · simp only [Expr.regions, List.count_append, beq_self_eq_true, if_true]; omega
    · have := ih r b h; split_ifs <;> omega
  | case v ps ih =>
    intro r b h
    simp only [Expr.regionBinders] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append,
      List.count_append] at ih ⊢
    have := ih r b h; omega
  | mk K bs e ih =>
    rename_i r b h
    simp only [Pat.regionBinders] at h
    simp only [Pat.locs, Pat.bareRegions, locRegions, List.map_append, List.count_append] at ih ⊢
    simp only [Expr.regions, locRegions, List.count_append] at ih ⊢
    have := ih r b h; omega
  | nil => rename_i r b h; simp [Pat.listRegionBinders] at h
  | cons p ps ihp ihps =>
    rename_i r b h
    simp only [Pat.listRegionBinders, List.mem_append] at h
    simp only [Pat.listLocs, Pat.listBareRegions, locRegions, List.map_append,
      List.count_append] at ihp ihps ⊢
    rcases h with h | h
    · have := ihp r b h; omega
    · have := ihps r b h; omega

/-! ### D-Let-Val: the reduct's binder discipline -/

theorem ValLocs.vecSubst1 {x : Var} {v : Val} : ValLocs (vecSubst [x] [v]) ⊆ {l | l ∈ v.locs} := by
  rintro l ⟨y, w, h, hl⟩
  simp only [vecSubst, List.zip_cons_cons, List.zip_nil_right, List.find?_cons,
    List.find?_nil] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq] at h; subst h; exact hl
  · simp at h

theorem Expr.regions_count (e : Expr) (r : Region) :
    e.regions.count r = (e.locs.map (·.pos.region)).count r + e.bareRegions.count r := by
  simp [Expr.regions, locRegions, List.count_append]

theorem Expr.atoms_count (e : Expr) (a : Atom) : e.atoms.count a = (e.locs.map (·.atom)).count a := rfl

/-- The reduct of D-Let-Val keeps global binder uniqueness and scope
discipline (lem:preservation-lv, item rp:singly). -/
theorem SinglyBound.letVal {x : Var} {t : LTy} {v : Val} {e₂ : Expr} {FD : List FunDecl}
    {L : Atom} {R : Region} (h : SinglyBound (.letE x t (.val v) e₂) FD L R) :
    SinglyBound (e₂.subst1 x v) FD L R := by
  obtain ⟨hna, hnr, hsa, hsr, hdecl⟩ := h
  have hVL : ValLocs (vecSubst [x] [v]) ⊆ {l | l ∈ v.locs} := ValLocs.vecSubst1
  have hlocs : ∀ l ∈ (e₂.subst1 x v).locs, l ∈ (Expr.letE x t (.val v) e₂).locs := by
    intro l hl
    simp only [Expr.locs]
    rcases Expr.locs_substV_sub e₂ _ l hl with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hVL h))
  have hbare : (e₂.subst1 x v).bareRegions = (Expr.letE x t (.val v) e₂).bareRegions := by
    rw [Expr.subst1, Expr.bareRegions_substV]; simp [Expr.bareRegions]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Expr.subst1, Expr.abFst_substV]; simpa [Expr.atomBinders] using hna
  · rw [Expr.subst1, Expr.rb_substV]; simpa [Expr.regionBinders] using hnr
  · intro ab hab
    obtain ⟨ab₀, h₀, s', hs', h₁, h₂⟩ := Expr.ab_substV e₂ _ ab hab
    have hlet := hsa ab₀ (by simp [Expr.atomBinders, h₀])
    have hle := Expr.count_atomBinder e₂ ab₀.1 ab₀.2 h₀
    have hv : ∀ l ∈ v.locs, l.atom ≠ ab₀.1 := by
      intro l hl he
      have : 0 < (locAtoms v.locs).count ab₀.1 :=
        List.count_pos_iff.2 (List.mem_map.2 ⟨l, hl, he⟩)
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
        List.count_append, Val.locs] at hlet this
      simp only [Expr.atoms, locAtoms] at hle
      split_ifs at hlet <;> omega
    rw [h₁, h₂, Expr.atoms_count, Expr.atoms_count, Expr.subst1,
      Expr.count_substV _ _ e₂ _ (fun l hl => hv l (hVL hl)),
      Expr.count_substV _ _ ab₀.2 _ (fun l hl => hv l (hVL (hs' hl)))]
    have hvz : (locAtoms v.locs).count ab₀.1 = 0 :=
      List.count_eq_zero.2 fun hm => by
        obtain ⟨l, hl, he⟩ := List.mem_map.1 hm; exact hv l hl he
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
      List.count_append] at hlet hvz hle ⊢
    simp only [show (fun x : Loc => x.atom) = Loc.atom from rfl] at *
    split_ifs at hlet <;> omega
  · intro rb hrb
    obtain ⟨rb₀, h₀, s', hs', h₁, h₂⟩ := Expr.rbody_substV e₂ _ rb hrb
    have hlet := hsr rb₀ (by simp [Expr.regionBinders, h₀])
    have hle := Expr.count_regionBinder e₂ rb₀.1 rb₀.2 h₀
    have hv : ∀ l ∈ v.locs, l.pos.region ≠ rb₀.1 := by
      intro l hl he
      have : 0 < (v.locs.map (·.pos.region)).count rb₀.1 :=
        List.count_pos_iff.2 (List.mem_map.2 ⟨l, hl, he⟩)
      rw [Expr.regions_count, Expr.regions_count] at *
      simp only [Expr.locs, Expr.bareRegions, List.map_cons, List.map_append, List.count_cons,
        List.count_append, Val.locs, List.nil_append] at hlet this
      split_ifs at hlet <;> omega
    rw [h₁, h₂, Expr.regions_count, Expr.regions_count, Expr.subst1,
      Expr.count_substV _ _ e₂ _ (fun l hl => hv l (hVL hl)),
      Expr.count_substV _ _ rb₀.2 _ (fun l hl => hv l (hVL (hs' hl))),
      Expr.bareRegions_substV, Expr.bareRegions_substV]
    have hvz : (v.locs.map (·.pos.region)).count rb₀.1 = 0 :=
      List.count_eq_zero.2 fun hm => by
        obtain ⟨l, hl, he⟩ := List.mem_map.1 hm; exact hv l hl he
    rw [Expr.regions_count, Expr.regions_count] at hle hlet
    simp only [Expr.locs, Expr.bareRegions, List.map_cons, List.map_append, List.count_cons,
      List.count_append, List.nil_append] at hlet hvz hle ⊢
    split_ifs at hlet <;> omega
  · intro i hi
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hdecl i hi
    refine ⟨fun a ha => ⟨fun hm => (h₁ a ha).1 ?_, (h₁ a ha).2⟩,
      fun r hr => ⟨fun hm => (h₂ r hr).1 ?_, (h₂ r hr).2⟩, h₃, h₄⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
      exact List.mem_map.2 ⟨l, hlocs l hl, rfl⟩
    · simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at hm ⊢
      rcases hm with ⟨l, hl, rfl⟩ | hm
      · exact Or.inl ⟨l, hlocs l hl, rfl⟩
      · exact Or.inr (hbare ▸ hm)

end SoCal
