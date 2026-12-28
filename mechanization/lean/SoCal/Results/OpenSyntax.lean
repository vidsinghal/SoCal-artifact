/-
Syntactic facts about binder opening (`Expr.openAtoms`, `Expr.openAtom`,
`Expr.openRegion`): an opened term has the shape of the term. Erasing every
location (and, for region opening, every bare region) from the opened term and
from the term gives the same result, so every quantity that a structural map
over locations leaves alone is the same on both.
-/
import SoCal.Open

namespace SoCal

section Erase
variable (l₀ : Loc)

theorem Val.mapLocs_const_comp (f : Loc → Loc) (v : Val) :
    (v.mapLocs f).mapLocs (fun _ => l₀) = v.mapLocs (fun _ => l₀) := by
  cases v <;> rfl

theorem LocExpr.mapLocs_const_comp (f : Loc → Loc) (g : Region → Region) (le : LocExpr) :
    (le.mapLocs f id).mapLocs (fun _ => l₀) g = le.mapLocs (fun _ => l₀) g := by
  cases le <;> rfl

theorem LocExpr.mapLocs_const_comp' (f : Loc → Loc) (g : Region → Region) (R₀ : Region) (le : LocExpr) :
    (le.mapLocs f g).mapLocs (fun _ => l₀) (fun _ => R₀) = le.mapLocs (fun _ => l₀) (fun _ => R₀) := by
  cases le <;> rfl

mutual
/-- Erasing the locations of an opened term erases those of the term. -/
theorem Expr.erase_openAtoms (g : Region → Region) : ∀ (e : Expr) (ps : List (Atom × Atom)),
    (e.openAtoms ps).mapLocs (fun _ => l₀) g = e.mapLocs (fun _ => l₀) g
  | .val v, ps => by simp [Expr.openAtoms, Expr.mapLocs, Val.mapLocs_const_comp]
  | .app _ ls vs, ps => by
    simp [Expr.openAtoms, Expr.mapLocs, Val.mapLocs_const_comp, Function.comp_def]
  | .datacon _ l vs, ps => by
    simp [Expr.openAtoms, Expr.mapLocs, Val.mapLocs_const_comp, Function.comp_def]
  | .letE x t e₁ e₂, ps => by
    simp only [Expr.openAtoms, Expr.mapLocs]
    rw [Expr.erase_openAtoms g e₁ ps, Expr.erase_openAtoms g e₂ ps]; rfl
  | .letloc l le e, ps => by
    simp only [Expr.openAtoms, Expr.mapLocs]
    rw [Expr.erase_openAtoms g e _, LocExpr.mapLocs_const_comp]
  | .letregion R τ e, ps => by
    simp only [Expr.openAtoms, Expr.mapLocs]; rw [Expr.erase_openAtoms g e ps]
  | .case v pats, ps => by
    simp only [Expr.openAtoms, Expr.mapLocs]
    rw [Pat.erase_listOpenAtoms g pats ps, Val.mapLocs_const_comp]
theorem Pat.erase_listOpenAtoms (g : Region → Region) : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    Pat.listMapLocs (fun _ => l₀) g (Pat.listOpenAtoms ps pats) = Pat.listMapLocs (fun _ => l₀) g pats
  | [], _ => rfl
  | .mk K bs e :: pats, ps => by
    simp only [Pat.listOpenAtoms, Pat.openAtoms, Pat.listMapLocs, Pat.mapLocs]
    rw [Expr.erase_openAtoms g e _, Pat.erase_listOpenAtoms g pats ps]
end

mutual
/-- Erasing the locations and bare regions of a region-opened term erases those
of the term. -/
theorem Expr.erase_openRegion (R Rf R₀ : Region) : ∀ e : Expr,
    (e.openRegion R Rf).mapLocs (fun _ => l₀) (fun _ => R₀) = e.mapLocs (fun _ => l₀) (fun _ => R₀)
  | .val v => by simp [Expr.openRegion, Expr.mapLocs, Val.mapLocs_const_comp]
  | .app _ ls vs => by
    simp [Expr.openRegion, Expr.mapLocs, Val.mapLocs_const_comp, Function.comp_def]
  | .datacon _ l vs => by
    simp [Expr.openRegion, Expr.mapLocs, Val.mapLocs_const_comp, Function.comp_def]
  | .letE x t e₁ e₂ => by
    simp only [Expr.openRegion, Expr.mapLocs]
    rw [Expr.erase_openRegion R Rf R₀ e₁, Expr.erase_openRegion R Rf R₀ e₂]; rfl
  | .letloc l le e => by
    simp only [Expr.openRegion, Expr.mapLocs]
    rw [Expr.erase_openRegion R Rf R₀ e, LocExpr.mapLocs_const_comp']
  | .letregion R' τ e => by
    simp only [Expr.openRegion, Expr.mapLocs]
    split_ifs
    · rfl
    · rw [Expr.erase_openRegion R Rf R₀ e]
  | .case v pats => by
    simp only [Expr.openRegion, Expr.mapLocs]
    rw [Pat.erase_listOpenRegion R Rf R₀ pats, Val.mapLocs_const_comp]
theorem Pat.erase_listOpenRegion (R Rf R₀ : Region) : ∀ pats : List Pat,
    Pat.listMapLocs (fun _ => l₀) (fun _ => R₀) (Pat.listOpenRegion R Rf pats) =
      Pat.listMapLocs (fun _ => l₀) (fun _ => R₀) pats
  | [] => rfl
  | .mk K bs e :: pats => by
    simp only [Pat.listOpenRegion, Pat.openRegion, Pat.listMapLocs, Pat.mapLocs]
    rw [Expr.erase_openRegion R Rf R₀ e, Pat.erase_listOpenRegion R Rf R₀ pats]
    simp [LTy.mapLoc, Function.comp_def]
end

end Erase

/-- A quantity every structural map over locations and bare regions leaves alone
is the same on a term and on its simultaneous atom opening. -/
theorem Expr.openAtoms_shape {α : Type} (F : Expr → α)
    (hF : ∀ (f : Loc → Loc) (e : Expr), F (e.mapLocs f id) = F e)
    (e : Expr) (ps : List (Atom × Atom)) : F (e.openAtoms ps) = F e := by
  rw [← hF (fun _ => ⟨⟨0⟩, ⟨⟨0⟩, []⟩⟩) (e.openAtoms ps), Expr.erase_openAtoms, hF]

theorem Expr.openAtom_shape {α : Type} (F : Expr → α)
    (hF : ∀ (f : Loc → Loc) (e : Expr), F (e.mapLocs f id) = F e)
    (e : Expr) (L Lf : Atom) : F (e.openAtom L Lf) = F e :=
  Expr.openAtoms_shape F hF e _

/-- The same for region opening. -/
theorem Expr.openRegion_shape {α : Type} (F : Expr → α)
    (hF : ∀ (f : Loc → Loc) (g : Region → Region) (e : Expr), F (e.mapLocs f g) = F e)
    (e : Expr) (R Rf : Region) : F (e.openRegion R Rf) = F e := by
  rw [← hF (fun _ => ⟨⟨0⟩, ⟨⟨0⟩, []⟩⟩) (fun _ => ⟨0⟩) (e.openRegion R Rf), Expr.erase_openRegion, hF]

/-! ### The locations and bare regions of an opened term -/

theorem Atom.renameVec_eq_or (ps : List (Atom × Atom)) (a : Atom) :
    Atom.renameVec ps a = a ∨ ∃ p ∈ ps, p.1 = a ∧ Atom.renameVec ps a = p.2 := by
  unfold Atom.renameVec
  cases h : ps.find? (·.1 = a) with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩

theorem Val.mem_locs_mapLocs {f : Loc → Loc} {v : Val} {l' : Loc} (h : l' ∈ (v.mapLocs f).locs) :
    ∃ l ∈ v.locs, l' = f l := by
  cases v with
  | var x => simp [Val.mapLocs, Val.locs] at h
  | locval l => exact ⟨l, by simp [Val.locs], by simpa [Val.mapLocs, Val.locs] using h⟩

theorem Val.mem_locs_map {f : Loc → Loc} {vs : List Val} {l' : Loc}
    (h : l' ∈ (vs.map (Val.mapLocs f)).flatMap Val.locs) : ∃ l ∈ vs.flatMap Val.locs, l' = f l := by
  obtain ⟨v', hv', hl'⟩ := List.mem_flatMap.1 h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
  obtain ⟨l, hl, rfl⟩ := Val.mem_locs_mapLocs hl'
  exact ⟨l, List.mem_flatMap.2 ⟨v, hv, hl⟩, rfl⟩

theorem LocExpr.mem_locs_mapLocs {f : Loc → Loc} {g : Region → Region} {le : LocExpr} {l' : Loc}
    (h : l' ∈ (le.mapLocs f g).locs) : ∃ l ∈ le.locs, l' = f l := by
  cases le <;> simp [LocExpr.mapLocs, LocExpr.locs, LTy.mapLoc] at h ⊢ <;> exact h

/-- `l'` stands in an atom-opened term where `l` stood: the same position, and
the same atom or the replacement of `l`'s atom. -/
def OpenedAtom (ps : List (Atom × Atom)) (l' l : Loc) : Prop :=
  l'.pos = l.pos ∧ (l'.atom = l.atom ∨ ∃ p ∈ ps, p.1 = l.atom ∧ l'.atom = p.2)

theorem OpenedAtom.refl (ps : List (Atom × Atom)) (l : Loc) : OpenedAtom ps l l := ⟨rfl, Or.inl rfl⟩

theorem OpenedAtom.base (ps : List (Atom × Atom)) (l : Loc) :
    OpenedAtom ps (l.mapAtom (Atom.renameVec ps)) l := by
  refine ⟨rfl, ?_⟩
  rcases Atom.renameVec_eq_or ps l.atom with h | ⟨p, hp, h₁, h₂⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, h₁, h₂⟩

theorem OpenedAtom.mono {ps ps' : List (Atom × Atom)} {l' l : Loc} (h : ∀ p ∈ ps', p ∈ ps)
    (ho : OpenedAtom ps' l' l) : OpenedAtom ps l' l :=
  ⟨ho.1, ho.2.imp id fun ⟨p, hp, h'⟩ => ⟨p, h p hp, h'⟩⟩

mutual
/-- Every location of an atom-opened term stands where a location of the term
stood. -/
theorem Expr.locs_openAtoms : ∀ (e : Expr) (ps : List (Atom × Atom)),
    ∀ l' ∈ (e.openAtoms ps).locs, ∃ l ∈ e.locs, OpenedAtom ps l' l
  | .val v, ps, l', h => by
    obtain ⟨l, hl, rfl⟩ := Val.mem_locs_mapLocs h; exact ⟨l, hl, .base ps l⟩
  | .app _ ls vs, ps, l', h => by
    simp only [Expr.openAtoms, Expr.locs, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h; exact ⟨l, Or.inl hl, .base ps l⟩
    · obtain ⟨l, hl, rfl⟩ := Val.mem_locs_map h; exact ⟨l, Or.inr hl, .base ps l⟩
  | .datacon _ l₀ vs, ps, l', h => by
    simp only [Expr.openAtoms, Expr.locs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨l₀, Or.inl rfl, .base ps l₀⟩
    · obtain ⟨l, hl, rfl⟩ := Val.mem_locs_map h; exact ⟨l, Or.inr hl, .base ps l⟩
  | .letE x t e₁ e₂, ps, l', h => by
    simp only [Expr.openAtoms, Expr.locs, List.mem_cons, List.mem_append, LTy.mapLoc] at h ⊢
    rcases h with rfl | h | h
    · exact ⟨t.loc, Or.inl rfl, .base ps _⟩
    · obtain ⟨l, hl, ho⟩ := Expr.locs_openAtoms e₁ ps l' h; exact ⟨l, Or.inr (Or.inl hl), ho⟩
    · obtain ⟨l, hl, ho⟩ := Expr.locs_openAtoms e₂ ps l' h; exact ⟨l, Or.inr (Or.inr hl), ho⟩
  | .letloc l₀ le e, ps, l', h => by
    simp only [Expr.openAtoms, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · exact ⟨l', Or.inl rfl, .refl ps _⟩
    · obtain ⟨l, hl, rfl⟩ := LocExpr.mem_locs_mapLocs h; exact ⟨l, Or.inr (Or.inl hl), .base ps l⟩
    · obtain ⟨l, hl, ho⟩ := Expr.locs_openAtoms e _ l' h
      exact ⟨l, Or.inr (Or.inr hl), ho.mono fun p hp => (List.mem_filter.1 hp).1⟩
  | .letregion R τ e, ps, l', h => by
    simp only [Expr.openAtoms, Expr.locs] at h ⊢; exact Expr.locs_openAtoms e ps l' h
  | .case v pats, ps, l', h => by
    simp only [Expr.openAtoms, Expr.locs, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨l, hl, rfl⟩ := Val.mem_locs_mapLocs h; exact ⟨l, Or.inl hl, .base ps l⟩
    · obtain ⟨l, hl, ho⟩ := Pat.listLocs_openAtoms pats ps l' h; exact ⟨l, Or.inr hl, ho⟩
theorem Pat.listLocs_openAtoms : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    ∀ l' ∈ Pat.listLocs (Pat.listOpenAtoms ps pats), ∃ l ∈ Pat.listLocs pats, OpenedAtom ps l' l
  | [], _, _, h => by simp [Pat.listOpenAtoms, Pat.listLocs] at h
  | .mk K bs e :: pats, ps, l', h => by
    simp only [Pat.listOpenAtoms, Pat.openAtoms, Pat.listLocs, Pat.locs, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact ⟨l', Or.inl (Or.inl h), .refl ps _⟩
    · obtain ⟨l, hl, ho⟩ := Expr.locs_openAtoms e _ l' h
      exact ⟨l, Or.inl (Or.inr hl), ho.mono fun p hp => (List.mem_filter.1 hp).1⟩
    · obtain ⟨l, hl, ho⟩ := Pat.listLocs_openAtoms pats ps l' h; exact ⟨l, Or.inr hl, ho⟩
end

mutual
/-- Atom opening touches no bare region. -/
theorem Expr.bare_openAtoms : ∀ (e : Expr) (ps : List (Atom × Atom)),
    (e.openAtoms ps).bareRegions = e.bareRegions
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, ps => by
    simp only [Expr.openAtoms, Expr.bareRegions]
    rw [Expr.bare_openAtoms e₁, Expr.bare_openAtoms e₂]
  | .letloc l le e, ps => by
    simp only [Expr.openAtoms, Expr.bareRegions]
    rw [Expr.bare_openAtoms e]
    cases le <;> rfl
  | .letregion R τ e, ps => by simp only [Expr.openAtoms, Expr.bareRegions]; rw [Expr.bare_openAtoms e]
  | .case _ pats, ps => by simp only [Expr.openAtoms, Expr.bareRegions]; exact Pat.listBare_openAtoms pats ps
theorem Pat.listBare_openAtoms : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    Pat.listBareRegions (Pat.listOpenAtoms ps pats) = Pat.listBareRegions pats
  | [], _ => rfl
  | .mk K bs e :: pats, ps => by
    simp only [Pat.listOpenAtoms, Pat.openAtoms, Pat.listBareRegions, Pat.bareRegions]
    rw [Expr.bare_openAtoms e, Pat.listBare_openAtoms pats ps]
end

/-- An atom of an atom-opened term is an atom of the term or a replacement. -/
theorem Expr.atoms_openAtoms {e : Expr} {ps : List (Atom × Atom)} {a : Atom}
    (h : a ∈ (e.openAtoms ps).atoms) : a ∈ e.atoms ∨ a ∈ ps.map Prod.snd := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
  obtain ⟨l, hl, -, ho | ⟨p, hp, -, ho⟩⟩ := Expr.locs_openAtoms e ps l' hl'
  · exact Or.inl (ho ▸ List.mem_map_of_mem (f := fun l : Loc => l.atom) hl)
  · exact Or.inr (ho ▸ List.mem_map_of_mem (f := Prod.snd) hp)

/-- Atom opening keeps the regions of a term. -/
theorem Expr.regions_openAtoms {e : Expr} {ps : List (Atom × Atom)} {R : Region}
    (h : R ∈ (e.openAtoms ps).regions) : R ∈ e.regions := by
  simp only [Expr.regions, locRegions, List.mem_append, List.mem_map, Expr.bare_openAtoms] at h ⊢
  rcases h with ⟨l', hl', rfl⟩ | h
  · obtain ⟨l, hl, hp, -⟩ := Expr.locs_openAtoms e ps l' hl'
    exact Or.inl ⟨l, hl, by rw [hp]⟩
  · exact Or.inr h

/-- `l'` stands in a region-opened term where `l` stood: the same atom and
path, and the same region or `R_f` for `R`. -/
def OpenedRegion (R Rf : Region) (l' l : Loc) : Prop :=
  l'.atom = l.atom ∧ l'.pos.path = l.pos.path ∧
    (l'.pos.region = l.pos.region ∨ (l.pos.region = R ∧ l'.pos.region = Rf))

theorem OpenedRegion.refl (R Rf : Region) (l : Loc) : OpenedRegion R Rf l l := ⟨rfl, rfl, Or.inl rfl⟩

theorem OpenedRegion.base (R Rf : Region) (l : Loc) : OpenedRegion R Rf (RegRen.loc R Rf l) l := by
  refine ⟨rfl, rfl, ?_⟩
  by_cases h : l.pos.region = R
  · exact Or.inr ⟨h, by simp [RegRen.loc, RegRen.pos, Region.rename, h]⟩
  · exact Or.inl (by simp [RegRen.loc, RegRen.pos, Region.rename, h])

mutual
/-- Every location of a region-opened term stands where a location of the term
stood. -/
theorem Expr.locs_openRegion (R Rf : Region) : ∀ e : Expr,
    ∀ l' ∈ (e.openRegion R Rf).locs, ∃ l ∈ e.locs, OpenedRegion R Rf l' l
  | .val v, l', h => by
    obtain ⟨l, hl, rfl⟩ := Val.mem_locs_mapLocs h; exact ⟨l, hl, .base R Rf l⟩
  | .app _ ls vs, l', h => by
    simp only [Expr.openRegion, Expr.locs, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h; exact ⟨l, Or.inl hl, .base R Rf l⟩
    · obtain ⟨l, hl, rfl⟩ := Val.mem_locs_map h; exact ⟨l, Or.inr hl, .base R Rf l⟩
  | .datacon _ l₀ vs, l', h => by
    simp only [Expr.openRegion, Expr.locs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨l₀, Or.inl rfl, .base R Rf l₀⟩
    · obtain ⟨l, hl, rfl⟩ := Val.mem_locs_map h; exact ⟨l, Or.inr hl, .base R Rf l⟩
  | .letE x t e₁ e₂, l', h => by
    simp only [Expr.openRegion, Expr.locs, List.mem_cons, List.mem_append, LTy.mapLoc] at h ⊢
    rcases h with rfl | h | h
    · exact ⟨t.loc, Or.inl rfl, .base R Rf _⟩
    · obtain ⟨l, hl, ho⟩ := Expr.locs_openRegion R Rf e₁ l' h; exact ⟨l, Or.inr (Or.inl hl), ho⟩
    · obtain ⟨l, hl, ho⟩ := Expr.locs_openRegion R Rf e₂ l' h; exact ⟨l, Or.inr (Or.inr hl), ho⟩
  | .letloc l₀ le e, l', h => by
    simp only [Expr.openRegion, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · exact ⟨l₀, Or.inl rfl, .base R Rf l₀⟩
    · obtain ⟨l, hl, rfl⟩ := LocExpr.mem_locs_mapLocs h; exact ⟨l, Or.inr (Or.inl hl), .base R Rf l⟩
    · obtain ⟨l, hl, ho⟩ := Expr.locs_openRegion R Rf e l' h; exact ⟨l, Or.inr (Or.inr hl), ho⟩
  | .letregion R' τ e, l', h => by
    simp only [Expr.openRegion, Expr.locs] at h ⊢
    split_ifs at h
    · exact ⟨l', h, .refl R Rf l'⟩
    · exact Expr.locs_openRegion R Rf e l' h
  | .case v pats, l', h => by
    simp only [Expr.openRegion, Expr.locs, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨l, hl, rfl⟩ := Val.mem_locs_mapLocs h; exact ⟨l, Or.inl hl, .base R Rf l⟩
    · obtain ⟨l, hl, ho⟩ := Pat.listLocs_openRegion R Rf pats l' h; exact ⟨l, Or.inr hl, ho⟩
theorem Pat.listLocs_openRegion (R Rf : Region) : ∀ pats : List Pat,
    ∀ l' ∈ Pat.listLocs (Pat.listOpenRegion R Rf pats), ∃ l ∈ Pat.listLocs pats, OpenedRegion R Rf l' l
  | [], _, h => by simp [Pat.listOpenRegion, Pat.listLocs] at h
  | .mk K bs e :: pats, l', h => by
    simp only [Pat.listOpenRegion, Pat.openRegion, Pat.listLocs, Pat.locs, List.mem_append, List.map_map,
      List.mem_map, Function.comp, LTy.mapLoc] at h ⊢
    rcases h with (⟨b, hb, rfl⟩ | h) | h
    · exact ⟨b.2.loc, Or.inl (Or.inl ⟨b, hb, rfl⟩), .base R Rf _⟩
    · obtain ⟨l, hl, ho⟩ := Expr.locs_openRegion R Rf e l' h
      exact ⟨l, Or.inl (Or.inr hl), ho⟩
    · obtain ⟨l, hl, ho⟩ := Pat.listLocs_openRegion R Rf pats l' h; exact ⟨l, Or.inr hl, ho⟩
end

mutual
/-- A bare region of a region-opened term is one of the term's or `R_f`. -/
theorem Expr.bare_openRegion (R Rf : Region) : ∀ e : Expr,
    ∀ R' ∈ (e.openRegion R Rf).bareRegions, R' ∈ e.bareRegions ∨ R' = Rf
  | .val _, _, h => by simp [Expr.openRegion, Expr.bareRegions] at h
  | .app _ _ _, _, h => by simp [Expr.openRegion, Expr.bareRegions] at h
  | .datacon _ _ _, _, h => by simp [Expr.openRegion, Expr.bareRegions] at h
  | .letE x t e₁ e₂, R', h => by
    simp only [Expr.openRegion, Expr.bareRegions, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (Expr.bare_openRegion R Rf e₁ R' h).imp Or.inl id
    · exact (Expr.bare_openRegion R Rf e₂ R' h).imp Or.inr id
  | .letloc l le e, R', h => by
    simp only [Expr.openRegion, Expr.bareRegions, List.mem_append] at h ⊢
    rcases h with h | h
    · cases le with
      | start R₀ τ =>
        simp only [LocExpr.mapLocs, LocExpr.bareRegions, List.mem_singleton] at h ⊢
        subst h
        by_cases hR : R₀ = R
        · exact Or.inr (by simp [Region.rename, hR])
        · exact Or.inl (Or.inl (by simp [Region.rename, hR]))
      | advTags _ _ => simp [LocExpr.mapLocs, LocExpr.bareRegions] at h
      | after _ => simp [LocExpr.mapLocs, LocExpr.bareRegions] at h
      | advField _ _ _ _ => simp [LocExpr.mapLocs, LocExpr.bareRegions] at h
    · exact (Expr.bare_openRegion R Rf e R' h).imp Or.inr id
  | .letregion R₀ τ e, R', h => by
    simp only [Expr.openRegion, Expr.bareRegions, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inl (Or.inl rfl)
    · split_ifs at h
      · exact Or.inl (Or.inr h)
      · exact (Expr.bare_openRegion R Rf e R' h).imp Or.inr id
  | .case _ pats, R', h => by
    simp only [Expr.openRegion, Expr.bareRegions] at h ⊢
    exact Pat.listBare_openRegion R Rf pats R' h
theorem Pat.listBare_openRegion (R Rf : Region) : ∀ pats : List Pat,
    ∀ R' ∈ Pat.listBareRegions (Pat.listOpenRegion R Rf pats), R' ∈ Pat.listBareRegions pats ∨ R' = Rf
  | [], _, h => by simp [Pat.listOpenRegion, Pat.listBareRegions] at h
  | .mk K bs e :: pats, R', h => by
    simp only [Pat.listOpenRegion, Pat.openRegion, Pat.listBareRegions, Pat.bareRegions, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (Expr.bare_openRegion R Rf e R' h).imp Or.inl id
    · exact (Pat.listBare_openRegion R Rf pats R' h).imp Or.inr id
end

/-- Region opening keeps the atoms of a term. -/
theorem Expr.atoms_openRegion {e : Expr} {R Rf : Region} {a : Atom}
    (h : a ∈ (e.openRegion R Rf).atoms) : a ∈ e.atoms := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
  obtain ⟨l, hl, ha, -⟩ := Expr.locs_openRegion R Rf e l' hl'
  exact ha ▸ List.mem_map_of_mem (f := fun l : Loc => l.atom) hl

/-- A region of a region-opened term is a region of the term or `R_f`. -/
theorem Expr.regions_openRegion {e : Expr} {R Rf : Region} {R' : Region}
    (h : R' ∈ (e.openRegion R Rf).regions) : R' ∈ e.regions ∨ R' = Rf := by
  simp only [Expr.regions, locRegions, List.mem_append, List.mem_map] at h ⊢
  rcases h with ⟨l', hl', rfl⟩ | h
  · obtain ⟨l, hl, -, -, ho | ⟨-, ho⟩⟩ := Expr.locs_openRegion R Rf e l' hl'
    · exact Or.inl (Or.inl ⟨l, hl, ho.symm⟩)
    · exact Or.inr ho
  · exact (Expr.bare_openRegion R Rf e R' h).imp Or.inr id

end SoCal
