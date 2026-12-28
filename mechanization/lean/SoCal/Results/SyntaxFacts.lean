/-
Facts about the syntax functions: binders occur in the term they bind in.
-/
import SoCal.Results.Progress

namespace SoCal

mutual
theorem Expr.atomBinders_sub : ∀ (e : Expr) (a : Atom) (b : Expr), (a, b) ∈ e.atomBinders →
    a ∈ e.locs.map (·.atom)
  | .val _, _, _, h => by simp [Expr.atomBinders] at h
  | .app .., _, _, h => by simp [Expr.atomBinders] at h
  | .datacon .., _, _, h => by simp [Expr.atomBinders] at h
  | .letE _ _ e₁ e₂, a, b, h => by
    simp only [Expr.atomBinders, List.mem_append] at h
    simp only [Expr.locs, List.map_cons, List.map_append, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inr (Or.inl (Expr.atomBinders_sub e₁ a b h))
    · exact Or.inr (Or.inr (Expr.atomBinders_sub e₂ a b h))
  | .letloc l le e, a, b, h => by
    simp only [Expr.atomBinders, List.mem_cons, Prod.mk.injEq] at h
    simp only [Expr.locs, List.map_cons, List.map_append, List.mem_cons, List.mem_append]
    rcases h with ⟨rfl, -⟩ | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Expr.atomBinders_sub e a b h))
  | .letregion _ _ e, a, b, h => by
    simp only [Expr.atomBinders] at h
    simp only [Expr.locs]
    exact Expr.atomBinders_sub e a b h
  | .case v ps, a, b, h => by
    simp only [Expr.atomBinders] at h
    simp only [Expr.locs, List.map_append, List.mem_append]
    exact Or.inr (Pat.listAtomBinders_sub ps a b h)
theorem Pat.listAtomBinders_sub : ∀ (ps : List Pat) (a : Atom) (b : Expr),
    (a, b) ∈ Pat.listAtomBinders ps → a ∈ (Pat.listLocs ps).map (·.atom)
  | [], _, _, h => by simp [Pat.listAtomBinders] at h
  | .mk K bs e :: ps, a, b, h => by
    simp only [Pat.listAtomBinders, Pat.atomBinders, List.mem_append, List.mem_map] at h
    simp only [Pat.listLocs, Pat.locs, List.map_append, List.mem_append, List.map_map,
      List.mem_map, Function.comp]
    rcases h with (⟨x, hx, hxe⟩ | h) | h
    · simp only [Prod.mk.injEq] at hxe
      exact Or.inl (Or.inl ⟨x, hx, hxe.1⟩)
    · have := Expr.atomBinders_sub e a b h
      simp only [List.mem_map] at this
      exact Or.inl (Or.inr this)
    · have := Pat.listAtomBinders_sub ps a b h
      simp only [List.mem_map] at this
      exact Or.inr this
end

theorem Expr.atomBinders_mem_atoms {e : Expr} {a : Atom} (h : a ∈ e.boundAtoms) :
    a ∈ e.atoms := by
  simp only [Expr.boundAtoms, List.mem_map] at h
  obtain ⟨⟨a', b⟩, hab, rfl⟩ := h
  exact Expr.atomBinders_sub e a' b hab

mutual
theorem Expr.regionBinders_sub : ∀ (e : Expr) (R : Region) (b : Expr), (R, b) ∈ e.regionBinders →
    R ∈ e.bareRegions
  | .val _, _, _, h => by simp [Expr.regionBinders] at h
  | .app .., _, _, h => by simp [Expr.regionBinders] at h
  | .datacon .., _, _, h => by simp [Expr.regionBinders] at h
  | .letE _ _ e₁ e₂, R, b, h => by
    simp only [Expr.regionBinders, List.mem_append] at h
    simp only [Expr.bareRegions, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Expr.regionBinders_sub e₁ R b h)
    · exact Or.inr (Expr.regionBinders_sub e₂ R b h)
  | .letloc l le e, R, b, h => by
    simp only [Expr.regionBinders] at h
    simp only [Expr.bareRegions, List.mem_append]
    exact Or.inr (Expr.regionBinders_sub e R b h)
  | .letregion R' τ e, R, b, h => by
    simp only [Expr.regionBinders, List.mem_cons, Prod.mk.injEq] at h
    simp only [Expr.bareRegions, List.mem_cons]
    rcases h with ⟨rfl, -⟩ | h
    · exact Or.inl rfl
    · exact Or.inr (Expr.regionBinders_sub e R b h)
  | .case v ps, R, b, h => by
    simp only [Expr.regionBinders] at h
    simp only [Expr.bareRegions]
    exact Pat.listRegionBinders_sub ps R b h
theorem Pat.listRegionBinders_sub : ∀ (ps : List Pat) (R : Region) (b : Expr),
    (R, b) ∈ Pat.listRegionBinders ps → R ∈ Pat.listBareRegions ps
  | [], _, _, h => by simp [Pat.listRegionBinders] at h
  | .mk K bs e :: ps, R, b, h => by
    simp only [Pat.listRegionBinders, Pat.regionBinders, List.mem_append] at h
    simp only [Pat.listBareRegions, Pat.bareRegions, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Expr.regionBinders_sub e R b h)
    · exact Or.inr (Pat.listRegionBinders_sub ps R b h)
end

theorem Expr.regionBinders_mem_regions {e : Expr} {R : Region} (h : R ∈ e.boundRegions) :
    R ∈ e.regions := by
  simp only [Expr.boundRegions, List.mem_map] at h
  obtain ⟨⟨R', b⟩, hab, rfl⟩ := h
  simp only [Expr.regions, List.mem_append]
  exact Or.inr (Expr.regionBinders_sub e R' b hab)

end SoCal
