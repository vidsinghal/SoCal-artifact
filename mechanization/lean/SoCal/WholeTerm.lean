/-
Whole-term containment. The configuration hypotheses read
environment-name containment against the whole configuration term `F[J.e]`,
`F` the context above the judgment being read, and the reduct package's
item rp:grounded against the whole reduct `F[e'']`. A contraction's freshened
names avoid the whole term (`WholeFresh`): D-Ctx's freshness premise reads
the whole term, whatever context the step is later read under.
-/
import SoCal.DerivDefs

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-! ### Contexts -/

/-- `F[G]`: the context `G` plugged into `F`'s hole. -/
def Ctx.plug : Ctx → Ctx → Ctx
  | .hole, G => G
  | .letC x t F e₂, G => .letC x t (F.plug G) e₂

theorem Ctx.fill_plug (F G : Ctx) (e : Expr) : (F.plug G).fill e = F.fill (G.fill e) := by
  induction F with
  | hole => rfl
  | letC x t F e₂ ih => simp only [Ctx.plug, Ctx.fill, ih]

theorem Ctx.locs_fill' (E : Ctx) {r : Expr} {l : Loc} (h : l ∈ r.locs) : l ∈ (E.fill r).locs := by
  induction E with
  | hole => exact h
  | letC x t E e₂ ih =>
    simp only [Ctx.fill, Expr.locs, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl ih)

theorem Ctx.fill_locs (E : Ctx) (a b : Expr) {l : Loc} (h : l ∈ (E.fill a).locs) :
    l ∈ (E.fill b).locs ∨ l ∈ a.locs := by
  induction E with
  | hole => exact Or.inr h
  | letC x t E e₂ ih =>
    simp only [Ctx.fill, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases ih h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr h))

theorem Ctx.bare_fill (E : Ctx) {r : Expr} {R : Region} (h : R ∈ r.bareRegions) :
    R ∈ (E.fill r).bareRegions := by
  induction E with
  | hole => exact h
  | letC x t E e₂ ih =>
    simp only [Ctx.fill, Expr.bareRegions, List.mem_append]; exact Or.inl ih

theorem Ctx.fill_bare (E : Ctx) (a b : Expr) {R : Region} (h : R ∈ (E.fill a).bareRegions) :
    R ∈ (E.fill b).bareRegions ∨ R ∈ a.bareRegions := by
  induction E with
  | hole => exact Or.inr h
  | letC x t E e₂ ih =>
    simp only [Ctx.fill, Expr.bareRegions, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases ih h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (Or.inr h)

theorem Ctx.atoms_fill' (E : Ctx) {r : Expr} {a : Atom} (h : a ∈ r.atoms) : a ∈ (E.fill r).atoms := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (Ctx.locs_fill' E hl)

theorem Ctx.fill_atoms (E : Ctx) (a b : Expr) {x : Atom} (h : x ∈ (E.fill a).atoms) :
    x ∈ (E.fill b).atoms ∨ x ∈ a.atoms := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
  rcases Ctx.fill_locs E a b hl with h | h
  · exact Or.inl (List.mem_map_of_mem h)
  · exact Or.inr (List.mem_map_of_mem h)

theorem Ctx.regions_fill' (E : Ctx) {r : Expr} {R : Region} (h : R ∈ r.regions) : R ∈ (E.fill r).regions := by
  simp only [Expr.regions, List.mem_append] at h ⊢
  rcases h with h | h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    exact Or.inl (List.mem_map_of_mem (Ctx.locs_fill' E hl))
  · exact Or.inr (Ctx.bare_fill E h)

theorem Ctx.fill_regions' (E : Ctx) (a b : Expr) {R : Region} (h : R ∈ (E.fill a).regions) :
    R ∈ (E.fill b).regions ∨ R ∈ a.regions := by
  simp only [Expr.regions, List.mem_append] at h ⊢
  rcases h with h | h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    rcases Ctx.fill_locs E a b hl with h | h
    · exact Or.inl (Or.inl (List.mem_map_of_mem h))
    · exact Or.inr (Or.inl (List.mem_map_of_mem h))
  · rcases Ctx.fill_bare E a b h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-! ### Freshness against the whole term -/

/-- The names a contraction freshens avoid the whole term `F[whole]`. -/
def WholeFresh {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr} {Θ₁ : Theta} {S₁ : Store}
    {M₁ : MEnv} {r₁ : Expr} (F : Ctx) (B : BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁) : Prop :=
  (∀ a ∈ B.freshAtoms, a ∉ (F.fill whole).atoms) ∧ (∀ R ∈ B.freshRegions, R ∉ (F.fill whole).regions)

/-! ### Containment at the whole term, split -/

/-- Containment against `F[r]`, read at the redex `r`: each name is `M`'s, `r`'s,
the declarations', or a name of the context, which `F[r']` names for any `r'`
and which the whole term `F[r]` names. -/
theorem Grounded.split {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv}
    (F : Ctx) {r : Expr} (r' : Expr) (h : Grounded FD Γ Sg C A N U M (F.fill r)) :
    (∀ a ∈ Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U,
      (a ∈ M.atoms ∪ {a | a ∈ r.atoms} ∪ {a | a ∈ funsAtoms FD}) ∨
        (a ∈ (F.fill r').atoms ∧ a ∈ (F.fill r).atoms)) ∧
    (∀ R ∈ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪ LocSet.regions N ∪ LocSet.regions U,
      (R ∈ M.regions ∪ {R | R ∈ r.regions} ∪ {R | R ∈ funsRegions FD}) ∨
        (R ∈ (F.fill r').regions ∧ R ∈ (F.fill r).regions)) := by
  refine ⟨fun a ha => ?_, fun R hR => ?_⟩
  · rcases h.1 ha with (h' | h') | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · rcases Ctx.fill_atoms F r r' h' with h'' | h''
      · exact Or.inr ⟨h'', h'⟩
      · exact Or.inl (Or.inl (Or.inr h''))
    · exact Or.inl (Or.inr h')
  · rcases h.2 hR with (h' | h') | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · rcases Ctx.fill_regions' F r r' h' with h'' | h''
      · exact Or.inr ⟨h'', h'⟩
      · exact Or.inl (Or.inl (Or.inr h''))
    · exact Or.inl (Or.inr h')

end SoCal
