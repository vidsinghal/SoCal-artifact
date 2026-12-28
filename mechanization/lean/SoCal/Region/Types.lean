/-
Facts about `paths`, `typeAt` and the `Θ`-reading helpers, for admission
compatibility.

* `typeAt` is functional, decomposes along a path prefix, and composes with
  `paths` (`typeAt_functional`, `typeAt_split`, `pathOf_append`, `desc_path`).
* Declared types stay declared along a path, and have a constructor, under
  `⊢data` (`declared_typeAt`, `declared_ctor`).
* Every helper that reads `Θ` (`RegPath`, `AObs`, `constFam`, `InDesc`,
  `famDescUpdate`, the root family, the bootstrap allocation environment,
  `A.start`) reads it at one region only, so two region typing environments
  agreeing there give the same value (`*_congr`).
-/
import SoCal.Legacy.FixedEnv
import SoCal.Region.Syntax

namespace SoCal.RegionAlloc

open SoCal

variable {DD : Decls}

/-- A datatype is declared (def:declared-annotations' `declared`). -/
def Declared (DD : Decls) (τ : Ty) : Prop := ∃ d ∈ DD, d.name = τ

theorem typeOfField_functional {K : Con} {j : ℕ} {τ₁ τ₂ : Ty} (h₁ : TypeOfField DD K j τ₁)
    (h₂ : TypeOfField DD K j τ₂) : τ₁ = τ₂ := by
  obtain ⟨τ, τs, -, huniq, -, h⟩ := h₁
  obtain ⟨τ', τs', hin', -, -, h'⟩ := h₂
  obtain ⟨-, rfl⟩ := huniq τ' τs' hin'
  rw [h] at h'; exact Option.some.inj h'

theorem typeAt_functional {τ : Ty} {π : Path} {τ₁ τ₂ : Ty} (h₁ : TypeAt DD τ π τ₁)
    (h₂ : TypeAt DD τ π τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | nil => cases h₂; rfl
  | cons τ τj τ' κ π _ hf _ ih =>
    cases h₂ with
    | cons _ τj' _ _ _ _ hf' h' =>
      obtain rfl := typeOfField_functional hf hf'
      exact ih h'

/-- `typeAt(τ, a.b) = typeAt(typeAt(τ, a), b)`. -/
theorem typeAt_split {τ τ₁ τ₂ : Ty} : ∀ {a b : Path}, TypeAt DD τ (a ++ b) τ₂ → TypeAt DD τ a τ₁ →
    TypeAt DD τ₁ b τ₂
  | [], _, h, h₁ => by cases h₁; exact h
  | κ :: a, b, h, h₁ => by
    cases h with
    | cons _ τj _ _ _ _ hf h' =>
      cases h₁ with
      | cons _ τj' _ _ _ _ hf' h₁' =>
        obtain rfl := typeOfField_functional hf hf'
        exact typeAt_split h' h₁'

/-- A path to `typeAt(τ, a)` extended by a path of that type is a path of `τ`. -/
theorem pathOf_append {τ τ₁ : Ty} {a b : Path} (h : TypeAt DD τ a τ₁) (hb : PathOf DD τ₁ b) :
    PathOf DD τ (a ++ b) := by
  induction h with
  | nil => exact hb
  | cons τ τj τ' κ π hfac hf _ ih => exact PathOf.cons τ τj κ (π ++ b) hfac hf (ih hb)

theorem typeAt_of_pathOf {τ : Ty} {π : Path} (h : PathOf DD τ π) : ∃ τ', TypeAt DD τ π τ' := by
  induction h with
  | nil τ => exact ⟨τ, TypeAt.nil τ⟩
  | cons τ τj κ π hfac hf _ ih =>
    obtain ⟨τ', h'⟩ := ih
    exact ⟨τ', TypeAt.cons τ τj τ' κ π hfac hf h'⟩

/-- The descendant paths of a position below another, read at the upper one. -/
theorem desc_path {τR τ τρ : Ty} {a σ π : Path} (h₁ : TypeAt DD τR a τ)
    (h₂ : TypeAt DD τR (a ++ σ) τρ) (h₃ : PathOf DD τρ π) : PathOf DD τ (σ ++ π) :=
  pathOf_append (typeAt_split h₂ h₁) h₃

theorem declared_typeAt (hwf : WfDecl DD) {τ τ' : Ty} {π : Path} (h : TypeAt DD τ π τ')
    (hd : Declared DD τ) : Declared DD τ' := by
  induction h with
  | nil => exact hd
  | cons τ τj τ' κ π _ hf _ ih =>
    apply ih
    obtain ⟨τ0, τs, ⟨d, hd, -, hK⟩, -, -, hj⟩ := hf
    exact hwf.complete d hd κ.con τs hK τj (List.mem_of_getElem? hj)

theorem declared_ctor (hwf : WfDecl DD) {τ : Ty} (hd : Declared DD τ) :
    ∃ K τs, InCtors DD τ K τs := by
  obtain ⟨d, hd, rfl⟩ := hd
  obtain ⟨⟨K, τs⟩, hK⟩ := List.exists_mem_of_ne_nil _ (hwf.inhabited d hd)
  exact ⟨K, τs, d, hd, rfl, hK⟩

/-! ### The `Θ`-reading helpers read `Θ` at one region -/

theorem regPath_congr {Θ Θ' : Theta} {R : Region} (h : Θ R = Θ' R) (π : Path) :
    RegPath DD Θ R π ↔ RegPath DD Θ' R π := by
  simp only [RegPath, h]

theorem aobs_congr {Θ Θ' : Theta} {A A' : AEnv} {ρ : Pos} (h : Θ ρ.region = Θ' ρ.region)
    (hA : A ρ.region = A' ρ.region) (o : Obs) : AObs DD Θ A ρ o ↔ AObs DD Θ' A' ρ o := by
  simp only [AObs, regPath_congr (DD := DD) h, hA]

theorem aobs_some {Θ : Theta} {A : AEnv} {ρ : Pos} {o : Obs} (h : AObs DD Θ A ρ o) :
    A ρ.region ≠ none := by
  rcases h.2 with ⟨h, -⟩ | ⟨F, L, h, -⟩ <;> simp [h]

theorem aobs_regPath {Θ : Theta} {A : AEnv} {ρ : Pos} {o : Obs} (h : AObs DD Θ A ρ o) :
    RegPath DD Θ ρ.region ρ.path := h.1

theorem constFam_congr {Θ Θ' : Theta} {R : Region} (h : Θ R = Θ' R) (L : Atom) :
    constFam DD Θ R L = constFam DD Θ' R L := by
  funext π
  have := regPath_congr (DD := DD) h π
  simp only [constFam]
  by_cases hp : RegPath DD Θ R π
  · rw [ite_eq_left hp, ite_eq_left (this.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun h' => hp (this.2 h'))]

theorem inDesc_congr {Θ Θ' : Theta} {R : Region} (h : Θ R = Θ' R) (π π' : Path) :
    InDesc DD Θ R π π' ↔ InDesc DD Θ' R π π' := by
  simp only [InDesc, h]

theorem famDescUpdate_congr {Θ Θ' : Theta} {R : Region} (h : Θ R = Θ' R) (F : Path → Option Atom)
    (π : Path) (L : Atom) : famDescUpdate DD Θ F R π L = famDescUpdate DD Θ' F R π L := by
  funext π'
  have := inDesc_congr (DD := DD) h π π'
  simp only [famDescUpdate]
  by_cases hp : InDesc DD Θ R π π'
  · rw [ite_eq_left hp, ite_eq_left (this.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun h' => hp (this.2 h'))]

theorem start_congr {Θ Θ' : Theta} {R : Region} (h : Θ R = Θ' R) (A : AEnv) (L : Atom) :
    A.start DD Θ R L = A.start DD Θ' R L := by
  simp only [AEnv.start, constFam_congr (DD := DD) h]

theorem rootFamily_congr {Θ Θ' : Theta} {R : Region} (h : Θ R = Θ' R) (L : Atom) :
    Legacy.rootFamily DD Θ L R = rootFamily DD Θ' L R := by
  ext l
  simp only [Legacy.rootFamily, rootFamily, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (regPath_congr (h2 ▸ h) _).1 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (regPath_congr (h2 ▸ h) _).2 h3⟩

/-- The development's own root family reads `Θ` at `R` only. (`rootFamily_congr` above
relates the fixed-environment judgment's root family to it, for admission
compatibility; the region-allocation calculus's own proofs use this form, which
does not mention `SoCal.Legacy`.) -/
theorem rootFamily_eq_of_theta {Θ Θ' : Theta} {R : Region} (h : Θ R = Θ' R) (L : Atom) :
    rootFamily DD Θ L R = rootFamily DD Θ' L R := by
  ext l
  simp only [rootFamily, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (regPath_congr (h2 ▸ h) _).1 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (regPath_congr (h2 ▸ h) _).2 h3⟩

theorem bootA_congr {Θ Θ' : Theta} {R : Region} (h : Θ R = Θ' R) (L : Atom) :
    Legacy.bootA DD Θ R L = bootA DD Θ' R L := by
  funext R'; simp only [Legacy.bootA, bootA, constFam_congr (DD := DD) h]

end SoCal.RegionAlloc
