/-
Structural facts about field lookup, paths and `typeAt`, and lem:cursor-proj
(Projection laws). Also the adequacy lemmas for the encoding of
def:ctors-typeoffield, def:pathsof and def:typeat (CORRESPONDENCE.md):
`TypeOfField` is a partial function, and `typeAt(τ, π)` is defined exactly at
`π ∈ paths(τ)`, where it is unique.
-/
import SoCal.Package

namespace SoCal

variable {DD : Decls}

/-! ### Field lookup -/

/-- `TypeOfField` is a partial function (its definition asks the declaring
type to be unique). -/
theorem TypeOfField.functional {K : Con} {j : ℕ} {τ₁ τ₂ : Ty}
    (h₁ : TypeOfField DD K j τ₁) (h₂ : TypeOfField DD K j τ₂) : τ₁ = τ₂ := by
  obtain ⟨σ, σs, _, hu, _, hj⟩ := h₁
  obtain ⟨σ', σs', hc', _, _, hj'⟩ := h₂
  obtain ⟨rfl, rfl⟩ := hu _ _ hc'
  rw [hj] at hj'
  exact Option.some.inj hj'

/-- Under name uniqueness (item 1 of `⊢data`), `Ctors` answers one field
vector per constructor, and `K` determines its datatype. -/
theorem InCtors.unique (hwf : WfDecl DD) {τ₁ τ₂ : Ty} {K : Con} {τs₁ τs₂ : List Ty}
    (h₁ : InCtors DD τ₁ K τs₁) (h₂ : InCtors DD τ₂ K τs₂) : τ₁ = τ₂ ∧ τs₁ = τs₂ := by
  obtain ⟨d₁, hd₁, rfl, hk₁⟩ := h₁
  obtain ⟨d₂, hd₂, rfl, hk₂⟩ := h₂
  have hnd : ((DD.flatMap (·.ctors)).map Prod.fst).Nodup := by
    have := hwf.names_unique.2
    rwa [List.map_flatMap]
  -- the constructor entry is one entry of the flattened list
  have m₁ : (K, τs₁) ∈ DD.flatMap (·.ctors) := List.mem_flatMap.2 ⟨d₁, hd₁, hk₁⟩
  have m₂ : (K, τs₂) ∈ DD.flatMap (·.ctors) := List.mem_flatMap.2 ⟨d₂, hd₂, hk₂⟩
  have heq : (K, τs₁) = (K, τs₂) := List.inj_on_of_nodup_map hnd m₁ m₂ rfl
  refine ⟨?_, congrArg Prod.snd heq⟩
  -- the two declarations carrying one constructor entry are one declaration
  cases heq
  by_contra hne
  have hdne : d₁ ≠ d₂ := fun h => hne (by rw [h])
  have hflat := hwf.names_unique.2
  rw [List.nodup_flatMap] at hflat
  have hpw := hflat.2
  have key : ∀ (l : List DataDecl), l.Pairwise (fun a b => List.Disjoint
      (a.ctors.map Prod.fst) (b.ctors.map Prod.fst)) → d₁ ∈ l → d₂ ∈ l → False := by
    intro l hl h1 h2
    induction l with
    | nil => simp at h1
    | cons x xs ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 h1 with rfl | h1'
      · rcases List.mem_cons.1 h2 with h | h2'
        · exact hdne h.symm
        · exact hl.1 d₂ h2' (List.mem_map_of_mem (f := Prod.fst) hk₁)
            (List.mem_map_of_mem (f := Prod.fst) hk₂)
      · rcases List.mem_cons.1 h2 with rfl | h2'
        · exact hl.1 d₁ h1' (List.mem_map_of_mem (f := Prod.fst) hk₂)
            (List.mem_map_of_mem (f := Prod.fst) hk₁)
        · exact ih hl.2 h1' h2'
  exact key DD hpw hd₁ hd₂

/-! ### Paths and `typeAt` -/

/-- `typeAt` is a partial function. -/
theorem TypeAt.functional {τ : Ty} {π : Path} {τ₁ τ₂ : Ty}
    (h₁ : TypeAt DD τ π τ₁) (h₂ : TypeAt DD τ π τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | nil => cases h₂; rfl
  | cons τ τj τ' κ π hκ hty ht ih =>
    cases h₂ with
    | cons _ τj' _ _ _ _ hty' ht' =>
      obtain rfl := hty.functional hty'
      exact ih ht'

/-- `typeAt(τ, π)` is defined exactly at the paths of `τ` (def:typeat): where
defined, `π ∈ paths(τ)`. -/
theorem TypeAt.pathOf {τ : Ty} {π : Path} {τ' : Ty} (h : TypeAt DD τ π τ') : PathOf DD τ π := by
  induction h with
  | nil => exact .nil _
  | cons τ τj τ' κ π hκ hty _ ih => exact .cons _ _ _ _ hκ hty ih

/-- ... and at every path of `τ` it is defined. -/
theorem PathOf.typeAt {τ : Ty} {π : Path} (h : PathOf DD τ π) : ∃ τ', TypeAt DD τ π τ' := by
  induction h with
  | nil τ => exact ⟨τ, .nil τ⟩
  | cons τ τj κ π hκ hty _ ih =>
    obtain ⟨τ', h'⟩ := ih
    exact ⟨τ', .cons _ _ _ _ _ hκ hty h'⟩

/-- `typeAt` composes along a concatenation of paths. -/
theorem TypeAt.append {τ τ₀ : Ty} {π₀ : Path} (h₀ : TypeAt DD τ π₀ τ₀) (π₁ : Path) (τ₁ : Ty) :
    TypeAt DD τ (π₀ ++ π₁) τ₁ ↔ TypeAt DD τ₀ π₁ τ₁ := by
  induction h₀ with
  | nil => simp
  | cons τ τj τ' κ π hκ hty _ ih =>
    constructor
    · intro h
      cases h with
      | cons _ τj' _ _ _ _ hty' ht' =>
        obtain rfl := hty.functional hty'
        exact ih.1 ht'
    · intro h
      exact .cons _ _ _ _ _ hκ hty (ih.2 h)

/-- A path of `typeAt(τ, π₀)` extends a path of `τ`. -/
theorem PathOf.append {τ τ₀ : Ty} {π₀ π₁ : Path} (h₀ : TypeAt DD τ π₀ τ₀) (h₁ : PathOf DD τ₀ π₁) :
    PathOf DD τ (π₀ ++ π₁) := by
  obtain ⟨τ₁, ht₁⟩ := h₁.typeAt
  exact ((h₀.append π₁ τ₁).2 ht₁).pathOf

/-- Splitting a path of `τ`: its prefix is a path of `τ`, and its suffix a path
of the type there. -/
theorem PathOf.split {τ : Ty} {π₀ π₁ : Path} (h : PathOf DD τ (π₀ ++ π₁)) :
    ∃ τ₀, TypeAt DD τ π₀ τ₀ ∧ PathOf DD τ₀ π₁ := by
  induction π₀ generalizing τ with
  | nil => exact ⟨τ, .nil τ, by simpa using h⟩
  | cons κ π ih =>
    cases h with
    | cons _ τj _ _ hκ hty hp =>
      obtain ⟨τ₀, h₀, h₁⟩ := ih hp
      exact ⟨τ₀, .cons _ _ _ _ _ hκ hty h₀, h₁⟩

/-! ### Cursors -/

namespace Cursor

theorem proj_nil (c : Cursor) : c.proj [] = some c := by cases c <;> rfl

theorem proj_cons (i : ℕ) (s : Key → Option Cursor) (κ : Key) (π : Path) :
    (Cursor.mk i s).proj (κ :: π) = (s κ).bind fun c' => c'.proj π := rfl

/-- Projection follows a path key by key: `c↓(π₀.π₁) = (c↓π₀)↓π₁`. -/
theorem proj_append : ∀ (c : Cursor) (π₀ π₁ : Path),
    c.proj (π₀ ++ π₁) = (c.proj π₀).bind (fun c₀ => c₀.proj π₁)
  | c, [], π₁ => by rw [List.nil_append, proj_nil]; rfl
  | .mk i s, κ :: π₀, π₁ => by
    rw [List.cons_append, proj_cons, proj_cons]
    cases s κ with
    | none => rfl
    | some c' => exact proj_append c' π₀ π₁

theorem idx_tagNext (c : Cursor) : c.tagNext.idx = c.idx + 1 := by cases c; rfl
theorem idx_replace (c : Cursor) (κ : Key) (g : Cursor) : (c.replace κ g).idx = c.idx := by
  cases c; rfl

end Cursor

/-- A cursor of `τ` projects, at every path of `τ`, to a cursor of the type
there (the formation of `LayoutCursor(·)` guarantees each key is carried). -/
theorem IsCursor.proj {τ : Ty} {c : Cursor} (hc : IsCursor DD τ c) {π : Path} {τ' : Ty}
    (hπ : TypeAt DD τ π τ') : ∃ c', c.proj π = some c' ∧ IsCursor DD τ' c' := by
  induction hπ generalizing c with
  | nil => exact ⟨c, c.proj_nil, hc⟩
  | cons τ τj τ' κ π hκ hty _ ih =>
    cases hc with
    | mk _ i s fty hdom htys hsub =>
      obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.1 ((hdom κ).2 hκ)
      have hτj : fty κ = τj := (htys κ c₁ hc₁).functional hty
      obtain ⟨c', h', hc'⟩ := ih (hτj ▸ hsub κ c₁ hc₁)
      exact ⟨c', by rw [Cursor.proj_cons, hc₁]; exact h', hc'⟩

/-- lem:cursor-proj (Projection laws). Let `c : LayoutCursor(τ)`.

1. Composition: for `π₀ ∈ paths(τ)` and `π₁ ∈ paths(typeAt(τ, π₀))`:
   `π₀.π₁ ∈ paths(τ)`; `typeAt(τ, π₀.π₁) = typeAt(typeAt(τ, π₀), π₁)`;
   `c↓(π₀.π₁) = (c↓π₀)↓π₁`; and so `c(π₀.π₁) = (c↓π₀)(π₁)`.
2. Replacement: for `κ = (K,j) ∈ Fac(τ)` and
   `g : LayoutCursor(TypeOfField(K,j))`, with `c* = c[κ := g]`:
   `c*(ε) = c(ε)`; `c*↓π = c↓π` at every non-empty `π ∈ paths(τ)` whose first
   key is not `κ`; and `c*↓(κ.π₁) = g↓π₁` at every `π₁ ∈ paths(TypeOfField(K,j))`.
3. Tag advance: `tagNext(c)(ε) = c(ε) + 1`, and `tagNext(c)↓π = c↓π` at every
   non-empty `π ∈ paths(τ)`.

The equations between projections are equations between `Option Cursor`s;
by `IsCursor.proj` both sides are defined at the paths these items range
over. -/
theorem lem_cursor_proj {τ : Ty} {c : Cursor} (_hc : IsCursor DD τ c) :
    (∀ π₀ π₁ τ₀, TypeAt DD τ π₀ τ₀ → PathOf DD τ₀ π₁ →
      PathOf DD τ (π₀ ++ π₁) ∧
      (∀ τ₁, TypeAt DD τ (π₀ ++ π₁) τ₁ ↔ TypeAt DD τ₀ π₁ τ₁) ∧
      c.proj (π₀ ++ π₁) = (c.proj π₀).bind (fun c₀ => c₀.proj π₁) ∧
      c.rootAt (π₀ ++ π₁) = (c.proj π₀).bind (fun c₀ => c₀.rootAt π₁)) ∧
    (∀ (κ : Key) (g : Cursor), InFac DD τ κ →
      (c.replace κ g).idx = c.idx ∧
      (∀ κ' π, PathOf DD τ (κ' :: π) → κ' ≠ κ → (c.replace κ g).proj (κ' :: π) = c.proj (κ' :: π)) ∧
      (∀ π₁, (c.replace κ g).proj (κ :: π₁) = g.proj π₁)) ∧
    (c.tagNext.idx = c.idx + 1 ∧ ∀ κ π, c.tagNext.proj (κ :: π) = c.proj (κ :: π)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π₀ π₁ τ₀ h₀ h₁
    refine ⟨PathOf.append h₀ h₁, h₀.append π₁, Cursor.proj_append c π₀ π₁, ?_⟩
    simp only [Cursor.rootAt, Cursor.proj_append]
    cases c.proj π₀ <;> rfl
  · intro κ g _
    refine ⟨c.idx_replace κ g, ?_, ?_⟩
    · intro κ' π _ hne
      cases c with
      | mk i s => simp [Cursor.replace, Cursor.proj_cons, Function.update_of_ne hne]
    · intro π₁
      cases c with
      | mk i s => simp [Cursor.replace, Cursor.proj_cons]
  · refine ⟨c.idx_tagNext, ?_⟩
    intro κ π
    cases c with
    | mk i s => rfl

end SoCal
