/-
lem:chain-forward (cursor indices do not decrease along predecessor chains).
-/
import SoCal.Results.VWFForward
import SoCal.Results.Resolve

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-- Two types whose layout cursors share one cursor have the same paths at it:
the head key of a path is a factored key of the type exactly where the cursor
carries it, and the rest is read at that field's own type. -/
theorem IsCursor.pathOf_transfer {τ τ' : Ty} {c : Cursor} (h : IsCursor DD τ c) (h' : IsCursor DD τ' c)
    {π : Path} (hp : PathOf DD τ π) : PathOf DD τ' π := by
  cases hp with
  | nil => exact .nil _
  | cons _ τj κ π hκ hty hπ =>
    cases h with
    | mk _ i s fty hdom _ _ =>
      cases h' with
      | mk _ _ _ _ hdom' _ _ => exact .cons _ τj κ π ((hdom' κ).1 ((hdom κ).2 hκ)) hty hπ

theorem Cursor.ix_tagNext (c : Cursor) (π : Path) : c.ix π ≤ c.tagNext.ix π := by
  obtain ⟨i, s⟩ := c
  cases π with
  | nil => simp [Cursor.ix, Cursor.rootAt, Cursor.proj, Cursor.tagNext, Cursor.idx]
  | cons κ π => simp [Cursor.ix, Cursor.rootAt, Cursor.proj, Cursor.tagNext]

theorem Cursor.ix_replace_ne (c g : Cursor) {κ κ' : Key} (h : κ' ≠ κ) (π : Path) :
    (c.replace κ g).ix (κ' :: π) = c.ix (κ' :: π) := by
  obtain ⟨i, s⟩ := c
  simp [Cursor.ix, Cursor.rootAt, Cursor.proj, Cursor.replace, Function.update_of_ne h]

theorem Cursor.ix_replace_nil (c g : Cursor) (κ : Key) : (c.replace κ g).ix [] = c.ix [] := by
  obtain ⟨i, s⟩ := c
  simp [Cursor.ix, Cursor.rootAt, Cursor.proj, Cursor.replace, Cursor.idx]

theorem Cursor.ix_replace_self (c g : Cursor) (κ : Key) (π : Path) :
    (c.replace κ g).ix (κ :: π) = g.ix π := by
  obtain ⟨i, s⟩ := c
  simp [Cursor.ix, Cursor.rootAt, Cursor.proj, Cursor.replace]

theorem Cursor.ix_sub {c cK : Cursor} {κ : Key} (h : c.proj [κ] = some cK) (π : Path) :
    c.ix (κ :: π) = cK.ix π := by
  obtain ⟨i, s⟩ := c
  simp only [Cursor.proj, Option.bind_eq_some_iff] at h
  obtain ⟨c₁, hs, hc₁⟩ := h
  simp only [Cursor.proj, Option.some.injEq] at hc₁; subst hc₁
  simp [Cursor.ix, Cursor.rootAt, Cursor.proj, hs]

theorem VWF.ix_forward {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') {π : Path} (hπ : PathOf DD τ π) : c.ix π ≤ c'.ix π := by
  obtain ⟨n, n', h, h', hle, -⟩ := lem_vwf_forward D π hπ
  simp [Cursor.ix, h, h', hle]

theorem VWF.start_isCursor {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : IsCursor DD τ c := by
  cases D with
  | data _ _ _ _ _ _ _ _ _ _ _ _ hc => exact hc

/-- One successor link of lem:chain-forward: if `L'^ρ` is a successor of
`L^ρ`, the index of `M(L'^ρ)` is at or above that of `M(L^ρ)` at every path of
the position's type. -/
theorem IsSucc.ix_le {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M) (hM : MEnv.WF DD Θ M) :
    ∀ l' l : Loc, IsSucc C l' l →
      ∀ τ, PosTy DD Θ l.pos τ → ∀ π, PathOf DD τ π →
        ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' → c.ix π ≤ c'.ix π := by
  intro l' l ⟨hpos, hform⟩ τ ⟨τR, hR, hτ⟩ π hπ c c' hc hc'
  have hcur : IsCursor DD τ c := MRes.isCursor hM hc hR hτ
  rcases hform with ⟨K, hK⟩ | ⟨τ₀, hτ₀⟩ | ⟨K, k, t, hK⟩
  · -- advanceTags: `M(L'^ρ) = tagNext(M(L^ρ))`
    have := ((hcr l' _ hK).2.2.2.1 l K rfl).2 c' c hc' hc
    subst this; exact Cursor.ix_tagNext c π
  · -- after: a traversal from `M(L^ρ)` to `M(L'^ρ)`
    obtain ⟨D⟩ := ((hcr l' _ hτ₀).2.2.2.2.1 ⟨τ₀, l⟩ rfl).2 c' c hc' hc
    exact D.ix_forward (hcur.pathOf_transfer D.start_isCursor hπ)
  · -- advanceField: `M(L'^ρ) = M(L^ρ)[(K,k) := g]`, `g` a traversal's end from `M(L^ρ)(K,k)`
    obtain ⟨cK, g, hcK, ⟨D⟩, rfl⟩ := ((hcr l' _ hK).2.2.2.2.2 l K k t rfl).2 c' c hc' hc
    cases π with
    | nil => rw [Cursor.ix_replace_nil]
    | cons κ π =>
      by_cases hκ : κ = ⟨K, k⟩
      · subst hκ
        rw [Cursor.ix_replace_self, Cursor.ix_sub hcK]
        -- `π` is a path of the field's type, the type `cK` is a cursor of
        cases hπ with
        | cons _ τj _ _ hfac hty hπ' =>
          cases hcur with
          | mk _ i s fty hdom hfty hsub =>
            have hs : s ⟨K, k⟩ = some cK := by
              simpa [Cursor.proj] using hcK
            have hcK' : IsCursor DD (fty ⟨K, k⟩) cK := hsub _ _ hs
            have e : fty ⟨K, k⟩ = τj := (hfty _ _ hs).functional hty
            rw [e] at hcK'
            exact D.ix_forward (hcK'.pathOf_transfer D.start_isCursor hπ')
      · rw [Cursor.ix_replace_ne _ _ hκ]

/-- lem:chain-forward. Let `S` be write-once, `S ⊢cr C; M`, and `M` of its sort
(a formation condition of the grammar). (1) If `L'^ρ` is a successor of `L^ρ`
(def:poschain) with `M` defined at both, then at every path `π` of `ρ`'s type
the index of `M(L'^ρ)` at `π` is at or above that of `M(L^ρ)`. (2) The same
holds of any two links of one position chain at `ρ`, the earlier at or below
the later. -/
theorem lem_chain_forward {S : Store} (_hS : WriteOnce S) {C : CEnv} {M : MEnv}
    (hcr : CReal DD Θ S C M) (hM : MEnv.WF DD Θ M) :
    (∀ l' l : Loc, IsSucc C l' l → MDef DD Θ M l' → MDef DD Θ M l →
      ∀ τ, PosTy DD Θ l.pos τ → ∀ π, PathOf DD τ π →
        ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' → c.ix π ≤ c'.ix π) ∧
    (∀ (ρ : Pos) (ls : List Atom), PosChain (IsSucc C) ρ ls →
      ∀ τ, PosTy DD Θ ρ τ → ∀ π, PathOf DD τ π →
        ∀ i j (hij : i ≤ j) (hj : j < ls.length) c c',
          MRes DD Θ M ⟨ls[i], ρ⟩ c → MRes DD Θ M ⟨ls[j], ρ⟩ c' → c.ix π ≤ c'.ix π) := by
  have one := IsSucc.ix_le hcr hM
  refine ⟨fun l' l h _ _ => one l' l h, ?_⟩
  -- along a chain: the one-link bound composes, `M` being defined at every link
  intro ρ ls ⟨_, hlink⟩ τ hτ π hπ i j hij hj
  induction j, hij using Nat.le_induction with
  | base =>
    intro c c' hc hc'
    rw [MRes.functional hM hc hc']
  | succ j hij ih =>
    intro c c' hc hc'
    have hL := hlink j hj
    have hform := hL.2
    have hkey : ∃ le, C ⟨ls[j + 1], ρ⟩ = some le := by
      rcases hform with ⟨K, h⟩ | ⟨τ₀, h⟩ | ⟨K, k, t, h⟩ <;> exact ⟨_, h⟩
    obtain ⟨le, hle⟩ := hkey
    obtain ⟨cm, hcm⟩ := (hcr _ _ hle).2.1 ⟨ls[j], ρ⟩ (by
      rcases hform with ⟨K, h⟩ | ⟨τ₀, h⟩ | ⟨K, k, t, h⟩ <;> (rw [hle] at h; cases h; rfl))
    exact (ih (by omega) c cm hc hcm).trans (one _ _ hL τ hτ π hπ cm c' hcm hc')

end SoCal
