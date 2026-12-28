/-
lem:vwf-forward: a traversal moves forward.
-/
import SoCal.Results.AllocPosStep

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-- `c₂` stands at or above `c₁` at every path of `τ` where `c₁` has an index. -/
def CurGe (DD : Decls) (τ : Ty) (c₁ c₂ : Cursor) : Prop :=
  ∀ π, PathOf DD τ π → ∀ n, c₁.rootAt π = some n → ∃ n', c₂.rootAt π = some n' ∧ n ≤ n'

theorem CurGe.refl (τ : Ty) (c : Cursor) : CurGe DD τ c c := fun _ _ n h => ⟨n, h, le_rfl⟩

theorem CurGe.trans {τ : Ty} {c₁ c₂ c₃ : Cursor} (h₁ : CurGe DD τ c₁ c₂) (h₂ : CurGe DD τ c₂ c₃) :
    CurGe DD τ c₁ c₃ := by
  intro π hπ n h
  obtain ⟨n', h', hle⟩ := h₁ π hπ n h
  obtain ⟨n'', h'', hle'⟩ := h₂ π hπ n' h'
  exact ⟨n'', h'', hle.trans hle'⟩

theorem Cursor.rootAt_nil (c : Cursor) : c.rootAt [] = some c.idx := by
  simp [Cursor.rootAt, Cursor.proj_nil]

theorem Cursor.rootAt_cons (c : Cursor) (κ : Key) (π : Path) :
    c.rootAt (κ :: π) = (c.sub κ).bind fun c' => c'.rootAt π := by
  obtain ⟨i, s⟩ := c
  simp only [Cursor.rootAt, Cursor.proj_cons, Cursor.sub]
  cases s κ <;> rfl

theorem Cursor.sub_replace_self (c g : Cursor) (κ : Key) : (c.replace κ g).sub κ = some g := by
  obtain ⟨i, s⟩ := c
  simp [Cursor.replace, Cursor.sub]

theorem Cursor.sub_tagNext (c : Cursor) (κ : Key) : c.tagNext.sub κ = c.sub κ := by
  obtain ⟨i, s⟩ := c
  rfl

theorem Cursor.sub_of_proj {c c' : Cursor} {κ : Key} (h : c.proj [κ] = some c') : c.sub κ = some c' := by
  obtain ⟨i, s⟩ := c
  simp only [Cursor.proj_cons, Cursor.sub] at h ⊢
  cases hs : s κ with
  | none => rw [hs] at h; simp at h
  | some c₀ => rw [hs] at h; simpa [Cursor.proj_nil] using h

/-- The traversal's end cursor stands at or above its start at every path, and
strictly above at the root. -/
theorem VWF.forward {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor} (D : VWF DD S ρ c τ c') :
    CurGe DD τ c c' ∧ c.idx < c'.idx := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    -- the factored-field steps: at or above, the root index unchanged
    have hstep : ∀ n (hn : n < m + 1), CurGe DD τ (.mk i CF) (d ⟨n, hn⟩) ∧ (d ⟨n, hn⟩).idx = i := by
      intro n
      induction n with
      | zero =>
        intro hn
        have e : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
        rw [e, hd₀]; exact ⟨CurGe.refl _ _, rfl⟩
      | succ n ih =>
        intro hn
        have hn' : n < m := by omega
        have e : (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, hn'⟩ : Fin m).succ := rfl
        have e' : (⟨n, hn'⟩ : Fin m).castSucc = ⟨n, by omega⟩ := rfl
        obtain ⟨ih₁, ih₂⟩ := ih (by omega)
        rw [e, hd, e']
        refine ⟨ih₁.trans ?_, by rw [Cursor.idx_replace]; exact ih₂⟩
        intro π hπ n₀ h
        cases π with
        | nil =>
          rw [Cursor.rootAt_nil] at h ⊢
          rw [Cursor.idx_replace]; exact ⟨n₀, h, le_rfl⟩
        | cons κ π₁ =>
          rw [Cursor.rootAt_cons] at h ⊢
          by_cases eκ : κ = ⟨K, n + 1⟩
          · subst eκ
            have hsub := Cursor.sub_of_proj (hcj ⟨n, hn'⟩)
            rw [e'] at hsub
            rw [hsub, Option.bind_some] at h
            rw [Cursor.sub_replace_self, Option.bind_some]
            -- the field's own path, at its own type
            have hπ₁ : PathOf DD (τs.getD n τ) π₁ := by
              cases hπ with
              | cons _ τj _ _ _ hty hp₁ =>
                obtain ⟨σ, σs, hc', hu, -, hj⟩ := hty
                obtain ⟨rfl, rfl⟩ := hu _ _ hK
                simp only [Nat.add_sub_cancel] at hj
                rw [List.getD_eq_getElem?_getD, hj, Option.getD_some]
                exact hp₁
            exact (ihfac ⟨n, hn'⟩).1 π₁ hπ₁ n₀ h
          · rw [Cursor.sub_replace_ne _ _ eκ]
            exact ⟨n₀, h, le_rfl⟩
    obtain ⟨hdm₁, hdm₂⟩ := hstep m (by omega)
    have elast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [elast] at hdm₁ hdm₂
    -- the tag advance: at or above, and strictly above at the root
    have htag : CurGe DD τ (d (Fin.last m)) (f 0) ∧ (f 0).idx = i + 1 := by
      rw [hf₀, Cursor.idx_tagNext, hdm₂]
      refine ⟨fun π hπ n₀ h => ?_, rfl⟩
      cases π with
      | nil =>
        rw [Cursor.rootAt_nil] at h ⊢
        rw [Cursor.idx_tagNext]
        exact ⟨_, rfl, by simp at h; omega⟩
      | cons κ π₁ =>
        rw [Cursor.rootAt_cons] at h ⊢
        rw [Cursor.sub_tagNext]
        exact ⟨n₀, h, le_rfl⟩
    -- the self-recursive steps: at or above
    have hself : ∀ k (hk : k < p + 1), CurGe DD τ (f 0) (f ⟨k, hk⟩) ∧ (f 0).idx ≤ (f ⟨k, hk⟩).idx := by
      intro k
      induction k with
      | zero => intro hk; exact ⟨CurGe.refl _ _, le_rfl⟩
      | succ k ih =>
        intro hk
        have hk' : k < p := by omega
        obtain ⟨ih₁, ih₂⟩ := ih (by omega)
        have e : (⟨k + 1, hk⟩ : Fin (p + 1)) = (⟨k, hk'⟩ : Fin p).succ := rfl
        have e' : (⟨k, hk'⟩ : Fin p).castSucc = ⟨k, by omega⟩ := rfl
        have := ihself ⟨k, hk'⟩
        rw [e', ← e] at this
        exact ⟨ih₁.trans this.1, ih₂.trans this.2.le⟩
    obtain ⟨hs₁, hs₂⟩ := hself p (by omega)
    have eplast : (⟨p, by omega⟩ : Fin (p + 1)) = Fin.last p := rfl
    rw [eplast] at hs₁ hs₂
    refine ⟨hdm₁.trans (htag.1.trans hs₁), ?_⟩
    show i < _
    omega

/-- lem:vwf-forward (A traversal moves forward). If
`S ⊢^ρ_val c : τ ⇝ c'`, then at every `π ∈ paths(τ)` both cursors have an
index, `c'`'s at or above `c`'s, and strictly above at `ε`. Condition
wlog:once is not needed (stronger). -/
theorem lem_vwf_forward {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') :
    ∀ π, PathOf DD τ π → ∃ n n', c.rootAt π = some n ∧ c'.rootAt π = some n' ∧ n ≤ n' ∧
      (π = [] → n < n') := by
  intro π hπ
  have hc : IsCursor DD τ c := by cases D; assumption
  obtain ⟨τ', hτ'⟩ := hπ.typeAt
  obtain ⟨c₀, hc₀, -⟩ := hc.proj hτ'
  obtain ⟨hge, hlt⟩ := D.forward
  obtain ⟨n', h', hle⟩ := hge π hπ c₀.idx (by simp [Cursor.rootAt, hc₀])
  refine ⟨c₀.idx, n', by simp [Cursor.rootAt, hc₀], h', hle, ?_⟩
  rintro rfl
  rw [Cursor.proj_nil] at hc₀
  cases hc₀
  rw [Cursor.rootAt_nil] at h'
  cases h'
  exact hlt

end SoCal
