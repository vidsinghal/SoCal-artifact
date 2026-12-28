/-
lem:vwf-interval (A value's tag extent is an interval).
-/
import SoCal.Results.DeepExtent

namespace SoCal

variable {DD : Decls}

/-- lem:vwf-interval. Under write-once, for a derivable
`S ⊢^ρ_val c : τ ⇝ c'` with root indices `i` and `e`, every index in `[i, e)` is
written at `ρ`. It is lem:deep-extent's item 2 at the empty path. -/
theorem lem_vwf_interval {S : Store} (hS : WriteOnce S) {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : ∀ n, c.idx ≤ n → n < c'.idx → n ∈ S.domAt ρ := by
  intro n h₁ h₂
  have e0 : ∀ c₀ : Cursor, c₀.ix [] = c₀.idx := fun c₀ => by simp [Cursor.ix, Cursor.rootAt_nil]
  have := (lem_deep_extent hS D [] (.nil _)).2.1 n (by rw [e0]; exact h₁) (by rw [e0]; exact h₂)
  simpa [Pos.extend] using this

end SoCal
