/-
Finite layout cursors for the verified checkers: a root index and a list of keyed
sub-cursors, interpreted as the production `Cursor` (whose sub-cursors are a function
of the key). The cursor operations of def:cursor-ops are computed on the finite form
and proved to commute with the interpretation; `IsCursor` and `IsZeroCursor` are
decided by a check with a soundness theorem.
-/
import SoCal.Examples.Exec.Decls

namespace SoCal.Exec

open SoCal

/-- A finite layout cursor. -/
inductive FCur where
  | mk (idx : ℕ) (subs : List (Key × FCur))
deriving Inhabited

mutual
/-- The production cursor a finite cursor denotes (the first entry at a key wins). -/
def FCur.toCursor : FCur → Cursor
  | .mk i subs => .mk i (FCur.subsFn subs)
/-- The sub-cursor function of a list of keyed entries. -/
def FCur.subsFn : List (Key × FCur) → Key → Option Cursor
  | [] => fun _ => none
  | (κ', c) :: rest => fun κ => if κ = κ' then some c.toCursor else FCur.subsFn rest κ
end

namespace FCur

def idx : FCur → ℕ
  | mk i _ => i

def subs : FCur → List (Key × FCur)
  | mk _ s => s

/-- The entry at a key. -/
def get (c : FCur) (κ : Key) : Option FCur := c.subs.lookup κ

def tagNext : FCur → FCur
  | mk i s => mk (i + 1) s

def replace : FCur → Key → FCur → FCur
  | mk i s, κ, g => mk i ((κ, g) :: s.filter (·.1 != κ))

def proj : FCur → Path → Option FCur
  | c, [] => some c
  | c, κ :: π => (c.get κ).bind fun c' => c'.proj π

theorem subsFn_eq : ∀ (s : List (Key × FCur)) (κ : Key),
    FCur.subsFn s κ = (s.lookup κ).map FCur.toCursor
  | [], κ => rfl
  | (κ', c) :: rest, κ => by
    simp only [FCur.subsFn, List.lookup]
    by_cases h : κ = κ'
    · subst h; simp
    · have : (κ == κ') = false := by simpa using h
      simp [h, this, subsFn_eq rest κ]

theorem toCursor_mk (i : ℕ) (s : List (Key × FCur)) :
    (FCur.mk i s).toCursor = .mk i (fun κ => (s.lookup κ).map FCur.toCursor) := by
  simp only [FCur.toCursor]; congr 1; funext κ; exact subsFn_eq s κ

theorem idx_toCursor (c : FCur) : c.toCursor.idx = c.idx := by
  cases c; simp [toCursor_mk, Cursor.idx, idx]

theorem tagNext_toCursor (c : FCur) : c.tagNext.toCursor = c.toCursor.tagNext := by
  cases c; simp [tagNext, toCursor_mk, Cursor.tagNext]

theorem lookup_filter_ne {s : List (Key × FCur)} {κ κ₀ : Key} (h : κ₀ ≠ κ) :
    (s.filter (·.1 != κ)).lookup κ₀ = s.lookup κ₀ := by
  induction s with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨κ', c⟩ := e
    by_cases h' : κ' = κ
    · subst h'
      have hne : (κ₀ == κ') = false := by simpa using h
      simp [List.filter, List.lookup, hne, ih]
    · have hk : (κ' != κ) = true := by simpa using h'
      simp only [List.filter, hk, List.lookup]
      split <;> simp_all

theorem replace_toCursor (c : FCur) (κ : Key) (g : FCur) :
    (c.replace κ g).toCursor = c.toCursor.replace κ g.toCursor := by
  cases c with
  | mk i s =>
    simp only [replace, toCursor_mk, Cursor.replace]
    congr 1; funext κ₀
    by_cases h : κ₀ = κ
    · subst h; simp [List.lookup]
    · have : (κ₀ == κ) = false := by simpa using h
      simp [List.lookup, this, Function.update_of_ne h, lookup_filter_ne h]

theorem proj_toCursor : ∀ (c : FCur) (π : Path), c.toCursor.proj π = (c.proj π).map FCur.toCursor
  | c, [] => by cases c; simp [Cursor.proj, proj]
  | mk i s, κ :: π => by
    simp only [toCursor_mk, Cursor.proj, proj, get, subs]
    cases h : s.lookup κ with
    | none => simp
    | some c' => simp [proj_toCursor c' π]

end FCur

variable (DD : Decls)

/-! ### Zero cursors and cursor shapes -/

/-- `zeroCursor(τ)` to depth `n`. -/
def zeroCur : ℕ → Ty → FCur
  | 0, _ => .mk 0 []
  | n + 1, τ => .mk 0 ((facKeys DD τ).filterMap fun κ =>
      (tofB DD κ.con κ.idx).map fun τj => (κ, zeroCur n τj))

/-- `c ∈ LayoutCursor(τ)`, checked to depth `n`: the entries stand exactly at the
factored keys of `τ`, each one a cursor of that field's type. -/
def isCursorB : ℕ → Ty → FCur → Bool
  | 0, _, _ => false
  | n + 1, τ, .mk _ s =>
      (facKeys DD τ).all (fun κ => (s.lookup κ).isSome) &&
      s.all fun e => facB DD τ e.1 &&
        match tofB DD e.1.con e.1.idx with
        | some τj => isCursorB n τj e.2
        | none => false

/-- `c = zeroCursor(τ)`, checked to depth `n`. -/
def isZeroB : ℕ → Ty → FCur → Bool
  | 0, _, _ => false
  | n + 1, τ, .mk i s =>
      i == 0 &&
      (facKeys DD τ).all (fun κ => (s.lookup κ).isSome) &&
      s.all fun e => facB DD τ e.1 &&
        match tofB DD e.1.con e.1.idx with
        | some τj => isZeroB n τj e.2
        | none => false

theorem lookup_mem {s : List (Key × FCur)} {κ : Key} {c : FCur} (h : s.lookup κ = some c) :
    (κ, c) ∈ s := by
  induction s with
  | nil => simp at h
  | cons e rest ih =>
    obtain ⟨κ', c'⟩ := e
    simp only [List.lookup] at h
    by_cases hk : κ = κ'
    · subst hk; simp at h; subst h; exact List.mem_cons_self
    · have : (κ == κ') = false := by simpa using hk
      simp [this] at h; exact List.mem_cons_of_mem _ (ih h)

theorem isCursor_of_isCursorB : ∀ (n : ℕ) (τ : Ty) (c : FCur),
    isCursorB DD n τ c = true → IsCursor DD τ c.toCursor
  | 0, _, _, h => by simp [isCursorB] at h
  | n + 1, τ, .mk i s, h => by
    simp only [isCursorB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hkeys, hall⟩ := h
    rw [FCur.toCursor_mk]
    refine IsCursor.mk τ i _ (fun κ => (tofB DD κ.con κ.idx).getD ⟨0⟩) ?_ ?_ ?_
    · intro κ
      simp only [Option.isSome_map]
      constructor
      · intro hs
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
        have := (hall _ (lookup_mem hc')).1
        exact (facB_iff DD).1 this
      · intro hf; exact hkeys κ ((mem_facKeys DD).2 hf)
    · intro κ c' hc'
      obtain ⟨c'', hc'', -⟩ := Option.map_eq_some_iff.1 hc'
      have h2 := (hall _ (lookup_mem hc'')).2
      split at h2
      · rename_i τj hτj
        simp only [hτj, Option.getD_some]
        exact (tofB_iff DD).1 hτj
      · simp at h2
    · intro κ c' hc'
      obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.1 hc'
      have h2 := (hall _ (lookup_mem hc'')).2
      split at h2
      · rename_i τj hτj
        simp only [hτj, Option.getD_some]
        exact isCursor_of_isCursorB n τj c'' h2
      · simp at h2

theorem isZero_of_isZeroB : ∀ (n : ℕ) (τ : Ty) (c : FCur),
    isZeroB DD n τ c = true → IsZeroCursor DD τ c.toCursor
  | 0, _, _, h => by simp [isZeroB] at h
  | n + 1, τ, .mk i s, h => by
    simp only [isZeroB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hi, hkeys⟩, hall⟩ := h
    subst hi
    rw [FCur.toCursor_mk]
    refine IsZeroCursor.mk τ _ (fun κ => (tofB DD κ.con κ.idx).getD ⟨0⟩) ?_ ?_ ?_
    · intro κ
      simp only [Option.isSome_map]
      constructor
      · intro hs
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
        exact (facB_iff DD).1 (hall _ (lookup_mem hc')).1
      · intro hf; exact hkeys κ ((mem_facKeys DD).2 hf)
    · intro κ c' hc'
      obtain ⟨c'', hc'', -⟩ := Option.map_eq_some_iff.1 hc'
      have h2 := (hall _ (lookup_mem hc'')).2
      split at h2
      · rename_i τj hτj
        simp only [hτj, Option.getD_some]
        exact (tofB_iff DD).1 hτj
      · simp at h2
    · intro κ c' hc'
      obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.1 hc'
      have h2 := (hall _ (lookup_mem hc'')).2
      split at h2
      · rename_i τj hτj
        simp only [hτj, Option.getD_some]
        exact isZero_of_isZeroB n τj c'' h2
      · simp at h2

end SoCal.Exec
