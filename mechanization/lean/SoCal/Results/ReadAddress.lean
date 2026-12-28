/-
Uses of VWF-Data at a read path (def:readdepth) and lem:read-address.
-/
import SoCal.Results.FrontWitness

namespace SoCal

variable {DD : Decls}

/-- A traversal, packed with its indices: a node of a traversal tree. -/
abbrev VNode (DD : Decls) (S : Store) := Σ ρ c τ c', VWF DD S ρ c τ c'

/-- The constructor a use of VWF-Data reads at its tag premise. -/
def VWF.con {S : Store} : {ρ : Pos} → {c : Cursor} → {τ : Ty} → {c' : Cursor} →
    VWF DD S ρ c τ c' → Con
  | _, _, _, _, .data _ _ _ _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => K

/-- A use's subderivation for its factored field `j` (1-based). -/
def VWF.facSub {S : Store} : {ρ : Pos} → {c : Cursor} → {τ : Ty} → {c' : Cursor} →
    VWF DD S ρ c τ c' → ℕ → Option (VNode DD S)
  | _, _, _, _, .data _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ fac _ _ _, j =>
    if h : 1 ≤ j ∧ j ≤ m then some ⟨_, _, _, _, fac ⟨j - 1, by omega⟩⟩ else none

/-- `N` is a use of VWF-Data in `D` whose read is at path `π` of `D`
(def:readdepth): the root use is at `ε`; a use at `π` in the subderivation for
factored field `j` is at `(K,j).π`; a use at `π` in a self-recursive
subderivation is again at `π`. -/
inductive VWF.UseAt {S : Store} : VNode DD S → VNode DD S → Path → Prop where
  | root (D : VNode DD S) : UseAt D D []
  | fac (N : VNode DD S) (π : Path) (ρ : Pos) (i : ℕ) (CF : Key → Option Cursor) (τ : Ty)
      (K : Con) (τs : List Ty) (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor)
      (f : Fin (p + 1) → Cursor) (hc hread hK hm hp hd₀ hcj fac hd hf₀ self) (j : Fin m) :
      UseAt ⟨_, _, _, _, fac j⟩ N π →
      UseAt ⟨_, _, _, _, VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀
        self⟩ N (⟨K, j.1 + 1⟩ :: π)
  | self (N : VNode DD S) (π : Path) (ρ : Pos) (i : ℕ) (CF : Key → Option Cursor) (τ : Ty)
      (K : Con) (τs : List Ty) (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor)
      (f : Fin (p + 1) → Cursor) (hc hread hK hm hp hd₀ hcj fac hd hf₀ self) (k : Fin p) :
      UseAt ⟨_, _, _, _, self k⟩ N π →
      UseAt ⟨_, _, _, _, VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀
        self⟩ N π

/-- A read of `D` at path `π`: the tag read of a use of `D` at `π`. -/
def VWF.ReadAt {S : Store} (D : VNode DD S) (a : Addr) (π : Path) : Prop :=
  ∃ N, VWF.UseAt D N π ∧ a = N.2.2.2.2.rootCell DD

/-- lem:read-address (Parent constructor of a nested read). If a traversal has
a read at `π_a.(K,j).π_b`, it contains a use `N` whose own tag read is at
`π_a`, whose tag premise reads `K`, and whose subderivation for factored field
`j` contains the read (at `π_b` within it). That read is not `N`'s own, being
at a strictly longer path. -/
theorem lem_read_address {S : Store} (_hS : WriteOnce S) :
    ∀ (D : VNode DD S) (a : Addr) (πa πb : Path) (K : Con) (j : ℕ),
      VWF.ReadAt D a (πa ++ ⟨K, j⟩ :: πb) →
      ∃ N, VWF.UseAt D N πa ∧ N.2.2.2.2.con = K ∧
        ∃ Nj, N.2.2.2.2.facSub j = some Nj ∧ VWF.ReadAt Nj a πb ∧
          πa ≠ πa ++ ⟨K, j⟩ :: πb := by
  intro D a πa πb K j ⟨N₀, hU, ha⟩
  -- generalize the path and induct on the use relation
  generalize hπ : πa ++ ⟨K, j⟩ :: πb = π at hU
  revert ha
  induction hU generalizing πa with
  | root D =>
    exact absurd hπ (by simp)
  | fac N π ρ i CF τ K' τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j' hU ih =>
    intro ha
    cases πa with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Key.mk.injEq] at hπ
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hπ
      refine ⟨_, VWF.UseAt.root _, rfl, _, ?_, ⟨N, hU, ha⟩, by simp⟩
      simp only [VWF.facSub]
      rw [dif_pos ⟨by omega, by omega⟩]
      simp
    | cons κ πa' =>
      simp only [List.cons_append, List.cons.injEq] at hπ
      obtain ⟨rfl, hπ'⟩ := hπ
      obtain ⟨Nr, hUr, hK', Nj, hNj, hread', hne⟩ := ih πa' hπ' ha
      exact ⟨Nr, .fac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hUr, hK', Nj, hNj, hread',
        by simpa using hne⟩
  | self N π ρ i CF τ K' τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k hU ih =>
    intro ha
    obtain ⟨Nr, hUr, hK', Nj, hNj, hread', hne⟩ := ih πa hπ ha
    exact ⟨Nr, .self _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hUr, hK', Nj, hNj, hread',
      hne⟩

end SoCal
