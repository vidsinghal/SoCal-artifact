/-
lem:chain-dense (write coverage of a location chain).
-/
import SoCal.Results.DeepExtent

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-- lem:chain-dense. Let `S` be write-once and `S ⊢cr C; M` (clause
swf:constraints). Let `L_0, …, L_m` and `L'_0, …, L'_r` stand at one position
`ρ`, with `C(L_j) = advanceField L_{j-1} (K,j) beyond t_j` (`1 ≤ j ≤ m`),
`C(L'_0) = advanceTags L_m for K`, and `C(L'_k) = after τ@L'_{k-1}`
(`1 ≤ k ≤ r`). With `i` the root index of `M(L_0)` (any resolution of it):
(1) every `M(L_j)` has root index `i`; (2) `M(L'_0)` has root index `i + 1`;
(3) the root indices of `M(L'_k)` strictly increase in `k`; (4) every index from
`i + 1` inclusive to the root index of `M(L'_r)` exclusive is written in
`S(ρ)`. -/
theorem lem_chain_dense {S : Store} (hS : WriteOnce S) {C : CEnv} {M : MEnv}
    (hcr : CReal DD Θ S C M) (hMwf : MEnv.WF DD Θ M) {ρ : Pos} {K : Con} {τ : Ty} {m r : ℕ} {ls ls' : ℕ → Atom}
    (hfac : ∀ j, 1 ≤ j → j ≤ m → ∃ t, C ⟨ls j, ρ⟩ = some (.advField ⟨ls (j - 1), ρ⟩ K j t))
    (htag : C ⟨ls' 0, ρ⟩ = some (.advTags ⟨ls m, ρ⟩ K))
    (hafter : ∀ k, 1 ≤ k → k ≤ r → C ⟨ls' k, ρ⟩ = some (.after ⟨τ, ⟨ls' (k - 1), ρ⟩⟩)) :
    (∀ j ≤ m, ∀ c₀ c, MRes DD Θ M ⟨ls 0, ρ⟩ c₀ → MRes DD Θ M ⟨ls j, ρ⟩ c → c.idx = c₀.idx) ∧
    (∀ c₀ c, MRes DD Θ M ⟨ls 0, ρ⟩ c₀ → MRes DD Θ M ⟨ls' 0, ρ⟩ c → c.idx = c₀.idx + 1) ∧
    (∀ k < r, ∀ c c', MRes DD Θ M ⟨ls' k, ρ⟩ c → MRes DD Θ M ⟨ls' (k + 1), ρ⟩ c' → c.idx < c'.idx) ∧
    (∀ c₀ c, MRes DD Θ M ⟨ls 0, ρ⟩ c₀ → MRes DD Θ M ⟨ls' r, ρ⟩ c →
      ∀ n, c₀.idx + 1 ≤ n → n < c.idx → n ∈ S.domAt ρ) := by
  -- item 1: the advanceField branch replaces a field entry and keeps the root
  have item1 : ∀ j ≤ m, ∀ c₀ c, MRes DD Θ M ⟨ls 0, ρ⟩ c₀ → MRes DD Θ M ⟨ls j, ρ⟩ c → c.idx = c₀.idx := by
    intro j
    induction j with
    | zero => intro _ c₀ c h₀ h; rw [MRes.functional hMwf h₀ h]
    | succ j ih =>
      intro hj c₀ c h₀ h
      obtain ⟨t, hC⟩ := hfac (j + 1) (by omega) hj
      simp only [Nat.add_sub_cancel] at hC
      obtain ⟨cp, hcp⟩ := (hcr _ _ hC).2.1 _ rfl
      obtain ⟨cK, g, -, -, rfl⟩ := ((hcr _ _ hC).2.2.2.2.2 _ K (j + 1) t rfl).2 c cp h hcp
      rw [Cursor.idx_replace]; exact ih (by omega) c₀ cp h₀ hcp
  -- item 2: the advanceTags branch raises the root index by one
  have item2 : ∀ c₀ c, MRes DD Θ M ⟨ls 0, ρ⟩ c₀ → MRes DD Θ M ⟨ls' 0, ρ⟩ c → c.idx = c₀.idx + 1 := by
    intro c₀ c h₀ h
    obtain ⟨cm, hcm⟩ := (hcr _ _ htag).2.1 _ rfl
    have e := ((hcr _ _ htag).2.2.2.1 _ K rfl).2 c cm h hcm
    rw [e, Cursor.idx_tagNext, item1 m le_rfl c₀ cm h₀ hcm]
  -- the after branch: a traversal from `M(L'_k)` to `M(L'_{k+1})`
  have trav : ∀ k < r, ∀ c c', MRes DD Θ M ⟨ls' k, ρ⟩ c → MRes DD Θ M ⟨ls' (k + 1), ρ⟩ c' →
      Nonempty (VWF DD S ρ c τ c') := by
    intro k hk c c' h h'
    have hC := hafter (k + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hC
    exact ((hcr _ _ hC).2.2.2.2.1 ⟨τ, ⟨ls' k, ρ⟩⟩ rfl).2 c' c h' h
  have item3 : ∀ k < r, ∀ c c', MRes DD Θ M ⟨ls' k, ρ⟩ c → MRes DD Θ M ⟨ls' (k + 1), ρ⟩ c' →
      c.idx < c'.idx := fun k hk c c' h h' =>
    let ⟨D⟩ := trav k hk c c' h h'; D.forward.2
  refine ⟨item1, item2, item3, ?_⟩
  -- item 4: the traversals' root intervals abut, each covered at `ε` (lem:deep-extent)
  intro c₀ c h₀ h n hn₁ hn₂
  have cov : ∀ k ≤ r, ∀ c, MRes DD Θ M ⟨ls' k, ρ⟩ c → ∀ n, c₀.idx + 1 ≤ n → n < c.idx → n ∈ S.domAt ρ := by
    intro k
    induction k with
    | zero => intro _ c h n h₁ h₂; rw [item2 c₀ c h₀ h] at h₂; omega
    | succ k ih =>
      intro hk c' h' n h₁ h₂
      have hC := hafter (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at hC
      obtain ⟨c, hc⟩ := (hcr _ _ hC).2.1 _ rfl
      by_cases hn : n < c.idx
      · exact ih (by omega) c hc n h₁ hn
      · obtain ⟨D⟩ := trav k (by omega) c c' hc h'
        have := (lem_deep_extent hS D [] (.nil _)).2.1 n (by rw [Cursor.ix_nil]; omega)
          (by rw [Cursor.ix_nil]; exact h₂)
        rwa [Pos.extend_nil] at this
  exact cov r le_rfl c h n hn₁ hn₂

end SoCal
