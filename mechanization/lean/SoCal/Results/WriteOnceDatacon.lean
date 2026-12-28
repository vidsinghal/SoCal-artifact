/-
lem:writeonce-datacon: pending locations remain unwritten after construction.
-/
import SoCal.Results.EntryFollows

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A position chain of `advanceField` links starting at the head of a
sequence `seq 0, seq 1, …, seq m` follows it: every link out of `seq j`
(`j < m`) is the sequence's own, by clause 6's uniqueness conjunct, and no
`advanceField` link leaves `seq m`. -/
theorem posChain_follows {C : CEnv} {N : LocSet} {ρ : Pos}
    (huniq : ∀ lx ∈ N, ∀ l₁ l₂ le₁ le₂, C l₁ = some le₁ → C l₂ = some le₂ →
      le₁.pred = some lx → le₂.pred = some lx → l₁ = l₂)
    (seq : ℕ → Atom) (m : ℕ) (hmem : ∀ j ≤ m, (⟨seq j, ρ⟩ : Loc) ∈ N)
    (hnext : ∀ j < m, ∃ le, C ⟨seq (j + 1), ρ⟩ = some le ∧ le.pred = some ⟨seq j, ρ⟩)
    (hend : ∀ l₁ le, C l₁ = some le → le.pred = some ⟨seq m, ρ⟩ → ¬ le.IsAdvField)
    {ls : List Atom} (hpc : PosChain (fun l' l => ∃ K k t, C l' = some (.advField l K k t)) ρ ls)
    (hhead : ls.head? = some (seq 0)) : ∀ i (h : i < ls.length), i ≤ m ∧ ls[i] = seq i := by
  intro i
  induction i with
  | zero =>
    intro h
    refine ⟨Nat.zero_le _, ?_⟩
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h] at hhead
    exact Option.some.inj hhead
  | succ i ih =>
    intro h
    obtain ⟨him, hi⟩ := ih (by omega)
    obtain ⟨K, k, t, hC⟩ := hpc.2 i h
    rw [hi] at hC
    rcases Nat.lt_or_ge i m with hlt | hge
    · obtain ⟨le, hle, hp⟩ := hnext i hlt
      have := huniq _ (hmem i him) _ _ _ _ hC hle (by simp [LocExpr.pred]) hp
      simp only [Loc.mk.injEq, and_true] at this
      exact ⟨by omega, this⟩
    · have him' : i = m := by omega
      subst him'
      exact absurd trivial (hend _ _ hC (by simp [LocExpr.pred]))

/-- lem:writeonce-datacon (Pending locations remain unwritten after
construction). At a T-DataConstructor instance at destination `L^{R.π}` whose
inputs are a configuration's with `Σ;C;A;N;U ⊢wf M;S` (and `M` of its sort),
with `c = M(L^{R.π})` and `S⁺ = S ++ [(R.π[c(ε)], K)]`: every member of the
output `N'` is resolved by `M`, and its root address is absent from
`addrs(S⁺)`. The write-log condition on `S` is unused and dropped (stronger). -/
theorem lem_writeonce_datacon {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv} {S : Store}
    (hM : MEnv.WF DD Θ M) (hS : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {c₀ : Cursor} (hc₀ : MRes DD Θ M ⟨L, ρ⟩ c₀) :
    ∀ x ∈ N', ∃ c, MRes DD Θ M x c ∧ (⟨x.pos, c.idx⟩ : Addr) ∉ Store.addrs (S ++ [(⟨ρ, c₀.idx⟩, K)]) := by
  cases D with
  | tData _ _ _ _ _ _ _ _ _ _ τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself =>
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_exists, not_and] at hx
    obtain ⟨⟨⟨hxN, hx0⟩, hx1⟩, -⟩ := hx
    obtain ⟨c, hc, hcS⟩ := hS.nursery x hxN
    refine ⟨c, hc, fun hmem => ?_⟩
    obtain ⟨K', hK'⟩ := hmem
    rcases List.mem_append.1 hK' with h | h
    · exact hcS ⟨K', h⟩
    simp only [List.mem_singleton, Prod.mk.injEq, Addr.mk.injEq] at h
    obtain ⟨⟨hpos, hidx⟩, -⟩ := h
    -- `x` stands at the destination's position with the same root index
    obtain ⟨Lx, xp⟩ := x
    simp only at hpos hidx hx0 hx1 hxN hc
    subst hpos
    obtain ⟨hch₁, hch₂, hch₃⟩ := hS.chains
    have hmf := numFactored_le τs τ
    obtain ⟨lsc, hpc, hends⟩ := (hch₁ Lx L xp hxN hN ⟨c, hc⟩ ⟨c₀, hc₀⟩).1
      (by rw [MGet_eq hM hc, MGet_eq hM hc₀]; exact hidx)
    -- the chain's two ends
    have hL : lsc.head? = some L ∨ lsc.getLast? = some L := by
      have : some L ∈ ({lsc.head?, lsc.getLast?} : Set (Option Atom)) := hends ▸ (by simp)
      simpa [eq_comm] using this
    have hX : lsc.head? = some Lx ∨ lsc.getLast? = some Lx := by
      have : some Lx ∈ ({lsc.head?, lsc.getLast?} : Set (Option Atom)) := hends ▸ (by simp)
      simpa [eq_comm] using this
    have hne : Lx ≠ L := fun e => hx0 (by rw [e])
    -- no `advanceField` link arrives at the destination
    have hlast : lsc.getLast? ≠ some L := by
      intro hl
      have hlen : 0 < lsc.length := List.length_pos_of_ne_nil hpc.1
      rcases Nat.lt_or_ge 1 lsc.length with h2 | h1
      · obtain ⟨K₁, k₁, t₁, hC⟩ := hpc.2 (lsc.length - 2) (by omega)
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
        have e : lsc.length - 2 + 1 = lsc.length - 1 := by omega
        simp only [e] at hC
        rw [Option.some.inj hl] at hC
        exact hlink ⟨_, hC, trivial⟩
      · -- a one-element chain: its two ends coincide
        have hh : lsc.head? = lsc.getLast? := by
          obtain ⟨a, rfl⟩ : ∃ a, lsc = [a] := by
            match lsc, hlen, h1 with
            | [a], _, _ => exact ⟨a, rfl⟩
          rfl
        rcases hX with h | h
        · exact hne (Option.some.inj ((h.symm.trans hh).trans hl))
        · exact hne (Option.some.inj (h.symm.trans hl))
    have hhead : lsc.head? = some L := hL.resolve_right hlast
    have hxl : lsc.getLast? = some Lx := hX.resolve_left (fun h => hne (Option.some.inj (h.symm.trans hhead)))
    -- the chain follows the rule's own field-link locations
    have hfollow := posChain_follows hch₂ ls (numFactored τs τ)
      (fun j hj => by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [hl₀]; exact hN
        · exact hNchain j hj0 hj)
      (fun j hj => by
        obtain ⟨τj, hτj⟩ : ∃ τj, τs[j]? = some τj := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        refine ⟨_, hfac (j + 1) (by omega) (by omega) τj (by simpa using hτj), ?_⟩
        simp [LocExpr.pred])
      (fun l₁ le hle hp => by
        rcases Nat.eq_zero_or_pos (τs.length - numFactored τs τ) with hp0 | hp0
        · obtain ⟨hobs, hmemN⟩ := hAentry.2 hp0
          exact absurd ⟨l₁, le, hle, hp⟩ (hch₃ xp _ hobs hmemN)
        · have := hch₂ _ (by
              rcases Nat.eq_zero_or_pos (numFactored τs τ) with hm0 | hm0
              · rw [hm0, hl₀]; exact hN
              · exact hNchain _ hm0 le_rfl) _ _ _ _ hle (htags hp0) hp (by simp [LocExpr.pred])
          subst this
          rw [htags hp0] at hle
          cases hle
          simp [LocExpr.IsAdvField])
      hpc (by rw [hl₀]; exact hhead)
    have hlen : 0 < lsc.length := List.length_pos_of_ne_nil hpc.1
    obtain ⟨hjm, hj⟩ := hfollow (lsc.length - 1) (by omega)
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hxl
    rw [Option.some.inj hxl] at hj
    rcases Nat.eq_zero_or_pos (lsc.length - 1) with h0 | h0
    · rw [h0, hl₀] at hj; exact hne hj
    · exact hx1 _ h0 hjm (by rw [hj])

end SoCal
