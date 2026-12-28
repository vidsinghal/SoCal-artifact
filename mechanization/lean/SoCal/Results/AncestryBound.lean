/-
lem:ancestry-bound (Construction ancestry bounds cursor indices).
-/
import SoCal.Results.ChainForward
import SoCal.Results.Resolve

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-- A predecessor chain, read from its far end, is a position chain. -/
theorem PredChain.reverse_posChain {C : CEnv} {ρ : Pos} {ls : List Atom} {Lx : Atom}
    (h : PredChain C ρ ls Lx) : PosChain (IsSucc C) ρ ls.reverse := by
  obtain ⟨hhd, hs⟩ := h
  refine ⟨by rintro h; simp_all, fun i hi => ?_⟩
  simp only [List.length_reverse] at hi
  have hsi := hs (ls.length - 2 - i) (by omega)
  simp only [List.getElem_reverse]
  have hrl := List.length_reverse (as := ls)
  convert hsi using 3 <;> omega

/-- The two ends of a predecessor chain, as the ends of its reversal. -/
theorem PredChain.reverse_ends {C : CEnv} {ρ : Pos} {ls : List Atom} {Lx Ln : Atom}
    (h : PredChain C ρ ls Lx) (hlast : ls.getLast? = some Ln) :
    ∃ (h₀ : 0 < ls.reverse.length), ls.reverse[0] = Ln ∧
      ls.reverse[ls.reverse.length - 1]'(by omega) = Lx := by
  obtain ⟨hhd, -⟩ := h
  obtain ⟨tl, rfl⟩ : ∃ tl, ls = Lx :: tl := by
    cases ls with
    | nil => simp at hhd
    | cons a tl => simp only [List.head?_cons, Option.some.injEq] at hhd; exact ⟨tl, by rw [hhd]⟩
  refine ⟨by simp, ?_, ?_⟩
  · have : (Lx :: tl).reverse.head? = some Ln := by rw [List.head?_reverse]; exact hlast
    rw [List.head?_eq_getElem?] at this
    simpa using this
  · simp [List.getElem_append_right]

/-- lem:ancestry-bound. With `S` a write log at `AllocatedPositions(M)` and
`Σ;C;A;N;U ⊢wf M;S`, `M` resolving at `L_x^{R.π}` and at a construction
ancestor `L_y^{R.π₀}` of it, `π = π₀.π₁`: the projection of `M(L_y)` at `π₁`
is a cursor whose root index is at or below `M(L_x)`'s. (`⊢wfdecl` is not
needed and is dropped.) -/
theorem lem_ancestry_bound {S : Store} {M : MEnv} (hlog : WriteLog (AllocPos DD Θ M) S)
    {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} (hswf : StoreWF DD Θ Sg C A N U M S)
    (hM : MEnv.WF DD Θ M) {lx ly : Loc} (hanc : ConstrAncestor C ly lx) {π₁ : Path}
    (hπ : lx.pos.path = ly.pos.path ++ π₁) {cx cy : Cursor} (hcx : MRes DD Θ M lx cx)
    (hcy : MRes DD Θ M ly cy) : ∃ c₁, cy.proj π₁ = some c₁ ∧ c₁.idx ≤ cx.idx := by
  obtain ⟨ls, hpc, Ln, hlast, hcase⟩ := hanc
  have hcr : CReal DD Θ S C M := hswf.constraints
  have hrev := hpc.reverse_posChain
  obtain ⟨hlen, h₀, hl⟩ := hpc.reverse_ends hlast
  -- `M` resolves at the chain's far end: the first link names it as predecessor
  obtain ⟨cn, hcn⟩ : ∃ cn, MRes DD Θ M ⟨Ln, lx.pos⟩ cn := by
    by_cases h1 : ls.reverse.length = 1
    · have : Ln = lx.atom := by
        rw [← h₀, ← hl]; congr 1; omega
      rw [this]; exact ⟨cx, hcx⟩
    · have hent := (hrev.2 0 (by omega)).2
      rw [h₀] at hent
      rcases hent with ⟨K, hK⟩ | ⟨τ, hτ⟩ | ⟨K, k, t, hk⟩
      · exact (hcr _ _ hK).2.1 _ rfl
      · exact (hcr _ _ hτ).2.1 _ rfl
      · exact (hcr _ _ hk).2.1 _ rfl
  -- A: along the chain, the far end's root index is at or below `M(L_x)`'s
  have hA : cn.idx ≤ cx.idx := by
    obtain ⟨τR, τ, hR, hτ⟩ := MRes.posTy hcx
    have := (lem_chain_forward hlog.2 hcr hM).2 lx.pos ls.reverse hrev τ ⟨τR, hR, hτ⟩ [] (.nil _) 0
      (ls.reverse.length - 1) (Nat.zero_le _) (by omega) cn cx (by rw [h₀]; exact hcn)
      (by rw [hl]; exact hcx)
    simpa [Cursor.ix, Cursor.rootAt_nil] using this
  -- B: the prefix move, an equality of cursors
  rcases hcase with rfl | ⟨ha, hr, π₁', -, hp⟩
  · have : π₁ = [] := by simpa using hπ
    subst this
    obtain rfl := MRes.functional hM hcy hcn
    exact ⟨cy, rfl, hA⟩
  · have hπ₁ : π₁ = π₁' := by rw [hp] at hπ; exact (List.append_cancel_left hπ).symm
    subst hπ₁
    have hext : (⟨ly.atom, ly.pos.extend π₁⟩ : Loc) = ⟨Ln, lx.pos⟩ := by
      obtain ⟨Lx, ⟨R, πx⟩⟩ := lx; obtain ⟨Ly, ⟨R', πy⟩⟩ := ly
      simp only at ha hr hp ⊢
      subst ha hr; simp [Pos.extend, hp]
    exact ⟨cn, MRes.proj_of_extend hM hcy (by rw [hext]; exact hcn), hA⟩

end SoCal
