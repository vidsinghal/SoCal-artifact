/-
`MaxIdx` facts and lem:front-witness.
-/
import SoCal.Results.Cursor

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem Store.maxIdx_cons (e : Event) (S : Store) (ρ : Pos) :
    Store.maxIdx (e :: S) ρ =
      if e.1.pos = ρ then max (e.1.idx : ℤ) (Store.maxIdx S ρ) else Store.maxIdx S ρ := by
  unfold Store.maxIdx
  by_cases h : e.1.pos = ρ <;> simp [List.filterMap_cons, h]

theorem Store.mem_domAt_cons {e : Event} {S : Store} {ρ : Pos} {i : ℕ} :
    i ∈ Store.domAt (e :: S) ρ ↔ (e.1 = ⟨ρ, i⟩ ∨ i ∈ Store.domAt S ρ) := by
  simp only [Store.domAt, Store.addrs, Set.mem_setOf_eq, List.mem_cons]
  constructor
  · rintro ⟨K, h | h⟩
    · left; rw [← h]
    · right; exact ⟨K, h⟩
  · rintro (h | ⟨K, h⟩)
    · exact ⟨e.2, Or.inl (by rw [← h])⟩
    · exact ⟨K, Or.inr h⟩

/-- Every written index at `ρ` is at most `MaxIdx(ρ, S)`, which is at least
`-1`; it is `-1` exactly where nothing is written at `ρ`, and otherwise a
written index. -/
theorem Store.maxIdx_spec (S : Store) (ρ : Pos) :
    (∀ i ∈ Store.domAt S ρ, (i : ℤ) ≤ Store.maxIdx S ρ) ∧ -1 ≤ Store.maxIdx S ρ ∧
    (Store.domAt S ρ = ∅ → Store.maxIdx S ρ = -1) ∧
    ((Store.domAt S ρ).Nonempty → ∃ i ∈ Store.domAt S ρ, (i : ℤ) = Store.maxIdx S ρ) := by
  induction S with
  | nil =>
    refine ⟨fun i hi => by simp [Store.domAt, Store.addrs] at hi, by simp [Store.maxIdx],
      fun _ => by simp [Store.maxIdx], fun ⟨i, hi⟩ => by simp [Store.domAt, Store.addrs] at hi⟩
  | cons e S ih =>
    obtain ⟨ih₁, ih₂, ih₃, ih₄⟩ := ih
    rw [Store.maxIdx_cons]
    by_cases he : e.1.pos = ρ
    · simp only [he, ite_true]
      refine ⟨fun i hi => ?_, le_max_of_le_right ih₂, fun h => ?_, fun _ => ?_⟩
      · rcases Store.mem_domAt_cons.1 hi with h | h
        · rw [h]; exact le_max_left _ _
        · exact le_max_of_le_right (ih₁ i h)
      · have : e.1.idx ∈ Store.domAt (e :: S) ρ :=
          Store.mem_domAt_cons.2 (Or.inl (by rw [← he]))
        rw [h] at this; simp at this
      · by_cases hS : (Store.domAt S ρ).Nonempty
        · obtain ⟨i, hi, hie⟩ := ih₄ hS
          rcases le_total (e.1.idx : ℤ) (Store.maxIdx S ρ) with hle | hle
          · exact ⟨i, Store.mem_domAt_cons.2 (Or.inr hi), by rw [max_eq_right hle, hie]⟩
          · exact ⟨e.1.idx, Store.mem_domAt_cons.2 (Or.inl (by rw [← he])), by rw [max_eq_left hle]⟩
        · have h3 := ih₃ (Set.not_nonempty_iff_eq_empty.1 hS)
          refine ⟨e.1.idx, Store.mem_domAt_cons.2 (Or.inl (by rw [← he])), ?_⟩
          rw [h3, max_eq_left (by omega)]
    · simp only [he, ite_false]
      have hdom : ∀ i, i ∈ Store.domAt (e :: S) ρ ↔ i ∈ Store.domAt S ρ := by
        intro i
        rw [Store.mem_domAt_cons]
        constructor
        · rintro (h | h)
          · exact absurd (by rw [h]) he
          · exact h
        · exact Or.inr
      refine ⟨fun i hi => ih₁ i ((hdom i).1 hi), ih₂, fun h => ih₃ ?_, fun h => ?_⟩
      · ext i; rw [← hdom i, h]
      · obtain ⟨i, hi⟩ := h
        obtain ⟨j, hj, hje⟩ := ih₄ ⟨i, (hdom i).1 hi⟩
        exact ⟨j, (hdom j).2 hj, hje⟩

/-- A consumable member is not pending (clauses 4 and 5(a)): its root cell is
written, a pending member's is not. -/
theorem not_mem_N_of_mem_U {S : Store} {M : MEnv} (hM : MEnv.WF DD Θ M) {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} (hnur : SWFNursery DD Θ N M S)
    (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S) {l : Loc} (hU : l ∈ U) : l ∉ N := by
  intro hN
  obtain ⟨c, hc, hw, -⟩ := hwalk l hU
  obtain ⟨c', hc', hnw⟩ := hnur l hN
  obtain rfl := MRes.functional hM hc hc'
  exact hnw hw

/-- lem:front-witness (Ancestor allocation entry bounds a position's written
indices). Under `⊢data` and the write-log condition, assuming exactly clauses
5(a), 5(b) and 11 and item 2 of allocation well-formedness: if `A(R.π)` is a
location, there are `π = π₀.π₁` and `E = A(R.π₀)` with
`front(E)(π₁) > MaxIdx(R.π, S)`. (`hAwf`: `A`'s families are total on
their region's paths.) -/
theorem lem_front_witness (_hwf : WfDecl DD) {S : Store} {M : MEnv}
    (_hlog : WriteLog (AllocPos DD Θ M) S) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (hAwf : AEnv.WF DD Θ A)
    (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S) (hcover : SWFClaimsCover DD Θ Sg C A N U M S)
    (hmf : SWFMemberFront DD Θ Sg C A N U M S)
    (hentry : ∀ ρ ∈ AEnv.positions DD Θ A, ∀ E : Loc, AObs DD Θ A ρ (.loc E) → MDef DD Θ M E ∧
      (E ∉ N → ∀ c τ, MRes DD Θ M E c → PosTy DD Θ ρ τ →
        (∃ c', Nonempty (VWF DD S ρ c τ c')) ∨ c.idx ∉ S.domAt ρ) ∧
      (E ∈ N → ∀ c, MRes DD Θ M E c → (c.idx : ℤ) > S.maxIdx ρ))
    {R : Region} {π : Path} {E₀ : Loc} (hE₀ : AObs DD Θ A ⟨R, π⟩ (.loc E₀)) :
    ∃ π₀ π₁ E, π = π₀ ++ π₁ ∧ AObs DD Θ A ⟨R, π₀⟩ (.loc E) ∧
      ((front DD Θ S M N E).ix π₁ : ℤ) > S.maxIdx ⟨R, π⟩ ∧
      ((front DD Θ S M N E).rootAt π₁).isSome ∧ MDef DD Θ M E := by
  obtain ⟨hmax₁, hmax₂, hmax₃, hmax₄⟩ := Store.maxIdx_spec S ⟨R, π⟩
  by_cases hemp : (S.domAt ⟨R, π⟩).Nonempty
  · obtain ⟨m, hm, hme⟩ := hmax₄ hemp
    -- the position is allocated (item 2 resolves the entry there)
    have hpos : (⟨R, π⟩ : Pos) ∈ AEnv.positions DD Θ A := by
      obtain ⟨hrp, hA | ⟨F, L, hF, -, -⟩⟩ := hE₀
      · exact absurd hA.2 (by simp)
      · exact ⟨by simp [hF], hrp⟩
    obtain ⟨⟨cE, hcE⟩, -, -⟩ := hentry _ hpos E₀ hE₀
    have halloc : (⟨R, π⟩ : Pos) ∈ AllocPos DD Θ M := by
      obtain ⟨hrp, hA | ⟨F, L, hF, hL, hE⟩⟩ := hE₀
      · exact absurd hA.2 (by simp)
      · simp only [Obs.loc.injEq] at hE
        subst hE
        exact ⟨L, cE, hcE⟩
    -- 5(b): a consumable member's traversal covers the cell `m`
    obtain ⟨lw, hlw, πw', τw, hτw, hπw', hρ, hle, hlt⟩ := hcover _ halloc m hm
    -- the entry at the member's own position is a location (families are total)
    obtain ⟨⟨τR, hR, hπ⟩, hA | ⟨F, L, hF, hL, hE⟩⟩ := hE₀
    · exact absurd hA.2 (by simp)
    have hpath : π = lw.pos.path ++ πw' := by
      have := congrArg Pos.path hρ; simpa [Pos.extend] using this
    have hreg : lw.pos.region = R := by
      have := congrArg Pos.region hρ; simp [Pos.extend] at this; exact this.symm
    obtain ⟨τR', hR', hdom⟩ := hAwf R F hF
    rw [hR] at hR'
    cases hR'
    rw [hpath] at hπ
    obtain ⟨τp, hτp, -⟩ := hπ.split
    have hFw : (F lw.pos.path).isSome := (hdom _).2 hτp.pathOf
    obtain ⟨Lw, hLw⟩ := Option.isSome_iff_exists.1 hFw
    have hAw : AObs DD Θ A ⟨R, lw.pos.path⟩ (.loc ⟨Lw, ⟨R, lw.pos.path⟩⟩) :=
      ⟨⟨τR, hR, hτp.pathOf⟩, Or.inr ⟨F, Lw, hF, hLw, rfl⟩⟩
    -- clause 11 at the member's position, at its `U` case
    obtain ⟨cw, hcw, -⟩ := hwalk lw hlw
    have hlwpos : lw = ⟨lw.atom, ⟨R, lw.pos.path⟩⟩ := by rw [← hreg]
    have h11 := hmf ⟨R, lw.pos.path⟩ _ hAw lw.atom (Or.inr (hlwpos ▸ hlw)) (hlwpos ▸ ⟨cw, hcw⟩)
      τw πw' (by rw [← hreg]; exact hτw) hπw' (endOf DD Θ S M lw) (Or.inr ⟨hlwpos ▸ hlw, by rw [← hlwpos]⟩)
    refine ⟨lw.pos.path, πw', _, hpath, hAw, ?_⟩
    have : m < (front DD Θ S M N ⟨Lw, ⟨R, lw.pos.path⟩⟩).ix πw' := lt_of_lt_of_le hlt h11
    refine ⟨by rw [← hme]; exact_mod_cast this, ?_, (hentry ⟨R, lw.pos.path⟩ ⟨by simp [hF], ⟨τR, hR, hτp.pathOf⟩⟩ _ hAw).1⟩
    -- the index exceeds `m ≥ 0`, so it is not `ix`'s default: the projection is defined
    unfold Cursor.ix at this
    cases h : (front DD Θ S M N ⟨Lw, ⟨R, lw.pos.path⟩⟩).rootAt πw' with
    | none => rw [h] at this; simp at this
    | some _ => rfl
  · have h := hmax₃ (Set.not_nonempty_iff_eq_empty.1 hemp)
    have hposE : (⟨R, π⟩ : Pos) ∈ AEnv.positions DD Θ A := by
      obtain ⟨hrp, hA | ⟨F, L, hF, -, -⟩⟩ := hE₀
      · exact absurd hA.2 (by simp)
      · exact ⟨by simp [hF], hrp⟩
    refine ⟨π, [], E₀, by simp, hE₀, ?_, by simp [Cursor.rootAt, Cursor.proj_nil], (hentry _ hposE _ hE₀).1⟩
    rw [h]
    have : (0 : ℤ) ≤ ((front DD Θ S M N E₀).ix [] : ℤ) := Int.natCast_nonneg _
    omega

end SoCal
