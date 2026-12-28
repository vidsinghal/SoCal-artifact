/-
lem:creal-wellfounded (Constraint realization makes predecessor roots well
founded), its four items as stated. Item 3 reads the predecessor's position off
def:creal's patterns (`CReal.pred_pos`).
-/
import SoCal.Results.ChainForward
import SoCal.Results.ConstructorClaimBelow
import SoCal.Adequacy.Finite

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-- A type with a layout cursor has finitely many paths: the cursor is a
finite tree. -/
theorem IsCursor.pathOf_finite {τ : Ty} {c : Cursor} (h : IsCursor DD τ c) : {π | PathOf DD τ π}.Finite := by
  induction h with
  | mk τ i s fty hdom hty hsub ih =>
    have hfin : ∀ κ ∈ {κ | InFac DD τ κ}, {π | PathOf DD (fty κ) π}.Finite := by
      intro κ hκ
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 ((hdom κ).2 hκ)
      exact ih κ c' hc'
    refine Set.Finite.subset (({[]} : Set Path).toFinite.union
      (Set.Finite.biUnion (inFac_finite τ) fun κ hκ => (hfin κ hκ).image (List.cons κ))) ?_
    intro π hπ
    cases hπ with
    | nil => exact Or.inl rfl
    | cons _ τj κ π hf hty' hp =>
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 ((hdom κ).2 hf)
      have e : fty κ = τj := (hty κ c' hc').functional hty'
      exact Or.inr (Set.mem_biUnion hf ⟨π, by rw [e]; exact hp, rfl⟩)

/-- One successor link raises the index strictly at some path of the
position's type (the text's item 1, by form). -/
theorem IsSucc.ix_lt {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M) (hM : MEnv.WF DD Θ M) :
    ∀ l' l : Loc, IsSucc C l' l → ∀ τ, PosTy DD Θ l.pos τ →
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' → ∃ π, PathOf DD τ π ∧ c.ix π < c'.ix π := by
  intro l' l ⟨hpos, hform⟩ τ ⟨τR, hR, hτ⟩ c c' hc hc'
  have hcur : IsCursor DD τ c := MRes.isCursor hM hc hR hτ
  have e0 : ∀ c₀ : Cursor, c₀.ix [] = c₀.idx := fun c₀ => by simp [Cursor.ix, Cursor.rootAt_nil]
  rcases hform with ⟨K, hK⟩ | ⟨τ₀, hτ₀⟩ | ⟨K, k, t, hK⟩
  · -- advanceTags: the root index rises by one
    have := ((hcr l' _ hK).2.2.2.1 l K rfl).2 c' c hc' hc
    subst this
    refine ⟨[], .nil _, ?_⟩
    obtain ⟨i, s⟩ := c
    simp [Cursor.ix, Cursor.rootAt_nil, Cursor.tagNext, Cursor.idx]
  · -- after: lem:vwf-forward, strict at the empty path
    obtain ⟨D⟩ := ((hcr l' _ hτ₀).2.2.2.2.1 ⟨τ₀, l⟩ rfl).2 c' c hc' hc
    obtain ⟨n, n', hn, hn', -, hlt⟩ := lem_vwf_forward D [] (.nil _)
    refine ⟨[], .nil _, ?_⟩
    simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
    rw [e0, e0]; subst hn hn'; exact hlt rfl
  · -- advanceField: strict at the replaced key, the field's own traversal
    obtain ⟨cK, g, hcK, ⟨D⟩, rfl⟩ := ((hcr l' _ hK).2.2.2.2.2 l K k t rfl).2 c' c hc' hc
    cases hcur with
    | mk _ i s fty hdom hfty hsub =>
      have hs : s ⟨K, k⟩ = some cK := by simpa [Cursor.proj] using hcK
      have hin : InFac DD τ ⟨K, k⟩ := (hdom _).1 (by simp [hs])
      refine ⟨[⟨K, k⟩], .cons _ _ _ _ hin (hfty _ _ hs) (.nil _), ?_⟩
      rw [Cursor.ix_replace_self, Cursor.ix_sub hcK]
      obtain ⟨n, n', hn, hn', -, hlt⟩ := lem_vwf_forward D [] (.nil _)
      simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
      rw [e0, e0]; subst hn hn'; exact hlt rfl

/-- Items 1, 2 and 4 of lem:creal-wellfounded, and the rank's definedness
(`lem_creal_wellfounded` assembles all four). -/
theorem creal_wellfounded_rank {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M)
    (hM : MEnv.WF DD Θ M) :
    (∀ l, MDef DD Θ M l → ∃ τ, PosTy DD Θ l.pos τ ∧ {π | PathOf DD τ π}.Finite) ∧
    (∀ l' l, IsSucc C l' l → ∀ τ, PosTy DD Θ l.pos τ → ∀ P : Finset Path, (∀ π, π ∈ P ↔ PathOf DD τ π) →
      MDef DD Θ M l ∧ MDef DD Θ M l' ∧
        ∑ α ∈ P, (MGet DD Θ M l).ix α < ∑ α ∈ P, (MGet DD Θ M l').ix α) ∧
    (∀ (ρ : Pos) (n : ℕ) (ls : ℕ → Atom), 0 < n → ls n = ls 0 →
      ¬ ∀ i < n, IsSucc C ⟨ls (i + 1), ρ⟩ ⟨ls i, ρ⟩) ∧
    (∀ l l₁ l₂, ChainRoot C l l₁ → ChainRoot C l l₂ → l₁ = l₂) := by
  -- the rank is defined
  have hrank : ∀ l, MDef DD Θ M l → ∃ τ, PosTy DD Θ l.pos τ ∧ {π | PathOf DD τ π}.Finite := by
    rintro l ⟨c, hc⟩
    obtain ⟨τR, τ, hR, hτ⟩ := MRes.posTy hc
    exact ⟨τ, ⟨τR, hR, hτ⟩, (MRes.isCursor hM hc hR hτ).pathOf_finite⟩
  -- (1)
  have h1 : ∀ l' l, IsSucc C l' l → ∀ τ, PosTy DD Θ l.pos τ → ∀ P : Finset Path,
      (∀ π, π ∈ P ↔ PathOf DD τ π) → MDef DD Θ M l ∧ MDef DD Θ M l' ∧
        ∑ α ∈ P, (MGet DD Θ M l).ix α < ∑ α ∈ P, (MGet DD Θ M l').ix α := by
    intro l' l hs τ hτ P hP
    obtain ⟨le, hle, hpred⟩ : ∃ le, C l' = some le ∧ le.pred = some l := by
      rcases hs.2 with ⟨K, h⟩ | ⟨τ₀, h⟩ | ⟨K, k, t, h⟩ <;> exact ⟨_, h, rfl⟩
    have hdl : MDef DD Θ M l := (hcr l' le hle).2.1 l hpred
    have hdl' : MDef DD Θ M l' := (hcr l' le hle).1
    refine ⟨hdl, hdl', Finset.sum_lt_sum (fun π hπ => ?_) ?_⟩
    · exact IsSucc.ix_le hcr hM l' l hs τ hτ π ((hP π).1 hπ) _ _ (MGet_spec hdl) (MGet_spec hdl')
    · obtain ⟨π, hπ, hlt⟩ := IsSucc.ix_lt hcr hM l' l hs τ hτ _ _ (MGet_spec hdl) (MGet_spec hdl')
      exact ⟨π, (hP π).2 hπ, hlt⟩
  refine ⟨hrank, h1, fun ρ n ls hn hcyc hlinks => ?_, fun l l₁ l₂ h₁ h₂ => ChainRoot.functional h₁ h₂⟩
  -- (2): the rank rises along every link, and the cycle returns to where it began
  have hd0 : MDef DD Θ M ⟨ls 0, ρ⟩ := by
    obtain ⟨-, hf⟩ := hlinks 0 hn
    obtain ⟨le, hle, hpred⟩ : ∃ le, C ⟨ls (0 + 1), ρ⟩ = some le ∧ le.pred = some ⟨ls 0, ρ⟩ := by
      rcases hf with ⟨K, h⟩ | ⟨τ₀, h⟩ | ⟨K, k, t, h⟩ <;> exact ⟨_, h, rfl⟩
    exact (hcr _ le hle).2.1 _ hpred
  obtain ⟨τ, hτ, hfin⟩ := hrank _ hd0
  set P := hfin.toFinset with hPdef
  have hP : ∀ π, π ∈ P ↔ PathOf DD τ π := fun π => by simp [hPdef]
  let μ : ℕ → ℕ := fun i => ∑ α ∈ P, (MGet DD Θ M ⟨ls i, ρ⟩).ix α
  have hstep : ∀ i < n, μ i < μ (i + 1) := fun i hi => (h1 _ _ (hlinks i hi) τ hτ P hP).2.2
  have hgrow : ∀ i ≤ n, μ 0 + i ≤ μ i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih => intro hi; have := hstep i (by omega); have := ih (by omega); omega
  have hμn : μ n = μ 0 := by simp only [μ, hcyc]
  have := hgrow n le_rfl
  omega


/-- A recorded predecessor stands at its key's own position: def:creal's
patterns, as `CReal` reads them. -/
theorem CReal.pred_pos {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M) :
    ∀ l le l', C l = some le → le.pred = some l' → l'.pos = l.pos := by
  intro l le l' hl hp
  obtain ⟨-, -, -, h4, h5, h6⟩ := hcr l le hl
  cases le with
  | start R τ => simp [LocExpr.pred] at hp
  | advTags p K => simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact (h4 _ _ rfl).1
  | after t => simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact (h5 _ rfl).1
  | advField p K j t => simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact (h6 _ _ _ _ rfl).1

/-- lem:creal-wellfounded, item 3: the chain root is defined wherever `M` is.
The backward reading along `advanceField` entries stays at the position
(`CReal.pred_pos`) and descends the rank of item 1. -/
theorem creal_chainRoot_total {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M)
    (hM : MEnv.WF DD Θ M) :
    ∀ l, MDef DD Θ M l → ∃ l₀, ChainRoot C l l₀ := by
  have hpos := hcr.pred_pos
  obtain ⟨hrank, h1, -, -⟩ := creal_wellfounded_rank hcr hM
  intro l hl
  obtain ⟨La, ρ⟩ := l
  obtain ⟨τ, hτ, hfin⟩ := hrank _ hl
  set P := hfin.toFinset with hPdef
  have hP : ∀ π, π ∈ P ↔ PathOf DD τ π := fun π => by simp [hPdef]
  let μ : Atom → ℕ := fun a => ∑ α ∈ P, (MGet DD Θ M ⟨a, ρ⟩).ix α
  suffices h : ∀ k a, μ a = k → MDef DD Θ M ⟨a, ρ⟩ → ∃ l₀, ChainRoot C ⟨a, ρ⟩ l₀ from h _ La rfl hl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk hd
    by_cases hf : InFieldLinks C ⟨a, ρ⟩
    · obtain ⟨le, hle, hadv⟩ := hf
      obtain ⟨p, K, j, t, rfl⟩ : ∃ p K j t, le = .advField p K j t := by
        cases le <;> simp [LocExpr.IsAdvField] at hadv; exact ⟨_, _, _, _, rfl⟩
      have hpp : p.pos = ρ := hpos _ _ _ hle rfl
      obtain ⟨pa, pρ⟩ := p
      simp only at hpp; subst hpp
      have hs : IsSucc C ⟨a, pρ⟩ ⟨pa, pρ⟩ := ⟨rfl, Or.inr (Or.inr ⟨K, j, t, hle⟩)⟩
      obtain ⟨hdp, -, hlt⟩ := h1 _ _ hs τ hτ P hP
      obtain ⟨r, hr₁, hr₂, k', ls, h0, hk', hlinks⟩ := ih (μ pa) (hk ▸ hlt) pa rfl hdp
      refine ⟨r, hr₁, hr₂, k' + 1, fun i => if i ≤ k' then ls i else a, by simp [h0], by simp, ?_⟩
      intro i hi1 hi2
      by_cases hik : i ≤ k'
      · have hi' : i - 1 ≤ k' := by omega
        simp only [hik, hi', ite_true]
        exact hlinks i hi1 hik
      · have hi : i = k' + 1 := by omega
        subst hi
        simp only [show ¬ (k' + 1 ≤ k') by omega, ite_false, Nat.add_sub_cancel, le_refl, ite_true, hk']
        exact ⟨K, j, t, hle⟩
    · exact ⟨⟨a, ρ⟩, rfl, hf, 0, fun _ => a, rfl, rfl, fun i h1 h2 => by omega⟩


/-- lem:creal-wellfounded, under `S ⊢cr C; M` with `M` of its sort (readings
list item 1).
- The rank `μ_ρ` is defined: where `M` is defined at `L^ρ`, the paths of `ρ`'s
  type are finite.
- (1) A recorded successor has the larger rank `Σ_α M(·)(α)`, the sum over any
  finite enumeration `P` of `paths(typeAt(τ_R, π))`.
- (2) No cycle of recorded predecessor edges at one position.
- (3) The chain root is defined wherever `M` is.
- (4) The chain root, where defined, is unique.
Write-once is not used and is dropped (stronger). -/
theorem lem_creal_wellfounded {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M)
    (hM : MEnv.WF DD Θ M) :
    (∀ l, MDef DD Θ M l → ∃ τ, PosTy DD Θ l.pos τ ∧ {π | PathOf DD τ π}.Finite) ∧
    (∀ l' l, IsSucc C l' l → ∀ τ, PosTy DD Θ l.pos τ → ∀ P : Finset Path, (∀ π, π ∈ P ↔ PathOf DD τ π) →
      MDef DD Θ M l ∧ MDef DD Θ M l' ∧
        ∑ α ∈ P, (MGet DD Θ M l).ix α < ∑ α ∈ P, (MGet DD Θ M l').ix α) ∧
    (∀ (ρ : Pos) (n : ℕ) (ls : ℕ → Atom), 0 < n → ls n = ls 0 →
      ¬ ∀ i < n, IsSucc C ⟨ls (i + 1), ρ⟩ ⟨ls i, ρ⟩) ∧
    (∀ l, MDef DD Θ M l → ∃ l₀, ChainRoot C l l₀) ∧
    (∀ l l₁ l₂, ChainRoot C l l₁ → ChainRoot C l l₂ → l₁ = l₂) := by
  obtain ⟨h0, h1, h2, h4⟩ := creal_wellfounded_rank hcr hM
  exact ⟨h0, h1, h2, creal_chainRoot_total hcr hM, h4⟩

end SoCal
