/-
lem:parta-shapes (classification of call-output written-index violations) and
lem:parta (call-output written-index bound), as stated.
-/
import SoCal.Results.ClaimBelow
import SoCal.Results.FrontWitness

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The written-index bound at `π` holds exactly when every written index of
`S(ρ_out.π)` is below `i_π` (def:storeview's `MaxIdx`). -/
theorem writtenIndexBound_iff {S : Store} {M : MEnv} {lout : Loc} {π : Path} :
    WrittenIndexBound DD Θ S M lout π ↔
      ∀ i ∈ S.domAt (lout.pos.extend π), i < (MGet DD Θ M lout).ix π := by
  obtain ⟨h₁, h₂, -, h₄⟩ := Store.maxIdx_spec S (lout.pos.extend π)
  unfold WrittenIndexBound
  constructor
  · intro h i hi
    have := h₁ i hi
    omega
  · intro h
    by_cases hne : (S.domAt (lout.pos.extend π)).Nonempty
    · obtain ⟨i, hi, hie⟩ := h₄ hne
      have := h i hi
      omega
    · have h3 := (Store.maxIdx_spec S (lout.pos.extend π)).2.2.1 (Set.not_nonempty_iff_eq_empty.1 hne)
      omega

/-- lem:parta-shapes. Under lem:call-safety's hypotheses, if the written-index
bound fails at some path of `τ`, there are a non-empty `π_b ∈ paths(τ)` and
`L_w^{ρ_out.π_b} ∈ U` whose root cell is written at an index at or above
`i_{π_b}` and carries the greatest stamp among the written cells of the
`S(ρ_out.π')` at or above `i_{π'}`. -/
theorem lem_parta_shapes (hwf : WfDecl DD) {S : Store} {M : MEnv} (hM : MEnv.WF DD Θ M)
    (hlog : WriteLog (AllocPos DD Θ M) S) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (hswf : StoreWF DD Θ Sg C A N U M S) {lout : Loc} {τR τ : Ty}
    (h1 : lout ∈ N) (h2 : AObs DD Θ A lout.pos (.loc lout))
    (h3 : Θ lout.pos.region = some τR ∧ TypeAt DD τR lout.pos.path τ)
    (h4 : ¬ InFieldLinks C lout)
    (h5 : ∀ πc, PathOf DD τ πc → πc ≠ [] →
      ¬ InFieldLinks C ⟨lout.atom, lout.pos.extend πc⟩ ∧ ¬ InSources C ⟨lout.atom, lout.pos.extend πc⟩)
    (h6 : ∀ π, PathOf DD τ π → π ≠ [] → ∀ l ∈ N, l.pos = lout.pos.extend π →
      l = ⟨lout.atom, lout.pos.extend π⟩)
    (hfail : ∃ π, PathOf DD τ π ∧ ¬ WrittenIndexBound DD Θ S M lout π) :
    ∃ πb, πb ≠ [] ∧ PathOf DD τ πb ∧ ∃ lw ∈ U, lw.pos = lout.pos.extend πb ∧
      (MGet DD Θ M lw).idx ∈ S.domAt (lout.pos.extend πb) ∧
      (MGet DD Θ M lout).ix πb ≤ (MGet DD Θ M lw).idx ∧
      ∃ nb, Stamp S ⟨lout.pos.extend πb, (MGet DD Θ M lw).idx⟩ nb ∧
        ∀ π' i n, PathOf DD τ π' → i ∈ S.domAt (lout.pos.extend π') → (MGet DD Θ M lout).ix π' ≤ i →
          Stamp S ⟨lout.pos.extend π', i⟩ n → n ≤ nb := by
  obtain ⟨hdef, -, hwib, -⟩ := lem_call_safety hwf hM hlog hswf h1 h2 h3 h4 h5 h6
  have hτ : PosTy DD Θ lout.pos τ := ⟨τR, h3.1, h3.2⟩
  have hnone := writtenIndexBound_iff.1 hwib
  obtain ⟨π, hπ, hf⟩ := hfail
  have hsome : ∃ π' i, Violating DD S lout.pos τ (MGet DD Θ M lout) [] π' i := by
    by_contra hno
    push Not at hno
    exact hf (writtenIndexBound_iff.2 fun i hi => not_le.1 fun hle =>
      hno π i ⟨List.nil_prefix, hπ, hi, hle⟩)
  obtain ⟨πb, kb, nb, ⟨-, hπb, hkb, hge⟩, hsb, hmax, lw, hlw, hlwpos, hidx⟩ :=
    lem_max_stamp hwf hlog hM hswf.claimsWalk hswf.claimsCover hswf.claimsDisjoint hswf.nodeOrder
      hswf.cursorCut (Or.inl h1) hdef (Or.inl ⟨h1, rfl⟩) hτ (.nil _) (by simpa using hnone) hsome
  have hne : πb ≠ [] := by
    rintro rfl
    exact absurd hge (not_le.2 (hnone kb (by simpa using hkb)))
  refine ⟨πb, hne, hπb, lw, hlw, hlwpos, hidx ▸ hkb, hidx ▸ hge, nb, hidx ▸ hsb,
    fun π' i n hπ' hi hle hs => hmax π' i n ⟨List.nil_prefix, hπ', hi, hle⟩ hs⟩

/-- lem:parta. Under lem:claim-below's hypotheses on `D` and its T-App node `J`
(`Jn` at `pJ`), the written-index bound holds at every path of the result type. -/
theorem lem_parta (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tApp)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {τ : Ty} (hτ : PosTy DD Θ Jn.resLoc.pos τ) :
    ∀ π, PathOf DD τ π → WrittenIndexBound DD Θ S M Jn.resLoc π := by
  intro π hπ
  by_contra hfail
  have hcb := fun {Lx} {π'} => @lem_claim_below DD FD Θ hwf S M J D hcc hwl hswf hM hAwf L₀ R₀ hsb hout pJ Jn hJ
    hrJ hJin hA τ hτ Lx π'
  obtain ⟨hSg, hC, hAe, hNe, hUe⟩ := hJin
  cases Jn with
  | p _ JJ DJ => cases DJ; simp [DNode.rule] at hrJ
  | e Θn JJ DJ =>
  -- `Jn`'s `Θ` extends the root's, which covers `L_out`'s region (`hA`)
  have hΘn : Θ (DNode.e Θn JJ DJ).resLoc.pos.region = Θn (DNode.e Θn JJ DJ).resLoc.pos.region := by
    obtain ⟨_, hA₀⟩ := hA
    exact hA₀.theta_ext_eq (DNode.subAt_theta_ext hJ)
  cases DJ with
  | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout' hR hτ' hN hlink hA'
      hlinks hsrcs hothers Dargs =>
      simp only [DNode.inC, DNode.inA, DNode.inN, DNode.inU, DNode.inSg] at hC hAe hNe hUe hSg
      subst hC hAe hNe hUe hSg
      simp only [DNode.resLoc] at hτ hfail hcb hΘn ⊢
      replace hR : Θ lout.pos.region = some τro := hΘn.trans hR
      replace hA' : AObs DD Θ J.A lout.pos (.loc lout) := (AObs.theta_congr hΘn _).2 hA'
      have hτeq : τ = ts.res.ty := PosTy.functional hτ ⟨τro, hR, hτ'⟩
      subst hτeq
      obtain ⟨πb, hne, hπb, lw, hlw, hlwpos, -, hge, -⟩ :=
        lem_parta_shapes hwf hM hwl hswf hN hA' ⟨hR, hτ'⟩ hlink (fun πc h hne => ⟨hlinks πc h hne, hsrcs πc h hne⟩)
          hothers ⟨π, hπ, hfail⟩
      have hU : (⟨lw.atom, lout.pos.extend πb⟩ : Loc) ∈ J.U := by rw [← hlwpos]; exact hlw
      have h3 := (hcb hπb hne hU).2.2
      have e : (⟨lw.atom, lout.pos.extend πb⟩ : Loc) = lw := by rw [← hlwpos]
      rw [e] at h3
      have : (MGet DD Θ M lw).ix [] = (MGet DD Θ M lw).idx := by simp [Cursor.ix, Cursor.rootAt_nil]
      omega
  | _ => simp [DNode.rule] at hrJ

end SoCal
