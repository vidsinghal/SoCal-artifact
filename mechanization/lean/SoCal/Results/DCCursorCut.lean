/-
lem:preservation-dc, clause swf:cursor-cut at the output (the proof's paragraph
on it): the appended cell outstamps every other; it joins a lower set nowhere
(lem:ready-nursery and lem:ready-survivor at `ρ`, lem:ancestor-clear above it);
and the destination's own instance is vacuous above
(cor:constructor-frontier-clear-post).
-/
import SoCal.Results.DCMemberFront
import SoCal.Results.ReadySurvivor

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:preservation-dc: swf:cursor-cut at `N_o, U_o` and `S⁺`, from (R2) and
(R3) of `dc_root_facts`. -/
theorem dc_cursorCut (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    {S : Store} {M : MEnv} (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S) {i : ℕ} {CF : Key → Option Cursor}
    (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) {τ : Ty} {f : Cursor} (hτ : PosTy DD Θ ρ τ)
    (Df : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ f)
    (hR2 : ∀ π', PathOf DD τ π' → (f.ix π' : ℤ) > Store.maxIdx (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π'))
    (hR3 : ∀ (ρq : Pos) (α : Path), ρq.extend α = ρ → α ≠ [] →
      ∀ Lx, ((⟨Lx, ρq⟩ : Loc) ∈ N ∨ (⟨Lx, ρq⟩ : Loc) ∈ U) → MDef DD Θ M ⟨Lx, ρq⟩ →
        ∀ cx, MFront DD Θ S M N U ⟨Lx, ρq⟩ cx → cx.ix α ≤ i) (Sg'' : LocSet) :
    SWFCursorCut DD Θ Sg'' C Ao No Uo M (S ++ [(⟨ρ, i⟩, K)]) := by
  have hWO : WriteOnce S := hlog.2
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ (dc_where D).2.2.1
  obtain rfl := MRes.functional hM hc₀ hc
  have hfree : (⟨ρ, i⟩ : Addr) ∉ S.addrs := hci
  have hlog' : WriteLog (AllocPos DD Θ M) (S ++ [(⟨ρ, i⟩, K)]) := hlog.snoc K ⟨L, _, hc⟩ hfree
  have hS' : WriteOnce (S ++ [(⟨ρ, i⟩, K)]) := hlog'.2
  have hext : ∃ T, S ++ [(⟨ρ, i⟩, K)] = S ++ T := ⟨_, rfl⟩
  have hstamp := (lem_logview hlog').2.2.1
  obtain ⟨hsub, hLNo, hLN, hLUo, hUo, -⟩ := dc_where D
  have e0 : ∀ c' : Cursor, c'.ix [] = c'.idx := fun c' => by simp [Cursor.ix, Cursor.rootAt_nil]
  -- a cell of `S⁺` is an old one or the appended one, stamped last
  have hcell : ∀ (q : Pos) (n : ℕ), n ∈ Store.domAt (S ++ [(⟨ρ, i⟩, K)]) q → ∀ k,
      Stamp (S ++ [(⟨ρ, i⟩, K)]) ⟨q, n⟩ k →
      (n ∈ S.domAt q ∧ Stamp S ⟨q, n⟩ k ∧ k < S.length) ∨ (q = ρ ∧ n = i ∧ k = S.length) := by
    intro q n hn k hk
    rcases Store.domAt_snoc hn with h | ⟨hq, hn'⟩
    · have hk' := Stamp.of_snoc hk h hS'
      exact Or.inl ⟨h, hk', hk'.lt_length⟩
    · simp only at hq hn'
      subst hq hn'
      exact Or.inr ⟨rfl, rfl, hstamp _ _ _ hk (Stamp.snoc_new S _ K)⟩
  intro lx hlx hdef τx π₁ π₂ hτx hπ₁ hπ₂ hpre c hMF i₁ hi₁ hlt i₂ hi₂ hge n₁ n₂ hn₁ hn₂
  by_cases hdest : lx = ⟨L, ρ⟩
  · -- the destination: nothing is written at or above `f` (cor:constructor-frontier-clear-post)
    subst hdest
    obtain rfl : τ = τx := PosTy.functional hτ hτx
    have hcf : c = f := by
      rcases hMF with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h hLNo
      · exact endOf_of_vwf hwf hS' hM hc hτ Df
    subst hcf
    have h1 : (i₂ : ℤ) ≤ Store.maxIdx (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π₂) := (Store.maxIdx_spec _ _).1 i₂ hi₂
    have h2 := hR2 π₂ hπ₂
    omega
  -- an old member: its boundary cursor is the input's
  have hMF' := dc_mfront_back hwf hM hlog hswf D hS' hdest hMF
  have hlx' : lx ∈ N ∨ lx ∈ U := by
    rcases hlx with h | h
    · exact Or.inl (hsub h)
    · exact Or.inr ((hUo _ h).resolve_left hdest)
  rcases hcell _ _ hi₁ n₁ hn₁ with ⟨hd₁, hs₁, hl₁⟩ | ⟨hq₁, rfl, rfl⟩
  · rcases hcell _ _ hi₂ n₂ hn₂ with ⟨hd₂, hs₂, hl₂⟩ | ⟨-, -, rfl⟩
    · exact hswf.cursorCut lx hlx' hdef τx π₁ π₂ hτx hπ₁ hπ₂ hpre c hMF' i₁ hd₁ hlt i₂ hd₂ hge n₁ n₂ hs₁ hs₂
    · exact hl₁
  · -- the appended cell on the lower side: refuted
    exfalso
    obtain ⟨Lx, q⟩ := lx
    simp only at hq₁ hlt
    by_cases hπ0 : π₁ = []
    · subst hπ0
      simp only [Pos.extend_nil] at hq₁
      subst hq₁
      rw [e0] at hlt
      rcases hMF with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · have := lem_ready_nursery hwf hM hlog hswf.constraints hswf.nursery hswf.claimsWalk hswf.entryMax D hc h
        have e : (Cursor.mk i₁ CF).idx = i₁ := rfl
        rw [e] at this
        omega
      · have hU := (hUo _ h).resolve_left hdest
        have := lem_ready_survivor hwf hM hlog hswf.constraints hswf.nursery hswf.claimsWalk
          hswf.claimsDisjoint hswf.memberFront D hc hU h
        obtain ⟨c₁, hc₁, -, τ₁, cu₁, hP₁, ⟨D₁⟩⟩ := hswf.claimsWalk _ hU
        rw [(endOf_reads_extend hwf hext hWO hS' hM hc₁ hP₁ D₁).1] at hlt
        have e : (Cursor.mk i₁ CF).idx = i₁ := rfl
        rw [e] at this
        omega
    · have := hR3 q π₁ hq₁ hπ0 Lx hlx' hdef c hMF'
      omega

end SoCal
