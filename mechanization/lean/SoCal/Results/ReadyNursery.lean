/-
lem:ready-nursery (Constructor bound for retained pending locations).
-/
import SoCal.Results.ReadySurvivor

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- T-DataConstructor's output pending-location set is its input less three
sets. -/
theorem HasType.datacon_N_sub {J : Judg} (D : HasType DD FD Θ J) {K : Con} {l : Loc} {vs : List Val}
    (he : J.e = .datacon K l vs) : J.N' ⊆ J.N := by
  cases D with
  | tData => exact fun x hx => hx.1.1.1
  | _ => simp at he

/-- lem:ready-nursery. Under lem:ready-survivor's hypotheses with
swf:entry-max besides, a location `L_x^ρ` in `J`'s output pending-location set
has `M(L_x)`'s root index at most `c`'s, for `M(L^ρ) = c`. swf:claims-disjoint
and swf:member-front are not used and are dropped (stronger). -/
theorem lem_ready_nursery (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv}
    {S : Store} (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hcr : CReal DD Θ S C M) (hnur : SWFNursery DD Θ N M S) (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S)
    (hemax : SWFEntryMax DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {c : Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ c) {Lx : Atom} (hx : (⟨Lx, ρ⟩ : Loc) ∈ N') :
    (MGet DD Θ M ⟨Lx, ρ⟩).idx ≤ c.idx := by
  obtain ⟨i, CF⟩ := c
  have hxN : (⟨Lx, ρ⟩ : Loc) ∈ N := J.datacon_N_sub rfl hx
  obtain ⟨cx, hcx, hcxi⟩ := hnur _ hxN
  rw [MGet_eq hM hcx]
  show cx.idx ≤ i
  obtain ⟨τR, τ₀, τs, m, p, d, cj, g, f, ls, ls', hR, hτ, hcur, hhold, hK, hm, hp, hd₀, hcj, hfacN, hd, hf₀,
    hselfN, hl₀, hfacC, htags, hafter, hdres, hfres, hAp, hA0, hUself, -, -, -⟩ :=
    lem_chain_walk hM hcr hnur hwalk J hc
  have hPτ : PosTy DD Θ ρ τ₀ := ⟨τR, hR, hτ⟩
  -- swf:entry-max at `ρ`
  have hE : ∀ E c', AObs DD Θ A ρ (.loc E) → MRes DD Θ M E c' → cx.idx ≤ c'.idx := by
    intro E c' hE hc'
    have := hemax ρ E hE Lx hxN ⟨cx, hcx⟩
    rwa [MGet_eq hM hcx, MGet_eq hM hc'] at this
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · -- `p = 0`: the entry is `L_m`, bound to `d_m`, of root index `d`
    have h := hE _ _ (hA0 hp0).1 (hdres (Fin.last m))
    rwa [seq_idx hd, hd₀] at h
  · -- `p > 0`: the entry is `L'_{p-1}`, bound to `f_{p-1}`
    have h := hE _ _ (hAp hp0) (hfres ⟨p - 1, by omega⟩)
    by_contra hlt
    push Not at hlt
    have hstep : (f (⟨p - 1, by omega⟩ : Fin p).castSucc).idx < (f (Fin.last p)).idx := by
      have hk := Classical.choice (hselfN ⟨p - 1, by omega⟩)
      have e₁ : (⟨p - 1, by omega⟩ : Fin p).succ = Fin.last p := by ext; simp; omega
      rw [e₁] at hk
      obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward hk [] (.nil _)
      simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
      subst hn hn'
      exact hlt' rfl
    have ⟨Dd⟩ := chainWalk_instance hcur hhold hK hm hp hd₀ hcj hfacN hd hf₀ hselfN
    obtain ⟨m', p', ls'', -, -, -, hread⟩ := ctor_advance_read_of hwf hM hlog hcr hnur hwalk J hc
    obtain ⟨-, -, -, hdom⟩ := hread τ₀ _ Dd hPτ [] cx.idx (.nil _)
      (by simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some]; exact hlt.le)
      (by simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some]; omega) (fun _ => by omega)
    rw [show ρ.extend [] = ρ by simp [Pos.extend]] at hdom
    exact hcxi hdom

end SoCal
