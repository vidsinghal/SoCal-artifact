/-
lem:constructor-frontier-clear (Constructor-result cursor bounds the store).
-/
import SoCal.Results.RootClear

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:constructor-frontier-clear. In lem:root-clear's setting (without
`p > 0`), with `f` the end of any traversal from `⟨i⟩CF` at the type `τ` at
`ρ` over `S ++ [(ρ[i], K)]` (lem:chain-walk's result cursor, by lem:vwf-fun
(1)): at every `π' ∈ paths(τ)`, every written cell of `S(ρ.π')` has index below
`f(π')`. -/
theorem lem_constructor_frontier_clear (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {Kd : Con} {vsd : List Val} (hsubj : Jn.subject = .inl (.datacon Kd Jn.resLoc vsd))
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M Jn.resLoc (.mk i CF))
    {τ : Ty} (hτ : PosTy DD Θ Jn.resLoc.pos τ) {f : Cursor}
    (Df : VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) Jn.resLoc.pos (.mk i CF) τ f) :
    ∀ π', PathOf DD τ π' → ∀ b ∈ S.domAt (Jn.resLoc.pos.extend π'), b < f.ix π' := by
  have hWO : WriteOnce S := hwl.2
  set ρ := Jn.resLoc.pos with hρdef
  obtain ⟨Γ, A', N', U', t, ⟨DJ⟩⟩ := DNode.tData_judg hrJ hJin hsubj
  -- the node's `Θ` extends the root's and agrees with it at the destination's
  -- region, where the root's `A` observes (`hA`): read the node at the root's `Θ`
  obtain ⟨DJ⟩ := DJ.datacon_retheta rfl (by obtain ⟨l, hl⟩ := hA; exact DNode.theta_root_of_obs (q := ⟨Jn.resLoc.pos.region, []⟩) hJ hl)
  have hNJ : Jn.resLoc ∈ J.N := (DJ.datacon_facts rfl).2.1
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ hNJ
  obtain rfl := MRes.functional hM hc₀ hc
  have hfree : (⟨ρ, i⟩ : Addr) ∉ S.addrs := hci
  have hS' : WriteOnce (S ++ [(⟨ρ, i⟩, Kd)]) := by
    unfold WriteOnce
    rw [List.map_append, List.nodup_append]
    refine ⟨hWO, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    rintro rfl
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 ha
    exact hfree ⟨x.2, by rw [← hx']; exact hx⟩
  have hext : ∃ T, S ++ [(⟨ρ, i⟩, Kd)] = S ++ T := ⟨_, rfl⟩
  obtain ⟨τR, τ₀, τs, m, p, d, cj, g, fs, ls, ls', hR, hτ₀, hcur, hhold, hK, hm, hpp, hd₀, hcj, hfacN, hd, hf₀,
    hselfN, hl₀, hfacC, htags, hafter, hdres, hfres, hAp, hA0, hUself, -, -, -⟩ :=
    lem_chain_walk hM hswf.constraints hswf.nursery hswf.claimsWalk DJ hc
  have hPτ : PosTy DD Θ ρ τ₀ := ⟨τR, hR, hτ₀⟩
  obtain rfl : τ = τ₀ := PosTy.functional hτ hPτ
  have ⟨Dd⟩ := chainWalk_instance hcur hhold hK hm hpp hd₀ hcj hfacN hd hf₀ hselfN
  have hff : f = fs (Fin.last p) := (lem_vwf_fun_functional hwf hS' Df Dd).1
  have hif : i < f.idx := by
    obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward Df [] (.nil _)
    simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
    subst hn hn'
    exact hlt' rfl
  -- A. the member `L_x`, the entry, and `c = mfront(L_x) = front(E)`
  obtain ⟨lx, cx, hlxpos, hEA, hmem, hdef, hMF, hfront, hroot, hcf⟩ :
      ∃ (lx : Loc) (cx : Cursor), lx.pos = ρ ∧ AObs DD Θ J.A ρ (.loc lx) ∧ (lx ∈ J.N ∨ lx ∈ J.U) ∧
        MDef DD Θ M lx ∧ MFront DD Θ S M J.N J.U lx cx ∧ front DD Θ S M J.N lx = cx ∧
        (∀ b ∈ S.domAt ρ, b < cx.idx) ∧ cx.idx ≤ f.idx := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · -- `p = 0`: `L_m`, pending, bound to `d_m`
      obtain ⟨hEm, hmN⟩ := hA0 hp0
      have hdm := hdres (Fin.last m)
      have hidx : (d (Fin.last m)).idx = i := by rw [seq_idx hd, hd₀]; rfl
      have hmark := (hswf.allocation.2 _ (AObs.loc_mem_positions hEm) _ hEm).2.2 hmN _ hdm
      refine ⟨⟨ls m, ρ⟩, d (Fin.last m), rfl, hEm, Or.inl hmN, ⟨_, hdm⟩, Or.inl ⟨hmN, (MGet_eq hM hdm).symm⟩,
        front_eq_of_mem hM hmN hdm, fun b hb => ?_, by omega⟩
      have h₁ := (Store.maxIdx_spec S ρ).1 b hb
      have h₂ : ((d (Fin.last m)).idx : ℤ) > S.maxIdx ρ := hmark
      omega
    · -- `p > 0`: `L'_{p-1}`, consumable, its end is `f`
      have hEU := hUself (p - 1) (by omega)
      have hEf : MRes DD Θ M ⟨ls' (p - 1), ρ⟩ _ := hfres ⟨p - 1, by omega⟩
      obtain ⟨cE, hcE, hdomE, τE, gE, hPE, ⟨DE⟩⟩ := hswf.claimsWalk _ hEU
      obtain rfl := MRes.functional hM hcE hEf
      have hEN : (⟨ls' (p - 1), ρ⟩ : Loc) ∉ J.N := by
        intro h
        obtain ⟨c₁, hc₁, hn₁⟩ := hswf.nursery _ h
        obtain rfl := MRes.functional hM hc₁ hEf
        exact hn₁ hdomE
      obtain rfl : τ = τE := (PosTy.functional hPE hPτ).symm
      have hgE : gE = f := by
        rw [hff]
        have hk := Classical.choice (hselfN ⟨p - 1, by omega⟩)
        have e₁ : (⟨p - 1, by omega⟩ : Fin p).succ = Fin.last p := by ext; simp; omega
        rw [e₁] at hk
        exact (lem_vwf_fun_functional hwf hS' (DE.extend hext) hk).1
      have hp' : ∀ τ' τs', PosTy DD Θ ρ τ' → InCtors DD τ' Kd τs' → numFactored τs' τ' < τs'.length := by
        intro τ' τs' h₁ h₂
        obtain rfl := PosTy.functional h₁ hPτ
        obtain ⟨-, rfl⟩ := InCtors.unique hwf h₂ hK
        omega
      refine ⟨⟨ls' (p - 1), ρ⟩, f, rfl, hAp hp0, Or.inr hEU, ⟨_, hEf⟩,
        Or.inr ⟨hEU, by rw [endOf_of_vwf hwf hWO hM hEf hPE DE, hgE]⟩,
        by rw [front_of_vwf hwf hWO hM hEN hEf hPE DE, hgE], ?_, le_rfl⟩
      exact lem_root_clear hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc hp' hτ Df
  -- lem:entry-front-identity: `c` and `f` agree at every non-empty path
  have hagree : ∀ π', PathOf DD τ π' → π' ≠ [] → cx.ix π' = f.ix π' := by
    intro π' hπ' hne
    obtain ⟨τ', fc, hPτ', ⟨Dfc⟩, hid⟩ :=
      lem_entry_front_identity hwf hwl hM hswf.constraints hswf.nursery hswf.claimsWalk DJ hc hEA
    obtain rfl : τ = τ' := PosTy.functional hPτ hPτ'
    obtain rfl : fc = f := (lem_vwf_fun_functional hwf hS' Dfc Df).1
    have := (hid π' hπ' hne).2
    rw [hfront] at this
    exact (Cursor.ix_of_proj this).symm
  -- D. no violating cell
  have hlxτ : PosTy DD Θ lx.pos τ := by rw [hlxpos]; exact hPτ
  have hnone : ∀ b ∈ S.domAt (lx.pos.extend []), b < cx.ix [] := by
    intro b hb
    rw [Pos.extend_nil, hlxpos] at hb
    simpa [Cursor.ix, Cursor.rootAt_nil] using hroot b hb
  have hclear : ∀ π', PathOf DD τ π' → ∀ b ∈ S.domAt (ρ.extend π'), b < cx.ix π' := by
    by_contra hbad
    push Not at hbad
    obtain ⟨π₁, hπ₁, b₁, hb₁, hge₁⟩ := hbad
    obtain ⟨πb, kb, nb, hv, -, -, lw, hlw, hlwpos, hkb⟩ :=
      lem_max_stamp hwf hwl hM hswf.claimsWalk hswf.claimsCover hswf.claimsDisjoint hswf.nodeOrder
        hswf.cursorCut hmem hdef hMF hlxτ (.nil _) hnone
        ⟨π₁, b₁, List.nil_prefix, hπ₁, by rw [hlxpos]; exact hb₁, hge₁⟩
    obtain ⟨-, hπb, hkbdom, hkbge⟩ := hv
    have hπbne : πb ≠ [] := by
      rintro rfl
      exact absurd (hnone kb hkbdom) (not_lt.2 hkbge)
    have e : (⟨lw.atom, Jn.resLoc.pos.extend πb⟩ : Loc) = lw := by
      obtain ⟨a, q⟩ := lw
      simp only at hlwpos ⊢
      rw [hlwpos, hlxpos]
    have hlw' : (⟨lw.atom, Jn.resLoc.pos.extend πb⟩ : Loc) ∈ J.U := by rw [e]; exact hlw
    have hccb := (lem_constructor_claim_below hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc hτ
      ⟨Df⟩ hπb hπbne hlw').2.1
    rw [e, hkb, ← hagree πb hπb hπbne] at hccb
    omega
  -- E. from `c` to `f`
  intro π' hπ' b hb
  by_cases hne : π' = []
  · subst hne
    have := hclear [] hπ' b hb
    simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some] at this ⊢
    omega
  · rw [← hagree π' hπ' hne]; exact hclear π' hπ' b hb

end SoCal
