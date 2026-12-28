/-
lem:root-clear (Root-store bound at a constructor result).
-/
import SoCal.Results.ParentNodeClear
import SoCal.Results.ReadySurvivor

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem VWF.SubDeriv.trans {S : Store} {x y z : VNode DD S} (h₁ : VWF.SubDeriv DD x y)
    (h₂ : VWF.SubDeriv DD y z) : VWF.SubDeriv DD x z := by
  induction h₂ with
  | refl => exact h₁
  | fac ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j _ ih =>
    exact .fac x ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j ih
  | self ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k _ ih =>
    exact .self x ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k ih

/-- A T-DataConstructor node whose inputs are given components is a derivation
of the rule's judgment at those components. -/
theorem DNode.tData_judg {Jn : DNode DD FD} (hr : Jn.rule = .tData) {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (hJin : Jn.inSg = Sg ∧ Jn.inC = C ∧ Jn.inA = A ∧ Jn.inN = N ∧ Jn.inU = U)
    {K : Con} {vs : List Val} (hsubj : Jn.subject = .inl (.datacon K Jn.resLoc vs)) :
    ∃ Γ A' N' U' t, Nonempty (HasType DD FD Jn.theta ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K Jn.resLoc vs, t⟩) := by
  cases Jn with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    obtain ⟨Γ, Sg', C', A', N', U', A'', N'', U'', e, t⟩ := J
    simp only [DNode.inSg, DNode.inC, DNode.inA, DNode.inN, DNode.inU] at hJin
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hJin
    simp only [DNode.subject, Sum.inl.injEq, DNode.resLoc] at hsubj ⊢
    subst hsubj
    exact ⟨_, _, _, _, _, ⟨D⟩⟩

/-- `DNode.tData_judg`, read at a `Θ` agreeing with the node's at its
destination's region (a T-DataConstructor reads `Θ` there only). Under
`letregion` binders a node's `Θ` extends the root's (region-allocation
extension); this is the root-`Θ` reading. -/
theorem DNode.tData_judg_at {Jn : DNode DD FD} (hr : Jn.rule = .tData) {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (hJin : Jn.inSg = Sg ∧ Jn.inC = C ∧ Jn.inA = A ∧ Jn.inN = N ∧ Jn.inU = U)
    {K : Con} {vs : List Val} (hsubj : Jn.subject = .inl (.datacon K Jn.resLoc vs))
    (hΘ : Θ Jn.resLoc.pos.region = Jn.theta Jn.resLoc.pos.region) :
    ∃ Γ A' N' U' t, Nonempty (HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K Jn.resLoc vs, t⟩) := by
  obtain ⟨Γ, A', N', U', t, ⟨DJ⟩⟩ := DNode.tData_judg hr hJin hsubj
  exact ⟨Γ, A', N', U', t, DJ.datacon_retheta rfl hΘ⟩

/-- A node's `Θ` agrees with the root's at a region the root's `A` observes. -/
theorem DNode.theta_root_of_obs {E Jn : DNode DD FD} {a : List ℕ} (hJ : E.subAt a = some Jn) {q : Pos}
    {o : Obs} (h : AObs DD E.theta E.inA q o) : E.theta q.region = Jn.theta q.region :=
  h.theta_ext_eq (DNode.subAt_theta_ext hJ)

/-- lem:root-clear. In lem:ancestor-clear's setting, with `J` a
T-DataConstructor node whose inputs are `D`'s, subject `K(L^ρ, v⃗)`,
`M(L^ρ) = ⟨i⟩CF` and `p > 0` (read at the type `τ` at `ρ` and `K`'s field
types), let `f` end a traversal from `⟨i⟩CF` at `τ` over `S ++ [(ρ[i], K)]`
(lem:chain-walk's `f_p`, by lem:vwf-fun (1)). Every written cell of `S(ρ)` has
index below `f(ε)`. -/
theorem lem_root_clear (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {Kd : Con} {vsd : List Val} (hsubj : Jn.subject = .inl (.datacon Kd Jn.resLoc vsd))
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M Jn.resLoc (.mk i CF))
    (hp : ∀ τ τs, PosTy DD Θ Jn.resLoc.pos τ → InCtors DD τ Kd τs → numFactored τs τ < τs.length)
    {τ : Ty} (hτ : PosTy DD Θ Jn.resLoc.pos τ) {f : Cursor}
    (Df : VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) Jn.resLoc.pos (.mk i CF) τ f) :
    ∀ b ∈ S.domAt Jn.resLoc.pos, b < f.idx := by
  intro b hb
  by_contra hge
  push Not at hge
  have hWO : WriteOnce S := hwl.2
  set ρ := Jn.resLoc.pos with hρdef
  obtain ⟨Γ, A', N', U', t, ⟨DJ⟩⟩ := DNode.tData_judg hrJ hJin hsubj
  -- the node's `Θ` extends the root's and agrees with it at the destination's
  -- region, where the root's `A` observes (`hA`): read the node at the root's `Θ`
  obtain ⟨DJ⟩ := DJ.datacon_retheta rfl (by obtain ⟨l, hl⟩ := hA; exact DNode.theta_root_of_obs (q := ⟨Jn.resLoc.pos.region, []⟩) hJ hl)
  have hNJ : Jn.resLoc ∈ J.N := (DJ.datacon_facts rfl).2.1
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ hNJ
  obtain rfl := MRes.functional hM hc₀ hc
  -- the write-once extension by the constructor's own tag write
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
  -- the chain walk, and `f = f_p`
  obtain ⟨τR, τ₀, τs, m, p, d, cj, g, fs, ls, ls', hR, hτ₀, hcur, hhold, hK, hm, hpp, hd₀, hcj, hfacN, hd, hf₀,
    hselfN, hl₀, hfacC, htags, hafter, hdres, hfres, hAp, hA0, hUself, -, -, -⟩ :=
    lem_chain_walk hM hswf.constraints hswf.nursery hswf.claimsWalk DJ hc
  have hPτ : PosTy DD Θ ρ τ₀ := ⟨τR, hR, hτ₀⟩
  obtain rfl : τ = τ₀ := PosTy.functional hτ hPτ
  have hp0 : 0 < p := by have := hp τ τs hτ hK; omega
  have ⟨Dd⟩ := chainWalk_instance hcur hhold hK hm hpp hd₀ hcj hfacN hd hf₀ hselfN
  have hff : f = fs (Fin.last p) := (lem_vwf_fun_functional hwf hS' Df Dd).1
  -- A. `d < f(ε)`
  have hif : i < f.idx := by
    obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward Df [] (.nil _)
    simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
    subst hn hn'
    exact hlt' rfl
  -- the entry `E = L'_{p-1}^ρ`: consumable, not pending, and its end is `f`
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
  have hfrE : front DD Θ S M J.N ⟨ls' (p - 1), ρ⟩ = f := by
    rw [front_of_vwf hwf hWO hM hEN hEf hPE DE, hgE]
  have hendE : endOf DD Θ S M ⟨ls' (p - 1), ρ⟩ = f := by rw [endOf_of_vwf hwf hWO hM hEf hPE DE, hgE]
  have hEA := hAp hp0
  -- B. the member covering `b`
  have halloc : ρ ∈ AllocPos DD Θ M := ⟨Jn.resLoc.atom, _, hc⟩
  obtain ⟨lu, hlu, π₂, τu, hτu, hπ₂, hpos, hlo, hhi⟩ := hswf.claimsCover ρ halloc b hb
  obtain ⟨cw, hcw, -, τ', cu, hτ', ⟨Dw⟩⟩ := hswf.claimsWalk lu hlu
  obtain rfl : τu = τ' := PosTy.functional hτu hτ'
  have hend := endOf_of_vwf hwf hWO hM hcw hτu Dw
  have hMw := MGet_eq hM hcw
  rw [hMw] at hlo; rw [hend] at hhi
  subst hMw
  by_cases h₂ : π₂ = []
  · -- C. the member stands at `ρ`
    subst h₂
    obtain ⟨La, ρu⟩ := lu
    have hρu : ρu = ρ := by simpa [Pos.extend] using hpos.symm
    rw [hρu] at hlu hcw hend
    have hmf := hswf.memberFront ρ ⟨ls' (p - 1), ρ⟩ hEA La (Or.inr hlu) ⟨_, hcw⟩ τ [] hPτ (.nil _) _
      (Or.inr ⟨hlu, rfl⟩)
    rw [hfrE, hend] at hmf
    simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some] at hmf hhi
    omega
  · -- D. the member stands at a proper prefix
    have de := lem_deep_extent hWO Dw π₂ hπ₂
    have hrd : VWF.ReadAt ⟨_, _, _, _, Dw⟩ ⟨lu.pos.extend π₂, b⟩ π₂ := by
      rcases de.2.2.1 b hlo hhi with h | h
      · have := de.2.2.2 h₂ (lt_of_le_of_lt hlo hhi); rwa [← h] at this
      · exact h
    obtain ⟨πa, κ, rfl⟩ : ∃ πa κ, π₂ = πa ++ [κ] := by
      rcases List.eq_nil_or_concat π₂ with h | ⟨πa, κ, h⟩
      · exact absurd h h₂
      · exact ⟨πa, κ, by simpa using h⟩
    obtain ⟨N₀, hUN, -, Nj, hfac, hRj, -⟩ := lem_read_address hWO _ _ πa [] κ.con κ.idx hrd
    have hbmem := hRj.mem_reads
    have hNjpos : Nj.1 = ρ := by
      obtain ⟨N', hU', heq⟩ := hRj
      have h1 : N'.1 = Nj.1 := by rw [hU'.pos, Pos.extend_nil]
      have h2 : lu.pos.extend (πa ++ [κ]) = N'.1 := congrArg Addr.pos heq
      rw [← h1, ← h2, ← hpos]
    have hsub : VWF.SubDeriv DD Nj ⟨_, _, _, _, Dw⟩ := (VWF.facSub_subDeriv hfac).trans hUN.subDeriv
    -- lem:parent-node-clear at `N`
    have hti := lem_parent_node_clear D hcc hwl hswf hM hAwf hsb hout hJ hrJ hNJ hA hc hlu hpos.symm
      (by simp) τu cu Dw hτu Nj hsub hNjpos
    set tc := Nj.2.2.2.2.rootCell DD with htc
    have hti' : tc.idx ≤ i := hti
    have hbne : (⟨lu.pos.extend (πa ++ [κ]), b⟩ : Addr) ≠ tc := by
      intro h; have : b = tc.idx := congrArg Addr.idx h; omega
    -- node order at `N` against cursor cut at `E`
    obtain ⟨nt, hnt⟩ := stamp_of_mem (VWF.rootCell_written Nj)
    obtain ⟨nb, hnb⟩ := stamp_of_mem hb
    have hnb' : Stamp S ⟨lu.pos.extend (πa ++ [κ]), b⟩ nb := by rw [← hpos]; exact hnb
    have hgt := hswf.nodeOrder lu hlu τu cu Dw hτu Nj hsub _ hbmem hbne nt nb hnt hnb'
    have htcpos : tc = ⟨ρ, tc.idx⟩ := by
      show Nj.2.2.2.2.rootCell DD = ⟨ρ, (Nj.2.2.2.2.rootCell DD).idx⟩
      rw [← hNjpos]; rfl
    have htdom : tc.idx ∈ S.domAt ((⟨ls' (p - 1), ρ⟩ : Loc).pos.extend []) := by
      have h0 : tc ∈ S.addrs := VWF.rootCell_written Nj
      rw [htcpos] at h0; rw [Pos.extend_nil]; exact h0
    have hnt' : Stamp S ⟨(⟨ls' (p - 1), ρ⟩ : Loc).pos.extend [], tc.idx⟩ nt := by
      rw [Pos.extend_nil, ← htcpos]; exact hnt
    have hbdom : b ∈ S.domAt ((⟨ls' (p - 1), ρ⟩ : Loc).pos.extend []) := by rw [Pos.extend_nil]; exact hb
    have hnb'' : Stamp S ⟨(⟨ls' (p - 1), ρ⟩ : Loc).pos.extend [], b⟩ nb := by rw [Pos.extend_nil]; exact hnb
    have hcut := hswf.cursorCut ⟨ls' (p - 1), ρ⟩ (Or.inr hEU) ⟨_, hEf⟩ τ [] [] hPτ (.nil _) (.nil _)
      ⟨[], rfl⟩ f (Or.inr ⟨hEU, hendE.symm⟩) tc.idx htdom
      (by simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some]; omega) b hbdom
      (by simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some]; omega) nt nb hnt' hnb''
    omega

end SoCal
