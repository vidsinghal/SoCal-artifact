/-
lem:ready-survivor-family (Constructor-family bound for retained consumable
values).
-/
import SoCal.Results.ConstructorFrontierClear

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `DNode.tData_judg`, with the node's output consumable-value set. -/
theorem DNode.tData_judgU {Jn : DNode DD FD} (hr : Jn.rule = .tData) {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (hJin : Jn.inSg = Sg ∧ Jn.inC = C ∧ Jn.inA = A ∧ Jn.inN = N ∧ Jn.inU = U)
    {K : Con} {vs : List Val} (hsubj : Jn.subject = .inl (.datacon K Jn.resLoc vs)) :
    ∃ Γ A' N' t, Nonempty (HasType DD FD Jn.theta ⟨Γ, Sg, C, A, N, U, A', N', Jn.outU, .datacon K Jn.resLoc vs, t⟩) := by
  cases Jn with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    obtain ⟨Γ, Sg', C', A', N', U', A'', N'', U'', e, t⟩ := J
    simp only [DNode.inSg, DNode.inC, DNode.inA, DNode.inN, DNode.inU] at hJin
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hJin
    simp only [DNode.subject, Sum.inl.injEq, DNode.resLoc, DNode.outU] at hsubj ⊢
    subst hsubj
    exact ⟨_, _, _, _, ⟨D⟩⟩

/-- A read of a traversal at `π` names a cell at the traversal's position
extended by `π`. -/
theorem VWF.ReadAt.pos {S : Store} {D : VNode DD S} {a : Addr} {π : Path} (h : VWF.ReadAt D a π) :
    a.pos = D.1.extend π := by
  obtain ⟨N, hN, rfl⟩ := h
  exact hN.pos

/-- lem:ready-survivor-family. In lem:constructor-claim-below's setting, for a
non-empty `π' ∈ paths(τ)` and `L_u^{ρ.π'}` in both `J`'s input and output
consumable-value sets: `π'` is one key `κ`; `endOf(L_u)`'s root index is at most
`c(κ)`; and at every `π_e` with `κ.π_e ∈ paths(τ)` at which `L_u`'s traversal
reads a cell, `endOf(L_u)(π_e) ≤ c(κ.π_e)` (which is `i_κ(π_e)`). -/
theorem lem_ready_survivor_family (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {Kd : Con} {vsd : List Val} (hsubj : Jn.subject = .inl (.datacon Kd Jn.resLoc vsd))
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M Jn.resLoc (.mk i CF))
    {τ : Ty} (hτ : PosTy DD Θ Jn.resLoc.pos τ) {f : Cursor}
    (Df : VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) Jn.resLoc.pos (.mk i CF) τ f)
    {π' : Path} {Lu : Atom} (hπ' : PathOf DD τ π') (hne : π' ≠ [])
    (hU : (⟨Lu, Jn.resLoc.pos.extend π'⟩ : Loc) ∈ J.U) (hU' : (⟨Lu, Jn.resLoc.pos.extend π'⟩ : Loc) ∈ Jn.outU) :
    ∃ κ, π' = [κ] ∧
      (endOf DD Θ S M ⟨Lu, Jn.resLoc.pos.extend π'⟩).idx ≤ (Cursor.mk i CF).ix [κ] ∧
      ∀ τu cu (Du : VWF DD S (Jn.resLoc.pos.extend π') (MGet DD Θ M ⟨Lu, Jn.resLoc.pos.extend π'⟩) τu cu),
        PosTy DD Θ (Jn.resLoc.pos.extend π') τu →
        ∀ πe, PathOf DD τ (κ :: πe) → (∃ a, VWF.ReadAt ⟨_, _, _, _, Du⟩ a πe) →
          (endOf DD Θ S M ⟨Lu, Jn.resLoc.pos.extend π'⟩).ix πe ≤ (Cursor.mk i CF).ix (κ :: πe) := by
  have hWO : WriteOnce S := hwl.2
  set ρ := Jn.resLoc.pos with hρdef
  set c : Cursor := .mk i CF with hcdef
  -- 1. one key, and lem:constructor-claim-below's bounds
  obtain ⟨⟨κ, rfl⟩, hbelow, hpart3⟩ :=
    lem_constructor_claim_below hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc hτ ⟨Df⟩ hπ' hne hU
  refine ⟨κ, rfl, ?_⟩
  set lu : Loc := ⟨Lu, ρ.extend [κ]⟩ with hludef
  obtain ⟨Γ, A', N', t, ⟨DJ⟩⟩ := DNode.tData_judgU hrJ hJin hsubj
  -- the node's `Θ` extends the root's and agrees with it at the destination's
  -- region, where the root's `A` observes (`hA`): read the node at the root's `Θ`
  obtain ⟨DJ⟩ := DJ.datacon_retheta rfl (by obtain ⟨l, hl⟩ := hA; exact DNode.theta_root_of_obs (q := ⟨Jn.resLoc.pos.region, []⟩) hJ hl)
  have hNJ : Jn.resLoc ∈ J.N := (DJ.datacon_facts rfl).2.1
  -- `L_u`'s own traversal
  obtain ⟨cw, hcw, hwdom, τw, cu, hPw, ⟨Dw⟩⟩ := hswf.claimsWalk _ hU
  have hend := endOf_of_vwf hwf hWO hM hcw hPw Dw
  have hMw := MGet_eq hM hcw
  subst hMw
  obtain ⟨τκ, hTκ, -⟩ := PathOf.split (π₀ := [κ]) (π₁ := []) (by simpa using hπ')
  have hwe : (MGet DD Θ M lu).idx < cu.idx := by
    obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward Dw [] (.nil _)
    simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
    subst hn hn'
    exact hlt' rfl
  have he_f : cu.idx ≤ f.ix [κ] := by
    have := hpart3 τκ hTκ [] (.nil _)
    rw [hend] at this
    simpa [Cursor.ix, Cursor.rootAt_nil] using this
  -- 2. the bound at `κ`'s own position
  have item2 : cu.idx ≤ c.ix [κ] := by
    by_contra hgt
    push Not at hgt
    -- the reads of `C_J` cover `I = [c(κ), f(κ))`, and `L_u` reads none of them
    obtain ⟨m', p', ls'', -, hCU, hCU', hread⟩ :=
      ctor_advance_read_of hwf hM hwl hswf.constraints hswf.nursery hswf.claimsWalk DJ hc
    have hfree : ∀ n, c.ix [κ] ≤ n → n < f.ix [κ] →
        (⟨ρ.extend [κ], n⟩ : Addr) ∉ memberReads DD Θ S M lu := by
      intro n h₁ h₂ hn
      obtain ⟨lc, hlc, hrc, -⟩ := hread τ f Df hτ [κ] n hπ' h₁ h₂ (fun h => by cases h)
      have hne' : lu ≠ lc := by rintro rfl; exact hCU' _ hlc hU'
      have := hswf.claimsDisjoint _ hU _ (hCU hlc) hne'
      exact (Set.eq_empty_iff_forall_notMem.1 this) _ ⟨hn, hrc⟩
    have hreads : memberReads DD Θ S M lu = Dw.reads := memberReads_of_vwf hwf hWO hM hcw hPw Dw
    -- `w`, `D_u`'s root cell, lies below `I`
    have hwmem : (⟨ρ.extend [κ], (MGet DD Θ M lu).idx⟩ : Addr) ∈ memberReads DD Θ S M lu := by
      rw [hreads]; exact VWF.rootCell_mem_reads ⟨_, _, _, _, Dw⟩
    have hwc : (MGet DD Θ M lu).idx < c.ix [κ] := by
      by_contra h; push Not at h
      exact hfree _ h (by omega) hwmem
    -- then `c(κ)` is read by `D_u`, and lies in `I`
    have e0 : ∀ c' : Cursor, c'.ix [] = c'.idx := fun c' => by simp [Cursor.ix, Cursor.rootAt_nil]
    have de := (lem_deep_extent hWO Dw [] (.nil _)).2.2.1 (c.ix [κ])
      (by rw [e0]; omega) (by rw [e0]; omega)
    rcases de with h | h
    · rw [e0] at h; omega
    · have hm := h.mem_reads
      rw [← hreads, Pos.extend_nil] at hm
      exact hfree _ le_rfl (by omega) hm
  rw [hend]
  refine ⟨item2, ?_⟩
  -- 3. the bound beneath `κ`
  intro τu cu' Du hPu πe hπe ⟨a, ha⟩
  obtain rfl : τw = τu := (PosTy.functional hPu hPw).symm
  obtain rfl : cu = cu' := (lem_vwf_fun_functional hwf hWO Dw Du).1
  by_cases he0 : πe = []
  · subst he0
    simpa [Cursor.ix, Cursor.rootAt_nil] using item2
  have hlup : lu.pos = ρ.extend [κ] := rfl
  have hext : lu.pos.extend πe = Jn.resLoc.pos.extend (κ :: πe) := by
    rw [hlup]; simp only [Pos.extend, List.append_assoc, List.singleton_append]; rfl
  -- every read at `π_e` is below `c(κ.π_e)`
  have hbound : ∀ n, VWF.ReadAt ⟨_, _, _, _, Du⟩ ⟨lu.pos.extend πe, n⟩ πe → n < c.ix (κ :: πe) := by
    intro n hn
    by_contra hge
    push Not at hge
    have hnmem := hn.mem_reads
    have hnw : (⟨lu.pos.extend πe, n⟩ : Addr) ∈ S.addrs := Du.reads_addrs hnmem
    have hww : (⟨lu.pos, (MGet DD Θ M lu).idx⟩ : Addr) ∈ S.addrs := hwdom
    obtain ⟨nw, hnw'⟩ := stamp_of_mem hww
    obtain ⟨nn, hnn⟩ := stamp_of_mem hnw
    have hne' : (⟨lu.pos.extend πe, n⟩ : Addr) ≠ Du.rootCell DD := by
      intro h
      have := congrArg (fun a : Addr => a.pos.path.length) h
      simp [VWF.rootCell, Pos.extend, hlup] at this
      exact he0 this
    have hgt := hswf.nodeOrder lu hU τw cu Du hPw ⟨_, _, _, _, Du⟩ (.refl _) _ hnmem hne' nw nn hnw' hnn
    have hwdom' : (MGet DD Θ M lu).idx ∈ S.domAt (Jn.resLoc.pos.extend [κ]) := hwdom
    have hndom : n ∈ S.domAt (Jn.resLoc.pos.extend (κ :: πe)) := by rw [← hext]; exact hnw
    have hnn' : Stamp S ⟨Jn.resLoc.pos.extend (κ :: πe), n⟩ nn := by rw [← hext]; exact hnn
    have hcut := hswf.cursorCut Jn.resLoc (Or.inl hNJ) ⟨_, hc⟩ τ [κ] (κ :: πe) hτ hπ' hπe ⟨πe, rfl⟩ c
      (Or.inl ⟨hNJ, (MGet_eq hM hc).symm⟩) _ hwdom' (by omega) n hndom hge nw nn hnw' hnn'
    omega
  -- the interval `[M(L_u)(π_e), endOf(L_u)(π_e))` is read throughout
  have hπe' : PathOf DD τw πe := by
    obtain ⟨τ₁, h₁, h₂⟩ := PathOf.split (π₀ := [κ]) (π₁ := πe) (by simpa using hπe)
    obtain ⟨τR, hR, hτR⟩ := hτ
    have hP₁ : PosTy DD Θ lu.pos τ₁ := ⟨τR, hR, (hτR.append [κ] τ₁).2 h₁⟩
    rw [PosTy.functional hPw hP₁]; exact h₂
  have de := lem_deep_extent hWO Du πe hπe'
  obtain ⟨hlo, hhi⟩ := de.1 a ha
  by_contra hgt
  push Not at hgt
  have hlt : (MGet DD Θ M lu).ix πe < cu.ix πe := by omega
  have hread : VWF.ReadAt ⟨_, _, _, _, Du⟩ ⟨lu.pos.extend πe, cu.ix πe - 1⟩ πe := by
    rcases de.2.2.1 (cu.ix πe - 1) (by omega) (by omega) with h | h
    · rw [h]; exact de.2.2.2 he0 hlt
    · exact h
  have := hbound _ hread
  omega

end SoCal
