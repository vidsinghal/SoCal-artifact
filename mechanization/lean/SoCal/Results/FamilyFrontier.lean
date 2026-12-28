/-
lem:family-frontier (family-wide allocation-frontier bound), as stated.
-/
import SoCal.Results.AdvanceClaimBelow
import SoCal.Results.MaxStamp

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The advance's own premises, read off `J`: `A(ρ) = L'^ρ`, pending at
T-LetLoc-Advance-Tags, consumable and not pending at T-LetLoc-After. -/
theorem advance_entry {Jn : DNode DD FD} {J : Judg}
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    {L L' : Atom} {ρ : Pos} {le : LocExpr} {e : Expr} (hsubj : Jn.subject = .inl (.letloc ⟨L, ρ⟩ le e))
    (hle : (∃ K, le = .advTags ⟨L', ρ⟩ K) ∨ (∃ t, le = .after ⟨t, ⟨L', ρ⟩⟩)) :
    AObs DD Jn.theta J.A ρ (.loc ⟨L', ρ⟩) ∧
      ((⟨L', ρ⟩ : Loc) ∈ J.N ∨ ((⟨L', ρ⟩ : Loc) ∈ J.U ∧ (⟨L', ρ⟩ : Loc) ∉ J.N)) := by
  obtain ⟨-, -, hAe, hNe, hUe⟩ := hJin
  cases Jn with
  | p Θ JJ DJ => simp [DNode.subject] at hsubj
  | e Θ JJ DJ =>
  cases DJ with
  | tAdvTags Γ Sg C A N U A'' N'' U' L₁ L'₁ L₀ ρ₁ K τR τp τs F e₁ t hAo hN =>
    simp only [DNode.inA, DNode.inN, DNode.inU] at hAe hNe hUe
    subst hAe hNe hUe
    simp only [DNode.subject, Sum.inl.injEq, Expr.letloc.injEq, Loc.mk.injEq] at hsubj
    obtain ⟨⟨-, h2⟩, h3, -⟩ := hsubj
    subst ρ₁ h3
    rcases hle with ⟨K', h⟩ | ⟨t', h⟩
    · simp only [LocExpr.advTags.injEq, Loc.mk.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      exact ⟨hAo, Or.inl hN⟩
    · cases h
  | tAfter Γ Sg C A N U A'' N'' U' L₁ L'₁ ρ₁ τR τ' F e₁ t hAo hS hR hτ' hUa hNa =>
    simp only [DNode.inA, DNode.inN, DNode.inU] at hAe hNe hUe
    subst hAe hNe hUe
    simp only [DNode.subject, Sum.inl.injEq, Expr.letloc.injEq, Loc.mk.injEq] at hsubj
    obtain ⟨⟨-, h2⟩, h3, -⟩ := hsubj
    subst ρ₁ h3
    rcases hle with ⟨K', h⟩ | ⟨t', h⟩
    · cases h
    · simp only [LocExpr.after.injEq, LTy.mk.injEq, Loc.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨hAo, Or.inr ⟨hUa, hNa⟩⟩
  | _ =>
    simp only [DNode.subject, Sum.inl.injEq, reduceCtorEq, Expr.letloc.injEq] at hsubj <;>
      first
      | exact hsubj.elim
      | (obtain ⟨-, h, -⟩ := hsubj; rcases hle with ⟨K, h'⟩ | ⟨t, h'⟩ <;> rw [← h] at h' <;> cases h')

/-- lem:family-frontier. With `D`, `J`, `ρ`, `E = L'^ρ` and `f = front(E)` as
in lem:advance-claim-below: if `f(ε)` stands past every written cell at `ρ`,
then `f(π_c)` stands past every written cell at `ρ.π_c`, for every non-empty
path `π_c` of the type at `ρ`. -/
theorem lem_family_frontier (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {Lb : Atom} {Rb : Region} (hsb : SinglyBound J.e FD Lb Rb) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    {L L' : Atom} {ρ : Pos} {le : LocExpr} {e : Expr} (hsubj : Jn.subject = .inl (.letloc ⟨L, ρ⟩ le e))
    (hle : (∃ K, le = .advTags ⟨L', ρ⟩ K) ∨ (∃ t, le = .after ⟨t, ⟨L', ρ⟩⟩))
    (hA : ∃ l, AObs DD Θ J.A ⟨ρ.region, []⟩ (.loc l))
    {τ : Ty} (hτ : PosTy DD Θ ρ τ)
    (hf : ((front DD Θ S M J.N ⟨L', ρ⟩).ix [] : ℤ) > S.maxIdx ρ) :
    ∀ πc, PathOf DD τ πc → πc ≠ [] →
      ((front DD Θ S M J.N ⟨L', ρ⟩).ix πc : ℤ) > S.maxIdx (ρ.extend πc) := by
  intro πc hπc hne
  set f := front DD Θ S M J.N ⟨L', ρ⟩ with hfdef
  have hWO : WriteOnce S := hwl.2
  -- `f` is `E`'s own member-boundary cursor
  obtain ⟨hEA, hEm⟩ := advance_entry hJin hsubj hle
  -- the node's `Θ` extends the root's and agrees with it at `ρ`'s region (`hA`)
  replace hEA : AObs DD Θ J.A ρ (.loc ⟨L', ρ⟩) := by
    obtain ⟨l, hl⟩ := hA
    exact (AObs.theta_congr (q := ρ) (hl.theta_ext_eq (DNode.subAt_theta_ext hJ)) _).2 hEA
  have hmem : (⟨L', ρ⟩ : Loc) ∈ J.N ∨ (⟨L', ρ⟩ : Loc) ∈ J.U := hEm.imp id And.left
  have hMF : MFront DD Θ S M J.N J.U ⟨L', ρ⟩ f := by
    rcases hEm with hN | ⟨hU, hN⟩
    · obtain ⟨c, hc, -⟩ := hswf.nursery _ hN
      exact Or.inl ⟨hN, by rw [hfdef, front_eq_of_mem hM hN hc, MGet_eq hM hc]⟩
    · obtain ⟨c, hc, -, τE, cu, hτE, ⟨DE⟩⟩ := hswf.claimsWalk _ hU
      exact Or.inr ⟨hU, by rw [hfdef, front_of_vwf hwf hWO hM hN hc hτE DE, endOf_of_vwf hwf hWO hM hc hτE DE]⟩
  have hdefE : MDef DD Θ M ⟨L', ρ⟩ := by
    rcases hEm with hN | ⟨hU, -⟩
    · obtain ⟨c, hc, -⟩ := hswf.nursery _ hN; exact ⟨c, hc⟩
    · obtain ⟨c, hc, -⟩ := hswf.claimsWalk _ hU; exact ⟨c, hc⟩
  by_contra hfail
  rw [gt_iff_lt, not_lt] at hfail
  -- A. a written cell witnessing the failure
  obtain ⟨-, -, hempty, hsome⟩ := Store.maxIdx_spec S (ρ.extend πc)
  have hnon : (S.domAt (ρ.extend πc)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hempty h
    omega
  obtain ⟨b, hb, hbeq⟩ := hsome hnon
  have hfb : f.ix πc ≤ b := by omega
  -- B. coverage of `b`
  have halloc : ρ.extend πc ∈ AllocPos DD Θ M := by obtain ⟨K, hK⟩ := hb; exact hwl.1 _ hK
  obtain ⟨lu, hlu, π₂, τu, hτu, hπ₂, hpos, hlo, hhi⟩ := hswf.claimsCover _ halloc b hb
  have hpath : lu.pos.path ++ π₂ = ρ.path ++ πc := by
    have := congrArg Pos.path hpos; simpa [Pos.extend] using this.symm
  have hreg : lu.pos.region = ρ.region := by
    have := congrArg Pos.region hpos; simpa [Pos.extend] using this.symm
  have hlen : ∀ {p q : Path}, ρ.extend p = ρ.extend q → p = q := fun h => by
    simpa [Pos.extend] using h
  -- D. the covering member stands at `ρ` or below it
  have caseD : ρ.path <+: lu.pos.path → False := by
    rintro ⟨πd, hd⟩
    have hlupos : lu = ⟨lu.atom, ρ.extend πd⟩ := by
      obtain ⟨a, ⟨r, p⟩⟩ := lu
      simp only at hreg hd ⊢
      subst hreg hd
      rfl
    have hdc : πd ++ π₂ = πc := by
      rw [← hd, List.append_assoc] at hpath; exact List.append_cancel_left hpath
    subst hdc
    rw [hlupos] at hlu hhi
    by_cases hd0 : πd = []
    · -- D1: member-front at `ρ`
      subst hd0
      simp only [List.nil_append, Pos.extend_nil] at hlu hhi hπc hfb
      have hdefu : MDef DD Θ M ⟨lu.atom, ρ⟩ := by
        obtain ⟨c, hc, -⟩ := hswf.claimsWalk _ hlu; exact ⟨c, hc⟩
      have h := hswf.memberFront ρ ⟨L', ρ⟩ hEA lu.atom (Or.inr hlu) hdefu τ π₂ hτ hπc
        (endOf DD Θ S M ⟨lu.atom, ρ⟩) (Or.inr ⟨hlu, rfl⟩)
      rw [← hfdef] at h
      omega
    · -- D2: lem:advance-claim-below at `π_d`
      obtain ⟨τd, hTd, hπ₂'⟩ := PathOf.split hπc
      have h := (lem_advance_claim_below hwf D hcc hwl hswf hM hAwf hsb hout hJ hJin hsubj hle hA hτ
        hTd.pathOf hd0 hlu).2.2 τd hTd π₂ hπ₂'
      rw [← hfdef] at h
      omega
  have hpre₁ : lu.pos.path <+: ρ.path ++ πc := ⟨π₂, hpath⟩
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append ρ.path πc) hpre₁ with h | ⟨α, hα⟩
  · exact caseD h
  by_cases hα0 : α = []
  · exact caseD ⟨[], by rw [← hα, hα0]; simp⟩
  -- E. the covering member stands at a proper prefix of `ρ`
  obtain ⟨cw, hcw, -, τ', cu, hτ', ⟨Dw⟩⟩ := hswf.claimsWalk lu hlu
  obtain rfl : τu = τ' := PosTy.functional hτu hτ'
  have hend := endOf_of_vwf hwf hWO hM hcw hτ' Dw
  have hMw := MGet_eq hM hcw
  rw [hMw] at hlo; rw [hend] at hhi
  subst hMw
  have hπ₂eq : π₂ = α ++ πc := by
    rw [← hα, List.append_assoc] at hpath; exact List.append_cancel_left hpath
  have hbpos : lu.pos.extend π₂ = ρ.extend πc := hpos.symm
  obtain ⟨κ, πr, rfl⟩ : ∃ κ πr, πc = κ :: πr := by
    cases πc with
    | nil => exact absurd rfl hne
    | cons κ πr => exact ⟨κ, πr, rfl⟩
  -- E1. `b` is read by `L_u`'s traversal at `π''`
  have de := lem_deep_extent hWO Dw π₂ hπ₂
  have hπ₂ne : π₂ ≠ [] := by rw [hπ₂eq]; simp
  have hrd : VWF.ReadAt ⟨_, _, _, _, Dw⟩ ⟨lu.pos.extend π₂, b⟩ π₂ := by
    rcases de.2.2.1 b hlo hhi with h | h
    · have := de.2.2.2 hπ₂ne (lt_of_le_of_lt hlo hhi); rwa [← h] at this
    · exact h
  rw [hπ₂eq] at hrd
  -- E2. the parent use and its own tag cell at `ρ`
  obtain ⟨Nu, hUN, -, Nj, hfac, hRj, -⟩ := lem_read_address hWO _ _ α πr κ.con κ.idx hrd
  have hbmem : (⟨lu.pos.extend π₂, b⟩ : Addr) ∈ Nu.2.2.2.2.reads DD := by
    rw [hπ₂eq]; exact (VWF.facSub_subDeriv hfac).reads_sub hRj.mem_reads
  have hNpos : Nu.1 = ρ := by
    rw [hUN.pos]
    show lu.pos.extend α = ρ
    have e : ρ = ⟨ρ.region, ρ.path⟩ := rfl
    rw [e]; simp only [Pos.extend, hreg, hα]
  have hbne : (⟨lu.pos.extend π₂, b⟩ : Addr) ≠ Nu.2.2.2.2.rootCell DD := by
    intro h
    simp only [VWF.rootCell, Addr.mk.injEq] at h
    have h1 := h.1
    rw [hbpos, hNpos] at h1
    have := congrArg (fun p : Pos => p.path.length) h1
    simp [Pos.extend] at this
  -- E3. node order
  have htw := VWF.rootCell_written Nu
  obtain ⟨nt, hnt⟩ := stamp_of_mem htw
  obtain ⟨nb, hnb⟩ := stamp_of_mem hb
  have hnb' : Stamp S ⟨lu.pos.extend π₂, b⟩ nb := by rw [hbpos]; exact hnb
  have hgt := hswf.nodeOrder lu hlu τu cu Dw hτu _ hUN.subDeriv _ hbmem hbne nt nb hnt hnb'
  -- E4. cursor cut at `E`, paths `ε` and `π_c`
  have hrc : Nu.2.2.2.2.rootCell DD = ⟨ρ, Nu.2.1.idx⟩ :=
    congrArg (fun q => (⟨q, Nu.2.1.idx⟩ : Addr)) hNpos
  have htdom0 : Nu.2.1.idx ∈ S.domAt ρ := by rw [hrc] at htw; exact htw
  have htdom : Nu.2.1.idx ∈ S.domAt ((⟨L', ρ⟩ : Loc).pos.extend []) := by
    rw [Pos.extend_nil]; exact htdom0
  have hnt' : Stamp S ⟨(⟨L', ρ⟩ : Loc).pos.extend [], Nu.2.1.idx⟩ nt := by
    rw [Pos.extend_nil, ← hrc]; exact hnt
  have hlt : Nu.2.1.idx < f.ix [] := by
    have := (Store.maxIdx_spec S ρ).1 _ htdom0
    omega
  have hcut := hswf.cursorCut ⟨L', ρ⟩ hmem hdefE τ [] (κ :: πr) hτ (.nil _) hπc ⟨κ :: πr, by simp⟩
    f hMF _ htdom hlt b hb hfb nt nb hnt' hnb
  omega

end SoCal
