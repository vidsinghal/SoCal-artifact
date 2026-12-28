/-
lem:claim-ascent (parent-field consumption): Part B shows
the consumable atom bound by no `letloc` through lem:claim-removal,
lem:claim-site and def:singlybound's scope; C2 is lem:claim-descends's chain
step (`chain_site_step`, chain-dense on the prefix) followed by that lemma.
-/
import SoCal.Results.ClaimDescends

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Along a descending sequence the root index never rises. -/
theorem DescendsWith.idx_le {E : DNode DD FD} {J : Judg} {M : MEnv} {β : Set Boundary} {ρ₀ : Pos}
    {κ : Key} {a : Atom} {p : List ℕ} {n : ℕ} {ls : ℕ → Atom} {ks : ℕ → List ℕ} {S : Store}
    (hM : MEnv.WF DD E.theta M) (hnur : SWFNursery DD E.theta J.N M S)
    (h : DescendsWith E J M β ρ₀ κ a p n ls ks) :
    ∀ i ≤ n, ∀ c₀ cᵢ, MRes DD E.theta M ⟨ls 0, ρ₀.child κ⟩ c₀ → MRes DD E.theta M ⟨ls i, ρ₀.child κ⟩ cᵢ →
      cᵢ.idx ≤ c₀.idx := by
  obtain ⟨-, -, -, -, hpend, hidx, -⟩ := h
  intro i
  induction i with
  | zero => intro _ c₀ cᵢ h₀ hᵢ; rw [MRes.functional hM hᵢ h₀]
  | succ i ih =>
    intro hi c₀ cᵢ h₀ hᵢ
    obtain ⟨cp, hcp, -⟩ := hnur _ (hpend i (by omega))
    exact (hidx i (by omega) cp cᵢ hcp hᵢ).le.trans (ih (by omega) c₀ cp h₀ hcp)

/-- lem:claim-ascent (Parent-field consumption). Under
lem:claim-descends's root-configuration hypotheses, let `L_u^{ρ₁.κ}` stand in
`D`'s input `U` (`ρ₁ = R.π`, `κ` a key) and `β` be a branch containing `In(D)`.
The least consumer `C` of `L_u^{ρ₁.κ}` on `β` exists, and exactly one of:
(A) `C` consumes it at the factored-field site, at destination `L_u^{ρ₁}`, which
stands in `D`'s input `N` (`K := C`, `L_d := L_u`); (B) `C` consumes it at the
self-recursive chain site, at destination `L_a^{ρ₁.κ}` in `D`'s input `N`, and
lem:claim-descends from `L_a` and `C` gives the sequence ending at `K := K_z`,
`L_d := L_z`, with the root index of `M(L_z^{ρ₁.κ})` strictly below that of
`M(L_u^{ρ₁.κ})`. `⊢wfdecl` is not used and is dropped (stronger). -/
theorem lem_claim_ascent {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {ρ₁ : Pos} {κ : Key} (hA : ∃ l, AObs DD Θ J.A ⟨ρ₁.region, []⟩ (.loc l))
    {Lu : Atom} (hU : (⟨Lu, ρ₁.child κ⟩ : Loc) ∈ J.U)
    {β : Set Boundary} (hβ : IsBranch (DNode.e _ J D) β) (hin : (([], false) : Boundary) ∈ β) :
    ∃ (c₁ : List ℕ) (C : DNode DD FD), (DNode.e _ J D).subAt c₁ = some C ∧ C.rule = .tData ∧
      (c₁, false) ∈ β ∧ (⟨Lu, ρ₁.child κ⟩ : Loc) ∈ C.inU ∧ (⟨Lu, ρ₁.child κ⟩ : Loc) ∉ C.outU ∧
      (∀ c', ConsumesOn (DNode.e _ J D) β ⟨Lu, ρ₁.child κ⟩ c' → FlowLe (DNode.e _ J D) ([], false) (c', false) →
        FlowLe (DNode.e _ J D) (c₁, false) (c', false)) ∧
      Xor' (C.resLoc = ⟨Lu, ρ₁⟩ ∧ (⟨Lu, ρ₁⟩ : Loc) ∈ J.N)
        (∃ (La : Atom) (n : ℕ) (ls : ℕ → Atom) (ks : ℕ → List ℕ), C.resLoc = ⟨La, ρ₁.child κ⟩ ∧
          (⟨La, ρ₁.child κ⟩ : Loc) ∈ J.N ∧ DescendsWith (DNode.e _ J D) J M β ρ₁ κ La c₁ n ls ks ∧
          ∀ c c', MRes DD Θ M ⟨Lu, ρ₁.child κ⟩ c → MRes DD Θ M ⟨ls n, ρ₁.child κ⟩ c' → c'.idx < c.idx) := by
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  have hcr : CReal DD Θ S E.inC M := hswf.constraints
  have hUb : (⟨Lu, ρ₁.child κ⟩ : Loc) ∈ BoundaryU E ([], false) := by
    rw [BoundaryU_at (rfl : E.subAt [] = some E)]; exact hU
  have hxE : (⟨Lu, ρ₁.child κ⟩ : Loc) ∉ BoundaryU E ([], true) := by
    intro h
    have h' : (⟨Lu, ρ₁.child κ⟩ : Loc) ∈ J.U' := by simpa [BoundaryU, DNode.subAt, hEdef, DNode.outU] using h
    have := hout _ h'
    simp [Pos.child] at this
  obtain ⟨c₁, ⟨C, hC, hrC, hc₁β, -, hxC, hxC'⟩, -, hleast, -⟩ :=
    cor_claim_removal_reader_first E hcc' hUb hxE (Or.inr (by simp [Pos.child])) hβ hin
  have hfreeU : FreeAtom E Lu := rootU_free E hcc' hnd hsc (x := ⟨Lu, ρ₁.child κ⟩) hU
  have hs := lem_claim_site C hrC hxC hxC'
  have hc₁b : ((c₁, false) : Boundary) ∈ Boundaries E := hβ.1 hc₁β
  have hnepos : ρ₁.child κ ≠ ρ₁ := by
    intro h
    have := congrArg (fun p : Pos => p.path.length) h
    simp [Pos.child] at this
  refine ⟨c₁, C, hC, hrC, hc₁β, hxC, hxC', hleast, ?_⟩
  cases C with
  | p Θ JC DC' => cases DC'; simp [DNode.rule] at hrC
  | e Θ JC DC' =>
    cases DC' with
    | tData Γc Sgc Cc Ac Nc Uc K₁ L₁ ρC vsC τC τRC τs ls₁ ls₁' F hK₁ hRC hτC hnC hl₀ hfac htags hafter hNC
        hlinkC hNchain hbelow hAentry hUfac hUself hFC Dfac Dself =>
      rcases hs.1 with ⟨⟨hxa, j', -, -, hxp⟩, -⟩ | ⟨⟨hxp, t, ht, hxt, -⟩, -⟩
      · -- A: the factored-field site
        simp only at hxa hxp
        have hρC : ρC = ρ₁ := by
          obtain ⟨R₁, p₁⟩ := ρC
          obtain ⟨R₀', p₀'⟩ := ρ₁
          simp only [Pos.child, Pos.mk.injEq] at hxp ⊢
          obtain ⟨h1, h2⟩ := hxp
          exact ⟨h1.symm, (List.append_inj' h2 rfl).1.symm⟩
        subst hρC; subst hxa
        have hz : (⟨Lu, ρC⟩ : Loc) ∈ J.N := by
          have := free_pending_root E hcc' hfreeU hc₁b (by rw [BoundaryN_at hC]; exact hNC)
          rw [BoundaryN_at (rfl : E.subAt [] = some E)] at this; exact this
        refine Or.inl ⟨⟨rfl, hz⟩, ?_⟩
        rintro ⟨La, n, ls, ks, hres, -⟩
        simp only [DNode.resLoc, Loc.mk.injEq] at hres
        exact hnepos hres.2.symm
      · -- B: the self-recursive chain site, then lem:claim-descends
        simp only at hxp
        subst hxp
        obtain ⟨L1free, hdN, hlt'⟩ := chain_site_step E hcc' hwl.2 hcr hM hswf.nursery hC rfl hc₁b
          (l := ⟨Lu, ρ₁.child κ⟩) hfreeU hxC hxC' rfl
        simp only [DNode.resLoc] at L1free hdN hlt'
        obtain ⟨n, ls, ks, hdw⟩ := lem_claim_descends D hcc hwl hswf hM hAwf hsb hout hA hC rfl
          (a₀ := L₁) rfl hdN hβ hc₁β
        refine Or.inr ⟨⟨L₁, n, ls, ks, rfl, hdN, hdw, fun c c' hc hc' => ?_⟩, ?_⟩
        · obtain ⟨cd, hcd, -⟩ := hswf.nursery _ hdN
          have h0 : ls 0 = L₁ := hdw.1
          have hle := DescendsWith.idx_le hM hswf.nursery hdw n le_rfl cd c' (by rw [h0]; exact hcd) hc'
          exact lt_of_le_of_lt hle (hlt' c cd hc hcd)
        · rintro ⟨hres, -⟩
          simp only [DNode.resLoc, Loc.mk.injEq] at hres
          exact hnepos hres.2
    | _ => simp [DNode.rule] at hrC

end SoCal
