/-
lem:claim-descends (decreasing constructor-consumption sequence): step A
refutes a `letloc` binding a root-pending atom through
lem:nursery-exit's four removal forms and def:singlybound's scope; later atoms
are the root `C`'s; step B applies lem:chain-dense to the prefix of the chain
up to the consumed link.
-/
import SoCal.Results.RootAtomUnbound
import SoCal.Results.ChainDense

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}


/-! ### The descending sequence -/

theorem LocExpr.pred_atom_mem {e : LocExpr} {l : Loc} (h : e.pred = some l) : l.atom ∈ locAtoms e.locs := by
  cases e <;> simp only [LocExpr.pred, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [LocExpr.locs, locAtoms]

/-! ### One chain-site step (lem:claim-descends step B, lem:claim-ascent C2) -/

/-- A T-DataConstructor `C₁` consuming, at its self-recursive chain site (its
destination at the consumed location's own position), a location on an atom no
`letloc` binds: its destination's atom is bound by no `letloc` either, the
destination stands in `E`'s input `N`, and its root index is strictly below the
consumed location's. The chain's entries from the consumed link down are the
root `C`'s (lem:cenv, lem:pinned), and lem:chain-dense applies to that prefix. -/
theorem chain_site_step (E : DNode DD FD) (hcc : E.CC) {S : Store} {M : MEnv}
    (hwo : WriteOnce S) (hcr : CReal DD E.theta S E.inC M) (hM : MEnv.WF DD E.theta M)
    (hnur : SWFNursery DD E.theta E.inN M S)
    {c₁ : List ℕ} {C₁ : DNode DD FD} (hC₁ : E.subAt c₁ = some C₁) (hrC : C₁.rule = .tData)
    (hC₁b : ((c₁, false) : Boundary) ∈ Boundaries E) {l : Loc} (hfree : FreeAtom E l.atom)
    (hU : l ∈ C₁.inU) (hU' : l ∉ C₁.outU) (hsite : C₁.resLoc.pos = l.pos) :
    FreeAtom E C₁.resLoc.atom ∧ C₁.resLoc ∈ E.inN ∧
      ∀ c c', MRes DD E.theta M l c → MRes DD E.theta M C₁.resLoc c' → c'.idx < c.idx := by
  have hs := lem_claim_site C₁ hrC hU hU'
  cases C₁ with
  | p _ JC DC' => cases DC'; simp [DNode.rule] at hrC
  | e Θ JC DC' =>
    cases DC' with
    | tData Γc Sgc Cc Ac Nc Uc K₁ L₁ ρC vsC τC τRC τs ls₁ ls₁' F hK₁ hRC hτC hnC hl₀ hfac htags hafter hNC
        hlinkC hNchain hbelow hAentry hUfac hUself hFC Dfac Dself =>
      simp only [DNode.resLoc] at hsite ⊢
      rcases hs.1 with ⟨⟨-, j', -, -, hxp⟩, -⟩ | ⟨⟨-, t, ht, hxt, -⟩, -⟩
      · exfalso
        rw [← hsite] at hxp
        have := congrArg (fun p : Pos => p.path.length) hxp
        simp [Pos.child] at this
      have hNc : ∀ {x : Loc}, x ∈ Nc → x ∈ BoundaryN E (c₁, false) := fun h => by
        rw [BoundaryN_at hC₁]; exact h
      have rootE : ∀ (k : Loc) (e : LocExpr), FreeAtom E k.atom → Cc k = some e → E.inC k = some e := by
        intro k e hk h
        rcases E.inC_decomp c₁ (DNode.e _ _ _) hC₁ k e h with hr | ⟨a₂, r, B, -, -, hB, hBe⟩
        · exact hr
        · exact absurd ⟨a₂, B, k, hB, DNode.letlocEntry_binder hBe, rfl⟩ hk
      have argFree : ∀ (k : Loc) (e : LocExpr) (l' : Loc), E.inC k = some e → e.pred = some l' →
          FreeAtom E l'.atom := fun k e l' h hp =>
        freeAtom_of_rootC E ⟨k, e, h, Or.inr (LocExpr.pred_atom_mem hp)⟩
      set m := numFactored τs τC with hm
      have hmle : m ≤ τs.length := numFactored_le τs τC
      have hp : τs.length - m > 0 := by omega
      have afterFree : ∀ d, d ≤ t → FreeAtom E (ls₁' (t - d)) := by
        intro d
        induction d with
        | zero => intro _; rw [Nat.sub_zero, show ls₁' t = l.atom by rw [hxt]]; exact hfree
        | succ d ih' =>
          intro hd
          have hC := hafter (t - d) (by omega) (by omega)
          have e1 := rootE _ _ (ih' (by omega)) hC
          have := argFree _ _ _ e1 rfl
          simp only at this
          rwa [show t - (d + 1) = t - d - 1 by omega]
      have tag0 : FreeAtom E (ls₁' 0) := by simpa using afterFree t le_rfl
      have tagE := rootE _ _ tag0 (htags hp)
      have facFree : ∀ d, d ≤ m → FreeAtom E (ls₁ (m - d)) := by
        intro d
        induction d with
        | zero => intro _; simpa using argFree _ _ _ tagE rfl
        | succ d ih' =>
          intro hd
          have hlt : m - d - 1 < τs.length := by omega
          have hC := hfac (m - d) (by omega) (by omega) τs[m - d - 1] (List.getElem?_eq_getElem hlt)
          have e1 := rootE _ _ (ih' (by omega)) hC
          have := argFree _ _ _ e1 rfl
          simp only at this
          rwa [show m - (d + 1) = m - d - 1 by omega]
      have L1free : FreeAtom E L₁ := by rw [← hl₀]; simpa using facFree m le_rfl
      have hfac' : ∀ jj, 1 ≤ jj → jj ≤ m → ∃ tt, E.inC ⟨ls₁ jj, ρC⟩ =
          some (.advField ⟨ls₁ (jj - 1), ρC⟩ K₁ jj tt) := by
        intro jj h1 h2
        have hlt : jj - 1 < τs.length := by omega
        refine ⟨_, rootE _ _ ?_ (hfac jj h1 h2 τs[jj - 1] (List.getElem?_eq_getElem hlt))⟩
        simpa [show m - (m - jj) = jj by omega] using facFree (m - jj) (by omega)
      have hafter' : ∀ k, 1 ≤ k → k ≤ t → E.inC ⟨ls₁' k, ρC⟩ =
          some (.after ⟨τC, ⟨ls₁' (k - 1), ρC⟩⟩) := by
        intro k h1 h2
        refine rootE _ _ ?_ (hafter k h1 (by omega))
        simpa [show t - (t - k) = k by omega] using afterFree (t - k) (by omega)
      obtain ⟨-, item2, item3, -⟩ := lem_chain_dense hwo hcr hM hfac' tagE hafter'
      have hdN : (⟨L₁, ρC⟩ : Loc) ∈ E.inN := by
        have := free_pending_root E hcc L1free hC₁b (hNc hNC)
        rw [BoundaryN_at (rfl : E.subAt [] = some E)] at this; exact this
      refine ⟨L1free, hdN, fun c c' hc hc' => ?_⟩
      obtain ⟨cd, hcd, -⟩ := hnur _ hdN
      have hcd0 : MRes DD E.theta M ⟨ls₁ 0, ρC⟩ cd := by rw [hl₀]; exact hcd
      have climb : ∀ k, k ≤ t → ∀ c, MRes DD E.theta M ⟨ls₁' k, ρC⟩ c → cd.idx + 1 ≤ c.idx := by
        intro k
        induction k with
        | zero => intro _ c hc; rw [item2 cd c hcd0 hc]
        | succ k ih' =>
          intro hk c hc
          obtain ⟨ck, hck⟩ := (hcr _ _ (hafter' (k + 1) (by omega) hk)).2.1 _ rfl
          simp only [Nat.add_sub_cancel] at hck
          exact (ih' (by omega) ck hck).trans (item3 k (by omega) ck c hck hc).le
      have := climb t le_rfl c (by rw [← hxt]; exact hc)
      rw [MRes.functional hM hc' hcd]; omega
    | _ => simp [DNode.rule] at hrC

/-- What lem:claim-descends concludes at the factored-field site: `K_z` (at
`cz`) on `β` after `Out(K_n)` (at `q`), at destination `L_z^{ρ₀}`, consuming
`L_z^{ρ₀.κ}`; `L_z^{ρ₀}` in `D`'s input `N` and the chain root of `A(ρ₀) = E`;
`E` pending (lem:live-prefix); `M(E)`'s projection at `κ` is `M(L_z^{ρ₀.κ})`
(lem:field-projection). -/
def Terminal (E : DNode DD FD) (J : Judg) (M : MEnv) (β : Set Boundary) (ρ₀ : Pos) (κ : Key)
    (z : Atom) (q : List ℕ) : Prop :=
  ∃ (cz : List ℕ) (Kz : DNode DD FD) (Ee : Loc), E.subAt cz = some Kz ∧ Kz.rule = .tData ∧
    (cz, false) ∈ β ∧ Kz.resLoc = ⟨z, ρ₀⟩ ∧ (⟨z, ρ₀.child κ⟩ : Loc) ∈ Kz.inU ∧
    (⟨z, ρ₀.child κ⟩ : Loc) ∉ Kz.outU ∧ FlowLe E (q, true) (cz, false) ∧
    (⟨z, ρ₀⟩ : Loc) ∈ J.N ∧ AObs DD E.theta J.A ρ₀ (.loc Ee) ∧ ChainRoot J.C Ee ⟨z, ρ₀⟩ ∧ Ee ∈ J.N ∧
    ∀ cE cz', MRes DD E.theta M Ee cE → MRes DD E.theta M ⟨z, ρ₀.child κ⟩ cz' → cE.proj [κ] = some cz'

/-- The descending sequence from `L_{s,0} = a` introduced at `p`, with its data
`n`, `ls`, `ks`: `n` self-recursive chain-site steps `K_1 … K_n`, each on `β`
after the previous one's `Out`, every `L_{s,i}^{ρ₀.κ}` pending at `D`'s input,
root indices strictly decreasing, and the terminal site. -/
abbrev DescendsWith (E : DNode DD FD) (J : Judg) (M : MEnv) (β : Set Boundary) (ρ₀ : Pos) (κ : Key)
    (a : Atom) (p : List ℕ) (n : ℕ) (ls : ℕ → Atom) (ks : ℕ → List ℕ) : Prop :=
  ls 0 = a ∧ ks 0 = p ∧
    (∀ i ≤ n, ∃ Ki, E.subAt (ks i) = some Ki ∧ Ki.rule = .tData ∧ (ks i, false) ∈ β ∧
      Ki.resLoc = ⟨ls i, ρ₀.child κ⟩) ∧
    (∀ i < n, ∃ Ki, E.subAt (ks (i + 1)) = some Ki ∧ (⟨ls i, ρ₀.child κ⟩ : Loc) ∈ Ki.inU ∧
      (⟨ls i, ρ₀.child κ⟩ : Loc) ∉ Ki.outU ∧ FlowLe E (ks i, true) (ks (i + 1), false)) ∧
    (∀ i ≤ n, (⟨ls i, ρ₀.child κ⟩ : Loc) ∈ J.N) ∧
    (∀ i < n, ∀ c c', MRes DD E.theta M ⟨ls i, ρ₀.child κ⟩ c → MRes DD E.theta M ⟨ls (i + 1), ρ₀.child κ⟩ c' →
      c'.idx < c.idx) ∧
    Terminal E J M β ρ₀ κ (ls n) (ks n)

/-- `Descends`: some such sequence exists. -/
abbrev Descends (E : DNode DD FD) (J : Judg) (M : MEnv) (β : Set Boundary) (ρ₀ : Pos) (κ : Key)
    (a : Atom) (p : List ℕ) : Prop :=
  ∃ (n : ℕ) (ls : ℕ → Atom) (ks : ℕ → List ℕ), DescendsWith E J M β ρ₀ κ a p n ls ks

/-- lem:claim-descends (Decreasing constructor-consumption sequence).
Hypotheses: `S` a write log at `AllocatedPositions(M)`; `D`
clause-complete with inputs a configuration's, store well-formedness of its
components, `M` and `A` of their sorts; binder uniqueness and scope; output `U`
at `ε`; `A` holding a location at `R.ε` (`R = ρ₀.region`); `π = π₀.κ` with
`κ = (DC, j)` (`ρ₀ = R.π₀`); `K₀` (at `p₀`) a T-DataConstructor at destination
`L_{s,0}^{R.π}`, pending at `D`'s input; `β` a branch containing `In(K₀)` (every
branch reaches `Out(D)`). Conclusion: `Descends`. `⊢wfdecl` is not used and is
dropped (stronger). -/
theorem lem_claim_descends {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {ρ₀ : Pos} {κ : Key} (hA : ∃ l, AObs DD Θ J.A ⟨ρ₀.region, []⟩ (.loc l))
    {p₀ : List ℕ} {K₀ : DNode DD FD} (hK₀ : (DNode.e _ J D).subAt p₀ = some K₀) (hr₀ : K₀.rule = .tData)
    {a₀ : Atom} (hres₀ : K₀.resLoc = ⟨a₀, ρ₀.child κ⟩) (hN₀ : (⟨a₀, ρ₀.child κ⟩ : Loc) ∈ J.N)
    {β : Set Boundary} (hβ : IsBranch (DNode.e _ J D) β) (hp₀β : (p₀, false) ∈ β) :
    Descends (DNode.e _ J D) J M β ρ₀ κ a₀ p₀ := by
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  have hcr : CReal DD Θ S E.inC M := hswf.constraints
  -- the position's type, from `K₀`'s own typing: `typeAt(τ_R, π₀) = τ₀`, `(DC,j) ∈ paths(τ₀)`
  obtain ⟨τR, τ₀, hΘR, hτπ₀, hτκ⟩ : ∃ τR τ₀, Θ ρ₀.region = some τR ∧ TypeAt DD τR ρ₀.path τ₀ ∧
      PathOf DD τ₀ [κ] := by
    cases K₀ with
    | p _ J' D' => cases D'; simp [DNode.rule] at hr₀
    | e Θn J' D' =>
      -- `K₀`'s `Θ` extends the root's, which covers `ρ₀`'s region (`hA`)
      have hext : Theta.Ext Θ Θn := DNode.subAt_theta_ext hK₀
      obtain ⟨_, hobs₀⟩ := hA
      obtain ⟨τ', hΘ', -⟩ := hobs₀.1
      cases D' with
      | tData Γ Sg C A N U K L ρK vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
          hNchain hbelow hAentry hUfac hUself hF Dfac Dself =>
        simp only [DNode.resLoc, Loc.mk.injEq] at hres₀
        obtain ⟨-, rfl⟩ := hres₀
        obtain ⟨τ₀, h1, h2⟩ := PathOf.split hτ.pathOf
        have hR' : Θn ρ₀.region = some τR := by simpa [Pos.child] using hR
        obtain rfl : τ' = τR := Option.some.inj ((hext _ _ hΘ').symm.trans hR')
        exact ⟨τ', τ₀, hΘ', h1, h2⟩
      | _ => simp [DNode.rule] at hr₀
  -- the allocation entry at `ρ₀`
  obtain ⟨Ee, hobs⟩ : ∃ Ee, AObs DD Θ J.A ρ₀ (.loc Ee) := by
    obtain ⟨l₀, -, hobs₀⟩ := hA
    obtain ⟨F, L₁, hF, -, -⟩ := hobs₀.resolve_left (fun ⟨_, h⟩ => by cases h)
    obtain ⟨τ₁, hΘ₁, htot⟩ := hAwf _ F hF
    rw [hΘR] at hΘ₁; cases hΘ₁
    obtain ⟨L₂, hL₂⟩ := Option.isSome_iff_exists.1 ((htot ρ₀.path).2 hτπ₀.pathOf)
    exact ⟨⟨L₂, ρ₀⟩, ⟨τR, hΘR, hτπ₀.pathOf⟩, Or.inr ⟨F, L₂, hF, hL₂, rfl⟩⟩
  have hEpos : Ee.pos = ρ₀ := hobs.pos
  have hcpath : (ρ₀.child κ).path ≠ [] := by simp [Pos.child]
  -- the recursion, on the root index of `M(L_{s,i})`
  have key : ∀ Nb, ∀ (a : Atom) (p : List ℕ) (K : DNode DD FD), E.subAt p = some K →
      K.rule = .tData → K.resLoc = ⟨a, ρ₀.child κ⟩ → (p, false) ∈ β →
      (⟨a, ρ₀.child κ⟩ : Loc) ∈ J.N → FreeAtom E a →
      (∀ c, MRes DD Θ M ⟨a, ρ₀.child κ⟩ c → c.idx < Nb) → Descends E J M β ρ₀ κ a p := by
    intro Nb
    induction Nb using Nat.strong_induction_on with
    | _ Nb ih =>
    intro a p K hK hrK hres hpβ haN hfree hbound
    have hxE : (⟨a, ρ₀.child κ⟩ : Loc) ∉ BoundaryU E ([], true) := by
      intro h
      have h' : (⟨a, ρ₀.child κ⟩ : Loc) ∈ J.U' := by simpa [BoundaryU, DNode.subAt, hEdef, DNode.outU] using h
      exact hcpath (hout _ h')
    obtain ⟨c₁, ⟨C₁, hC₁, hrC₁, hc₁β, -, hU₁, hU₁'⟩, hpc, -, -⟩ :=
      cor_claim_removal_first E hcc' hK (Or.inl hrK) hres.symm hxE (Or.inr hcpath) hβ hpβ
    have hs := lem_claim_site C₁ hrC₁ hU₁ hU₁'
    have hC₁nv : ¬ E.IsValuePremiseAt c₁ := (hβ.1 hc₁β).2
    obtain ⟨cl, hcl, -⟩ := hswf.nursery _ haN
    cases C₁ with
    | p _ JC DC' => cases DC'; simp [DNode.rule] at hrC₁
    | e Θn JC DC' =>
      cases DC' with
      | tData Γc Sgc Cc Ac Nc Uc K₁ L₁ ρC vsC τC τRC τs ls₁ ls₁' F hK₁ hRC hτC hnC hl₀ hfac htags hafter hNC
          hlinkC hNchain hbelow hAentry hUfac hUself hFC Dfac Dself =>
        have hNc : ∀ {x : Loc}, x ∈ Nc → x ∈ BoundaryN E (c₁, false) := fun h => by
          rw [BoundaryN_at hC₁]; exact h
        rcases hs.1 with ⟨⟨hxa, j', -, -, hxp⟩, -⟩ | ⟨⟨hxp, t, ht, hxt, -⟩, -⟩
        · -- the factored-field site: the sequence ends here
          simp only at hxa hxp
          subst hxa
          have hρC : ρC = ρ₀ := by
            obtain ⟨R₁, p₁⟩ := ρC
            obtain ⟨R₀', p₀'⟩ := ρ₀
            simp only [Pos.child, Pos.mk.injEq] at hxp ⊢
            obtain ⟨h1, h2⟩ := hxp
            exact ⟨h1.symm, (List.append_inj' h2 rfl).1.symm⟩
          subst hρC
          have hz : (⟨a, ρC⟩ : Loc) ∈ J.N := by
            have := free_pending_root E hcc' hfree (hβ.1 hc₁β) (hNc hNC)
            rw [BoundaryN_at (rfl : E.subAt [] = some E)] at this; exact this
          have hspan : Spans DD Θ J.N a ρC := ⟨[κ], τ₀, by simp, ⟨τR, hΘR, hτπ₀⟩, hτκ, haN⟩
          have hroot := hswf.straddler ρC Ee hobs a hz hspan
          obtain ⟨ea, ep⟩ := Ee
          simp only at hEpos; subst hEpos
          have live := lem_live_prefix D hcc hswf hM hobs hroot hz haN hC₁ rfl rfl hU₁ hU₁'
          have hroot' := hroot
          obtain ⟨-, -, k, lsr, h0r, hkr, hlinks⟩ := hroot'
          obtain ⟨lp1, lp2, lp4⟩ := live k lsr h0r hkr hlinks
          have hEN : (⟨ea, ep⟩ : Loc) ∈ J.N := by have := lp1 k le_rfl; rwa [hkr] at this
          have hproj := field_projection_eq hwl.2 hM hcr hobs hroot
            ⟨k, lsr, h0r, hkr, fun i h1 h2 => by
              obtain ⟨tt, htt⟩ := lp2 i h1 h2
              exact ⟨i, tt, by omega, htt⟩⟩ haN rfl
          exact ⟨0, fun _ => a, fun _ => p, rfl, rfl,
            fun i hi => by obtain rfl : i = 0 := by omega
                           exact ⟨K, hK, hrK, hpβ, hres⟩,
            fun i hi => absurd hi (by omega), fun i hi => haN, fun i hi => absurd hi (by omega),
            c₁, _, ⟨ea, ep⟩, hC₁, rfl, hc₁β, rfl, hU₁, hU₁', hpc, hz, hobs, hroot, hEN, hproj⟩
        · -- the self-recursive chain site: the destination continues the sequence
          simp only at hxp
          subst hxp
          obtain ⟨L1free, hdN, hlt'⟩ := chain_site_step E hcc' hwl.2 hcr hM hswf.nursery hC₁ rfl (hβ.1 hc₁β)
            (l := ⟨a, ρ₀.child κ⟩) hfree hU₁ hU₁' rfl
          simp only [DNode.resLoc] at L1free hdN hlt'
          obtain ⟨cd, hcd, -⟩ := hswf.nursery _ hdN
          have hlt : cd.idx < cl.idx := hlt' cl cd hcl hcd
          have hdesc := ih cl.idx (hbound cl hcl) L₁ c₁ _ hC₁ rfl rfl hc₁β hdN L1free
            (fun c hc => by rw [MRes.functional hM hc hcd]; exact hlt)
          obtain ⟨n', ls', ks', h0', hk0', hnodes, hcons, hpend, hidx, hterm⟩ := hdesc
          refine ⟨n' + 1, fun i => if i = 0 then a else ls' (i - 1),
            fun i => if i = 0 then p else ks' (i - 1), by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            rcases Nat.eq_zero_or_pos i with rfl | hi0
            · exact ⟨K, by simpa using hK, hrK, by simpa using hpβ, by simpa using hres⟩
            · obtain ⟨Ki, h1, h2, h3, h4⟩ := hnodes (i - 1) (by omega)
              exact ⟨Ki, by simpa [show i ≠ 0 by omega] using h1, h2, by simpa [show i ≠ 0 by omega] using h3,
                by simpa [show i ≠ 0 by omega] using h4⟩
          · intro i hi
            rcases Nat.eq_zero_or_pos i with rfl | hi0
            · refine ⟨_, by simpa [hk0'] using hC₁, by simpa using hU₁, by simpa using hU₁', ?_⟩
              simpa [hk0'] using hpc
            · obtain ⟨Ki, h1, h2, h3, h4⟩ := hcons (i - 1) (by omega)
              have e1 : i + 1 - 1 = i - 1 + 1 := by omega
              refine ⟨Ki, ?_, ?_, ?_, ?_⟩ <;>
                simpa [show i ≠ 0 by omega, e1] using (by assumption)
          · intro i hi
            rcases Nat.eq_zero_or_pos i with rfl | hi0
            · simpa using haN
            · simpa [show i ≠ 0 by omega] using hpend (i - 1) (by omega)
          · intro i hi c c' hc hc'
            rcases Nat.eq_zero_or_pos i with rfl | hi0
            · simp only [if_true, zero_add, one_ne_zero, if_false, Nat.sub_self, h0'] at hc hc'
              rw [MRes.functional hM hc hcl, MRes.functional hM hc' hcd]; exact hlt
            · have e1 : i + 1 - 1 = i - 1 + 1 := by omega
              simp only [show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, if_false, e1] at hc hc'
              exact hidx (i - 1) (by omega) c c' hc hc'
          · simpa using hterm
      | _ => simp [DNode.rule] at hrC₁
  obtain ⟨c₀, hc₀, -⟩ := hswf.nursery _ hN₀
  exact key (c₀.idx + 1) a₀ p₀ K₀ hK₀ hr₀ hres₀ hp₀β hN₀
    (rootN_free E hcc' hnd hsc hN₀) (fun c hc => by rw [MRes.functional hM hc hc₀]; omega)

end SoCal
