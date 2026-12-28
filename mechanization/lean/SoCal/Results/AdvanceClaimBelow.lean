/-
lem:advance-claim-below (descendant consumable-value bounds for location
advance): the head and argument atoms are refused a `letloc`
through lem:root-atom-unbound; Part A's Tags reading at `m = 0` orders `J`, the
recording advance `B` and the constructor `K_0` explicitly.
-/
import SoCal.Results.ConstructorClaimBelow

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Flow and replacement facts -/

/-- The flow into a subtree passes its root's `In` (the only generator entering
a subtree, `FlowEdge.entry`). -/
theorem FlowLe.enter_subtree {E : DNode DD FD} {x y : Boundary} (h : FlowLe E x y) {p : List ℕ}
    (hx : ¬ InSubtree p x) (hy : InSubtree p y) : FlowLe E x (p, false) := by
  obtain ⟨u, v, huv, hu, hv, hxu, -⟩ := exit_edge (P := fun b => ¬ InSubtree p b) h hx (by simpa using hy)
  have hv' : InSubtree p v := by simpa using hv
  obtain rfl := FlowEdge.entry huv hu hv'
  exact hxu.tail huv

/-- A replacement sequence ending at a location on a free atom, not starting
there, is refused at an advance whose own input holds that location pending:
its last step installs the location, which a `letloc` cannot (the atom is
free) and a T-DataConstructor does only by dropping it from `N` for good. -/
theorem entry_last_refuted (E : DNode DD FD) {K₀ : Boundary} {a₂ : List ℕ} {B : DNode DD FD}
    (hB : E.subAt a₂ = some B) (hrB : B.rule ≠ .tData) {ρ : Pos} {x : Loc} {z : Atom}
    (h : Relation.ReflTransGen (EntryStep E K₀ (a₂, false) ρ) x ⟨z, ρ⟩) (hne : x ≠ ⟨z, ρ⟩)
    (hfree : FreeAtom E z) (hzN : (⟨z, ρ⟩ : Loc) ∈ B.inN) : False := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨y, -, hstep⟩
  · exact hne he.symm
  obtain ⟨-, -, a₁, n₁, hn₁, -, ⟨hsr, hout₁, -⟩, -, hfl⟩ := hstep
  rcases StepFactsRule.cases hsr with hr₁ | ⟨b, hb, hba⟩
  · have hna : a₁ ≠ a₂ := by
      rintro rfl
      rw [DNode.subAt_functional hn₁ hB] at hr₁; exact hrB hr₁
    rcases Relation.ReflTransGen.cases_head hfl with h' | ⟨w, hw, hwl⟩
    · simp only [Prod.mk.injEq, and_true] at h'; exact hna h'
    have hw' := FlowEdge.from_removal hn₁ (Or.inl hr₁) hw
    simp only [DNode.postN, hr₁, reduceCtorEq, ite_false] at hw'
    subst hw'
    have hnot := free_not_reenter E (x := ⟨z, ρ⟩) hfree hwl
      (by rw [BoundaryN_at hn₁]; simpa using hout₁ hr₁)
    exact hnot (by rw [BoundaryN_at hB]; exact hzN)
  · exact hfree ⟨a₁, n₁, b, hn₁, hb, hba⟩

/-- Case B3 (as in lem:constructor-claim-below's B3): a
T-DataConstructor `K` at destination `L_u^ρ ∈ N`, consuming `L_u^{ρ.κ}` from the
root `U`. Its field links up to `j` are the root `C`'s — a link recorded by an
advance instead would have lem:entry-follows run from the root entry `E₀` to it,
refused at its last step (`entry_last_refuted`), or empty, which `hempty`
refuses. Then member-front at `ρ` bounds `endOf(L_u)` by `front(E₀)` below `κ`. -/
theorem acb_B3 (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M)
    {Lb : Atom} {Rb : Region} (hsb : SinglyBound J.e FD Lb Rb)
    {ρ : Pos} {E₀ : Loc} (hE₀ : AObs DD Θ J.A ρ (.loc E₀))
    {c₁ : List ℕ} {Kc : DNode DD FD} (hKc : (DNode.e _ J D).subAt c₁ = some Kc) (hrc : Kc.rule = .tData)
    {Lu : Atom} {κ : Key} (hres : Kc.resLoc = ⟨Lu, ρ⟩) (hLuN : (⟨Lu, ρ⟩ : Loc) ∈ J.N)
    (hxK : (⟨Lu, ρ.child κ⟩ : Loc) ∈ Kc.inU) (hxK' : (⟨Lu, ρ.child κ⟩ : Loc) ∉ Kc.outU)
    (hU₁ : (⟨Lu, ρ.child κ⟩ : Loc) ∈ J.U)
    (hempty : ∀ k : Atom, E₀ = ⟨k, ρ⟩ → (⟨k, ρ⟩ : Loc) ∈ J.N → ChainRoot J.C E₀ ⟨Lu, ρ⟩ → False)
    {τ : Ty} (hτ : PosTy DD Θ ρ τ) :
    ∀ πe, PathOf DD τ (κ :: πe) →
      (endOf DD Θ S M ⟨Lu, ρ.child κ⟩).ix πe ≤ (front DD Θ S M J.N E₀).ix (κ :: πe) := by
  intro πe hπκ
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  have hroot0 : E.subAt [] = some E := rfl
  have hWO : WriteOnce S := hwl.2
  have hKc' : E.subAt c₁ = some Kc := hKc
  have hs := lem_claim_site Kc hrc hxK hxK'
  have hKcv : ¬ E.IsValuePremiseAt c₁ := fun hv => by
    rcases DNode.rule_of_valuePremise hKc' hv with h | h <;> rw [hrc] at h <;> cases h
  have hKcb : ((c₁, false) : Boundary) ∈ Boundaries E := ⟨by rw [hKc']; rfl, hKcv⟩
  have hobs0 : AObs DD Θ (BoundaryA E ([], false)) ρ (.loc E₀) := by
    rw [BoundaryA_at hroot0]; exact hE₀
  have hfreeLu : FreeAtom E Lu :=
    (lem_root_atom_unbound E hcc' hnd hsc).1 _ (Or.inr (Or.inl ⟨_, hU₁, rfl⟩))
  obtain ⟨cx, hcx, -, τx, cu, hτx, ⟨Dx⟩⟩ := hswf.claimsWalk _ hU₁
  have hend : endOf DD Θ S M ⟨Lu, ρ.child κ⟩ = cu := endOf_of_vwf hwf hWO hM hcx hτx Dx
  cases Kc with
  | p _ JK DK => cases DK; simp [DNode.rule] at hrc
  | e Θk JK DK =>
  cases DK with
  | tData Γk Sgk Ck Ak Nk Uk K₂ L₂ ρ₂ vs₂ τ₂ τR₂ τs₂ lsK lsK' F₂ hK₂ hR₂ hτ₂ hn₂ hl₀₂ hfac₂ htags₂
      hafter₂ hN₂ hlink₂ hNchain₂ hbelow₂ hAentry₂ hUfac₂ hUself₂ hF₂ Dfac₂ Dself₂ =>
    simp only [DNode.resLoc, Loc.mk.injEq] at hres
    obtain ⟨hL₂, hρ₂⟩ := hres
    have e1 := hL₂.symm
    have e2 := hρ₂.symm
    subst e1 e2
    -- `K`'s `Θ` extends the root's, which types `ρ`'s region (`hE₀`): they agree there
    have hρk : Θ ρ.region = Θk ρ.region := hE₀.theta_ext_eq (DNode.subAt_theta_ext hKc)
    obtain ⟨j, hj1, hjm, hκ⟩ : ∃ j, 1 ≤ j ∧ j ≤ numFactored τs₂ τ₂ ∧ κ = ⟨K₂, j⟩ := by
      rcases hs.1 with ⟨⟨-, j', hj1, hj2, hxp⟩, -⟩ | ⟨⟨hxp, -⟩, -⟩
      · exact ⟨j', hj1, hj2, by simpa [Pos.child] using hxp⟩
      · exfalso
        have := congrArg (fun p : Pos => p.path.length) hxp
        simp [Pos.child] at this
    subst hκ
    have hm₂ : numFactored τs₂ τ₂ ≤ τs₂.length := numFactored_le _ _
    have hlinkK : ¬ InFieldLinks J.C ⟨Lu, ρ⟩ := fun ⟨le, h1, h2⟩ =>
      hlink₂ ⟨le, E.inC_mono c₁ _ hKc' _ _ h1, h2⟩
    -- `K`'s links `1 … j` are entries of `D`'s root `C`
    have hQ : ∀ k, k ≤ j → ∀ t, t ≤ k → FreeAtom E (lsK t) ∧
        (1 ≤ t → J.C ⟨lsK t, ρ⟩ = Ck ⟨lsK t, ρ⟩) := by
      intro k
      induction k with
      | zero =>
        intro _ t ht
        obtain rfl : t = 0 := by omega
        rw [hl₀₂]; exact ⟨hfreeLu, fun h => absurd h (by omega)⟩
      | succ k ih =>
        intro hk t ht
        rcases Nat.lt_or_ge t (k + 1) with ht' | ht'
        · exact ih (by omega) t (by omega)
        obtain rfl : t = k + 1 := by omega
        obtain ⟨hfk, -⟩ := ih (by omega) k le_rfl
        have hτk : k < τs₂.length := by omega
        have hKf := hfac₂ (k + 1) (by omega) (by omega) τs₂[k] (List.getElem?_eq_getElem hτk)
        simp only [Nat.add_sub_cancel] at hKf
        have hrootC : J.C ⟨lsK (k + 1), ρ⟩ = Ck ⟨lsK (k + 1), ρ⟩ := by
          rcases E.inC_decomp c₁ _ hKc' _ _ hKf with hr | ⟨a₂, r', Bq, hca, hr', hBq, hBe⟩
          · exact hr.trans hKf.symm
          exfalso
          obtain ⟨hobsB, hrB⟩ := DNode.advField_obs hBe
          have hBN := DNode.advField_arg_inN hBe
          have hBqnv : ¬ E.IsValuePremiseAt a₂ := fun hv => by
            rcases DNode.rule_of_valuePremise hBq hv with h | h <;> rw [hrB] at h <;> cases h
          have hBqb : ((a₂, false) : Boundary) ∈ Boundaries E := ⟨by simp [hBq], hBqnv⟩
          obtain ⟨l'', hl'', hrtg', -⟩ := lem_entry_follows E (flow_sandwich E hcc' _ hBqb).1 hobs0
          have hobsB' : AObs DD Θ (BoundaryA E (a₂, false)) ρ (.loc ⟨lsK k, ρ⟩) := by
            -- `B`'s `Θ` extends the root's, which types `ρ`'s region (`hE₀`)
            rw [BoundaryA_at hBq]
            exact (AObs.theta_congr (hE₀.theta_ext_eq (DNode.subAt_theta_ext hBq)) _).2 hobsB
          have hl''eq : l'' = ⟨lsK k, ρ⟩ := AObs.loc_functional hl'' hobsB'
          subst hl''eq
          by_cases he : E₀ = ⟨lsK k, ρ⟩
          · -- no replacement: the root entry is `L^K_k` itself
            have hkN : (⟨lsK k, ρ⟩ : Loc) ∈ J.N := by
              have := free_pending_root E hcc' hfk hBqb (by rw [BoundaryN_at hBq]; exact hBN)
              rw [BoundaryN_at hroot0] at this; exact this
            have hKroot : ChainRoot J.C ⟨lsK k, ρ⟩ ⟨Lu, ρ⟩ := by
              refine ⟨rfl, hlinkK, k, lsK, hl₀₂, rfl, fun t h1 h2 => ?_⟩
              have hτt : t - 1 < τs₂.length := by omega
              obtain ⟨-, hrt⟩ := ih (by omega) t (by omega)
              exact ⟨_, _, _, (hrt h1).trans (hfac₂ t h1 (by omega) _ (List.getElem?_eq_getElem hτt))⟩
            rw [← he] at hKroot
            exact hempty (lsK k) he hkN hKroot
          · exact entry_last_refuted E hBq (by rw [hrB]; simp) hrtg' he hfk hBN
        exact ⟨freeAtom_of_rootC E ⟨_, _, hrootC.trans hKf, Or.inl rfl⟩, fun _ => hrootC⟩
    have hall := hQ j le_rfl
    -- B3a: `M(L^K_j)` holds `endOf(L_u)` at `κ`
    have hCl : ∀ s, 1 ≤ s → s ≤ j →
        ∃ t, J.C ⟨lsK s, ρ⟩ = some (.advField ⟨lsK (s - 1), ρ⟩ K₂ s t) := by
      intro s hs1 hsj
      have hτs : s - 1 < τs₂.length := by omega
      exact ⟨_, ((hall s hsj).2 hs1).trans (hfac₂ s hs1 (by omega) _ (List.getElem?_eq_getElem hτs))⟩
    obtain ⟨c₀', hc₀', -⟩ := hswf.nursery _ hLuN
    have hproj : ∀ s, s + 1 ≤ j → ∀ cs, MRes DD Θ M ⟨lsK s, ρ⟩ cs →
        cs.proj [⟨K₂, j⟩] = c₀'.proj [⟨K₂, j⟩] := by
      intro s
      induction s with
      | zero =>
        intro _ cs hcs
        rw [hl₀₂] at hcs
        rw [MRes.functional hM hcs hc₀']
      | succ s ih =>
        intro hs cs hcs
        obtain ⟨t, ht'⟩ := hCl (s + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at ht'
        obtain ⟨c', hc'⟩ := (hswf.constraints _ _ ht').2.1 _ rfl
        obtain ⟨cK, g, -, -, rfl⟩ :=
          ((hswf.constraints _ _ ht').2.2.2.2.2 _ _ _ _ rfl).2 cs c' hcs hc'
        rw [Cursor.proj_replace_ne _ _ (by simp; omega)]
        exact ih (by omega) c' hc'
    have hτj : j - 1 < τs₂.length := by omega
    have hj' := ((hall j le_rfl).2 hj1).trans (hfac₂ j hj1 hjm _ (List.getElem?_eq_getElem hτj))
    obtain ⟨cj, hcj⟩ := (hswf.constraints _ _ hj').1
    obtain ⟨c', hc'⟩ := (hswf.constraints _ _ hj').2.1 _ rfl
    obtain ⟨cK, g, hcK, ⟨Dv⟩, hcjeq⟩ :=
      ((hswf.constraints _ _ hj').2.2.2.2.2 _ _ _ _ rfl).2 cj c' hcj hc'
    rw [hproj (j - 1) (by omega) c' hc', MRes.proj_child hM hc₀' hcx] at hcK
    cases hcK
    have hPT : PosTy DD Θ (ρ.child ⟨K₂, j⟩) τs₂[j - 1] := by
      have h := (PosTy.theta_congr (ρ := ρ.child ⟨K₂, j - 1 + 1⟩) hρk).2
        (HasType.val_posTy (Dfac₂ ⟨j - 1, by omega⟩) rfl)
      simp only [Nat.sub_add_cancel hj1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hτj,
        Option.getD_some] at h
      exact h
    have hgu : g = cu := by
      rw [← hend]; exact (endOf_of_vwf hwf hWO hM hcx hPT Dv).symm
    subst hgu
    have hjN : (⟨lsK j, ρ⟩ : Loc) ∈ J.N := by
      have hfj := (hall j le_rfl).1
      have := free_pending_root E hcc' hfj hKcb (by rw [BoundaryN_at hKc']; exact hNchain₂ j hj1 hjm)
      rw [BoundaryN_at hroot0] at this; exact this
    have hmf := hswf.memberFront ρ E₀ hE₀ (lsK j) (Or.inl hjN) ⟨cj, hcj⟩ τ (⟨K₂, j⟩ :: πe) hτ hπκ
      (MGet DD Θ M ⟨lsK j, ρ⟩) (Or.inl ⟨hjN, rfl⟩)
    rw [MGet_eq hM hcj, hcjeq, Cursor.ix_replace_self] at hmf
    rw [hend]; exact hmf
  | _ => simp [DNode.rule] at hrc

/-- Part A's Tags reading. `J` is a T-LetLoc-Advance-Tags
node whose inputs are `D`'s, at `ρ`, reading `E = L'^ρ` pending, with chain
root `L₀^ρ` and field chain `L₀ ↣_{K,m+1} L'`. A T-DataConstructor `K_z` on
`β` at destination `L₀^ρ ∈ N` whose own first field link names `L₀^ρ` with a
constructor other than `K` is refused:
* if the root `C` records that link: swf:chains' second conjunct against `J`'s
  own first link (`m ≥ 1`), or its third against `E` itself (`m = 0`);
* if an advance `B` records it, reading `A(ρ) = L₀^ρ ∈ N`: lem:entry-follows
  from the root, where the entry is `E ≠ L₀^ρ` (`m ≥ 1`), refused at its last
  step; at `m = 0`, `J` precedes `K_z` (both on `β`; `K_z` would drop `E` from
  `N`), `J` is not inside `B` (lem:cenv would put `B`'s entry in the root `C`),
  so the flow from `J` into `B`'s subtree passes `In(B)`, and lem:entry-follows
  from `J`'s continuation, where the entry is `J`'s own `L^ρ`, is refused. -/
theorem tags_core {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S)
    {Lb : Atom} {Rb : Region} (hsb : SinglyBound J.e FD Lb Rb)
    {β : Set Boundary} (hβ : IsBranch (DNode.e _ J D) β)
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tAdvTags)
    (hJβ : (pJ, false) ∈ β) (hJC : Jn.inC = J.C) (hJN : Jn.inN = J.N)
    {L L' L₀ : Atom} {ρ : Pos} {K : Con} {m : ℕ} (hbind : Jn.binder = some ⟨L, ρ⟩)
    (hEA : AObs DD Θ J.A ρ (.loc ⟨L', ρ⟩)) (hEN : (⟨L', ρ⟩ : Loc) ∈ J.N)
    (hchain : FieldChain DD J.C ⟨L₀, ρ⟩ K (m + 1) ⟨L', ρ⟩) (hnl : ¬ InFieldLinks J.C ⟨L₀, ρ⟩)
    (hchild : AObs DD Θ (BoundaryA (DNode.e _ J D) (pJ ++ [0], false)) ρ (.loc ⟨L, ρ⟩))
    {cz : List ℕ} {Kz : DNode DD FD} (hKz : (DNode.e _ J D).subAt cz = some Kz) (hrz : Kz.rule = .tData)
    (hczβ : (cz, false) ∈ β) (hresz : Kz.resLoc = ⟨L₀, ρ⟩) (hL₀N : (⟨L₀, ρ⟩ : Loc) ∈ J.N)
    {k1 : Loc} {K' : Con} {t : LTy} (hk1 : Kz.inC k1 = some (.advField ⟨L₀, ρ⟩ K' 1 t)) (hK' : K' ≠ K) :
    False := by
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  have hroot0 : E.subAt [] = some E := rfl
  have hJ' : E.subAt pJ = some Jn := hJ
  have hKz' : E.subAt cz = some Kz := hKz
  have hfree : FreeAtom E L₀ := (lem_root_atom_unbound E hcc' hnd hsc).1 _ (Or.inl ⟨_, hL₀N, rfl⟩)
  obtain ⟨-, -, lsJ, h0, hm, hlinks⟩ := hchain
  simp only [Nat.add_sub_cancel] at hm
  rcases E.inC_decomp cz Kz hKz' k1 _ hk1 with hr | ⟨a₂, r', B, hca, hr', hB, hBe⟩
  · -- the root `C` records `K_z`'s first link
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have hL' : L' = L₀ := by rw [← hm, h0]
      exact hswf.chains.2.2 ρ ⟨L', ρ⟩ hEA hEN ⟨k1, _, hr, by simp [LocExpr.pred, hL']⟩
    · obtain ⟨τk, -, hJ1⟩ := hlinks 1 le_rfl (by omega)
      have hk := hswf.chains.2.1 ⟨L₀, ρ⟩ hL₀N k1 ⟨lsJ 1, ρ⟩ _ _ hr hJ1 (by simp [LocExpr.pred])
        (by simp [LocExpr.pred, h0])
      change J.C ⟨lsJ 1, ρ⟩ = _ at hJ1
      rw [← hk] at hJ1
      have h2 := hr.symm.trans hJ1
      simp only [Option.some.injEq, LocExpr.advField.injEq] at h2
      exact hK' h2.2.1
  -- an advance `B` records it, reading `A(ρ) = L₀^ρ`, pending
  obtain ⟨hobsB, hrB⟩ := DNode.advField_obs hBe
  have hBN := DNode.advField_arg_inN hBe
  have hBnv : ¬ E.IsValuePremiseAt a₂ := fun hv => by
    rcases DNode.rule_of_valuePremise hB hv with h | h <;> rw [hrB] at h <;> cases h
  have hBb : ((a₂, false) : Boundary) ∈ Boundaries E := ⟨by simp [hB], hBnv⟩
  have hobsB' : AObs DD Θ (BoundaryA E (a₂, false)) ρ (.loc ⟨L₀, ρ⟩) := by
    -- `B`'s `Θ` extends the root's, which types `ρ`'s region (`hEA`)
    rw [BoundaryA_at hB]
    exact (AObs.theta_congr (hEA.theta_ext_eq (DNode.subAt_theta_ext hB)) _).2 hobsB
  have hrB' : B.rule ≠ .tData := by rw [hrB]; simp
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · -- `m = 0`: `E` is `L₀^ρ` itself
    subst hm0
    have hL' : L' = L₀ := by rw [← hm, h0]
    subst hL'
    -- `J` precedes `K_z` on `β`: `K_z` drops `E` from `N`, which `J` reads pending
    have hne_z : cz ≠ pJ := by
      rintro rfl
      rw [DNode.subAt_functional hKz' hJ', hrJ] at hrz; cases hrz
    have hJKz : FlowLe E (pJ, false) (cz, false) := by
      rcases hβ.2.1 _ hczβ _ hJβ with h | h
      · exfalso
        rcases Relation.ReflTransGen.cases_head h with h1 | ⟨w, hw, hwl⟩
        · simp only [Prod.mk.injEq, and_true] at h1; exact hne_z h1
        have hw' := FlowEdge.from_removal hKz' (Or.inl hrz) hw
        simp only [DNode.postN, hrz, reduceCtorEq, ite_false] at hw'
        subst hw'
        have hnot := free_not_reenter E (x := ⟨L', ρ⟩) hfree hwl
          (by rw [BoundaryN_at hKz']; simp only [ite_true]; rw [← hresz]; exact DNode.tData_res_not_outN hrz)
        exact hnot (by rw [BoundaryN_at hJ']; rw [hJN]; exact hEN)
      · exact h
    -- `J` is not inside `B`'s subtree: `B`'s entry would then stand in `J`'s `C`, the root's
    have hpa : pJ ≠ a₂ := by
      rintro rfl
      rw [DNode.subAt_functional hJ' hB, hrB] at hrJ; cases hrJ
    have hnotin : ¬ InSubtree a₂ (pJ, false) := by
      rintro ⟨r, hr⟩
      simp only at hr
      subst hr
      rcases r with _ | ⟨i, r''⟩
      · exact hpa (by simp)
      · have hlen := B.children_len_unary (B.letlocEntry_rule hBe)
        have hsub := hJ'
        rw [DNode.subAt_append_bind, hB] at hsub
        simp only [Option.bind_some, DNode.subAt, Option.bind_eq_some_iff] at hsub
        obtain ⟨c, hc, -⟩ := hsub
        have hi : i = 0 := by have := (List.getElem?_eq_some_iff.1 hc).1; omega
        subst hi
        have h := letloc_entry_below hB hBe hJ'
        rw [hJC] at h
        exact letloc_not_rootC E hB hBe ⟨k1, _, h, Or.inl rfl⟩
    have hJB : FlowLe E (pJ, false) (a₂, false) :=
      hJKz.enter_subtree hnotin ⟨r', by simp [hca]⟩
    -- from `J`'s continuation, where `A(ρ)` is `J`'s own `L^ρ`, to `In(B)`, where it is `E`
    rcases Relation.ReflTransGen.cases_head hJB with h1 | ⟨w, hw, hwl⟩
    · simp only [Prod.mk.injEq, and_true] at h1; exact hpa h1
    have hw' := FlowEdge.from_removal hJ' (Or.inr (Or.inr hrJ)) hw
    simp only [DNode.postN, hrJ, ite_true] at hw'
    subst hw'
    obtain ⟨l'', hl'', hrtg, -⟩ := lem_entry_follows E hwl hchild
    have hl''eq := AObs.loc_functional hl'' hobsB'
    subst hl''eq
    have hne : (⟨L, ρ⟩ : Loc) ≠ ⟨L', ρ⟩ := fun h => by
      simp only [Loc.mk.injEq, and_true] at h
      exact hfree ⟨pJ, Jn, ⟨L, ρ⟩, hJ', hbind, h⟩
    exact entry_last_refuted E hB hrB' hrtg hne hfree hBN
  · -- `m ≥ 1`: from the root entry `E`, a field link, to `L₀^ρ`, which is not one
    have hobs0 : AObs DD Θ (BoundaryA E ([], false)) ρ (.loc ⟨L', ρ⟩) := by
      rw [BoundaryA_at hroot0]; exact hEA
    obtain ⟨l'', hl'', hrtg, -⟩ := lem_entry_follows E (flow_sandwich E hcc' _ hBb).1 hobs0
    have hl''eq := AObs.loc_functional hl'' hobsB'
    subst hl''eq
    have hne : (⟨L', ρ⟩ : Loc) ≠ ⟨L₀, ρ⟩ := fun h => by
      obtain ⟨τk, -, hJm⟩ := hlinks m hm0 le_rfl
      apply hnl
      rw [← h, ← hm]
      exact ⟨_, hJm, trivial⟩
    exact entry_last_refuted E hB hrB' hrtg hne hfree hBN

/-- The frame both rule shapes share: Part A's descent to `ρ`
(lem:claim-ascent, then lem:claim-descends), refused by the rule's own reading
`hpartA`; case B's constructor through lem:claim-ascent, whose chain case is
that same reading; the direct case answered by the rule's own `hdirect`; and
the three conclusions assembled against `f`. -/
theorem acb_frame (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {Lb : Atom} {Rb : Region} (hsb : SinglyBound J.e FD Lb Rb) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {β : Set Boundary} (hβ : IsBranch (DNode.e _ J D) β) (hinβ : (([], false) : Boundary) ∈ β)
    {ρ : Pos} (hA : ∃ l, AObs DD Θ J.A ⟨ρ.region, []⟩ (.loc l)) {f : Cursor}
    (hpartA : ∀ {z : Atom} {κ : Key} {cz : List ℕ} {Kz : DNode DD FD},
      (DNode.e _ J D).subAt cz = some Kz → Kz.rule = .tData → (cz, false) ∈ β → Kz.resLoc = ⟨z, ρ⟩ →
      (⟨z, ρ.child κ⟩ : Loc) ∈ Kz.inU → (⟨z, ρ.child κ⟩ : Loc) ∉ Kz.outU →
      (⟨z, ρ.child κ⟩ : Loc) ∈ J.N → (⟨z, ρ⟩ : Loc) ∈ J.N →
      ∀ {Ee : Loc}, AObs DD Θ J.A ρ (.loc Ee) → Ee ∈ J.N → ChainRoot J.C Ee ⟨z, ρ⟩ → False)
    {τ : Ty} (hτ : PosTy DD Θ ρ τ)
    (hdirect : ∀ {c₁ : List ℕ} {Kc : DNode DD FD} {Lu : Atom} {κ : Key},
      (DNode.e _ J D).subAt c₁ = some Kc → Kc.rule = .tData → (c₁, false) ∈ β → Kc.resLoc = ⟨Lu, ρ⟩ →
      (⟨Lu, ρ⟩ : Loc) ∈ J.N → (⟨Lu, ρ.child κ⟩ : Loc) ∈ Kc.inU → (⟨Lu, ρ.child κ⟩ : Loc) ∉ Kc.outU →
      (⟨Lu, ρ.child κ⟩ : Loc) ∈ J.U →
      ∀ πe, PathOf DD τ (κ :: πe) → (endOf DD Θ S M ⟨Lu, ρ.child κ⟩).ix πe ≤ f.ix (κ :: πe))
    {π'' : Path} {Lu : Atom} (hπ : PathOf DD τ π'') (hne : π'' ≠ [])
    (hU : (⟨Lu, ρ.extend π''⟩ : Loc) ∈ J.U) :
    (∃ κ, π'' = [κ]) ∧ (MGet DD Θ M ⟨Lu, ρ.extend π''⟩).idx < f.ix π'' ∧
    ∀ τκ, TypeAt DD τ π'' τκ → ∀ πe, PathOf DD τκ πe →
      (endOf DD Θ S M ⟨Lu, ρ.extend π''⟩).ix πe ≤ f.ix (π'' ++ πe) := by
  have hWO : WriteOnce S := hwl.2
  -- A. a pending destination strictly below `ρ` on `β` is refused, descending to `ρ`
  have down : ∀ n (π₁ : Path), π₁.length = n + 1 → ∀ {c : List ℕ} {Kc : DNode DD FD} {a : Atom},
      (DNode.e _ J D).subAt c = some Kc → Kc.rule = .tData → (c, false) ∈ β →
      Kc.resLoc = ⟨a, ρ.extend π₁⟩ → (⟨a, ρ.extend π₁⟩ : Loc) ∈ J.N → False := by
    intro n
    induction n with
    | zero =>
      intro π₁ hlen c Kc a hKc hrc hcβ hres hN'
      obtain ⟨κ, rfl⟩ : ∃ κ, π₁ = [κ] := by
        match π₁, hlen with
        | [κ], _ => exact ⟨κ, rfl⟩
      rw [Pos.extend_single] at hres hN'
      obtain ⟨n', lsd, ksd, h0, -, -, -, hNall, -, hterm⟩ :=
        lem_claim_descends D hcc hwl hswf hM hAwf hsb hout (ρ₀ := ρ) (κ := κ) hA hKc hrc hres hN' hβ hcβ
      obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, hzU, hzU', -, hzρ, hEe, hroot, hEeN, -⟩ := hterm
      exact hpartA hKz hrz hczβ hresz hzU hzU' (hNall n' le_rfl) hzρ hEe hEeN hroot
    | succ n ih =>
      intro π₁ hlen c Kc a hKc hrc hcβ hres hN'
      obtain ⟨π₀, κ, rfl⟩ : ∃ π₀ κ, π₁ = π₀ ++ [κ] := by
        rcases List.eq_nil_or_concat π₁ with h | ⟨π₀, κ, h⟩
        · subst h; simp at hlen
        · exact ⟨π₀, κ, by simpa using h⟩
      rw [Pos.extend_concat] at hres hN'
      obtain ⟨n', lsd, ksd, h0, -, -, -, hNall, -, hterm⟩ :=
        lem_claim_descends D hcc hwl hswf hM hAwf hsb hout (ρ₀ := ρ.extend π₀) (κ := κ) hA hKc hrc hres hN'
          hβ hcβ
      obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, -, -, -, hzN, -⟩ := hterm
      exact ih π₀ (by simp at hlen; omega) hKz hrz hczβ hresz hzN
  obtain ⟨π₀, κ, rfl⟩ : ∃ π₀ κ, π'' = π₀ ++ [κ] := by
    rcases List.eq_nil_or_concat π'' with h | ⟨π₀, κ, h⟩
    · exact absurd h hne
    · exact ⟨π₀, κ, by simpa using h⟩
  have hU₁ : (⟨Lu, (ρ.extend π₀).child κ⟩ : Loc) ∈ J.U := by rw [← Pos.extend_concat]; exact hU
  obtain ⟨c₁, Kc, hKc, hrc, hc₁β, hxK, hxK', -, halt⟩ :=
    lem_claim_ascent D hcc hwl hswf hM hAwf hsb hout (ρ₁ := ρ.extend π₀) (κ := κ) hA hU₁ hβ hinβ
  obtain rfl : π₀ = [] := by
    by_contra hπ₀
    obtain ⟨n, hn'⟩ : ∃ n, π₀.length = n + 1 :=
      ⟨π₀.length - 1, by have := List.length_pos_of_ne_nil hπ₀; omega⟩
    rcases halt with ⟨⟨hres, hLuN⟩, -⟩ | ⟨⟨La, n', lsd, ksd, -, -, ⟨-, -, -, -, -, -, hterm⟩, -⟩, -⟩
    · exact down n π₀ hn' hKc hrc hc₁β hres hLuN
    · obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, -, -, -, hzN, -⟩ := hterm
      exact down n π₀ hn' hKz hrz hczβ hresz hzN
  simp only [List.nil_append, Pos.extend_nil] at hU₁ hxK hxK' halt hU hπ ⊢
  rw [Pos.extend_single] at hU ⊢
  have key : ∀ πe, PathOf DD τ (κ :: πe) →
      (endOf DD Θ S M ⟨Lu, ρ.child κ⟩).ix πe ≤ f.ix (κ :: πe) := by
    rcases halt with ⟨⟨hres, hLuN⟩, -⟩ | ⟨⟨La, n', lsd, ksd, -, -, ⟨h0, -, -, -, hNall, -, hterm⟩, -⟩, -⟩
    · exact hdirect hKc hrc hc₁β hres hLuN hxK hxK' hU₁
    · exfalso
      obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, hzU, hzU', -, hzρ, hEe, hroot, hEeN, -⟩ := hterm
      exact hpartA hKz hrz hczβ hresz hzU hzU' (hNall n' le_rfl) hzρ hEe hEeN hroot
  obtain ⟨cx, hcx, -, τx, cu, hτx, ⟨Dx⟩⟩ := hswf.claimsWalk _ hU₁
  have hend : endOf DD Θ S M ⟨Lu, ρ.child κ⟩ = cu := endOf_of_vwf hwf hWO hM hcx hτx Dx
  refine ⟨⟨κ, rfl⟩, ?_, fun τκ hTA πe hπe => key πe (by simpa using PathOf.append hTA hπe)⟩
  rw [MGet_eq hM hcx]
  have h1 := VWF.ix_lt_nil Dx
  have h2 := key [] hπ
  rw [hend] at h2
  have e : cx.ix [] = cx.idx := by simp [Cursor.ix, Cursor.rootAt_nil]
  rw [e] at h1
  exact lt_of_lt_of_le h1 h2

/-- lem:advance-claim-below. `J` is a T-LetLoc-Advance-Tags or
T-LetLoc-After node `Jn` at `pJ` whose inputs are `D`'s (`Γ` dropped, stronger),
binding `L^ρ` with argument `L'^ρ = A(ρ)`; `f = front(L'^ρ)`. For a non-empty
`π''` of the type `τ` at `ρ` and `L_u^{ρ.π''}` in `D`'s root `U`: `π''` is one
key, `M(L_u)`'s root index is below `f(π'')`, and `endOf(L_u)(π_e) ≤ f(π''.π_e)`. -/
theorem lem_advance_claim_below (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {Lb : Atom} {Rb : Region} (hsb : SinglyBound J.e FD Lb Rb) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    {L L' : Atom} {ρ : Pos} {le : LocExpr} {e : Expr} (hsubj : Jn.subject = .inl (.letloc ⟨L, ρ⟩ le e))
    (hle : (∃ K, le = .advTags ⟨L', ρ⟩ K) ∨ (∃ t, le = .after ⟨t, ⟨L', ρ⟩⟩))
    (hA : ∃ l, AObs DD Θ J.A ⟨ρ.region, []⟩ (.loc l))
    {τ : Ty} (hτ : PosTy DD Θ ρ τ) {π'' : Path} {Lu : Atom} (hπ : PathOf DD τ π'') (hne : π'' ≠ [])
    (hU : (⟨Lu, ρ.extend π''⟩ : Loc) ∈ J.U) :
    (∃ κ, π'' = [κ]) ∧ (MGet DD Θ M ⟨Lu, ρ.extend π''⟩).idx < (front DD Θ S M J.N ⟨L', ρ⟩).ix π'' ∧
    ∀ τκ, TypeAt DD τ π'' τκ → ∀ πe, PathOf DD τκ πe →
      (endOf DD Θ S M ⟨Lu, ρ.extend π''⟩).ix πe ≤ (front DD Θ S M J.N ⟨L', ρ⟩).ix (π'' ++ πe) := by
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  have hroot0 : E.subAt [] = some E := rfl
  have hWO : WriteOnce S := hwl.2
  have hUN : ∀ l, l ∈ J.U → l ∈ J.N → False := fun l hu hn => by
    obtain ⟨c, hc1, hdom, -⟩ := hswf.claimsWalk l hu
    obtain ⟨c', hc2, hund⟩ := hswf.nursery l hn
    rw [MRes.functional hM hc2 hc1] at hund; exact hund hdom
  have hrJ : Jn.rule = .tAdvTags ∨ Jn.rule = .tAfter := by
    cases Jn with
    | p Θ JJ DJ => simp [DNode.subject] at hsubj
    | e Θ JJ DJ =>
      cases DJ <;> simp only [DNode.subject, Sum.inl.injEq, reduceCtorEq, Expr.letloc.injEq] at hsubj <;>
        first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | (obtain ⟨-, h, -⟩ := hsubj; rcases hle with ⟨K, h'⟩ | ⟨t, h'⟩ <;> rw [← h] at h' <;> cases h')
  have hJnv : ¬ E.IsValuePremiseAt pJ := fun hv => by
    rcases DNode.rule_of_valuePremise hJ hv with h | h <;> rcases hrJ with h' | h' <;> rw [h'] at h <;> cases h
  have hJb : ((pJ, false) : Boundary) ∈ Boundaries E := ⟨by simp [hJ], hJnv⟩
  have hrb : (([], false) : Boundary) ∈ Boundaries E := ⟨by simp [hroot0], not_valuePremise_root E⟩
  obtain ⟨β, hβ, hinβ, hJβ⟩ :=
    (flow_comparable_iff_branch E hrb hJb).1 (Or.inl (flow_sandwich E hcc' _ hJb).1)
  obtain ⟨hSg, hC, hAe, hNe, hUe⟩ := hJin
  cases Jn with
  | p _ JJ DJ => simp [DNode.subject] at hsubj
  | e Θn JJ DJ =>
  -- the node's `Θ` extends the root's and agrees with it at `ρ`'s region, where
  -- the root's `A` observes (`hA`)
  have hρ : Θ ρ.region = Θn ρ.region := by
    obtain ⟨l, hl⟩ := hA; exact hl.theta_ext_eq (DNode.subAt_theta_ext hJ)
  cases DJ with
  | tAdvTags Γ Sg C A N U A'' N'' U' L₁ L'₁ L₀ ρ₁ K τR τp τs F e₁ t hAo hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D' =>
    simp only [DNode.inC, DNode.inA, DNode.inN, DNode.inU, DNode.inSg] at hC hAe hNe hUe hSg
    subst hC hAe hNe hUe hSg
    simp only [DNode.subject, Sum.inl.injEq, Expr.letloc.injEq, Loc.mk.injEq] at hsubj
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hsubj
    subst L₁ ρ₁ h3
    have hL' : L'₁ = L' := by
      rcases hle with ⟨K', h⟩ | ⟨t', h⟩
      · simp only [LocExpr.advTags.injEq, Loc.mk.injEq] at h; exact h.1.1
      · cases h
    subst L'₁
    have hτeq : τp = τ := PosTy.functional ((PosTy.theta_congr hρ).2 ⟨τR, hR, hτp⟩) hτ
    subst τp
    -- after `J`, `A(ρ)` is `J`'s own `L^ρ`
    have hchild : AObs DD Θ (BoundaryA E (pJ ++ [0], false)) ρ (.loc ⟨L, ρ⟩) := by
      rw [BoundaryA_child hJ (c := .e _ _ D') rfl false]
      refine (AObs.theta_congr hρ _).2 ?_
      rcases AObs.descUpdate (L := L) hAo hF with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd ⟨rfl, τR, τ, [], hR, hτp, .nil _, by simp⟩ h
    -- `J`'s reading of `A(ρ)`, at the root's `Θ`
    replace hAo : AObs DD Θ J.A ρ (.loc ⟨L', ρ⟩) := (AObs.theta_congr hρ _).2 hAo
    -- a T-DataConstructor at `z^ρ` consuming `z^{ρ.κ}` names one factored key of `τ`
    have hpath1 : ∀ {Kz : DNode DD FD} {z : Atom} {κ : Key}, Θ ρ.region = Kz.theta ρ.region →
        Kz.rule = .tData →
        Kz.resLoc = ⟨z, ρ⟩ → (⟨z, ρ.child κ⟩ : Loc) ∈ Kz.inU → (⟨z, ρ.child κ⟩ : Loc) ∉ Kz.outU →
        PathOf DD τ [κ] := by
      intro Kz z κ hθz hrz hresz hzU hzU'
      have hs := lem_claim_site Kz hrz hzU hzU'
      cases Kz with
      | p _ JK DK => cases DK; simp [DNode.rule] at hrz
      | e Θz JK DK =>
      cases DK with
      | tData Γz Sgz Cz Az Nz Uz Kz' Lz ρz vsz τz τRz τsz lsz lsz' Fz hKz' hRz hτz hnz hl₀z hfacz htagsz
          hafterz hNz hlinkz hNchainz hbelowz hAentryz hUfacz hUselfz hFz Dfacz Dselfz =>
        simp only [DNode.resLoc, Loc.mk.injEq] at hresz
        obtain ⟨hLz, hρz⟩ := hresz
        subst hLz hρz
        obtain ⟨j, hj1, hjm, hκ⟩ : ∃ j, 1 ≤ j ∧ j ≤ numFactored τsz τz ∧ κ = ⟨Kz', j⟩ := by
          rcases hs.1 with ⟨⟨-, j', hj1, hj2, hxp⟩, -⟩ | ⟨⟨hxp, -⟩, -⟩
          · exact ⟨j', hj1, hj2, by simpa [Pos.child] using hxp⟩
          · exfalso
            have := congrArg (fun p : Pos => p.path.length) hxp
            simp [Pos.child] at this
        subst hκ
        have hτz' : τz = τ := PosTy.functional ((PosTy.theta_congr hθz).2 ⟨τRz, hRz, hτz⟩) hτ
        subst hτz'
        have hτj : j - 1 < τsz.length := by have := numFactored_le τsz τz; omega
        have hfac : InFac DD τz ⟨Kz', j⟩ :=
          ⟨τsz, τsz[j - 1], hKz', hj1, List.getElem?_eq_getElem hτj,
            (numFactored_split hwf hKz' hτj).1 (by omega)⟩
        obtain ⟨τj, hTj⟩ := hfac.typeOfField hwf
        exact .cons _ _ _ _ hfac hTj (.nil _)
      | _ => simp [DNode.rule] at hrz
    have hLpath : ∀ {κ : Key}, PathOf DD τ [κ] → ∀ z, (⟨z, ρ.child κ⟩ : Loc) ∈ J.N → κ.con ≠ K := by
      intro κ hκ z hz
      have := hothers κ [] hκ z (by simpa [Pos.extend, Pos.child] using hz)
      exact this.2
    -- Part A's Tags reading: the terminal constructor stands at `L₀^ρ` with another
    -- constructor's first field link, which `tags_core` refuses
    have refuse : ∀ {cz : List ℕ} {Kz : DNode DD FD} {κ : Key}, E.subAt cz = some Kz → Kz.rule = .tData →
        (cz, false) ∈ β → Kz.resLoc = ⟨L₀, ρ⟩ → (⟨L₀, ρ.child κ⟩ : Loc) ∈ Kz.inU →
        (⟨L₀, ρ.child κ⟩ : Loc) ∉ Kz.outU → (⟨L₀, ρ⟩ : Loc) ∈ J.N → κ.con ≠ K → False := by
      intro cz Kz κ hKz hrz hczβ hresz hzU hzU' hL₀N hκK
      have hs := lem_claim_site Kz hrz hzU hzU'
      cases Kz with
      | p _ JK DK => cases DK; simp [DNode.rule] at hrz
      | e Θk JK DK =>
      cases DK with
      | tData Γz Sgz Cz Az Nz Uz Kz' Lz ρz vsz τz τRz τsz lsz lsz' Fz hKz' hRz hτz hnz hl₀z hfacz htagsz
          hafterz hNz hlinkz hNchainz hbelowz hAentryz hUfacz hUselfz hFz Dfacz Dselfz =>
        simp only [DNode.resLoc, Loc.mk.injEq] at hresz
        obtain ⟨hLz, hρz⟩ := hresz
        subst hLz hρz
        obtain ⟨j, hj1, hjm, hκ⟩ : ∃ j, 1 ≤ j ∧ j ≤ numFactored τsz τz ∧ κ = ⟨Kz', j⟩ := by
          rcases hs.1 with ⟨⟨-, j', hj1, hj2, hxp⟩, -⟩ | ⟨⟨hxp, -⟩, -⟩
          · exact ⟨j', hj1, hj2, by simpa [Pos.child] using hxp⟩
          · exfalso
            have := congrArg (fun p : Pos => p.path.length) hxp
            simp [Pos.child] at this
        subst hκ
        have hτs : 0 < τsz.length := by have := numFactored_le τsz τz; omega
        have hf1 := hfacz 1 le_rfl (by omega) τsz[0] (List.getElem?_eq_getElem hτs)
        simp only [Nat.sub_self, hl₀z] at hf1
        exact tags_core D hcc hswf hsb hβ hJ rfl hJβ rfl rfl rfl hAo hN hchain hroot.2.1 hchild hKz rfl hczβ
          rfl hL₀N hf1 hκK
      | _ => simp [DNode.rule] at hrz
    apply acb_frame hwf D hcc hwl hswf hM hAwf hsb hout hβ hinβ hA (f := front DD Θ S M J.N ⟨L', ρ⟩)
      _ hτ _ hπ hne hU
    · -- Part A's reading at `ρ`
      intro z κ cz Kz hKz hrz hczβ hresz hzU hzU' hzN hzρ Ee hEe hEeN hrootz
      have hEe' := AObs.loc_functional hEe hAo
      subst hEe'
      have hz := hrootz.functional hroot
      simp only [Loc.mk.injEq, and_true] at hz
      subst hz
      -- `K_z`'s `Θ` extends the root's, which types `ρ`'s region (`hAo`)
      exact refuse hKz hrz hczβ hresz hzU hzU' hzρ
        (hLpath (hpath1 (hAo.theta_ext_eq (DNode.subAt_theta_ext hKz)) hrz hresz hzU hzU') z hzN)
    · -- the direct case
      intro c₁ Kc Lu' κ hKc hrc hc₁β hres hLuN hxK hxK' hU₁ πe hπκ
      by_cases hLu : Lu' = L₀
      swap
      · -- B2/B3: `L_u` is not the chain root
        exact acb_B3 hwf D hcc hwl hswf hM hsb hAo hKc hrc hres hLuN hxK hxK' hU₁
          (fun k _ _ hr => by
            have := hr.functional hroot
            simp only [Loc.mk.injEq, and_true] at this
            exact hLu this) hτ πe hπκ
      subst Lu'
      by_cases hKκ : κ.con = K
      swap
      · exact absurd (refuse hKc hrc hc₁β hres hxK hxK' hLuN hKκ) id
      -- B1 at `DC' = DC`: `J`'s own field chain carries `endOf(L_u)` to `f` at `κ`
      have hs := lem_claim_site Kc hrc hxK hxK'
      cases Kc with
      | p _ JK DK => cases DK; simp [DNode.rule] at hrc
      | e Θk JK DK =>
      cases DK with
      | tData Γk Sgk Ck Ak Nk Uk K₂ L₂ ρ₂ vs₂ τ₂ τR₂ τs₂ lsK lsK' F₂ hK₂ hR₂ hτ₂ hn₂ hl₀₂ hfac₂ htags₂
          hafter₂ hN₂ hlink₂ hNchain₂ hbelow₂ hAentry₂ hUfac₂ hUself₂ hF₂ Dfac₂ Dself₂ =>
        simp only [DNode.resLoc, Loc.mk.injEq] at hres
        obtain ⟨hL₂, hρ₂⟩ := hres
        have e1 := hL₂.symm
        have e2 := hρ₂.symm
        subst e1 e2
        obtain ⟨j, hj1, hjm, hκ⟩ : ∃ j, 1 ≤ j ∧ j ≤ numFactored τs₂ τ₂ ∧ κ = ⟨K₂, j⟩ := by
          rcases hs.1 with ⟨⟨-, j', hj1, hj2, hxp⟩, -⟩ | ⟨⟨hxp, -⟩, -⟩
          · exact ⟨j', hj1, hj2, by simpa [Pos.child] using hxp⟩
          · exfalso
            have := congrArg (fun p : Pos => p.path.length) hxp
            simp [Pos.child] at this
        subst hκ
        simp only at hKκ
        subst hKκ
        -- `K`'s `Θ` extends the root's, which types `ρ`'s region (`hAo`)
        have hρk : Θ ρ.region = Θk ρ.region := hAo.theta_ext_eq (DNode.subAt_theta_ext hKc)
        have hτ2 : τ₂ = τ := PosTy.functional ((PosTy.theta_congr hρk).2 ⟨τR₂, hR₂, hτ₂⟩) hτ
        subst hτ2
        obtain ⟨-, hs2⟩ := InCtors.unique hwf hK₂ hK
        subst hs2
        have hτj : j - 1 < τs₂.length := by have := numFactored_le τs₂ τ₂; omega
        obtain ⟨-, -, ls, h0, hm, hlinks⟩ := hchain
        simp only [Nat.add_sub_cancel] at hm
        have hlk : ∀ s, 1 ≤ s → s ≤ numFactored τs₂ τ₂ → ∃ τk, TypeOfField DD K₂ s τk ∧
            J.C ⟨ls s, ρ⟩ = some (.advField ⟨ls (s - 1), ρ⟩ K₂ s ⟨τk, ⟨L₀, ρ.child ⟨K₂, s⟩⟩⟩) :=
          fun s h1 h2 => hlinks s h1 (by omega)
        -- below `j`, the links leave `κ`'s projection at `M(L₀)`'s
        obtain ⟨c₀', hc₀', -⟩ := hswf.nursery _ hLuN
        have hproj : ∀ s, s + 1 ≤ j → ∀ cs, MRes DD Θ M ⟨ls s, ρ⟩ cs →
            cs.proj [⟨K₂, j⟩] = c₀'.proj [⟨K₂, j⟩] := by
          intro s
          induction s with
          | zero =>
            intro _ cs hcs
            change MRes DD Θ M ⟨ls 0, ρ⟩ cs at hcs
            rw [h0] at hcs
            rw [MRes.functional hM hcs hc₀']
          | succ s ih =>
            intro hs cs hcs
            obtain ⟨τk, -, ht'⟩ := hlk (s + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at ht'
            obtain ⟨c', hc'⟩ := (hswf.constraints _ _ ht').2.1 _ rfl
            obtain ⟨cK, g, -, -, rfl⟩ :=
              ((hswf.constraints _ _ ht').2.2.2.2.2 _ _ _ _ rfl).2 cs c' hcs hc'
            rw [Cursor.proj_replace_ne _ _ (by simp; omega)]
            exact ih (by omega) c' hc'
        -- at `j`, the link installs the traversal from `M(L₀^{ρ.κ})`, whose end is `endOf(L_u)`
        obtain ⟨τk, hTk, hj'⟩ := hlk j hj1 hjm
        obtain ⟨cj, hcj⟩ := (hswf.constraints _ _ hj').1
        obtain ⟨c', hc'⟩ := (hswf.constraints _ _ hj').2.1 _ rfl
        obtain ⟨cK, g, hcK, ⟨Dv⟩, hcjeq⟩ :=
          ((hswf.constraints _ _ hj').2.2.2.2.2 _ _ _ _ rfl).2 cj c' hcj hc'
        obtain ⟨cx, hcx, -⟩ := hswf.claimsWalk _ hU₁
        rw [hproj (j - 1) (by omega) c' hc', MRes.proj_child hM hc₀' hcx] at hcK
        cases hcK
        have hTk' : TypeOfField DD K₂ j τs₂[j - 1] :=
          ⟨τ₂, τs₂, hK₂, fun τ₃ τs₃ h => InCtors.unique hwf h hK₂, hj1, List.getElem?_eq_getElem hτj⟩
        have hτk := TypeOfField.functional hTk hTk'
        subst hτk
        have hPT : PosTy DD Θ (ρ.child ⟨K₂, j⟩) τs₂[j - 1] := by
          have h := (PosTy.theta_congr (ρ := ρ.child ⟨K₂, j - 1 + 1⟩) hρk).2
            (HasType.val_posTy (Dfac₂ ⟨j - 1, by omega⟩) rfl)
          simp only [Nat.sub_add_cancel hj1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hτj,
            Option.getD_some] at h
          exact h
        have hgu : endOf DD Θ S M ⟨L₀, ρ.child ⟨K₂, j⟩⟩ = g := endOf_of_vwf hwf hWO hM hcx hPT Dv
        -- above `j`, the links keep the index at `κ.π_e`
        have hup : ∀ d, j + d ≤ numFactored τs₂ τ₂ → ∀ cs, MRes DD Θ M ⟨ls (j + d), ρ⟩ cs →
            cs.ix (⟨K₂, j⟩ :: πe) = g.ix πe := by
          intro d
          induction d with
          | zero =>
            intro _ cs hcs
            rw [MRes.functional hM hcs hcj, hcjeq, Cursor.ix_replace_self]
          | succ d ih =>
            intro hd cs hcs
            obtain ⟨τk', -, ht'⟩ := hlk (j + d + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at ht'
            obtain ⟨c'', hc''⟩ := (hswf.constraints _ _ ht').2.1 _ rfl
            obtain ⟨cK', g', -, -, hcs'⟩ :=
              ((hswf.constraints _ _ ht').2.2.2.2.2 _ _ _ _ rfl).2 cs c'' (by rw [Nat.add_assoc]; exact hcs) hc''
            rw [hcs', Cursor.ix_replace_ne _ _ (by simp; omega)]
            exact ih (by omega) c'' hc''
        obtain ⟨cm, hcm, -⟩ := hswf.nursery _ hN
        have hf : front DD Θ S M J.N ⟨L', ρ⟩ = cm := front_eq_of_mem hM hN hcm
        rw [hgu, hf]
        have hjm' : j + (numFactored τs₂ τ₂ - j) = numFactored τs₂ τ₂ := by omega
        have hcm' : MRes DD Θ M ⟨ls (j + (numFactored τs₂ τ₂ - j)), ρ⟩ cm := by
          rw [hjm']; change MRes DD Θ M ⟨ls (numFactored τs₂ τ₂), ρ⟩ cm; rw [hm]; exact hcm
        exact (hup _ (by omega) cm hcm').symm.le
      | _ => simp [DNode.rule] at hrc
  | tAfter Γ Sg C A N U A'' N'' U' L₁ L'₁ ρ₁ τR τ' F e₁ t hAo hS hR hτ' hUa hNa hnonroot hbelow hfresh
      hN'' hres hF D' =>
    simp only [DNode.inC, DNode.inA, DNode.inN, DNode.inU, DNode.inSg] at hC hAe hNe hUe hSg
    subst hC hAe hNe hUe hSg
    simp only [DNode.subject, Sum.inl.injEq, Expr.letloc.injEq, Loc.mk.injEq] at hsubj
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hsubj
    subst L₁ ρ₁ h3
    have hL' : L'₁ = L' := by
      rcases hle with ⟨K', h⟩ | ⟨t', h⟩
      · cases h
      · simp only [LocExpr.after.injEq, LTy.mk.injEq, Loc.mk.injEq] at h; exact h.2.1
    subst L'₁
    replace hAo : AObs DD Θ J.A ρ (.loc ⟨L', ρ⟩) := (AObs.theta_congr hρ _).2 hAo
    apply acb_frame hwf D hcc hwl hswf hM hAwf hsb hout hβ hinβ hA (f := front DD Θ S M J.N ⟨L', ρ⟩)
      _ hτ _ hπ hne hU
    · -- After: the entry is consumable, and `Terminal` has it pending
      intro z κ cz Kz hKz hrz hczβ hresz hzU hzU' hzN hzρ Ee hEe hEeN hrootz
      have hEe' := AObs.loc_functional hEe hAo
      subst hEe'
      exact hUN _ hUa hEeN
    · intro c₁ Kc Lu' κ hKc hrc hc₁β hres hLuN hxK hxK' hU₁ πe hπκ
      exact acb_B3 hwf D hcc hwl hswf hM hsb hAo hKc hrc hres hLuN hxK hxK' hU₁
        (fun k he hkN _ => hUN _ hUa (he ▸ hkN)) hτ πe hπκ
  | _ => simp [DNode.rule] at hrJ

end SoCal
