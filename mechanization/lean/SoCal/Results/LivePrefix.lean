/-
lem:live-prefix (pending field-link prefix): the induction
runs to `min(r, j)`, where `K`'s field link `L'_{i+1}` exists, and step E's
bound `r < j` needs it only up to `j`.
-/
import SoCal.Results.FutureClaimBranch
import SoCal.Results.EntryFollows

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- An atom of `E`'s input `C` is bound by no `letloc` of `E` (lem:pinned
through lem:cenv). -/
theorem freeAtom_of_rootC (E : DNode DD FD) {x : Atom} (h : x ∈ E.inC.atoms) : FreeAtom E x := by
  rintro ⟨a, B, b, hB, hb, rfl⟩
  obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
  exact letloc_not_rootC E hB hle h

/-- A location on a free atom absent from `N` at `b` stays absent after `b`:
only a `letloc` binding its atom could add it (lem:nursery (1)). -/
theorem free_not_reenter (E : DNode DD FD) {x : Loc} (hx : FreeAtom E x.atom) {b b' : Boundary}
    (h : FlowLe E b b') (hxb : x ∉ BoundaryN E b) : x ∉ BoundaryN E b' := by
  intro hxb'
  obtain ⟨u', v', -, he, -, hu, hv⟩ := h.pending_enters hxb hxb'
  obtain ⟨a, n, l, le, hn, rfl, hle, hxl, -⟩ := he.pending_entry hu hv
  exact hx ⟨a, n, l, hn, DNode.letlocEntry_binder hle, hxl.symm⟩

/-- VWF-Data's tag premise reads a written cell at the traversal's start. -/
theorem VWF.start_written {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : c.idx ∈ S.domAt ρ := by
  cases D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
    obtain ⟨n, hn⟩ := hread
    exact ⟨K, List.mem_of_getElem? hn⟩

/-- `M(L^{ρ.κ})` is `M(L^ρ)`'s projection at `κ` (def:mresolve; `M` keys each
atom once, its sort). -/
theorem MRes.proj_child {M : MEnv} (hM : MEnv.WF DD Θ M) {a : Atom} {ρ : Pos} {κ : Key}
    {c₀ c₁ : Cursor} (h₀ : MRes DD Θ M ⟨a, ρ⟩ c₀) (h₁ : MRes DD Θ M ⟨a, ρ.child κ⟩ c₁) :
    c₀.proj [κ] = some c₁ := by
  obtain ⟨π₀, π₁, τR, τ₀, d, hd, hp, -, -, -, hc⟩ := h₀
  obtain ⟨π₀', π₁', τR', τ₀', d', hd', hp', -, -, -, hc'⟩ := h₁
  have hd'' : M ⟨a, ⟨ρ.region, π₀'⟩⟩ = some d' := hd'
  have hk := hM.2.2 ⟨a, ⟨ρ.region, π₀⟩⟩ ⟨a, ⟨ρ.region, π₀'⟩⟩ (by simp [hd]) (by simp [hd'']) rfl
  simp only [Loc.mk.injEq, Pos.mk.injEq, true_and] at hk
  subst hk
  rw [hd] at hd''; cases hd''
  have hp'' : ρ.path ++ [κ] = π₀ ++ π₁' := hp'
  rw [hp, List.append_assoc] at hp''
  have := List.append_cancel_left hp''
  rw [← this, Cursor.proj_append, hc] at hc'
  simpa using hc'

/-- T-LetLoc-Advance-Field observes its argument at its own position. -/
theorem DNode.advField_obs {n : DNode DD FD} {k l : Loc} {K : Con} {j : ℕ} {t : LTy}
    (h : n.letlocEntry = some (k, .advField l K j t)) : AObs DD n.theta n.inA l.pos (.loc l) ∧ n.rule = .tAdvField := by
  cases n with
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h
  | e Θ J D =>
    cases D with
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K' j' τ' F e t' hA hN hS hU hty hchain hfresh hN'' hres
        hF D =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq, LocExpr.advField.injEq] at h
      obtain ⟨-, rfl, -, -, -⟩ := h
      exact ⟨hA, rfl⟩
    | _ => simp [DNode.letlocEntry] at h

/-- A replacement's side facts: a T-DataConstructor, or a `letloc` binding the
installed atom (lem:entry-follows). -/
theorem StepFactsRule.cases {l : Loc} {n : DNode DD FD} (h : StepFactsRule l n) :
    n.rule = .tData ∨ ∃ b, n.binder = some b ∧ b.atom = l.atom := by
  cases n with
  | p Θ J D => cases D; simp [StepFactsRule] at h
  | e Θ J D =>
    cases D with
    | tData => exact Or.inl rfl
    | tAdvField => exact Or.inr ⟨_, rfl, h.1.symm⟩
    | tAdvTags => exact Or.inr ⟨_, rfl, h.1.symm⟩
    | tAfter => exact Or.inr ⟨_, rfl, h.1.symm⟩
    | _ => simp [StepFactsRule] at h

/-- lem:live-prefix (Pending field-link prefix). Let `D` be
a clause-complete derivation of the expression judgment whose inputs are a
configuration's, with store well-formedness of its components with `M`, `S`
(`M` of its sort). Let `E = A(ρ₀)`, `L_x^{ρ₀} = root_C(E)`, both `L_x^{ρ₀}` and
`L_x^{ρ₀.(DC,j)}` in `D`'s input `N`, and `K` (at `c`) a T-DataConstructor of
`D` at destination `L_x^{ρ₀}` consuming `L_x^{ρ₀.(DC,j)}` (its `j`-th factored
field, by lem:claim-site). For the chain-root sequence `L_0 = L_x, …, L_r = E`:
every `L_i^{ρ₀}` is in `D`'s input `N`, every link is `advanceField` at `DC`
with index `i`, and `r < j`. `⊢wfdecl`, the write-log condition and binder
uniqueness and scope are not used and are dropped (stronger). -/
theorem lem_live_prefix {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M)
    {ρ₀ : Pos} {DC : Con} {j : ℕ} {Lx : Atom} {Ee : Loc}
    (hE : AObs DD Θ J.A ρ₀ (.loc Ee)) (hroot : ChainRoot J.C Ee ⟨Lx, ρ₀⟩)
    (hN₀ : (⟨Lx, ρ₀⟩ : Loc) ∈ J.N) (hN₁ : (⟨Lx, ρ₀.child ⟨DC, j⟩⟩ : Loc) ∈ J.N)
    {c : List ℕ} {Kn : DNode DD FD} (hKn : (DNode.e _ J D).subAt c = some Kn) (hrK : Kn.rule = .tData)
    (hresK : Kn.resLoc = ⟨Lx, ρ₀⟩) (hUK : (⟨Lx, ρ₀.child ⟨DC, j⟩⟩ : Loc) ∈ Kn.inU)
    (hUK' : (⟨Lx, ρ₀.child ⟨DC, j⟩⟩ : Loc) ∉ Kn.outU) :
    ∀ (r : ℕ) (ls : ℕ → Atom), ls 0 = Lx → ls r = Ee.atom →
      (∀ i, 1 ≤ i → i ≤ r → ∃ K' k t, J.C ⟨ls i, ρ₀⟩ = some (.advField ⟨ls (i - 1), ρ₀⟩ K' k t)) →
      (∀ i, i ≤ r → (⟨ls i, ρ₀⟩ : Loc) ∈ J.N) ∧
      (∀ i, 1 ≤ i → i ≤ r → ∃ t, J.C ⟨ls i, ρ₀⟩ = some (.advField ⟨ls (i - 1), ρ₀⟩ DC i t)) ∧
      r < j := by
  intro r ls h0 hr hlinks
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hroot0 : E.subAt [] = some E := rfl
  obtain ⟨ea, ep⟩ := Ee
  have hep : ep = ρ₀ := hE.pos
  subst hep
  simp only at hr
  subst hr
  -- the chain's links are distinct (its root is no field link)
  have hdist : ∀ i, i < r → ls i ≠ ls r := by
    intro i hi heq
    have key : ∀ k, k ≤ i → ls (i - k) = ls (r - k) := by
      intro k
      induction k with
      | zero => intro _; simpa using heq
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        obtain ⟨K₁, k₁, t₁, e₁⟩ := hlinks (i - k) (by omega) (by omega)
        obtain ⟨K₂, k₂, t₂, e₂⟩ := hlinks (r - k) (by omega) (by omega)
        rw [h1, e₂] at e₁
        simp only [Option.some.injEq, LocExpr.advField.injEq, Loc.mk.injEq, and_true] at e₁
        have : i - (k + 1) = i - k - 1 := by omega
        have h' : r - (k + 1) = r - k - 1 := by omega
        rw [this, h', e₁.1]
    have h0' := key i le_rfl
    simp only [Nat.sub_self] at h0'
    obtain ⟨K₁, k₁, t₁, e₁⟩ := hlinks (r - i) (by omega) (by omega)
    rw [← h0', h0] at e₁
    exact hroot.2.1 ⟨_, e₁, trivial⟩
  -- the atoms of the chain are bound by no `letloc` (they occur in the root `C`)
  have hfr : 1 ≤ r → ∀ i, i ≤ r → FreeAtom E (ls i) := by
    intro hr1 i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨K₁, k₁, t₁, e₁⟩ := hlinks 1 le_rfl hr1
      exact freeAtom_of_rootC E ⟨_, _, e₁, Or.inr (by simp [LocExpr.locs, locAtoms])⟩
    · obtain ⟨K₁, k₁, t₁, e₁⟩ := hlinks i hi0 hi
      exact freeAtom_of_rootC E ⟨_, _, e₁, Or.inl rfl⟩
  have hs := lem_claim_site Kn hrK hUK hUK'
  have hKnv : ¬ E.IsValuePremiseAt c := fun hv => by
    rcases DNode.rule_of_valuePremise hKn hv with h | h <;> rw [hrK] at h <;> cases h
  have hKc : ((c, false) : Boundary) ∈ Boundaries E := ⟨by simp [hKn], hKnv⟩
  cases Kn with
  | p _ JK DK => cases DK; simp [DNode.rule] at hrK
  | e ΘK JK DK =>
    cases DK with
    | tData Γk Sgk Ck Ak Nk Uk K L ρK vsK τK τRK τs lsK lsK' F hK hRK hτK hnK hl₀ hfac htags hafter hN
        hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.resLoc, Loc.mk.injEq] at hresK
      obtain ⟨hL, hρ⟩ := hresK
      subst hL; subst hρ
      -- the factored site: `K`'s constructor is `DC`, and `1 ≤ j ≤ m`
      obtain ⟨hKD, hj1, hjm⟩ : K = DC ∧ 1 ≤ j ∧ j ≤ numFactored τs τK := by
        rcases hs.1 with ⟨⟨-, j', hj1, hj2, hxp⟩, -⟩ | ⟨⟨hxp, -⟩, -⟩
        · have hk : (⟨DC, j⟩ : Key) = ⟨K, j'⟩ := by simpa [Pos.child] using hxp
          simp only [Key.mk.injEq] at hk
          obtain ⟨h1, h2⟩ := hk
          subst h1; subst h2
          exact ⟨rfl, hj1, hj2⟩
        · exfalso
          have := congrArg (fun p : Pos => p.path.length) hxp
          simp [Pos.child] at this
      subst hKD
      have hNk : ∀ {x : Loc}, x ∈ Nk → x ∈ BoundaryN E (c, false) := fun h => by
        rw [BoundaryN_at hKn]; exact h
      have hKN : ∀ i, i ≤ numFactored τs τK → (⟨lsK i, ρK⟩ : Loc) ∈ Nk := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [hl₀]; exact hN
        · exact hNchain i hi0 hi
      -- the invariant
      let P : ℕ → Prop := fun i => (⟨ls i, ρK⟩ : Loc) ∈ J.N ∧ ls i = lsK i ∧
        (1 ≤ i → ∃ t, J.C ⟨ls i, ρK⟩ = some (.advField ⟨ls (i - 1), ρK⟩ K i t))
      have main : ∀ n, n ≤ r → n ≤ j → ∀ i, i ≤ n → P i := by
        intro n
        induction n with
        | zero =>
          intro _ _ i hi
          obtain rfl : i = 0 := by omega
          exact ⟨by rw [h0]; exact hN₀, by rw [h0, hl₀], fun h => absurd h (by omega)⟩
        | succ n ih =>
          intro hnr hnj i hi
          rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
          · exact ih (by omega) (by omega) i (by omega)
          obtain rfl : i = n + 1 := by omega
          have hPn := ih (by omega) (by omega) n le_rfl
          have hn1m : n + 1 ≤ numFactored τs τK := by omega
          have hτ : n < τs.length := by have := numFactored_le τs τK; omega
          have hKf := hfac (n + 1) (by omega) hn1m τs[n] (by simp [List.getElem?_eq_getElem hτ])
          simp only [Nat.add_sub_cancel] at hKf
          obtain ⟨K'', k'', t'', hCl⟩ := hlinks (n + 1) (by omega) hnr
          simp only [Nat.add_sub_cancel] at hCl
          rcases E.inC_decomp c _ hKn _ _ hKf with hrootC | ⟨a₂, r', Bq, hca, hr', hBq, hBe⟩
          · -- (i) `K`'s link is a root entry: chain uniqueness (swf:chains) identifies it
            have heq := hswf.chains.2.1 ⟨ls n, ρK⟩ hPn.1 _ _ _ _ hCl hrootC (by simp [LocExpr.pred])
              (by simp [LocExpr.pred, hPn.2.1])
            simp only [Loc.mk.injEq, and_true] at heq
            refine ⟨?_, heq, fun _ => ?_⟩
            · have hx : (⟨ls (n + 1), ρK⟩ : Loc) ∈ BoundaryN E (c, false) := by
                rw [heq]; exact hNk (hKN (n + 1) hn1m)
              have := free_pending_root E hcc' (hfr (by omega) (n + 1) hnr) hKc hx
              rw [BoundaryN_at hroot0] at this; exact this
            · have e1 : J.C ⟨ls (n + 1), ρK⟩ = Ck ⟨lsK (n + 1), ρK⟩ := by
                rw [heq]; exact hrootC.trans hKf.symm
              rw [e1, hKf, ← hPn.2.1]
              exact ⟨_, rfl⟩
          · -- (ii) a `letloc` records it: the entry `A(ρ₀)` passed from `E` to `L_n`, installed by a
            -- T-DataConstructor that removed `L_n^{ρ₀}` from `N` before `K` asks it pending
            exfalso
            obtain ⟨hobsB, hrB⟩ := DNode.advField_obs hBe
            have hBqnv : ¬ E.IsValuePremiseAt a₂ := fun hv => by
              rcases DNode.rule_of_valuePremise hBq hv with h | h <;> rw [hrB] at h <;> cases h
            have hBqb : ((a₂, false) : Boundary) ∈ Boundaries E := ⟨by simp [hBq], hBqnv⟩
            have hobs0 : AObs DD Θ (BoundaryA E ([], false)) ρK (.loc ⟨ls r, ρK⟩) := by
              rw [BoundaryA_at hroot0]; exact hE
            obtain ⟨l', hl', hrtg, -⟩ := lem_entry_follows E (flow_sandwich E hcc' _ hBqb).1 hobs0
            have hobsB' : AObs DD Θ (BoundaryA E (a₂, false)) ρK (.loc ⟨lsK n, ρK⟩) := by
              -- `Bq`'s `Θ` extends the root's and agrees with it at `ρK`'s region
              rw [BoundaryA_at hBq]
              exact (AObs.theta_congr (hobs0.theta_ext_eq (DNode.subAt_theta_ext hBq)) _).2 hobsB
            have hl'eq : l' = ⟨ls n, ρK⟩ := by rw [hPn.2.1]; exact AObs.loc_functional hl' hobsB'
            subst hl'eq
            rcases Relation.ReflTransGen.cases_tail hrtg with he | ⟨x, -, hstep⟩
            · simp only [Loc.mk.injEq, and_true] at he
              exact hdist n (by omega) he
            obtain ⟨-, -, a₁, n₁, hn₁, -, ⟨hsr, hout, -⟩, -, hfl⟩ := hstep
            rcases StepFactsRule.cases hsr with hr₁ | ⟨b, hb, hba⟩
            · have hne : a₁ ≠ a₂ := by
                rintro rfl
                rw [DNode.subAt_functional hn₁ hBq, hrB] at hr₁; cases hr₁
              rcases Relation.ReflTransGen.cases_head hfl with h | ⟨w, hw, hwl⟩
              · simp only [Prod.mk.injEq, and_true] at h; exact hne h
              have hw' := FlowEdge.from_removal hn₁ (Or.inl hr₁) hw
              simp only [DNode.postN, hr₁, reduceCtorEq, ite_false] at hw'
              subst hw'
              have hKafter : FlowLe E (a₂, false) (c, false) :=
                (flow_subtree_sandwich hcc' hBq hBqnv hKc ⟨r', by simp [hca]⟩).1
              have hnot := free_not_reenter E (hfr (by omega) n (by omega)) (hwl.trans hKafter)
                (by rw [BoundaryN_at hn₁]; simpa using hout hr₁)
              exact hnot (by rw [hPn.2.1]; exact hNk (hKN n (by omega)))
            · exact hfr (by omega) n (by omega) ⟨a₁, n₁, b, hn₁, hb, hba⟩
      -- E. `r < j`: the `j`-th link's traversal would start at `L_x^{ρ₀.(DC,j)}`'s unwritten cell
      have hrj : r < j := by
        by_contra hge
        push Not at hge
        have hP : ∀ i, i ≤ j → P i := main j hge le_rfl
        obtain ⟨c₀, hc₀, -⟩ := hswf.nursery _ hN₀
        obtain ⟨c₁, hc₁, hc₁w⟩ := hswf.nursery _ hN₁
        have hproj : ∀ s, s + 1 ≤ j → ∀ cs, MRes DD Θ M ⟨ls s, ρK⟩ cs →
            cs.proj [⟨K, j⟩] = c₀.proj [⟨K, j⟩] := by
          intro s
          induction s with
          | zero =>
            intro _ cs hcs
            rw [h0] at hcs
            rw [MRes.functional hM hcs hc₀]
          | succ s ih =>
            intro hs cs hcs
            obtain ⟨t, ht'⟩ := (hP (s + 1) (by omega)).2.2 (by omega)
            simp only [Nat.add_sub_cancel] at ht'
            obtain ⟨c', hc'⟩ := (hswf.constraints _ _ ht').2.1 _ rfl
            obtain ⟨cK, g, -, -, rfl⟩ :=
              ((hswf.constraints _ _ ht').2.2.2.2.2 _ _ _ _ rfl).2 cs c' hcs hc'
            rw [Cursor.proj_replace_ne _ _ (by simp; omega)]
            exact ih (by omega) c' hc'
        obtain ⟨t, ht'⟩ := (hP j le_rfl).2.2 hj1
        obtain ⟨cj, hcj⟩ := (hswf.constraints _ _ ht').1
        obtain ⟨c', hc'⟩ := (hswf.constraints _ _ ht').2.1 _ rfl
        obtain ⟨cK, g, hcK, ⟨Dv⟩, -⟩ :=
          ((hswf.constraints _ _ ht').2.2.2.2.2 _ _ _ _ rfl).2 cj c' hcj hc'
        rw [hproj (j - 1) (by omega) c' hc', MRes.proj_child hM (by rw [← h0] at hc₀ ⊢; simpa [h0] using hc₀) hc₁]
          at hcK
        cases hcK
        exact hc₁w Dv.start_written
      exact ⟨fun i hi => (main r le_rfl (by omega) i hi).1,
        fun i hi1 hi => (main r le_rfl (by omega) i hi).2.2 hi1, hrj⟩
    | _ => simp [DNode.rule] at hrK

end SoCal
