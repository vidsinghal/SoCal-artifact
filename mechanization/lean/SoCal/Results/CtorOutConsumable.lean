/-
lem:ctor-out-consumable (Consumable-value bounds after construction).
-/
import SoCal.Results.CtorOutEntry
import SoCal.Results.ReadySurvivorFamily

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:claim-ascent at a consumable value one key below a T-DataConstructor's
destination `L^ρ`, with the chain-mediated case refused as in
lem:constructor-claim-below (its terminal's chain root is `A(ρ)`'s, which is
`L^ρ`, pending, or a consumable chain location): the value's own atom stands
pending at `ρ`. -/
theorem field_member_parent_pending {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {Kd : Con} {vsd : List Val} (hsubj : Jn.subject = .inl (.datacon Kd Jn.resLoc vsd))
    {κ : Key} {Lu : Atom} (hU : (⟨Lu, Jn.resLoc.pos.child κ⟩ : Loc) ∈ J.U) :
    (⟨Lu, Jn.resLoc.pos⟩ : Loc) ∈ J.N := by
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  have hroot0 : E.subAt [] = some E := rfl
  have hUN : ∀ l, l ∈ J.U → l ∈ J.N → False := fun l hu hn => by
    obtain ⟨c, hc1, hdom, -⟩ := hswf.claimsWalk l hu
    obtain ⟨c', hc2, hund⟩ := hswf.nursery l hn
    rw [MRes.functional hM hc2 hc1] at hund; exact hund hdom
  -- the branch `β ∋ In(D), In(J)`
  have hJnv : ¬ E.IsValuePremiseAt pJ := fun hv => by
    rcases DNode.rule_of_valuePremise hJ hv with h | h <;> rw [hrJ] at h <;> cases h
  have hJb : ((pJ, false) : Boundary) ∈ Boundaries E := ⟨by simp [hJ], hJnv⟩
  have hrb : (([], false) : Boundary) ∈ Boundaries E := ⟨by simp [hroot0], not_valuePremise_root E⟩
  obtain ⟨β, hβ, hinβ, hJβ⟩ :=
    (flow_comparable_iff_branch E hrb hJb).1 (Or.inl (flow_sandwich E hcc' _ hJb).1)
  have prelim : ∀ {c' : List ℕ} {K' : DNode DD FD}, E.subAt c' = some K' → K'.rule = .tData →
      (c', false) ∈ β → K'.resLoc = Jn.resLoc → c' = pJ := fun hK' hr' hβ' hres =>
    tData_dest_unique E hcc' hnd hsc hβ hJ hrJ hJβ hJin.2.2.2.1 hK' hr' hβ' hres
  obtain ⟨c₁, Kc, -, -, -, -, -, -, halt⟩ :=
    lem_claim_ascent D hcc hwl hswf hM hAwf hsb hout (ρ₁ := Jn.resLoc.pos) (κ := κ) hA hU hβ hinβ
  rcases halt with ⟨⟨-, hLuN⟩, -⟩ | ⟨⟨La, n', lsd, ksd, -, -, ⟨-, -, -, -, hNall, -, hterm⟩, -⟩, -⟩
  · exact hLuN
  exfalso
  obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, hzU, -, -, -, hEe, hroot, hEeN, -⟩ := hterm
  have hzN := hNall n' le_rfl
  -- the chain-mediated case: lem:constructor-claim-below's Part A reading
  obtain ⟨hSg, hC, hAe, hNe, hUe⟩ := hJin
  cases Jn with
  | p _ JJ DJ => cases DJ; simp [DNode.rule] at hrJ
  | e Θn JJ DJ =>
  -- the node's `Θ` extends the root's and agrees with it at the destination's region (`hA`)
  have hρΘ : Θ JJ.t.loc.pos.region = Θn JJ.t.loc.pos.region := by
    obtain ⟨l, hl⟩ := hA; exact hl.theta_ext_eq (DNode.subAt_theta_ext hJ)
  cases DJ with
  | tData Γ Sg C A N U K L ρ vs τJ τR τs ls ls' F hK hR hτJ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself =>
    simp only [DNode.inC, DNode.inA, DNode.inN, DNode.inU, DNode.inSg] at hC hAe hNe hUe hSg
    subst hC hAe hNe hUe hSg
    have hρ : Θ ρ.region = Θn ρ.region := hρΘ
    replace hAentry := And.intro (fun hp => (AObs.theta_congr hρ _).2 (hAentry.1 hp))
      (fun hp => And.intro ((AObs.theta_congr hρ _).2 (hAentry.2 hp).1) (hAentry.2 hp).2)
    simp only [DNode.resLoc] at prelim hresz hzU hzN hEe hroot hU ⊢
    set m := numFactored τs τJ with hm
    have hmle : m ≤ τs.length := numFactored_le τs τJ
    have hJroot : ChainRoot J.C ⟨ls m, ρ⟩ ⟨L, ρ⟩ := by
      refine ⟨rfl, hlink, m, ls, hl₀, rfl, fun k h1 h2 => ?_⟩
      have hk : k - 1 < τs.length := by omega
      exact ⟨_, _, _, hfac k h1 h2 _ (List.getElem?_eq_getElem hk)⟩
    rcases Nat.eq_zero_or_pos (τs.length - m) with hp | hp
    · obtain ⟨hAm, -⟩ := hAentry.2 hp
      have hEeq := AObs.loc_functional hEe hAm
      subst hEeq
      have hz := hroot.functional hJroot
      simp only [Loc.mk.injEq, and_true] at hz
      subst hz
      have hcz := prelim hKz hrz hczβ hresz
      subst hcz
      rw [DNode.subAt_functional hKz hJ] at hzU
      exact hUN _ hzU hzN
    · have hEeq := AObs.loc_functional hEe (hAentry.1 hp)
      subst hEeq
      exact hUN _ (hUself _ (by omega)) hEeN
  | _ => simp [DNode.rule] at hrJ

/-- lem:ctor-out-consumable. In lem:ctor-out-entry's setting, for a non-empty
`π'` and `L_u^{ρ.π'} ∈ U'` (that `π' ∈ paths(τ)` is derived: the retained
member's position is typed by swf:claims-walk): (1) `L_u^{ρ.π'} ∈ U`; (2) `π'` is one
key `κ`, and swf:claims-walk's traversal from `M(L_u)` over `S`, ending at
`e_u = endOf(L_u)`, is one over `S⁺ = S ++ [(ρ[d], K)]` with the same end; (3)
with `i_κ = ⟨d⟩CF↓κ`, at every `π_e` of the field's type,
`e_u(π_e) ≤ i_κ(π_e)` and `e_u(π_e) ≤ g(π_e)` for every traversal over `S⁺`
from `i_κ` ending at `g`, so `e_u(π_e) ≤ F⁺_κ(π_e)` in either case of
`F⁺_κ`. The freshness of `ρ[d]` is not used and is dropped (stronger). -/
theorem lem_ctor_out_consumable (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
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
    {π' : Path} {Lu : Atom} (hne : π' ≠ [])
    (hU' : (⟨Lu, Jn.resLoc.pos.extend π'⟩ : Loc) ∈ Jn.outU) :
    (⟨Lu, Jn.resLoc.pos.extend π'⟩ : Loc) ∈ J.U ∧
    ∃ κ, π' = [κ] ∧ ∃ τu eu, PosTy DD Θ (Jn.resLoc.pos.extend π') τu ∧
      Nonempty (VWF DD S (Jn.resLoc.pos.extend π') (MGet DD Θ M ⟨Lu, Jn.resLoc.pos.extend π'⟩) τu eu) ∧
      Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π')
        (MGet DD Θ M ⟨Lu, Jn.resLoc.pos.extend π'⟩) τu eu) ∧
      eu = endOf DD Θ S M ⟨Lu, Jn.resLoc.pos.extend π'⟩ ∧
      ∃ iκ, (Cursor.mk i CF).proj [κ] = some iκ ∧ ∀ πe, PathOf DD τu πe →
        eu.ix πe ≤ iκ.ix πe ∧
        ∀ g, Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π') iκ τu g) →
          eu.ix πe ≤ g.ix πe := by
  have hWO : WriteOnce S := hwl.2
  obtain ⟨Γ, t, ⟨DJ⟩⟩ := DNode.tData_judgO hrJ hJin hsubj
  -- the node's `Θ` extends the root's and agrees with it at the destination's
  -- region, where the root's `A` observes (`hA`): read the node at the root's `Θ`
  obtain ⟨DJ⟩ := DJ.datacon_retheta rfl (by obtain ⟨l, hl⟩ := hA; exact DNode.theta_root_of_obs (q := ⟨Jn.resLoc.pos.region, []⟩) hJ hl)
  have hNJ : Jn.resLoc ∈ J.N := (DJ.datacon_facts rfl).2.1
  -- 1. retention: the one adjoined location stands at `ε`
  have hU : (⟨Lu, Jn.resLoc.pos.extend π'⟩ : Loc) ∈ J.U := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, hUeq, -, -, -, -⟩ := lem_chain_walk_U hM hswf.constraints hswf.nursery hswf.claimsWalk DJ hc
    rw [hUeq] at hU'
    rcases hU' with h | h
    · exact h.1.1
    · exfalso
      have := congrArg (fun l : Loc => l.pos.path.length) (Set.mem_singleton_iff.1 h)
      simp only [Pos.extend, List.length_append] at this
      have h' : Jn.resLoc.pos.path.length + π'.length = Jn.resLoc.pos.path.length := this
      exact hne (List.length_eq_zero_iff.1 (by omega))
  refine ⟨hU, ?_⟩
  -- `π'` is a path of `τ`: swf:claims-walk types the retained member's position
  have hπ' : PathOf DD τ π' := by
    obtain ⟨-, -, -, τu, -, ⟨τR, hR, hτu⟩, -⟩ := hswf.claimsWalk _ hU
    obtain ⟨τR', hR', hτρ⟩ := hτ
    simp only [Pos.extend] at hR hτu
    rw [hR'] at hR; cases hR
    exact ((TypeAt.append hτρ π' τu).1 hτu).pathOf
  -- 2. one key, and the traversal carried to `S⁺`
  obtain ⟨κ, rfl, item2, item3⟩ :=
    lem_ready_survivor_family hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc hτ Df hπ' hne hU hU'
  set lu : Loc := ⟨Lu, Jn.resLoc.pos.extend [κ]⟩ with hludef
  obtain ⟨cw, hcw, -, τu, eu, hPu, ⟨Dw⟩⟩ := hswf.claimsWalk _ hU
  have hend := endOf_of_vwf hwf hWO hM hcw hPu Dw
  have hMw := MGet_eq hM hcw
  subst hMw
  have hext : ∃ T, S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)] = S ++ T := ⟨_, rfl⟩
  refine ⟨κ, rfl, τu, eu, hPu, ⟨Dw⟩, ⟨Dw.extend hext⟩, hend.symm, ?_⟩
  -- 3. `i_κ` and the bound
  obtain ⟨τR, hR, hτR⟩ := hτ
  have hcur : IsCursor DD τ (.mk i CF) := by cases Df; assumption
  obtain ⟨τκ, hTκ⟩ := hπ'.typeAt
  obtain ⟨iκ, hiκ, -⟩ := hcur.proj hTκ
  have hτκ : τκ = τu := PosTy.functional (ρ := lu.pos) ⟨τR, hR, (hτR.append [κ] τκ).2 hTκ⟩ hPu
  subst hτκ
  refine ⟨iκ, hiκ, fun πe hπe => ?_⟩
  have hπκe : PathOf DD τ (κ :: πe) := by simpa using PathOf.append hTκ hπe
  have hixκ : (Cursor.mk i CF).ix (κ :: πe) = iκ.ix πe := Cursor.ix_cons_of_proj hiκ πe
  have ha : eu.ix πe ≤ iκ.ix πe := by
    by_cases hread : ∃ a, VWF.ReadAt ⟨_, _, _, _, Dw⟩ a πe
    · -- A. a read at `π_e`: lem:ready-survivor-family part 3
      have := item3 τκ eu Dw hPu πe hπκe hread
      rw [hend, hixκ] at this; exact this
    · -- B. no read at `π_e`
      push Not at hread
      have hπe0 : πe ≠ [] := by
        rintro rfl
        exact hread _ ⟨_, .root _, rfl⟩
      have hle : eu.ix πe ≤ (MGet DD Θ M lu).ix πe := by
        by_contra h
        push Not at h
        exact hread _ ((lem_deep_extent hWO Dw πe hπe).2.2.2 hπe0 h)
      -- the value's own atom is pending at `ρ`, and leads `L` strictly at `κ`
      have hLd : (⟨Lu, Jn.resLoc.pos⟩ : Loc) ∈ J.N :=
        field_member_parent_pending D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj
          (κ := κ) (by rw [← Pos.extend_single]; exact hU)
      obtain ⟨cd, hcd, -⟩ := hswf.nursery _ hLd
      have hproj : cd.proj [κ] = some (MGet DD Θ M lu) := MRes.proj_of_extend hM hcd hcw
      have hwe : (MGet DD Θ M lu).idx < eu.idx := by
        obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward Dw [] (.nil _)
        simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
        subst hn hn'
        exact hlt' rfl
      have e0 : ∀ c' : Cursor, c'.ix [] = c'.idx := fun c' => by simp [Cursor.ix, Cursor.rootAt_nil]
      have hlead : (MGet DD Θ M ⟨Lu, Jn.resLoc.pos⟩).ix [κ] < (MGet DD Θ M Jn.resLoc).ix [κ] := by
        rw [MGet_eq hM hcd, MGet_eq hM hc, Cursor.ix_cons_of_proj hproj, e0]
        rw [hend] at item2
        omega
      have hcross := hswf.nurseryCross Lu Jn.resLoc.atom Jn.resLoc.pos hLd hNJ ⟨_, hcd⟩ ⟨_, hc⟩ τ [κ]
        (κ :: πe) ⟨τR, hR, hτR⟩ hπ' hπκe ⟨πe, rfl⟩ hlead
      rw [MGet_eq hM hcd, MGet_eq hM hc, Cursor.ix_cons_of_proj hproj, hixκ] at hcross
      omega
  refine ⟨ha, fun g ⟨Dg⟩ => ?_⟩
  obtain ⟨n, n', hn, hn', hnn, -⟩ := lem_vwf_forward Dg πe hπe
  have h1 : iκ.ix πe = n := by simp [Cursor.ix, hn]
  have h2 : g.ix πe = n' := by simp [Cursor.ix, hn']
  omega

end SoCal
