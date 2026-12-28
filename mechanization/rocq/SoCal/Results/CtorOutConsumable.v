(** * lem:ctor-out-consumable: consumable-value bounds after construction

    The Rocq counterpart of Lean's [field_member_parent_pending] and
    [lem_ctor_out_consumable] ([Results/CtorOutConsumable.lean]).

    The setting is lem:constructor-claim-below's ([Results.ConstructorClaimBelow],
    section [ccb], copied): lem:claim-descends's, read at the root input
    only, with a T-DataConstructor [J] of [t] at [pJ] whose [C], [A]
    (pointwise), [N] and [U] are the root's, at destination [L^{R.π}] with
    [τ = typeAt(τ_R, π)]. [M(L^{R.π}) = ⟨i⟩CF], [S⁺ = S · (R.π[i], K)]
    ([Sp i]), and [F⁺] is [CtorOutEntry]'s relation [FPlus DD S⁺ ρ' c τ' F].
    [J]'s outputs [A'], [N'], [U'] are [ac_A ΩJ'], [ac_N ΩJ'], [ac_U ΩJ'],
    read off the rule at [J]'s own [Θ_J]; [Θ_J] is never assumed equal to
    the root's (the types are read at the root's [Θ] through
    lem:ready-survivor-family and lem:ctor-out-entry, which read [J] through
    [ccb_theta] / [cw_theta], agreement at [R]).

    Exports.
    - [coc_no_read] (top level, any valid tree [t_u] from [c_u] ending at
      [e_u], [WriteOnce S]): at [π_e ≠ ε], [t_u] reads no cell at [π_e] iff
      [c_u(π_e) = e_u(π_e)] (lem:deep-extent items 1 and 4, lem:vwf-forward).
      At [π_e = ε] the traversal always reads (its root cell, [root_read]).
    - [coc_parent_pending κ L_u] (Lean's [field_member_parent_pending]):
      [L_u^{R.π.κ} ∈ U] gives [L_u^{R.π} ∈ N]. lem:claim-ascent at [R.π]
      along the branch through [In(D)] and [In(J)] ([ccb_branch]); its
      chain-mediated case is refused exactly as in the proof of
      lem:constructor-claim-below: [descends_closing] reads the chain root
      of [A(R.π)] pending, and [ccb_partA] refutes it at [J]'s own chain.
    - [coc_retained π' L_u] (item 1): [π' ≠ ε] and [L_u^{R.π.π'} ∈ U'] give
      [L_u^{R.π.π'} ∈ U]: [J]'s where-clause [U' = (U − K_J) ∪ {L^{R.π}}]
      ([dc_U']), the one adjoined location standing at [ε].
    - [ctor_out_consumable_core i CF π' L_u]: at the destination's
      resolution, with no freshness hypothesis: (1) retention; (2) [π' = [κ]]
      one factored key, the field type [τ_κ] at [R.π.κ] (root [Θ]),
      [M(L_u) = c_u], the claims-walk tree [t_u] over [S] valid over [S⁺]
      too (lem:vwf-fun (2)) with the same end [e_u], [EndOf(L_u) = e_u]
      over both stores, [e_u] the unique end over [S⁺] (lem:vwf-fun (1)),
      [i_κ = ⟨i⟩CF↓κ] and [F⁺_κ] exhibited; (3) at every [π_e] of [τ_κ],
      [e_u(π_e) ≤ i_κ(π_e)] and [e_u(π_e) ≤ F(π_e)] at every [F] with
      [FPlus S⁺ (R.π.κ) i_κ τ_κ F], every index defined.
    - [lem_ctor_out_consumable_of_path i CF π' L_u]: the core's form, with the
      path hypothesis [PathOf τ π'] ([coc_path] derives it) and the TeX's
      [R.π[i] ∉ addrs S]; the latter is unused (swf:nursery derives it, as in
      lem:cover-datacon's, lem:constructor-frontier-clear's and
      lem:ctor-out-entry's statements).
    - [lem_ctor_out_consumable i CF π' L_u]: the TeX's hypotheses exactly.
    - [ctor_out_consumable_exists π' L_u]: the same at the destination's
      resolution, exhibited and unique ([chain_walk_dest]).

    [EndOf … S⁺ …] in the core is Rocq's relational [EndOf] (def:endof at
    any traversal from [M(L_u)] at the position's type) holding of the
    transported traversal ([cov_EndOf_extend]); it is not obtained from
    swf:claims-walk at the output components and assumes no output
    StoreWF. The TeX names this cursor [e_u] because its def:endof is read
    off the clause; [lem_cover_datacon_walk] is the consumer-side
    clause and is not used here.

    Route for item 3: the read-path-restricted bound of
    lem:ready-survivor-family (3) gives the all-path bound as follows. Fix
    [π_e]; [c_u(π_e) = k_c ≤ k_e = e_u(π_e)] by lem:vwf-forward. The split is
    structural on [π_e] and, at [π_e ≠ ε], on the decidable [k_c < k_e]:
    - A ([π_e = ε], or [π_e ≠ ε] and [k_c < k_e]): [t_u] reads at [π_e] (its
      root cell at [ε]; lem:deep-extent item 4 otherwise), so
      lem:ready-survivor-family (3), whose premise is exactly that read,
      gives [e_u(π_e) ≤ i_κ(π_e)] (its witnesses agree with these: same
      cursors, [root_at] functional).
    - B ([π_e ≠ ε], [k_c = k_e]): [coc_parent_pending] puts [L_u^{R.π}] in
      the input [N]; swf:nursery resolves it to [c_d], and [c_d↓κ = c_u]
      ([MRes_child], def:mresolve). [c_d(κ) = c_u(ε) < e_u(ε)]
      ([vwf_curle], strict at [ε]) [≤ i_κ(ε)] (lem:ready-survivor-family
      (2)) [= ⟨i⟩CF(κ)]: a strict lead at [κ] between two members of the
      input [N] at [R.π] ([J]'s own [L^{R.π} ∈ N]). swf:nursery-cross at
      the input [N], [π₁ = [κ]], [π₃ = π_e], gives
      [c_u(π_e) ≤ i_κ(π_e)], so [e_u(π_e) = c_u(π_e) ≤ i_κ(π_e)]. This is
      the only use of swf:nursery-cross; never at [S⁺] or [N'].
    - Closing: [FPlus] is either a traversal over [S⁺] from [i_κ]
      (lem:vwf-forward: [i_κ(π_e) ≤ F(π_e)], both defined) or [F = i_κ].
    No decision of read existence or traversal existence is taken; the
    no-read characterisation is [coc_no_read], proved separately.

    Deviations. [FPlus] takes [DD] explicitly ([CtorOutEntry]'s
    definition): [FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F]. The TeX's
    case division "reads / reads none" is the decidable [nat] comparison
    above ([coc_no_read] shows it is the same division at [π_e ≠ ε]). Case
    A at [ε] reads lem:ready-survivor-family (3) with the root read rather
    than its item 2. [coc_parent_pending] calls lem:claim-ascent at [R.π]
    itself, so the descent ([ccb_down]) is not needed.

    Store clauses read here directly: swf:nursery, swf:nursery-cross (case
    B), swf:constraints and swf:chains' use uniqueness (inside
    [descends_closing]); the rest through lem:ready-survivor-family,
    lem:ctor-out-entry and lem:claim-ascent. Section hypotheses not read
    here directly (passed on): [Hcc], [Hsort], [Hsb], [Hout], [HE0],
    [HCJ], [HAJ]. Not assumed: restoration, AllocWF or StoreWF of the
    output components or of [S⁺], preservation, frontier totality, a
    decision of traversal existence or of read existence, default
    projections or indices, [Θ_J = Θ]. Field types only through
    [TyAt_functional] / [TypeAt_functional] at the same position. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission
  Results.Admission Alloc Results.Alloc StoreWF Results.StoreWF Results.ReadAddress Results.DeepExtent
  Results.ChainWalk Results.ClaimDescends Results.ClaimAscent Results.ClaimDescendsFull Results.ChainForward
  Results.ConstructorClaimBelow Results.CoverDatacon Results.DCStep Results.ReadySurvivorFamily Results.CtorOutEntry.

(** ** No read at a path: the interval is empty *)

(** At [π_e ≠ ε], a valid tree reads no cell at [π_e] iff its input and end
    cursors agree there (lem:deep-extent items 1 and 4; lem:vwf-forward for
    [c(π_e) ≤ c'(π_e)]). *)
Lemma coc_no_read {DD : Decls} St tu ρ' cu τκ eu πe :
  WriteOnce St → Valid DD St tu → vconcl tu = VJ ρ' cu τκ eu →
  πe ≠ [] → PathOf DD τκ πe →
  ((¬ ∃ x, ReadAt tu x πe) ↔ ∃ k, root_at cu πe = Some k ∧ root_at eu πe = Some k).
Proof.
  intros Hwo Hvt Hct Hne Hπe.
  destruct (lem_deep_extent St tu ρ' cu τκ eu πe Hwo Hvt Hct Hπe) as (i0 & e0 & Hi0 & He0 & H1 & _ & _ & H4).
  pose proof (VWF_of_tree St tu Hvt) as Hvu. rewrite Hct in Hvu. simpl in Hvu.
  destruct (proj1 (lem_vwf_forward St ρ' cu τκ eu Hwo Hvu) πe Hπe) as (i1 & e1 & Hi1 & He1 & Hle).
  rewrite Hi0 in Hi1. injection Hi1 as <-. rewrite He0 in He1. injection He1 as <-.
  split.
  - intros Hno. exists i0. split; [done|]. rewrite He0. f_equal.
    destruct (decide (i0 < e0)) as [Hlt|Hge]; [|lia].
    exfalso. apply Hno. eexists. exact (H4 Hne Hlt).
  - intros (k & Hk1 & Hk2) (x & Hx).
    rewrite Hi0 in Hk1. rewrite He0 in Hk2. injection Hk1 as Hk1. injection Hk2 as Hk2.
    destruct (H1 x Hx) as (_ & Hx1 & Hx2). lia.
Qed.

(** ** The setting *)

Section coc.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (Lb : Atom) (Rb : Region).
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St) (Hsort : AOfSort DD Θ (ac_A Ω)) (HM : MWF DD Θ M)
    (Hswf : StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St)
    (Hsb : SinglyBoundAgainst e FD Lb Rb) (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []).
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (tJ : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at t pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) tJ ΩJ'))))
    (HCJ : tc_C GJ = tc_C G) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω).
  Context (E0 : Loc) (HE0 : Observe DD Θ (ac_A Ω) (pos_region (loc_pos l)) [] (OLoc E0)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty tJ).
  Local Notation Sp i := (snoc St (MkAddr (loc_pos l) i) K).

  Lemma coc_cr : CReal DD Θ St (tc_C G) M. Proof. apply Hswf. Qed.
  Lemma coc_nur : Nursery DD Θ St M (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma coc_uses : ChainsUses (tc_C G) (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma coc_cross : NurseryCross DD Θ M (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma coc_wo : WriteOnce St. Proof. apply Hwl. Qed.

  (** ** The parent of a consumable field is pending *)

  (** Lean's [field_member_parent_pending]: lem:claim-ascent at [R.π], its
      chain-mediated case refused as in lem:constructor-claim-below. *)
  Theorem coc_parent_pending κ Lu :
    MkLoc Lu (pos_extend ρ [κ]) ∈ ac_U Ω → MkLoc Lu ρ ∈ ac_N Ω.
  Proof.
    intros HU.
    destruct (ccb_branch t Θ G Ω e τ̂ Ω' Hv Hcc Hc pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ) as (Sb & HS & Hin & HJin).
    destruct (lem_claim_ascent DD FD t Θ G Ω e τ̂ Ω' St M Lb Rb Sb ρ κ E0 Lu Hwf Hwl Hv Hcc Hc Hsort HM Hswf Hsb Hout
      HE0 HU HS Hin) as (c & _ & [(_ & HdN & _)|((La & n & ls & ks & cz & _ & _ & Hds & _) & _)]); [exact HdN|].
    (* the chain-mediated alternative: its terminal is the chain root of a pending [A(R.π)] *)
    exfalso.
    pose proof Hds as (_ & _ & _ & _ & Hpend & _ & ((_ & HczS & _) & _ & _) & Hfc & _ & E' & HE' & Hroot).
    destruct (descends_closing DD FD t Θ G Ω e τ̂ Ω' St M Sb ρ κ La c n ls ks cz Hv Hcc Hc coc_wo Hsort HM coc_cr
      coc_nur coc_uses Hds) as (E & HE & HEN & _).
    assert (E' = E) as -> by (by injection (Observe_functional _ _ _ _ _ HE' HE)).
    exact (ccb_partA t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb HM Hswf Hsb pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ
      HNJ HUJ Sb (ls n) κ cz E HS HJin Hfc HczS (Hpend n ltac:(lia)) HE HEN Hroot).
  Qed.

  (** ** Item 1: retention *)

  (** [J]'s own where-clause [U' = (U − K_J) ∪ {L^{R.π}}]: the adjoined
      location stands at [ε]. *)
  Theorem coc_retained π' Lu :
    π' ≠ [] → MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' → MkLoc Lu (pos_extend ρ π') ∈ ac_U Ω.
  Proof.
    intros Hne HU'.
    pose proof (ccb_rule t Hv pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ) as Hr.
    rewrite <-HUJ.
    destruct GJ as [Γ Σ C], ΩJ as [A N U], ΩJ' as [A' N' U']. simpl in *.
    apply (dc_U' τs Ls Ls' ΘJ Γ Σ C A N U K l args tJ A' N' U' Hr) in HU' as [(HU & _)|Heq]; [exact HU|].
    exfalso. apply (f_equal (λ x, length (pos_path (loc_pos x)))) in Heq.
    unfold pos_extend in Heq. simpl in Heq. rewrite length_app in Heq.
    destruct π'; [done|simpl in Heq; lia].
  Qed.

  (** ** The core, with no freshness hypothesis *)

  Theorem ctor_out_consumable_core i CF π' Lu :
    MRes DD Θ M l (CMk i CF) → PathOf DD τ π' → π' ≠ [] → MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
    MkLoc Lu (pos_extend ρ π') ∈ ac_U Ω ∧
    ∃ κ K2 jj τs2 τκ cu eu tu iκ,
      π' = [κ] ∧ κ = MkKey K2 jj ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ ∧
      TypeAt DD τ [κ] τκ ∧ TyAt DD Θ (pos_extend ρ [κ]) τκ ∧ MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cu ∧
      (* item 2: the claims-walk traversal over S, the same tree over S⁺, the same end *)
      Valid DD St tu ∧ Valid DD (Sp i) tu ∧ vconcl tu = VJ (pos_extend ρ [κ]) cu τκ eu ∧
      EndOf DD Θ St M (MkLoc Lu (pos_extend ρ [κ])) eu ∧ EndOf DD Θ (Sp i) M (MkLoc Lu (pos_extend ρ [κ])) eu ∧
      (∀ e', VWF DD (Sp i) (pos_extend ρ [κ]) cu τκ e' → e' = eu) ∧
      proj (CMk i CF) [κ] = Some iκ ∧ (∃ F, FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F) ∧
      (* item 3: at every path of the field type *)
      ∀ πe, PathOf DD τκ πe → ∃ a b, root_at eu πe = Some a ∧ root_at iκ πe = Some b ∧ a ≤ b ∧
        ∀ F, FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F → ∃ c, root_at F πe = Some c ∧ a ≤ c.
  Proof.
    intros Hcl Hπ Hne HU'.
    pose proof (coc_retained π' Lu Hne HU') as HU.
    split; [exact HU|].
    (* lem:ready-survivor-family: the key, the traversal, the root bound, the read-path bound *)
    destruct (lem_ready_survivor_family t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs Ls
      Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 π' Lu Hπ Hne HU HU')
      as (i0 & CF0 & f & κ & K2 & jj & τs2 & τκ & cu & eu & tu & iκ & _ & Hcuniq & Hf & _ & -> & Hκ & HK2 & Hj1
        & Hj2 & HTyκ & HTκ & Hcu & Hvt & Hct & _ & Heu & Hiκ & Hroot2 & Hbelow).
    pose proof (Hcuniq _ Hcl) as Heqc. injection Heqc as Hi0 HCF0. subst i0 CF0.
    pose proof (proj1 (VWF_sorts _ _ _ _ _ Hf)) as HcurT.
    (* the append: [S ⊑ S⁺], [S⁺] write-once *)
    destruct (chain_walk_append t Θ Ω Hv St M HM coc_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ i CF Hwl Hcl)
      as (_ & _ & Hwl' & Hext & _).
    assert (Hwo' : WriteOnce (Sp i)) by apply Hwl'.
    (* the traversal carried to [S⁺] (lem:vwf-fun (2)), the same end *)
    pose proof (VWF_of_tree St tu Hvt) as Hvu. rewrite Hct in Hvu. simpl in Hvu.
    destruct (lem_vwf_fun_extend St (Sp i) _ _ _ _ tu Hwf Hext Hwo' Hvt Hct) as [Hvt' _].
    pose proof (cov_VWF_extend St (Sp i) _ _ _ _ Hext Hwo' Hvu) as Hvu'.
    (* lem:ctor-out-entry at [κ]: [F⁺_κ] exists *)
    destruct (ctor_out_entry_core t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs Ls Ls' ΘJ GJ
      ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 i CF Hcl) as (fe & _ & _ & _ & _ & Hall).
    destruct (Hall [κ] Hπ) as (iπ & τ' & Hiπ & Hτ' & _ & _ & _ & _ & _ & _ & HFex & _).
    rewrite Hiκ in Hiπ. injection Hiπ as <-.
    rewrite (TypeAt_functional _ _ _ _ Hτ' HTyκ) in HFex.
    exists κ, K2, jj, τs2, τκ, cu, eu, tu, iκ.
    split_and!; try done.
    - exact (cov_EndOf_extend St (Sp i) M _ eu Hext Hwo' Heu).
    - intros e' He'. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf Hwo' He' Hvu').
    - intros πe Hπe.
      pose proof (PathOf_app _ _ _ _ HTyκ Hπe) as Hπ2.
      destruct (root_at_of_IsCursor _ _ _ HcurT Hπ2) as (b & Hb).
      assert (Hb' : root_at iκ πe = Some b) by (rewrite root_at_app, Hiκ in Hb; exact Hb).
      destruct (proj1 (lem_vwf_forward St _ _ _ _ coc_wo Hvu) πe Hπe) as (kc & ke & Hkc & Hke & Hle).
      (* A: at a path where [t_u] reads, lem:ready-survivor-family (3) *)
      assert (HA : (∃ x, ReadAt tu x πe) → ke ≤ b).
      { intros Hx. destruct (Hbelow πe Hπe Hx) as (a' & b' & Ha' & Hb'' & Hab').
        rewrite Hke in Ha'. rewrite Hb' in Hb''. injection Ha' as <-. injection Hb'' as <-. exact Hab'. }
      assert (Hab : ke ≤ b).
      { destruct πe as [|κe πe'].
        - (* [π_e = ε]: the root cell is read *)
          exact (HA (ex_intro (λ x, ReadAt tu x []) _ (root_read tu))).
        - destruct (decide (kc < ke)) as [Hlt|Hge].
          + (* A, [π_e ≠ ε]: lem:deep-extent item 4 gives the read at [c_u(π_e)] *)
            destruct (lem_deep_extent St tu _ cu τκ eu (κe :: πe') coc_wo Hvt Hct Hπe)
              as (i1 & e1 & Hi1 & He1 & _ & _ & _ & H4).
            rewrite Hkc in Hi1. rewrite Hke in He1. injection Hi1 as <-. injection He1 as <-.
            exact (HA (ex_intro (λ x, ReadAt tu x (κe :: πe')) _ (H4 ltac:(done) Hlt))).
          + (* B: no read; [e_u(π_e) = c_u(π_e)], bounded through swf:nursery-cross *)
            assert (Hkk : kc = ke) by lia. subst ke.
            pose proof (coc_parent_pending κ Lu HU) as HdN.
            destruct (coc_nur _ HdN) as (cd & Hcd & _).
            pose proof (MRes_child M Lu ρ κ cd cu HM Hcd Hcu) as Hproj.
            destruct (vwf_curle _ _ _ _ _ Hvu) as [_ Hlt0].
            destruct (rsf_ty t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
              as (HT & HlN).
            assert (Hkc' : root_at cd ([κ] ++ κe :: πe') = Some kc) by (rewrite root_at_app, Hproj; exact Hkc).
            exact (coc_cross (MkLoc Lu ρ) l cd (CMk i CF) τ [κ] (κe :: πe') (cur_idx cu) (cur_idx iκ) kc b HdN HlN
              eq_refl Hcd Hcl HT Hπ Hπ2 ltac:(unfold root_at; by rewrite Hproj) ltac:(unfold root_at; by rewrite Hiκ)
              Hkc' Hb ltac:(lia)). }
      exists ke, b. split_and!; [done|done|done|].
      (* closing: [F⁺_κ] is a traversal's end over [S⁺] from [i_κ], or [i_κ] itself *)
      intros F [HvF|[_ ->]].
      + destruct (proj1 (lem_vwf_forward _ _ _ _ _ Hwo' HvF) πe Hπe) as (b1 & c1 & Hb1 & Hc1 & Hle1).
        rewrite Hb' in Hb1. injection Hb1 as <-. exists c1. split; [done|lia].
      + exists b. split; [done|lia].
  Qed.

  (** ** lem:ctor-out-consumable, with the path hypothesis

      The core's form: with the path hypothesis [PathOf τ π'] ([coc_path]
      below derives it) and the TeX's freshness hypothesis [R.π[i] ∉ addrs S],
      which is unused: swf:nursery derives it ([chain_walk_append]). *)
  Theorem lem_ctor_out_consumable_of_path i CF π' Lu :
    MRes DD Θ M l (CMk i CF) → MkAddr ρ i ∉ addrs St →
    PathOf DD τ π' → π' ≠ [] → MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
    MkLoc Lu (pos_extend ρ π') ∈ ac_U Ω ∧
    ∃ κ K2 jj τs2 τκ cu eu tu iκ,
      π' = [κ] ∧ κ = MkKey K2 jj ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ ∧
      TypeAt DD τ [κ] τκ ∧ TyAt DD Θ (pos_extend ρ [κ]) τκ ∧ MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cu ∧
      Valid DD St tu ∧ Valid DD (Sp i) tu ∧ vconcl tu = VJ (pos_extend ρ [κ]) cu τκ eu ∧
      EndOf DD Θ St M (MkLoc Lu (pos_extend ρ [κ])) eu ∧ EndOf DD Θ (Sp i) M (MkLoc Lu (pos_extend ρ [κ])) eu ∧
      (∀ e', VWF DD (Sp i) (pos_extend ρ [κ]) cu τκ e' → e' = eu) ∧
      proj (CMk i CF) [κ] = Some iκ ∧ (∃ F, FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F) ∧
      ∀ πe, PathOf DD τκ πe → ∃ a b, root_at eu πe = Some a ∧ root_at iκ πe = Some b ∧ a ≤ b ∧
        ∀ F, FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F → ∃ c, root_at F πe = Some c ∧ a ≤ c.
  Proof. intros Hcl _. exact (ctor_out_consumable_core i CF π' Lu Hcl). Qed.

  (** The path hypothesis is derivable (review 1, F1): a retained member of
      [U'] at [ρ.π'] is a member of [U] ([coc_retained]), swf:claims-walk
      types its position at the root's [Θ], and [ρ]'s own type at the same
      region makes [π'] a path of [τ] ([TypeAt_app_inv]). *)
  Lemma coc_path π' Lu :
    π' ≠ [] → MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' → PathOf DD τ π'.
  Proof.
    intros Hne HU'. pose proof (coc_retained π' Lu Hne HU') as HU.
    destruct (proj1 (proj2 (proj2 (proj2 (proj2 Hswf)))) _ HU) as (c & _ & _ & τu & c' & (τR & HR & Hτu) & _).
    destruct (rsf_ty t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
      as ((τR' & HR' & Hτ) & _).
    simpl in HR, Hτu. unfold pos_extend in HR, Hτu. simpl in HR, Hτu. rewrite HR in HR'. injection HR' as <-.
    destruct (TypeAt_app_inv _ _ _ _ Hτu) as (τ0 & H0 & H1).
    rewrite (TypeAt_functional _ _ _ _ Hτ H0). exact (TypeAt_PathOf _ _ _ H1).
  Qed.

  (** lem:ctor-out-consumable with the TeX's own hypotheses: [π'] non-empty
      and [L_u^{ρ.π'} ∈ U'], with no path hypothesis ([coc_path] derives
      it), and the unused freshness hypothesis. *)
  Theorem lem_ctor_out_consumable i CF π' Lu :
    MRes DD Θ M l (CMk i CF) → MkAddr ρ i ∉ addrs St →
    π' ≠ [] → MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
    MkLoc Lu (pos_extend ρ π') ∈ ac_U Ω ∧
    ∃ κ K2 jj τs2 τκ cu eu tu iκ,
      π' = [κ] ∧ κ = MkKey K2 jj ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ ∧
      TypeAt DD τ [κ] τκ ∧ TyAt DD Θ (pos_extend ρ [κ]) τκ ∧ MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cu ∧
      Valid DD St tu ∧ Valid DD (Sp i) tu ∧ vconcl tu = VJ (pos_extend ρ [κ]) cu τκ eu ∧
      EndOf DD Θ St M (MkLoc Lu (pos_extend ρ [κ])) eu ∧ EndOf DD Θ (Sp i) M (MkLoc Lu (pos_extend ρ [κ])) eu ∧
      (∀ e', VWF DD (Sp i) (pos_extend ρ [κ]) cu τκ e' → e' = eu) ∧
      proj (CMk i CF) [κ] = Some iκ ∧ (∃ F, FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F) ∧
      ∀ πe, PathOf DD τκ πe → ∃ a b, root_at eu πe = Some a ∧ root_at iκ πe = Some b ∧ a ≤ b ∧
        ∀ F, FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F → ∃ c, root_at F πe = Some c ∧ a ≤ c.
  Proof.
    intros Hcl _ Hne HU'. exact (ctor_out_consumable_core i CF π' Lu Hcl (coc_path π' Lu Hne HU') Hne HU').
  Qed.

  (** The same at the destination's resolution, exhibited and unique
      ([chain_walk_dest]). *)
  Theorem ctor_out_consumable_exists π' Lu :
    PathOf DD τ π' → π' ≠ [] → MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      MkLoc Lu (pos_extend ρ π') ∈ ac_U Ω ∧
      ∃ κ K2 jj τs2 τκ cu eu tu iκ,
        π' = [κ] ∧ κ = MkKey K2 jj ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ ∧
        TypeAt DD τ [κ] τκ ∧ TyAt DD Θ (pos_extend ρ [κ]) τκ ∧ MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cu ∧
        Valid DD St tu ∧ Valid DD (Sp i) tu ∧ vconcl tu = VJ (pos_extend ρ [κ]) cu τκ eu ∧
        EndOf DD Θ St M (MkLoc Lu (pos_extend ρ [κ])) eu ∧ EndOf DD Θ (Sp i) M (MkLoc Lu (pos_extend ρ [κ])) eu ∧
        (∀ e', VWF DD (Sp i) (pos_extend ρ [κ]) cu τκ e' → e' = eu) ∧
        proj (CMk i CF) [κ] = Some iκ ∧ (∃ F, FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F) ∧
        ∀ πe, PathOf DD τκ πe → ∃ a b, root_at eu πe = Some a ∧ root_at iκ πe = Some b ∧ a ≤ b ∧
          ∀ F, FPlus DD (Sp i) (pos_extend ρ [κ]) iκ τκ F → ∃ c, root_at F πe = Some c ∧ a ≤ c.
  Proof.
    intros Hπ Hne HU'.
    destruct (chain_walk_dest t Θ Ω Hv St M HM coc_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    exists i, CF. split; [done|]. split; [done|]. exact (ctor_out_consumable_core i CF π' Lu Hcl Hπ Hne HU').
  Qed.
End coc.
