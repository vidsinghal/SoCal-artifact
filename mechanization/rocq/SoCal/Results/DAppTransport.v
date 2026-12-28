(** * D-App: the reduct's derivation transported to the caller's state

    lem:preservation-ap's Transport step at a configuration
    ([dapp_transport_cfgwf]): from full [CfgWF] and an actual contextual
    D-App step, the exact reconstructed reduct derivation [D₅] of
    [SoCal.Results.DAppCfg] ([reconstruct_dapp_cfgwf]) is
    carried by [call_transport] ([SoCal.Results.CallTransport]) from its
    synthesized state — σ_out's image of T-FunctionDef's [StartedOnly]
    environment and seed set, read off [dapp_state] — to the caller's
    replacement state: the caller's [A] with the output family written
    ([call_aenv]), pending input [N ∪ F], pending output [N ∖ F], the
    caller's [Γ], [Σ], [C] and input [U], consumable output
    [{L_out} ∪ U]. The transported output is pointwise equal to the
    replacement. Nothing about the census, agreement, avoidance or the
    transported typing is supplied: each is derived.

    The derived hypotheses, at the configuration:
    - the caller's [A] is of its sort and keys regions of [dom Θ]
      ([CfgFormation], adequacy's coverage);
    - pending members stand at typed positions (the nursery clause of
      store well-formedness, [MRes_TyAt]);
    - the reduct's binders are supply names ([freshen_binders],
      [binders_ls], [vsub_binders_calls]); a supply name is fresh for the
      transition, hence ([Grounded], [grounded_transition_fresh]) for the
      caller's [A] and [N], and a supply region is outside [dom Θ]
      ([dapp_binders_fresh_AN]). No location on a supply atom is assumed to
      lie in the output family.

    Not established here: the reduct package and the store and
    configuration invariants after the step. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause Results.InitPrereq Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Results.DAppDisjoint Results.TraceMap Results.TraceChain
  Results.CrealWF Results.Adequacy Results.DAppCensus Results.DAppDisjoint Results.Descent Results.TraceMap
  Results.TraceDom Results.TraceChain Results.DAppCfg Results.TransportDefs Results.Transport Results.PendingCensus
  Results.WritesIn Results.CallTransport Effects Results.Effects Results.StoreWF Alloc Resolve Results.Resolve.

(** The output family's positions: [Desc(ρ_out)] at [ρ_out]'s type. *)
Lemma desc_set_out DD Θ ρ τ q : TyAt DD Θ ρ τ →
  desc_set DD Θ ρ q = true ↔ ∃ πc, PathOf DD τ πc ∧ q = pos_extend ρ πc.
Proof.
  intros (τR & HΘ & Ht). unfold desc_set. rewrite bool_decide_eq_true. split.
  - intros [Hr (τR' & HΘ' & (τ0 & πc & Ht0 & Hp & Hq))]. rewrite HΘ in HΘ'. injection HΘ' as <-.
    rewrite (TypeAt_functional _ _ _ _ Ht0 Ht) in Hp. exists πc. split; [done|].
    destruct q as [Rq πq]. unfold pos_extend. simpl in *. by subst.
  - intros (πc & Hp & ->). split; [done|]. exists τR. split; [done|]. by exists τ, πc.
Qed.

(** The reduct's binders are supply names: fresh for the caller's
    allocation environment and pending set, regions outside [dom Θ]. *)
Theorem dapp_binders_fresh_AN DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e sup e1 :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  FunctionLookup FD fn ts xs e → FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
  ∀ n, n ∈ expr_binders (dapp_stage2 ts locs e1) →
    (sort_of n ≠ 2 → AFresh n (ac_A Ω) ∧ Fresh n (locset_names (ac_N Ω))) ∧ (∀ R, n = NRegion R → Θ !! R = None).
Proof.
  intros (_ & _ & _ & _ & _ & Hgr & _) (fd & Hfd & _ & Hts & _ & _ & _) Hpk Hfr n Hn.
  assert (Hn1 : n ∈ sup).
  { rewrite <-(freshen_binders _ _ _ Hfr). apply (proj1 (binders_ls (dapp_sigma ts locs)) e1); [|exact Hn].
    intros a Ha Hq. rewrite (freshen_binders _ _ _ Hfr) in Ha. simpl in Hq.
    apply elem_of_list_fmap in Hq as (q & -> & Hq).
    apply (qname_not_sup Θ S M E (EApp fn locs vs) FD sup fd ts (NAtom q.1) Hpk Hfd Hts); [|exact Ha].
    exists q. split; [done|by left]. }
  destruct Hpk as [_ Hpk]. rewrite Forall_forall in Hpk. split.
  - intros Hs. destruct (grounded_transition_fresh Θ S M E (EApp fn locs vs) FD G Ω n Hgr (Hpk n Hn1) Hs)
      as (_ & _ & _ & H4 & H5 & _). by split.
  - intros R ->. destruct (Hpk _ Hn1) as [_ HR]. apply not_elem_of_dom. by apply HR.
Qed.

(** ** [call_transport] from [dapp_state]'s description of the synthesized state *)

Theorem call_transport_state DD FD Θ G Ds Ain Aout (F : LocSet) U U' e t A (N : LocSet) lout τ L R A2 :
  TValid DD FD Ds → ClauseComplete Ds →
  tconcl Ds = JExp (MkEJ Θ G (MkAlCtx Ain F U) e t (MkAlCtx Aout ∅ U')) →
  TyAt DD Θ (loc_pos lout) τ →
  (∀ R0 π0 o, Observe DD Θ Ain R0 π0 o ↔
     R0 = pos_region (loc_pos lout) ∧ (∃ πc, PathOf DD τ πc ∧ π0 = pos_path (loc_pos lout) ++ πc) ∧
     o = OLoc (MkLoc (loc_atom lout) (MkPos (pos_region (loc_pos lout)) π0))) →
  (∀ R0 π0 o, Observe DD Θ Aout R0 π0 o ↔
     R0 = pos_region (loc_pos lout) ∧ (∃ πc, PathOf DD τ πc ∧ π0 = pos_path (loc_pos lout) ++ πc) ∧
     o = OLoc (MkLoc (loc_atom lout) (MkPos (pos_region (loc_pos lout)) π0))) →
  (∀ x, x ∈ F ↔ OutFam DD lout τ x) →
  StartedOnly DD Θ R L A2 → Ain = sl_aenv L R (loc_atom lout) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) A2 →
  AOfSort DD Θ A → (∀ R0, is_Some (A !! R0) → is_Some (Θ !! R0)) →
  obs_at DD Θ A (loc_pos lout) = Some (OLoc lout) →
  (∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N → Lx = loc_atom lout) →
  (∀ l, l ∈ N → ∃ τ', TyAt DD Θ (loc_pos l) τ') →
  (∀ l, l ∈ N → NAtom (loc_atom l) ∉ expr_binders e) →
  (∀ q l, obs_at DD Θ A q = Some (OLoc l) → NAtom (loc_atom l) ∉ expr_binders e) →
  (∀ R0, NRegion R0 ∈ expr_binders e → Θ !! R0 = None) →
  ∃ A1 t' B, call_aenv (DD := DD) Θ A lout = Some A1 ∧
    TValid DD FD t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab (N ∖ F)) Ds t' ∧
    tconcl t' = JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ F) U) e t (MkAlCtx B (N ∖ F) U')) ∧ AEnvEq B A1.
Proof.
  intros Hv Hcc Hc Hτ HobsIn HobsOut HNin HSO HAin HsA HAdom Hobs Hoth HNty HbN HbA HbR.
  assert (Hin1 : ∀ q, desc_set DD Θ (loc_pos lout) q = true → obs_at DD Θ Ain q = Some (OLoc (MkLoc (loc_atom lout) q))).
  { intros q Hq. apply (desc_set_out DD Θ _ τ q Hτ) in Hq as (πc & Hp & ->). apply obs_at_spec.
    unfold ObsAt. apply HobsIn. split_and!; [done|by exists πc|done]. }
  assert (Hin0 : ∀ q, desc_set DD Θ (loc_pos lout) q = false → obs_at DD Θ Ain q = None).
  { intros q Hq. destruct (obs_at DD Θ Ain q) as [o|] eqn:Ho; [|done]. exfalso.
    apply obs_at_spec in Ho. unfold ObsAt in Ho. apply HobsIn in Ho as (Hrq & (πc & Hp & Hpp) & _).
    apply not_true_iff_false in Hq. apply Hq. apply (desc_set_out DD Θ _ τ q Hτ). exists πc. split; [done|].
    destruct q as [Rq πq]. unfold pos_extend. simpl in *. by subst. }
  assert (Hout1 : ∀ q, obs_at DD Θ Aout q = obs_at DD Θ Ain q).
  { intros q. apply obs_eq_of_iff. intros o. by rewrite HobsIn, HobsOut. }
  assert (HFam : ∀ x, x ∈ F ↔ loc_atom x = loc_atom lout ∧ desc_set DD Θ (loc_pos lout) (loc_pos x) = true).
  { intros x. rewrite HNin. unfold OutFam. split.
    - intros (πc & Hp & ->). split; [done|]. apply (desc_set_out DD Θ _ τ _ Hτ). by exists πc.
    - intros [Ha Hq]. apply (desc_set_out DD Θ _ τ _ Hτ) in Hq as (πc & Hp & Hq). exists πc. split; [done|].
      destruct x. simpl in *. by subst. }
  assert (HAsdom : ∀ R0, is_Some (Ain !! R0) → is_Some (Θ !! R0)).
  { intros R0 HR0. destruct (decide (R0 = pos_region (loc_pos lout))) as [->|Hne].
    - destruct Hτ as (τR & HτR & _). by eexists.
    - exfalso. rewrite HAin in HR0. unfold sl_aenv in HR0. rewrite lookup_insert_ne in HR0 by done.
      destruct HSO as (τR & _ & HSO). pose proof (HSO R0) as HR0'. apply lookup_delete_is_Some in HR0 as [HnR HR0].
      rewrite lookup_singleton_ne in HR0' by done. destruct (A2 !! R0); [done|by destruct HR0]. }
  destruct (call_transport (DD := DD) (FD := FD) Θ G Ds Ain Aout F U U' e t A N lout τ Hv Hcc Hc Hin1 Hin0 Hout1 HAsdom
    HFam HsA HAdom Hobs Hτ Hoth HNty HbN HbA HbR) as (A1 & t' & B & HA1 & Hv' & Hcc' & Hrel & Hc' & HB & HN1 & HN2).
  exists A1, t', B. split_and!; try done. by rewrite Hc', HN1, HN2.
Qed.

(** ** The theorem *)

Theorem dapp_transport_cfgwf DD FD b Θ S M E fn locs vs τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τr →
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ ts xs e sup e1 θ t G Ω l Ω' ts0 xs0 ef0 ks Ω0 t0 Ωc fd Nb k,
    CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' ∧
    FunctionLookup FD fn ts xs e ∧ FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧
    vec_subst xs vs = Some θ ∧ r' = vsub θ (dapp_stage2 ts locs e1) ∧
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) ∧
    AlCtxEq Ω0 Ω ∧ fd ∈ FD ∧ fd_name fd = fn ∧
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [k]) ∧
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [k]) ∧
    fd_body fd = e ∧ TValid DD FD k ∧ ClauseComplete k ∧
    let lout := lty_loc t0 in let τ := lty_ty (sch_res ts) in
    let R := pos_region (loc_pos (lty_loc (sch_res ts))) in
    let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    let D3 := rl_tree (par_loc (dapp_sigma ts locs) R R') (sl_tree (loc_atom (lty_loc (sch_res ts))) R L' R' π t') in
    let w := MkWk ∅ (tc_S G) (tc_C G) (ac_U Ω0) in
    let D5 := stree θ (tc_G G) (wk_tree w D3) in
    let sp := sl_pos R R' π in
    (* the trace transport of [SoCal.Results.TraceChain], from the declaration body [k] to [D₅] *)
    (∀ tr, IsTrace DD k tr → ∃ tr5, IsTrace DD D5 tr5 ∧ TraceMap sp tr tr5) ∧
    (∀ tr5, IsTrace DD D5 tr5 → ∃ tr, IsTrace DD k tr ∧ TraceMap sp tr tr5) ∧
    (∀ q', (W DD D5 q' ↔ ∃ q, sp q = q' ∧ W DD k q) ∧ (W_all DD D5 q' ↔ ∃ q, sp q = q' ∧ W_all DD k q) ∧
           (FirstRead DD D5 q' ↔ ∃ q, sp q = q' ∧ FirstRead DD k q) ∧
           (MustAgree DD D5 q' ↔ ∃ q, sp q = q' ∧ MustAgree DD k q)) ∧
    ∃ (F : LocSet) As As' A1 t5 B,
      (* the exact reconstructed tree and its synthesized state *)
      TValid DD FD D5 ∧ ClauseComplete D5 ∧
      tconcl D5 = JExp (MkEJ Θ G (MkAlCtx As F (ac_U Ω0)) r' (MkLTy τ lout) (MkAlCtx As' ∅ ({[lout]} ∪ ac_U Ω0))) ∧
      (∀ x, x ∈ F ↔ OutFam DD lout τ x) ∧
      (∀ q, desc_set DD Θ (loc_pos lout) q = true → obs_at DD Θ As q = Some (OLoc (MkLoc L' q))) ∧
      (∀ q, desc_set DD Θ (loc_pos lout) q = false → obs_at DD Θ As q = None) ∧
      (* the replacement state *)
      call_aenv (DD := DD) Θ (ac_A Ω0) lout = Some A1 ∧
      (* the transported derivation *)
      TValid DD FD t5 ∧ ClauseComplete t5 ∧ rtree_rel (TrLab (ac_N Ω0 ∖ F)) D5 t5 ∧
      tconcl t5 = JExp (MkEJ Θ G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) r' (MkLTy τ lout)
        (MkAlCtx B (ac_N Ω0 ∖ F) ({[lout]} ∪ ac_U Ω0))) ∧
      AEnvEq B A1.
Proof.
  intros Hcfg Hst.
  destruct (reconstruct_dapp_cfgwf DD FD b Θ S M E fn locs vs τr Θ' S' M' r' Hcfg Hst)
    as (-> & -> & -> & ts & xs & e & sup & e1 & θ & t & G & Ω & l & Ω' & Hw & Hfl & Hpk & Hfr & Hθ & -> & H).
  destruct H as (ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & fd & Nb & kf & k & A2 & N0 & Ω2 & Hs & HΩ0 & Hfd & Hname &
    Hvf & Hccf & -> & Hbody & Hvk & Hcck & _ & H).
  cbv zeta in H. destruct H as (_ & _ & HD5v & HD5cc & HD5c & HTr1 & HTr2 & HTrW).
  destruct (dapp_step_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hst)
    as (_ & _ & _ & ts' & xs' & e' & sup' & e1' & θ' & Hfl' & HSF & Hvl & Hxl & Hll & Hcons & Hpk' & Hfr' & Hθ' & Hr').
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl Hfl') as (<- & <- & <-).
  split_and!; [done..|]. exists ts, xs, e, sup, e1, θ, t, G, Ω, l, Ω', ts0, xs0, ef0, ks, Ω0, t0, Ωc, fd, Nb, k.
  split_and!; try done. cbv zeta.
  split; [exact HTr1|]. split; [exact HTr2|]. split; [exact HTrW|].
  (* the configuration's facts *)
  pose proof Hw as (HG0 & Hv & _ & _ & Hsb & Hgr & (_ & Hwf & Hswf & Hadq) & _ & (HMk & _ & HsA & _)).
  pose proof (cfg_fun_world _ _ _ _ _ _ _ _ fn Hcfg) as Hok.
  pose proof (cfg_scheme_agree _ _ _ _ _ _ _ _ _ _ _ _ _ Hw) as Hagr.
  assert (Happ := TValid_subtree (DD := DD) (FD := FD) _ _ _ Hv Hs).
  destruct G as [Γc Σc Cc], Ω0 as [Ac Nc Uc], Ωc as [Ac' Nc' Uc'].
  (* the synthesized state, [dapp_state], at the same declaration body *)
  destruct (dapp_state DD FD Θ S M E fn locs vs ts xs e sup e1 (b_atom b) (b_reg b) ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t0 (MkAlCtx Ac' Nc' Uc')
    ks fd Nb [k] Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hagr Hfd Hname Hvf Hccf) as (k' & A2' & N0' & Ω2' & Hkk & H).
  injection Hkk as <-. cbv zeta in H.
  destruct H as (HD3v & HD3cc & HD3c & HSO & HAin & HobsIn & HNin & HUin & HobsOut & HNout & HUout).
  set (lout := lty_loc t0) in *. set (τ := lty_ty (sch_res ts)) in *.
  set (D3 := rl_tree _ _) in *.
  cbn [tc_G tc_S tc_C ac_U] in HD5c, HD5v, HD5cc |- *.
  (* the reduct tree's conclusion, computed from [D₃]'s *)
  pose proof HD5c as HE. rewrite tconcl_stree, tconcl_wk, HD3c in HE. simpl in HE.
  injection HE as _ _ HAi HNi HAo HNo HUo.
  set (Ωin := sl_alctx _ _ _ _ _ (MkAlCtx A2' N0' ∅)) in *. set (Ωout := sl_alctx _ _ _ _ _ Ω2') in *.
  (* the call node *)
  pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hr & _).
  unfold Rule_App in Hr. simpl in Hr.
  destruct Hr as (Hfl0 & _ & _ & _ & _ & Hty & _ & Hτ & HlN & _ & Hobs & Hoth & _).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl0 Hfl) as (-> & -> & ->).
  rewrite Hty in Hτ, Hoth. fold τ in Hτ, Hoth.
  destruct HΩ0 as (HAc & HNc & HUc). simpl in HAc, HNc, HUc.
  (* the synthesized state's observations, as [call_transport] reads them *)
  assert (Hin1 : ∀ q, desc_set DD Θ (loc_pos lout) q = true → obs_at DD Θ (ac_A Ωin) q = Some (OLoc (MkLoc (loc_atom lout) q))).
  { intros q Hq. apply (desc_set_out DD Θ _ τ q Hτ) in Hq as (πc & Hp & ->). apply obs_at_spec.
    unfold ObsAt. apply HobsIn. split_and!; [done|by exists πc|done]. }
  assert (Hin0 : ∀ q, desc_set DD Θ (loc_pos lout) q = false → obs_at DD Θ (ac_A Ωin) q = None).
  { intros q Hq. destruct (obs_at DD Θ (ac_A Ωin) q) as [o|] eqn:Ho; [|done]. exfalso.
    apply obs_at_spec in Ho. unfold ObsAt in Ho. apply HobsIn in Ho as (Hrq & (πc & Hp & Hpp) & _).
    apply not_true_iff_false in Hq. apply Hq. apply (desc_set_out DD Θ _ τ q Hτ). exists πc. split; [done|].
    destruct q as [Rq πq]. unfold pos_extend. simpl in *. by subst. }
  assert (Hout1 : ∀ q, obs_at DD Θ (ac_A Ωout) q = obs_at DD Θ (ac_A Ωin) q).
  { intros q. apply obs_eq_of_iff. intros o. rewrite HobsIn, HobsOut. done. }
  assert (HFam : ∀ x, x ∈ ac_N Ωin ↔ loc_atom x = loc_atom lout ∧ desc_set DD Θ (loc_pos lout) (loc_pos x) = true).
  { intros x. rewrite HNin. unfold OutFam. split.
    - intros (πc & Hp & ->). split; [done|]. apply (desc_set_out DD Θ _ τ _ Hτ). by exists πc.
    - intros [Ha Hq]. apply (desc_set_out DD Θ _ τ _ Hτ) in Hq as (πc & Hp & Hq). exists πc. split; [done|].
      destruct x. simpl in *. by subst. }
  assert (HAsdom : ∀ R0, is_Some (ac_A Ωin !! R0) → is_Some (Θ !! R0)).
  { intros R0 HR0. destruct (decide (R0 = pos_region (loc_pos lout))) as [->|Hne].
    - destruct Hτ as (τR & HτR & _). by eexists.
    - exfalso. rewrite HAin in HR0. unfold sl_aenv in HR0. rewrite lookup_insert_ne in HR0 by done.
      destruct HSO as (τR & _ & HSO). pose proof (HSO R0) as HR0'. apply lookup_delete_is_Some in HR0 as [HnR HR0].
      rewrite lookup_singleton_ne in HR0' by done. destruct (A2' !! R0); [done|by destruct HR0]. }
  (* the caller *)
  assert (HsAc : AOfSort DD Θ Ac) by (apply (AOfSort_eq Θ (ac_A Ω)); [by symmetry|done]).
  assert (HAdom : ∀ R0, is_Some (Ac !! R0) → is_Some (Θ !! R0)).
  { intros R0 [s Hs0]. destruct Hadq as [Hcov _]. apply Hcov. simpl. left. right. right. right. left.
    pose proof (HAc R0) as HAR0. rewrite Hs0 in HAR0. destruct (ac_A Ω !! R0) as [s'|] eqn:ER; [|done].
    exists R0, s'. split; [done|by left]. }
  assert (HNty : ∀ l0, l0 ∈ Nc → ∃ τ', TyAt DD Θ (loc_pos l0) τ').
  { intros l0 Hl0. rewrite HNc in Hl0. destruct Hswf as (_ & _ & _ & Hnur & _). destruct (Hnur l0 Hl0) as (c & Hc & _).
    destruct (MRes_TyAt (DD := DD) (Θ := Θ) M l0 c HMk Hc) as (τ' & Hτ' & _). by exists τ'. }
  pose proof (dapp_binders_fresh_AN DD FD b Θ S M E fn locs vs τr t _ Ω l Ω' ts xs e sup e1 Hw Hfl Hpk Hfr) as Hbf.
  assert (Hbinders : expr_binders (vsub θ (dapp_stage2 ts locs e1)) = expr_binders (dapp_stage2 ts locs e1))
    by (exact (proj1 (proj1 vsub_binders_calls _ θ))).
  (* the transport *)
  destruct (call_transport (DD := DD) (FD := FD) Θ (MkTyCtx Γc Σc Cc) (stree θ Γc (wk_tree (MkWk ∅ Σc Cc Uc) D3))
    (ac_A Ωin) (ac_A Ωout) (ac_N Ωin) (∅ ∪ Uc) ({[lout]} ∪ Uc) (vsub θ (dapp_stage2 ts locs e1))
    (MkLTy τ lout) Ac Nc lout τ HD5v HD5cc) as (A1 & t5 & B & HA1 & Hv5 & Hcc5 & Hrel5 & Hc5 & HB & HN1 & HN2).
  - rewrite HD5c. unfold wk_al, sl_alctx. simpl. rewrite <-HAi, <-HNi, <-HAo, <-HNo, <-HUo.
    unfold Ωin, Ωout, sl_alctx in HUin, HNout, HUout. simpl in HUin, HNout, HUout. by rewrite HUin, HNout, HUout.
  - exact Hin1.
  - exact Hin0.
  - exact Hout1.
  - exact HAsdom.
  - exact HFam.
  - exact HsAc.
  - exact HAdom.
  - by apply obs_at_spec.
  - exact Hτ.
  - intros πc Hp Hne Lx HLx. by apply (proj2 (proj2 (Hoth πc Hp Hne)) Lx).
  - exact HNty.
  - intros l0 Hl0 Hb. rewrite Hbinders in Hb. destruct (Hbf _ Hb) as [Hf _]. destruct (Hf ltac:(done)) as [_ HfN].
    apply HfN. apply elem_of_locset_names. exists l0. split; [by rewrite <-HNc|by left].
  - intros q l0 Hq Hb. rewrite Hbinders in Hb. destruct (Hbf _ Hb) as [Hf _]. destruct (Hf ltac:(done)) as [HfA _].
    apply (proj2 (AFresh_Proper _ _ eq_refl _ _ HAc) HfA). unfold obs_at in Hq. apply observe_spec in Hq as (τR & _ & _ & [[_ Hc0]|(f & L & HA0 & Hf0 & Hc0)]);
      [done|]. injection Hc0 as ->. exists (pos_region q), (Started f). split; [done|]. right. by exists (pos_path q), L.
  - intros R0 Hb. rewrite Hbinders in Hb. by apply (proj2 (Hbf _ Hb)).
  - exists (ac_N Ωin), (ac_A Ωin), (ac_A Ωout), A1, t5, B. split_and!; try done.
    + rewrite HD5c. unfold wk_al, sl_alctx. simpl. rewrite <-HAi, <-HNi, <-HAo, <-HNo, <-HUo.
      unfold Ωin, Ωout, sl_alctx in HUin, HNout, HUout. simpl in HUin, HNout, HUout.
      by rewrite HUin, HNout, HUout, union_empty_l_L.
    + by rewrite Hc5, HN1, HN2, union_empty_l_L.
Qed.
