(** * The call-specific transport under a local region

    [Examples.CensusRegion]'s call [g [L_o^{R_o}] ()], whose body binds a
    local region, at the nonempty supply [R₅', L₅', y', q'], the exact [D₃]
    read off [dapp_state] and carried by [call_transport_state]. The
    caller's pending set is [Examples.CensusRegion]'s extended by
    [L₉^{R_o}], a member at the output's own position on another atom
    (allowed: T-App's sole occupancy constrains only strictly-descendant
    positions).
    - [ex_g_transport]: [Δ_N = {L₉^{R_o}}], kept to the output; the
      transported T-Let node at address [[0; 0]] (under the T-LetRegion and
      the T-LetLoc-Start of [L₅'^{R₅'}]) has its intermediate pending set
      extended by [Δ_N], which the original's, holding the local region's
      [L₅'^{R₅'}], does not contain. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage Results.SimSubst Results.ArgStage Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus Effects Results.Effects Traces Results.Traces
  Results.TransportDefs Results.Transport Results.PendingCensus Results.WritesIn Results.CallTransport
  Results.DAppTransport
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.PendingOut Examples.CensusRegion
  Examples.CallTransportStep.

Notation l9 := (MkLoc (MkAtom 90) (MkPos Ro [])).
Definition Ng9 : LocSet := {[l9]} ∪ Ngc.

Theorem ex_g_transport :
  ∃ F A1 t' B m m',
    rtree_rel (TrLab (Ng9 ∖ F)) D3g t' ∧ TValid DD FDg t' ∧ ClauseComplete t' ∧
    call_aenv (DD := DD) Θg Agc lout = Some A1 ∧ AEnvEq B A1 ∧
    (∃ G e U U', tconcl t' = JExp (MkEJ Θg G (MkAlCtx A1 (Ng9 ∪ F) U) e (MkLTy Tree lout) (MkAlCtx B (Ng9 ∖ F) U'))) ∧
    Ng9 ∖ F = {[l9]} ∧
    (* T-Let's intermediate pending set, changed *)
    lrule <$> label_at D3g [0; 0] = Some (RLet m) ∧ lrule <$> label_at t' [0; 0] = Some (RLet m') ∧
    ac_N m' = ac_N m ∪ {[l9]} ∧ l9 ∉ ac_N m ∧ MkLoc L5' (MkPos R5' []) ∈ ac_N m.
Proof.
  destruct (dapp_state DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) sup_g (body_g R5' L5' vy' vq')
    (MkAtom 89) (MkRegion 89) ts_g [] (body_g R5 L5 vy vq) ∅ ∅ Cg Agc Ngc ∅ (MkLTy Tree lout)
    (MkAlCtx Agc ∅ (∅ ∪ {[lout]})) [] fd_g ∅ [t_body R5 L5 vy vq]
    lookup_g form_g eq_refl cons_g picks_g freshen_g valid_tapp_g sb_main_g ok_g agree_g ltac:(by left) eq_refl
    valid_tfun_g cc_tfun_g) as (k & A2 & N0 & Ω2 & Hk & H).
  cbv zeta in H. destruct H as (HD3v & HD3cc & HD3c & HSO & HAin & HobsIn & HNin & HUin & HobsOut & HNout & HUout).
  injection Hk as <-. set (D3 := rl_tree _ _) in *. assert (HD : D3 = D3g) by reflexivity. clearbody D3. subst D3.
  set (Ωin := sl_alctx _ _ _ _ _ (MkAlCtx A2 N0 ∅)) in *. set (Ωout := sl_alctx _ _ _ _ _ Ω2) in *.
  assert (Hτ : TyAt DD Θg (loc_pos lout) Tree) by tyat.
  assert (Hc : tconcl D3g = JExp (MkEJ Θg (MkTyCtx (ls_lty (dapp_sigma ts_g [lout]) <$> tc_G (fun_ctx fd_g))
    (set_map (ls_loc (dapp_sigma ts_g [lout])) (tc_S (fun_ctx fd_g))) ∅)
    (MkAlCtx (ac_A Ωin) (ac_N Ωin) (ac_U Ωin)) e2g (MkLTy Tree lout) (MkAlCtx (ac_A Ωout) ∅ (ac_U Ωout)))).
  { rewrite HD3c, <-HNout. clearbody Ωin Ωout. destruct Ωin, Ωout. reflexivity. }
  assert (Hbind : ∀ n, n ∈ expr_binders e2g → n ∈ sup_g).
  { intros n Hn. rewrite <-(freshen_binders _ _ _ freshen_g). apply (proj1 (binders_ls (dapp_sigma ts_g [lout]))
      (body_g R5' L5' vy' vq')); [|exact Hn].
    intros a Ha. rewrite (freshen_binders _ _ _ freshen_g) in Ha. apply elem_of_list_In in Ha. simpl in Ha.
    destruct Ha as [Ha|[Ha|[Ha|[Ha|[]]]]]; [discriminate| |discriminate|discriminate]. injection Ha as <-. cbn. by_decide. }
  destruct (call_transport_state DD FDg Θg _ D3g (ac_A Ωin) (ac_A Ωout) (ac_N Ωin) (ac_U Ωin) (ac_U Ωout)
    e2g (MkLTy Tree lout) Agc Ng9 lout Tree _ _ A2 HD3v HD3cc Hc Hτ HobsIn HobsOut HNin HSO HAin)
    as (A1 & t' & B & HA1 & Hv' & Hcc' & Hrel & Hc' & HB).
  - by apply AOfSort_const'.
  - intros R HR. destruct (decide (R = Ro)) as [->|Hne]; [by eexists|]. unfold Agc in HR.
    rewrite lookup_singleton_ne in HR by done. by destruct HR.
  - reflexivity.
  - intros πc Hp Hne Lx HLx. unfold Ng9, Ngc in HLx. set_unfold in HLx.
    destruct HLx as [HLx|[HLx|HLx]]; unfold pos_extend in HLx; simpl in HLx; injection HLx as -> ->;
      [exfalso; by apply Hne|reflexivity|reflexivity].
  - intros l Hl. unfold Ng9, Ngc in Hl. set_unfold in Hl.
    destruct Hl as [->|[->| ->]]; [exists Tree|exists Tree|exists P]; tyat.
  - intros l Hl Hb. apply Hbind in Hb. unfold Ng9, Ngc in Hl. set_unfold in Hl. revert Hb.
    destruct Hl as [->|[->| ->]]; by_decide.
  - intros q l Hq Hb. apply Hbind in Hb. unfold obs_at in Hq.
    apply observe_spec in Hq as (τR & _ & _ & [[_ Hc0]|(f & L & HA & Hf & Hc0)]); [done|]. injection Hc0 as ->.
    unfold Agc in HA. apply lookup_singleton_Some in HA as [_ HA]. injection HA as <-. unfold fam_const in Hf.
    case_decide; [|done]. injection Hf as <-. simpl in Hb. revert Hb. by_decide.
  - intros R Hb. apply Hbind in Hb. apply elem_of_list_In in Hb. simpl in Hb.
    destruct Hb as [Hb|[Hb|[Hb|[Hb|[]]]]];
      [injection Hb as <-; reflexivity|discriminate Hb|discriminate Hb|discriminate Hb].
  - assert (HΔ : Ng9 ∖ ac_N Ωin = {[l9]}).
    { apply set_eq. intros x. rewrite elem_of_difference, HNin. unfold Ng9, Ngc. set_unfold. split.
      - intros [[->|[->| ->]] Hn]; [done| |]; exfalso; apply Hn.
        + exists []. split; [constructor|reflexivity].
        + exists [κN1]. split; [apply PathOf_Tree_N1|reflexivity].
      - intros ->. split; [by left|]. intros (πc & _ & Heq). discriminate. }
    assert (Hm : ∃ m J, label_at D3g [0; 0] = Some (MkTLabel (RLet m) J)) by (do 2 eexists; reflexivity).
    destruct Hm as (m & J & Hm).
    destruct (rtree_rel_label_at _ _ _ _ _ Hrel Hm) as (b & Hb & [Hr _]). destruct Hr as (m' & Hr & [HmN _]).
    assert (HmN0 : ac_N m = {[MkLoc L5' (MkPos R5' [])]}).
    { unfold D3g in Hm. simpl in Hm. injection Hm as <- _. reflexivity. }
    exists (ac_N Ωin), A1, t', B, m, m'. rewrite HΔ in *.
    split_and!; [exact Hrel|exact Hv'|exact Hcc'|exact HA1|exact HB|eexists _, _, _, _; exact Hc'|reflexivity
      |by rewrite Hm|rewrite Hb; simpl; by rewrite Hr|exact HmN
      |rewrite HmN0, elem_of_singleton; intros [=]|rewrite HmN0; by apply elem_of_singleton_2].
Qed.
