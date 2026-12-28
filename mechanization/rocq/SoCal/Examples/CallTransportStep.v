(** * The call-specific transport at richer calls

    The exact [D₃] of an actual call, read off [dapp_state] (the
    declaration's T-FunctionDef body, freshened at the step's supply, under
    σ_out and σ_par), carried by [call_transport_state].

    - [ex_h_prefix]: [Examples.CallDisjoint]'s call [h […] (…)], output
      [L_o^{R_o.(MkBox,1)}], at its actual caller (allocation [{R_o ↦ L_o}],
      pending [{L_o^{R_o}, L_o^{R_o.(MkBox,1)}, L_o^{R_o.(MkBox,1).(Node,1)}}]):
      [Δ_N = {L_o^{R_o}}], nonempty, survives to the output. The transport's
      caller is [Ahp]: [L1b] at [R_o.ε] and at [R_o.(MkBox,1).(Node,1)], [L_o]
      elsewhere. The replacement overrides the output subtree ([L1b] at
      [R_o.(MkBox,1).(Node,1)] becomes [L_o]) and keeps [L1b] at [R_o.ε] and
      [L_o] at [R_o.(MkBox,2)], entries of the same region outside it: neither
      the caller unchanged nor a replacement of the whole region.
    - the local-region call, [Examples.CensusRegion]'s [g], is in
      [Examples.CallTransportLocal] (the two examples' notations clash).
    - [ex_strict_below] (predicate only): a pending member strictly beneath
      an output-family member, on another atom, breaks T-App's sole
      occupancy and the census's invariant ([ei_nb]); one at the same
      position does neither. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage Results.SimSubst Results.ArgStage Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus Flow Results.Flow Results.Nursery Results.ClaimFlow
  Results.CEnv Results.CallDisjoint Results.DAppDisjoint Effects Results.Effects Traces Results.Traces Results.TraceMap
  Results.TransportDefs Results.Transport Results.PendingCensus Results.WritesIn Results.CallTransport
  Results.DAppTransport
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.ResultRoot Examples.CallDisjoint.

Lemma alctx_eta Ω : Ω = MkAlCtx (ac_A Ω) (ac_N Ω) (ac_U Ω).
Proof. by destruct Ω. Qed.

Lemma AOfSort_const' DD Θ R τ L : Θ !! R = Some τ → AOfSort DD Θ {[R := Started (fam_const DD τ L)]}.
Proof.
  intros HΘ R' f Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-. exists τ. split; [done|].
  intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
Qed.

(** ** [h] at the nonempty prefix [R_o.(MkBox,1)] *)

(** A caller family at [R_o] with another atom, [L1b], at [R_o.ε] (outside the
    output subtree) and at [R_o.(MkBox,1).(Node,1)] (inside it), [L_o]
    elsewhere: the call's output [L_o^{R_o.(MkBox,1)}] is observed. *)
Definition Ahp : AEnv := {[Ro := Started (fam_point (fam_point (fam_const DD Box Lo) [] L1b) [κB1; κN1] L1b)]}.

Lemma AOfSort_Ahp : AOfSort DD Θh Ahp.
Proof.
  intros R' f Hf. unfold Ahp in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-. exists Box. split; [reflexivity|].
  intros π. unfold fam_point, fam_const. repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|apply paths_Box; tauto|by destruct H'].
Qed.

Theorem ex_h_prefix :
  ∃ D3 F A1 t' B,
    TValid DD FDh D3 ∧ ClauseComplete D3 ∧ (∀ x, x ∈ F ↔ OutFam DD lout Tree x) ∧
    call_aenv (DD := DD) Θh Ahp lout = Some A1 ∧
    TValid DD FDh t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab (NB ∖ F)) D3 t' ∧
    (∃ G e Ain Aout U U', tconcl D3 = JExp (MkEJ Θh G (MkAlCtx Ain F U) e (MkLTy Tree lout) (MkAlCtx Aout ∅ U'))) ∧
    (∃ G e U U', tconcl t' = JExp (MkEJ Θh G (MkAlCtx A1 (NB ∪ F) U) e (MkLTy Tree lout) (MkAlCtx B (NB ∖ F) U'))) ∧
    AEnvEq B A1 ∧
    (* [Δ_N] nonempty, kept to the output *)
    lo0 ∈ NB ∖ F ∧
    (* the output subtree overridden ([L1b] there replaced by [L_o]) *)
    obs_at DD Θh Ahp (loc_pos loutN) = Some (OLoc (MkLoc L1b (loc_pos loutN))) ∧
    obs_at DD Θh A1 (loc_pos loutN) = Some (OLoc loutN) ∧
    (* the rest of the region kept: another atom at [R_o.ε], [L_o] at [R_o.(MkBox,2)] *)
    obs_at DD Θh A1 (MkPos Ro []) = Some (OLoc l1b) ∧
    obs_at DD Θh A1 (MkPos Ro [κB2]) = obs_at DD Θh Ahp (MkPos Ro [κB2]).
Proof.
  destruct (dapp_state DD FDh Θh [] ∅ E_B vh [lp; lout] [VLoc lp] ts_h [vx] e1 sup_h e1' (MkAtom 120) (MkRegion 120)
    ts_h [vx] e1 ∅ ΣB ∅ AB NB UB (MkLTy Tree lout) Ωm
    [leaf RConcLoc (MkEJ Θh (MkTyCtx ∅ ΣB ∅) ΩB (EVal (VLoc lp)) (MkLTy P lp) ΩB)] fd_h ∅ [h1]
    lookup_h form_h eq_refl cons_B picks_B freshen_h valid_tapp_B sb_main_B ok_h agree_h ltac:(by left) eq_refl
    valid_tfun_h cc_tfun_h) as (k & A2 & N0 & Ω2 & _ & H).
  cbv zeta in H. destruct H as (HD3v & HD3cc & HD3c & HSO & HAin & HobsIn & HNin & HUin & HobsOut & HNout & HUout).
  set (D3 := rl_tree _ _) in *.
  set (Ωin := sl_alctx _ _ _ _ _ (MkAlCtx A2 N0 ∅)) in *. set (Ωout := sl_alctx _ _ _ _ _ Ω2) in *.
  assert (Hτ : TyAt DD Θh (loc_pos lout) Tree) by tyat.
  assert (Hc : tconcl D3 = JExp (MkEJ Θh (MkTyCtx (ls_lty (dapp_sigma ts_h [lp; lout]) <$> tc_G (fun_ctx fd_h))
    (set_map (ls_loc (dapp_sigma ts_h [lp; lout])) (tc_S (fun_ctx fd_h))) ∅)
    (MkAlCtx (ac_A Ωin) (ac_N Ωin) (ac_U Ωin)) (dapp_stage2 ts_h [lp; lout] e1') (MkLTy Tree lout)
    (MkAlCtx (ac_A Ωout) ∅ (ac_U Ωout)))).
  { rewrite HD3c, <-HNout. clearbody Ωin Ωout. destruct Ωin, Ωout. reflexivity. }
  assert (Hbind : ∀ n, n ∈ expr_binders (dapp_stage2 ts_h [lp; lout] e1') → n ∈ sup_h).
  { intros n Hn. rewrite <-(freshen_binders _ _ _ freshen_h). apply (proj1 (binders_ls (dapp_sigma ts_h [lp; lout])) e1');
      [|exact Hn]. intros a Ha. rewrite (freshen_binders _ _ _ freshen_h) in Ha. apply elem_of_list_In in Ha. simpl in Ha.
      repeat destruct Ha as [Ha|Ha]; try done; injection Ha as <-; by_decide. }
  destruct (call_transport_state DD FDh Θh _ D3 (ac_A Ωin) (ac_A Ωout) (ac_N Ωin) (ac_U Ωin) (ac_U Ωout)
    (dapp_stage2 ts_h [lp; lout] e1') (MkLTy Tree lout) Ahp NB lout Tree _ _ A2 HD3v HD3cc Hc Hτ HobsIn HobsOut HNin HSO HAin)
    as (A1 & t' & B & HA1 & Hv' & Hcc' & Hrel & Hc' & HB).
  - exact AOfSort_Ahp.
  - intros R HR. destruct (decide (R = Ro)) as [->|Hne]; [by eexists|]. unfold Ahp in HR.
    rewrite lookup_singleton_ne in HR by done. by destruct HR.
  - reflexivity.
  - intros πc Hp Hne Lx HLx. apply paths_Tree in Hp as [->| ->]; [done|]. unfold NB in HLx. set_unfold in HLx.
    by repeat destruct HLx as [HLx|HLx]; simplify_eq.
  - intros l Hl. unfold NB in Hl. set_unfold in Hl.
    repeat destruct Hl as [Hl|Hl]; subst; [exists Box|exists Tree|exists P]; tyat.
  - intros l Hl Hb. apply Hbind in Hb. unfold NB in Hl. set_unfold in Hl. revert Hb.
    repeat destruct Hl as [Hl|Hl]; subst; by_decide.
  - intros q l Hq Hb. apply Hbind in Hb. unfold obs_at in Hq.
    apply observe_spec in Hq as (τR & _ & _ & [[_ Hc0]|(f & L & HA & Hf & Hc0)]); [done|]. injection Hc0 as ->.
    unfold Ahp in HA. apply lookup_singleton_Some in HA as [_ HA]. injection HA as <-.
    unfold fam_point, fam_const in Hf. simpl in Hb. revert Hb.
    repeat case_decide; try discriminate; injection Hf as <-; by_decide.
  - intros R Hb. apply Hbind in Hb. revert Hb. by_decide.
  - exists D3, (ac_N Ωin), A1, t', B. split_and!; try done.
    + eexists _, _, _, _, _, _. exact Hc.
    + eexists _, _, _, _. exact Hc'.
    + apply elem_of_difference. split; [unfold NB; set_solver|]. rewrite HNin. intros (πc & Hp & Heq).
      unfold pos_extend in Heq. simpl in Heq. simplify_eq.
    + rewrite (call_aenv_in Θh Ahp lout A1 _ HA1); [done|]. apply (desc_set_out DD Θh _ Tree _ Hτ).
      exists [κN1]. split; [apply PathOf_Tree_N1|reflexivity].
    + rewrite (call_aenv_out Θh Ahp lout A1 _ HA1).
      { rewrite (obs_at_started DD Θh Ahp Ro [] Box (fam_point (fam_point (fam_const DD Box Lo) [] L1b) [κB1; κN1] L1b)); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. } apply not_true_iff_false. intros Hq.
      apply (desc_set_out DD Θh _ Tree _ Hτ) in Hq as (πc & _ & Heq). unfold pos_extend in Heq. simpl in Heq. simplify_eq.
    + apply (call_aenv_out Θh Ahp lout A1 _ HA1). apply not_true_iff_false. intros Hq.
      apply (desc_set_out DD Θh _ Tree _ Hτ) in Hq as (πc & _ & Heq). unfold pos_extend in Heq. simpl in Heq. simplify_eq.
Qed.

(** ** A pending member strictly beneath the output family (predicate only) *)

Theorem ex_strict_below :
  let below := MkLoc (MkAtom 130) (MkPos Ro [κB1; κN1]) in
  let same := MkLoc (MkAtom 130) (MkPos Ro [κB1]) in
  (* strictly beneath the output, on another atom: T-App's sole occupancy fails *)
  ¬ (∀ πc, PathOf DD Tree πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ ({[below]} : LocSet) → Lx = Lo) ∧
  (* and the census's invariant fails, whatever the allocation environment *)
  (∀ A, ¬ ExtInv DD (λ x, x = below) Θh A {[lout; loutN]}) ∧
  (* at the output's own position: neither *)
  (∀ πc, PathOf DD Tree πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ ({[same]} : LocSet) → Lx = Lo) ∧
  ¬ StrictBelow (loc_pos same) (loc_pos lout) ∧ ¬ StrictBelow (loc_pos same) (loc_pos loutN).
Proof.
  intros below same. split_and!.
  - intros H. specialize (H [κN1] PathOf_Tree_N1 ltac:(done) (MkAtom 130) ltac:(set_solver)). discriminate.
  - intros A HI. apply (ei_nb _ _ _ _ _ HI lout below ltac:(set_solver) eq_refl). split; [done|]. exists [κN1].
    split; [done|reflexivity].
  - intros πc Hp Hne Lx HLx. apply elem_of_singleton in HLx. unfold pos_extend in HLx. simpl in HLx.
    simplify_eq/=.
  - intros [_ (π & Hne & Hp)]. simpl in Hp. destruct π; simplify_eq/=; done.
  - intros [_ (π & Hne & Hp)]. simpl in Hp. simplify_eq/=.
Qed.
