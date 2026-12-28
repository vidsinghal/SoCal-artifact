(** * D₂ and D₃ at a D-App step: a local-region body

    [Examples.PendingOut]'s [g () = letregion R₅ : P in letloc L₅^{R₅} =
    start R₅ in … in y], called as [g [L_o^{R_o}] ()].
    - [valid_tapp_g]: the call's T-App node in a caller with
      [N = {L_o^{R_o}, L_o^{R_o.(Node,1)}}].
    - [step_g]: the D-App step, with the supply [R₅', L₅', y', q']
      (nonempty).
    - [ex_call_stage_local]: [call_stage_dapp] at that step's premises,
      that node and
      the declaration's own T-FunctionDef derivation [tfun_g]: the
      freshened tree is [subst_fresh_tree] of [g]'s body child, [D₂] is
      lem:subst-loc's tree for it, [D₃] derives D-App's
      location-substitution stage. The freshened body starts [R₅'], its own
      binder; the formal result region [R_h] is not started in it, as
      [start_sub_bound] says. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.PendingOut.

Notation loutN := (MkLoc Lo (MkPos Ro [κN1])).

Definition Ac_g : AEnv := {[Ro := Started (fam_const DD Tree Lo)]}.
Definition Nc_g : LocSet := {[lout; loutN]}.

Definition tapp_g : rtree TLabel :=
  leaf (RApp ts_g [] (body_g R5 L5 vy vq))
    (MkEJ Θg (MkTyCtx ∅ ∅ ∅) (MkAlCtx Ac_g Nc_g ∅) main_g (MkLTy Tree lout) (MkAlCtx Ac_g ∅ (∅ ∪ {[lout]}))).

Lemma valid_tapp_g : TValid DD FDg tapp_g.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply lookup_g.
  - split_and!; [done|intros i a Ha; done|]. exists (Lh, Rh). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - unfold Nc_g. set_solver.
  - by apply notin_fieldlinks_none.
  - obs.
  - intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
    + by apply notin_fieldlinks_none.
    + intros (l1 & le & Hl1 & _). done.
    + intros Lx Hin. unfold Nc_g in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
  - reflexivity.
  - intros x. unfold Nc_g. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
    set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
  - done.
Qed.

Lemma form_g : SchemeForm ts_g.
Proof. split_and!; [done|intros i a Ha; done|]. exists (Lh, Rh). split; done. Qed.

Lemma cons_g : ∀ i k qi qk li lk, sch_quant ts_g !! i = Some qi → sch_quant ts_g !! k = Some qk →
  [lout] !! i = Some li → [lout] !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk.
Proof. intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done. Qed.

(** The D-App step, from the premises the stage below reads. *)
Lemma step_g : BasicStep DD FDg Θg [] ∅ CHole main_g Θg [] ∅
  (vsub ∅ (dapp_stage2 ts_g [lout] (body_g R5' L5' vy' vq'))).
Proof.
  apply (D_App DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) [(Lh, Rh)] [] (MkLTy Tree lh) sup_g).
  - apply lookup_g.
  - reflexivity.
  - apply form_g.
  - done.
  - done.
  - done.
  - apply cons_g.
  - apply dapp_sigma_wf; [done|by_decide|apply cons_g].
  - apply picks_g.
  - apply freshen_g.
  - reflexivity.
  - by_decide.
Qed.

Lemma ok_g : ∀ fd, fd ∈ FDg → fd_name fd = vg → ∃ Nb ks,
  TValid DD FDg (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θg fd))) ks) ∧
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θg fd))) ks).
Proof.
  intros fd ->%elem_of_list_singleton _. exists ∅, [t_body R5 L5 vy vq]. split; [apply valid_tfun_g|apply cc_tfun_g].
Qed.

Lemma agree_g : ∀ fd, fd ∈ FDg → SchemeAgree DD Θg (fd_scheme fd).
Proof. intros fd ->%elem_of_list_singleton. split; [intros a Ha; by apply elem_of_nil in Ha|reflexivity]. Qed.

(** [t'] is built from [g]'s own body child by the step's supply; [D₂]
    from [t']; [D₃] from [D₂], deriving the step's second stage, whose
    argument substitution (by [∅]: no arguments) is the reduct. *)
Example ex_call_stage_local :
  TValid DD FDg tapp_g ∧
  BasicStep DD FDg Θg [] ∅ CHole main_g Θg [] ∅ (vsub ∅ (dapp_stage2 ts_g [lout] (body_g R5' L5' vy' vq'))) ∧
  let t' := subst_fresh_tree sup_g (tc_G (fun_ctx fd_g)) (body_g R5 L5 vy vq) Θg (t_body R5 L5 vy vq) in
  let D2 := sl_tree Lh Rh Lo Ro [] t' in
  let D3 := rl_tree (par_loc (dapp_sigma ts_g [lout]) Rh Ro) D2 in
  TValid DD FDg t' ∧ ClauseComplete t' ∧ AllNodes (AfterOK Rh) t' ∧
  TValid DD FDg D2 ∧ ClauseComplete D2 ∧ TValid DD FDg D3 ∧ ClauseComplete D3 ∧
  (∃ j, tconcl D3 = JExp j ∧ ej_e j = dapp_stage2 ts_g [lout] (body_g R5' L5' vy' vq') ∧
        ej_t j = MkLTy Tree lout) ∧
  start_regions (body_g R5' L5' vy' vq') = [R5'] ∧ NRegion R5' ∈ expr_binders (body_g R5' L5' vy' vq') ∧
  Rh ∉ start_regions (body_g R5' L5' vy' vq').
Proof.
  split; [apply valid_tapp_g|]. split; [apply step_g|]. cbv zeta.
  destruct (call_stage_dapp DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) sup_g
    (body_g R5' L5' vy' vq') (MkAtom 89) (MkRegion 89) ts_g [] (body_g R5 L5 vy vq) ∅ ∅ ∅ Ac_g Nc_g ∅
    (MkLTy Tree lout) (MkAlCtx Ac_g ∅ (∅ ∪ {[lout]})) [] fd_g ∅ [t_body R5 L5 vy vq]
    lookup_g form_g eq_refl cons_g picks_g freshen_g valid_tapp_g sb_main_g ok_g agree_g ltac:(by left) eq_refl
    valid_tfun_g cc_tfun_g)
    as (_ & _ & _ & k & A2 & N0' & Ω2 & _ & Hk & _ & _ & _ & H).
  injection Hk as <-. cbv zeta in H.
  destruct H as (Hv' & Hcc' & _ & _ & _ & _ & _ & _ & H5 & HD2v & HD2cc & _ & HD3v & HD3cc & HD3c).
  change (loc_atom (lty_loc (sch_res ts_g))) with Lh in HD2v, HD2cc, HD3v, HD3cc, HD3c.
  change (pos_region (loc_pos (lty_loc (sch_res ts_g)))) with Rh in H5, HD2v, HD2cc, HD3v, HD3cc, HD3c.
  change (loc_atom lout) with Lo in HD2v, HD2cc, HD3v, HD3cc, HD3c.
  change (pos_region (loc_pos lout)) with Ro in HD2v, HD2cc, HD3v, HD3cc, HD3c.
  change (pos_path (loc_pos lout)) with (@nil Key) in HD2v, HD2cc, HD3v, HD3cc, HD3c.
  split; [exact Hv'|]. split; [exact Hcc'|]. split; [exact H5|]. split; [exact HD2v|]. split; [exact HD2cc|].
  split; [exact HD3v|]. split; [exact HD3cc|].
  split; [eexists; split; [exact HD3c|split; reflexivity]|].
  split; [reflexivity|]. split; [by_decide|by_decide].
Qed.
