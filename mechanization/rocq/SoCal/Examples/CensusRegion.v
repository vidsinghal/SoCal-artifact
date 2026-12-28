(** * The consumption census under a local region: examples

    [Examples.PendingOut]'s [g : ∀_{L_h^{R_h}}. → Tree@L_h^{R_h}],
    [g () = letregion R₅ : P in letloc L₅^{R₅} = start R₅ in
            let y : Tree@L_h^{R_h} = Leaf L_h^{R_h} in
            let q : P@L₅^{R₅} = MkP L₅^{R₅} in y],
    called as [g [L_o^{R_o}] ()] with the supply [R₅', L₅', y', q']
    (nonempty: a region, an atom and two variables). The caller's
    constraints hold one permitted [start] entry at another atom.
    - [ex_g_local]: [D₃]'s root is the T-LetRegion binding the supply's
      [R₅'], and its child the T-LetLoc-Start of [L₅'^{R₅'}], read at
      [Θ[R₅' ↦ P]], an extension of the call's [Θ] (the structure only:
      [ex_g_census] runs the census over it).
    - [ex_g_census]: [dapp_census] on that [D₃]: [CRootOK] for the caller's
      [C]; [D₃] consumes nothing.
    - [ex_g_reconstruct]: [reconstruct_dapp_census] at the call, the
      output-family exclusion holding for the caller's empty [U]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage Results.SimSubst Results.ArgStage Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.PendingOut.

Notation loutN := (MkLoc Lo (MkPos Ro [κN1])).
Notation lcg := (MkLoc (MkAtom 88) (MkPos Ro [])).

(** ** The caller *)

Definition Cg : CEnv := {[lcg := LStart Ro Tree]}.
Definition Agc : AEnv := {[Ro := Started (fam_const DD Tree Lo)]}.
Definition Ngc : LocSet := {[lout; loutN]}.
Definition Ωgc : AlCtx := MkAlCtx Agc Ngc ∅.

Definition tapp_g : rtree TLabel :=
  RNode (MkTLabel (RApp ts_g [] (body_g R5 L5 vy vq))
    (JExp (MkEJ Θg (MkTyCtx ∅ ∅ Cg) Ωgc main_g (MkLTy Tree lout) (MkAlCtx Agc ∅ (∅ ∪ {[lout]}))))) [].

Lemma form_g : SchemeForm ts_g.
Proof.
  split_and!; [done| |].
  - intros i a Ha. simpl in Ha. done.
  - exists (Lh, Rh). split; reflexivity.
Qed.

Lemma cons_g : ∀ i k qi qk li lk, sch_quant ts_g !! i = Some qi → sch_quant ts_g !! k = Some qk →
  [lout] !! i = Some li → [lout] !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk.
Proof. intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk Hr; simpl in *; simplify_eq; done. Qed.

Lemma valid_tapp_g : TValid DD FDg tapp_g.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply lookup_g.
    + apply form_g.
    + done.
    + done.
    + apply cons_g.
    + done.
    + done.
    + tyat.
    + unfold Ngc. set_solver.
    + by apply notin_fieldlinks_none.
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * by apply notin_fieldlinks_none.
      * intros (l1 & le & Hl1 & Hs). unfold Cg in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
      * intros Lx' Hin. unfold Ngc in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
    + reflexivity.
    + intros x. unfold Ngc. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
      set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
    + done.
  - done.
  - intros i v k Hv. by rewrite lookup_nil in Hv.
Qed.

Lemma ok_g : ∀ fd, fd ∈ FDg → fd_name fd = vg → ∃ Nb ks,
  TValid DD FDg (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θg fd))) ks) ∧
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θg fd))) ks).
Proof. intros fd ->%elem_of_list_singleton _. exists ∅, [t_body R5 L5 vy vq]. split; [apply valid_tfun_g|apply cc_tfun_g]. Qed.

Lemma agree_g : ∀ fd, fd ∈ FDg → SchemeAgree DD Θg (fd_scheme fd).
Proof. intros fd ->%elem_of_list_singleton. split; [|reflexivity]. intros a Ha. simpl in Ha. by apply elem_of_nil in Ha. Qed.

(** ** The exact [D₃] *)

Definition e2g : Expr := dapp_stage2 ts_g [lout] (body_g R5' L5' vy' vq').

Definition D3g : rtree TLabel :=
  rl_tree (par_loc (dapp_sigma ts_g [lout]) Rh Ro)
    (sl_tree Lh Rh Lo Ro [] (subst_fresh_tree sup_g (tc_G (fun_ctx fd_g)) (body_g R5 L5 vy vq) Θg (t_body R5 L5 vy vq))).

Example ex_g_local :
  ∃ A2' U2' j k j', rlabel D3g = MkTLabel (RLetRegion A2' U2') (JExp j) ∧ ej_theta j = Θg ∧
    ej_e j = ELetRegion R5' P (ej_e j') ∧
    rkids D3g = [k] ∧ rlabel k = MkTLabel RStart (JExp j') ∧ ej_theta j' = <[R5' := P]> Θg ∧
    Θg ⊆ <[R5' := P]> Θg ∧
    ∃ e0, ej_e j' = ELetLoc (MkLoc L5' (MkPos R5' [])) (LStart R5' P) e0.
Proof.
  do 5 eexists. split_and!; try reflexivity. all: try reflexivity.
  - apply insert_subseteq. reflexivity.
  - eexists. reflexivity.
Qed.

Lemma fresh_Cg : ∀ n, n ∈ expr_binders e2g → n ∉ cenv_names Cg.
Proof. intros n Hn. unfold Cg. rewrite cenv_names_singleton. revert n Hn. apply Forall_forall. by_decide. Qed.

Example ex_g_census :
  TValid DD FDg tapp_g ∧ CRootOK DD Cg D3g ∧ consumed D3g = ∅ ∧ lout ∉ consumed D3g.
Proof.
  split; [apply valid_tapp_g|].
  destruct (dapp_census DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) sup_g (body_g R5' L5' vy' vq')
    (MkAtom 89) (MkRegion 89) ts_g [] (body_g R5 L5 vy vq) ∅ ∅ Cg Agc Ngc ∅ (MkLTy Tree lout)
    (MkAlCtx Agc ∅ (∅ ∪ {[lout]})) [] fd_g ∅ [t_body R5 L5 vy vq]
    lookup_g form_g eq_refl cons_g picks_g freshen_g valid_tapp_g sb_main_g ok_g agree_g ltac:(by left) eq_refl
    valid_tfun_g cc_tfun_g DD_wf fresh_Cg) as (k & Hk & H).
  injection Hk as <-. destruct H as (Hr & _ & Hout). split_and!; [exact Hr|by_decide|exact Hout].
Qed.

Example ex_g_reconstruct :
  ∃ D5 Ωin Ωout, TValid DD FDg D5 ∧ ClauseComplete D5 ∧
    tconcl D5 = JExp (MkEJ Θg (MkTyCtx ∅ ∅ Cg) Ωin (vsub ∅ e2g) (MkLTy Tree lout) Ωout) ∧ ac_U Ωin = ∅.
Proof.
  pose proof (reconstruct_dapp_census DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) sup_g
    (body_g R5' L5' vy' vq') ∅ (MkAtom 89) (MkRegion 89) ts_g [] (body_g R5 L5 vy vq) ∅ ∅ Cg Agc Ngc ∅
    (MkLTy Tree lout) (MkAlCtx Agc ∅ (∅ ∪ {[lout]})) [] fd_g ∅ [t_body R5 L5 vy vq]
    lookup_g form_g eq_refl cons_g picks_g freshen_g eq_refl valid_tapp_g sb_main_g ok_g agree_g ltac:(by left) eq_refl
    valid_tfun_g cc_tfun_g DD_wf) as H.
  destruct H as (k & A2' & N0' & Ω2' & _ & HU & _ & HV & HC & HT).
  - intros z s Hz. by rewrite lookup_empty in Hz.
  - intros n Hn. split_and!; [apply locset_names_empty|by apply fresh_Cg|apply locset_names_empty].
  - intros πc _ _. set_solver.
  - eexists _, _, _. split_and!; [exact HV|exact HC|exact HT|exact HU].
Qed.
