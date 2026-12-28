(** * D-App reconstruction at a full configuration: an example

    [Examples.TypingMore]'s program [prog_f]: [f : ∀_{L_f^{R_f}}. → Tree@L_f^{R_f}],
    [f () = Leaf L_f^{R_f}], main [f [L_b^{R_b}] ()]. Its initial configuration
    is [CfgWF] ([Examples.StoreWF.ex_cfgwf_f], from lem:initial-cfgwf): the
    full predicate, with ⊢data and function typing at [Θ_f], not a witness
    handed over with its function trees.
    - [step_f]: the actual D-App step at the empty context, with the empty
      supply ([f]'s body binds nothing) and the empty argument substitution.
    - [ex_cfg_extract]: the extraction alone: [f]'s valid, clause-complete
      T-FunctionDef tree and scheme agreement, read off [CfgWF].
    - [ex_cfg_reconstruct]: [reconstruct_dapp_cfgwf] at that configuration
      and step. The function world, clause-completeness and scheme
      agreement are extracted inside the theorem from [CfgWF]; nothing is
      supplied. The step's reduct is [Leaf L_b^{R_b}], and the theorem
      gives its valid, clause-complete derivation at the witness's contexts.
    - [ex_cfg_traces]: the same theorem's trace transport: the body's
      constructor reads [R_f.ε] first and writes its descendant set; σ_out
      moves [R_f.ε] to [R_b.ε], so [D₅] writes [R_b.ε] on every trace, reads
      it first, and must agree at it. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Subst Results.Subst LocAction Results.LocAction Rename Results.Rename Prepare Results.Prepare Admission
  Results.Admission Dynamic Results.Dynamic StoreWF Results.StoreWF Results.InitCfg Traces Results.Traces
  CallSplit Relocate Results.SimSubst Results.Weaken Results.CallStage Results.SigmaCarry Results.AllocDomain Results.TraceMap
  Results.DAppCfg
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF.

Definition Mf : MEnv := init_menv (top_decls prog_f) bN.

(** The step's reduct: [σ = {L_f^{R_f} ↦ L_b^{R_b}}] on [Leaf L_f^{R_f}]. *)
Definition reduct_f : Expr := vsub ∅ (dapp_stage2 ts_f [lr Lb] body_f).

Lemma reduct_f_eq : reduct_f = EData Leaf (lr Lb) [].
Proof. reflexivity. Qed.

Lemma step_f : BasicStep DD FDf Θf [] Mf CHole (EApp vf [lr Lb] []) Θf [] Mf reduct_f.
Proof.
  apply (D_App DD FDf Θf [] Mf CHole vf [lr Lb] [] ts_f [] body_f [(Lf, Rf)] [] (MkLTy Tree lfr) [] body_f ∅).
  - apply FunctionLookup_f.
  - done.
  - split_and!; [done|intros i a Ha; done|]. exists (Lf, Rf). split; done.
  - done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - apply dapp_sigma_wf; [done|apply NoDup_singleton|].
    intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - split; constructor.
  - reflexivity.
  - reflexivity.
  - by_decide.
Qed.

(** A valid derivation of a constructor application is a T-DataConstructor
    node; its one trace is its own block. *)
Lemma data_node_traces k Θ G Ω K l args τ Ω' : TValid DD FDf k → tconcl k = JExp (MkEJ Θ G Ω (EData K l args) τ Ω') →
  ∀ tr, IsTrace DD k tr ↔ tr = [BRead (loc_pos l); BWrite (desc_set DD Θ (loc_pos l))].
Proof.
  destruct k as [[r J] ks]. intros Hv Hc. unfold tconcl in Hc. simpl in Hc. subst J.
  destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr;
    destruct G, Ω, Ω'; simpl in Hr; contradiction).
  intros tr. split.
  - inversion 1 as [? ? Hl| ? ? ? Hp| ? ? ? Hp| ? ? ? ? Hp| ? ? ? ? ? Hp| ? ? ? ? ? Hp]; subst; try done;
      simpl in Hp; try (destruct Hp as [?|[?|[?|?]]]); discriminate.
  - intros ->. apply (IT_leaf DD (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω (EData K l args) τ Ω'))) ks).
    by right; right; right.
Qed.

(** The extraction alone: from [CfgWF], [f]'s T-FunctionDef tree, valid and
    clause-complete, and scheme agreement — read from the configuration, not
    from [Examples.TypingMore]'s [tfun]. *)
Example ex_cfg_extract :
  (∃ Nb ks, TValid DD FDf (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θf fd_f))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θf fd_f))) ks)) ∧
  SchemeAgree DD Θf ts_f.
Proof.
  split.
  - apply (cfg_fun_trees DD FDf bN Θf [] Mf main_f Tree ex_cfgwf_f fd_f). by left.
  - destruct ex_cfgwf_f as (_ & _ & t & G & Ω & l & Ω' & Hw).
    exact (cfg_scheme_agree DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' Hw fd_f ltac:(by left)).
Qed.

Lemma desc_Rf_root : desc_set DD Θf (MkPos Rf []) (MkPos Rf []) = true.
Proof.
  unfold desc_set. apply bool_decide_eq_true. split; [done|]. exists Tree. split; [done|].
  exists Tree, []. split_and!; [constructor|constructor|done].
Qed.

Theorem ex_cfg_reconstruct :
  ∃ t G Ω l Ω' D5 Ωin Ωout,
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' ∧
    TValid DD FDf D5 ∧ ClauseComplete D5 ∧
    tconcl D5 = JExp (MkEJ Θf G Ωin (EData Leaf (lr Lb) []) (MkLTy Tree (lr Lb)) Ωout).
Proof.
  destruct (reconstruct_dapp_cfgwf DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree Θf [] Mf reduct_f ex_cfgwf_f step_f)
    as (_ & _ & _ & ts & xs & e & sup & e1 & θ & t & G & Ω & l & Ω' & Hw & Hfl & _ & _ & _ & Hr' & H).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl FunctionLookup_f) as (-> & -> & ->).
  destruct H as (ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & fd & Nb & kf & k & A2 & N0 & Ω2 & Hs & HΩ0 & Hfd & Hname & Hvf &
    Hccf & Hkf & _ & _ & _ & _ & H). cbv zeta in H. destruct H as (_ & _ & HD5v & HD5cc & HD5c & _).
  (* the call's output location *)
  assert (Ht0 : t0 = tT ∧ ts0 = ts_f).
  { pose proof Hw as (_ & Hv & _). pose proof (TValid_subtree (DD := DD) (FD := FDf) _ _ _ Hv Hs) as Happ.
    destruct G, Ω0, Ωc. apply adequacy_App in Happ as (Hr & _). simpl in Hr.
    destruct Hr as (Hf0 & _ & _ & _ & _ & Hty & Hout & _). destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f)
      as (-> & _ & _). simpl in Hout, Hty. injection Hout as Hout.
    all: try (split; [|done]). all: by destruct t0; simpl in *; subst. }
  destruct Ht0 as [-> ->].
  exists t, G, Ω, l, Ω'. eexists _, _, _. split_and!; [exact Hw|exact HD5v|exact HD5cc|]. rewrite HD5c, reduct_f_eq. done.
Qed.

Theorem ex_cfg_traces :
  ∃ D5, (∃ G Ωin Ωout, tconcl D5 = JExp (MkEJ Θf G Ωin (EData Leaf (lr Lb) []) (MkLTy Tree (lr Lb)) Ωout)) ∧
    W DD D5 (MkPos Rb []) ∧ W_all DD D5 (MkPos Rb []) ∧ FirstRead DD D5 (MkPos Rb []) ∧ MustAgree DD D5 (MkPos Rb []).
Proof.
  destruct (reconstruct_dapp_cfgwf DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree Θf [] Mf reduct_f ex_cfgwf_f step_f)
    as (_ & _ & _ & ts & xs & e & sup & e1 & θ & t & G & Ω & l & Ω' & Hw & Hfl & _ & _ & _ & Hr' & H).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl FunctionLookup_f) as (-> & -> & ->).
  destruct H as (ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & fd & Nb & kf & k & A2 & N0 & Ω2 & Hs & HΩ0 & Hfd & Hname & Hvf &
    Hccf & Hkf & Hb & Hvk & Hcck & (A0 & N0' & Oc & Hck) & H). cbv zeta in H.
  destruct H as (_ & _ & _ & _ & HD5c & _ & _ & HS).
  assert (Hfd' : fd = fd_f) by (apply elem_of_list_singleton in Hfd; done). subst fd.
  assert (Ht0 : t0 = tT).
  { pose proof Hw as (_ & Hv & _). pose proof (TValid_subtree (DD := DD) (FD := FDf) _ _ _ Hv Hs) as Happ.
    destruct G, Ω0, Ωc. apply adequacy_App in Happ as (Hr & _). simpl in Hr.
    destruct Hr as (Hf0 & _ & _ & _ & _ & Hty & Hout & _). destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f)
      as (-> & _ & _). simpl in Hout, Hty. injection Hout as Hout.
    all: by destruct t0; simpl in *; subst. }
  subst t0.
  pose proof (data_node_traces k Θf _ _ Leaf lfr [] _ _ Hvk Hck) as Hk.
  set (trk := [BRead (MkPos Rf []); BWrite (desc_set DD Θf (MkPos Rf []))]).
  assert (Hwk : writes (MkPos Rf []) trk) by (apply writes_iff; eexists; split; [right; left|apply desc_Rf_root]).
  eexists. split; [do 3 eexists; rewrite HD5c, reduct_f_eq; done|].
  assert (Hsp : sl_pos Rf Rb [] (MkPos Rf []) = MkPos Rb []) by (by rewrite sp_R).
  destruct (HS (MkPos Rb [])) as (HW & HWa & HF & HM). split_and!.
  - apply HW. exists (MkPos Rf []). split; [done|]. exists trk. split; [by apply Hk|done].
  - apply HWa. exists (MkPos Rf []). split; [done|]. intros tr Ht. apply Hk in Ht as ->. done.
  - apply HF. exists (MkPos Rf []). split; [done|]. exists trk. split; [by apply Hk|]. unfold first_read, kproj. simpl.
    rewrite ?decide_True; done.
  - apply HM. exists (MkPos Rf []). split; [done|]. destruct k as [lab ks']. unfold tconcl in Hck. simpl in Hck.
    destruct lab as [r J]. simpl in Hck. subst J. destruct Oc. destruct r; try (apply TValid_adequacy in Hvk as [Hr _];
      unfold RuleConcl in Hr; simpl in Hr; contradiction).
    simpl. unfold OwnRead. simpl. by left.
Qed.
