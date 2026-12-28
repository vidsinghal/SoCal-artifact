(** * Trace effects at valid derivations

    - [ex_start_then_data]: [letloc l5 = start R5 in let q = MkP l5 in w],
      the body of [SoCal.Examples.TypingMore]'s local region.
      T-LetLoc-Start writes every position of [R5] (at the node, address
      [[]]). The constructor then reads [R5.ε] and writes it again (address
      [[0; 0]]). The last writer is the constructor, and the output holds
      its value.
    - [ex_region_erased]: outside the [letregion], no trace writes or
      first reads a position of [R5]. The node's own [Θ] has no [R5], so
      its input and output observations there are both undefined.
    - [ex_repeated_writes]: [SoCal.Examples.Typing]'s program
      [Node(MkP, Leaf, Leaf)].
      [R.ε] is written by advance-field with [L1] (at [[1]]), and again by
      later nodes. The last writer installs [L], the output's value, so
      the advance-field write does not survive. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs Names Results.Names Traversal Deriv Results.Deriv Typing Results.Typing Results.AllocDomain Flow Results.Flow
  Traces Results.Traces Effects Results.Effects Examples.Foundations Examples.TypingLib Examples.Typing
  Examples.TypingMore.

Ltac cc := repeat match goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split
  | |- ∀ n, case_clauses _ = Some n → 1 ≤ n => let n := fresh in let H := fresh in intros n H; discriminate H
  | |- Forall _ _ => constructor
  end.

Notation ρ5 := (MkPos R5 []).

Lemma desc_ρ5 : desc_set DD Θd' ρ5 ρ5 = true.
Proof.
  unfold desc_set. apply bool_decide_eq_true. split; [done|]. exists P. split; [apply Θd'_R5|].
  apply (Desc_self (DD := DD) P [] P). constructor.
Qed.

Lemma region_ρ5 : region_set DD Θd' R5 ρ5 = true.
Proof. unfold region_set. apply bool_decide_eq_true. split; [done|]. exists P. split; [apply Θd'_R5|constructor]. Qed.

Section region.
  Context (F5 : Family).

  Definition wtr_st : WTrace :=
    [WRead ρ5; WWrite (region_set DD Θd' R5) []; WRead ρ5; WWrite (desc_set DD Θd' ρ5) [0; 0]].

  Lemma wtr_st_trace : IsWTrace DD (tst F5) wtr_st.
  Proof.
    change wtr_st with (wown DD (rlabel (tst F5)) ++ (wshift 0 <$> [WRead ρ5; WWrite (desc_set DD Θd' ρ5) [0]])).
    unfold tst. apply WT_prefix; [by left|].
    change [WRead ρ5; WWrite (desc_set DD Θd' ρ5) [0]] with
      ((wshift 0 <$> [WRead ρ5; WWrite (desc_set DD Θd' ρ5) []]) ++ (wshift 1 <$> [])).
    unfold tlet5. apply WT_let; [done| |].
    - apply (WT_leaf DD (rlabel (tmkp F5)) []). by right; right; right.
    - apply (WT_leaf DD (rlabel (tw2 F5)) []). by left.
  Qed.

  (** The start's write of [R5.ε] is followed by the constructor's read
      of it, and by its write: the constructor is the last writer, and
      the output observes its value. *)
  Theorem ex_start_then_data (HF5 : FamEq F5 (fam_const DD P L5)) :
    IsWTrace DD (tst F5) wtr_st ∧
    region_set DD Θd' R5 ρ5 = true ∧
    wtr_st = [WRead ρ5] ++ WWrite (region_set DD Θd' R5) [] :: [WRead ρ5; WWrite (desc_set DD Θd' ρ5) [0; 0]] ∧
    last_writer ρ5 wtr_st = Some [0; 0] ∧
    installed DD (rlabel (tst F5)) ρ5 = Some (OLoc l5) ∧
    installed DD (rlabel (tmkp F5)) ρ5 = Some (OLoc l5) ∧
    obs_at DD Θd' {[R5 := Started F5]} ρ5 = Some (OLoc l5).
  Proof.
    assert (Hlw : last_writer ρ5 wtr_st = Some [0; 0]) by (unfold wtr_st; cbn [last_writer]; by rewrite desc_ρ5).
    pose proof (valid_tst F5 HF5) as Hv.
    destruct (lem_trace_last_write_core (FD := []) (tst F5) wtr_st ρ5 [0; 0] {[R5 := Started F5]} Hv wtr_st_trace Hlw
      eq_refl) as (lab & o & Hl & Hi & Ho). simpl in Hl. injection Hl as <-.
    assert (Hrst : RuleConcl DD [] (rlabel (tst F5))) by (apply TValid_node in Hv as [[Hr _] _]; exact Hr).
    destruct (installed_own (FD := []) (rlabel (tst F5)) ρ5 Hrst ltac:(left; by left)
      ltac:(by apply (OwnWrite_two_r DD _ ρ5 (region_set DD Θd' R5)); [|apply region_ρ5])) as (L & HL & Hi0).
    simpl in HL. injection HL as <-.
    assert (Hrmk : RuleConcl DD [] (rlabel (tmkp F5))).
    { pose proof (valid_tmkp F5 HF5) as Hm. apply TValid_node in Hm as [[Hr _] _]. exact Hr. }
    destruct (installed_own (FD := []) (rlabel (tmkp F5)) ρ5 Hrmk ltac:(by right)
      ltac:(by apply (OwnWrite_two_r DD _ ρ5 (desc_set DD Θd' ρ5)); [|apply desc_ρ5])) as (L & HL & Hi1).
    simpl in HL. injection HL as <-.
    assert (Heq : Some o = Some (OLoc (MkLoc L5 ρ5))) by (rewrite <-Hi; exact Hi1). injection Heq as ->.
    split_and!; try done; first [apply wtr_st_trace|apply region_ρ5].
  Qed.

  (** Outside the binder, positions of [R5] are neither written nor
      first read, and are undefined in the node's input and output: the
      node's [Θ] has no [R5]. Inside, the body writes [R5.ε]. *)
  Theorem ex_region_erased (HF5 : FamEq F5 (fam_const DD P L5)) :
    Θg !! R5 = None ∧ W DD (tst F5) ρ5 ∧
    ∀ q, pos_region q = R5 →
      ¬ W DD (tlr F5) q ∧ obs_at DD Θg (ac_A Ωc) q = None ∧
      ∀ tr, IsTrace DD (tlr F5) tr → ¬ writes q tr.
  Proof.
    split_and!; [reflexivity| |].
    - exists (wforget wtr_st). split; [apply IsWTrace_forget, wtr_st_trace|].
      apply last_writer_Some. exists [0; 0]. unfold wtr_st. cbn [last_writer]. by rewrite desc_ρ5.
    - intros q Hq. assert (Hn : ∀ tr, IsTrace DD (tlr F5) tr → ¬ writes q tr).
      { intros tr Ht. inversion Ht; subst; try discriminate;
          try match goal with H : leaf_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
          try match goal with H : prefix_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end.
        match goal with H : letregion_of _ = Some _ |- _ => injection H as <- end.
        by apply writes_erase_same. }
      split_and!; [intros (tr & Ht & Hw); by apply (Hn tr)| |done].
      apply obs_theta_none. by rewrite Hq.
  Qed.
End region.

(** ** Repeated writes with different values *)

Lemma t1_cc : ClauseComplete t1.
Proof. unfold t1, t1leaf, t2, t3, t4, t4leaf, t5, t6, t6leaf, t7, leaf. cc. Qed.

Lemma t1_trace : ∃ tr, IsTrace DD t1 tr ∧ writes pR tr.
Proof.
  eexists. split.
  - apply IT_let; [done| |].
    + apply (IT_leaf DD (rlabel t1leaf) []). by right; right; right.
    + apply IT_prefix; [by right; right; left|]. apply IT_prefix; [by right; left|].
      apply IT_let; [done| |].
      * apply (IT_leaf DD (rlabel t4leaf) []). by right; right; right.
      * apply IT_prefix; [by right; right; right|]. apply IT_let; [done| |].
        -- apply (IT_leaf DD (rlabel t6leaf) []). by right; right; right.
        -- apply IT_leaf. by right; right; right.
  - rewrite writes_app. right. rewrite writes_app. left. cbn. rewrite writes_read, writes_write. left.
    by apply bool_decide_eq_true.
Qed.

Theorem ex_repeated_writes :
  label_at t1 [1] = Some (rlabel t2) ∧
  installed DD (rlabel t2) pR = Some (OLoc (lr L1)) ∧
  obs_at DD Θb (Ac Lb) pR = Some (OLoc (lr Lb)) ∧
  ∃ tr, IsTrace DD t1 tr ∧ writes pR tr ∧
    ∀ wtr, IsWTrace DD t1 wtr → wforget wtr = tr →
      ∃ p lab, last_writer pR wtr = Some p ∧ label_at t1 p = Some lab ∧
        installed DD lab pR = Some (OLoc (lr Lb)) ∧ p ≠ [1].
Proof.
  assert (Hr2 : RuleConcl DD [] (rlabel t2)) by (pose proof valid_t2 as H; apply TValid_node in H as [[Hr _] _]; exact Hr).
  destruct (installed_own (FD := []) (rlabel t2) pR Hr2 ltac:(left; by right; right; left)
    ltac:(apply (OwnWrite_two_r DD _ pR (λ q, bool_decide (q = pR))); [reflexivity|by apply bool_decide_eq_true]))
    as (L & HL & Hi2). simpl in HL. injection HL as <-.
  assert (Hobs : obs_at DD Θb (Ac Lb) pR = Some (OLoc (lr Lb))) by reflexivity.
  split_and!; [reflexivity|done|done|].
  destruct t1_trace as (tr & Ht & Hw). exists tr. split_and!; [done|done|].
  intros wtr Hwt Hf.
  destruct (lem_trace_last_write (FD := []) t1 tr pR DD_wf valid_t1 t1_cc I Ht Hw) as (A' & Ho & _ & H).
  simpl in Ho. injection Ho as <-.
  destruct (H wtr Hwt Hf) as (p & lab & o & Hp & Hl & Hi & Ho).
  assert (Heq : Some o = Some (OLoc (lr Lb))) by (rewrite <-Ho; exact Hobs). injection Heq as ->.
  exists p, lab. split_and!; [done|done|done|]. intros ->. simpl in Hl. injection Hl as <-.
  assert (Heq : Some (OLoc (lr L1)) = Some (OLoc (lr Lb))) by (rewrite <-Hi; exact Hi2). by injection Heq.
Qed.

(** ** A read after the last write, and keys outside the write set

    [letloc L5^{R5} = start R5 : P in let q : P@L5^{R5} = g [L5^{R5}] () in w],
    with [g : ∀_{L_g^{R_g}}. → P@L_g^{R_g}] in scope. Its input keys
    [R5] (unstarted) and [R2] (started, [L_w] at [R2.ε]). Start writes
    [R5.ε] (its last write), and the call reads it afterwards. The input
    and output differ at [R5.ε], are the same defined observation at
    [R2.ε], and are both undefined at [R.ε] ([R ∈ dom Θ], not keyed). *)

Notation Lg := (MkAtom 40).
Notation Rg := (MkRegion 40).
Notation vg5 := (MkVar 40).

Definition ts_g5 : Scheme := MkScheme [(Lg, Rg)] [] (MkLTy P (loc_root Lg Rg)).
Definition body_g5 : Expr := EData MkP (loc_root Lg Rg) [].
Definition fd_g5 : FunDecl := MkFunDecl vg5 ts_g5 [] body_g5.
Definition FDs : list FunDecl := [fd_g5].

Definition AR2 : AEnv := {[R2 := Started (fam_const DD P Lw)]}.
Definition A0s : AEnv := <[R5 := Unstarted]> AR2.
Definition A1s : AEnv := <[R5 := Started (fam_const DD P L5)]> AR2.
Definition mids : AlCtx := MkAlCtx A1s ∅ (∅ ∪ {[l5]}).

Definition ecall5 : Expr := EApp vg5 [l5] [].
Definition elet6 : Expr := ELet vq (MkLTy P l5) ecall5 (EVal (VVar vw)).

Definition tcall5 : rtree TLabel :=
  leaf (RApp ts_g5 [] body_g5) (MkEJ Θd' (MkTyCtx Γd Σd C5) (MkAlCtx A1s {[l5]} ∅) ecall5 (MkLTy P l5) mids).
Definition tw3 : rtree TLabel :=
  leaf RVar (MkEJ Θd' (MkTyCtx (<[vq := MkLTy P l5]> Γd) (Σd ∪ {[l5]}) C5) mids (EVal (VVar vw)) tw mids).
Definition tlet6 : rtree TLabel :=
  RNode (MkTLabel (RLet mids) (JExp (MkEJ Θd' (MkTyCtx Γd Σd C5) (MkAlCtx A1s {[l5]} ∅) elet6 tw mids))) [tcall5; tw3].
Definition tst6 : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ Θd' (MkTyCtx Γd Σd ∅) (MkAlCtx A0s ∅ ∅) (ELetLoc l5 (LStart R5 P) elet6) tw mids)))
    [tlet6].

Lemma FunctionLookup_g5 : FunctionLookup FDs vg5 ts_g5 [] body_g5.
Proof.
  exists fd_g5. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'.
Qed.

Lemma valid_tcall5 : TValid DD FDs tcall5.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply FunctionLookup_g5.
  - split_and!; [done|intros i a Ha; done|]. exists (Lg, Rg). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - obs.
  - intros πc Hp Hne. apply paths_P in Hp. done.
  - reflexivity.
  - intros x. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn. apply elem_of_singleton in Hx as ->.
    exists []. split; [constructor|done].
  - done.
Qed.

Lemma valid_tw3 : TValid DD FDs tw3.
Proof. apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σd; set_solver|tyat|reflexivity]. Qed.

Lemma valid_tst6 : TValid DD FDs tst6.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + obs.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
      split_and!; [| |unfold Fresh; by_decide| |unfold Fresh; by_decide|unfold Fresh; by_decide].
      * apply Fresh_tenv_iff. intros x t Hx. unfold Γd in Hx. map_cases Hx. split; [intros [=]|by_decide].
      * apply Fresh_locset_iff. intros x Hx. unfold Σd in Hx. apply elem_of_singleton in Hx as ->. by_decide.
      * apply AFresh_atom. intros R f π L' HA Hf. unfold A0s, AR2 in HA.
        apply lookup_insert_Some in HA as [[_ [=]]|[_ HA]]. apply lookup_singleton_Some in HA as [_ [= <-]].
        apply fam_const_Some in Hf as [-> _]. done.
    + simpl. set_solver.
    + done.
  - exists tlet6. split_and!; [done| |].
    + apply adequacy_Let. exists tcall5, tw3. split_and!; [done|apply valid_tcall5|apply valid_tw3|eprem|eprem].
    + simpl. split_and!; try done.
      * intros x. split.
        -- intros ->%elem_of_singleton. right. exists []. split; [|done]. exists P. split; [done|constructor].
        -- intros [Hx|(π & (τR & [= <-] & Hp%paths_P) & ->)]; [set_solver|subst; set_solver].
Qed.

Definition wtr6 : WTrace := [WRead ρ5; WWrite (region_set DD Θd' R5) []; WRead ρ5].

Lemma wtr6_trace : IsWTrace DD tst6 wtr6.
Proof.
  change wtr6 with (wown DD (rlabel tst6) ++ (wshift 0 <$> [WRead ρ5])).
  unfold tst6. apply WT_prefix; [by left|].
  change [WRead ρ5] with ((wshift 0 <$> [WRead ρ5]) ++ (wshift 1 <$> [])).
  unfold tlet6. apply WT_let; [done| |].
  - apply (WT_leaf DD (rlabel tcall5) []). by right; right; left.
  - apply (WT_leaf DD (rlabel tw3) []). by left.
Qed.

Notation ρ2 := (MkPos R2 []).
Notation ρb := (MkPos Rb []).

Lemma region_R5_other q : pos_region q ≠ R5 → region_set DD Θd' R5 q = false.
Proof. intros H. unfold region_set. apply bool_decide_eq_false. by intros [? _]. Qed.

Theorem ex_read_after_last_write :
  TValid DD FDs tst6 ∧ IsWTrace DD tst6 wtr6 ∧
  (* the last write of [R5.ε] is followed by a read of it *)
  last_writer ρ5 wtr6 = Some [] ∧
  wtr6 = [WRead ρ5] ++ WWrite (region_set DD Θd' R5) [] :: [WRead ρ5] ∧
  installed DD (rlabel tst6) ρ5 = Some (OLoc l5) ∧
  obs_at DD Θd' A1s ρ5 = Some (OLoc l5) ∧ obs_at DD Θd' A0s ρ5 = Some OPhi ∧
  (* the output observation is the last writer's, though input and output differ there *)
  (∀ A', jout (tconcl tst6) = Some A' → obs_at DD Θd' A' ρ5 = Some (OLoc l5)) ∧
  (* an unwritten key, defined: unchanged *)
  ¬ writes ρ2 (wforget wtr6) ∧
  (∀ A A', jin (tconcl tst6) = Some A → jout (tconcl tst6) = Some A' →
     obs_at DD Θd' A ρ2 = obs_at DD Θd' A' ρ2 ∧ obs_at DD Θd' A ρ2 = Some (OLoc lw)) ∧
  (* an unwritten key, undefined: undefined on both sides *)
  ¬ writes ρb (wforget wtr6) ∧
  (∀ A A', jin (tconcl tst6) = Some A → jout (tconcl tst6) = Some A' →
     obs_at DD Θd' A ρb = None ∧ obs_at DD Θd' A' ρb = None).
Proof.
  assert (Hlw : last_writer ρ5 wtr6 = Some []) by (unfold wtr6; cbn [last_writer]; by rewrite region_ρ5).
  assert (Hnw : ∀ q, pos_region q ≠ R5 → ¬ writes q (wforget wtr6)).
  { intros q Hq. unfold wtr6, wforget. simpl. rewrite writes_read, writes_write, writes_read, region_R5_other by done.
    intros [|H]; [done|by apply writes_nil in H]. }
  pose proof (IsWTrace_forget _ _ wtr6_trace) as Htr.
  destruct (lem_trace_last_write_core (FD := FDs) tst6 wtr6 ρ5 [] A1s valid_tst6 wtr6_trace Hlw eq_refl)
    as (lab & o & Hl & Hi & Ho). simpl in Hl. injection Hl as <-.
  assert (Hr : RuleConcl DD FDs (rlabel tst6)) by (pose proof valid_tst6 as H; apply TValid_node in H as [[Hr _] _]; exact Hr).
  destruct (installed_own (FD := FDs) (rlabel tst6) ρ5 Hr ltac:(left; by left)
    ltac:(by apply (OwnWrite_two_r DD _ ρ5 (region_set DD Θd' R5)); [|apply region_ρ5])) as (L & HL & Hi0).
  simpl in HL. injection HL as <-.
  assert (Heq : Some o = Some (OLoc l5)) by (rewrite <-Hi; exact Hi0). injection Heq as ->.
  split_and!.
  - apply valid_tst6.
  - apply wtr6_trace.
  - done.
  - reflexivity.
  - done.
  - done.
  - reflexivity.
  - intros A' HA'. simpl in HA'. injection HA' as <-. done.
  - by apply Hnw.
  - intros A A' HA HA'. split.
    + apply (trace_silent (FD := FDs) tst6 _ ρ2 valid_tst6 Htr (Hnw ρ2 ltac:(done)) A A' HA HA').
    + simpl in HA. injection HA as <-. reflexivity.
  - by apply Hnw.
  - intros A A' HA HA'. pose proof (trace_silent (FD := FDs) tst6 _ ρb valid_tst6 Htr (Hnw ρb ltac:(done)) A A' HA HA') as Hs.
    simpl in Hs, HA. injection HA as <-. assert (H0 : obs_at DD Θd' A0s ρb = None) by reflexivity. split; [done|].
    by rewrite <-Hs.
Qed.
