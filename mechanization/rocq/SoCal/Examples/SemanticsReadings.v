(** * The textual reading of binder opening, a record: examples

    - [exsr_node_tx]: [prog_node]'s run ([Examples.TypeSafety]), which
      takes a D-LetLoc-Advance-Field step, is also a run of the textual
      reading ([steps_tx_iff] at the initial configuration, derived from
      the admission proof), and [thm_type_safety_tx] applies to it. At that
      step the two reducts are literally equal ([exsr_field_reducts]).
    - [exsr_raw_differ]: on a raw term whose two [letloc]s bind one atom,
      [letloc L₁ = start R_b in letloc L₁ = start R_b in L₁], the two
      readings give different reducts for the same fresh atom: the lexical
      one keeps the inner binder, the textual one renames it. Each relation
      takes its own step and not the other's. The term violates binder
      uniqueness at every bootstrap ([exsr_not_singly_any]), so
      [step_tx_iff] does not apply and no well-formed configuration has it.
    - [exsr_letval_exact]: the D-Let-Val step of [prog_node]'s run, from a
      well-formed configuration, has the plain substitution as its reduct
      ([cfg_letval_exact]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Admission Results.Admission StoreWF Results.StoreWF Rename Subst OpSubst
  Prepare Results.Prepare Dynamic Results.Dynamic AtomMap Results.CfgPreservation Results.TypeSafety
  Results.InitCfg Results.SemanticsReadings
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.TypeSafety Examples.Typing Examples.Admission.

Ltac exsr_fresh := apply fresh_transition_iff; by_decide.

(** ** [prog_node]'s run under the textual reading *)

Lemma exsr_node_tx :
  StepsTx DD [] (init_cfg prog_node bN Θb) (MkCfg Θb exts_S1 exts_M3 exts_e3') ∧
  ThetaExt Θb Θb ∧ CfgWF DD [] bN Θb exts_S1 exts_M3 exts_e3' Tree ∧
  ∃ Θ1 S1 M1 e1', ThetaExt Θb Θ1 ∧ StepTx DD [] (MkCfg Θb exts_S1 exts_M3 exts_e3') (MkCfg Θ1 S1 M1 e1').
Proof.
  pose proof (lem_initial_cfgwf _ _ _ _ _ _ ex_admitted_node) as H0.
  assert (Hs : StepsTx DD [] (init_cfg prog_node bN Θb) (MkCfg Θb exts_S1 exts_M3 exts_e3')).
  { exact (proj1 (steps_tx_iff (lty_ty tT) (init_cfg prog_node bN Θb) _ H0) exts_node_steps). }
  destruct (thm_type_safety_tx _ _ _ _ _ _ _ _ _ _ ex_admitted_node Hs) as (Hext & Hw & [[v Hv]|Hst]).
  - by destruct (exts_e3'_not_val v Hv).
  - split_and!; [exact Hs|exact Hext|exact Hw|exact Hst].
Qed.

Lemma exsr_field_reducts : atom_rename L1 Ln exts_e3 = am_expr (repl L1 Ln) exts_e3.
Proof. reflexivity. Qed.

(** ** A raw term on which the readings differ *)

Notation Lx := (MkAtom 901).

Definition exsr_inner : Expr := ELetLoc (lr L1) (LStart Rb Tree) (EVal (VLoc (lr L1))).
Definition exsr_e : Expr := ELetLoc (lr L1) (LStart Rb Tree) exsr_inner.
Definition exsr_M : MEnv := <[MkLoc Lx pR := cTree 0 0]> ∅.
Definition exsr_tx : Expr := ELetLoc (lr Lx) (LStart Rb Tree) (EVal (VLoc (lr Lx))).

Lemma exsr_lex_reduct : atom_rename L1 Lx exsr_inner = exsr_inner.
Proof. reflexivity. Qed.

Lemma exsr_tx_reduct : am_expr (repl L1 Lx) exsr_inner = exsr_tx.
Proof. reflexivity. Qed.

Lemma exsr_lex_step : BasicStep DD [] Θb [] ∅ CHole exsr_e Θb [] exsr_M exsr_inner.
Proof.
  rewrite <-exsr_lex_reduct. apply (D_Start DD [] Θb [] ∅ CHole L1 Rb Tree exsr_inner Lx (cTree 0 0)).
  - reflexivity.
  - exact zero_Tree.
  - exsr_fresh.
Qed.

Lemma exsr_tx_step : BasicStepTx DD [] Θb [] ∅ CHole exsr_e Θb [] exsr_M exsr_tx.
Proof.
  rewrite <-exsr_tx_reduct. apply (DT_Start DD [] Θb [] ∅ CHole L1 Rb Tree exsr_inner Lx (cTree 0 0)).
  - reflexivity.
  - exact zero_Tree.
  - exsr_fresh.
Qed.

(** At every bootstrap: the repeated binder [L₁] breaks binder uniqueness. *)
Lemma exsr_not_singly_any Lb' Rb' : ¬ SinglyBoundAgainst exsr_e [] Lb' Rb'.
Proof.
  intros (Ha & _). unfold sb_atoms in Ha. simpl in Ha. apply NoDup_cons in Ha as [Hn _]. apply Hn. by left.
Qed.

Lemma exsr_not_singly : ¬ SinglyBoundAgainst exsr_e [] Lb Rb.
Proof. apply exsr_not_singly_any. Qed.

Theorem exsr_raw_differ :
  BasicStep DD [] Θb [] ∅ CHole exsr_e Θb [] exsr_M exsr_inner ∧
  BasicStepTx DD [] Θb [] ∅ CHole exsr_e Θb [] exsr_M exsr_tx ∧
  exsr_inner ≠ exsr_tx ∧
  ¬ BasicStep DD [] Θb [] ∅ CHole exsr_e Θb [] exsr_M exsr_tx ∧
  ¬ SinglyBoundAgainst exsr_e [] Lb Rb.
Proof.
  split_and!; [exact exsr_lex_step|exact exsr_tx_step|discriminate| |exact exsr_not_singly].
  intros Hs. apply inv_start in Hs as (L & Lf & c & Hl & _ & _ & _ & _ & _ & HM & Hr).
  injection Hl as <-. assert (HLf : Lf = Lx).
  { assert (Hk : exsr_M !! MkLoc Lf pR = Some c) by (rewrite HM; apply lookup_insert).
    unfold exsr_M in Hk. destruct (decide (Lf = Lx)) as [->|Hne]; [done|].
    rewrite lookup_insert_ne in Hk by congruence. by rewrite lookup_empty in Hk. }
  subst Lf. rewrite exsr_lex_reduct in Hr. discriminate Hr.
Qed.

(** ** The D-Let-Val step of [prog_node]'s run: the plain substitution *)

Lemma exsr_letval_exact :
  ∃ l, VLoc lf = VLoc l ∧ exts_e2 = vsub {[vp := VLoc lf]} e2.
Proof.
  assert (Hw : CfgWF DD [] bN Θb exts_S1 exts_M0 (fill exts_E1 (EVal (VLoc lf))) Tree).
  { exact (proj2 (lem_preservation_compose _ _ _ _ _ _ _ _ _ (lem_initial_cfgwf _ _ _ _ _ _ ex_admitted_node)
      (rtc_once _ _ exts_node_s1))). }
  pose proof (D_LetVal DD [] Θb exts_S1 exts_M0 CHole vp (MkLTy P lf) (VLoc lf) e2 ltac:(by_decide)) as Hs.
  destruct (cfg_letval_exact bN Θb exts_S1 exts_M0 CHole vp (MkLTy P lf) (VLoc lf) e2 Tree _ _ _ _ Hw Hs)
    as ([l Hl] & _ & _ & _ & Hr).
  exists l. split; [exact Hl|]. rewrite <-Hr. reflexivity.
Qed.
