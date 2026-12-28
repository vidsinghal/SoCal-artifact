(** * The trace-scope obstruction at cyclic declarations

    The cyclic constructor instance [tcyc] of [Examples.TypingCycle]
    (valid, with finite inputs) is clause-complete, and has exactly one
    symbolic trace, [read ρ; write Desc(R, ε)]. Its write block is
    infinite: it holds [ρ] itself and every alternating path. So:
    - its W and W_all are that infinite set;
    - the trace has no flattening into an ordinary event list;
    - no finite list of ordinary events has exactly the node's own writes
      among its write events.

    This is a fact about static traces (def:aenv-traces) alone. It is
    separate from runtime traces, which this module does not touch, and
    from the non-representability of the instance's output allocation
    environment ([ex_cyclic_constructor], third conjunct), a fact about
    environments rather than traces. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Deriv Results.Deriv Typing Results.Typing
  Traces Results.Traces Effects Results.Effects Examples.Foundations Examples.Envs Examples.FinEnvs
  Examples.TypingCycle.

Definition trc : Trace := [BRead ρ0; BWrite (desc_set DD_cycle Θy ρ0)].

Theorem ex_cyclic_clause_complete : ClauseComplete tcyc.
Proof.
  apply ClauseComplete_node. split; [intros n [=]|]. repeat constructor.
  apply ClauseComplete_node. split; [intros n [=]|]. constructor.
Qed.

Theorem ex_cyclic_trace : IsTrace DD_cycle tcyc trc ∧ ∀ tr, IsTrace DD_cycle tcyc tr → tr = trc.
Proof.
  split.
  - assert (Hb : own_block DD_cycle (rlabel tcyc) = trc) by reflexivity. rewrite <-Hb.
    apply IT_leaf. by right; right; right.
  - intros tr Ht. inversion Ht; subst; [done| | | |];
      try match goal with H : prefix_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
      match goal with H : rule_name _ = _ |- _ => discriminate H end.
Qed.

(** The write block holds the root and every alternating path. *)
Lemma desc_cyc_alt n : desc_set DD_cycle Θy ρ0 (MkPos R0 (alt n true)) = true.
Proof.
  unfold desc_set. rewrite bool_decide_eq_true. split; [done|]. exists TA. split; [reflexivity|].
  exists TA, (alt n true). split_and!; [constructor|apply (alt_path n true)|done].
Qed.

Lemma desc_cyc_root : desc_set DD_cycle Θy ρ0 ρ0 = true.
Proof. apply (desc_cyc_alt 0). Qed.

Lemma no_finite_alt (l : list Pos) R : ¬ ∀ n, MkPos R (alt n true) ∈ l.
Proof.
  intros H. set (M := list_max ((λ q, length (pos_path q)) <$> l)).
  assert (Hin : MkPos R (alt (S M) true) ∈ l) by apply H.
  assert (length (alt (S M) true) ≤ M); [|rewrite alt_length in *; lia].
  apply (elem_le_list_max (length (pos_path (MkPos R (alt (S M) true))))).
  apply elem_of_list_fmap. by eexists.
Qed.

Theorem ex_cyclic_block_infinite : ¬ BlockFinite (BWrite (desc_set DD_cycle Θy ρ0)).
Proof. intros [l Hl]. apply (no_finite_alt l R0). intros n. apply Hl, desc_cyc_alt. Qed.

(** W and W_all are the descendant set, root included; it is infinite. *)
Theorem ex_cyclic_W q :
  (W DD_cycle tcyc q ↔ desc_set DD_cycle Θy ρ0 q = true) ∧ (W_all DD_cycle tcyc q ↔ desc_set DD_cycle Θy ρ0 q = true).
Proof.
  destruct ex_cyclic_trace as [Ht Hu].
  assert (Hw : writes q trc ↔ desc_set DD_cycle Θy ρ0 q = true).
  { unfold writes, trc. rewrite !kproj_cons. unfold kproj. simpl.
    destruct (decide (ρ0 = q)), (desc_set DD_cycle Θy ρ0 q); set_solver. }
  split; split.
  - intros (tr & Htr & Hq). rewrite (Hu tr Htr) in Hq. by apply Hw.
  - intros Hq. exists trc. split; [done|]. by apply Hw.
  - intros Hall. by apply Hw, Hall.
  - intros Hq tr Htr. rewrite (Hu tr Htr). by apply Hw.
Qed.

Corollary ex_cyclic_W_infinite :
  W DD_cycle tcyc ρ0 ∧ W_all DD_cycle tcyc ρ0 ∧ ¬ ∃ l : list Pos, ∀ q, W DD_cycle tcyc q ↔ q ∈ l.
Proof.
  split_and!; [apply ex_cyclic_W, desc_cyc_root|apply ex_cyclic_W, desc_cyc_root|].
  intros [l Hl]. apply (no_finite_alt l R0). intros n. apply Hl, ex_cyclic_W, desc_cyc_alt.
Qed.

(** No trace of [tcyc] has a flattening. *)
Theorem ex_cyclic_no_flattening tr : IsTrace DD_cycle tcyc tr → ¬ ∃ evs, Flattens tr evs.
Proof.
  intros Ht [evs Hf]. rewrite (proj2 ex_cyclic_trace tr Ht) in Hf.
  apply flatten_finite in Hf. inversion Hf as [|? ? _ Hf']. inversion Hf' as [|? ? Hb _].
  by apply ex_cyclic_block_infinite.
Qed.

(** No finite list of ordinary events has exactly the node's own writes. *)
Lemma OwnWrite_cyc q : OwnWrite DD_cycle (rlabel tcyc) q ↔ desc_set DD_cycle Θy ρ0 q = true.
Proof.
  assert (Hb : own_block DD_cycle (rlabel tcyc) = trc) by reflexivity. unfold OwnWrite. rewrite Hb. unfold trc. split.
  - intros (w & Hw & Hq). apply elem_of_cons in Hw as [[=]|Hw]. by apply elem_of_list_singleton in Hw as [= <-].
  - intros Hq. eexists. split; [right; left|done].
Qed.

Theorem ex_cyclic_no_event_list :
  ¬ ∃ evs : list Event, ∀ q, EWrite q ∈ evs ↔ OwnWrite DD_cycle (rlabel tcyc) q.
Proof.
  intros [evs Hevs]. set (l := omap (λ e, match e with EWrite q => Some q | ERead _ => None end) evs).
  apply (no_finite_alt l R0). intros n. apply elem_of_list_omap. exists (EWrite (MkPos R0 (alt n true))).
  split; [|done]. apply Hevs, OwnWrite_cyc, desc_cyc_alt.
Qed.

(** ** Effects at the infinite write block

    The last-write theorem needs no finite block and no [⊢data]: at every
    alternating path, the output observes the constructor's own value. *)
Theorem ex_cyclic_last_write n :
  ∃ lab o, label_at tcyc [] = Some lab ∧ installed DD_cycle lab (MkPos R0 (alt n true)) = Some o ∧
    obs_at DD_cycle Θy Ay' (MkPos R0 (alt n true)) = Some o ∧ o = OLoc (MkLoc Lc (MkPos R0 (alt n true))).
Proof.
  destruct ex_cyclic_trace as [Ht _]. destruct (IsTrace_witness tcyc trc Ht) as (wtr & Hw & Hf).
  assert (Hq : writes (MkPos R0 (alt n true)) (wforget wtr)).
  { rewrite Hf. unfold trc. rewrite writes_read, writes_write. left. apply desc_cyc_alt. }
  destruct (proj2 (last_writer_Some _ wtr) Hq) as [p Hp].
  destruct (lem_trace_last_write_core (FD := []) tcyc wtr _ p Ay' valid_tcyc Hw Hp eq_refl) as (lab & o & Hl & Hi & Ho).
  destruct (last_writer_origin DD_cycle tcyc wtr _ p Hw Hp) as (lab' & Hl' & Ho').
  assert (Hp0 : p = []).
  { destruct p as [|i p]; [done|]. exfalso. apply OwnWrite_writer in Ho'. unfold label_at in Hl'.
    destruct i as [|i]; simpl in Hl'; [|by destruct i].
    destruct p; simpl in Hl'; [|done]. injection Hl' as <-. not_writer Ho'. }
  subst p. simpl in Hl. injection Hl as <-. simpl in Hl'. injection Hl' as <-.
  assert (Hr : RuleConcl DD_cycle [] (rlabel tcyc)) by (pose proof valid_tcyc as H; apply TValid_node in H as [[Hr _] _]; exact Hr).
  destruct (installed_own (FD := []) (rlabel tcyc) _ Hr ltac:(by right) Ho') as (L & HL & Hi').
  simpl in HL. injection HL as <-.
  assert (Heq : Some o = Some (OLoc (MkLoc Lc (MkPos R0 (alt n true))))) by (rewrite <-Hi; exact Hi'). injection Heq as ->.
  exists (rlabel tcyc), (OLoc (MkLoc Lc (MkPos R0 (alt n true)))). split_and!; try done.
Qed.

(** Reading [W_all] only through flattenings would drop the one trace,
    which has none, and make every key "written on every trace". *)
Theorem ex_cyclic_W_all_flat_vacuous :
  ¬ W_all DD_cycle tcyc (MkPos R1 []) ∧
  (∀ tr evs, IsTrace DD_cycle tcyc tr → Flattens tr evs → ev_writes (MkPos R1 []) evs) ∧
  ¬ TracesFlatten DD_cycle tcyc.
Proof.
  destruct ex_cyclic_trace as [Ht Hu]. split_and!.
  - intros Hall. specialize (Hall trc Ht). unfold trc in Hall. rewrite writes_read, writes_write in Hall.
    destruct Hall as [H|H]; [|by apply writes_nil in H]. unfold desc_set in H. apply bool_decide_eq_true in H as [[=] _].
  - intros tr evs Htr He. exfalso. by apply (ex_cyclic_no_flattening tr Htr); exists evs.
  - intros Hf. destruct (Hf trc Ht) as [evs He]. by apply (ex_cyclic_no_flattening trc Ht); exists evs.
Qed.
