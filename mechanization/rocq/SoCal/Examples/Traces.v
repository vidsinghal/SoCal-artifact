(** * Examples: a symbolic trace with two flattenings

    At the acyclic declarations, [Leaf L_f^{R_f}] (T-DataConstructor) has
    the one trace [read ρ; write Desc(R_f, ε)]; its write block is finite
    (the two paths of [Tree]), and both enumerations of it are
    flattenings, with the same projection at every key. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs Deriv Results.Deriv Typing Results.Typing Traces Results.Traces
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.

Notation ρf := (MkPos Rf []).
Notation ρfN := (MkPos Rf [MkKey Node 1]).

Definition trf : Trace := [BRead ρf; BWrite (desc_set DD Θf ρf)].

Lemma desc_f q : desc_set DD Θf ρf q = true ↔ q = ρf ∨ q = ρfN.
Proof.
  unfold desc_set. rewrite bool_decide_eq_true. unfold DescAt, Desc. destruct q as [R π]. simpl. rewrite Θf_Rf. split.
  - intros [-> (τR & [= <-] & τ & πc & Ht & Hp & ->)]. inversion Ht; subst.
    apply paths_Tree in Hp as [->| ->]; [by left|by right].
  - intros [[= -> ->]|[= -> ->]]; (split; [done|]); exists Tree; (split; [done|]).
    + exists Tree, []. split_and!; [constructor|apply paths_Tree; by left|done].
    + exists Tree, [MkKey Node 1]. split_and!; [constructor|apply paths_Tree; by right|done].
Qed.

Theorem ex_trace_finite : IsTrace DD tbody trf ∧ ∀ tr, IsTrace DD tbody tr → tr = trf.
Proof.
  split.
  - assert (Hb : own_block DD (rlabel tbody) = trf) by reflexivity. rewrite <-Hb.
    apply (IT_leaf DD (rlabel tbody) []). by right; right; right.
  - intros tr Ht. inversion Ht; subst; [done|]. match goal with H : rule_name _ = NCaseR |- _ => discriminate H end.
Qed.

Definition evs1 : list Event := [ERead ρf; EWrite ρf; EWrite ρfN].
Definition evs2 : list Event := [ERead ρf; EWrite ρfN; EWrite ρf].

Lemma flattens_f l : NoDup l → (∀ q, q ∈ l ↔ q = ρf ∨ q = ρfN) → Flattens trf ([ERead ρf] ++ ((EWrite <$> l) ++ [])).
Proof.
  intros Hnd Hl. apply F_cons; [done|]. apply F_cons; [|constructor].
  exists l. split_and!; [done| |done]. intros q. by rewrite desc_f, Hl.
Qed.

Theorem ex_two_flattenings :
  Flattens trf evs1 ∧ Flattens trf evs2 ∧ evs1 ≠ evs2 ∧
  (∀ q, eproj q evs1 = eproj q evs2) ∧ (∀ q, ev_writes q evs1 ↔ writes q trf) ∧ W DD tbody ρfN.
Proof.
  assert (H1 : Flattens trf evs1).
  { apply (flattens_f [ρf; ρfN]); [repeat constructor; set_solver|intros q; set_solver]. }
  assert (H2 : Flattens trf evs2).
  { apply (flattens_f [ρfN; ρf]); [repeat constructor; set_solver|intros q; set_solver]. }
  split_and!; [done|done|discriminate| | |].
  - intros q. by apply (flatten_eproj_unique trf).
  - intros q. symmetry. by apply flatten_writes.
  - exists trf. split; [apply ex_trace_finite|]. apply (flatten_writes _ _ _ H1). unfold ev_writes, evs1. set_solver.
Qed.

(** Every block of every trace is finite here, as [⊢data] guarantees. *)
Corollary ex_trace_finite_wf tr : IsTrace DD tbody tr → ∃ evs, Flattens tr evs.
Proof. apply traces_flatten_WfDecl, DD_wf. Qed.

(** ** Agreement keys *)

Lemma read_in_own q q' w : BRead q ∈ [BRead q'; BWrite w] ↔ q = q'.
Proof. rewrite elem_of_cons, elem_of_list_singleton. split; [by intros [[=]|[=]]|intros ->; by left]. Qed.

Lemma writes_own q q' w tr : w q = true → writes q (BRead q' :: BWrite w :: tr).
Proof.
  intros Hw. unfold writes. rewrite !kproj_cons. simpl. rewrite Hw.
  destruct (decide (q' = q)); simpl; set_solver.
Qed.

Lemma erase_cons R b tr :
  erase R (b :: tr) = match erase_block R b with Some b' => b' :: erase R tr | None => erase R tr end.
Proof. done. Qed.

Lemma kproj_erase_same q R tr : pos_region q = R → kproj q (erase R tr) = [].
Proof.
  intros HR. induction tr as [|b tr IH]; [done|]. rewrite erase_cons. destruct b as [q'|w]; simpl.
  - destruct (decide (pos_region q' = R)); [done|]. rewrite kproj_cons, IH. simpl.
    rewrite decide_False; [done|]. intros ->. done.
  - rewrite kproj_cons, IH. simpl. rewrite bool_decide_false by (intros H; by apply H). by rewrite andb_false_r.
Qed.

(** T-DataConstructor: its own read. *)
Theorem ex_mustagree_data q : MustAgree DD tbody q ↔ q = ρf.
Proof. simpl. unfold OwnRead. simpl. apply read_in_own. Qed.

Lemma MustAgree_letregion lab k q :
  rule_name (lrule lab) = NLetRegionR → MustAgree DD (RNode lab [k]) q ↔ MustAgree DD k q ∧ letregion_of lab ≠ Some (pos_region q).
Proof.
  intros Hr. simpl. rewrite Hr. split; [intros [(M & [= <-] & H) Hn]; done|].
  intros [H Hn]. split; [eexists; split; [done|exact H]|done].
Qed.

Section region.
  Context (F5 : Family).

  (** [letloc l5 = start R5 in let q = MkP l5 in w]: T-LetLoc-Start reads
      [R5.ε]; the constructor's read at [R5.ε] is subtracted by start's own
      writes, and T-Let passes the first premise's keys on. *)
  Theorem ex_mustagree_start q : MustAgree DD (tst F5) q ↔ q = MkPos R5 [].
  Proof.
    simpl. unfold OwnRead, OwnWrite, estart, elet, own_block. simpl. rewrite read_in_own. split; [|by left].
    intros [Hq|[(M & [= <-] & Hq) _]]; [done|].
    destruct Hq as [(M & [= <-] & Hq)|[(M & [= <-] & Hq) _]]; simpl in Hq.
    - unfold OwnRead in Hq. simpl in Hq. by apply read_in_own in Hq.
    - done.
  Qed.

  (** T-LetRegion drops every position of [R5]: nothing is left. *)
  Theorem ex_mustagree_letregion q : ¬ MustAgree DD (tlr F5) q.
  Proof.
    unfold tlr. rewrite MustAgree_letregion by reflexivity. intros [Hq Hne].
    apply ex_mustagree_start in Hq as ->. by apply Hne.
  Qed.

  (** The body writes [R5.ε]; outside the binder no trace names [R5]. *)
  Theorem ex_trace_erased :
    W DD (tst F5) (MkPos R5 []) ∧ ∀ q, pos_region q = R5 → ¬ W DD (tlr F5) q ∧ ¬ FirstRead DD (tlr F5) q.
  Proof.
    split.
    - eexists. split.
      + apply IT_prefix; [by left|]. apply IT_let; [done| |]; apply IT_leaf; [by right; right; right|by left].
      + change (own_block DD (rlabel (tst F5))) with
          [BRead (MkPos R5 []); BWrite (region_set DD Θd' R5)]. simpl app. apply writes_own.
        unfold region_set. apply bool_decide_eq_true. split; [done|]. exists P. split; [reflexivity|constructor].
    - intros q Hq. split.
      + intros (tr & Htr & Hw). inversion Htr; subst; try discriminate;
          try match goal with H : leaf_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
          try match goal with H : prefix_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end.
        match goal with H : letregion_of _ = Some ?R |- _ => injection H as <- end.
        unfold writes in Hw. rewrite kproj_erase_same in Hw by done. by apply not_elem_of_nil in Hw.
      + intros (tr & Htr & Hf). inversion Htr; subst; try discriminate;
          try match goal with H : leaf_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
          try match goal with H : prefix_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end.
        match goal with H : letregion_of _ = Some ?R |- _ => injection H as <- end.
        unfold first_read in Hf. rewrite kproj_erase_same in Hf by done. discriminate.
  Qed.
End region.

(** ** A case whose clauses write differently: [W_all ⊊ W] and [Asym]

    The root and scrutinee of [tcase]; clause 1 has the constructor
    [tbody] as its body, clause 2 a variable. Traces and the derived sets
    are defined on any tree; this one is not a valid derivation (the
    clause body's judgment is not the clause's), and serves only to
    exercise the case rows of the two definitions. *)
Definition tclw : rtree TLabel := RNode (MkTLabel RPattern (JPat (MkPJ Θg sc Gc Ωc pLeaf tw Ωc))) [tbody].
Definition tcase_w : rtree TLabel := RNode (rlabel tcase) [tscr; tclw; tcl pNode bsN].

Lemma tcl2_traces tr : IsTrace DD (tcl pNode bsN) tr → tr = [].
Proof.
  intros Ht. inversion Ht as [| | ? k tr' _ Hk| | |]; subst;
    try match goal with H : leaf_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
    try match goal with H : prefix_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
    try discriminate.
  inversion Hk; subst; try done;
    try match goal with H : prefix_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
    try discriminate.
Qed.

Lemma tcl2_trace : IsTrace DD (tcl pNode bsN) [].
Proof. apply IT_pattern; [done|]. unfold leaf. apply (IT_leaf DD (MkTLabel RVar _) []). by left. Qed.

Theorem ex_case_asym :
  W DD tcase_w ρf ∧ ¬ W_all DD tcase_w ρf ∧ Asym DD (rkids tcase_w) ρf ∧ MustAgree DD tcase_w ρf.
Proof.
  assert (Hw : W DD tclw ρf).
  { exists trf. split; [apply IT_pattern; [done|apply ex_trace_finite]|]. apply writes_own, desc_f. by left. }
  assert (Hn : ¬ W DD (tcl pNode bsN) ρf).
  { intros (tr & Htr & Hq). apply tcl2_traces in Htr as ->. unfold writes in Hq. set_solver. }
  assert (Ha : Asym DD (rkids tcase_w) ρf).
  { split; [exists 1, tclw; split_and!; [lia|done|done]|]. intros Hall. apply Hn, (Hall 2); [lia|done]. }
  split_and!.
  - destruct Hw as (tr & Htr & Hq). exists tr. split; [|done]. by apply (IT_case DD _ _ 1 tclw).
  - intros Hall. apply Hn. exists []. split; [apply tcl2_trace|]. apply Hall. apply (IT_case DD _ _ 2 (tcl pNode bsN)); [done|lia|done|apply tcl2_trace].
  - done.
  - simpl. by right.
Qed.
