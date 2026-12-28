(** * Keyed correspondence of symbolic traces under a position map

    Traces stay what [SoCal.Traces] makes them: finite lists of symbolic
    blocks, a read of one key or a write of a key set given as a predicate
    (possibly infinite). Nothing here flattens a trace or assumes a write
    set finite.

    A position map [g] relates blocks ([BlockMap g]): a read of [q] to a
    read of [g q]; a write of [w] to a write of exactly [w]'s [g]-image.
    Traces are related block for block, in order ([TraceMap g]).

    Two typing trees correspond under [g] ([KCorr g t u]) when they have
    the same shape, children in order, and at every pair of nodes:
    - the rule names agree;
    - [u]'s own block is [t]'s under [TraceMap g];
    - one is a T-LetRegion binder exactly when the other is, and at such a
      pair [R], [R'], [g] sends a key of the subtree's own blocks to [R']
      exactly when the key is at [R] ([ErasureCompat]), so erasure
      commutes with [g].

    Then, with [TKey t] the support (every key of every node's own block):
    - traces correspond both ways, block for block, with the same clause
      chosen at every T-Case ([IsTrace_kc_1], [IsTrace_kc_2]); every key of
      a trace is in the support ([IsTrace_keys]);
    - [W u] is the [g]-image of [W t], with no injectivity ([W_kc]);
    - [FirstRead] is the image when [g] is injective on the support
      ([FirstRead_kc]);
    - [W_all] is the image when [g] is injective on the support and [t]
      has a trace ([W_all_kc]). Trace correspondence alone does not give
      it: a key written on every trace of [u] may come from different keys
      of [t] on different traces;
    - [MustAgree] is the image when [g] is injective on the support
      ([MustAgree_kc]). Its set differences (a prefix rule's own writes,
      T-Let's [¬W(D₀)], T-Case's asymmetry) are where injectivity is read.
    [SoCal.Examples.TraceMap] shows that each injectivity hypothesis is
    needed. [W_all]'s trace hypothesis is needed for the plain reason that
    with no trace [W_all] of the image holds every position, including
    those outside the image. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Decide Envs Deriv Results.Deriv Typing Results.Typing Traces
  Results.Traces.

(** ** Blocks and traces under a position map *)

Section map.
  Context (g : Pos → Pos).

  Definition BlockMap (b b' : Block) : Prop :=
    match b, b' with
    | BRead q, BRead q' => q' = g q
    | BWrite w, BWrite w' => ∀ q', w' q' = true ↔ ∃ q, w q = true ∧ g q = q'
    | _, _ => False
    end.

  Definition TraceMap : Trace → Trace → Prop := Forall2 BlockMap.

  (** Injectivity on a set of positions only. *)
  Definition InjOn (P : Pos → Prop) : Prop := ∀ q1 q2, P q1 → P q2 → g q1 = g q2 → q1 = q2.
End map.

(** The keys a block and a trace name. *)
Definition BKey (b : Block) (q : Pos) : Prop := match b with BRead q0 => q0 = q | BWrite w => w q = true end.
Definition TrKey (tr : Trace) (q : Pos) : Prop := ∃ b, b ∈ tr ∧ BKey b q.

Definition ev_map (g : Pos → Pos) (e : Event) : Event :=
  match e with ERead q => ERead (g q) | EWrite q => EWrite (g q) end.

Lemma TrKey_nil q : ¬ TrKey [] q.
Proof. by intros (? & ?%elem_of_nil & _). Qed.

Lemma TrKey_cons b tr q : TrKey (b :: tr) q ↔ BKey b q ∨ TrKey tr q.
Proof.
  unfold TrKey. split.
  - intros (b0 & [->|Hin]%elem_of_cons & Hk); [by left|right; by exists b0].
  - intros [Hk|(b0 & Hin & Hk)]; [exists b; split; [left|done]|exists b0; split; [by right|done]].
Qed.

Lemma TrKey_app tr1 tr2 q : TrKey (tr1 ++ tr2) q ↔ TrKey tr1 q ∨ TrKey tr2 q.
Proof. unfold TrKey. setoid_rewrite elem_of_app. naive_solver. Qed.

Lemma erase_unfold R b tr :
  erase R (b :: tr) = match erase_block R b with Some b' => b' :: erase R tr | None => erase R tr end.
Proof. done. Qed.

(** Erasure keeps a subset of the keys, none at the erased region. *)
Lemma TrKey_erase R tr q : TrKey (erase R tr) q → TrKey tr q ∧ pos_region q ≠ R.
Proof.
  induction tr as [|b tr IH]; [by intros ?%TrKey_nil|]. rewrite erase_unfold. destruct b as [q0|w]; simpl.
  - destruct (decide (pos_region q0 = R)) as [H|H].
    + intros Hk. destruct (IH Hk) as [Hk' Hne]. split; [apply TrKey_cons; by right|done].
    + rewrite TrKey_cons. intros [Hk|Hk].
      * simpl in Hk. subst q0. split; [apply TrKey_cons; by left|done].
      * destruct (IH Hk) as [Hk' Hne]. split; [apply TrKey_cons; by right|done].
  - rewrite TrKey_cons. intros [Hk|Hk].
    + simpl in Hk. apply andb_true_iff in Hk as [Hw Hb]. apply bool_decide_eq_true in Hb.
      split; [apply TrKey_cons; by left|done].
    + destruct (IH Hk) as [Hk' Hne]. split; [apply TrKey_cons; by right|done].
Qed.

(** The events of a keywise projection are at that key, and name a key of
    the trace. *)
Lemma kproj_elem q tr e : e ∈ kproj q tr → (e = ERead q ∨ e = EWrite q) ∧ TrKey tr q.
Proof.
  induction tr as [|b tr IH]; [unfold kproj; simpl; by intros ?%elem_of_nil|].
  rewrite kproj_cons, elem_of_app. intros [He|He].
  - destruct b as [q0|w]; simpl in He.
    + destruct (decide (q0 = q)) as [->|]; [|by apply elem_of_nil in He].
      apply elem_of_list_singleton in He as ->. split; [by left|apply TrKey_cons; by left].
    + destruct (w q) eqn:E; [|by apply elem_of_nil in He].
      apply elem_of_list_singleton in He as ->. split; [by right|apply TrKey_cons; by left].
  - destruct (IH He) as [H1 H2]. split; [done|apply TrKey_cons; by right].
Qed.

Lemma writes_iff q tr : writes q tr ↔ ∃ w, BWrite w ∈ tr ∧ w q = true.
Proof.
  unfold writes. induction tr as [|b tr IH].
  - unfold kproj. simpl. split; [by intros ?%elem_of_nil|by intros (? & ?%elem_of_nil & _)].
  - rewrite kproj_cons, elem_of_app, IH. setoid_rewrite elem_of_cons. destruct b as [q0|w]; simpl.
    + destruct (decide (q0 = q)); [rewrite elem_of_list_singleton|rewrite elem_of_nil]; naive_solver.
    + split.
      * intros [He|(w0 & Hw0 & Hq)]; [|exists w0; by split; [right|]].
        exists w. split; [by left|]. destruct (w q); [done|by apply elem_of_nil in He].
      * intros (w0 & [Heq|Hin] & Hq); [|right; by exists w0].
        injection Heq as ->. left. rewrite Hq. by apply elem_of_list_singleton.
Qed.

Lemma writes_key q tr : writes q tr → TrKey tr q.
Proof. intros (w & Hw & Hq)%writes_iff. by exists (BWrite w). Qed.

Lemma first_read_key q tr : first_read q tr → TrKey tr q.
Proof.
  unfold first_read. destruct (kproj q tr) as [|e evs] eqn:E; [done|]. intros _.
  apply (kproj_elem q tr e). rewrite E. by left.
Qed.

(** ** One map at a time *)

Section kproj.
  Context (g : Pos → Pos).

  Lemma BKey_map b b' q' : BlockMap g b b' → BKey b' q' ↔ ∃ q, BKey b q ∧ g q = q'.
  Proof.
    destruct b as [q0|w], b' as [q1|w']; simpl; try done.
    intros ->. split; [intros <-; by exists q0|by intros (q & <- & <-)].
  Qed.

  Lemma TrKey_map tr tr' q' : TraceMap g tr tr' → TrKey tr' q' ↔ ∃ q, TrKey tr q ∧ g q = q'.
  Proof.
    induction 1 as [|b b' tr tr' Hb _ IH].
    - split; [by intros ?%TrKey_nil|by intros (? & ?%TrKey_nil & _)].
    - rewrite TrKey_cons, (BKey_map _ _ _ Hb), IH. setoid_rewrite TrKey_cons. naive_solver.
  Qed.

  Lemma BRead_map tr tr' q' : TraceMap g tr tr' → BRead q' ∈ tr' ↔ ∃ q, BRead q ∈ tr ∧ g q = q'.
  Proof.
    induction 1 as [|b b' tr tr' Hb _ IH].
    - split; [by intros ?%elem_of_nil|by intros (? & ?%elem_of_nil & _)].
    - rewrite elem_of_cons, IH. setoid_rewrite elem_of_cons. split.
      + intros [<-|(q & Hq & <-)]; [|exists q; by split; [right|]].
        destruct b as [q0|w]; [|done]. simpl in Hb. exists q0. split; [by left|done].
      + intros (q & [<-|Hq] & <-); [|right; by exists q].
        destruct b' as [q1|w']; [|done]. simpl in Hb. left. by rewrite Hb.
  Qed.

  (** Writes: the image, with no injectivity. *)
  Lemma writes_map tr tr' q' : TraceMap g tr tr' → writes q' tr' ↔ ∃ q, g q = q' ∧ writes q tr.
  Proof.
    intros H. rewrite writes_iff. setoid_rewrite writes_iff. induction H as [|b b' tr tr' Hb _ IH].
    - split; [by intros (? & ?%elem_of_nil & _)|by intros (? & _ & ? & ?%elem_of_nil & _)].
    - setoid_rewrite elem_of_cons. split.
      + intros (w' & [Heq|Hin] & Hw').
        * subst b'. destruct b as [q0|w]; [done|]. simpl in Hb. apply Hb in Hw' as (q & Hq & <-).
          exists q. split; [done|]. exists w. by split; [left|].
        * destruct (proj1 IH (ex_intro _ w' (conj Hin Hw'))) as (q & <- & w & Hw & Hq).
          exists q. split; [done|]. exists w. by split; [right|].
      + intros (q & <- & w & [Heq|Hin] & Hq).
        * subst b. destruct b' as [q1|w']; [done|]. simpl in Hb. exists w'. split; [by left|]. apply Hb. by exists q.
        * destruct (proj2 IH (ex_intro _ q (conj eq_refl (ex_intro _ w (conj Hin Hq))))) as (w' & Hin' & Hw').
          exists w'. by split; [right|].
  Qed.

  Lemma block_kproj_map b b' q : BlockMap g b b' → (∀ q0, BKey b q0 → g q0 = g q → q0 = q) →
    block_kproj (g q) b' = ev_map g <$> block_kproj q b.
  Proof.
    destruct b as [q0|w], b' as [q1|w']; simpl; try done.
    - intros -> Hi. destruct (decide (g q0 = g q)) as [H|H]; destruct (decide (q0 = q)) as [H'|H']; simpl.
      + done.
      + exfalso. apply H'. by apply Hi.
      + exfalso. apply H. by subst.
      + done.
    - intros Hw Hi. destruct (w q) eqn:E.
      + assert (Hw' : w' (g q) = true) by (apply Hw; by exists q). by rewrite Hw'.
      + destruct (w' (g q)) eqn:E'; [|done]. apply Hw in E' as (q0 & Hq0 & Heq).
        rewrite (Hi q0 Hq0 Heq) in Hq0. congruence.
  Qed.

  Lemma block_kproj_off b b' q' : BlockMap g b b' → (∀ q0, BKey b q0 → g q0 ≠ q') → block_kproj q' b' = [].
  Proof.
    destruct b as [q0|w], b' as [q1|w']; simpl; try done.
    - intros -> Hn. rewrite decide_False; [done|]. by apply Hn.
    - intros Hw Hn. destruct (w' q') eqn:E; [|done]. apply Hw in E as (q0 & Hq0 & <-). by destruct (Hn q0 Hq0).
  Qed.

  (** The keywise projection at an image key, when no other key of the
      trace has that image. *)
  Lemma kproj_map tr tr' q : TraceMap g tr tr' → (∀ q0, TrKey tr q0 → g q0 = g q → q0 = q) →
    kproj (g q) tr' = ev_map g <$> kproj q tr.
  Proof.
    induction 1 as [|b b' tr tr' Hb _ IH]; intros Hi; [done|].
    rewrite !kproj_cons, fmap_app. f_equal.
    - apply block_kproj_map; [done|]. intros q0 Hq0. apply Hi. apply TrKey_cons. by left.
    - apply IH. intros q0 Hq0. apply Hi. apply TrKey_cons. by right.
  Qed.

  Lemma kproj_off tr tr' q' : TraceMap g tr tr' → (∀ q0, TrKey tr q0 → g q0 ≠ q') → kproj q' tr' = [].
  Proof.
    induction 1 as [|b b' tr tr' Hb _ IH]; intros Hn; [done|].
    rewrite kproj_cons. rewrite (block_kproj_off b b' q' Hb).
    - rewrite IH; [done|]. intros q0 Hq0. apply Hn. apply TrKey_cons. by right.
    - intros q0 Hq0. apply Hn. apply TrKey_cons. by left.
  Qed.

  (** First reads: at an image key with no other preimage among the
      trace's keys. *)
  Lemma first_read_map tr tr' q : TraceMap g tr tr' → (∀ q0, TrKey tr q0 → g q0 = g q → q0 = q) →
    first_read (g q) tr' ↔ first_read q tr.
  Proof.
    intros H Hi. unfold first_read. rewrite (kproj_map tr tr' q H Hi).
    destruct (kproj q tr) as [|e evs] eqn:E; simpl; [done|]. split; [|by intros [= ->]].
    intros [= He]. f_equal. destruct (kproj_elem q tr e) as [[->| ->] _]; [rewrite E; by left|done|done].
  Qed.

  Lemma first_read_off tr tr' q' : TraceMap g tr tr' → (∀ q0, TrKey tr q0 → g q0 ≠ q') → ¬ first_read q' tr'.
  Proof. intros H Hn. unfold first_read. by rewrite (kproj_off tr tr' q' H Hn). Qed.

  (** Erasure commutes with the map when the map sends a key to the second
      region exactly when the key is at the first. *)
  Lemma erase_map R R' tr tr' : TraceMap g tr tr' →
    (∀ q, TrKey tr q → pos_region (g q) = R' ↔ pos_region q = R) → TraceMap g (erase R tr) (erase R' tr').
  Proof.
    induction 1 as [|b b' tr tr' Hb _ IH]; intros Hc; [constructor|]. rewrite !erase_unfold.
    assert (IH' : TraceMap g (erase R tr) (erase R' tr')).
    { apply IH. intros q Hq. apply Hc. apply TrKey_cons. by right. }
    destruct b as [q0|w], b' as [q1|w']; simpl in Hb |- *; try done.
    - subst q1. assert (Hq : pos_region (g q0) = R' ↔ pos_region q0 = R) by (apply Hc; apply TrKey_cons; by left).
      destruct (decide (pos_region (g q0) = R')) as [H1|H1]; destruct (decide (pos_region q0 = R)) as [H2|H2]; simpl.
      + done.
      + exfalso. by apply H2, Hq.
      + exfalso. by apply H1, Hq.
      + by constructor.
    - constructor; [|done]. simpl. intros q'. rewrite andb_true_iff, bool_decide_eq_true, Hb. split.
      + intros [(q & Hq & <-) Hne]. exists q. split; [|done]. apply andb_true_iff. split; [done|].
        apply bool_decide_eq_true. intros HR. apply Hne. apply Hc; [apply TrKey_cons; by left|done].
      + intros (q & (Hq & Hne)%andb_true_iff & <-). apply bool_decide_eq_true in Hne. split; [by exists q|].
        intros HR. apply Hne. apply (Hc q); [apply TrKey_cons; by left|done].
  Qed.
End kproj.

(** ** Composition, identity, extensionality *)

Lemma TraceMap_compose g h tr1 tr2 tr3 : TraceMap g tr1 tr2 → TraceMap h tr2 tr3 → TraceMap (λ q, h (g q)) tr1 tr3.
Proof.
  intros H12. revert tr3. induction H12 as [|b1 b2 tr1 tr2 Hb _ IH]; intros tr3 H23;
    inversion H23 as [|? b3 ? tr3' Hb' H23']; subst; constructor; [|by apply IH].
  destruct b1 as [q1|w1], b2 as [q2|w2], b3 as [q3|w3]; simpl in *; try done; [congruence|].
  intros q'. rewrite Hb'. split.
  - intros (q2 & Hq2 & <-). apply Hb in Hq2 as (q1 & Hq1 & <-). by exists q1.
  - intros (q1 & Hq1 & <-). exists (g q1). split; [apply Hb; by exists q1|done].
Qed.

Lemma TraceMap_ext g h tr tr' : (∀ q, g q = h q) → TraceMap g tr tr' → TraceMap h tr tr'.
Proof.
  intros He. induction 1 as [|b b' tr tr' Hb _ IH]; constructor; [|done].
  destruct b, b'; simpl in *; try done; [by rewrite <-He|]. intros q'. rewrite Hb. by setoid_rewrite He.
Qed.

Lemma TraceMap_id_iff tr tr' : TraceMap id tr tr' ↔ TraceEq tr tr'.
Proof.
  split; induction 1 as [|b b' tr tr' Hb _ IH]; constructor; try done;
    destruct b as [q|w], b' as [q'|w']; simpl in *; try done.
  - intros q0. specialize (Hb q0). destruct (w q0) eqn:E, (w' q0) eqn:E'; try done.
    + exfalso. assert (H : false = true) by (apply Hb; by exists q0). done.
    + exfalso. destruct (proj1 Hb eq_refl) as (q1 & Hq1 & ->). congruence.
  - intros q0. rewrite <-Hb. split; [by intros H; exists q0|by intros (q1 & Hq1 & ->)].
Qed.

Lemma TE_refl tr : TraceEq tr tr.
Proof. induction tr as [|[q|w] tr IH]; constructor; simpl; done. Qed.

Lemma TE_sym tr tr' : TraceEq tr tr' → TraceEq tr' tr.
Proof.
  induction 1 as [|b b' tr tr' Hb _ IH]; constructor; [|done].
  destruct b as [q|w], b' as [q'|w']; simpl in *; try done; intros q0; by rewrite Hb.
Qed.

Lemma TE_trans tr1 tr2 tr3 : TraceEq tr1 tr2 → TraceEq tr2 tr3 → TraceEq tr1 tr3.
Proof.
  intros H1 H2. apply TraceMap_id_iff in H1, H2. apply TraceMap_id_iff.
  apply (TraceMap_ext (λ q, id (id q)) id); [done|]. by apply (TraceMap_compose id id tr1 tr2 tr3).
Qed.

(** The derived predicates of a trace read only its blocks up to extensional
    equality. *)
Lemma writes_TE q tr tr' : TraceEq tr tr' → writes q tr ↔ writes q tr'.
Proof. apply writes_eq. Qed.

Lemma TraceMap_eq_l g tr0 tr tr' : TraceEq tr0 tr → TraceMap g tr tr' → TraceMap g tr0 tr'.
Proof.
  intros H0 H. apply TraceMap_id_iff in H0. apply (TraceMap_ext (λ q, g (id q)) g); [done|].
  by apply (TraceMap_compose id g tr0 tr tr').
Qed.

Lemma TraceMap_eq_r g tr tr' tr'' : TraceMap g tr tr' → TraceEq tr' tr'' → TraceMap g tr tr''.
Proof.
  intros H H0. apply TraceMap_id_iff in H0. apply (TraceMap_ext (λ q, id (g q)) g); [done|].
  by apply (TraceMap_compose g id tr tr' tr'').
Qed.

(** ** Trees related node by node, from addresses *)

Lemma rtree_rel_addr {A B} (Rl : A → B → Prop) t u :
  (∀ p, subtree_at t p = None ↔ subtree_at u p = None) →
  (∀ p a b, label_at t p = Some a → label_at u p = Some b → Rl a b) → rtree_rel Rl t u.
Proof.
  revert u. induction t as [a ks IH] using rtree_ind'. intros [b ls] HN HL. rewrite rtree_rel_node. split.
  - by apply (HL []).
  - assert (HNi : ∀ i, ks !! i = None ↔ ls !! i = None).
    { intros i. specialize (HN [i]). by rewrite !subtree_at_child in HN. }
    apply Forall2_same_length_lookup. split.
    + apply Nat.le_antisymm.
      * apply Nat.nlt_ge. intros Hlt. destruct (lookup_lt_is_Some_2 ks (length ls)) as [k Hk]; [done|].
        assert (H : ls !! length ls = None) by (by apply lookup_ge_None). apply HNi in H. congruence.
      * apply Nat.nlt_ge. intros Hlt. destruct (lookup_lt_is_Some_2 ls (length ks)) as [l Hl]; [done|].
        assert (H : ks !! length ks = None) by (by apply lookup_ge_None). apply HNi in H. congruence.
    + intros i k l Hk Hl. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2| |].
      * intros p. specialize (HN (i :: p)). by rewrite !subtree_at_cons, Hk, Hl in HN.
      * intros p a' b' Ha Hb. apply (HL (i :: p)); unfold label_at; rewrite subtree_at_cons; [by rewrite Hk|by rewrite Hl].
Qed.

(** ** Trees *)

Section tree.
  Context (DD : Decls).

  (** The support: every key of every node's own block. *)
  Definition OwnKey (lab : TLabel) (q : Pos) : Prop := TrKey (own_block DD lab) q.
  Definition TKey (t : rtree TLabel) (q : Pos) : Prop := ∃ p lab, label_at t p = Some lab ∧ OwnKey lab q.

  Lemma TKey_root lab ks q : OwnKey lab q → TKey (RNode lab ks) q.
  Proof. intros H. by exists [], lab. Qed.

  Lemma TKey_child lab ks i k q : ks !! i = Some k → TKey k q → TKey (RNode lab ks) q.
  Proof.
    intros Hk (p & lab' & Hl & H). exists (i :: p), lab'. split; [|done].
    unfold label_at in *. rewrite subtree_at_cons, Hk. done.
  Qed.

  Lemma TKey_inv lab ks q : TKey (RNode lab ks) q → OwnKey lab q ∨ ∃ i k, ks !! i = Some k ∧ TKey k q.
  Proof.
    intros ([|i p] & lab' & Hl & H).
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. by left.
    - right. unfold label_at in Hl. rewrite subtree_at_cons in Hl.
      destruct (ks !! i) as [k|] eqn:Hk; [|done]. exists i, k. split; [done|]. by exists p, lab'.
  Qed.

  Lemma TKey_subtree t p s q : subtree_at t p = Some s → TKey s q → TKey t q.
  Proof.
    intros Hs (p' & lab & Hl & H). exists (p ++ p'), lab. split; [|done].
    unfold label_at in *. by rewrite subtree_at_app, Hs.
  Qed.

  (** Every key of a trace is in the support. *)
  Lemma IsTrace_keys t tr : IsTrace DD t tr → ∀ q, TrKey tr q → TKey t q.
  Proof.
    induction 1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH|lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1
      |lab ks i k tr Hp Hi Hk _ IH]; intros q Hq.
    - by apply TKey_root.
    - apply TrKey_app in Hq as [Hq|Hq]; [by apply TKey_root|]. apply (TKey_child lab [k] 0 k); [done|by apply IH].
    - apply (TKey_child lab [k] 0 k); [done|by apply IH].
    - apply TrKey_erase in Hq as [Hq _]. apply (TKey_child lab [k] 0 k); [done|by apply IH].
    - apply TrKey_app in Hq as [Hq|Hq].
      + apply (TKey_child lab [k0; k1] 0 k0); [done|by apply IH0].
      + apply (TKey_child lab [k0; k1] 1 k1); [done|by apply IH1].
    - apply (TKey_child lab ks i k); [done|by apply IH].
  Qed.

  (** Inversions at a node of known rule. *)
  Ltac rule_absurd := exfalso; unfold leaf_rule, prefix_rule in *;
    repeat match goal with H : _ ∨ _ |- _ => destruct H end; congruence.

  Lemma IsTrace_leaf_inv lab ks tr : leaf_rule (rule_name (lrule lab)) → IsTrace DD (RNode lab ks) tr →
    tr = own_block DD lab.
  Proof. intros Hl Ht. inversion Ht; subst; [done|rule_absurd..]. Qed.

  Lemma IsTrace_prefix_inv lab k tr : prefix_rule (rule_name (lrule lab)) → IsTrace DD (RNode lab [k]) tr →
    ∃ tr0, IsTrace DD k tr0 ∧ tr = own_block DD lab ++ tr0.
  Proof. intros Hl Ht. inversion Ht; subst; [rule_absurd|by eexists|rule_absurd..]. Qed.

  Lemma IsTrace_let_inv lab k0 k1 tr : rule_name (lrule lab) = NLetR → IsTrace DD (RNode lab [k0; k1]) tr →
    ∃ tr0 tr1, IsTrace DD k0 tr0 ∧ IsTrace DD k1 tr1 ∧ tr = tr0 ++ tr1.
  Proof. intros Hl Ht. inversion Ht; subst; [rule_absurd|by do 2 eexists|rule_absurd]. Qed.

  Lemma W_TKey t q : W DD t q → TKey t q.
  Proof. intros (tr & Ht & Hw). apply (IsTrace_keys t tr Ht). by apply writes_key. Qed.

  Lemma FirstRead_TKey t q : FirstRead DD t q → TKey t q.
  Proof. intros (tr & Ht & Hf). apply (IsTrace_keys t tr Ht). by apply first_read_key. Qed.

  Lemma mas_lookup ks i q :
    (∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M q) ↔ ∃ k, ks !! i = Some k ∧ MustAgree DD k q.
  Proof. revert i. induction ks as [|k ks IH]; intros [|i]; simpl; [naive_solver..|apply IH]. Qed.

  (** [MustAgree] lies in the support. *)
  Lemma MustAgree_TKey t q : MustAgree DD t q → TKey t q.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. rewrite Forall_forall in IH.
    assert (IHm : ∀ i, (∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M q) → TKey (RNode lab ks) q).
    { intros i (k & Hk & Hm)%mas_lookup. apply (TKey_child lab ks i k); [done|].
      apply IH; [by eapply elem_of_list_lookup_2|done]. }
    assert (Hown : OwnRead DD lab q → TKey (RNode lab ks) q).
    { intros H. apply TKey_root. by exists (BRead q). }
    cbn [MustAgree]. destruct (rule_name (lrule lab)); try done; intros H.
    - destruct H as [H|[H _]]; [by apply (IHm 0)|by apply (IHm 1)].
    - by apply (IHm 0).
    - destruct H as [(i & M & _ & HM)|((i & k & _ & Hk & Hw) & _)]; [apply (IHm i); by exists M|].
      apply (TKey_child lab ks i k); [done|]. by apply W_TKey.
    - destruct H as [H|[H _]]; [by apply Hown|by apply (IHm 0)].
    - destruct H as [H|[H _]]; [by apply Hown|by apply (IHm 0)].
    - destruct H as [H|[H _]]; [by apply Hown|by apply (IHm 0)].
    - destruct H as [H|[H _]]; [by apply Hown|by apply (IHm 0)].
    - destruct H as [H _]. by apply (IHm 0).
  Qed.

  Section corr.
    Context (g : Pos → Pos).

    Definition LabMap (lab lab' : TLabel) : Prop :=
      rule_name (lrule lab') = rule_name (lrule lab) ∧ TraceMap g (own_block DD lab) (own_block DD lab') ∧
      (letregion_of lab = None ↔ letregion_of lab' = None).

    (** At a pair of T-LetRegion binders, [g] sends a key of [K] to the
        second region exactly when it stands at the first. *)
    Definition ErasureCompat (lab lab' : TLabel) (K : Pos → Prop) : Prop :=
      ∀ R R', letregion_of lab = Some R → letregion_of lab' = Some R' →
        ∀ q, K q → pos_region (g q) = R' ↔ pos_region q = R.

    Inductive KCorr : rtree TLabel → rtree TLabel → Prop :=
      | KC lab lab' ks ks' :
          LabMap lab lab' → ErasureCompat lab lab' (TKey (RNode lab ks)) → Forall2 KCorr ks ks' →
          KCorr (RNode lab ks) (RNode lab' ks').

    Lemma OwnKey_map lab lab' q' : LabMap lab lab' → OwnKey lab' q' ↔ ∃ q, OwnKey lab q ∧ g q = q'.
    Proof. intros (_ & Ho & _). by apply TrKey_map. Qed.

    Lemma OwnRead_map lab lab' q' : LabMap lab lab' → OwnRead DD lab' q' ↔ ∃ q, OwnRead DD lab q ∧ g q = q'.
    Proof. intros (_ & Ho & _). by apply BRead_map. Qed.

    Lemma OwnWrite_map lab lab' q' : LabMap lab lab' → OwnWrite DD lab' q' ↔ ∃ q, OwnWrite DD lab q ∧ g q = q'.
    Proof.
      intros (_ & Ho & _). unfold OwnWrite. rewrite <-writes_iff, (writes_map g _ _ q' Ho).
      setoid_rewrite <-writes_iff. naive_solver.
    Qed.

    Lemma TKey_kc t u q' : KCorr t u → TKey u q' ↔ ∃ q, TKey t q ∧ g q = q'.
    Proof.
      revert u q'. induction t as [lab ks IH] using rtree_ind'. intros u q' Hc. rewrite Forall_forall in IH.
      inversion Hc as [? lab' ? ks' HL HE Hks]; subst. split.
      - intros [Ho|(i & k' & Hk' & Hq)]%TKey_inv.
        + apply (OwnKey_map _ _ _ HL) in Ho as (q & Hq & <-). exists q. split; [by apply TKey_root|done].
        + destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk') as (k & Hk & Hkc).
          destruct (proj1 (IH k (elem_of_list_lookup_2 _ _ _ Hk) k' q' Hkc) Hq) as (q & Hq0 & Heq).
          exists q. split; [by apply (TKey_child lab ks i k)|done].
      - intros (q & [Ho|(i & k & Hk & Hq)]%TKey_inv & <-).
        + apply TKey_root. apply (OwnKey_map _ _ _ HL). by exists q.
        + destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k' & Hk' & Hkc).
          apply (TKey_child lab' ks' i k'); [done|]. apply (IH k (elem_of_list_lookup_2 _ _ _ Hk) k' _ Hkc).
          by exists q.
    Qed.

    (** A node-local relabelling corresponds when every node's conditions
        hold, read at the node's own subtree. *)
    Lemma KCorr_tmap h t : (∀ p lab ks, subtree_at t p = Some (RNode lab ks) →
        LabMap lab (h lab) ∧ ErasureCompat lab (h lab) (TKey (RNode lab ks))) → KCorr t (tmap h t).
    Proof.
      induction t as [lab ks IH] using rtree_ind'. intros H. cbn [tmap].
      destruct (H [] lab ks eq_refl) as [HL HE]. constructor; [done|done|].
      assert (Hch : ∀ i k, ks !! i = Some k → KCorr k (tmap h k)).
      { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|].
        intros p lab' ks' Hs. apply (H (i :: p)). by rewrite subtree_at_cons, Hk. }
      clear IH H HL HE. revert Hch. induction ks as [|k ks IHks]; intros Hch; simpl; constructor.
      - by apply (Hch 0).
      - apply IHks. intros i k' Hk'. by apply (Hch (S i)).
    Qed.

    Lemma KCorr_subtree t u p s : KCorr t u → subtree_at t p = Some s → ∃ s', subtree_at u p = Some s' ∧ KCorr s s'.
    Proof.
      revert t u. induction p as [|i p IH]; intros t u Hc Hs.
      - simpl in Hs. injection Hs as <-. by exists u.
      - inversion Hc as [lab lab' ks ks' _ _ Hks]; subst. rewrite subtree_at_cons in Hs.
        destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs.
        destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k' & Hk' & Hkc).
        destruct (IH k k' Hkc Hs) as (s' & Hs' & Hc'). exists s'. split; [|done]. by rewrite subtree_at_cons, Hk'.
    Qed.

    Lemma InjOn_subtree t p s : InjOn g (TKey t) → subtree_at t p = Some s → InjOn g (TKey s).
    Proof. intros Hi Hs q1 q2 H1 H2. apply Hi; by apply (TKey_subtree t p s). Qed.

    Lemma InjOn_child lab ks i k : InjOn g (TKey (RNode lab ks)) → ks !! i = Some k → InjOn g (TKey k).
    Proof. intros Hi Hk q1 q2 H1 H2. apply Hi; by apply (TKey_child lab ks i k). Qed.

    (** *** Traces, both directions *)

    Theorem IsTrace_kc_1 t tr : IsTrace DD t tr → ∀ u, KCorr t u → ∃ tr', IsTrace DD u tr' ∧ TraceMap g tr tr'.
    Proof.
      induction 1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR Htk IH|lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1
        |lab ks i k tr Hp Hi Hk _ IH]; intros u Hc; inversion Hc as [? lab' ? ks' (Hr & Ho & HN) HE Hks]; subst.
      - exists (own_block DD lab'). split; [apply IT_leaf; by rewrite Hr|done].
      - inversion Hks as [|? k' ? ? Hk Hnil]; subst. inversion Hnil; subst.
        destruct (IH k' Hk) as (tr' & Ht & Hm). exists (own_block DD lab' ++ tr').
        split; [apply IT_prefix; [by rewrite Hr|done]|by apply Forall2_app].
      - inversion Hks as [|? k' ? ? Hk Hnil]; subst. inversion Hnil; subst.
        destruct (IH k' Hk) as (tr' & Ht & Hm). exists tr'. split; [apply IT_pattern; [by rewrite Hr|done]|done].
      - inversion Hks as [|? k' ? ? Hk Hnil]; subst. inversion Hnil; subst.
        destruct (IH k' Hk) as (tr' & Ht & Hm).
        destruct (letregion_of lab') as [R'|] eqn:E'; [|exfalso; assert (letregion_of lab = None) as HL0 by (by apply HN); congruence].
        exists (erase R' tr'). split; [apply (IT_letregion _ _ _ _ R'); [by rewrite Hr|done|done]|].
        apply erase_map; [done|]. intros q Hq. apply (HE R R' HR E').
        apply (TKey_child lab [k] 0 k); [done|]. by apply (IsTrace_keys k tr).
      - inversion Hks as [|? k0' ? ? Hk0 Hks1]; subst. inversion Hks1 as [|? k1' ? ? Hk1 Hnil]; subst.
        inversion Hnil; subst. destruct (IH0 k0' Hk0) as (tr0' & Ht0 & Hm0). destruct (IH1 k1' Hk1) as (tr1' & Ht1 & Hm1).
        exists (tr0' ++ tr1'). split; [apply IT_let; [by rewrite Hr|done|done]|by apply Forall2_app].
      - destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k' & Hk' & Hkc). destruct (IH k' Hkc) as (tr' & Ht & Hm).
        exists tr'. split; [|done]. apply (IT_case _ _ _ i k'); [by rewrite Hr|done|done|done].
    Qed.

    Theorem IsTrace_kc_2 u tr' : IsTrace DD u tr' → ∀ t, KCorr t u → ∃ tr, IsTrace DD t tr ∧ TraceMap g tr tr'.
    Proof.
      induction 1 as [lab' ks' Hl|lab' k' tr' Hp _ IH|lab' k' tr' Hp _ IH|lab' k' tr' R' Hp HR _ IH
        |lab' k0' k1' tr0' tr1' Hp _ IH0 _ IH1|lab' ks' i k' tr' Hp Hi Hk _ IH];
        intros t Hc; inversion Hc as [lab ? ks ? (Hr & Ho & HN) HE Hks]; subst.
      - exists (own_block DD lab). split; [apply IT_leaf; by rewrite <-Hr|done].
      - inversion Hks as [|k ? ? ? Hk Hnil]; subst. inversion Hnil; subst.
        destruct (IH k Hk) as (tr & Ht & Hm). exists (own_block DD lab ++ tr).
        split; [apply IT_prefix; [by rewrite <-Hr|done]|by apply Forall2_app].
      - inversion Hks as [|k ? ? ? Hk Hnil]; subst. inversion Hnil; subst.
        destruct (IH k Hk) as (tr & Ht & Hm). exists tr. split; [apply IT_pattern; [by rewrite <-Hr|done]|done].
      - inversion Hks as [|k ? ? ? Hk Hnil]; subst. inversion Hnil; subst.
        destruct (IH k Hk) as (tr & Ht & Hm).
        destruct (letregion_of lab) as [R|] eqn:E; [|exfalso; assert (letregion_of lab' = None) as HL0 by (by apply HN); congruence].
        exists (erase R tr). split; [apply (IT_letregion _ _ _ _ R); [by rewrite <-Hr|done|done]|].
        apply erase_map; [done|]. intros q Hq. apply (HE R R' E HR).
        apply (TKey_child lab [k] 0 k); [done|]. by apply (IsTrace_keys k tr).
      - inversion Hks as [|k0 ? ? ? Hk0 Hks1]; subst. inversion Hks1 as [|k1 ? ? ? Hk1 Hnil]; subst.
        inversion Hnil; subst. destruct (IH0 k0 Hk0) as (tr0 & Ht0 & Hm0). destruct (IH1 k1 Hk1) as (tr1 & Ht1 & Hm1).
        exists (tr0 ++ tr1). split; [apply IT_let; [by rewrite <-Hr|done|done]|by apply Forall2_app].
      - destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk) as (k & Hk0 & Hkc). destruct (IH k Hkc) as (tr & Ht & Hm).
        exists tr. split; [|done]. apply (IT_case _ _ _ i k); [by rewrite <-Hr|done|done|done].
    Qed.

    (** *** The derived sets *)

    Theorem W_kc t u q' : KCorr t u → W DD u q' ↔ ∃ q, g q = q' ∧ W DD t q.
    Proof.
      intros Hc. split.
      - intros (tr' & Ht & Hw). destruct (IsTrace_kc_2 u tr' Ht t Hc) as (tr & Ht0 & Hm).
        destruct (proj1 (writes_map g tr tr' q' Hm) Hw) as (q & <- & Hw1). exists q. split; [done|]. by exists tr.
      - intros (q & <- & tr & Ht & Hw). destruct (IsTrace_kc_1 t tr Ht u Hc) as (tr' & Ht' & Hm).
        exists tr'. split; [done|]. apply (writes_map g tr tr' _ Hm). by exists q.
    Qed.

    Lemma trace_inj t tr q : InjOn g (TKey t) → IsTrace DD t tr → TKey t q → ∀ q0, TrKey tr q0 → g q0 = g q → q0 = q.
    Proof. intros Hi Ht Hq q0 Hq0 He. apply Hi; [by apply (IsTrace_keys t tr)|done|done]. Qed.

    Theorem FirstRead_kc t u q' : KCorr t u → InjOn g (TKey t) →
      FirstRead DD u q' ↔ ∃ q, g q = q' ∧ FirstRead DD t q.
    Proof.
      intros Hc Hi. split.
      - intros (tr' & Ht & Hf). destruct (IsTrace_kc_2 u tr' Ht t Hc) as (tr & Ht0 & Hm).
        pose proof (first_read_key q' tr' Hf) as Hk. destruct (proj1 (TrKey_map g tr tr' q' Hm) Hk) as (q & Hq & <-).
        exists q. split; [done|]. exists tr. split; [done|].
        apply (first_read_map g tr tr' q Hm); [|done].
        apply (trace_inj t tr q Hi Ht0). by apply (IsTrace_keys t tr).
      - intros (q & <- & tr & Ht & Hf). destruct (IsTrace_kc_1 t tr Ht u Hc) as (tr' & Ht' & Hm).
        exists tr'. split; [done|]. apply (first_read_map g tr tr' q Hm); [|done].
        apply (trace_inj t tr q Hi Ht). apply (IsTrace_keys t tr Ht). by apply first_read_key.
    Qed.

    Theorem W_all_kc_back t u q : KCorr t u → W_all DD t q → W_all DD u (g q).
    Proof.
      intros Hc Hall tr' Ht'. destruct (IsTrace_kc_2 u tr' Ht' t Hc) as (tr & Ht & Hm).
      apply (writes_map g tr tr' _ Hm). exists q. split; [done|]. by apply Hall.
    Qed.

    (** [W_all]: injectivity on the support and a trace of [t] are both
        read. *)
    Theorem W_all_kc t u q' : KCorr t u → InjOn g (TKey t) → (∃ tr, IsTrace DD t tr) →
      W_all DD u q' ↔ ∃ q, g q = q' ∧ W_all DD t q.
    Proof.
      intros Hc Hi [tr0 Ht0]. split; [|intros (q & <- & Hq); by apply (W_all_kc_back t u)].
      intros Hall. destruct (IsTrace_kc_1 t tr0 Ht0 u Hc) as (tr0' & Ht0' & Hm0).
      pose proof (Hall tr0' Ht0') as Hw0. destruct (proj1 (writes_map g tr0 tr0' q' Hm0) Hw0) as (q & <- & Hw1).
      exists q. split; [done|]. intros tr Ht. destruct (IsTrace_kc_1 t tr Ht u Hc) as (tr' & Ht' & Hm).
      pose proof (Hall tr' Ht') as Hw. destruct (proj1 (writes_map g tr tr' _ Hm) Hw) as (q1 & Heq & Hw2).
      assert (q1 = q) as -> by (apply Hi; [apply (IsTrace_keys t tr Ht); by apply writes_key
        |apply (IsTrace_keys t tr0 Ht0); by apply writes_key|done]).
      done.
    Qed.

    Theorem MustAgree_kc t : ∀ u q', KCorr t u → InjOn g (TKey t) →
      MustAgree DD u q' ↔ ∃ q, g q = q' ∧ MustAgree DD t q.
    Proof.
      induction t as [lab ks IH] using rtree_ind'. intros u q' Hc Hi. rewrite Forall_forall in IH.
      inversion Hc as [? lab' ? ks' HL HE Hks]; subst. pose proof HL as (Hr & Ho & HN).
      assert (Mchild : ∀ i q', (∃ M, List.map (MustAgree DD) ks' !! i = Some M ∧ M q') ↔
                         ∃ q, g q = q' ∧ ∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M q).
      { intros i q0'. rewrite mas_lookup. setoid_rewrite mas_lookup. split.
        - intros (k' & Hk' & Hm). destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk') as (k & Hk & Hkc).
          destruct (proj1 (IH k (elem_of_list_lookup_2 _ _ _ Hk) k' q0' Hkc (InjOn_child lab ks i k Hi Hk)) Hm)
            as (q & <- & Hm0).
          exists q. split; [done|]. by exists k.
        - intros (q & <- & k & Hk & Hm). destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k' & Hk' & Hkc).
          exists k'. split; [done|]. apply (IH k (elem_of_list_lookup_2 _ _ _ Hk) k' _ Hkc (InjOn_child lab ks i k Hi Hk)).
          by exists q. }
      assert (Mkey : ∀ i q, (∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M q) → TKey (RNode lab ks) q).
      { intros i q (k & Hk & Hm)%mas_lookup. apply (TKey_child lab ks i k); [done|]. by apply MustAgree_TKey. }
      assert (Wkey : ∀ i k q, ks !! i = Some k → W DD k q → TKey (RNode lab ks) q).
      { intros i k q Hk Hw. apply (TKey_child lab ks i k); [done|]. by apply W_TKey. }
      assert (Okey : ∀ q, OwnWrite DD lab q → TKey (RNode lab ks) q).
      { intros q (w & Hw & Hq). apply TKey_root. by exists (BWrite w). }
      assert (Wl : ∀ i k, ks !! i = Some k → ∃ k', ks' !! i = Some k' ∧ ∀ q', W DD k' q' ↔ ∃ q, g q = q' ∧ W DD k q).
      { intros i k Hk. destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k' & Hk' & Hkc).
        exists k'. split; [done|]. intros q0'. by apply W_kc. }
      assert (Wr : ∀ i k', ks' !! i = Some k' → ∃ k, ks !! i = Some k ∧ ∀ q', W DD k' q' ↔ ∃ q, g q = q' ∧ W DD k q).
      { intros i k' Hk'. destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk') as (k & Hk & Hkc).
        exists k. split; [done|]. intros q0'. by apply W_kc. }
      cbn [MustAgree]. rewrite Hr. destruct (rule_name (lrule lab)).
      (* T-Var, T-Concrete-Loc *)
      1-2: naive_solver.
      (* T-App, T-DataConstructor *)
      1-2: rewrite (OwnRead_map _ _ _ HL); naive_solver.
      (* T-FunctionDef, T-Program *)
      9-10: naive_solver.
      (* the prefix rules *)
      4-7: rewrite (OwnRead_map _ _ _ HL), Mchild; split;
        [intros [(q & Hq & <-)|((q & <- & Hm) & Hnw)];
           [exists q; split; [done|by left]|exists q; split; [done|]; right; split; [done|];
            intros Hw; apply Hnw, (OwnWrite_map _ _ _ HL); by exists q]
        |intros (q & <- & [Hq|(Hm & Hnw)]);
           [left; by exists q|right; split; [by exists q|];
            intros (q0 & Hw & Heq)%(OwnWrite_map _ _ _ HL);
            assert (q0 = q) as -> by (apply Hi; [by apply Okey|by apply (Mkey 0)|done]); done]].
      (* T-Let *)
      - rewrite !Mchild. split.
        + intros [(q & <- & Hm)|((q & <- & Hm) & k0' & Hk0' & Hnw)]; [exists q; split; [done|by left]|].
          destruct (Wr 0 k0' Hk0') as (k0 & Hk0 & HW). exists q. split; [done|]. right. split; [done|].
          exists k0. split; [done|]. intros Hw. apply Hnw, HW. by exists q.
        + intros (q & <- & [Hm|(Hm & k0 & Hk0 & Hnw)]); [left; by exists q|].
          destruct (Wl 0 k0 Hk0) as (k0' & Hk0' & HW). right. split; [by exists q|].
          exists k0'. split; [done|]. intros (q0 & Heq & Hw)%HW.
          assert (q0 = q) as -> by (apply Hi; [by apply (Wkey 0 k0)|by apply (Mkey 1)|done]). done.
      (* T-Pattern *)
      - by rewrite Mchild.
      (* T-Case *)
      - unfold Asym. split.
        + intros [(i & M & Hi1 & HM & Hq)|((i & k' & Hi1 & Hk' & Hw') & Hn)].
          * destruct (proj1 (Mchild i q') (ex_intro _ M (conj HM Hq))) as (q & <- & Hm).
            exists q. split; [done|]. left. destruct Hm as (M0 & HM0 & Hq0). by exists i, M0.
          * destruct (Wr i k' Hk') as (k & Hk & HW). apply HW in Hw' as (q & <- & Hw).
            exists q. split; [done|]. right. split; [by exists i, k|]. intros Hall. apply Hn.
            intros j kj' Hj Hkj'. destruct (Wr j kj' Hkj') as (kj & Hkj & HWj). apply HWj. exists q.
            split; [done|]. by apply (Hall j kj).
        + intros (q & <- & [(i & M & Hi1 & HM & Hq)|((i & k & Hi1 & Hk & Hw) & Hn)]).
          * left. destruct (proj2 (Mchild i (g q)) (ex_intro _ q (conj eq_refl (ex_intro _ M (conj HM Hq)))))
              as (M' & HM' & Hq'). by exists i, M'.
          * right. destruct (Wl i k Hk) as (k' & Hk' & HW). split; [exists i, k'; split_and!; [done|done|]; apply HW; by exists q|].
            intros Hall. apply Hn. intros j kj Hj Hkj. destruct (Wl j kj Hkj) as (kj' & Hkj' & HWj).
            destruct (proj1 (HWj (g q)) (Hall j kj' Hj Hkj')) as (q0 & Heq & Hw0).
            assert (q0 = q) as -> by (apply Hi; [by apply (Wkey j kj)|by apply (Wkey i k)|done]). done.
      (* T-LetRegion *)
      - rewrite Mchild. split.
        + intros ((q & <- & Hm) & Hne). exists q. split; [done|]. split; [done|]. intros HR.
          destruct (letregion_of lab') as [R'|] eqn:E'; [|exfalso; assert (letregion_of lab = None) as HL0 by (by apply HN); congruence].
          apply Hne. f_equal. symmetry. apply (HE _ _ HR E' q (Mkey 0 q Hm)). done.
        + intros (q & <- & Hm & Hne). split; [by exists q|]. intros E'.
          destruct (letregion_of lab) as [R|] eqn:E; [|exfalso; assert (letregion_of lab' = None) as HL0 by (by apply HN); congruence].
          apply Hne. f_equal. symmetry. by apply (HE _ _ E E' q (Mkey 0 q Hm)).
    Qed.

    (** *** Pointwise, on the support *)

    Corollary kc_at t u q : KCorr t u → InjOn g (TKey t) → TKey t q → (∃ tr, IsTrace DD t tr) →
      (W DD u (g q) ↔ W DD t q) ∧ (W_all DD u (g q) ↔ W_all DD t q) ∧
      (FirstRead DD u (g q) ↔ FirstRead DD t q) ∧ (MustAgree DD u (g q) ↔ MustAgree DD t q).
    Proof.
      intros Hc Hi Hq Hne. split_and!.
      - rewrite (W_kc t u _ Hc). split; [|by exists q]. intros (q0 & Heq & Hw).
        by rewrite <-(Hi q0 q (W_TKey t q0 Hw) Hq Heq).
      - rewrite (W_all_kc t u _ Hc Hi Hne). split; [|by exists q]. intros (q0 & Heq & Hw).
        destruct Hne as [tr Ht]. pose proof (Hw tr Ht) as Hw0.
        assert (TKey t q0) by (apply (IsTrace_keys t tr Ht); by apply writes_key).
        by rewrite <-(Hi q0 q ltac:(done) Hq Heq).
      - rewrite (FirstRead_kc t u _ Hc Hi). split; [|by exists q]. intros (q0 & Heq & Hw).
        by rewrite <-(Hi q0 q (FirstRead_TKey t q0 Hw) Hq Heq).
      - rewrite (MustAgree_kc t u _ Hc Hi). split; [|by exists q]. intros (q0 & Heq & Hw).
        by rewrite <-(Hi q0 q (MustAgree_TKey t q0 Hw) Hq Heq).
    Qed.

    (** Off the image of the support, none of the four sets has a member
        (for [W_all], when [t] has a trace). *)
    Corollary kc_off t u q' : KCorr t u → (∀ q, TKey t q → g q ≠ q') →
      ¬ W DD u q' ∧ ¬ FirstRead DD u q' ∧ ¬ MustAgree DD u q' ∧ ((∃ tr, IsTrace DD t tr) → ¬ W_all DD u q').
    Proof.
      intros Hc Hn. assert (Hu : ¬ TKey u q') by (intros (q & Hq & Heq)%(TKey_kc t u q' Hc); by apply (Hn q)).
      split_and!.
      - intros Hw. by apply Hu, W_TKey.
      - intros Hf. by apply Hu, FirstRead_TKey.
      - intros Hm. by apply Hu, MustAgree_TKey.
      - intros [tr Ht] Hall. destruct (IsTrace_kc_1 t tr Ht u Hc) as (tr' & Ht' & _).
        apply Hu. apply (IsTrace_keys u tr' Ht'). apply writes_key. by apply Hall.
    Qed.
  End corr.

  (** ** Relabellings keeping every key *)

  (** A node relabelling that keeps the rule name, the own block (up to
      extensional equality) and the bound region. *)
  Definition NodeKeeps (lab lab' : TLabel) : Prop :=
    rule_name (lrule lab') = rule_name (lrule lab) ∧ TraceEq (own_block DD lab) (own_block DD lab') ∧
    letregion_of lab' = letregion_of lab.

  Lemma KCorr_keeps t u : rtree_rel NodeKeeps t u → KCorr id t u.
  Proof.
    revert u. induction t as [lab ks IH] using rtree_ind'. intros [lab' ks'] [(Hr & Ho & HR) Hks]%rtree_rel_node.
    constructor.
    - split_and!; [done|by apply TraceMap_id_iff|by rewrite HR].
    - intros R R' H1 H2 q _. rewrite HR, H1 in H2. injection H2 as <-. done.
    - revert ks' Hks. induction IH as [|k ks Hk _ IH']; intros ks' Hks; inversion Hks; subst; constructor.
      + by apply Hk.
      + by apply IH'.
  Qed.

  (** Under a keeping relabelling, traces are equal up to extensional
      block equality, and the four sets are equal pointwise. *)
  Corollary keeps_traces t u : rtree_rel NodeKeeps t u →
    (∀ tr, IsTrace DD t tr → ∃ tr', IsTrace DD u tr' ∧ TraceEq tr tr') ∧
    (∀ tr', IsTrace DD u tr' → ∃ tr, IsTrace DD t tr ∧ TraceEq tr tr') ∧
    ∀ q, (W DD u q ↔ W DD t q) ∧ (W_all DD u q ↔ W_all DD t q) ∧ (FirstRead DD u q ↔ FirstRead DD t q) ∧
         (MustAgree DD u q ↔ MustAgree DD t q).
  Proof.
    intros Hr. pose proof (KCorr_keeps t u Hr) as Hc. assert (Hi : InjOn id (TKey t)) by (intros ? ? _ _; done).
    split_and!.
    - intros tr Ht. destruct (IsTrace_kc_1 id t tr Ht u Hc) as (tr' & Ht' & Hm). exists tr'.
      split; [done|by apply TraceMap_id_iff].
    - intros tr' Ht'. destruct (IsTrace_kc_2 id u tr' Ht' t Hc) as (tr & Ht & Hm). exists tr.
      split; [done|by apply TraceMap_id_iff].
    - intros q. split_and!.
      + rewrite (W_kc id t u q Hc). unfold id. naive_solver.
      + split.
        * intros Hall tr Ht. destruct (IsTrace_kc_1 id t tr Ht u Hc) as (tr' & Ht' & Hm).
          pose proof (Hall tr' Ht') as Hw. destruct (proj1 (writes_map id tr tr' q Hm) Hw) as (q0 & <- & Hw1). exact Hw1.
        * intros Hall. exact (W_all_kc_back id t u q Hc Hall).
      + rewrite (FirstRead_kc id t u q Hc Hi). unfold id. naive_solver.
      + rewrite (MustAgree_kc id t u q Hc Hi). unfold id. naive_solver.
  Qed.
End tree.
