(** * Allocation-trace effects: lem:write-fixed, lem:silent-clause,
      lem:trace-last-write

    - Witnessed traces: [IsWTrace_forget] (erasure gives a trace) and
      [IsTrace_witness] (every trace has a witness). Witnesses need not be
      unique.
    - [installed_own] and [lem_write_fixed] (lem:write-fixed): at an own-write
      key, the rule-local update is defined and installs the bound atom's
      location there, so it is fixed by data the two instances share.
      [local_update_off]: off its write set it leaves the input's
      observation.
    - [trace_silent]: a trace of a valid derivation that writes no [q]
      (reads allowed) keeps [q]'s observation from input to output,
      undefinedness included. [lem_silent_clause] (lem:silent-clause) follows.
    - [lem_trace_last_write_core]: on a witnessed trace that writes [q], the
      output's observation at [q] is what the last writer's own update
      installs. [lem_trace_last_write] (lem:trace-last-write) states it
      with the source's hypotheses.

    Observations are compared as [option Obs], so undefinedness is
    preserved too. Nothing here needs a finite write block. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Results.AllocDomain Flow Results.Flow
  Traces Results.Traces Effects.

(** ** Observations *)

Section obs.
  Context {DD : Decls}.

  Lemma obs_proper Θ A1 A2 q : AEnvEq A1 A2 → obs_at DD Θ A1 q = obs_at DD Θ A2 q.
  Proof. intros H. by apply observe_proper. Qed.

  Lemma obs_eq_of_iff Θ A1 A2 q :
    (∀ o, Observe DD Θ A1 (pos_region q) (pos_path q) o ↔ Observe DD Θ A2 (pos_region q) (pos_path q) o) →
    obs_at DD Θ A1 q = obs_at DD Θ A2 q.
  Proof.
    intros H. unfold obs_at. destruct (observe DD Θ A1 _ _) as [o|] eqn:E1.
    - apply observe_spec in E1. symmetry. by apply observe_spec, H.
    - pose proof (proj1 (observe_None _ _ _) E1) as E1'. symmetry. apply observe_None. intros o Ho.
      by apply (E1' o), H.
  Qed.

  Lemma obs_theta_agree Θ1 Θ2 A q : Θ1 !! pos_region q = Θ2 !! pos_region q → obs_at DD Θ1 A q = obs_at DD Θ2 A q.
  Proof. intros H. unfold obs_at, observe. by rewrite H. Qed.

  Lemma obs_theta_none Θ A q : Θ !! pos_region q = None → obs_at DD Θ A q = None.
  Proof. intros H. unfold obs_at, observe. by rewrite H. Qed.

  Lemma obs_insert_ne Θ A R s q : pos_region q ≠ R → obs_at DD Θ (<[R := s]> A) q = obs_at DD Θ A q.
  Proof. intros H. unfold obs_at, observe. by rewrite lookup_insert_ne by done. Qed.

  Lemma obs_delete_ne Θ A R q : pos_region q ≠ R → obs_at DD Θ (delete R A) q = obs_at DD Θ A q.
  Proof. intros H. unfold obs_at, observe. by rewrite lookup_delete_ne by done. Qed.
End obs.

(** ** Writes on traces, key by key *)

#[global] Instance writes_dec q tr : Decision (writes q tr).
Proof. unfold writes. apply _. Defined.

Lemma writes_nil q : ¬ writes q [].
Proof. unfold writes, kproj. simpl. apply not_elem_of_nil. Qed.

Lemma writes_read q q' tr : writes q (BRead q' :: tr) ↔ writes q tr.
Proof.
  unfold writes. rewrite kproj_cons. simpl. destruct (decide (q' = q)); simpl; [|done].
  rewrite elem_of_cons. split; [by intros [[=]|]|by right].
Qed.

Lemma writes_write q w tr : writes q (BWrite w :: tr) ↔ w q = true ∨ writes q tr.
Proof.
  unfold writes. rewrite kproj_cons. simpl. destruct (w q); simpl.
  - rewrite elem_of_cons. split; [intros _; by left|intros _; by left].
  - split; [by right|intros [[=]|H]; done].
Qed.

Lemma writes_app q tr1 tr2 : writes q (tr1 ++ tr2) ↔ writes q tr1 ∨ writes q tr2.
Proof. unfold writes. rewrite kproj_app, elem_of_app. done. Qed.

Lemma erase_cons R b tr :
  erase R (b :: tr) = match erase_block R b with Some b' => b' :: erase R tr | None => erase R tr end.
Proof. done. Qed.

Lemma writes_erase q R tr : pos_region q ≠ R → writes q (erase R tr) ↔ writes q tr.
Proof.
  intros HR. induction tr as [|[q'|w] tr IH]; [done| |]; rewrite erase_cons; simpl.
  - destruct (decide (pos_region q' = R)); [rewrite writes_read; exact IH|rewrite !writes_read; exact IH].
  - rewrite !writes_write, IH. rewrite bool_decide_true by done. by rewrite andb_true_r.
Qed.

Lemma writes_erase_same q R tr : pos_region q = R → ¬ writes q (erase R tr).
Proof.
  intros HR. induction tr as [|[q'|w] tr IH]; [apply writes_nil| |]; rewrite erase_cons; simpl.
  - destruct (decide (pos_region q' = R)); [done|]. by rewrite writes_read.
  - rewrite writes_write. intros [H|H]; [|done]. rewrite bool_decide_false in H by (intros Hn; by apply Hn).
    by rewrite andb_false_r in H.
Qed.

(** The own blocks of the writing rules: a read, then one write. *)
Lemma OwnWrite_two DD lab q0 w q : own_block DD lab = [BRead q0; BWrite w] → OwnWrite DD lab q ↔ w q = true.
Proof.
  intros Hb. unfold OwnWrite. rewrite Hb. split.
  - intros (w' & Hw & Hq). apply elem_of_cons in Hw as [[=]|Hw]. by apply elem_of_list_singleton in Hw as [= <-].
  - intros Hq. exists w. split; [right; left|done].
Qed.

Lemma OwnWrite_two_l DD lab q0 w q : own_block DD lab = [BRead q0; BWrite w] → OwnWrite DD lab q → w q = true.
Proof. intros Hb. by apply OwnWrite_two with q0. Qed.

Lemma OwnWrite_two_r DD lab q0 w q : own_block DD lab = [BRead q0; BWrite w] → w q = true → OwnWrite DD lab q.
Proof. intros Hb. by apply OwnWrite_two with q0. Qed.

Lemma writes_own DD lab q : writes q (own_block DD lab) ↔ OwnWrite DD lab q.
Proof.
  unfold OwnWrite. induction (own_block DD lab) as [|[q'|w] bs IH].
  - split; [by intros ?%writes_nil|]. by intros (w & ?%not_elem_of_nil & _).
  - rewrite writes_read, IH. split; intros (w & Hw & Hq); exists w; (split; [|done]).
    + by right.
    + apply elem_of_cons in Hw as [Hw|Hw]; [discriminate|done].
  - rewrite writes_write, IH. split.
    + intros [Hq|(w' & Hw & Hq)]; [exists w; split; [left|done]|exists w'; split; [by right|done]].
    + intros (w' & Hw & Hq). apply elem_of_cons in Hw as [[= ->]|Hw]; [by left|right; by exists w'].
Qed.

(** ** Witnessed traces and their erasure *)

Lemma wforget_app tr1 tr2 : wforget (tr1 ++ tr2) = wforget tr1 ++ wforget tr2.
Proof. apply fmap_app. Qed.

Lemma wforget_shift i tr : wforget (wshift i <$> tr) = wforget tr.
Proof. unfold wforget. rewrite <-list_fmap_compose. apply list_fmap_ext. intros ? b _. by destruct b. Qed.

Lemma wforget_own DD lab : wforget (wown DD lab) = own_block DD lab.
Proof. unfold wforget, wown. rewrite <-list_fmap_compose. rewrite <-(list_fmap_id (own_block DD lab)) at 2. apply list_fmap_ext. intros ? b _. by destruct b. Qed.

Lemma werase_cons R b tr :
  werase R (b :: tr) = match werase_block R b with Some b' => b' :: werase R tr | None => werase R tr end.
Proof. done. Qed.

Lemma wforget_erase R tr : wforget (werase R tr) = erase R (wforget tr).
Proof.
  induction tr as [|[q|w p] tr IH]; [done| |]; rewrite werase_cons; simpl.
  - destruct (decide (pos_region q = R)); [done|]. simpl. by rewrite IH.
  - simpl. by rewrite IH.
Qed.

Section witness.
  Context {DD : Decls}.

  Theorem IsWTrace_forget t wtr : IsWTrace DD t wtr → IsTrace DD t (wforget wtr).
  Proof.
    induction 1; rewrite ?wforget_app, ?wforget_erase, ?wforget_shift, ?wforget_own.
    - by apply IT_leaf.
    - by apply IT_prefix.
    - by apply IT_pattern.
    - by eapply IT_letregion.
    - by apply IT_let.
    - by eapply IT_case.
  Qed.

  Theorem IsTrace_witness t tr : IsTrace DD t tr → ∃ wtr, IsWTrace DD t wtr ∧ wforget wtr = tr.
  Proof.
    induction 1 as [lab ks Hl|lab k tr Hp _ [w IH]|lab k tr Hp _ [w IH]|lab k tr R Hp HR _ [w IH]
      |lab k0 k1 tr0 tr1 Hp _ [w0 IH0] _ [w1 IH1]|lab ks i k tr Hp Hi Hk _ [w IH]].
    - eexists. split; [by apply WT_leaf|apply wforget_own].
    - destruct IH as [Hw <-]. eexists. split; [by apply WT_prefix|]. by rewrite wforget_app, wforget_own, wforget_shift.
    - destruct IH as [Hw <-]. eexists. split; [by apply WT_pattern|]. by rewrite wforget_shift.
    - destruct IH as [Hw <-]. eexists. split; [by eapply WT_letregion|]. by rewrite wforget_erase, wforget_shift.
    - destruct IH0 as [Hw0 <-], IH1 as [Hw1 <-]. eexists. split; [by apply WT_let|].
      by rewrite wforget_app, !wforget_shift.
    - destruct IH as [Hw <-]. eexists. split; [by eapply WT_case|]. by rewrite wforget_shift.
  Qed.
End witness.

(** ** The last writer *)

Lemma last_writer_app q tr1 tr2 :
  last_writer q (tr1 ++ tr2) = match last_writer q tr2 with Some p => Some p | None => last_writer q tr1 end.
Proof.
  induction tr1 as [|b tr1 IH]; simpl; [by destruct (last_writer q tr2)|]. rewrite IH.
  destruct (last_writer q tr2); [done|]. done.
Qed.

Lemma last_writer_shift q i tr : last_writer q (wshift i <$> tr) = cons i <$> last_writer q tr.
Proof.
  induction tr as [|b tr IH]; [done|]. rewrite fmap_cons. cbn [last_writer]. rewrite IH.
  destruct (last_writer q tr); [done|]. destruct b as [q'|w p]; simpl; [done|]. by destruct (w q).
Qed.

Lemma last_writer_erase q R tr : last_writer q (werase R tr) = if decide (pos_region q = R) then None else last_writer q tr.
Proof.
  induction tr as [|[q'|w p] tr IH]; [by destruct (decide _)| |]; rewrite werase_cons; simpl.
  - destruct (decide (pos_region q' = R)); simpl; rewrite IH; destruct (decide (pos_region q = R)); try done.
    by destruct (last_writer q tr).
  - rewrite IH. destruct (decide (pos_region q = R)) as [HR|HR].
    + rewrite bool_decide_false by (intros Hn; by apply Hn). by rewrite andb_false_r.
    + rewrite bool_decide_true by done. rewrite andb_true_r. done.
Qed.

(** No last writer exactly when nothing writes [q]: the keywise
    projection holds no write. *)
Lemma wforget_cons b tr : wforget (b :: tr) = wforget_block b :: wforget tr.
Proof. done. Qed.

Lemma last_writer_None q tr : last_writer q tr = None ↔ ¬ writes q (wforget tr).
Proof.
  induction tr as [|[q'|w p] tr IH]; rewrite ?wforget_cons; cbn [last_writer wforget_block].
  - split; [intros _; apply writes_nil|done].
  - rewrite writes_read, <-IH. destruct (last_writer q tr); done.
  - rewrite writes_write. destruct (last_writer q tr) eqn:E.
    + split; [done|]. intros H. exfalso. apply H. right.
      destruct (decide (writes q (wforget tr))) as [|Hn]; [done|]. apply IH in Hn. congruence.
    + assert (Hn : ¬ writes q (wforget tr)) by (by apply IH). destruct (w q).
      * split; [done|]. intros H. exfalso. apply H. by left.
      * split; [|done]. intros _ [H|H]; [discriminate|done].
Qed.

Lemma last_writer_Some q tr : (∃ p, last_writer q tr = Some p) ↔ writes q (wforget tr).
Proof.
  split.
  - intros [p Hp]. destruct (decide (writes q (wforget tr))) as [|Hn]; [done|]. apply last_writer_None in Hn. congruence.
  - intros Hw. destruct (last_writer q tr) as [p|] eqn:E; [by exists p|]. by apply last_writer_None in E.
Qed.

(** The last write block: no later block writes [q]; later reads of [q]
    are allowed. *)
Lemma last_writer_spec q tr p :
  last_writer q tr = Some p ↔
  ∃ pre w post, tr = pre ++ WWrite w p :: post ∧ w q = true ∧ ¬ writes q (wforget post).
Proof.
  split.
  - induction tr as [|b tr IH]; simpl; [done|]. destruct (last_writer q tr) as [p'|] eqn:E.
    + intros [= <-]. destruct (IH eq_refl) as (pre & w & post & -> & Hw & Hn). by exists (b :: pre), w, post.
    + destruct b as [q'|w p']; [done|]. destruct (w q) eqn:Hw; [|done]. intros [= <-].
      exists [], w, tr. split_and!; [done|done|]. by apply last_writer_None.
  - intros (pre & w & post & -> & Hw & Hn). rewrite last_writer_app. simpl.
    apply last_writer_None in Hn. rewrite Hn, Hw. done.
Qed.

(** And its keywise projection: the projection of the blocks after it holds
    reads of [q] at most. *)
Corollary last_writer_kproj q tr p :
  last_writer q tr = Some p →
  ∃ pre w post, tr = pre ++ WWrite w p :: post ∧
    kproj q (wforget tr) = kproj q (wforget pre) ++ EWrite q :: kproj q (wforget post) ∧
    ∀ e, e ∈ kproj q (wforget post) → e = ERead q.
Proof.
  intros (pre & w & post & -> & Hw & Hn)%last_writer_spec. exists pre, w, post. split_and!; [done| |].
  - rewrite wforget_app, kproj_app. simpl. rewrite kproj_cons. simpl. by rewrite Hw.
  - intros e He. assert (Hk : ∀ e, e ∈ kproj q (wforget post) → ev_key e = q).
    { clear. induction post as [|[q'|w' p'] post IH]; simpl; [intros ? ?%not_elem_of_nil; done| |];
        intros e; rewrite kproj_cons; simpl.
      - destruct (decide (q' = q)) as [->|]; simpl; [intros [->|]%elem_of_cons; [done|by apply IH]|apply IH].
      - destruct (w' q); simpl; [intros [->|]%elem_of_cons; [done|by apply IH]|apply IH]. }
    pose proof (Hk e He) as He'. destruct e as [q'|q']; simpl in He'; subst; [done|]. by exfalso.
Qed.

Lemma last_writer_own DD lab q p : last_writer q (wown DD lab) = Some p → p = [] ∧ OwnWrite DD lab q.
Proof.
  unfold wown, OwnWrite. induction (own_block DD lab) as [|b bs IH]; [done|].
  rewrite fmap_cons. cbn [last_writer]. destruct (last_writer q (wown_block <$> bs)) as [p'|] eqn:E.
  - intros [= <-]. destruct (IH eq_refl) as [-> (w & Hw & Hq)]. split; [done|]. exists w. split; [by right|done].
  - destruct b as [q'|w]; cbn [wown_block]; [done|]. destruct (w q) eqn:Hq; [|done]. intros [= <-].
    split; [done|]. exists w. split; [left|done].
Qed.

(** The witnessed origin: the last writer is a node whose own block
    writes [q]. *)
Theorem last_writer_origin DD t wtr q p :
  IsWTrace DD t wtr → last_writer q wtr = Some p → ∃ lab, label_at t p = Some lab ∧ OwnWrite DD lab q.
Proof.
  intros Ht. revert p. induction Ht as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH
    |lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1|lab ks i k tr Hp Hi Hk _ IH]; intros p Hw.
  - apply last_writer_own in Hw as [-> Ho]. by exists lab.
  - rewrite last_writer_app, last_writer_shift in Hw. destruct (last_writer q tr) as [p'|] eqn:E; simpl in Hw.
    + injection Hw as <-. destruct (IH p' eq_refl) as (lab' & Hl & Ho). exists lab'. split; [|done].
      unfold label_at in *. simpl. done.
    + apply last_writer_own in Hw as [-> Ho]. by exists lab.
  - rewrite last_writer_shift in Hw. destruct (last_writer q tr) as [p'|] eqn:E; simpl in Hw; [|done].
    injection Hw as <-. destruct (IH p' eq_refl) as (lab' & Hl & Ho). by exists lab'.
  - rewrite last_writer_erase, last_writer_shift in Hw. destruct (decide _); [done|].
    destruct (last_writer q tr) as [p'|] eqn:E; simpl in Hw; [|done].
    injection Hw as <-. destruct (IH p' eq_refl) as (lab' & Hl & Ho). by exists lab'.
  - rewrite last_writer_app, !last_writer_shift in Hw.
    destruct (last_writer q tr1) as [p1|] eqn:E1; simpl in Hw.
    + injection Hw as <-. destruct (IH1 p1 eq_refl) as (lab' & Hl & Ho). by exists lab'.
    + destruct (last_writer q tr0) as [p0|] eqn:E0; simpl in Hw; [|done].
      injection Hw as <-. destruct (IH0 p0 eq_refl) as (lab' & Hl & Ho). by exists lab'.
  - rewrite last_writer_shift in Hw. destruct (last_writer q tr) as [p'|] eqn:E; simpl in Hw; [|done].
    injection Hw as <-. destruct (IH p' eq_refl) as (lab' & Hl & Ho). exists lab'. split; [|done].
    unfold label_at in *. simpl. by rewrite Hk.
Qed.

Lemma Pos_eta ρ : MkPos (pos_region ρ) (pos_path ρ) = ρ.
Proof. by destruct ρ. Qed.

(** ** The three updates, key by key *)

Section ops.
  Context {DD : Decls} {Θ : Theta}.

  Lemma start_defined A R L τ : Θ !! R = Some τ → is_Some (a_start DD Θ A R L).
  Proof. intros H. unfold a_start. rewrite H. by eexists. Qed.

  Lemma start_own A R L A0 q :
    a_start DD Θ A R L = Some A0 → region_set DD Θ R q = true → obs_at DD Θ A0 q = Some (OLoc (MkLoc L q)).
  Proof.
    intros Hs Hq. unfold region_set in Hq. apply bool_decide_eq_true in Hq as [HR Hp]. destruct q as [R' π].
    simpl in *. subst R'. apply observe_spec. apply (a_start_observe A R L A0 π _ Hs). split; [done|done].
  Qed.

  Lemma start_off A R L A0 q :
    a_start DD Θ A R L = Some A0 → region_set DD Θ R q = false → obs_at DD Θ A0 q = obs_at DD Θ A q.
  Proof.
    intros Hs Hq. unfold region_set in Hq. apply bool_decide_eq_false in Hq. destruct q as [R' π]. simpl in *.
    apply obs_eq_of_iff. simpl. intros o. destruct (decide (R' = R)) as [->|Hne].
    - rewrite (a_start_observe A R L A0 π o Hs). split.
      + intros [Hp _]. exfalso. by apply Hq.
      + intros (τR & HΘ & Hp & _). exfalso. apply Hq. split; [done|]. by exists τR.
    - by apply (a_start_other A R L A0 R' π o Hs).
  Qed.

  Lemma point_defined A R π L l : Observe DD Θ A R π (OLoc l) → is_Some (a_point DD Θ A R π L).
  Proof.
    intros (τR & f & L' & HΘ & Hp & Ha & _)%Observe_loc_iff. eexists. apply a_point_Some. by exists τR, f.
  Qed.

  Lemma point_own A R π L A0 : a_point DD Θ A R π L = Some A0 → obs_at DD Θ A0 (MkPos R π) = Some (OLoc (MkLoc L (MkPos R π))).
  Proof. intros H. apply observe_spec. by apply (a_point_observe_at A R π L A0). Qed.

  Lemma point_off A R π L A0 q : a_point DD Θ A R π L = Some A0 → q ≠ MkPos R π → obs_at DD Θ A0 q = obs_at DD Θ A q.
  Proof.
    intros H Hq. destruct q as [R' π']. apply obs_eq_of_iff. simpl. intros o.
    destruct (decide (R' = R)) as [->|Hne].
    - apply (a_point_observe_ne A R π L A0 π' o H). intros ->. done.
    - by apply (a_point_other A R π L A0 R' π' o H).
  Qed.

  Lemma desc_defined A R π L l : Observe DD Θ A R π (OLoc l) → is_Some (a_desc DD Θ A R π L).
  Proof.
    intros (τR & f & L' & HΘ & Hp & Ha & _)%Observe_loc_iff. eexists. apply a_desc_Some. by exists τR, f.
  Qed.

  Lemma desc_own A ρ L A0 q :
    a_desc DD Θ A (pos_region ρ) (pos_path ρ) L = Some A0 → desc_set DD Θ ρ q = true →
    obs_at DD Θ A0 q = Some (OLoc (MkLoc L q)).
  Proof.
    intros H Hq. unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [HR (τR & HΘ & Hd)].
    destruct q as [R' π']. simpl in *. subst R'. apply observe_spec.
    apply (a_desc_observe_in A (pos_region ρ) (pos_path ρ) L A0 π' H). by rewrite HΘ.
  Qed.

  Lemma desc_off A ρ L A0 q :
    a_desc DD Θ A (pos_region ρ) (pos_path ρ) L = Some A0 → desc_set DD Θ ρ q = false →
    obs_at DD Θ A0 q = obs_at DD Θ A q.
  Proof.
    intros H Hq. unfold desc_set in Hq. apply bool_decide_eq_false in Hq. destruct q as [R' π']. simpl in *.
    apply obs_eq_of_iff. simpl. intros o. destruct (decide (R' = pos_region ρ)) as [->|Hne].
    - apply (a_desc_observe_out A (pos_region ρ) (pos_path ρ) L A0 π' o H).
      destruct (Θ !! pos_region ρ) as [τR|] eqn:HΘ; simpl.
      + intros Hd. apply Hq. split; [done|]. by exists τR.
      + apply a_desc_Some in H as (τR & _ & HΘ' & _). congruence.
    - by apply (a_desc_other A (pos_region ρ) (pos_path ρ) L A0 R' π' o H).
  Qed.

  (** Region insertion is defined exactly at a region the input does not
      key; where both are defined, two insertions install [φ] alike at
      every position of the region. *)
  Lemma insert_defined A R : is_Some (a_insert A R) ↔ A !! R = None.
  Proof.
    split; [intros [A' HA]; apply a_insert_Some in HA as [? _]; done|]. intros H. eexists. apply a_insert_Some. by split.
  Qed.

  Lemma insert_fixed A A1 R A' A1' π :
    a_insert A R = Some A' → a_insert A1 R = Some A1' →
    observe DD Θ A' R π = observe DD Θ A1' R π ∧
    (∀ τR, Θ !! R = Some τR → PathOf DD τR π → observe DD Θ A' R π = Some OPhi).
  Proof.
    intros H1 H2. apply a_insert_Some in H1 as [_ ->], H2 as [_ ->]. unfold observe. rewrite !lookup_insert.
    split; [done|]. intros τR HΘ Hp. rewrite HΘ. simpl. by rewrite decide_True.
  Qed.
End ops.

(** ** lem:write-fixed *)

Ltac not_writer Hw :=
  exfalso; unfold writer_rule, prefix_rule in Hw; simpl in Hw;
  repeat match type of Hw with _ ∨ _ => destruct Hw as [Hw|Hw] end; discriminate.

Section lem_write_fixed.
  Context {DD : Decls} {FD : list FunDecl}.

  Ltac bad H := unfold RuleConcl in H; simpl in H; contradiction.

  (** At an own-write key the rule-local update is defined and installs
      the location of the rule's bound or destination atom there,
      descendant writes including the position itself. *)
  Theorem installed_own lab q :
    RuleConcl DD FD lab → writer_rule (rule_name (lrule lab)) → OwnWrite DD lab q →
    ∃ L, writer_atom lab = Some L ∧ installed DD lab q = Some (OLoc (MkLoc L q)).
  Proof.
    intros Hr Hw Ho. destruct lab as [r J].
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R L]; try not_writer Hw;
      (destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]| | |]; try bad Hr); unfold installed, writer_atom, local_update; simpl.
    - destruct e as [| |K l args| | | |]; try bad Hr. unfold RuleConcl, Rule_Data in Hr. simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp1 & Hp0 & _).
      assert (Hobs : ∃ l', Observe DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (OLoc l')).
      { destruct (Nat.eq_dec (length args - num_factored τs (lty_ty t)) 0) as [Hg|Hg].
        - destruct (Hp0 Hg) as (a & _ & Ho' & _). by eexists.
        - destruct (Hp1 ltac:(lia)) as (a & _ & Ho'). by eexists. }
      destruct Hobs as [l' Hobs]. destruct (desc_defined (Θ := Θ) A _ _ (loc_atom l) _ Hobs) as [A0 HA0].
      rewrite HA0. simpl. exists (loc_atom l). split; [done|].
      apply (desc_own A (loc_pos l) (loc_atom l) A0 q HA0).
      eapply (OwnWrite_two_l DD); [|exact Ho]; reflexivity.
    - destruct e as [| | | |l [R τ| | |] e0| |]; try bad Hr. unfold RuleConcl, Rule_Start in Hr. simpl in Hr.
      destruct Hr as (_ & _ & HΘ & _). destruct (start_defined (DD := DD) A R (loc_atom l) τ HΘ) as [A0 HA0].
      rewrite HA0. simpl. exists (loc_atom l). split; [done|].
      apply (start_own A R (loc_atom l) A0 q HA0).
      eapply (OwnWrite_two_l DD); [|exact Ho]; reflexivity.
    - destruct e as [| | | |l [|l' K| |] e0| |]; try bad Hr. unfold RuleConcl, Rule_Tags in Hr. simpl in Hr.
      destruct Hr as (_ & Hobs & _). destruct (desc_defined (Θ := Θ) A _ _ (loc_atom l) _ Hobs) as [A0 HA0].
      rewrite HA0. simpl. exists (loc_atom l). split; [done|].
      apply (desc_own A (loc_pos l) (loc_atom l) A0 q HA0).
      eapply (OwnWrite_two_l DD); [|exact Ho]; reflexivity.
    - destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try bad Hr. unfold RuleConcl, Rule_Field in Hr. simpl in Hr.
      destruct Hr as (_ & _ & Hobs & _). destruct (point_defined (Θ := Θ) A _ _ (loc_atom l) _ Hobs) as [A0 HA0].
      rewrite HA0. simpl. exists (loc_atom l). split; [done|].
      assert (Hq : bool_decide (q = loc_pos l) = true)
        by (eapply (OwnWrite_two_l DD _ _ (λ q', bool_decide (q' = loc_pos l)) q); [|exact Ho]; reflexivity).
      apply bool_decide_eq_true in Hq as ->. destruct (loc_pos l) as [Rl πl]. by apply point_own with A.
    - destruct e as [| | | |l [| |t'|] e0| |]; try bad Hr. unfold RuleConcl, Rule_After in Hr. simpl in Hr.
      destruct Hr as (_ & Hobs & _). destruct (desc_defined (Θ := Θ) A _ _ (loc_atom l) _ Hobs) as [A0 HA0].
      rewrite HA0. simpl. exists (loc_atom l). split; [done|].
      apply (desc_own A (loc_pos l) (loc_atom l) A0 q HA0).
      eapply (OwnWrite_two_l DD); [|exact Ho]; reflexivity.
  Qed.

  (** Off its write set the rule-local update keeps the input's
      observation, undefinedness included. *)
  Theorem local_update_off lab A A0 q :
    jin (lconcl lab) = Some A → local_update DD lab = Some A0 → ¬ OwnWrite DD lab q →
    obs_at DD (judg_theta (lconcl lab)) A0 q = obs_at DD (judg_theta (lconcl lab)) A q.
  Proof.
    intros Hin Hl Ho. destruct lab as [r J]. destruct J as [[Θ G [A' N U] e t Ω']| | |];
      unfold local_update in Hl; simpl in Hl; try (destruct r; discriminate). simpl in Hin. injection Hin as <-. simpl.
    destruct r; try discriminate.
    - destruct e as [| |K l args| | | |]; try discriminate.
      apply (desc_off A' (loc_pos l) (loc_atom l) A0 q Hl). apply not_true_iff_false. intros Hq. apply Ho.
      by eapply (OwnWrite_two_r DD _ (loc_pos l)).
    - destruct e as [| | | |l [R τ| | |] e0| |]; try discriminate.
      apply (start_off A' R (loc_atom l) A0 q Hl). apply not_true_iff_false. intros Hq. apply Ho.
      by eapply (OwnWrite_two_r DD _ (MkPos R [])).
    - destruct e as [| | | |l le e0| |]; try discriminate.
      apply (desc_off A' (loc_pos l) (loc_atom l) A0 q Hl). apply not_true_iff_false. intros Hq. apply Ho.
      by eapply (OwnWrite_two_r DD _ (loc_pos l)).
    - destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try discriminate.
      apply (point_off A' _ _ (loc_atom l) A0 q Hl). rewrite Pos_eta. intros ->. apply Ho.
      apply (OwnWrite_two_r DD _ (loc_pos l) (λ q', bool_decide (q' = loc_pos l))); [reflexivity|].
      by apply bool_decide_eq_true.
    - destruct e as [| | | |l le e0| |]; try discriminate.
      apply (desc_off A' (loc_pos l) (loc_atom l) A0 q Hl). apply not_true_iff_false. intros Hq. apply Ho.
      by eapply (OwnWrite_two_r DD _ (loc_pos l)).
  Qed.

  (** The source's sharing condition: the same rule tag, and every
      component of the two judgments but their allocation environments. *)
  Definition SameButA (lab1 lab2 : TLabel) : Prop :=
    lrule lab1 = lrule lab2 ∧
    ∃ j1 j2, lconcl lab1 = JExp j1 ∧ lconcl lab2 = JExp j2 ∧
      ej_theta j1 = ej_theta j2 ∧ ej_ty j1 = ej_ty j2 ∧
      ac_N (ej_in j1) = ac_N (ej_in j2) ∧ ac_U (ej_in j1) = ac_U (ej_in j2) ∧
      ej_e j1 = ej_e j2 ∧ ej_t j1 = ej_t j2 ∧
      ac_N (ej_out j1) = ac_N (ej_out j2) ∧ ac_U (ej_out j1) = ac_U (ej_out j2).

  (** A weaker condition suffices: the same rule tag, [Θ] and subject. *)
  Definition SameWriter (lab1 lab2 : TLabel) : Prop :=
    lrule lab1 = lrule lab2 ∧
    ∃ j1 j2, lconcl lab1 = JExp j1 ∧ lconcl lab2 = JExp j2 ∧ ej_theta j1 = ej_theta j2 ∧ ej_e j1 = ej_e j2.

  Lemma SameButA_writer lab1 lab2 : SameButA lab1 lab2 → SameWriter lab1 lab2.
  Proof. intros [Hr (j1 & j2 & H1 & H2 & HΘ & _ & _ & _ & He & _)]. split; [done|]. by exists j1, j2. Qed.

  Lemma SameWriter_own lab1 lab2 q :
    SameWriter lab1 lab2 → writer_rule (rule_name (lrule lab1)) → OwnWrite DD lab1 q ↔ OwnWrite DD lab2 q.
  Proof.
    intros [Hr (j1 & j2 & H1 & H2 & HΘ & He)] Hw. destruct lab1 as [r1 J1], lab2 as [r2 J2]. simpl in *. subst.
    unfold OwnWrite, own_block. simpl. rewrite HΘ, He.
    destruct r2; try not_writer Hw; done.
  Qed.

  Lemma SameWriter_atom lab1 lab2 : SameWriter lab1 lab2 → writer_atom lab1 = writer_atom lab2.
  Proof.
    intros [Hr (j1 & j2 & H1 & H2 & HΘ & He)]. destruct lab1 as [r1 J1], lab2 as [r2 J2]. simpl in *. subst.
    unfold writer_atom. simpl. by rewrite He.
  Qed.

  Theorem write_fixed_writer lab1 lab2 q :
    SameWriter lab1 lab2 → RuleConcl DD FD lab1 → RuleConcl DD FD lab2 →
    writer_rule (rule_name (lrule lab1)) → OwnWrite DD lab1 q →
    ∃ o, installed DD lab1 q = Some o ∧ installed DD lab2 q = Some o.
  Proof.
    intros Hs Hr1 Hr2 Hw Ho.
    destruct (installed_own lab1 q Hr1 Hw Ho) as (L1 & HL1 & Hi1).
    assert (Hw2 : writer_rule (rule_name (lrule lab2))) by (destruct Hs as [<- _]; done).
    destruct (installed_own lab2 q Hr2 Hw2 (proj1 (SameWriter_own lab1 lab2 q Hs Hw) Ho)) as (L2 & HL2 & Hi2).
    rewrite (SameWriter_atom lab1 lab2 Hs), HL2 in HL1. injection HL1 as ->. by eexists.
  Qed.

  (** lem:write-fixed, with the source's sharing condition. The two input
      environments are arbitrary. (The instances' lookup values are fixed
      by the shared subject and rule data, so they agree.) *)
  Theorem lem_write_fixed lab1 lab2 q :
    SameButA lab1 lab2 → RuleConcl DD FD lab1 → RuleConcl DD FD lab2 →
    writer_rule (rule_name (lrule lab1)) → OwnWrite DD lab1 q →
    ∃ o, installed DD lab1 q = Some o ∧ installed DD lab2 q = Some o.
  Proof. intros Hs. by apply write_fixed_writer, SameButA_writer. Qed.
End lem_write_fixed.

(** ** What each trace row's rule asks of its node: inputs, outputs, [Θ] *)

Lemma ExpPrem_theta Θ PG PA PN PU e t PO c : ExpPrem Θ PG PA PN PU e t PO c → judg_theta c = Θ.
Proof. intros (G & Ac & Nc & Uc & Oc & -> & _)%ExpPrem_inv. done. Qed.

Lemma PatPrem_theta Θ s PG PA PN PU p t PO c : PatPrem Θ s PG PA PN PU p t PO c → judg_theta c = Θ.
Proof. intros (G & Ac & Nc & Uc & Oc & -> & _)%PatPrem_inv. done. Qed.

Section io.
  Context {DD : Decls} {FD : list FunDecl}.

  Ltac bad Hv := apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.
  Ltac names H := exfalso; unfold leaf_rule, prefix_rule in H; simpl in H;
    repeat match type of H with _ ∨ _ => destruct H as [H|H] end; discriminate.

  Lemma io_leaf lab ks A A' :
    TValid DD FD (RNode lab ks) → (rule_name (lrule lab) = NVarR ∨ rule_name (lrule lab) = NConcLocR ∨
      rule_name (lrule lab) = NAppR) →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' → AEnvEq A' A.
  Proof.
    intros Hv Hn Hin Hout. destruct lab as [r J].
    destruct J as [[Θ [Γ Σ C] [A0 N U] e t [A0' N' U']]|[Θ s G Ω p t Ω']|j|j]; simpl in Hin, Hout; try discriminate;
      injection Hin as <-; injection Hout as <-.
    - destruct r; try names Hn.
      + apply adequacy_Var in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & HO & _). done.
      + apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & HO & _). done.
      + destruct e as [|f locs args| | | | |]; try bad Hv. apply adequacy_App in Hv as (Hr & _). simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _). done.
    - destruct r; try names Hn; bad Hv.
  Qed.

  Lemma io_data lab ks A A' :
    TValid DD FD (RNode lab ks) → rule_name (lrule lab) = NDataR →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' → opt_rel AEnvEq (local_update DD lab) (Some A').
  Proof.
    intros Hv Hn Hin Hout. destruct lab as [r J]. destruct r; try discriminate.
    destruct J as [[Θ [Γ Σ C] [A0 N U] e t [A0' N' U']]|[Θ s G Ω p t Ω']|j|j]; simpl in Hin, Hout; try discriminate;
      try bad Hv. injection Hin as <-; injection Hout as <-.
    destruct e as [| |K l args| | | |]; try bad Hv. apply adequacy_Data in Hv as (Hr & _). unfold Rule_Data in Hr.
    simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _).
    unfold local_update. simpl. done.
  Qed.

  Lemma io_prefix lab k A A' :
    TValid DD FD (RNode lab [k]) → prefix_rule (rule_name (lrule lab)) →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' →
    TValid DD FD k ∧ judg_theta (tconcl k) = judg_theta (lconcl lab) ∧
    ∃ Ac Ak, jin (tconcl k) = Some Ac ∧ opt_rel AEnvEq (local_update DD lab) (Some Ac) ∧
      jout (tconcl k) = Some Ak ∧ AEnvEq Ak A'.
  Proof.
    intros Hv Hn Hin Hout. destruct lab as [r J].
    destruct J as [[Θ [Γ Σ C] [A0 N U] e t Ω']|[Θ s G Ω p t Ω']|j|j]; simpl in Hin, Hout; try discriminate;
      [|destruct r; try names Hn; bad Hv]. injection Hin as <-; injection Hout as <-.
    destruct r; try names Hn.
    - destruct e as [| | | |l [R τ| | |] e0| |]; try bad Hv.
      apply adequacy_Start in Hv as (_ & k' & [= <-] & Hk & H0). split; [done|]. split; [by eapply ExpPrem_theta|].
      apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO). exists Ac, (ac_A Oc). split_and!; try done.
      symmetry; apply HO.
    - destruct e as [| | | |l le e0| |]; try bad Hv. destruct le as [|l' K| |]; try bad Hv.
      apply adequacy_Tags in Hv as (_ & k' & [= <-] & Hk & H0). split; [done|]. split; [by eapply ExpPrem_theta|].
      apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO). exists Ac, (ac_A Oc). split_and!; try done.
      symmetry; apply HO.
    - destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try bad Hv.
      apply adequacy_Field in Hv as (_ & k' & [= <-] & Hk & H0). split; [done|]. split; [by eapply ExpPrem_theta|].
      apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO). exists Ac, (ac_A Oc). split_and!; try done.
      symmetry; apply HO.
    - destruct e as [| | | |l le e0| |]; try bad Hv. destruct le as [| |t'|]; try bad Hv.
      apply adequacy_After in Hv as (_ & k' & [= <-] & Hk & H0). split; [done|]. split; [by eapply ExpPrem_theta|].
      apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO). exists Ac, (ac_A Oc). split_and!; try done.
      symmetry; apply HO.
  Qed.

  Lemma io_pattern lab k A A' :
    TValid DD FD (RNode lab [k]) → rule_name (lrule lab) = NPatternR →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' →
    TValid DD FD k ∧ judg_theta (tconcl k) = judg_theta (lconcl lab) ∧
    ∃ Ac Ak, jin (tconcl k) = Some Ac ∧ AEnvEq A Ac ∧ jout (tconcl k) = Some Ak ∧ AEnvEq Ak A'.
  Proof.
    intros Hv Hn Hin Hout. destruct lab as [r J]. destruct r; try discriminate.
    destruct J as [j|[Θ s [Γ Σ C] [A0 N U] [K bs e] t Ω']|j|j]; simpl in Hin, Hout; try discriminate; try bad Hv.
    injection Hin as <-; injection Hout as <-.
    apply adequacy_Pattern in Hv as (_ & k' & [= <-] & Hk & H0). split; [done|]. split; [by eapply ExpPrem_theta|].
    apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO). exists Ac, (ac_A Oc). split_and!; try done. symmetry; apply HO.
  Qed.

  Lemma io_letregion lab k R A A' :
    TValid DD FD (RNode lab [k]) → rule_name (lrule lab) = NLetRegionR → letregion_of lab = Some R →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' →
    TValid DD FD k ∧ judg_theta (lconcl lab) !! R = None ∧
    (∀ R', R' ≠ R → judg_theta (tconcl k) !! R' = judg_theta (lconcl lab) !! R') ∧
    ∃ Ac Ak, jin (tconcl k) = Some Ac ∧ AEnvEq Ac (<[R := Unstarted]> A) ∧
      jout (tconcl k) = Some Ak ∧ AEnvEq A' (delete R Ak).
  Proof.
    intros Hv Hn HR Hin Hout. destruct lab as [r J]. destruct r as [| | | | | | | | | | |A2 U2| |]; try discriminate.
    destruct J as [[Θ G [A0 N U] e t [A0' N' U']]|j|j|j]; simpl in Hin, Hout; try discriminate; try bad Hv.
    injection Hin as <-; injection Hout as <-. unfold letregion_of in HR. simpl in HR.
    destruct e as [| | | | |R' τa e0|]; try discriminate. injection HR as ->.
    apply adequacy_LetRegion in Hv as (Hr & k' & [= <-] & Hk & H0). unfold Rule_LetRegion in Hr. simpl in Hr.
    destruct Hr as (HΘ & _ & _ & _ & _ & HAout & _). split; [done|]. split; [done|].
    pose proof (ExpPrem_theta _ _ _ _ _ _ _ _ _ H0) as Hth. split.
    { intros R' Hne. rewrite Hth. simpl. by rewrite lookup_insert_ne. }
    apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO). apply insert_cases in HA as [_ HAc].
    exists Ac, (ac_A Oc). split_and!; try done. rewrite HAout. unfold a_remove. apply AEnvEq_delete.
    symmetry. apply HO.
  Qed.

  Lemma io_let lab k0 k1 A A' :
    TValid DD FD (RNode lab [k0; k1]) → rule_name (lrule lab) = NLetR →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' →
    TValid DD FD k0 ∧ TValid DD FD k1 ∧
    judg_theta (tconcl k0) = judg_theta (lconcl lab) ∧ judg_theta (tconcl k1) = judg_theta (lconcl lab) ∧
    ∃ A0 M0 M1 A1, jin (tconcl k0) = Some A0 ∧ AEnvEq A A0 ∧ jout (tconcl k0) = Some M0 ∧
      jin (tconcl k1) = Some M1 ∧ AEnvEq M0 M1 ∧ jout (tconcl k1) = Some A1 ∧ AEnvEq A1 A'.
  Proof.
    intros Hv Hn Hin Hout. destruct lab as [r J]. destruct r as [| | | |mid| | | | | | | | |]; try discriminate.
    destruct J as [[Θ [Γ Σ C] [A0 N U] e t Ω']|j|j|j]; simpl in Hin, Hout; try discriminate; try bad Hv.
    injection Hin as <-; injection Hout as <-.
    destruct e as [| | |x t1 e1 e2| | |]; try bad Hv.
    apply adequacy_Let in Hv as (k0' & k1' & [= <- <-] & Hk0 & Hk1 & H0 & H1).
    split_and!; [done|done|by eapply ExpPrem_theta|by eapply ExpPrem_theta|].
    apply ExpPrem_io in H0 as (Ac0 & Oc0 & Hi0 & HA0 & Ho0 & HO0).
    apply ExpPrem_io in H1 as (Ac1 & Oc1 & Hi1 & HA1 & Ho1 & HO1).
    exists Ac0, (ac_A Oc0), Ac1, (ac_A Oc1). split_and!; try done.
    - destruct HO0 as [HM0 _]. simpl in *. rewrite <-HM0. done.
    - destruct HO1 as [HM1 _]. by symmetry.
  Qed.

  Lemma io_case lab ks i k A A' :
    TValid DD FD (RNode lab ks) → rule_name (lrule lab) = NCaseR → 1 ≤ i → ks !! i = Some k →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' →
    TValid DD FD k ∧ judg_theta (tconcl k) = judg_theta (lconcl lab) ∧
    ∃ Ac Ak, jin (tconcl k) = Some Ac ∧ AEnvEq A Ac ∧ jout (tconcl k) = Some Ak ∧ AEnvEq Ak A'.
  Proof.
    intros Hv Hn Hi Hk Hin Hout. destruct lab as [r J]. destruct r as [| | | | | |sc| | | | | | |]; try discriminate.
    destruct J as [[Θ G [A0 N U] e t Ω']|j|j|j]; simpl in Hin, Hout; try discriminate; try bad Hv.
    injection Hin as <-; injection Hout as <-.
    destruct e as [| | | | | |v pats]; try bad Hv.
    apply adequacy_Case in Hv as (_ & Hlen & _ & Hl).
    destruct i as [|i]; [lia|].
    destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
    destruct (Hl i p k Hp Hk) as [Hvk Hc]. split; [done|]. split; [by eapply PatPrem_theta|].
    apply PatPrem_io in Hc as (Ac & Oc & Hi' & HA & Ho & HO). exists Ac, (ac_A Oc). split_and!; try done. symmetry; apply HO.
  Qed.
End io.

Lemma tconcl_node lab ks : tconcl (RNode lab ks) = lconcl lab.
Proof. done. Qed.

Lemma jin_of_jout J A' : jout J = Some A' → ∃ A, jin J = Some A.
Proof. destruct J; simpl; try discriminate; intros _; by eexists. Qed.

Lemma ExpClause_of_jin J A : jin J = Some A → ExpClause J.
Proof. by destruct J. Qed.

(** Only the writing rules have write blocks: T-App is read-only. *)
Lemma OwnWrite_writer DD lab q : OwnWrite DD lab q → writer_rule (rule_name (lrule lab)).
Proof.
  unfold OwnWrite, own_block, writer_rule, prefix_rule. intros (w & Hw & _).
  destruct lab as [r J]. simpl in *.
  destruct r; destruct J as [j|j|j|j]; simpl in Hw; try (by apply not_elem_of_nil in Hw); auto;
    try (apply elem_of_list_singleton in Hw; discriminate).
Qed.

(** ** Preservation along a trace that does not write a key *)

Section silent.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Reads of [q] are allowed; observations are compared as options, so
      a key undefined on input is undefined on output. *)
  Theorem trace_silent t tr q :
    TValid DD FD t → IsTrace DD t tr → ¬ writes q tr →
    ∀ A A', jin (tconcl t) = Some A → jout (tconcl t) = Some A' →
    obs_at DD (judg_theta (tconcl t)) A q = obs_at DD (judg_theta (tconcl t)) A' q.
  Proof.
    intros Hv Ht. revert Hv. induction Ht as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH
      |lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1|lab ks i k tr Hp Hi Hk _ IH]; intros Hv Hw A A' Hin Hout;
      rewrite !tconcl_node in Hin, Hout |- *.
    - destruct Hl as [Hn|[Hn|[Hn|Hn]]].
      + symmetry. apply obs_proper. eapply io_leaf; [exact Hv|by left|done|done].
      + symmetry. apply obs_proper. eapply io_leaf; [exact Hv|by right; left|done|done].
      + symmetry. apply obs_proper. eapply io_leaf; [exact Hv|by right; right|done|done].
      + pose proof (io_data lab ks A A' Hv Hn Hin Hout) as HA.
        destruct (local_update DD lab) as [A0|] eqn:E; [|done]. simpl in HA.
        rewrite <-(local_update_off lab A A0 q Hin E); [by apply obs_proper|]. rewrite <-writes_own. done.
    - rewrite writes_app in Hw.
      destruct (io_prefix lab k A A' Hv Hp Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      destruct (local_update DD lab) as [A0|] eqn:E; [|done]. simpl in HA.
      rewrite <-(local_update_off lab A A0 q Hin E) by (rewrite <-writes_own; tauto).
      rewrite (obs_proper _ _ _ q HA), <-Hth, (IH Hk ltac:(tauto) Ac Ak Hi Ho), Hth. by apply obs_proper.
    - destruct (io_pattern lab k A A' Hv Hp Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      rewrite (obs_proper _ _ _ q HA), <-Hth, (IH Hk Hw Ac Ak Hi Ho), Hth. by apply obs_proper.
    - destruct (io_letregion lab k R A A' Hv Hp HR Hin Hout) as (Hk & HΘ & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      destruct (decide (pos_region q = R)) as [HqR|HqR].
      + (* at the bound region: the node's [Θ] has no entry, both sides are undefined *)
        rewrite !obs_theta_none; [done| |]; by rewrite HqR.
      + rewrite writes_erase in Hw by done.
        rewrite <-(obs_insert_ne _ A R Unstarted q HqR), <-(obs_proper _ _ _ q HA).
        rewrite (obs_proper _ _ _ q HAk), obs_delete_ne by done.
        rewrite !(obs_theta_agree (judg_theta (lconcl lab)) (judg_theta (tconcl k))) by (symmetry; by apply Hth).
        by apply (IH Hk Hw).
    - rewrite writes_app in Hw.
      destruct (io_let lab k0 k1 A A' Hv Hp Hin Hout)
        as (Hk0 & Hk1 & Hth0 & Hth1 & A0 & M0 & M1 & A1 & Hi0 & HA0 & Ho0 & Hi1 & HM & Ho1 & HA1).
      rewrite (obs_proper _ _ _ q HA0), <-Hth0, (IH0 Hk0 ltac:(tauto) A0 M0 Hi0 Ho0), Hth0.
      rewrite (obs_proper _ _ _ q HM), <-Hth1, (IH1 Hk1 ltac:(tauto) M1 A1 Hi1 Ho1), Hth1. by apply obs_proper.
    - destruct (io_case lab ks i k A A' Hv Hp Hi Hk Hin Hout) as (Hvk & Hth & Ac & Ak & Hi' & HA & Ho & HAk).
      rewrite (obs_proper _ _ _ q HA), <-Hth, (IH Hvk Hw Ac Ak Hi' Ho), Hth. by apply obs_proper.
  Qed.

  (** Only clause [κ] need be clause-complete. *)
  Theorem silent_clause_one lab ks κ k q A A' :
    TValid DD FD (RNode lab ks) → rule_name (lrule lab) = NCaseR →
    1 ≤ κ → ks !! κ = Some k → ClauseComplete k → ¬ W DD k q →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' →
    obs_at DD (judg_theta (lconcl lab)) A q = obs_at DD (judg_theta (lconcl lab)) A' q.
  Proof.
    intros Hv Hn Hi Hk Hcc HW Hin Hout.
    destruct (io_case lab ks κ k A A' Hv Hn Hi Hk Hin Hout) as (Hvk & Hth & Ac & Ak & Hi' & HA & Ho & HAk).
    destruct (traces_nonempty (FD := FD) k Hvk Hcc (ExpClause_of_jin _ _ Hi')) as [tr Htr].
    assert (Hw : ¬ writes q tr) by (intros Hq; apply HW; by exists tr).
    rewrite (obs_proper _ _ _ q HA), <-Hth, (trace_silent k tr q Hvk Htr Hw Ac Ak Hi' Ho), Hth. by apply obs_proper.
  Qed.

  (** lem:silent-clause, with the source's hypotheses: a valid T-Case
      node whose clauses are clause-complete, and a clause [κ] whose [W]
      lacks [q]. The node's shared input and output agree at [q], both
      defined or both undefined. *)
  Theorem lem_silent_clause lab ks κ k q A A' :
    TValid DD FD (RNode lab ks) → rule_name (lrule lab) = NCaseR →
    (∀ i ki, 1 ≤ i → ks !! i = Some ki → ClauseComplete ki) →
    1 ≤ κ → ks !! κ = Some k → ¬ W DD k q →
    jin (lconcl lab) = Some A → jout (lconcl lab) = Some A' →
    obs_at DD (judg_theta (lconcl lab)) A q = obs_at DD (judg_theta (lconcl lab)) A' q.
  Proof. intros Hv Hn Hcc Hi Hk. apply (silent_clause_one lab ks κ k); try done. by apply (Hcc κ). Qed.
End silent.

(** ** lem:trace-last-write *)

Section last_write.
  Context {DD : Decls} {FD : list FunDecl}.

  (** On a witnessed trace of a valid derivation, the output observation
      at a written key is defined and is what the last writer's own update
      installs there. Later reads of [q] are allowed; no clause
      completeness, finite block or [⊢data] is needed. *)
  Theorem lem_trace_last_write_core t wtr q p A' :
    TValid DD FD t → IsWTrace DD t wtr → last_writer q wtr = Some p → jout (tconcl t) = Some A' →
    ∃ lab o, label_at t p = Some lab ∧ installed DD lab q = Some o ∧
      obs_at DD (judg_theta (tconcl t)) A' q = Some o.
  Proof.
    intros Hv Ht. revert p A' Hv.
    induction Ht as [lab ks Hl|lab k tr Hp Hkt IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH
      |lab k0 k1 tr0 tr1 Hp _ IH0 Hk1t IH1|lab ks i k tr Hp Hi Hk _ IH]; intros p A' Hv Hw Hout;
      rewrite !tconcl_node in Hout |- *; destruct (jin_of_jout _ _ Hout) as [A Hin].
    - (* a leaf: its own write, at T-DataConstructor *)
      apply last_writer_own in Hw as [-> Ho].
      assert (Hn : rule_name (lrule lab) = NDataR).
      { pose proof (OwnWrite_writer _ _ _ Ho) as Hwr. unfold writer_rule, prefix_rule, leaf_rule in *.
        destruct Hl as [H|[H|[H|H]]]; rewrite H in Hwr; [| | |done];
          repeat match type of Hwr with _ ∨ _ => destruct Hwr as [Hwr|Hwr] end; discriminate. }
      pose proof (io_data lab ks A A' Hv Hn Hin Hout) as HA.
      apply TValid_node in Hv as [[Hr _] _].
      destruct (installed_own (FD := FD) lab q Hr ltac:(by right) Ho) as (L & _ & Hi).
      exists lab, (OLoc (MkLoc L q)). split_and!; [done|done|].
      unfold installed in Hi. destruct (local_update DD lab) as [A0|]; [|done]. simpl in HA, Hi.
      by rewrite <-(obs_proper _ _ _ q HA).
    - destruct (io_prefix lab k A A' Hv Hp Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      rewrite last_writer_app, last_writer_shift in Hw.
      destruct (last_writer q tr) as [p'|] eqn:E; simpl in Hw.
      + (* a later write, in the continuation *)
        injection Hw as <-. destruct (IH p' Ak Hk eq_refl Ho) as (lab' & o & Hl & Hi' & Hobs).
        exists lab', o. split_and!; [done|done|]. rewrite <-(obs_proper _ _ _ q HAk), <-Hth. done.
      + (* the node's own write; the continuation writes no [q] again *)
        apply last_writer_own in Hw as [-> Ho'].
        pose proof Hv as Hv'. apply TValid_node in Hv' as [[Hr _] _].
        destruct (installed_own (FD := FD) lab q Hr ltac:(by left) Ho') as (L & _ & Hinst).
        exists lab, (OLoc (MkLoc L q)). split_and!; [done|done|].
        apply last_writer_None in E. pose proof (IsWTrace_forget k tr Hkt) as Htr.
        pose proof (trace_silent (FD := FD) k _ q Hk Htr E Ac Ak Hi Ho) as Hs.
        unfold installed in Hinst. destruct (local_update DD lab) as [A0|]; [|done]. simpl in HA, Hinst.
        rewrite <-(obs_proper _ _ _ q HAk), <-Hth, <-Hs, Hth, <-(obs_proper _ _ _ q HA). done.
    - destruct (io_pattern lab k A A' Hv Hp Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      rewrite last_writer_shift in Hw. destruct (last_writer q tr) as [p'|] eqn:E; simpl in Hw; [|done].
      injection Hw as <-. destruct (IH p' Ak Hk eq_refl Ho) as (lab' & o & Hl & Hi' & Hobs).
      exists lab', o. split_and!; [done|done|]. rewrite <-(obs_proper _ _ _ q HAk), <-Hth. done.
    - destruct (io_letregion lab k R A A' Hv Hp HR Hin Hout) as (Hk & HΘ & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      rewrite last_writer_erase, last_writer_shift in Hw. destruct (decide (pos_region q = R)) as [|HqR]; [done|].
      destruct (last_writer q tr) as [p'|] eqn:E; simpl in Hw; [|done].
      injection Hw as <-. destruct (IH p' Ak Hk eq_refl Ho) as (lab' & o & Hl & Hi' & Hobs).
      exists lab', o. split_and!; [done|done|].
      (* the surviving key lies outside [R], where the body's [Θ] is the node's *)
      rewrite (obs_proper _ _ _ q HAk), obs_delete_ne by done.
      rewrite (obs_theta_agree _ (judg_theta (tconcl k))); [done|]. symmetry. by apply Hth.
    - destruct (io_let lab k0 k1 A A' Hv Hp Hin Hout)
        as (Hk0 & Hk1 & Hth0 & Hth1 & A0 & M0 & M1 & A1 & Hi0 & HA0 & Ho0 & Hi1 & HM & Ho1 & HA1).
      rewrite last_writer_app, !last_writer_shift in Hw.
      destruct (last_writer q tr1) as [p1|] eqn:E1; simpl in Hw.
      + injection Hw as <-. destruct (IH1 p1 A1 Hk1 eq_refl Ho1) as (lab' & o & Hl & Hi' & Hobs).
        exists lab', o. split_and!; [done|done|]. rewrite <-(obs_proper _ _ _ q HA1), <-Hth1. done.
      + destruct (last_writer q tr0) as [p0|] eqn:E0; simpl in Hw; [|done].
        injection Hw as <-. destruct (IH0 p0 M0 Hk0 eq_refl Ho0) as (lab' & o & Hl & Hi' & Hobs).
        exists lab', o. split_and!; [done|done|].
        (* the second premise writes no [q]: it keeps the first premise's value *)
        apply last_writer_None in E1. pose proof (IsWTrace_forget k1 tr1 Hk1t) as Htr1.
        pose proof (trace_silent (FD := FD) k1 _ q Hk1 Htr1 E1 M1 A1 Hi1 Ho1) as Hs.
        rewrite <-(obs_proper _ _ _ q HA1), <-Hth1, <-Hs, (obs_proper _ _ _ q (symmetry HM)), Hth1, <-Hth0. done.
    - destruct (io_case lab ks i k A A' Hv Hp Hi Hk Hin Hout) as (Hvk & Hth & Ac & Ak & Hi' & HA & Ho & HAk).
      rewrite last_writer_shift in Hw. destruct (last_writer q tr) as [p'|] eqn:E; simpl in Hw; [|done].
      injection Hw as <-. destruct (IH p' Ak Hvk eq_refl Ho) as (lab' & o & Hl & Hi'' & Hobs).
      exists lab', o. split_and!; [|done|].
      + unfold label_at in *. simpl. by rewrite Hk.
      + rewrite <-(obs_proper _ _ _ q HAk), <-Hth. done.
  Qed.

  (** lem:trace-last-write, with the source's hypotheses: [⊢data], a
      valid clause-complete derivation of an expression or clause
      judgment, one of its traces, and a key written on it. Every trace
      has a witness; for every witness, the last write of [q] has an
      origin whose own update fixes the output's value at [q]. ([⊢data]
      and clause-completeness are not used.) *)
  Theorem lem_trace_last_write t tr q :
    WfDecl DD → TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) →
    IsTrace DD t tr → writes q tr →
    ∃ A', jout (tconcl t) = Some A' ∧
      (∃ wtr, IsWTrace DD t wtr ∧ wforget wtr = tr) ∧
      ∀ wtr, IsWTrace DD t wtr → wforget wtr = tr →
        ∃ p lab o, last_writer q wtr = Some p ∧ label_at t p = Some lab ∧ installed DD lab q = Some o ∧
          obs_at DD (judg_theta (tconcl t)) A' q = Some o.
  Proof.
    intros _ Hv _ HE Htr Hq.
    assert (Ho : ∃ A', jout (tconcl t) = Some A') by (destruct (tconcl t); try done; by eexists).
    destruct Ho as [A' Ho]. exists A'. split_and!; [done|by apply IsTrace_witness|].
    intros wtr Hw <-. destruct (proj2 (last_writer_Some q wtr) Hq) as [p Hp].
    destruct (lem_trace_last_write_core t wtr q p A' Hv Hw Hp Ho) as (lab & o & Hl & Hi & Hobs). by exists p, lab, o.
  Qed.
End last_write.
