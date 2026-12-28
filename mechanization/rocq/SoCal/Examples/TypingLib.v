(** * Helpers for the typing examples

    Facts about concrete allocation environments and families, freshness,
    and tactics used by [SoCal.Examples.Typing], [TypingMore],
    [TypingReject] and [TypingCycle]. No typing claim is made here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Examples.Foundations.

Lemma Desc_root DD τR q : Desc DD τR [] q ↔ PathOf DD τR q.
Proof.
  split.
  - intros (τ & πc & Ht & Hp & ->). by apply TypeAt_nil_inv in Ht as ->.
  - intros Hp. exists τR, q. split_and!; [constructor|done|done].
Qed.

(** A family with no entry off [paths(τ_R)], overridden at the root by [L],
    is the constant family [L]. *)
Lemma desc_root_singleton DD Θ R τR f L :
  Θ !! R = Some τR → (∀ π L', f π = Some L' → PathOf DD τR π) →
  opt_rel AEnvEq (a_desc DD Θ {[R := Started f]} R [] L) (Some {[R := Started (fam_const DD τR L)]}).
Proof.
  intros HΘ Hsupp.
  assert (a_desc DD Θ {[R := Started f]} R [] L = Some (<[R := Started (fam_desc DD τR [] L f)]> {[R := Started f]}))
    as -> by (apply a_desc_Some; exists τR, f; split_and!; [done|constructor|apply lookup_singleton|done]).
  simpl. rewrite insert_singleton. intros R'.
  destruct (decide (R' = R)) as [->|Hne]; [rewrite !lookup_singleton|by rewrite !lookup_singleton_ne].
  simpl. intros π. unfold fam_desc, fam_const.
  destruct (decide (Desc DD τR [] π)) as [Hd|Hd], (decide (PathOf DD τR π)) as [Hp|Hp]; try done.
  - exfalso. by apply Hp, Desc_root.
  - exfalso. by apply Hd, Desc_root.
  - destruct (f π) eqn:Hf; [|done]. exfalso. eauto.
Qed.

(** The constant family overridden by its own atom is itself. *)
Lemma desc_const_singleton DD Θ R τR π L :
  Θ !! R = Some τR → PathOf DD τR π →
  opt_rel AEnvEq (a_desc DD Θ {[R := Started (fam_const DD τR L)]} R π L) (Some {[R := Started (fam_const DD τR L)]}).
Proof.
  intros HΘ Hp.
  assert (a_desc DD Θ {[R := Started (fam_const DD τR L)]} R π L =
    Some (<[R := Started (fam_desc DD τR π L (fam_const DD τR L))]> {[R := Started (fam_const DD τR L)]}))
    as -> by (apply a_desc_Some; eexists _, _; split_and!; [done|done|apply lookup_singleton|done]).
  simpl. rewrite insert_singleton. intros R'.
  destruct (decide (R' = R)) as [->|Hne]; [rewrite !lookup_singleton|by rewrite !lookup_singleton_ne].
  simpl. intros π'. unfold fam_desc, fam_const.
  destruct (decide (Desc DD τR π π')) as [Hd|]; [|done]. by rewrite decide_True by (by eapply Desc_PathOf).
Qed.

Lemma point_singleton DD Θ R τR f π L :
  Θ !! R = Some τR → PathOf DD τR π →
  opt_rel AEnvEq (a_point DD Θ {[R := Started f]} R π L) (Some {[R := Started (fam_point f π L)]}).
Proof.
  intros HΘ Hp.
  assert (a_point DD Θ {[R := Started f]} R π L = Some (<[R := Started (fam_point f π L)]> {[R := Started f]}))
    as -> by (apply a_point_Some; eexists _, _; split_and!; [done|done|apply lookup_singleton|done]).
  simpl. by rewrite insert_singleton.
Qed.

Lemma start_unstarted DD Θ R τR L :
  Θ !! R = Some τR →
  opt_rel AEnvEq (a_start DD Θ {[R := Unstarted]} R L) (Some {[R := Started (fam_const DD τR L)]}).
Proof. intros HΘ. unfold a_start. rewrite HΘ. simpl. by rewrite insert_singleton. Qed.

(** An atom no family holds is fresh for an allocation environment. *)
Lemma AFresh_atom A L :
  (∀ R f π L', A !! R = Some (Started f) → f π = Some L' → L' ≠ L) → AFresh (NAtom L) A.
Proof.
  intros H (R & s & HA & [Heq|Hocc]); [discriminate|]. destruct s as [|f]; [done|].
  destruct Hocc as (π & L' & Hf & [= ->]). by apply (H R f π L').
Qed.

Lemma AFresh_atom_const DD R τ L L' : L' ≠ L → AFresh (NAtom L) {[R := Started (fam_const DD τ L')]}.
Proof.
  intros Hne. apply AFresh_atom. intros R' f π L'' HA Hf.
  apply lookup_singleton_Some in HA as [<- [= <-]]. apply fam_const_Some in Hf as [-> _]. done.
Qed.

Lemma AFresh_region_empty R : AFresh (NRegion R) ∅.
Proof. unfold AFresh. rewrite AEnvOcc_region, lookup_empty. by intros []. Qed.

(** Typing at a concrete position, and observations, by evaluation. *)
Ltac tyat := eexists; split; [reflexivity|apply type_at_exact_spec; reflexivity].
Ltac obs := unfold ObsAt; apply observe_spec; reflexivity.
Ltac fresh_lists := unfold Fresh; by_decide.

(** Membership of a location at a proper descendant of a root position, in
    a set whose members all stand at roots, is impossible. *)
Lemma root_set_no_descendant (X : LocSet) R π' Lx :
  (∀ x, x ∈ X → pos_path (loc_pos x) = []) → π' ≠ [] → MkLoc Lx (MkPos R π') ∉ X.
Proof. intros HX Hne Hin. apply HX in Hin. simpl in Hin. done. Qed.


Lemma AFresh_empty a : AFresh a ∅.
Proof. intros (R & s & H & _). by rewrite lookup_empty in H. Qed.

Lemma notin_fieldlinks_none C l : C !! l = None → ¬ InFieldLinks C l.
Proof. intros H (? & ? & ? & ? & H'). congruence. Qed.

Lemma notin_fieldlinks_other C l le : C !! l = Some le → (∀ l' K j t, le ≠ LAdvField l' K j t) → ¬ InFieldLinks C l.
Proof. intros H Hn (l' & K & j & t & H'). rewrite H in H'. injection H' as ->. by eapply Hn. Qed.

Lemma const_support DD τ L π L' : fam_const DD τ L π = Some L' → PathOf DD τ π.
Proof. by intros [_ ?]%fam_const_Some. Qed.

Definition leaf (r : TRule) (j : EJ) : rtree TLabel := RNode (MkTLabel r (JExp j)) [].

Ltac eprem := simpl; split_and!; first [done|reflexivity].

Ltac map_cases H := repeat match type of H with
  | <[_ := _]> _ !! _ = Some _ => apply lookup_insert_Some in H as [[<- <-]|[_ H]]
  | {[_ := _]} !! _ = Some _ => apply lookup_singleton_Some in H as [<- <-]
  | ∅ !! _ = Some _ => by rewrite lookup_empty in H
  end.
