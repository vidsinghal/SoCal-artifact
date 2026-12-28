(** * Consumable-value flow: lem:uenv-flow-facts

    Over a valid typing tree [t] of an expression or clause judgment:
    1. [Gen] has no cycle ([Gen_acyclic]); its closure [Flow] is reflexive
       and antisymmetric ([Flow_antisym]): "acyclic closure" is read as no
       non-trivial cycle, since a reflexive closure is never irreflexive;
    2. boundaries in distinct clauses of one T-Case node are incomparable
       ([sibling_incomparable]);
    3. with [t] clause-complete, every boundary lies between the root's
       input and output ([sandwich]);
    4. with [t] clause-complete, a branch through a T-Case node meets
       exactly one of its clauses ([branch_one_clause]);
    5. two boundaries are comparable iff some branch contains both
       ([comparable_iff_branch]); the branch is built from the finite
       list of boundaries, comparability being decidable.
    All of it is invariant under tree equivalence ([Flow_rel] etc.). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Decide Envs Deriv Results.Deriv Typing Results.Typing
  Results.AllocDomain Flow.

(** ** Sizes and entry times *)

Lemma sum_list_map_double {A} (f : A → nat) (l : list A) :
  sum_list (List.map (λ x, 2 * f x) l) = 2 * sum_list (List.map f l).
Proof.
  induction l as [|x l IH]; [done|].
  change (2 * f x + sum_list (List.map (λ x, 2 * f x) l) = 2 * (f x + sum_list (List.map f l))). lia.
Qed.

Lemma sum_take_le {A} (f : A → nat) (l : list A) i x :
  l !! i = Some x → sum_list (List.map f (take i l)) + f x ≤ sum_list (List.map f l).
Proof.
  revert i. induction l as [|y l IH]; intros [|i] Hx; simpl in *; try done.
  - injection Hx as ->. lia.
  - specialize (IH i Hx). lia.
Qed.

Lemma tsize_pos {A} (t : rtree A) : 1 ≤ tsize t.
Proof. destruct t. simpl. lia. Qed.

Lemma subtree_at_snoc {A} (t : rtree A) p i :
  subtree_at t (p ++ [i]) = s ← subtree_at t p; rkids s !! i.
Proof. rewrite subtree_at_app. destruct (subtree_at t p) as [s|]; simpl; [|done]. by destruct (rkids s !! i). Qed.

Lemma enter_at_app {A} (t : rtree A) p q :
  enter_at t (p ++ q) = n ← enter_at t p; s ← subtree_at t p; m ← enter_at s q; Some (n + m).
Proof.
  revert t. induction p as [|i p IH]; intros t; simpl.
  - by destruct (enter_at t q).
  - destruct (rkids t !! i) as [k|] eqn:Hk; simpl; [|done]. rewrite IH.
    destruct (enter_at k p) as [n|]; simpl; [|done]. destruct (subtree_at k p) as [s|]; simpl; [|done].
    destruct (enter_at s q); simpl; [|done]. f_equal. lia.
Qed.

Lemma enter_at_Some {A} (t : rtree A) p : is_Some (enter_at t p) ↔ is_Some (subtree_at t p).
Proof.
  revert t. induction p as [|i p IH]; intros t; simpl; [split; by eexists|].
  destruct (rkids t !! i) as [k|]; simpl; [|split; by intros []].
  rewrite <-IH. destruct (enter_at k p); simpl; split; try (by eexists); by intros [].
Qed.

(** Entry time and size of the [i]-th child of the node at [p]. *)
Lemma enter_child {A} (t : rtree A) p s i k e :
  subtree_at t p = Some s → rkids s !! i = Some k → enter_at t p = Some e →
  enter_at t (p ++ [i]) = Some (e + (1 + sum_list (List.map (λ k, 2 * tsize k) (take i (rkids s))))) ∧
  subtree_at t (p ++ [i]) = Some k.
Proof.
  intros Hs Hk He. rewrite enter_at_app, He, Hs, subtree_at_snoc, Hs. simpl. rewrite Hk. simpl.
  split; [f_equal; lia|done].
Qed.

(** ** Every generating edge raises the rank *)

Lemma HasBnd_node t p : HasBnd t p → ∃ s e, subtree_at t p = Some s ∧ enter_at t p = Some e.
Proof.
  intros [(lab & Hl & _) _]. unfold label_at in Hl. destruct (subtree_at t p) as [s|] eqn:Hs; [|done].
  destruct (proj2 (enter_at_Some t p) ltac:(by eexists)) as [e He]. by exists s, e.
Qed.

Lemma rname_at_Some t p r : rname_at t p = Some r → ∃ s, subtree_at t p = Some s ∧ rule_name (lrule (rlabel s)) = r.
Proof.
  unfold rname_at, label_at. destruct (subtree_at t p) as [s|]; simpl; [|done]. intros [= <-]. by exists s.
Qed.

Lemma rank_child_in t p s i k e :
  subtree_at t p = Some s → rkids s !! i = Some k → enter_at t p = Some e →
  rank t (MkBnd (p ++ [i]) SIn) = e + 1 + sum_list (List.map (λ k, 2 * tsize k) (take i (rkids s))).
Proof. intros Hs Hk He. simpl. destruct (enter_child t p s i k e Hs Hk He) as [-> _]. simpl. lia. Qed.

Lemma rank_child_out t p s i k e :
  subtree_at t p = Some s → rkids s !! i = Some k → enter_at t p = Some e →
  rank t (MkBnd (p ++ [i]) SOut) =
    e + 1 + sum_list (List.map (λ k, 2 * tsize k) (take i (rkids s))) + 2 * tsize k - 1.
Proof.
  intros Hs Hk He. simpl. destruct (enter_child t p s i k e Hs Hk He) as [-> ->]. simpl. lia.
Qed.

Lemma rank_out t p s e : subtree_at t p = Some s → enter_at t p = Some e → rank t (MkBnd p SOut) = e + 2 * tsize s - 1.
Proof. intros Hs He. simpl. by rewrite He, Hs. Qed.

Lemma rank_in t p e : enter_at t p = Some e → rank t (MkBnd p SIn) = e.
Proof. intros He. simpl. by rewrite He. Qed.

Lemma tsize_node (s : rtree TLabel) : tsize s = 1 + sum_list (List.map tsize (rkids s)).
Proof. by destruct s. Qed.

Lemma child_of_HasBnd t p i : HasBnd t (p ++ [i]) → ∃ s k, subtree_at t p = Some s ∧ rkids s !! i = Some k.
Proof.
  intros [(lab & Hl & _) _]. unfold label_at in Hl. rewrite subtree_at_snoc in Hl.
  destruct (subtree_at t p) as [s|]; simpl in Hl; [|done]. destruct (rkids s !! i) as [k|] eqn:Hk; [|done].
  by exists s, k.
Qed.

Theorem Gen_rank t b1 b2 : Gen t b1 b2 → rank t b1 < rank t b2.
Proof.
  intros HG. destruct HG as [p r _ _ Hb|p r _ _ Hb Hc|p r _ _ Hb Hc|p _ Hb Hc|p _ Hc0 Hc1|p _ Hb Hc|p i _ _ Hb Hc|p i _ _ Hb Hc].
  - destruct (HasBnd_node t p Hb) as (s & e & Hs & He). rewrite (rank_in t p e He), (rank_out t p s e Hs He).
    pose proof (tsize_pos s). lia.
  - destruct (HasBnd_node t p Hb) as (s & e & Hs & He). destruct (child_of_HasBnd t p 0 Hc) as (s' & k & Hs' & Hk).
    rewrite Hs in Hs'. injection Hs' as <-. rewrite (rank_in t p e He), (rank_child_in t p s 0 k e Hs Hk He). lia.
  - destruct (HasBnd_node t p Hb) as (s & e & Hs & He). destruct (child_of_HasBnd t p 0 Hc) as (s' & k & Hs' & Hk).
    rewrite Hs in Hs'. injection Hs' as <-. rewrite (rank_child_out t p s 0 k e Hs Hk He), (rank_out t p s e Hs He).
    pose proof (sum_take_le tsize (rkids s) 0 k Hk). rewrite (tsize_node s). simpl. lia.
  - destruct (HasBnd_node t p Hb) as (s & e & Hs & He). destruct (child_of_HasBnd t p 0 Hc) as (s' & k & Hs' & Hk).
    rewrite Hs in Hs'. injection Hs' as <-. rewrite (rank_in t p e He), (rank_child_in t p s 0 k e Hs Hk He). lia.
  - destruct (child_of_HasBnd t p 0 Hc0) as (s & k0 & Hs & Hk0). destruct (child_of_HasBnd t p 1 Hc1) as (s' & k1 & Hs' & Hk1).
    rewrite Hs in Hs'. injection Hs' as <-.
    destruct (proj2 (enter_at_Some t p) ltac:(by eexists)) as [e He].
    rewrite (rank_child_out t p s 0 k0 e Hs Hk0 He), (rank_child_in t p s 1 k1 e Hs Hk1 He).
    destruct (rkids s) as [|k0' ks]; [done|]. simpl in Hk0. injection Hk0 as ->. simpl. pose proof (tsize_pos k0). lia.
  - destruct (HasBnd_node t p Hb) as (s & e & Hs & He). destruct (child_of_HasBnd t p 1 Hc) as (s' & k & Hs' & Hk).
    rewrite Hs in Hs'. injection Hs' as <-. rewrite (rank_child_out t p s 1 k e Hs Hk He), (rank_out t p s e Hs He).
    pose proof (sum_take_le (λ k, 2 * tsize k) (rkids s) 1 k Hk). rewrite (tsize_node s). pose proof (sum_list_map_double tsize (rkids s)). cbv beta in *. lia.
  - destruct (HasBnd_node t p Hb) as (s & e & Hs & He). destruct (child_of_HasBnd t p i Hc) as (s' & k & Hs' & Hk).
    rewrite Hs in Hs'. injection Hs' as <-. rewrite (rank_in t p e He), (rank_child_in t p s i k e Hs Hk He). lia.
  - destruct (HasBnd_node t p Hb) as (s & e & Hs & He). destruct (child_of_HasBnd t p i Hc) as (s' & k & Hs' & Hk).
    rewrite Hs in Hs'. injection Hs' as <-. rewrite (rank_child_out t p s i k e Hs Hk He), (rank_out t p s e Hs He).
    pose proof (sum_take_le (λ k, 2 * tsize k) (rkids s) i k Hk). rewrite (tsize_node s). pose proof (sum_list_map_double tsize (rkids s)). cbv beta in *. lia.
Qed.

Lemma Gen_BndIn t b1 b2 : Gen t b1 b2 → BndIn t b1 ∧ BndIn t b2.
Proof.
  unfold BndIn. destruct 1; simpl; split; try done.
Qed.

Lemma rtc_rank t b1 b2 : rtc (Gen t) b1 b2 → rank t b1 ≤ rank t b2.
Proof. induction 1 as [|x y z H _ IH]; [done|]. apply Gen_rank in H. lia. Qed.

Lemma tc_rank t b1 b2 : tc (Gen t) b1 b2 → rank t b1 < rank t b2.
Proof. induction 1 as [x y H|x y z H _ IH]; apply Gen_rank in H; lia. Qed.

(** ** 1. Acyclicity *)

Theorem Gen_acyclic t b : ¬ tc (Gen t) b b.
Proof. intros H. apply tc_rank in H. lia. Qed.

(** The closure is reflexive on boundaries, and antisymmetric: the only
    cycles of [⪯] are the trivial ones. *)
Theorem Flow_refl t b : BndIn t b → Flow t b b.
Proof. intros H. split_and!; [done|done|constructor]. Qed.

Theorem Flow_antisym t b1 b2 : Flow t b1 b2 → Flow t b2 b1 → b1 = b2.
Proof.
  intros (_ & _ & H12) (_ & _ & H21). apply rtc_inv in H12 as [->|(c & H1c & Hc2)]; [done|].
  exfalso. apply rtc_rank in H21. pose proof (Gen_rank _ _ _ H1c). apply rtc_rank in Hc2. lia.
Qed.

Theorem Flow_trans t b1 b2 b3 : Flow t b1 b2 → Flow t b2 b3 → Flow t b1 b3.
Proof. intros (H1 & _ & H12) (_ & H3 & H23). split_and!; [done|done|by etrans]. Qed.

(** ** Leaving and entering a subtree *)

Lemma prefix_snoc_cases (q p : NodeAddr) i : q `prefix_of` p ++ [i] → q `prefix_of` p ∨ q = p ++ [i].
Proof.
  intros [k Hk]. destruct k as [|x k _] using rev_ind.
  - right. by rewrite app_nil_r in Hk.
  - left. rewrite app_assoc in Hk. apply app_inj_tail in Hk as [-> _]. by exists k.
Qed.

Lemma prefix_snoc_l (q p : NodeAddr) i : q `prefix_of` p → q `prefix_of` p ++ [i].
Proof. intros [k ->]. exists (k ++ [i]). by rewrite app_assoc. Qed.

Lemma prefix_two_children (p l : NodeAddr) i k : (p ++ [i]) `prefix_of` l → (p ++ [k]) `prefix_of` l → i = k.
Proof.
  intros [x ->] [y Hy]. rewrite <-!app_assoc in Hy. apply app_inv_head in Hy. simpl in Hy. by injection Hy.
Qed.

Lemma not_prefix_child_parent (p : NodeAddr) i : ¬ (p ++ [i]) `prefix_of` p.
Proof. intros H%prefix_length. rewrite length_app in H. simpl in H. lia. Qed.

(** The only edge leaving the subtree at [q] starts at [q]'s output; the
    only edge entering it ends at [q]'s input. *)
Lemma Gen_exit t q b1 b2 :
  Gen t b1 b2 → q `prefix_of` b_addr b1 → ¬ q `prefix_of` b_addr b2 → b1 = MkBnd q SOut.
Proof.
  destruct 1 as [p|p|p|p|p|p|p i|p i]; simpl; intros Hq1 Hq2.
  - done.
  - exfalso. by apply Hq2, prefix_snoc_l.
  - destruct (prefix_snoc_cases q p 0 Hq1) as [Hx| ->]; [by exfalso|done].
  - exfalso. by apply Hq2, prefix_snoc_l.
  - destruct (prefix_snoc_cases q p 0 Hq1) as [Hx| ->]; [|done]. exfalso. by apply Hq2, prefix_snoc_l.
  - destruct (prefix_snoc_cases q p 1 Hq1) as [Hx| ->]; [by exfalso|done].
  - exfalso. by apply Hq2, prefix_snoc_l.
  - destruct (prefix_snoc_cases q p i Hq1) as [Hx| ->]; [by exfalso|done].
Qed.

Lemma Gen_enter t q b1 b2 :
  Gen t b1 b2 → ¬ q `prefix_of` b_addr b1 → q `prefix_of` b_addr b2 → b2 = MkBnd q SIn.
Proof.
  destruct 1 as [p|p|p|p|p|p|p i|p i]; simpl; intros Hq1 Hq2.
  - done.
  - destruct (prefix_snoc_cases q p 0 Hq2) as [Hx| ->]; [by exfalso|done].
  - exfalso. by apply Hq1, prefix_snoc_l.
  - destruct (prefix_snoc_cases q p 0 Hq2) as [Hx| ->]; [by exfalso|done].
  - destruct (prefix_snoc_cases q p 1 Hq2) as [Hx| ->]; [|done]. exfalso. by apply Hq1, prefix_snoc_l.
  - exfalso. by apply Hq1, prefix_snoc_l.
  - destruct (prefix_snoc_cases q p i Hq2) as [Hx| ->]; [by exfalso|done].
  - exfalso. by apply Hq1, prefix_snoc_l.
Qed.

Lemma rtc_exit t q b1 b2 :
  rtc (Gen t) b1 b2 → q `prefix_of` b_addr b1 → ¬ q `prefix_of` b_addr b2 →
  ∃ b, rtc (Gen t) b1 (MkBnd q SOut) ∧ Gen t (MkBnd q SOut) b ∧ rtc (Gen t) b b2.
Proof.
  induction 1 as [x|x y z Hxy Hyz IH]; intros H1 H2; [done|].
  destruct (decide (q `prefix_of` b_addr y)) as [Hy|Hy].
  - destruct (IH Hy H2) as (b & Hyq & Hqb & Hbz). exists b. split_and!; [by eapply rtc_l|done|done].
  - pose proof (Gen_exit t q x y Hxy H1 Hy) as ->. exists y. split_and!; [constructor|done|done].
Qed.

Lemma rtc_enter t q b1 b2 :
  rtc (Gen t) b1 b2 → ¬ q `prefix_of` b_addr b1 → q `prefix_of` b_addr b2 →
  ∃ b, rtc (Gen t) b1 b ∧ Gen t b (MkBnd q SIn) ∧ rtc (Gen t) (MkBnd q SIn) b2.
Proof.
  induction 1 as [x|x y z Hxy Hyz IH]; intros H1 H2; [done|].
  destruct (decide (q `prefix_of` b_addr y)) as [Hy|Hy].
  - pose proof (Gen_enter t q x y Hxy H1 Hy) as ->. exists x. split_and!; [constructor|done|done].
  - destruct (IH Hy H2) as (b & Hyb & Hbq & Hqz). exists b. split_and!; [by eapply rtc_l|done|done].
Qed.

(** The edges leaving an output boundary, and entering an input one. *)
Lemma Gen_out_inv t q b :
  Gen t (MkBnd q SOut) b →
  ∃ p i r, q = p ++ [i] ∧ rname_at t p = Some r ∧
    ((b = MkBnd p SOut ∧ ((body_rule r ∧ i = 0) ∨ (r = NLetR ∧ i = 1) ∨ (r = NCaseR ∧ 1 ≤ i))) ∨
     (b = MkBnd (p ++ [1]) SIn ∧ i = 0 ∧ r = NLetR)).
Proof.
  intros H. inversion H as [|p r Hr Hb _ _|p r Hr Hb _ _|p Hr _ _|p Hr _ _|p Hr _ _|p i Hr Hi _ _|p i Hr Hi _ _]; subst.
  - eexists _, 0, r. split_and!; [done|done|]. left. split; [done|]. by left.
  - eexists _, 0, NLetR. split_and!; [done|done|]. by right.
  - eexists _, 1, NLetR. split_and!; [done|done|]. left. split; [done|]. by right; left.
  - eexists _, i, NCaseR. split_and!; [done|done|]. left. split; [done|]. by right; right.
Qed.

Lemma Gen_in_inv t b q :
  Gen t b (MkBnd q SIn) →
  ∃ p i r, q = p ++ [i] ∧ rname_at t p = Some r ∧
    ((b = MkBnd p SIn ∧ ((body_rule r ∧ i = 0) ∨ (r = NLetR ∧ i = 0) ∨ (r = NCaseR ∧ 1 ≤ i))) ∨
     (b = MkBnd (p ++ [0]) SOut ∧ i = 1 ∧ r = NLetR)).
Proof.
  intros H. inversion H as [|p r Hr Hb _ _|p r Hr Hb _ _|p Hr _ _|p Hr _ _|p Hr _ _|p i Hr Hi _ _|p i Hr Hi _ _]; subst.
  - eexists _, 0, r. split_and!; [done|done|]. left. split; [done|]. by left.
  - eexists _, 0, NLetR. split_and!; [done|done|]. left. split; [done|]. by right; left.
  - eexists _, 1, NLetR. split_and!; [done|done|]. by right.
  - eexists _, i, NCaseR. split_and!; [done|done|]. left. split; [done|]. by right; right.
Qed.

Lemma body_not_case : ¬ body_rule NCaseR.
Proof. intros H. repeat destruct H as [H|H]; discriminate. Qed.

(** At a T-Case node, a clause's output leads only to the node's output,
    and only the node's input leads to a clause's input. *)
Lemma Gen_case_clause_out t p i b :
  rname_at t p = Some NCaseR → Gen t (MkBnd (p ++ [i]) SOut) b → b = MkBnd p SOut.
Proof.
  intros Hr (p' & i' & r & Heq & Hr' & H)%Gen_out_inv. apply app_inj_tail in Heq as [<- <-].
  rewrite Hr in Hr'. injection Hr' as <-.
  destruct H as [[-> _]|(_ & _ & ?)]; [done|discriminate].
Qed.

Lemma Gen_case_clause_in t p i b :
  rname_at t p = Some NCaseR → Gen t b (MkBnd (p ++ [i]) SIn) → b = MkBnd p SIn.
Proof.
  intros Hr (p' & i' & r & Heq & Hr' & H)%Gen_in_inv. apply app_inj_tail in Heq as [<- <-].
  rewrite Hr in Hr'. injection Hr' as <-.
  destruct H as [[-> _]|(_ & _ & ?)]; [done|discriminate].
Qed.

Lemma rank_in_lt_out t p : is_Some (subtree_at t p) → rank t (MkBnd p SIn) < rank t (MkBnd p SOut).
Proof.
  intros [s Hs]. destruct (proj2 (enter_at_Some t p) ltac:(by eexists)) as [e He].
  rewrite (rank_in t p e He), (rank_out t p s e Hs He). pose proof (tsize_pos s). lia.
Qed.

(** ** 2. Sibling clauses are incomparable *)

Lemma sibling_no_flow t p i k b1 b2 :
  rname_at t p = Some NCaseR → i ≠ k →
  (p ++ [i]) `prefix_of` b_addr b1 → (p ++ [k]) `prefix_of` b_addr b2 → ¬ Flow t b1 b2.
Proof.
  intros Hr Hik H1 H2 (_ & _ & H12).
  assert (Hn : ¬ (p ++ [i]) `prefix_of` b_addr b2) by (intros H; apply Hik; eapply prefix_two_children; eauto).
  destruct (rtc_exit t _ _ _ H12 H1 Hn) as (b & _ & Hob & Hb2). apply Gen_case_clause_out in Hob as ->; [|done].
  destruct (rtc_enter t (p ++ [k]) _ _ Hb2 ltac:(apply not_prefix_child_parent) H2) as (b' & Hob' & Hb'k & _).
  apply Gen_case_clause_in in Hb'k as ->; [|done].
  apply rtc_rank in Hob'. destruct (rname_at_Some t p _ Hr) as (s & Hs & _).
  pose proof (rank_in_lt_out t p ltac:(by eexists)). lia.
Qed.

Theorem sibling_incomparable t p i k b1 b2 :
  rname_at t p = Some NCaseR → i ≠ k →
  (p ++ [i]) `prefix_of` b_addr b1 → (p ++ [k]) `prefix_of` b_addr b2 → ¬ Comparable t b1 b2.
Proof.
  intros Hr Hik H1 H2 [H|H]; [by eapply sibling_no_flow|]. by eapply (sibling_no_flow t p k i).
Qed.

(** ** A subtree's boundaries and edges, seen in the whole tree *)

Definition lift (q : NodeAddr) (b : Bnd) : Bnd := MkBnd (q ++ b_addr b) (b_side b).

Lemma label_at_app {A} (t : rtree A) q s r : subtree_at t q = Some s → label_at t (q ++ r) = label_at s r.
Proof. intros Hs. unfold label_at. by rewrite subtree_at_app, Hs. Qed.

Lemma rname_at_app t q s r : subtree_at t q = Some s → rname_at t (q ++ r) = rname_at s r.
Proof. intros Hs. unfold rname_at. by rewrite (label_at_app t q s r Hs). Qed.

Lemma role_at_snoc t p i : role_at t (p ++ [i]) = (λ lab, child_role lab i) <$> label_at t p.
Proof.
  unfold role_at. destruct (p ++ [i]) as [|x l] eqn:E; [by destruct p|]. rewrite <-E, last_snoc.
  rewrite length_app. simpl. by rewrite Nat.add_sub, take_app_length.
Qed.

Lemma role_at_app t q s r : subtree_at t q = Some s → r ≠ [] → role_at t (q ++ r) = role_at s r.
Proof.
  intros Hs Hr. destruct r as [|i r _] using rev_ind; [done|].
  rewrite app_assoc, !role_at_snoc. by rewrite (label_at_app t q s r Hs).
Qed.

Lemma HasBnd_lift t q s r : subtree_at t q = Some s → HasBnd t q → HasBnd s r → HasBnd t (q ++ r).
Proof.
  intros Hs Hq [(lab & Hl & He) Hro]. split.
  - exists lab. by rewrite (label_at_app t q s r Hs).
  - destruct (decide (r = [])) as [->|Hne]; [rewrite app_nil_r; apply Hq|].
    by rewrite (role_at_app t q s r Hs Hne).
Qed.

Lemma Gen_lift t q s b1 b2 : subtree_at t q = Some s → HasBnd t q → Gen s b1 b2 → Gen t (lift q b1) (lift q b2).
Proof.
  intros Hs Hq HG. destruct HG as [p r Hr Ho Hb|p r Hr Ho Hb Hc|p r Hr Ho Hb Hc|p Hr Hb Hc|p Hr Hc0 Hc1|p Hr Hb Hc|p i Hr Hi Hb Hc|p i Hr Hi Hb Hc];
    unfold lift; simpl; rewrite ?app_assoc.
  - eapply G_step; [rewrite (rname_at_app t q s p Hs); exact Hr|done|by eapply HasBnd_lift].
  - eapply G_body_in; [rewrite (rname_at_app t q s p Hs); exact Hr|done|by eapply HasBnd_lift|].
    rewrite <-app_assoc. by eapply HasBnd_lift.
  - eapply G_body_out; [rewrite (rname_at_app t q s p Hs); exact Hr|done|by eapply HasBnd_lift|].
    rewrite <-app_assoc. by eapply HasBnd_lift.
  - eapply G_let_in; [rewrite (rname_at_app t q s p Hs); exact Hr|by eapply HasBnd_lift|].
    rewrite <-app_assoc. by eapply HasBnd_lift.
  - eapply G_let_mid; [rewrite (rname_at_app t q s p Hs); exact Hr| |]; rewrite <-app_assoc; by eapply HasBnd_lift.
  - eapply G_let_out; [rewrite (rname_at_app t q s p Hs); exact Hr|by eapply HasBnd_lift|].
    rewrite <-app_assoc. by eapply HasBnd_lift.
  - eapply G_case_in; [rewrite (rname_at_app t q s p Hs); exact Hr|done|by eapply HasBnd_lift|].
    rewrite <-app_assoc. by eapply HasBnd_lift.
  - eapply G_case_out; [rewrite (rname_at_app t q s p Hs); exact Hr|done|by eapply HasBnd_lift|].
    rewrite <-app_assoc. by eapply HasBnd_lift.
Qed.

Lemma Flow_lift t q s b1 b2 : subtree_at t q = Some s → HasBnd t q → Flow s b1 b2 → Flow t (lift q b1) (lift q b2).
Proof.
  intros Hs Hq (H1 & H2 & H12). split_and!; [by eapply HasBnd_lift|by eapply HasBnd_lift|].
  clear H1 H2. induction H12 as [|x y z Hxy _ IH]; [constructor|]. eapply rtc_l; [by eapply Gen_lift|done].
Qed.

Lemma HasBnd_root t : ExpClause (tconcl t) → HasBnd t [].
Proof. intros H. split; [by exists (rlabel t)|done]. Qed.

(** ** Valid trees: children of expression and clause nodes *)

Section valid.
  Context {DD : Decls} {FD : list FunDecl}.

  Ltac bad Hv := apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.

  (** The children of an expression or clause node conclude expression or
      clause judgments. *)
  Lemma TValid_child_expclause lab ks i k :
    TValid DD FD (RNode lab ks) → ExpClause (lconcl lab) → ks !! i = Some k → ExpClause (tconcl k).
  Proof.
    intros Hv HE Hk. apply TValid_adequacy in Hv as (Hr & Hlen & Hl & _).
    destruct (lookup_lt_is_Some_2 (RulePrems DD lab) i) as [P HP]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
    pose proof (Hl i P k HP Hk) as HPk. clear Hl Hlen.
    destruct lab as [r J]. destruct J as [j|j|j|j]; simpl in HE; try done; unfold RulePrems in HP; simpl in HP;
      destruct r; simpl in HP; try done.
    all: try (destruct j as [? [] [] e ? []]; destruct e as [[]|? locs args|? ? args|? ? ? ?|? [] ?|? ? ?|? pats]; simpl in HP; try done).
    all: try (destruct j as [? ? [] [] p ? []]; destruct p; simpl in HP).
    all: repeat match goal with
      | H : imap _ _ !! _ = Some _ |- _ => rewrite list_lookup_imap in H
      | H : (λ p, _) <$> _ !! _ = Some _ |- _ => idtac
      end.
    all: first
      [ destruct i as [|[|i]]; simpl in HP; simplify_eq; apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _); done
      | idtac ].
    all: try (destruct (args !! i); simpl in HP; [|discriminate]; injection HP as <-; simpl in HPk;
              try (destruct (decide _)); repeat match goal with H : ∃ _, _ |- _ => destruct H end;
              repeat match goal with H : _ ∧ _ |- _ => destruct H end;
              match goal with H : ExpPrem _ _ _ _ _ _ _ _ _ |- _ => apply ExpPrem_inv in H as (? & ? & ? & ? & ? & -> & _) end; done).
    all: try (destruct i as [|i]; simpl in HP;
              [simplify_eq; apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _); done|];
              rewrite list_lookup_fmap in HP; destruct (pats !! i); simpl in HP; [|discriminate];
              injection HP as <-; apply PatPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _); done).
  Qed.
End valid.

Section sandwich.
  Context {DD : Decls} {FD : list FunDecl}.

  Ltac bad Hv := apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.

  (** A valid node concluding a value's judgment is a T-Var or
      T-Concrete-Loc leaf. *)
  Lemma TValid_val_leaf k j v : TValid DD FD k → tconcl k = JExp j → ej_e j = EVal v → rkids k = [].
  Proof.
    destruct k as [[r J] ks]. unfold tconcl. simpl. intros Hv -> He.
    destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. simpl in He. subst e.
    destruct r; try (bad Hv).
    - by apply adequacy_Var in Hv as [_ ->].
    - by apply adequacy_ConcLoc in Hv as [_ ->].
  Qed.

  (** A child that is not a value premise has boundaries. *)
  Lemma HasBnd_child lab ks i k :
    TValid DD FD (RNode lab ks) → ExpClause (lconcl lab) → ks !! i = Some k →
    child_role lab i ≠ RoleValuePrem → HasBnd (RNode lab ks) [i].
  Proof.
    intros Hv HE Hk Hr. split.
    - exists (rlabel k). split; [unfold label_at; simpl; by rewrite Hk|]. by eapply TValid_child_expclause.
    - rewrite (role_at_snoc _ [] i). simpl. intros [= ?]. done.
  Qed.

  (** Every boundary below the root lies in a child with boundaries. *)
  Lemma BndIn_child lab ks i r sd :
    TValid DD FD (RNode lab ks) → ExpClause (lconcl lab) → BndIn (RNode lab ks) (MkBnd (i :: r) sd) →
    ∃ k, ks !! i = Some k ∧ HasBnd (RNode lab ks) [i] ∧ BndIn k (MkBnd r sd).
  Proof.
    intros Hv HE [(lab' & Hl & He) Hro]. unfold label_at in Hl. simpl in Hl.
    destruct (ks !! i) as [k|] eqn:Hk; simpl in Hl; [|done]. exists k. split; [done|].
    assert (Hsub : subtree_at (RNode lab ks) [i] = Some k) by (simpl; by rewrite Hk).
    destruct (decide (r = [])) as [->|Hne].
    - split.
      + split; [exists lab'; unfold label_at; simpl; by rewrite Hk|done].
      + split; [by exists lab'|]. done.
    - assert (Hrole : child_role lab i ≠ RoleValuePrem).
      { intros Hvp. destruct (TValid_value_premise (DD := DD) (FD := FD) lab ks i k Hv Hk Hvp)
          as (Θ & G & Ω & v & t' & Ω' & Hc & _).
        pose proof (TValid_val_leaf k _ v (TValid_child _ _ _ _ Hv Hk) Hc eq_refl) as Hleaf.
        destruct k as [lk kk]. simpl in Hleaf. subst kk. destruct r as [|j r]; [done|].
        simpl in Hl. discriminate. }
      split; [by eapply HasBnd_child|]. split; [by exists lab'|].
      simpl. rewrite <-(role_at_app _ [i] k r Hsub Hne). done.
  Qed.

  (** The shape of a valid expression or clause node, by its rule. *)
  Lemma node_shape lab ks :
    TValid DD FD (RNode lab ks) → ExpClause (lconcl lab) →
    (one_step (rule_name (lrule lab)) ∧ ∀ i k, ks !! i = Some k → child_role lab i = RoleValuePrem) ∨
    (body_rule (rule_name (lrule lab)) ∧ length ks = 1) ∨
    (rule_name (lrule lab) = NLetR ∧ length ks = 2) ∨
    (rule_name (lrule lab) = NCaseR ∧ ∀ n, case_clauses lab = Some n → length ks = S n).
  Proof.
    intros Hv HE. pose proof (TValid_child_count _ _ Hv) as Hlen.
    destruct lab as [r J]. destruct J as [[? [] [] e ? []]|[? ? [] [] p ? []]| |]; simpl in HE; try done.
    - destruct r; try (bad Hv); unfold RulePrems in Hlen; simpl in Hlen.
      + left. split; [by left|]. intros i k Hk. apply adequacy_Var in Hv as [_ ->]. done.
      + left. split; [by right; left|]. intros i k Hk. apply adequacy_ConcLoc in Hv as [_ ->]. done.
      + left. split; [by right; right; right|]. done.
      + left. split; [by right; right; left|]. done.
      + destruct e; try (bad Hv). right; right; left. done.
      + destruct e; try (bad Hv). right; right; right. split; [done|]. intros n [= <-].
        simpl in Hlen. by rewrite length_fmap in Hlen.
      + destruct e as [| | | |? [] ?| |]; try (bad Hv). right; left. split; [by right; left|done].
      + destruct e as [| | | |? [] ?| |]; try (bad Hv). right; left. split; [by right; right; left|done].
      + destruct e as [| | | |? [] ?| |]; try (bad Hv). right; left. split; [by right; right; right; left|done].
      + destruct e as [| | | |? [] ?| |]; try (bad Hv). right; left. split; [by right; right; right; right; left|done].
      + destruct e; try (bad Hv). right; left. split; [by left|done].
    - destruct r; try (bad Hv). destruct p. right; left. split; [by right; right; right; right; right|done].
  Qed.

  Lemma role_child t i : role_at t [i] = Some (child_role (rlabel t) i).
  Proof. exact (role_at_snoc t [] i). Qed.

  (** *** 3. Sandwiching, under clause-completeness *)
  Theorem sandwich t :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) →
    ∀ b, BndIn t b → Flow t (MkBnd [] SIn) b ∧ Flow t b (MkBnd [] SOut).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc HE.
    set (t := RNode lab ks).
    assert (IHk : ∀ i k, ks !! i = Some k → ∀ b, BndIn k b → Flow k (MkBnd [] SIn) b ∧ Flow k b (MkBnd [] SOut)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child
        |by eapply ClauseComplete_child|by eapply TValid_child_expclause]. }
    assert (Hroot : HasBnd t []) by (by apply HasBnd_root).
    assert (Hsub : ∀ i k, ks !! i = Some k → subtree_at t [i] = Some k) by (intros i k Hk; simpl; by rewrite Hk).
    (* lifted sandwich in a child with boundaries *)
    assert (Hlift : ∀ i k b, ks !! i = Some k → HasBnd t [i] → BndIn k b →
      Flow t (MkBnd [i] SIn) (lift [i] b) ∧ Flow t (lift [i] b) (MkBnd [i] SOut)).
    { intros i k b Hk Hb Hbk. destruct (IHk i k Hk b Hbk) as [H1 H2].
      apply (Flow_lift t [i] k _ _ (Hsub i k Hk) Hb) in H1, H2. unfold lift in *. simpl in *. by split. }
    assert (Hkio : ∀ i k, ks !! i = Some k → HasBnd t [i] → Flow t (MkBnd [i] SIn) (MkBnd [i] SOut)).
    { intros i k Hk Hb. destruct (Hlift i k (MkBnd [] SOut) Hk Hb) as [H _].
      - apply HasBnd_root. by eapply TValid_child_expclause.
      - unfold lift in H. simpl in H. exact H. }
    assert (Hrn : rname_at t [] = Some (rule_name (lrule lab))) by done.
    assert (Hchild : ∀ i, i < length ks → child_role lab i ≠ RoleValuePrem → HasBnd t [i]).
    { intros i Hi Hr. destruct (lookup_lt_is_Some_2 ks i Hi) as [k Hk]. by eapply HasBnd_child. }
    assert (Hnovp : ∀ i, child_role lab i = RoleValuePrem → ¬ HasBnd t [i]).
    { intros i Hvp [_ Hro]. apply Hro. rewrite role_child. simpl. by rewrite Hvp. }
    assert (Hedge : ∀ i k, ks !! i = Some k → HasBnd t [i] →
      Flow t (MkBnd [] SIn) (MkBnd [i] SIn) ∧ Flow t (MkBnd [i] SOut) (MkBnd [] SOut)).
    { intros i k Hk Hb. pose proof (lookup_lt_Some _ _ _ Hk) as Hi.
      destruct (node_shape lab ks Hv HE) as [(Hos & Hvp)|[(Hbody & Hlen)|[(Hlet & Hlen)|(Hcase & Hlen)]]].
      - exfalso. by apply (Hnovp i (Hvp i k Hk)).
      - assert (i = 0) as -> by lia. split; (split_and!; [done|done|apply rtc_once]).
        + by eapply (G_body_in t []).
        + by eapply (G_body_out t []).
      - assert (Hrl : ∀ j, child_role lab j = RoleExprPrem).
        { intros j. unfold child_role. destruct lab as [[] J]; simpl in Hlet; done. }
        rewrite Hlet in Hrn.
        assert (H0 : HasBnd t [0]) by (apply Hchild; [lia|by rewrite Hrl]).
        assert (H1 : HasBnd t [1]) by (apply Hchild; [lia|by rewrite Hrl]).
        destruct (lookup_lt_is_Some_2 ks 0) as [k0 Hk0]; [lia|].
        destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [lia|].
        assert (E0 : Flow t (MkBnd [] SIn) (MkBnd [0] SIn)) by (split_and!; [done|done|apply rtc_once; by apply (G_let_in t [])]).
        assert (E01 : Flow t (MkBnd [0] SOut) (MkBnd [1] SIn)) by (split_and!; [done|done|apply rtc_once; by apply (G_let_mid t [])]).
        assert (E1 : Flow t (MkBnd [1] SOut) (MkBnd [] SOut)) by (split_and!; [done|done|apply rtc_once; by apply (G_let_out t [])]).
        assert (i = 0 ∨ i = 1) as [->| ->] by lia.
        + split; [done|]. eapply Flow_trans; [exact E01|]. eapply Flow_trans; [exact (Hkio 1 k1 Hk1 H1)|done].
        + split; [|done]. eapply Flow_trans; [exact E0|]. eapply Flow_trans; [exact (Hkio 0 k0 Hk0 H0)|done].
      - assert (Hi1 : 1 ≤ i).
        { destruct i as [|i]; [|lia]. exfalso. apply (Hnovp 0); [|done].
          unfold child_role. destruct lab as [[] J]; simpl in Hcase; done. }
        rewrite Hcase in Hrn. split; (split_and!; [done|done|apply rtc_once]).
        + by apply (G_case_in t [] i).
        + by apply (G_case_out t [] i). }
    assert (Hio : Flow t (MkBnd [] SIn) (MkBnd [] SOut)).
    { destruct (node_shape lab ks Hv HE) as [(Hos & Hvp)|[(Hbody & Hlen)|[(Hlet & Hlen)|(Hcase & Hlen)]]].
      - split_and!; [done|done|]. apply rtc_once. by eapply G_step.
      - destruct (lookup_lt_is_Some_2 ks 0) as [k Hk]; [lia|].
        assert (Hb : HasBnd t [0]).
        { apply Hchild; [lia|]. unfold child_role. destruct lab as [[] J]; simpl in Hbody;
            repeat destruct Hbody as [Hbody|Hbody]; discriminate || done. }
        destruct (Hedge 0 k Hk Hb) as [E1 E2]. eapply Flow_trans; [exact E1|]. by eapply Flow_trans; [exact (Hkio 0 k Hk Hb)|].
      - destruct (lookup_lt_is_Some_2 ks 0) as [k Hk]; [lia|].
        assert (Hb : HasBnd t [0]) by (apply Hchild; [lia|unfold child_role; destruct lab as [[] J]; simpl in Hlet; done]).
        destruct (Hedge 0 k Hk Hb) as [E1 E2]. eapply Flow_trans; [exact E1|]. by eapply Flow_trans; [exact (Hkio 0 k Hk Hb)|].
      - destruct lab as [[] J]; simpl in Hcase; try done.
        destruct J as [[? ? ? e ? ?]| | |]; [|bad Hv|bad Hv|bad Hv].
        destruct e as [| | | | | |v pats]; [bad Hv..|].
        apply ClauseComplete_node in Hcc as [Hn _]. specialize (Hn (length pats) eq_refl).
        specialize (Hlen (length pats) eq_refl).
        destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [lia|].
        assert (Hb : HasBnd t [1]) by (apply Hchild; [lia|done]).
        destruct (Hedge 1 k Hk Hb) as [E1 E2]. eapply Flow_trans; [exact E1|]. by eapply Flow_trans; [exact (Hkio 1 k Hk Hb)|]. }
    intros [[|i r] sd] Hb.
    - destruct sd; split; first [exact Hio|by apply Flow_refl].
    - destruct (BndIn_child lab ks i r sd Hv HE Hb) as (k & Hk & Hbi & Hbk).
      destruct (Hlift i k (MkBnd r sd) Hk Hbi Hbk) as [L1 L2]. unfold lift in L1, L2. simpl in L1, L2.
      destruct (Hedge i k Hk Hbi) as [E1 E2]. split; [by eapply Flow_trans|by eapply Flow_trans].
  Qed.
End sandwich.

(** ** Decidability: the finite boundary list, edges, reachability *)

Fixpoint addrs {A} (t : rtree A) : list NodeAddr :=
  match t with
  | RNode _ ks =>
      [] :: (fix go (i : nat) (ks : list (rtree A)) : list NodeAddr :=
               match ks with [] => [] | k :: ks' => ((i ::.) <$> addrs k) ++ go (S i) ks' end) 0 ks
  end.

Lemma elem_of_addrs {A} (t : rtree A) p : p ∈ addrs t ↔ is_Some (subtree_at t p).
Proof.
  revert p. induction t as [a ks IH] using rtree_ind'. intros p. simpl.
  assert (Hgo : ∀ j ks', Forall (λ t, ∀ p, p ∈ addrs t ↔ is_Some (subtree_at t p)) ks' →
    ∀ i p, i :: p ∈ (fix go (i : nat) (ks : list (rtree A)) : list NodeAddr :=
               match ks with [] => [] | k :: ks' => ((i ::.) <$> addrs k) ++ go (S i) ks' end) j ks' ↔
      j ≤ i ∧ ∃ k, ks' !! (i - j) = Some k ∧ is_Some (subtree_at k p)).
  { intros j ks' Hall. revert j. induction Hall as [|k ks' Hk Hall IHall]; intros j i q; simpl.
    - split; [intros ?%not_elem_of_nil; done|]. intros (_ & k & Hk & _). by rewrite lookup_nil in Hk.
    - rewrite elem_of_app, elem_of_list_fmap, IHall. split.
      + intros [(q' & [= -> <-] & Hq)|(Hle & k' & Hk' & Hs)].
        * split; [lia|]. exists k. rewrite Nat.sub_diag. split; [done|]. by apply Hk.
        * split; [lia|]. exists k'. replace (i - j) with (S (i - S j)) by lia. done.
      + intros (Hle & k' & Hk' & Hs). destruct (decide (i = j)) as [->|Hne].
        * left. exists q. rewrite Nat.sub_diag in Hk'. injection Hk' as <-. split; [done|]. by apply Hk.
        * right. split; [lia|]. exists k'. replace (i - j) with (S (i - S j)) in Hk' by lia. done. }
  destruct p as [|i p].
  - split; [intros _; by eexists|intros _; left].
  - rewrite elem_of_cons. split.
    + intros [[=]|H]. apply (Hgo 0 ks IH) in H as (_ & k & Hk & Hs). rewrite Nat.sub_0_r in Hk.
      simpl. by rewrite Hk.
    + intros Hs. right. apply (Hgo 0 ks IH). split; [lia|]. simpl in Hs.
      destruct (ks !! i) as [k|] eqn:Hk; simpl in Hs; [|by destruct Hs]. exists k. by rewrite Nat.sub_0_r.
Qed.

#[global] Instance HasBnd_dec t p : Decision (HasBnd t p).
Proof.
  unfold HasBnd. destruct (label_at t p) as [lab|].
  - destruct (decide (ExpClause (lconcl lab))) as [HE|HE].
    + destruct (decide (role_at t p = Some RoleValuePrem)) as [Hr|Hr].
      * right. by intros [_ ?].
      * left. split; [by exists lab|done].
    + right. intros [(lab' & [= <-] & ?) _]. done.
  - right. by intros [(lab' & ? & _) _].
Defined.

#[global] Instance BndIn_dec t b : Decision (BndIn t b).
Proof. unfold BndIn. apply _. Defined.

(** All boundaries, finitely. *)
Definition all_bnds (t : rtree TLabel) : list Bnd :=
  filter (BndIn t) (mjoin ((λ p, [MkBnd p SIn; MkBnd p SOut]) <$> addrs t)).

Lemma elem_of_all_bnds t b : b ∈ all_bnds t ↔ BndIn t b.
Proof.
  unfold all_bnds. rewrite elem_of_list_filter, elem_of_list_join. split; [by intros [? _]|].
  intros Hb. split; [done|]. exists [MkBnd (b_addr b) SIn; MkBnd (b_addr b) SOut]. split.
  - destruct b as [q []]; set_solver.
  - apply elem_of_list_fmap. exists (b_addr b). split; [done|]. apply elem_of_addrs.
    destruct Hb as [(lab & Hl & _) _]. unfold label_at in Hl. destruct (subtree_at t (b_addr b)); [by eexists|done].
Qed.

Definition split_last (q : NodeAddr) : option (NodeAddr * nat) :=
  match rev q with [] => None | i :: r => Some (rev r, i) end.

Lemma split_last_spec q p i : split_last q = Some (p, i) ↔ q = p ++ [i].
Proof.
  unfold split_last. split.
  - destruct (rev q) as [|j r] eqn:E; [done|]. intros [= <- <-]. rewrite <-(rev_involutive q), E. simpl. done.
  - intros ->. rewrite rev_app_distr. simpl. by rewrite rev_involutive.
Qed.

Definition rn_one (o : option RuleName) : Prop := match o with Some r => one_step r | None => False end.
Definition rn_body (o : option RuleName) : Prop := match o with Some r => body_rule r | None => False end.

#[global] Instance rn_one_dec o : Decision (rn_one o).
Proof. destruct o; unfold rn_one, one_step; apply _. Defined.
#[global] Instance rn_body_dec o : Decision (rn_body o).
Proof. destruct o; unfold rn_body, body_rule; apply _. Defined.

(** The generating relation, as a decidable condition on the two ends. *)
Definition GenF (t : rtree TLabel) (b1 b2 : Bnd) : Prop :=
  match b1, b2 with
  | MkBnd q1 SIn, MkBnd q2 SOut => q1 = q2 ∧ rn_one (rname_at t q1) ∧ HasBnd t q1
  | MkBnd q1 SIn, MkBnd q2 SIn =>
      HasBnd t q1 ∧ HasBnd t q2 ∧
      match split_last q2 with
      | Some (p, i) => p = q1 ∧ ((i = 0 ∧ (rn_body (rname_at t q1) ∨ rname_at t q1 = Some NLetR)) ∨
                                  (1 ≤ i ∧ rname_at t q1 = Some NCaseR))
      | None => False
      end
  | MkBnd q1 SOut, MkBnd q2 SOut =>
      HasBnd t q1 ∧ HasBnd t q2 ∧
      match split_last q1 with
      | Some (p, i) => p = q2 ∧ ((i = 0 ∧ rn_body (rname_at t q2)) ∨ (i = 1 ∧ rname_at t q2 = Some NLetR) ∨
                                  (1 ≤ i ∧ rname_at t q2 = Some NCaseR))
      | None => False
      end
  | MkBnd q1 SOut, MkBnd q2 SIn =>
      HasBnd t q1 ∧ HasBnd t q2 ∧
      match split_last q1, split_last q2 with
      | Some (p, i), Some (p', i') => i = 0 ∧ i' = 1 ∧ p = p' ∧ rname_at t p = Some NLetR
      | _, _ => False
      end
  end.

#[global] Instance GenF_dec t b1 b2 : Decision (GenF t b1 b2).
Proof.
  destruct b1 as [q1 []], b2 as [q2 []]; unfold GenF;
    repeat match goal with |- context [match split_last ?q with _ => _ end] => destruct (split_last q) as [[? ?]|] end;
    apply _.
Defined.

Lemma Gen_iff_GenF t b1 b2 : Gen t b1 b2 ↔ GenF t b1 b2.
Proof.
  split.
  - destruct 1 as [p r Hr Ho Hb|p r Hr Ho Hb Hc|p r Hr Ho Hb Hc|p Hr Hb Hc|p Hr Hc0 Hc1|p Hr Hb Hc|p i Hr Hi Hb Hc|p i Hr Hi Hb Hc];
      unfold GenF; rewrite ?(proj2 (split_last_spec _ _ _) eq_refl).
    + split; [done|split; [by rewrite Hr|done]].
    + split; [done|split; [done|]]. split; [done|]. left. split; [done|]. left. by rewrite Hr.
    + split; [done|split; [done|]]. split; [done|]. left. split; [done|]. by rewrite Hr.
    + split; [done|split; [done|]]. split; [done|]. left. split; [done|]. by right.
    + split; [done|split; [done|]]. done.
    + split; [done|split; [done|]]. split; [done|]. right; left. done.
    + split; [done|split; [done|]]. split; [done|]. right. done.
    + split; [done|split; [done|]]. split; [done|]. right; right. done.
  - destruct b1 as [q1 []], b2 as [q2 []]; unfold GenF.
    + intros (Hb1 & Hb2 & H). destruct (split_last q2) as [[p i]|] eqn:E; [|done].
      apply split_last_spec in E as ->. destruct H as [-> [[-> [Hbd|Hl]]|[Hi Hc]]].
      * destruct (rname_at t q1) as [r|] eqn:Hr; [|done]. by eapply G_body_in.
      * by apply G_let_in.
      * by apply G_case_in.
    + intros (-> & Ho & Hb). destruct (rname_at t q2) as [r|] eqn:Hr; [|done]. by eapply G_step.
    + intros (Hb1 & Hb2 & H). destruct (split_last q1) as [[p i]|] eqn:E1, (split_last q2) as [[p' i']|] eqn:E2; try done.
      destruct H as (-> & -> & <- & Hl). apply split_last_spec in E1 as ->. apply split_last_spec in E2 as ->.
      by apply G_let_mid.
    + intros (Hb1 & Hb2 & H). destruct (split_last q1) as [[p i]|] eqn:E; [|done].
      apply split_last_spec in E as ->. destruct H as [-> [[-> Hbd]|[[-> Hl]|[Hi Hc]]]].
      * destruct (rname_at t q2) as [r|] eqn:Hr; [|done]. by eapply G_body_out.
      * by apply G_let_out.
      * by apply G_case_out.
Qed.

#[global] Instance Gen_dec t b1 b2 : Decision (Gen t b1 b2).
Proof. eapply dec_iff; [apply Gen_iff_GenF|apply _]. Defined.

(** Reachability in at most [n] steps, through boundaries. *)
Fixpoint reachb (t : rtree TLabel) (n : nat) (b1 b2 : Bnd) : bool :=
  bool_decide (b1 = b2) ||
  match n with
  | 0 => false
  | S n' => existsb (λ b, bool_decide (Gen t b1 b) && reachb t n' b b2) (all_bnds t)
  end.

Lemma reachb_sound t n b1 b2 : reachb t n b1 b2 = true → rtc (Gen t) b1 b2.
Proof.
  revert b1. induction n as [|n IH]; intros b1; simpl; rewrite orb_true_iff.
  - intros [->%bool_decide_eq_true|]; [constructor|done].
  - intros [->%bool_decide_eq_true|(b & _ & Hb)%existsb_exists]; [constructor|].
    apply andb_true_iff in Hb as [HG%bool_decide_eq_true Hr]. eapply rtc_l; [exact HG|]. by apply IH.
Qed.

Lemma reachb_complete t k n b1 b2 : nsteps (Gen t) k b1 b2 → k ≤ n → reachb t n b1 b2 = true.
Proof.
  revert b1 n. induction k as [|k IH]; intros b1 n Hs Hk.
  - inversion Hs; subst. destruct n; simpl; by rewrite bool_decide_eq_true_2.
  - inversion Hs as [|? ? b ? HG Hrest]; subst. destruct n as [|n]; [lia|]. simpl. apply orb_true_iff. right.
    apply existsb_exists. exists b. split.
    + apply elem_of_list_In, elem_of_all_bnds. by apply (Gen_BndIn t b1 b HG).
    + apply andb_true_iff. split; [by apply bool_decide_eq_true_2|]. apply IH; [done|lia].
Qed.

Lemma enter_size_bound {A} (t : rtree A) p s e :
  subtree_at t p = Some s → enter_at t p = Some e → e + 2 * tsize s ≤ 2 * tsize t.
Proof.
  revert t e. induction p as [|i p IH]; intros t e Hs He; simpl in Hs, He.
  - injection Hs as <-. injection He as <-. lia.
  - destruct t as [a ks]. change (rkids (RNode a ks)) with ks in Hs, He.
    destruct (ks !! i) as [k|] eqn:Hk; cbn -[Nat.mul] in Hs, He; [|done].
    destruct (enter_at k p) as [e'|] eqn:He'; cbn -[Nat.mul] in He; [|done]. injection He as <-.
    pose proof (IH k e' Hs He'). pose proof (sum_take_le (λ k, 2 * tsize k) ks i k Hk).
    pose proof (sum_list_map_double tsize ks). cbv beta in *.
    change (tsize (RNode a ks)) with (S (sum_list (List.map tsize ks))).
    assert (Heq : sum_list (List.map (λ k0, tsize k0 + (tsize k0 + 0)) (take i ks)) =
                  sum_list (List.map (λ k, 2 * tsize k) (take i ks))) by (f_equal; apply map_ext; intros; lia).
    rewrite Heq. lia.
Qed.

Lemma rank_bound t b : BndIn t b → rank t b < 2 * tsize t.
Proof.
  intros Hb. destruct (HasBnd_node t (b_addr b) Hb) as (s & e & Hs & He).
  pose proof (enter_size_bound t (b_addr b) s e Hs He). pose proof (tsize_pos s).
  destruct b as [q []]; simpl in *; rewrite He; simpl; [lia|rewrite Hs; simpl; lia].
Qed.

Lemma nsteps_rank t k b1 b2 : nsteps (Gen t) k b1 b2 → rank t b1 + k ≤ rank t b2.
Proof. induction 1 as [|k x y z HG _ IH]; [lia|]. apply Gen_rank in HG. lia. Qed.

Lemma rtc_iff_reachb t b1 b2 : BndIn t b2 → rtc (Gen t) b1 b2 ↔ reachb t (2 * tsize t) b1 b2 = true.
Proof.
  intros Hb2. split; [|apply reachb_sound].
  intros (k & Hk)%rtc_nsteps. eapply reachb_complete; [exact Hk|].
  pose proof (nsteps_rank _ _ _ _ Hk). pose proof (rank_bound t b2 Hb2). lia.
Qed.

#[global] Instance Flow_dec t b1 b2 : Decision (Flow t b1 b2).
Proof.
  unfold Flow. destruct (decide (BndIn t b2)) as [Hb2|Hb2]; [|right; by intros (_ & ? & _)].
  eapply dec_iff; [split; [intros (H1 & H2 & H); exact (conj H1 (proj1 (rtc_iff_reachb t b1 b2 Hb2) H))
    |intros [H1 H]; exact (conj H1 (conj Hb2 (proj2 (rtc_iff_reachb t b1 b2 Hb2) H)))]|apply _].
Defined.

#[global] Instance Comparable_dec t b1 b2 : Decision (Comparable t b1 b2).
Proof. unfold Comparable. apply _. Defined.

Lemma Comparable_sym t b1 b2 : Comparable t b1 b2 → Comparable t b2 b1.
Proof. by intros [|]; [right|left]. Qed.

Lemma Comparable_refl t b : BndIn t b → Comparable t b b.
Proof. intros H. left. by apply Flow_refl. Qed.

(** ** 5. Comparable exactly when on a common branch *)

(** One pass over the finite boundary list, adjoining each boundary
    comparable with everything adjoined so far. *)
Definition ext_chain (t : rtree TLabel) (S cs : list Bnd) : list Bnd :=
  foldl (λ S c, if decide (Forall (Comparable t c) S) then c :: S else S) S cs.

Lemma ext_chain_mono t S cs x : x ∈ S → x ∈ ext_chain t S cs.
Proof.
  revert S. induction cs as [|c cs IH]; intros S Hx; simpl; [done|].
  apply IH. destruct (decide _); [by right|done].
Qed.

Lemma ext_chain_chain t S cs : Chain t S → (∀ c, c ∈ cs → BndIn t c) → Chain t (ext_chain t S cs).
Proof.
  revert S. induction cs as [|c cs IH]; intros S [HS HC] Hcs; simpl; [done|].
  apply IH; [|intros c' Hc'; apply Hcs; by right].
  destruct (decide _) as [Hall|]; [|done]. rewrite Forall_forall in Hall. split.
  - intros b [->|Hb]%elem_of_cons; [apply Hcs; left|by apply HS].
  - intros b1 b2 [->|H1]%elem_of_cons [->|H2]%elem_of_cons.
    + apply Comparable_refl, Hcs. left.
    + by apply Hall.
    + by apply Comparable_sym, Hall.
    + by apply HC.
Qed.

Lemma ext_chain_max t S cs c :
  c ∈ cs → (∀ m, m ∈ ext_chain t S cs → Comparable t c m) → c ∈ ext_chain t S cs.
Proof.
  revert S. induction cs as [|c' cs IH]; intros S Hc Hall; [by apply not_elem_of_nil in Hc|]. simpl in *.
  apply elem_of_cons in Hc as [<-|Hc]; [|by apply IH].
  destruct (decide (Forall (Comparable t c) S)) as [HF|HF].
  - apply ext_chain_mono. left.
  - exfalso. apply HF, Forall_forall. intros m Hm. apply Hall. apply ext_chain_mono.
    exact Hm.
Qed.

Theorem comparable_iff_branch t b1 b2 : Comparable t b1 b2 ↔ ∃ S, Branch t S ∧ b1 ∈ S ∧ b2 ∈ S.
Proof.
  split.
  - intros Hc. assert (Hb1 : BndIn t b1) by (destruct Hc as [(? & ? & _)|(? & ? & _)]; done).
    assert (Hb2 : BndIn t b2) by (destruct Hc as [(? & ? & _)|(? & ? & _)]; done).
    exists (ext_chain t [b1; b2] (all_bnds t)). split_and!.
    + split.
      * apply ext_chain_chain; [|intros c Hcs; by apply elem_of_all_bnds]. split.
        -- intros b Hb. apply elem_of_cons in Hb as [->|Hb]; [done|]. by apply elem_of_list_singleton in Hb as ->.
        -- intros x y Hx Hy.
           apply elem_of_cons in Hx as [->|Hx]; [|apply elem_of_list_singleton in Hx as ->];
           (apply elem_of_cons in Hy as [->|Hy]; [|apply elem_of_list_singleton in Hy as ->]);
           try (by apply Comparable_refl); [done|by apply Comparable_sym].
      * intros b Hb Hall. apply ext_chain_max; [by apply elem_of_all_bnds|done].
    + apply ext_chain_mono. left.
    + apply ext_chain_mono. right. left.
  - intros (S & [[_ HC] _] & H1 & H2). by apply HC.
Qed.

(** ** 4. A branch through a T-Case node meets exactly one clause *)

Lemma Gen_case_in_inv t p b :
  rname_at t p = Some NCaseR → Gen t (MkBnd p SIn) b → ∃ j, 1 ≤ j ∧ b = MkBnd (p ++ [j]) SIn.
Proof.
  intros Hcase HG. inversion HG as [? r Hr' Ho Hb|? r Hr' Hbd ? ?|? ? ? ? ?|? Hr' ? ?|? ? ? ?|? ? ? ?|? j Hr' Hj ? ?|? ? ? ? ? ?];
    subst; rewrite ?Hcase in Hr'; try (injection Hr' as <-); try discriminate.
  - destruct Ho as [|[|[|]]]; discriminate.
  - by apply body_not_case in Hbd.
  - by exists j.
Qed.

Lemma HasBnd_child_index t p j : HasBnd t (p ++ [j]) → ∃ s, subtree_at t p = Some s ∧ j < length (rkids s).
Proof.
  intros Hb. destruct (child_of_HasBnd t p j Hb) as (s & k & Hs & Hk). exists s. split; [done|].
  by eapply lookup_lt_Some.
Qed.

Section branch.
  Context {DD : Decls} {FD : list FunDecl}.

  Ltac bad Hv := let Hbad := fresh "Hbad" in
    apply TValid_adequacy in Hv as [Hbad _]; unfold RuleConcl in Hbad; simpl in Hbad; contradiction.

  Theorem branch_one_clause t S p :
    TValid DD FD t → ClauseComplete t → Branch t S → rname_at t p = Some NCaseR → MkBnd p SIn ∈ S →
    ∃ i, 1 ≤ i ∧ (∃ b, b ∈ S ∧ (p ++ [i]) `prefix_of` b_addr b) ∧
      ∀ j b, b ∈ S → (p ++ [j]) `prefix_of` b_addr b → j = i.
  Proof.
    intros Hv Hcc [[Hin HC] Hmax] Hr Hp.
    assert (Hbp : HasBnd t p) by (apply (Hin _ Hp)).
    assert (Huniq : ∀ i j b b', b ∈ S → b' ∈ S → (p ++ [i]) `prefix_of` b_addr b → (p ++ [j]) `prefix_of` b_addr b' → i = j).
    { intros i j b b' Hb Hb' Hi Hj. destruct (decide (i = j)) as [|Hne]; [done|].
      exfalso. by apply (sibling_incomparable t p i j b b' Hr Hne Hi Hj), HC. }
    destruct (rname_at_Some t p _ Hr) as (s & Hs & Hrs).
    pose proof (TValid_subtree t p s Hv Hs) as Hvs. pose proof (ClauseComplete_subtree t p s Hcc Hs) as Hcs.
    destruct s as [[r J] ks]. simpl in Hrs. destruct r; simpl in Hrs; try discriminate.
    destruct J as [[? ? ? e ? ?]| | |]; [|bad Hvs|bad Hvs|bad Hvs].
    destruct e as [| | | | | |v pats]; [bad Hvs..|].
    pose proof Hcs as Hcs'. apply ClauseComplete_node in Hcs' as [Hn _]. specialize (Hn (length pats) eq_refl).
    apply adequacy_Case in Hvs as Hvs'. destruct Hvs' as (_ & Hlen & _).
    destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [rewrite Hlen; lia|].
    assert (Hsub1 : subtree_at t (p ++ [1]) = Some k1) by (rewrite subtree_at_snoc, Hs; simpl; done).
    assert (Hb1 : HasBnd t (p ++ [1])).
    { split.
      - exists (rlabel k1). split.
        + unfold label_at. by rewrite Hsub1.
        + eapply (TValid_child_expclause _ ks 1 k1 Hvs); [done|exact Hk1].
      - rewrite role_at_snoc. unfold label_at. rewrite Hs. simpl. done. }
    set (c := MkBnd (p ++ [1]) SIn).
    assert (Hc1io : Flow t c (MkBnd (p ++ [1]) SOut)).
    { assert (HE1 : ExpClause (tconcl k1)) by (eapply (TValid_child_expclause _ ks 1 k1 Hvs); [done|exact Hk1]).
      destruct (sandwich k1 (TValid_child _ _ _ _ Hvs Hk1) (ClauseComplete_child _ _ _ _ Hcs Hk1) HE1
                  (MkBnd [] SOut) (HasBnd_root k1 HE1)) as [H _].
      apply (Flow_lift t (p ++ [1]) k1 _ _ Hsub1 Hb1) in H. unfold lift in H. simpl in H.
      by rewrite app_nil_r in H. }
    assert (Ein : Flow t (MkBnd p SIn) c).
    { split_and!; [done|done|]. apply rtc_once. by apply G_case_in. }
    assert (Eout : Flow t (MkBnd (p ++ [1]) SOut) (MkBnd p SOut)).
    { split_and!; [done|done|]. apply rtc_once. by apply G_case_out. }
    destruct (decide (Exists (λ b, Exists (λ j, (p ++ [j]) `prefix_of` b_addr b) (seq 1 (length pats))) S))
      as [Hsome|Hnone].
    - apply Exists_exists in Hsome as (b & Hb & Hj). apply Exists_exists in Hj as (j & Hj & Hpre).
      apply elem_of_seq in Hj. exists j. split_and!; [lia|by exists b|].
      intros j' b' Hb' Hpre'. by apply (Huniq j' j b' b).
    - exfalso. apply Hnone, Exists_exists. exists c. split.
      + apply Hmax; [done|]. intros m Hm. destruct (HC m (MkBnd p SIn) Hm Hp) as [Hmp|Hpm].
        * right. by eapply Flow_trans.
        * destruct Hpm as (_ & Hbm & Hrt). apply rtc_inv in Hrt as [<-|(b & HG & Hbm')]; [by right|].
          destruct (Gen_case_in_inv t p b Hr HG) as (j & Hj & ->).
          destruct (decide ((p ++ [j]) `prefix_of` b_addr m)) as [Hpre|Hpre].
          -- exfalso. apply Hnone, Exists_exists. exists m. split; [done|]. apply Exists_exists. exists j.
             split; [|done]. apply elem_of_seq.
             destruct (HasBnd_child_index t p j (proj2 (Gen_BndIn _ _ _ HG))) as (s' & Hs' & Hjl).
             rewrite Hs in Hs'. injection Hs' as <-. simpl in Hjl. lia.
          -- destruct (rtc_exit t (p ++ [j]) _ _ Hbm' ltac:(simpl; done) Hpre) as (b'' & _ & Hob & Hb''m).
             apply Gen_case_clause_out in Hob as ->; [|done].
             left. eapply Flow_trans; [exact Hc1io|]. eapply Flow_trans; [exact Eout|]. split_and!; [done|done|done].
      + apply Exists_exists. exists 1. split; [apply elem_of_seq; lia|]. simpl. done.
  Qed.
End branch.

(** ** Invariance under typing-tree equivalence *)

Lemma ExpClause_rel J1 J2 : JudgEq J1 J2 → ExpClause J1 ↔ ExpClause J2.
Proof. destruct J1, J2; simpl; done. Qed.

Lemma rname_at_rel t u p : rtree_rel LabelEq t u → rname_at t p = rname_at u p.
Proof.
  intros Hr. unfold rname_at. destruct (label_at t p) as [l1|] eqn:E.
  - destruct (rtree_rel_label_at _ _ _ p l1 Hr E) as (l2 & -> & [HR _]). simpl. f_equal. by apply RuleEq_name.
  - by rewrite (proj1 (rtree_rel_label_at_None _ _ _ p Hr) E).
Qed.

Lemma HasBnd_rel_1 t u p : rtree_rel LabelEq t u → HasBnd t p → HasBnd u p.
Proof.
  intros Hr [(l1 & Hl & HE) Hro]. split.
  - destruct (rtree_rel_label_at _ _ _ p l1 Hr Hl) as (l2 & Hl2 & [_ HJ]). exists l2. split; [done|].
    by apply (ExpClause_rel _ _ HJ).
  - by rewrite <-(role_at_proper t u p Hr).
Qed.

Lemma HasBnd_rel t u p : rtree_rel LabelEq t u → HasBnd t p ↔ HasBnd u p.
Proof. intros Hr. split; [by apply HasBnd_rel_1|apply HasBnd_rel_1; by symmetry]. Qed.

Lemma Gen_rel_1 t u b1 b2 : rtree_rel LabelEq t u → Gen t b1 b2 → Gen u b1 b2.
Proof.
  intros Hr HG. pose proof (λ p, rname_at_rel t u p Hr) as Hn. pose proof (λ p, HasBnd_rel_1 t u p Hr) as Hb.
  destruct HG as [p r Hr' Ho H1|p r Hr' Ho H1 H2|p r Hr' Ho H1 H2|p Hr' H1 H2|p Hr' H1 H2|p Hr' H1 H2|p i Hr' Hi H1 H2|p i Hr' Hi H1 H2];
    rewrite Hn in Hr'.
  - eapply G_step; eauto.
  - eapply G_body_in; eauto.
  - eapply G_body_out; eauto.
  - eapply G_let_in; eauto.
  - eapply G_let_mid; eauto.
  - eapply G_let_out; eauto.
  - eapply G_case_in; eauto.
  - eapply G_case_out; eauto.
Qed.

Theorem Gen_rel t u b1 b2 : rtree_rel LabelEq t u → Gen t b1 b2 ↔ Gen u b1 b2.
Proof. intros Hr. split; [by apply Gen_rel_1|apply Gen_rel_1; by symmetry]. Qed.

Theorem BndIn_rel t u b : rtree_rel LabelEq t u → BndIn t b ↔ BndIn u b.
Proof. apply HasBnd_rel. Qed.

Theorem Flow_rel t u b1 b2 : rtree_rel LabelEq t u → Flow t b1 b2 ↔ Flow u b1 b2.
Proof.
  intros Hr. assert (Hrtc : ∀ t u, rtree_rel LabelEq t u → ∀ x y, rtc (Gen t) x y → rtc (Gen u) x y).
  { intros t' u' Hr' x y. induction 1; [constructor|eapply rtc_l; [by apply (Gen_rel_1 t' u')|done]]. }
  unfold Flow. rewrite !(BndIn_rel t u _ Hr). split; intros (? & ? & H); split_and!; try done.
  - by apply (Hrtc t u).
  - apply (Hrtc u t); [by symmetry|done].
Qed.

Theorem Comparable_rel t u b1 b2 : rtree_rel LabelEq t u → Comparable t b1 b2 ↔ Comparable u b1 b2.
Proof. intros Hr. unfold Comparable. by rewrite !(Flow_rel t u _ _ Hr). Qed.

Theorem Branch_rel t u S : rtree_rel LabelEq t u → Branch t S ↔ Branch u S.
Proof.
  intros Hr. unfold Branch, Chain, Comparable.
  setoid_rewrite (BndIn_rel t u _ Hr). setoid_rewrite (Flow_rel t u _ _ Hr). done.
Qed.
