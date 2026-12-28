(** * Chains, predecessors and roots: facts

    [ChainRoot] is functional with no hypothesis on [C]; its inductive
    form is the definition's finite-sequence text; the root stands at the
    location's own position; and [FieldChain] at index 1 holds exactly at
    the starting location, with no [C] equation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Envs Chains.

Lemma Loc_eta (l : Loc) : l = MkLoc (loc_atom l) (loc_pos l).
Proof. by destruct l. Qed.

(** The root is unique: [C] is a map, so each location has at most one
    predecessor edge, and the walk stops exactly outside [FieldLinks(C)]. *)
Lemma ChainRoot_functional C l r1 r2 : ChainRoot C l r1 → ChainRoot C l r2 → r1 = r2.
Proof.
  intros H1. revert r2. induction H1 as [l Hn|l l' K k t r Hc Hp H IH]; intros r2 H2.
  - inversion H2 as [|? l2 K2 k2 t2 ? Hc2]; subst; [done|]. exfalso. apply Hn. by exists l2, K2, k2, t2.
  - inversion H2 as [? Hn2|? l2 K2 k2 t2 ? Hc2 Hp2 H2']; subst.
    + exfalso. apply Hn2. by exists l', K, k, t.
    + rewrite Hc in Hc2. injection Hc2 as <- <- <- <-. by apply IH.
Qed.

(** The root stands at the location's position. *)
Lemma ChainRoot_pos C l r : ChainRoot C l r → loc_pos r = loc_pos l.
Proof. induction 1 as [|l l' K k t r _ Hp _ IH]; [done|by rewrite IH]. Qed.

(** The root is outside [FieldLinks(C)]. *)
Lemma ChainRoot_root C l r : ChainRoot C l r → ¬ InFieldLinks C r.
Proof. by induction 1. Qed.

(** At [k = 0]: a location outside [FieldLinks(C)] is its own root. *)
Lemma ChainRoot_self C l : ¬ InFieldLinks C l → ChainRoot C l l.
Proof. apply CR_base. Qed.

(** The inductive relation is the definition's finite-sequence text. *)
Theorem ChainRoot_iff_seq C l r : ChainRoot C l r ↔ ChainRootSeq C l r.
Proof.
  split.
  - induction 1 as [l Hn|l l' K k t r Hc Hp H IH].
    + exists [loc_atom l]. split_and!; [simpl; lia|done| |].
      * exists (loc_atom l). split_and!; [done|apply Loc_eta|done].
      * intros i Hi1 Hi2. simpl in Hi2. lia.
    + destruct IH as (Ls & Hlen & Hlast & (a0 & H0 & -> & Hroot) & Hsteps).
      exists (Ls ++ [loc_atom l]). rewrite length_app. simpl. split_and!.
      * lia.
      * rewrite lookup_app_r by lia. by replace (length Ls + 1 - 1 - length Ls) with 0 by lia.
      * exists a0. split_and!; [by rewrite lookup_app_l by lia|by rewrite Hp|done].
      * intros i Hi1 Hi2. destruct (decide (i = length Ls)) as [->|Hne].
        -- exists (loc_atom l), (loc_atom l'), K, k, t. split_and!.
           ++ rewrite lookup_app_r by lia. by rewrite Nat.sub_diag.
           ++ by rewrite lookup_app_l by lia.
           ++ rewrite <-Loc_eta, Hc. do 2 f_equal. rewrite <-Hp. apply Loc_eta.
        -- destruct (Hsteps i ltac:(lia) ltac:(lia)) as (ai & ai1 & K' & k' & t' & Hi & Hi1' & Hci).
           exists ai, ai1, K', k', t'. split_and!; [by rewrite lookup_app_l by lia|by rewrite lookup_app_l by lia|].
           by rewrite <-Hp.
  - intros (Ls & Hlen & Hlast & (a0 & H0 & Hr & Hroot) & Hsteps).
    remember (length Ls - 1) as n eqn:Hn. revert Ls l Hlen Hlast H0 Hr Hroot Hsteps Hn.
    induction n as [|n IH]; intros Ls l Hlen Hlast H0 Hr Hroot Hsteps Hn.
    + rewrite Hlast in H0. injection H0 as <-. rewrite <-Loc_eta in Hr. subst r.
      by apply CR_base.
    + destruct (Hsteps (S n) ltac:(lia) ltac:(lia)) as (ai & ai1 & K & k & t & Hi & Hi1 & Hc).
      rewrite Hlast in Hi. injection Hi as <-. rewrite <-Loc_eta in Hc.
      apply (CR_step _ _ _ _ _ _ _ Hc); [done|].
      apply (IH (take (S n) Ls) (MkLoc ai1 (loc_pos l))).
      * rewrite length_take. lia.
      * rewrite lookup_take by lia. simpl. by replace (S n - 1) with n in Hi1 by lia.
      * by rewrite lookup_take by lia.
      * done.
      * done.
      * intros i Hi1' Hi2'.
        destruct (Hsteps i ltac:(lia) ltac:(lia)) as (bi & bi1 & K' & k' & t' & Hb & Hb1 & Hcb).
        exists bi, bi1, K', k', t'. split_and!; [by rewrite lookup_take by lia|by rewrite lookup_take by lia|done].
      * rewrite length_take. lia.
Qed.

(** [FieldChain] at index 1: no [C] equation, the chain is its start. *)
Lemma FieldChain_one DD C l0 K l' : FieldChain DD C l0 K 1 l' ↔ l' = l0.
Proof.
  split.
  - intros (_ & Hp & Ls & Hlen & H0 & H1 & _). simpl in H1. rewrite H0 in H1. injection H1 as Ha.
    rewrite (Loc_eta l'), (Loc_eta l0). by rewrite Ha, Hp.
  - intros ->. split_and!; [lia|done|]. exists [loc_atom l0]. split_and!; try done. intros k Hk1 Hk2. lia.
Qed.

(** At index 0 there is no chain: [L_{j-1}] does not exist. *)
Lemma FieldChain_zero DD C l0 K l' : ¬ FieldChain DD C l0 K 0 l'.
Proof. intros [? _]. lia. Qed.
