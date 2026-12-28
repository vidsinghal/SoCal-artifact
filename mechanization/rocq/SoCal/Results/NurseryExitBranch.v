(** * Pending-location removal on a derivation branch (lem:nursery-exit-branch)

    The Rocq counterpart of Lean's [DNode.postN], [DNode.RemovesAs.rule],
    [FlowEdge.from_removal], [nursery_exit_branch_upto] and
    [lem_nursery_exit_branch] ([Results/NurseryExitBranch.lean]), on the
    boundary sets of [Results.ClaimFlow] ([BN]) and the removal forms of
    [Results.NurseryExit] ([RemovesAs]).

    - [PostN lab q]: the static boundary right after a removal node's own
      [N] subtraction — [Out(B)] at a T-DataConstructor or a T-App, the
      continuation's [In(J_c)] at a T-LetLoc-Advance-Tags. A boundary of
      the typing derivation, not a runtime state.
    - [Gen_from_removal]: the one edge out of a removal node's input ends
      at [PostN]. [Gen_tags_not_out]: T-LetLoc-Advance-Tags' generator never
      relates [In(B)] to [Out(B)] directly.
    - [first_N_loss]: the first boundary of a branch after [b] without [x]
      in [N], by the rank, and the branch edge into it (the argument of
      [first_loss] with [N] in place of [U]).
    - [lem_nursery_exit_branch]: in a valid, clause-complete derivation of
      an expression or a clause judgment, for a branch [β], [b ∈ β],
      [x ∈ N(b)] and [x ∉ N(Out)], [β] holds [In(B)] of a node [B] of one of
      lem:nursery-exit's four forms at an actual address, with [b ⪯ In(B)],
      [x ∈ N(In(B))], [x ∉ N(PostN(B))], the edge [In(B) ◁ PostN(B)] on [β],
      and [x ∈ N(c)] for every [c ∈ β] with [b ⪯ c ⪯ In(B)].

    The TeX's induction on the derivation is replaced, as in Lean, by the
    least boundary of the branch after [b] without [x]: its branch
    predecessor still holds [x] and the edge between them is a removal
    ([Gen_N_exit]). Termination is the finiteness of the branch (a list). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Decide Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Nursery Results.ClaimFlow Results.NurseryExit.

(** ** The boundary after a removal *)

(** [PostN(B)] for the node [B] at address [q] with label [lab]. *)
Definition PostN (lab : TLabel) (q : NodeAddr) : Bnd :=
  match lrule lab with
  | RTags _ _ => MkBnd (q ++ [0]) SIn
  | _ => MkBnd q SOut
  end.

(** A removal node is a T-DataConstructor, a T-App or a
    T-LetLoc-Advance-Tags. *)
Lemma RemovesAs_rule DD lab x :
  RemovesAs DD lab x → rule_name (lrule lab) = NDataR ∨ rule_name (lrule lab) = NAppR ∨ rule_name (lrule lab) = NTagsR.
Proof.
  destruct lab as [r J]. unfold RemovesAs. simpl.
  destruct r, J; simpl; intros H; try contradiction; first [by left|by right; left|by right; right].
Qed.

Lemma rname_at_label t q lab : label_at t q = Some lab → rname_at t q = Some (rule_name (lrule lab)).
Proof. intros Hl. unfold rname_at. by rewrite Hl. Qed.

(** The one edge out of a removal node's input ends at [PostN]. *)
Lemma Gen_from_removal DD t q lab x z :
  label_at t q = Some lab → RemovesAs DD lab x → Gen t (MkBnd q SIn) z → z = PostN lab q.
Proof.
  intros Hl Hrem Hg. pose proof (rname_at_label t q lab Hl) as Hrn.
  pose proof (RemovesAs_rule DD lab x Hrem) as Hr.
  inversion Hg as [p r Hr' Hos Hb|p r Hr' Hbr Hb Hb0|p r Hr' Hbr Hb Hb0|p Hr' Hb Hb0|p Hr' Hb0 Hb1
    |p Hr' Hb Hb1|p i Hr' Hi Hb Hbi|p i Hr' Hi Hb Hbi]; subst; rewrite Hrn in Hr'; injection Hr' as Hr'.
  - (* one step: not T-LetLoc-Advance-Tags *)
    subst r. unfold PostN. destruct (lrule lab); try done. exfalso. simpl in Hos.
    repeat destruct Hos as [Hos|Hos]; discriminate.
  - (* into a body: only T-LetLoc-Advance-Tags among the removal forms *)
    subst r. unfold PostN. destruct (lrule lab); try done; exfalso; simpl in Hr, Hbr;
      repeat destruct Hr as [Hr|Hr]; repeat destruct Hbr as [Hbr|Hbr]; discriminate.
  - exfalso. rewrite Hr' in Hr. repeat destruct Hr as [Hr|Hr]; discriminate.
  - exfalso. rewrite Hr' in Hr. repeat destruct Hr as [Hr|Hr]; discriminate.
Qed.

(** T-LetLoc-Advance-Tags' generator never relates [In(B)] to [Out(B)]. *)
Lemma Gen_tags_not_out t q lab :
  label_at t q = Some lab → rule_name (lrule lab) = NTagsR → ¬ Gen t (MkBnd q SIn) (MkBnd q SOut).
Proof.
  intros Hl Ht Hg. pose proof (rname_at_label t q lab Hl) as Hrn.
  inversion Hg as [p r Hr' Hos Hb| | | | | | |]; subst.
  rewrite Hrn, Ht in Hr'. injection Hr' as <-. by repeat destruct Hos as [Hos|Hos].
Qed.

(** ** The first loss of a pending location along a branch *)

(** The first boundary of the branch, after [b] and up to a branch member
    [w0] without [x], where [x] is no longer in [N], and the edge into it. *)
Lemma first_N_loss t S b w0 x :
  Branch t S → b ∈ S → w0 ∈ S → Flow t b w0 → x ∈ BN t b → x ∉ BN t w0 →
  ∃ c' d0, c' ∈ S ∧ d0 ∈ S ∧ Gen t c' d0 ∧ Flow t b c' ∧ x ∈ BN t c' ∧ x ∉ BN t d0 ∧
    ∀ d, d ∈ S → Flow t b d → x ∉ BN t d → rank t d0 ≤ rank t d.
Proof.
  intros HS Hb Hw0 Hbw0 Hx Hxw0.
  set (F := filter (λ d, Flow t b d ∧ x ∉ BN t d) S).
  assert (Hw0F : w0 ∈ F) by (apply elem_of_list_filter; split_and!; done).
  destruct (list_argmin (rank t) F _ Hw0F) as (d0 & Hd0F & Hmin).
  apply elem_of_list_filter in Hd0F as ((Hbd0 & Hxd0) & Hd0S).
  assert (Hne : b ≠ d0) by (intros <-; done).
  destruct (branch_pred t S b d0 HS Hb Hd0S Hbd0 Hne) as (c' & Hc'S & Hbc' & Hg).
  exists c', d0. split_and!; [done|done|done|done| |done|].
  - destruct (decide (x ∈ BN t c')) as [?|Hxc']; [done|]. exfalso.
    assert (Hc'F : c' ∈ F) by (apply elem_of_list_filter; split_and!; done).
    pose proof (Hmin c' Hc'F). pose proof (Gen_rank t _ _ Hg). lia.
  - intros d Hd Hbd Hxd. apply Hmin. apply elem_of_list_filter. split_and!; done.
Qed.

(** ** lem:nursery-exit-branch *)

Section nursery_exit_branch.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The least removal of [x] on the branch after [b], up to a branch
      member [w0] after [b] without [x]; [PostN(B)] is at or before [w0]. *)
  Theorem nursery_exit_branch_upto t S b w0 x :
    TValid DD FD t → Branch t S → b ∈ S → w0 ∈ S → Flow t b w0 → x ∈ BN t b → x ∉ BN t w0 →
    ∃ q lab, label_at t q = Some lab ∧ RemovesAs DD lab x ∧ MkBnd q SIn ∈ S ∧ Flow t b (MkBnd q SIn) ∧
      x ∈ BN t (MkBnd q SIn) ∧ x ∉ BN t (PostN lab q) ∧ Gen t (MkBnd q SIn) (PostN lab q) ∧
      PostN lab q ∈ S ∧ Flow t (PostN lab q) w0 ∧
      ∀ c, c ∈ S → Flow t b c → Flow t c (MkBnd q SIn) → x ∈ BN t c.
  Proof.
    intros Hv HS Hb Hw0 Hbw0 Hx Hxw0. pose proof HS as [[HSin HScmp] _].
    destruct (first_N_loss t S b w0 x HS Hb Hw0 Hbw0 Hx Hxw0)
      as (c' & d0 & Hc' & Hd0 & Hg & Hbc' & Hxc' & Hxd0 & Hmin).
    destruct (Gen_N_exit (DD := DD) (FD := FD) t c' d0 x Hv Hg Hxc' Hxd0) as (q & lab & Hl & -> & Hrem).
    pose proof (Gen_from_removal DD t q lab x d0 Hl Hrem Hg) as ->.
    exists q, lab. split_and!; try done.
    - (* [PostN(B)] is least, and comparable with [w0] *)
      destruct (HScmp _ _ Hd0 Hw0) as [?|Hw0d]; [done|].
      destruct (decide (w0 = PostN lab q)) as [->|Hne]; [by apply Flow_refl, HSin|]. exfalso.
      pose proof (Flow_rank_lt t _ _ Hw0d Hne). pose proof (Hmin w0 Hw0 Hbw0 Hxw0). lia.
    - (* continuity: a boundary without [x] up to [In(B)] would precede [PostN(B)] *)
      intros c Hc Hbc Hcq. destruct (decide (x ∈ BN t c)) as [?|Hxc]; [done|]. exfalso.
      pose proof (Hmin c Hc Hbc Hxc). pose proof (Flow_rank t _ _ Hcq). pose proof (Gen_rank t _ _ Hg). lia.
  Qed.

  (** lem:nursery-exit-branch (Pending-location removal on a derivation
      branch). Let [t] be a valid, clause-complete derivation of the
      expression judgment or of T-Pattern's clause judgment, [S] a branch,
      [b ∈ S], [x ∈ N(b)] and [x ∉ N(Out(t))]. Then [S] holds the input
      [In(B)] of a node [B] at an actual address [q], of one of
      lem:nursery-exit's four forms ([RemovesAs]), with [b ⪯ In(B)],
      [x ∈ N(In(B))], [x ∉ N(PostN(B))], the edge [In(B) ◁ PostN(B)] with
      [PostN(B) ∈ S], and [x ∈ N(c)] for every [c ∈ S] with
      [b ⪯ c ⪯ In(B)]. *)
  Theorem lem_nursery_exit_branch t S b x :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Branch t S → b ∈ S →
    x ∈ BN t b → x ∉ BN t (MkBnd [] SOut) →
    ∃ q lab, label_at t q = Some lab ∧ RemovesAs DD lab x ∧ MkBnd q SIn ∈ S ∧ Flow t b (MkBnd q SIn) ∧
      x ∈ BN t (MkBnd q SIn) ∧ x ∉ BN t (PostN lab q) ∧ Gen t (MkBnd q SIn) (PostN lab q) ∧
      PostN lab q ∈ S ∧
      ∀ c, c ∈ S → Flow t b c → Flow t c (MkBnd q SIn) → x ∈ BN t c.
  Proof.
    intros Hv Hcc HE HS Hb Hx Hout. pose proof HS as [[HSin _] _].
    pose proof (branch_root_out (DD := DD) (FD := FD) t S Hv Hcc HE HS) as Hro.
    assert (Hbo : Flow t b (MkBnd [] SOut)) by (apply (sandwich (DD := DD) (FD := FD) t Hv Hcc HE b); by apply HSin).
    destruct (nursery_exit_branch_upto t S b (MkBnd [] SOut) x Hv HS Hb Hro Hbo Hx Hout)
      as (q & lab & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & H9).
    exists q, lab. done.
  Qed.
End nursery_exit_branch.
