(** * lem:entry-provenance and lem:call-order: examples

    Prefix [exep_]. On the document's derivation [t1] ([Examples.Typing]:
    [let p = MkP L^{R.(Node,1)} in letloc L₁ = advanceField … in letloc L₂ =
    advanceTags … in let y = Leaf L₂ in letloc L₃ = after … in let z = Leaf L₃
    in Node L …]) and on [tret] ([Examples.Nursery]: [let p = MkP L^{R.(Node,1)}
    in p]). Both are valid and clause-complete. Observations are at the root's
    [Θ]. Every sequence below is an actual [WitSeq] at actual addresses.

    Positive theorem applications:
    - [exep_same_and_self] (empty sequence; constructor at its own
      position; two sequences with one endpoint): across [Leaf L₂^R] at
      [[1;0;0;0]], from its input to its output, the entry at [R.ε] is [L₂^R]
      both times. The empty sequence is in case 1 and the one-step sequence
      of the [Leaf]'s self-replacement in case 3. So "exactly one" holds of
      each sequence, not of the endpoint [E'] (the stronger reading fails
      here).
    - [exep_letloc]: across T-LetLoc-Advance-Field at [[1]], the entry at
      [R.ε] goes from [L^R] to [L₁^R]; the one-step sequence is in case 2,
      produced at [[1]].
    - [exep_ctor_deep] (constructor replacement at a strict prefix): across
      [Node L^R […]] at [[1;0;0;1;0;1]], at [R.(Node,1)], the entry goes from
      [L₃^{R.(Node,1)}] to [L^{R.(Node,1)}]. The sequence is in case 3 at a
      strict prefix: the constructor's own block writes [R.(Node,1)] and its
      own read is [R.ε]; every trace of its subderivation writes
      [R.(Node,1)] and reads it nowhere.
    - [exep_prov_local] (call-order item 1; interval-local exclusion): from
      [In([1;0;0;1;0])] to [In([1;0;0;1;0;0])], [L₃^{R.(Node,1)}] is pending at
      the later boundary. The [letloc] at [[1;0;0;1]] binds [L₃], so a global
      no-binder hypothesis ([pending_back]'s) fails. No [letloc] on the
      interval binds it, and [call_order_prov] gives the membership at the
      earlier boundary.
    - [exep_first_removal] (call-order item 2): in [tret], from the root's
      input, on every branch through it, the first removal of
      [L^{R.(Node,1)}] is the [MkP] at [[0]] (its destination form). The
      membership is at [In([0])], the absence at [PostN = Out([0])]. That
      immediate post-removal boundary is not the derivation's conclusion
      [Out([])], although the location is absent there too.
    - [exep_pending_self] (call-order item 4 with a constructor
      self-replacement): from [In([1;0])] (T-LetLoc-Advance-Tags) to
      [In([1;0;0;0])] ([Leaf L₂^R]), the entry [L₂^R] is pending at the later
      boundary. The one-step sequence (the tag advance) is in case 2. Appending
      the [Leaf]'s self-replacement at the later boundary itself gives a
      witnessing sequence in case 3. The theorem still concludes that [L₂^R]
      is built on an intervening [letloc]'s atom.
    - [exep_local_region_witseq] (the witnessing-sequence audit):
      [Examples.EntryFollows.ex_local_region] shows that no [EntryStep] lies
      between [In([])] and [In([0;0])] of [Examples.ClaimMask.tb]. Every
      source witnessing sequence there ([WitSeq]: the producing rule's input
      between the two boundaries, both ends included) is empty too, so that
      example's "every witnessing sequence there is trivial" holds of
      [WitSeq].

    Counterexamples to stronger readings, inside the examples above:
    - "exactly one case holds of [E']" (Lean
      [Findings/EntryProvenance.lean]): [exep_same_and_self].
    - "no witnessing sequence of a pending entry is in case (c)" (Lean
      [Findings/CallOrder.lean]): [exep_pending_self].
    - "a global no-binder hypothesis is needed for item 1": [exep_prov_local]
      (the global form fails, the theorem applies).

    Gap: [t1] has no T-Case and no T-App, so the examples read the items at
    an arbitrary boundary [b]. Item 1's locality is shown over an interval,
    not over a sibling clause. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Decide Names
  Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains Typing
  Results.Typing Coherent Results.Coherent Results.AllocDomain Flow Results.Flow Results.Nursery Results.OutputAtoms
  Results.ClaimFlow Results.NurseryClear Results.NurseryExit Results.NurseryExitBranch Traces Results.EntryFollows
  Results.EntryProvenance Results.CallOrder
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.Nursery.
From SoCal Require Examples.ClaimMask.

Lemma exep_cc_t1 : ClauseComplete t1.
Proof. exact cc_t1. Qed.

Lemma exep_cc_tret : ClauseComplete tret.
Proof. unfold tret, t1leaf, leaf. cc_tac. Qed.

Lemma exep_theta : judg_theta (tconcl t1) = Θb.
Proof. reflexivity. Qed.

Lemma exep_branch t b b' : Flow t b b' → ∃ S, Branch t S ∧ b ∈ S ∧ b' ∈ S.
Proof. intros H. apply comparable_iff_branch. by left. Qed.

Notation q4 := [1; 0; 0; 0].
Notation q7 := [1; 0; 0; 1; 0; 1].

(** ** Empty sequence, self-replacement, one endpoint *)

Lemma exep_rep_leaf : RepBy DD pR (lr L2) (lr L2) (rlabel t4leaf).
Proof. cbn. left. split_and!; [reflexivity|reflexivity|obs]. Qed.

Example exep_same_and_self :
  Flow t1 (MkBnd q4 SIn) (MkBnd q4 SOut) ∧
  ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q4 SIn)) pR (OLoc (lr L2)) ∧
  ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q4 SOut)) pR (OLoc (lr L2)) ∧
  WitSeq DD t1 (MkBnd q4 SIn) (MkBnd q4 SOut) pR (lr L2) [] (lr L2) ∧
  WitSeq DD t1 (MkBnd q4 SIn) (MkBnd q4 SOut) pR (lr L2) [(lr L2, q4)] (lr L2) ∧
  ProvSame (lr L2) (lr L2) [] ∧
  ProvCtor DD t1 (MkBnd q4 SIn) (MkBnd q4 SOut) Θb pR (lr L2) [(lr L2, q4)] ∧
  ¬ ProvSame (lr L2) (lr L2) [(lr L2, q4)] ∧
  ¬ ProvCtor DD t1 (MkBnd q4 SIn) (MkBnd q4 SOut) Θb pR (lr L2) [].
Proof.
  assert (Hf : Flow t1 (MkBnd q4 SIn) (MkBnd q4 SOut)) by by_decide.
  assert (H1 : WitSeq DD t1 (MkBnd q4 SIn) (MkBnd q4 SOut) pR (lr L2) [(lr L2, q4)] (lr L2)).
  { split; [|done]. split_and!; [done|done|]. exists (rlabel t4leaf).
    split_and!; [reflexivity|exact exep_rep_leaf|by_decide|done]. }
  assert (Hin : ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q4 SIn)) pR (OLoc (lr L2))) by (rewrite exep_theta; obs).
  assert (Hout : ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q4 SOut)) pR (OLoc (lr L2))) by (rewrite exep_theta; obs).
  destruct (lem_entry_provenance (FD := []) t1 _ _ pR (lr L2) (lr L2) valid_t1 exep_cc_t1 I Hf Hin Hout) as [_ Hall].
  destruct (Hall _ H1) as ([Hs|[Hl|Hc]] & _ & _ & _); rewrite exep_theta in *.
  - by destruct Hs.
  - (* the producer at [q4] is not a [letloc] *)
    destruct Hl as (p & l & le & Hlast & (lab & e & Θ & G & Ω & τ & Ω' & Hlab & Hrl & _) & _).
    injection Hlast as <-. cbn in Hlab. injection Hlab as <-. discriminate Hrl.
  - split_and!; [done|done|done|done|done|done|exact Hc| |].
    + by intros [? _].
    + by intros (p & _ & _ & ? & _).
Qed.

(** ** A [letloc]-produced replacement *)

Example exep_letloc :
  ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd [1] SIn)) pR (OLoc (lr Lb)) ∧
  ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd [1; 0] SIn)) pR (OLoc (lr L1)) ∧
  WitSeq DD t1 (MkBnd [1] SIn) (MkBnd [1; 0] SIn) pR (lr Lb) [(lr L1, [1])] (lr L1) ∧
  ProvLetloc t1 (MkBnd [1] SIn) (MkBnd [1; 0] SIn) (lr L1) [(lr L1, [1])].
Proof.
  assert (Hin : ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd [1] SIn)) pR (OLoc (lr Lb))) by (rewrite exep_theta; obs).
  assert (Hout : ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd [1; 0] SIn)) pR (OLoc (lr L1))) by (rewrite exep_theta; obs).
  assert (Hs : WitSeq DD t1 (MkBnd [1] SIn) (MkBnd [1; 0] SIn) pR (lr Lb) [(lr L1, [1])] (lr L1)).
  { split; [|done]. split_and!; [done|done|]. exists (rlabel t2).
    split_and!; [reflexivity|cbn; split_and!; reflexivity|by_decide|by_decide]. }
  destruct (lem_entry_provenance (FD := []) t1 (MkBnd [1] SIn) (MkBnd [1; 0] SIn) pR (lr Lb) (lr L1) valid_t1 exep_cc_t1 I
    ltac:(by_decide) Hin Hout) as [_ Hall].
  destruct (Hall _ Hs) as ([[? _]|[Hl|Hc]] & _); [done| |].
  - by split_and!.
  - exfalso. destruct Hc as (p & lab & ld & Hlast & Hlab & Hn & _). injection Hlast as <-. cbn in Hlab.
    injection Hlab as <-. discriminate Hn.
Qed.

(** ** A constructor replacement at a strict prefix *)

Lemma exep_desc : DescAt DD Θb pR [κN1].
Proof. exists Tree. split; [reflexivity|]. exists Tree, [κN1]. split_and!; [constructor|apply PathOf_Tree_N1|reflexivity]. Qed.

Lemma exep_rep_node : RepBy DD pRN (MkLoc L3 pRN) (MkLoc Lb pRN) (rlabel t7).
Proof.
  cbn. right. split_and!; [reflexivity|reflexivity| |exact exep_desc|obs]. exists [κN1]. split; [done|reflexivity].
Qed.

Example exep_ctor_deep :
  ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q7 SIn)) pRN (OLoc (MkLoc L3 pRN)) ∧
  ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q7 SOut)) pRN (OLoc (MkLoc Lb pRN)) ∧
  WitSeq DD t1 (MkBnd q7 SIn) (MkBnd q7 SOut) pRN (MkLoc L3 pRN) [(MkLoc Lb pRN, q7)] (MkLoc Lb pRN) ∧
  data_dest (rlabel t7) = Some (lr Lb) ∧ loc_pos (lr Lb) ≠ pRN ∧
  CtorDeep DD t1 q7 (rlabel t7) (lr Lb) Θb pRN ∧ OwnRead DD (rlabel t7) pR.
Proof.
  assert (Hin : ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q7 SIn)) pRN (OLoc (MkLoc L3 pRN))) by (rewrite exep_theta; obs).
  assert (Hout : ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q7 SOut)) pRN (OLoc (MkLoc Lb pRN))) by (rewrite exep_theta; obs).
  assert (Hs : WitSeq DD t1 (MkBnd q7 SIn) (MkBnd q7 SOut) pRN (MkLoc L3 pRN) [(MkLoc Lb pRN, q7)] (MkLoc Lb pRN)).
  { split; [|done]. split_and!; [done|done|]. exists (rlabel t7).
    split_and!; [reflexivity|exact exep_rep_node|by_decide|by_decide]. }
  destruct (lem_entry_provenance (FD := []) t1 (MkBnd q7 SIn) (MkBnd q7 SOut) pRN (MkLoc L3 pRN) (MkLoc Lb pRN) valid_t1
    exep_cc_t1 I ltac:(by_decide) Hin Hout) as [_ Hall].
  destruct (Hall _ Hs) as ([[? _]|[Hl|Hc]] & _); [done| |].
  - exfalso. destruct Hl as (p & l & le & Hlast & (lab & e & Θ & G & Ω & τ & Ω' & Hlab & Hrl & _) & _).
    injection Hlast as <-. cbn in Hlab. injection Hlab as <-. discriminate Hrl.
  - rewrite exep_theta in Hc. destruct Hc as (p & lab & ld & Hlast & Hlab & Hn & Hd & HE & Hreg & Hpre & Hown & Hdeep & _).
    injection Hlast as <-. cbn in Hlab. injection Hlab as <-. cbn in Hd. injection Hd as <-.
    assert (Hne : loc_pos (lr Lb) ≠ pRN) by discriminate.
    split_and!; [done|done|done|reflexivity|done|by apply Hdeep|].
    unfold OwnRead. cbn. by left.
Qed.

(** ** Call-order item 1: exclusion on the interval, not globally *)

Definition exep_b : Bnd := MkBnd [1; 0; 0; 1; 0] SIn.
Definition exep_b' : Bnd := MkBnd [1; 0; 0; 1; 0; 0] SIn.

Definition interval_addrs (t : rtree TLabel) (K K' : Bnd) (qs : list NodeAddr) : bool :=
  forallb (λ p, negb (bool_decide (Flow t K (MkBnd p SIn))) || negb (bool_decide (Flow t (MkBnd p SIn) K')) ||
    bool_decide (p ∈ qs)) (addrs t).

Lemma interval_addrs_spec t K K' qs : interval_addrs t K K' qs = true →
  ∀ p, is_Some (subtree_at t p) → Flow t K (MkBnd p SIn) → Flow t (MkBnd p SIn) K' → p ∈ qs.
Proof.
  intros H p Hp H1 H2. unfold interval_addrs in H. rewrite forallb_forall in H.
  assert (Hp' : p ∈ addrs t) by (by apply elem_of_addrs). apply elem_of_list_In in Hp'. specialize (H p Hp').
  repeat (apply orb_prop in H as [H|H]).
  all: first [by apply bool_decide_eq_true in H|exfalso; apply negb_true_iff, bool_decide_eq_false in H; done].
Qed.

Example exep_prov_local :
  MkLoc L3 pRN ∈ BN t1 exep_b' ∧
  LetlocAt t1 [1; 0; 0; 1] (lr L3) (LAfter (MkLTy Tree (lr L2))) ∧
  ¬ (∀ p l le, LetlocAt t1 p l le → loc_atom l ≠ L3) ∧
  ∀ S, Branch t1 S → exep_b ∈ S → exep_b' ∈ S → MkLoc L3 pRN ∈ BN t1 exep_b.
Proof.
  assert (Hlet : LetlocAt t1 [1; 0; 0; 1] (lr L3) (LAfter (MkLTy Tree (lr L2)))).
  { exists (rlabel t5), e6, Θb, (MkTyCtx Γ4 Σ4 C2), Ω4, tT, Ωf. split_and!; reflexivity. }
  assert (Hx : MkLoc L3 pRN ∈ BN t1 exep_b') by (change (MkLoc L3 pRN ∈ N5); unfold N5; set_solver).
  split_and!; [done|done| |].
  - intros H. by apply (H _ _ _ Hlet).
  - intros S HS Hb Hb'. apply (call_order_prov (DD := DD) (FD := []) t1 S exep_b exep_b' _ valid_t1 HS Hb Hb'
      ltac:(by_decide) Hx).
    intros p l le (lab & e & Θ & G & Ω & τ & Ω' & Hlab & Hrl & _) _ H1 H2.
    assert (Hp : is_Some (subtree_at t1 p)).
    { unfold label_at in Hlab. destruct (subtree_at t1 p); [by eexists|done]. }
    pose proof (interval_addrs_spec t1 exep_b exep_b' [[1; 0; 0; 1; 0]; [1; 0; 0; 1; 0; 0]] eq_refl p Hp H1 H2) as Hq.
    exfalso. repeat (apply elem_of_cons in Hq as [->|Hq]); [| |by apply not_elem_of_nil in Hq];
      cbn in Hlab; injection Hlab as <-; discriminate Hrl.
Qed.

(** ** Call-order item 2: the first removal, its boundaries *)

Example exep_first_removal :
  (∃ S, Branch tret S ∧ MkBnd [] SIn ∈ S) ∧
  ∀ S, Branch tret S → MkBnd [] SIn ∈ S →
    ∃ q lab, label_at tret q = Some lab ∧ RemovesAs DD lab lf ∧ q = [0] ∧ PostN lab q = MkBnd [0] SOut ∧
      MkBnd [0] SIn ∈ S ∧ MkBnd [0] SOut ∈ S ∧ lf ∈ BN tret (MkBnd [0] SIn) ∧ lf ∉ BN tret (MkBnd [0] SOut) ∧
      MkBnd [0] SOut ≠ MkBnd [] SOut ∧ lf ∉ BN tret (MkBnd [] SOut) ∧
      (∀ c, c ∈ S → Flow tret (MkBnd [] SIn) c → lf ∉ BN tret c → Flow tret (MkBnd [0] SOut) c).
Proof.
  split.
  - destruct (exep_branch tret (MkBnd [] SIn) (MkBnd [] SIn) ltac:(by_decide)) as (S & HS & Hb & _). by exists S.
  - intros S HS Hb.
    assert (Hx : lf ∈ BN tret (MkBnd [] SIn)) by (change (lf ∈ N0); unfold N0; set_solver).
    assert (Hout : lf ∉ BN tret (MkBnd [] SOut)) by (change (lf ∉ N1); unfold N1; set_solver).
    destruct (call_order_removal (DD := DD) (FD := []) tret S _ lf valid_tret exep_cc_tret I HS Hb Hx Hout)
      as (q & lab & Hl & Hrem & HqS & _ & Hxq & Hxp & _ & HpS & _ & Hleast & _).
    assert (Hq : q = [0]).
    { assert (Hp : is_Some (subtree_at tret q)) by (unfold label_at in Hl; destruct (subtree_at tret q); [by eexists|done]).
      apply elem_of_addrs in Hp. cbn in Hp.
      repeat (apply elem_of_cons in Hp as [->|Hp]); try (by apply not_elem_of_nil in Hp); try done;
        cbn in Hl; injection Hl as <-; cbn in Hrem; contradiction. }
    subst q. cbn in Hl. injection Hl as <-.
    exists [0], (rlabel t1leaf). split_and!; try done.
Qed.

(** ** Call-order item 4: a pending entry, with a constructor self-replacement *)

Lemma exep_rep_tags : RepBy DD pR (lr L1) (lr L2) (rlabel t3).
Proof. cbn. left. split_and!; reflexivity. Qed.

Example exep_pending_self :
  lr L2 ∈ BN t1 (MkBnd q4 SIn) ∧
  WitSeq DD t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) pR (lr L1) [(lr L2, [1; 0])] (lr L2) ∧
  WitSeq DD t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) pR (lr L1) [(lr L2, [1; 0]); (lr L2, q4)] (lr L2) ∧
  ProvLetloc t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) (lr L2) [(lr L2, [1; 0])] ∧
  ProvCtor DD t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) Θb pR (lr L2) [(lr L2, [1; 0]); (lr L2, q4)] ∧
  LetlocBetween t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) L2.
Proof.
  assert (Hin : ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd [1; 0] SIn)) pR (OLoc (lr L1))) by (rewrite exep_theta; obs).
  assert (Hout : ObsAt DD (judg_theta (tconcl t1)) (BA t1 (MkBnd q4 SIn)) pR (OLoc (lr L2))) by (rewrite exep_theta; obs).
  assert (Hx : lr L2 ∈ BN t1 (MkBnd q4 SIn)) by (change (lr L2 ∈ N3); unfold N3; set_solver).
  assert (Hst : WitStep DD t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) pR (lr L1) (lr L2, [1; 0])).
  { split_and!; [done|done|]. exists (rlabel t3). split_and!; [reflexivity|exact exep_rep_tags|by_decide|by_decide]. }
  assert (Hst2 : WitStep DD t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) pR (lr L2) (lr L2, q4)).
  { split_and!; [done|done|]. exists (rlabel t4leaf). split_and!; [reflexivity|exact exep_rep_leaf|by_decide|by_decide]. }
  assert (Hs1 : WitSeq DD t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) pR (lr L1) [(lr L2, [1; 0])] (lr L2)) by done.
  assert (Hs2 : WitSeq DD t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) pR (lr L1) [(lr L2, [1; 0]); (lr L2, q4)] (lr L2)) by done.
  destruct (lem_entry_provenance (FD := []) t1 (MkBnd [1; 0] SIn) (MkBnd q4 SIn) pR (lr L1) (lr L2) valid_t1 exep_cc_t1 I
    ltac:(by_decide) Hin Hout) as [_ Hall].
  split_and!; [done|done|done| | |].
  - destruct (Hall _ Hs1) as ([[? _]|[Hl|Hc]] & _); [done|done|]. exfalso.
    destruct Hc as (p & lab & ld & Hlast & Hlab & Hn & _). injection Hlast as <-. cbn in Hlab. injection Hlab as <-.
    discriminate Hn.
  - destruct (Hall _ Hs2) as ([[? _]|[Hl|Hc]] & _); [done| |by rewrite exep_theta in Hc]. exfalso.
    destruct Hl as (p & l & le & Hlast & (lab & e & Θ & G & Ω & τ & Ω' & Hlab & Hrl & _) & _).
    injection Hlast as <-. cbn in Hlab. injection Hlab as <-. discriminate Hrl.
  - destruct (call_order_pending_entry (DD := DD) (FD := []) t1 _ _ pR (lr L1) (lr L2) valid_t1 I Hout Hx _ Hs2)
      as [Heq|H]; [discriminate Heq|exact H].
Qed.

(** ** The witnessing-sequence audit: [ex_local_region] read over [WitSeq] *)

Example exep_local_region_witseq ss l' :
  WitSeq DD Examples.ClaimMask.tb (MkBnd [] SIn) (MkBnd [0; 0] SIn) (MkPos (MkRegion 81) [])
    (MkLoc (MkAtom 81) (MkPos (MkRegion 81) [])) ss l' →
  ss = [] ∧ l' = MkLoc (MkAtom 81) (MkPos (MkRegion 81) []).
Proof.
  destruct ss as [|s ss]; simpl; [done|]. intros ((_ & _ & lab & Hl & Hr & H1 & H2) & _).
  assert (Hp : is_Some (subtree_at Examples.ClaimMask.tb s.2))
    by (unfold label_at in Hl; destruct (subtree_at Examples.ClaimMask.tb s.2); [by eexists|done]).
  pose proof (interval_addrs_spec Examples.ClaimMask.tb (MkBnd [] SIn) (MkBnd [0; 0] SIn) [[]; [0]; [0; 0]] eq_refl
    s.2 Hp H1 H2) as Hq.
  destruct s as [l1 q]. simpl in *.
  repeat (apply elem_of_cons in Hq as [->|Hq]; [cbn in Hl; injection Hl as <-; cbn in Hr; done|]).
  by apply elem_of_nil in Hq.
Qed.
