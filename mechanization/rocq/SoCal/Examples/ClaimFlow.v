(** * Consumption along branches, claim sites and constraint provenance: examples

    On [Examples.ResultRoot]'s [h1], the derivation of
    [let p = MkP L^{R.(Node,1)} in letloc L1 = advanceField(L, Node, 1, …) in
     letloc L2 = advanceTags(L1, Node) in let y = Leaf L2 in
     letloc L3 = after(Tree@L2) in let z = Leaf L3 in Node L [p; y; z]]
    at [C = ∅] (a function body; its output [U] is [{L^R}], at the empty
    path). The final constructor stands at [pN = [1;0;0;1;0;1]].
    - [ex_site_factored], [ex_site_chain]: the constructor consumes the
      factored field [L^{R.(Node,1)}] and the self-recursive chain
      locations [L2^R], [L3^R] — the two shapes lem:claim-site names,
      exhibited at the actual node (by computation, not by applying the
      lemma), the chain locations as keys of its [C]; no other node
      consumes them.
    - [ex_cenv_provenance]: the constructor's [C] is the three enclosing
      [letloc]s' entries, each at its own address [a₀] with
      [pN = a₀ ++ 0 :: r] (lem:cenv); the root's [C] is empty.
    - [ex_first_across_let]: the factored field, introduced by [MkP] at
      [[0]], is first consumed after crossing T-Let's edge from its first
      premise to its second ([Out([0]) ◁ In([1])]); on every branch through
      [In([0])] the first consumer is the constructor at [pN]
      (cor:claim-removal-first), and the field is in [U] all the way.
    - [ex_branches], [ex_equal_subtrees]: [Examples.TypingMore]'s two-clause
      case: a branch exists through a clause; every branch through the case
      enters exactly one clause (lem:uenv-flow-facts' [branch_one_clause]),
      and one through clause 1 holds neither boundary of clause 2; and on
      [Examples.Flow]'s tree with two equal clause subtrees the boundary
      sets agree while the boundaries stay apart and incomparable — flow and
      the boundary sets are by address. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.ResultRoot Examples.TypingMore Examples.Flow.

Definition pN : NodeAddr := [1; 0; 0; 1; 0; 1].

(** A consumption is at a node of the tree. *)
Lemma Consumes_addr t c x : Consumes t c x → c ∈ addrs t.
Proof. intros ((s & _ & _ & _ & Hs & _) & _). apply elem_of_addrs. by rewrite Hs. Qed.

(** ** The two shapes of a removal *)

Lemma Consumes_h1 x : x ∈ BU h1 (MkBnd pN SIn) → x ∉ BU h1 (MkBnd pN SOut) → Consumes h1 pN x.
Proof. intros H1 H2. split; [|done]. exists h7, [P; Tree; Tree], [L1], [L2; L3]. done. Qed.

(** Only [pN] removes anything from [U] in [h1]. *)
(** The check, computed. *)
Definition only_at (t : rtree TLabel) (xs : list Loc) (q : NodeAddr) : bool :=
  forallb (λ c, forallb (λ x, negb (bool_decide (rname_at t c = Some NDataR)) ||
    negb (bool_decide (x ∈ BU t (MkBnd c SIn))) || bool_decide (x ∈ BU t (MkBnd c SOut)) ||
    bool_decide (c = q)) xs) (addrs t).

Lemma only_at_spec t xs q : only_at t xs q = true →
  Forall (λ c, ∀ x, x ∈ xs → rname_at t c = Some NDataR → x ∈ BU t (MkBnd c SIn) → x ∉ BU t (MkBnd c SOut) →
    c = q) (addrs t).
Proof.
  intros H. apply Forall_forall. intros c Hc x Hx Hr H1 H2. unfold only_at in H.
  rewrite forallb_forall in H. apply elem_of_list_In in Hc. specialize (H c Hc). rewrite forallb_forall in H.
  apply elem_of_list_In in Hx. specialize (H x Hx).
  apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]|]|].
  - exfalso. apply negb_true_iff, bool_decide_eq_false in H. done.
  - exfalso. apply negb_true_iff, bool_decide_eq_false in H. done.
  - exfalso. apply bool_decide_eq_true in H. done.
  - by apply bool_decide_eq_true in H.
Qed.

Lemma h1_only_pN : Forall (λ c, ∀ x, x ∈ [lf; lr L2; lr L3] → rname_at h1 c = Some NDataR →
  x ∈ BU h1 (MkBnd c SIn) → x ∉ BU h1 (MkBnd c SOut) → c = pN) (addrs h1).
Proof. apply only_at_spec. reflexivity. Qed.

Example ex_site_factored :
  Consumes h1 pN lf ∧
  (∀ c, Consumes h1 c lf → c = pN) ∧
  lf = MkLoc Lb (pos_extend pR [MkKey Node 1]) ∧ 1 ≤ num_factored [P; Tree; Tree] Tree.
Proof.
  split_and!.
  - apply Consumes_h1; by_decide.
  - intros c Hc. pose proof (Consumes_addr _ _ _ Hc) as Ha. pose proof (rname_Consumes _ _ _ Hc) as Hr.
    destruct Hc as (_ & H1 & H2).
    pose proof h1_only_pN as Honly. rewrite Forall_forall in Honly. exact (Honly c Ha lf ltac:(by left) Hr H1 H2).
  - reflexivity.
  - by_decide.
Qed.

Example ex_site_chain :
  Consumes h1 pN (lr L2) ∧ Consumes h1 pN (lr L3) ∧
  (∀ c, Consumes h1 c (lr L2) ∨ Consumes h1 c (lr L3) → c = pN) ∧
  Ch3 !! lr L2 = Some (LAdvTags (lr L1) Node) ∧ Ch3 !! lr L3 = Some (LAfter (MkLTy Tree (lr L2))).
Proof.
  split_and!.
  - apply Consumes_h1; by_decide.
  - apply Consumes_h1; by_decide.
  - intros c [Hc|Hc]; pose proof (Consumes_addr _ _ _ Hc) as Ha; pose proof (rname_Consumes _ _ _ Hc) as Hr;
      destruct Hc as (_ & H1 & H2);
      pose proof h1_only_pN as Honly; rewrite Forall_forall in Honly; [exact (Honly c Ha _ ltac:(by right; left) Hr H1 H2)
                                          |exact (Honly c Ha _ ltac:(by right; right; left) Hr H1 H2)].
  - reflexivity.
  - reflexivity.
Qed.

(** ** Constraint provenance (lem:cenv) *)

Example ex_cenv_provenance :
  nodeC h1 [] = Some ∅ ∧ nodeC h1 pN = Some Ch3 ∧
  (∃ lab, label_at h1 [1] = Some lab ∧ letloc_entry lab = Some (lr L1, LAdvField (lr Lb) Node 1 (MkLTy P lf)) ∧
     pN = [1] ++ 0 :: [0; 1; 0; 1]) ∧
  (∃ lab, label_at h1 [1; 0] = Some lab ∧ letloc_entry lab = Some (lr L2, LAdvTags (lr L1) Node) ∧
     pN = [1; 0] ++ 0 :: [1; 0; 1]) ∧
  (∃ lab, label_at h1 [1; 0; 0; 1] = Some lab ∧ letloc_entry lab = Some (lr L3, LAfter (MkLTy Tree (lr L2))) ∧
     pN = [1; 0; 0; 1] ++ 0 :: [1]) ∧
  (∀ k e, Ch3 !! k = Some e →
     ∃ a0 r lab, pN = a0 ++ 0 :: r ∧ label_at h1 a0 = Some lab ∧ letloc_entry lab = Some (k, e)).
Proof.
  split_and!; try reflexivity.
  1-3: by eexists.
  intros k e Hk.
  destruct (proj1 (lem_cenv (DD := DD) (FD := FDh) h1 pN ∅ Ch3 valid_h1 eq_refl eq_refl k e) Hk)
    as [Hr|?]; [cbv in Hr; discriminate|done].
Qed.

(** ** First consumption across T-Let *)

Lemma IntroAt_h1_0 : IntroAt h1 [0] lf.
Proof. eexists _, _. split_and!; [reflexivity|reflexivity|reflexivity|left; by do 3 eexists]. Qed.

Example ex_first_across_let :
  Gen h1 (MkBnd [0] SOut) (MkBnd [1] SIn) ∧ Flow h1 (MkBnd [1] SIn) (MkBnd pN SIn) ∧
  (∃ S, Branch h1 S ∧ MkBnd [0] SIn ∈ S) ∧
  ∀ S, Branch h1 S → MkBnd [0] SIn ∈ S →
    ∃ c, c = pN ∧ ConsumesOn h1 S lf c ∧ Flow h1 (MkBnd [0] SOut) (MkBnd c SIn) ∧
      (∀ c', ConsumesOn h1 S lf c' → Flow h1 (MkBnd [0] SOut) (MkBnd c' SIn) → Flow h1 (MkBnd c SIn) (MkBnd c' SIn)) ∧
      ∀ d, d ∈ S → Flow h1 (MkBnd [0] SOut) d → Flow h1 d (MkBnd c SIn) → lf ∈ BU h1 d.
Proof.
  split; [|split; [by_decide|split]].
  2: { destruct (proj1 (comparable_iff_branch h1 (MkBnd [0] SIn) (MkBnd [0] SIn))) as (S & HS & H & _).
       - apply Comparable_refl. by_decide.
       - by exists S. }
  - apply (G_let_mid h1 []); [reflexivity| |].
    + split; [by eexists; split; [reflexivity|]|]. simpl. done.
    + split; [by eexists; split; [reflexivity|]|]. simpl. done.
  - intros S HS Hin.
    destruct (cor_claim_removal_first (DD := DD) (FD := FDh) h1 S [0] lf valid_h1 cc_h1 I IntroAt_h1_0
      ltac:(by_decide) ltac:(right; done) HS Hin) as (c & Hc & Hf & Hleast & Hcont).
    exists c. split_and!; [|done|done|done|done].
    destruct Hc as (Hc & _). pose proof (Consumes_addr _ _ _ Hc) as Ha. pose proof (rname_Consumes _ _ _ Hc) as Hr.
    destruct Hc as (_ & H1 & H2).
    pose proof h1_only_pN as Honly. rewrite Forall_forall in Honly. exact (Honly c Ha lf ltac:(by left) Hr H1 H2).
Qed.

(** ** Separate case branches, and equal subtrees at distinct addresses *)

Lemma cc_tcase : ClauseComplete tcase.
Proof.
  repeat (apply Forall_cons_2 || apply Forall_nil_2 ||
          (apply ClauseComplete_node; split; [intros ? Hn; simpl in Hn; (discriminate || (injection Hn as <-; lia))|])).
Qed.

Example ex_branches :
  (∃ S, Branch tcase S ∧ MkBnd [1] SIn ∈ S) ∧
  (∀ S, Branch tcase S → MkBnd [] SIn ∈ S → ∃ i, 1 ≤ i ∧ (∃ b, b ∈ S ∧ ([] ++ [i]) `prefix_of` b_addr b) ∧
     ∀ j b, b ∈ S → ([] ++ [j]) `prefix_of` b_addr b → j = i) ∧
  ∀ S, Branch tcase S → MkBnd [1] SIn ∈ S → MkBnd [2] SIn ∉ S ∧ MkBnd [2] SOut ∉ S.
Proof.
  split; [|split].
  { destruct (proj1 (comparable_iff_branch tcase (MkBnd [1] SIn) (MkBnd [1] SIn))) as (S & HS & H & _).
    - apply Comparable_refl. by_decide.
    - by exists S. }
  { intros S HS H0. exact (branch_one_clause (DD := DD) (FD := []) tcase S [] valid_tcase cc_tcase HS eq_refl H0). }
  intros S [[_ HC] _] H1. split; intros H2.
  - apply (sibling_incomparable tcase [] 1 2 (MkBnd [1] SIn) (MkBnd [2] SIn)); [reflexivity|lia|done|done|by apply HC].
  - apply (sibling_incomparable tcase [] 1 2 (MkBnd [1] SIn) (MkBnd [2] SOut)); [reflexivity|lia|done|done|by apply HC].
Qed.

Example ex_equal_subtrees :
  subtree_at tcase_eq [1] = subtree_at tcase_eq [2] ∧
  BU tcase_eq (MkBnd [1] SIn) = BU tcase_eq (MkBnd [2] SIn) ∧ BN tcase_eq (MkBnd [1] SOut) = BN tcase_eq (MkBnd [2] SOut) ∧
  MkBnd [1] SIn ≠ MkBnd [2] SIn ∧ ¬ Comparable tcase_eq (MkBnd [1] SIn) (MkBnd [2] SIn).
Proof.
  split_and!; try reflexivity; [done|].
  apply (sibling_incomparable tcase_eq [] 1 2); [reflexivity|lia|done|done].
Qed.
