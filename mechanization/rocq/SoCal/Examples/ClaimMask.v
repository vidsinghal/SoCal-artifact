(** * Local-region masking, and an atom only in a constraint value: examples

    - [ex_mask]: on [Examples.PendingOut]'s body of [g]
      ([letregion R₅ in letloc L₅^{R₅} = start in let y = Leaf L_h in
        let q = MkP L₅^{R₅} in y]), [L₅^{R₅}] enters [U] at [MkP] and is
      gone at the root's output — masked by the T-LetRegion, not consumed:
      no constructor of the tree removes it. Its region is outside the
      root's [Θ] and its path is empty, so cor:claim-removal-reader-first's
      side condition fails, and lem:claim-removal-branch's masking
      alternative is the one that holds on every branch.
    - [ex_value_atom]: an atom occurring in a constraint environment only
      inside an entry's value ([after(Tree@L_q^{R_h})] at a key on another
      atom) is a name of the environment: a T-LetLoc-Start binding it is
      refused (rule-level rejection), and no [letloc] of a derivation with
      that root [C] binds it (lem:cenv with lem:pinned). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Rename Results.Rename Prepare Results.Prepare Admission Results.Admission Results.SubstFresh
  Results.PendingOut Results.FunBodyFresh Results.DAppCensus
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.PendingOut.

Definition tb : rtree TLabel := t_body R5 L5 vy vq.
Notation l5 := (MkLoc L5 (MkPos R5 [])).

Lemma valid_tb : TValid DD FDg tb.
Proof. apply valid_t_body; [reflexivity|done|done|done]. Qed.

Lemma cc_tb : ClauseComplete tb.
Proof. apply cc_t_body. Qed.

(** No constructor node removes [x] from [U], checked node by node. *)
Definition no_consumer (t : rtree TLabel) (x : Loc) : bool :=
  forallb (λ c, negb (bool_decide (rname_at t c = Some NDataR)) || negb (bool_decide (x ∈ BU t (MkBnd c SIn))) ||
    bool_decide (x ∈ BU t (MkBnd c SOut))) (addrs t).

Lemma no_consumer_spec t x : no_consumer t x = true → ∀ c, ¬ Consumes t c x.
Proof.
  intros H c Hc. pose proof (rname_Consumes _ _ _ Hc) as Hr.
  assert (Ha : c ∈ addrs t) by (destruct Hc as ((s & _ & _ & _ & Hs & _) & _); apply elem_of_addrs; by rewrite Hs).
  destruct Hc as (_ & H1 & H2). unfold no_consumer in H. rewrite forallb_forall in H.
  apply elem_of_list_In in Ha. specialize (H c Ha).
  apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]|].
  - apply negb_true_iff, bool_decide_eq_false in H. done.
  - apply negb_true_iff, bool_decide_eq_false in H. done.
  - apply bool_decide_eq_true in H. done.
Qed.

(** The only T-LetRegion node of [tb] is its root. *)
Lemma only_region_root : forallb (λ c, negb (bool_decide (rname_at tb c = Some NLetRegionR)) || bool_decide (c = []))
  (addrs tb) = true.
Proof. reflexivity. Qed.

Lemma Masks_root c x : Masks tb c x → c = [].
Proof.
  intros (Hr & _). assert (Ha : c ∈ addrs tb).
  { apply elem_of_addrs. apply rname_at_Some in Hr as (s & Hs & _). by rewrite Hs. }
  pose proof only_region_root as H. rewrite forallb_forall in H. apply elem_of_list_In in Ha. specialize (H c Ha).
  apply orb_prop in H as [H|H]; [apply negb_true_iff, bool_decide_eq_false in H; done|by apply bool_decide_eq_true in H].
Qed.

Example ex_mask :
  l5 ∈ BU tb (MkBnd [0; 0; 1; 0] SOut) ∧ l5 ∉ BU tb (MkBnd [] SOut) ∧
  Masks tb [] l5 ∧ (∀ c, ¬ Consumes tb c l5) ∧
  judg_theta (tconcl tb) !! R5 = None ∧ pos_path (loc_pos l5) = [] ∧
  (∃ S, Branch tb S ∧ MkBnd [0; 0; 1; 0] SOut ∈ S) ∧
  (∀ S, Branch tb S → MkBnd [0; 0; 1; 0] SOut ∈ S → MasksOn tb S l5 []) ∧
  (* without the side condition the consumer alternative fails: disappearance is not consumption *)
  ¬ ∀ S, Branch tb S → MkBnd [0; 0; 1; 0] SOut ∈ S → ∃ c, ConsumesOn tb S l5 c.
Proof.
  assert (Hm : Masks tb [] l5).
  { split_and!; [reflexivity|by_decide|by_decide|]. do 9 eexists. split_and!; [reflexivity|reflexivity|reflexivity|done]. }
  assert (Hnc : ∀ c, ¬ Consumes tb c l5) by (apply no_consumer_spec; reflexivity).
  assert (Hex : ∃ S, Branch tb S ∧ MkBnd [0; 0; 1; 0] SOut ∈ S).
  { destruct (proj1 (comparable_iff_branch tb (MkBnd [0; 0; 1; 0] SOut) (MkBnd [0; 0; 1; 0] SOut))) as (S & HS & H & _).
    - apply Comparable_refl. by_decide.
    - by exists S. }
  assert (Hall : ∀ S, Branch tb S → MkBnd [0; 0; 1; 0] SOut ∈ S → MasksOn tb S l5 []).
  { intros S HS Hb.
    destruct (lem_claim_removal_branch (DD := DD) (FD := FDg) tb S _ l5 valid_tb cc_tb I HS Hb ltac:(by_decide)
      ltac:(by_decide)) as [(c & (Hc & _) & _)|(c & Hc & _)]; [by destruct (Hnc c)|].
    by rewrite <-(Masks_root c l5 (proj1 Hc)). }
  split_and!; [by_decide|by_decide|done|done|reflexivity|done|done|done|].
  intros Hcons. destruct Hex as (S & HS & Hb). destruct (Hcons S HS Hb) as (c & Hc & _). by apply (Hnc c).
Qed.

(** ** An atom only in a constraint value *)

Notation Lq := (MkAtom 130).
Notation lq := (MkLoc Lq (MkPos Rh [])).

Definition Cv : CEnv := {[lh := LAfter (MkLTy Tree lq)]}.

Example ex_value_atom :
  (∀ k, is_Some (Cv !! k) → loc_atom k ≠ Lq) ∧ NAtom Lq ∈ cenv_names Cv ∧
  (∀ Θ Γ Σ A N U R τ e t Ω' ks,
     ¬ TValid DD FDg (RNode (MkTLabel RStart
       (JExp (MkEJ Θ (MkTyCtx Γ Σ Cv) (MkAlCtx A N U) (ELetLoc (MkLoc Lq (MkPos R [])) (LStart R τ) e) t Ω'))) ks)) ∧
  (∀ t, TValid DD FDg t → JC (tconcl t) = Some Cv → ∀ p l le, LetlocAt t p l le → loc_atom l ≠ Lq).
Proof.
  assert (Hin : NAtom Lq ∈ cenv_names Cv).
  { unfold Cv. apply cenv_names_singleton. right. simpl. by left. }
  split_and!.
  - intros k [e He]. unfold Cv in He. apply lookup_singleton_Some in He as [<- _]. done.
  - done.
  - intros Θ Γ Σ A N U R τ e t Ω' ks Hv. apply adequacy_Start in Hv as (Hr & _). simpl in Hr.
    destruct Hr as (_ & _ & _ & (_ & _ & Hf & _) & _). by apply Hf.
  - intros t Hv H0 p l le Hl Heq. apply (letloc_not_rootC (DD := DD) (FD := FDg) t Cv p l le Hv H0 Hl). by rewrite Heq.
Qed.
