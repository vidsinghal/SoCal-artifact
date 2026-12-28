(** * lem:preservation-lt: examples

    One typed instance, run through [lem_preservation_lt] at an actual
    D-LetLoc-Advance-Tags [BasicStep], at a rooted node with [Q ≠ ∅] under a
    non-hole context, every [PresHyps] field discharged (no [CfgWF] is
    assumed). Labels: "complete theorem application" means the conclusion
    is read off [lem_preservation_lt] (or its corollaries
    [lem_preservation_lt_package], [lt_focus]) applied to that step;
    "complete theorem hypotheses" means [PresHyps] and the step are
    exhibited and read directly; "component lemma" means a lemma the
    theorem's proof uses, applied at a concrete state.

    The pre-state is [Examples.AdvanceClaimBelow]'s section 5 ([tT5],
    [storewfT]): [Θ = Θh = {R_b ↦ Tree, R_x ↦ P, R_o ↦ Box}],
    [ρB = R_o.(MkBox,1)], [S = StT = [ρB.(Node,1)[0] ↦ MkP, R_o.(MkBox,2)[0] ↦ MkP]],
    [M = MT = {L_o^{R_o} ↦ cBox 0 0 0 0, Lc1^ρB ↦ ⟨0⟩(⟨1⟩)}],
    [Σ = U = {L_o^{ρB.(Node,1)}, L_o^{R_o.(MkBox,2)}}],
    [C = {Lc1^ρB ↦ advanceField L_o^ρB Node 1 (P@L_o^{ρB.(Node,1)})}],
    [N = {L_o^{R_o}, L_o^ρB, Lc1^ρB}], [A = {R_o ↦ L_o const, Lc1 at (MkBox,1)}],
    restored at [R_x ↦ φ] in every node of [D_step = rq_tree {R_x} tT5]
    ([TValid_rq]; store well-formedness by [lem_inert_restore]). The redex
    [letloc Lc2^ρB = advanceTags(Lc1^ρB, Node) in let y = Leaf Lc2^ρB in …]
    stands under [E₃ = let z : Box@L_o^{R_o} = □ in letloc L₂^{R_x} = start R_x P in
    let q = MkP L₂^{R_x} in z] with [Q = {R₉}] ([D_root], [D₀] the
    [rq_tree {R₉}] images, [p = [0]]; [D_step] is [D₀]'s restriction by a
    commutation of restriction with restoration, [rs_rq_comm]). The target
    pair is [N_tgt = {L₂^{R_x}}], the pending set the outer continuation's
    T-Let reads, and [U_tgt] the root's output [U]. The step picks
    [L_f = LF], [c = M(Lc1^ρB) = ⟨0⟩(⟨1⟩)], [M'' = M[LF^ρB ↦ ⟨1⟩(⟨1⟩)]].

    - [exlt_main] (complete theorem application; items 1, 2, 4, 5, 6):
      [ρB]'s path is [(MkBox,1)] (item 1). The new key resolves exactly at
      [LF^ρB ↦ ⟨1⟩(⟨1⟩)] (root index [0 + 1]) and
      [LF^{ρB.(Node,1)} ↦ ⟨1⟩], [c]'s own projection ([tags_mres_new]);
      every resolution on another atom is [M]'s ([tags_mres_old]). Of the
      family's two positions, [ρB.(Node,1)] is written in [S]
      ([MaxIdx = 0]) and [ρB] is not ([MaxIdx = -1]) (item 2).
      [N'' = N ∪ {LF^ρB, LF^{ρB.(Node,1)}}], every old member kept. [A'']
      is [A]'s override on [Desc(R_o, (MkBox,1))] (up to [AEnvEq]): it
      observes [LF] at [ρB] and [ρB.(Node,1)], where [A] observed [Lc1^ρB]
      and [L_o^{ρB.(Node,1)}], and keeps [L_o^{R_o}] at [R_o.ε] and
      [L_o^{R_o.(MkBox,2)}] at [R_o.(MkBox,2)], positions outside
      [Desc(R_o, (MkBox,1))], and [φ] at the other region [R_x] (item 4).
      [ρN_tgt = N_tgt ∋ L₂^{R_x}] and the package's rp:settled gives
      [N'' ∩ N_tgt = ∅], both nonempty (item 6), at the rooted node of
      item 5. It also records that [N_r] is empty here.
    - [exlt_focus] (complete theorem application of
      [lem_preservation_lt_package] and [lt_focus]; items 5, 6): the
      existential package and the reduct derivation's focused node with
      D-LetLoc-Advance-Tags' pending row [PR_Tags LF ρB] at [D_step], the
      step data pinned by [TagsStepOf_unique].
    - [exlt_rooted_general] (complete theorem hypotheses; item 5): [Q ≠ ∅],
      [E₃ ≠ □], [R₉] restored at the root's input only, [R_x] unstarted at
      [D_step] and absent from [tT5]'s own input, [PresHyps] and the step.
      [N_tgt] is the input pending set of the continuation's T-Let; the
      root's own output pending set is [∅].
    - [exlt_root_bounds] (component lemma [lt_root_bounds], at the
      theorem's own hypotheses; item 2): the root frontier bound
      [c(ε) = 0 > MaxIdx(ρB) = -1], the family frontier at the written
      descendant ([c(Node,1) = 1 > 0]), and the advance claim bound at the
      written consumable [L_o^{ρB.(Node,1)} ∈ U] ([EndOf = ⟨1⟩], [1 ≤ 1]),
      all derived at [D_root] and [D₀], not supplied.
    - [exlt_nr_subtraction] (component lemma [lt_family_ren] and the rule's
      [TagsN] membership, at a concrete state of a second declaration list;
      item 3): [DD2 = P, T₂ = C_A P T₂ | C_B P T₂] ([DD2_wf]), [ρ = R_d.ε],
      advance past [C_A], input [N = {L₀^{R_d.(C_B,1)}, L'^{R_d}}]: the
      continuation's pending set ([Nk2], its [TagsN] membership proved)
      renamed to [L_f] drops [L₀^{R_d.(C_B,1)}] ([kcon (C_B,1) ≠ C_A]),
      keeps [L'^{R_d}], and holds [L_f]'s whole family.

    Gaps.
    - Item 3 has no complete theorem application. At Foundations' [DD]
      [N_r] is empty at every T-LetLoc-Advance-Tags instance: the advance
      needs a constructor with a self-recursive field ([Node] of [Tree] or
      [Succ] of [Nat]); the only nonempty path key of [Tree] is
      [(Node, 1)], whose constructor is [Node] itself, and [Nat] has none
      ([exlt_main] records [¬ ∃ κ π', PathsAt ρB (κ :: π') ∧ kcon κ ≠ Node]).
      A [PresHyps] instance at [DD2] (store, map, the fourteen clauses, a
      rooted derivation) is not built.
    - Item 2: the unwritten family position is [ρB] itself. At [DD] the
      only proper descendant of a [Tree] at an advance, [(Node, 1)], holds
      the factored [P] payload, which the argument's field chain has
      realized (swf:constraints), so it is written; no state with an
      unwritten proper descendant exists at [DD].
    - No [CfgWF] instance ([lt_package_cfg]) is built. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic
  Rename Results.Rename Results.Adequacy StoreWF Results.StoreWF Alloc Results.Alloc Resolve Results.Resolve Chains
  Results.Chains Results.Descent Package Results.Restriction Results.InertRestore Results.InertWeaken Results.Rooted
  Prepare Results.Prepare Results.PreservationLV AtomMap Results.AtomMap Results.MapFresh Results.LSBridge
  Results.PreservationLS Results.LTBridge Results.StoreTags Results.PreservationLT
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.ClaimDescends Examples.ClaimBelowWrapper Examples.AdvanceClaimBelow.

(** ** The rooted instance: [tT5] restored at [R_x], under [E₃], [Q = {R₉}] *)

Notation L2q := (MkAtom 430).
Notation R9q := (MkRegion 439).
Notation zq := (MkVar 430).
Notation qq := (MkVar 431).
Notation LFq := (MkAtom 440).
Notation l2q := (MkLoc L2q (MkPos Rx [])).

Definition Qx : gset Region := {[Rx]}.
Definition Q9 : gset Region := {[R9q]}.

Definition tstep : rtree TLabel := rq_tree Qx tT5.
Definition Gs : TyCtx := MkTyCtx ∅ ΣT CT.
Definition Ωi : AlCtx := rq_al Qx ΩT.
Definition Ωe : AlCtx := rq_al Qx ΩBe.

Definition k3 : Expr :=
  ELetLoc l2q (LStart Rx P) (ELet qq (MkLTy P l2q) (EData MkP l2q []) (EVal (VVar zq))).
Definition E3 : Ctx := CLet zq tBx CHole k3.

Definition Gc : TyCtx := MkTyCtx (<[zq := tBx]> ∅) (ΣT ∪ {[lo0]}) CT.
Definition C2 : CEnv := <[l2q := LStart Rx P]> CT.
Definition Gc' : TyCtx := MkTyCtx (<[zq := tBx]> ∅) (ΣT ∪ {[lo0]}) C2.
Definition A3 : AEnv := <[Rx := Started (fam_const DD P L2q)]> (a_restore Qx ABc).
Definition Ωs : AlCtx := MkAlCtx A3 {[l2q]} {[lo0]}.
Definition Ωd : AlCtx := MkAlCtx A3 ∅ ({[lo0]} ∪ {[l2q]}).

Definition tdata : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh Gc' Ωs (EData MkP l2q []) (MkLTy P l2q) Ωd).
Definition tlk : rtree TLabel :=
  RNode (MkTLabel (RLet Ωd) (JExp (MkEJ Θh Gc' Ωs (ELet qq (MkLTy P l2q) (EData MkP l2q []) (EVal (VVar zq))) tBx Ωd)))
    [tdata;
     leaf RVar (MkEJ Θh (MkTyCtx (<[qq := MkLTy P l2q]> (<[zq := tBx]> ∅)) (ΣT ∪ {[lo0]} ∪ {[l2q]}) C2) Ωd
       (EVal (VVar zq)) tBx Ωd)].
Definition tk : rtree TLabel := RNode (MkTLabel RStart (JExp (MkEJ Θh Gc Ωe k3 tBx Ωd))) [tlk].
Definition troot : rtree TLabel :=
  RNode (MkTLabel (RLet Ωe) (JExp (MkEJ Θh Gs Ωi (fill E3 eT) tBx Ωd))) [tstep; tk].

Definition Droot : rtree TLabel := rq_tree Q9 troot.
Definition D0 : rtree TLabel := rq_tree Q9 tstep.

(** The target pair: the pending set the outer continuation's T-Let reads
    after its [start R_x], and the root's output [U]. *)
Definition Ntgt : LocSet := {[l2q]}.
Definition Utgt : LocSet := {[lo0]} ∪ {[l2q]}.

(** *** The step's derivation *)

Lemma tstep_concl : tconcl tstep = JExp (MkEJ Θh Gs Ωi eT tBx Ωe).
Proof. reflexivity. Qed.

Lemma subj_tT5 Q : (∀ R, R ∈ Q → R ≠ Rx → R ≠ R9q → False) → SubjAvoid Q (tconcl tT5).
Proof.
  intros HQ R HR Hin. destruct (decide (R = Rx)) as [->|H1]; [revert Hin; by_decide|].
  destruct (decide (R = R9q)) as [->|H2]; [revert Hin; by_decide|]. exact (HQ R HR H1 H2).
Qed.

Lemma valid_tstep : TValid DD [] tstep.
Proof.
  apply TValid_rq; [exact valid_tT5|]. apply subj_tT5. intros R HR H1 _. unfold Qx in HR. set_solver.
Qed.

Lemma cc_tstep : ClauseComplete tstep.
Proof. apply ClauseComplete_rq, cc_tT5. Qed.

(** *** The outer continuation *)

Lemma ATx_Ro : a_restore Qx AT !! Ro = Some (Started fT).
Proof. by apply a_restore_old. Qed.
Lemma ATx_Rx : a_restore Qx AT !! Rx = Some Unstarted.
Proof. apply a_restore_new; [reflexivity|unfold Qx; set_solver]. Qed.
Lemma ABcx_Rx : a_restore Qx ABc !! Rx = Some Unstarted.
Proof. apply a_restore_new; [reflexivity|unfold Qx; set_solver]. Qed.

Lemma A3_Rx : A3 !! Rx = Some (Started (fam_const DD P L2q)).
Proof. unfold A3. by rewrite lookup_insert. Qed.

Lemma paths_Rx π : PathsReg DD Θh Rx π ↔ π = [].
Proof.
  split.
  - intros (τR & HR & Hp). injection HR as <-. by apply paths_P.
  - intros ->. exists P. split; [reflexivity|constructor].
Qed.

(** A descent at the root of a constant family keeps it, pointwise. *)
Lemma desc_keep Θ A Rr τ La :
  Θ !! Rr = Some τ → A !! Rr = Some (Started (fam_const DD τ La)) → opt_rel AEnvEq (a_desc DD Θ A Rr [] La) (Some A).
Proof.
  intros HΘ HA.
  assert (a_desc DD Θ A Rr [] La = Some (<[Rr := Started (fam_desc DD τ [] La (fam_const DD τ La))]> A))
    as -> by (apply a_desc_Some; eexists _, _; split_and!; [done|constructor|done|done]).
  simpl. intros r. destruct (decide (r = Rr)) as [->|Hne].
  - rewrite lookup_insert, HA. simpl. intros π. unfold fam_desc, fam_const.
    destruct (decide (Desc DD τ [] π)) as [Hd|Hd]; [by rewrite decide_True by (by apply Desc_root)|].
    by rewrite decide_False by (by rewrite <-Desc_root).
  - rewrite lookup_insert_ne by done. destruct (A !! r) as [[]|]; simpl; done.
Qed.

Lemma valid_tdata : TValid DD [] tdata.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - eexists. split; [reflexivity|constructor].
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - eapply notin_fieldlinks_other; [unfold C2; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists L2q. split_and!; [done| |set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P L2q), L2q.
    split_and!; [exact A3_Rx|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_keep Θh A3 Rx P L2q); [reflexivity|exact A3_Rx].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split.
    + intros [Hx| ->%elem_of_singleton]%elem_of_union; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma AFresh_L2q : AFresh (NAtom L2q) (a_restore Qx ABc).
Proof.
  apply AFresh_atom. intros r f π L' HA Hf. apply a_restore_cases in HA as [HA|(_ & _ & [=])].
  unfold ABc in HA. apply lookup_singleton_Some in HA as [_ [= <-]]. apply fam_const_Some in Hf as [-> _]. done.
Qed.

Ltac fresh_set_q := apply Fresh_locset_iff; intros ?x ?Hx; unfold ΣT, Ωe, ΩBe in *; cbn [ac_N ac_U rq_al] in Hx;
  set_unfold in Hx; repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst;
  first [done|by_decide].

Lemma valid_tk : TValid DD [] tk.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + exists P. split_and!; [reflexivity|constructor|]. left. split; [exact ABcx_Rx|done].
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U Gc Ωe rq_al ΩBe].
      split_and!; [apply Fresh_tenv_iff; intros x t Hx; map_cases Hx; split; [done|by_decide]|fresh_set_q|
        apply Fresh_cenv_iff; intros l le Hx; unfold CT in Hx; map_cases Hx; split; by_decide|
        exact AFresh_L2q|fresh_set_q|fresh_set_q].
    + set_solver.
    + intros [=].
  - exists tlk. split_and!; [done| |].
    + unfold tlk. apply adequacy_Let. eexists _, _. split_and!; [done|exact valid_tdata| |eprem|eprem].
      apply adequacy_Var; split; [|done]; simpl; split_and!;
        [rewrite ?lookup_insert, ?lookup_insert_ne by done; reflexivity|set_solver|tyat|reflexivity].
    + simpl. unfold ΩBe. cbn [ac_N ac_U ac_A]. split_and!; try done.
      intros x. split.
      * intros ->%elem_of_singleton. right. exists []. split; [by apply paths_Rx|done].
      * intros [Hx|(π & Hp & ->)]; [set_solver|]. apply paths_Rx in Hp as ->. set_solver.
Qed.

Lemma fill_E3 : fill E3 eT = ELet zq tBx eT k3.
Proof. reflexivity. Qed.

Lemma valid_troot : TValid DD [] troot.
Proof.
  unfold troot, Gs. rewrite fill_E3. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact valid_tstep|exact valid_tk|eprem|eprem].
Qed.

Lemma cc_troot : ClauseComplete troot.
Proof.
  unfold troot. apply ClauseComplete_node. split; [intros ? Hn; discriminate Hn|].
  apply Forall_cons_2; [exact cc_tstep|]. apply Forall_cons_2; [|apply Forall_nil_2].
  unfold tk, tlk, tdata, leaf. cc_tac.
Qed.

(** *** The restriction at [Q = {R₉}] *)

Lemma a_drop_restore_comm Q Q' A : Q ## Q' → a_drop Q (a_restore Q' A) = a_restore Q' (a_drop Q A).
Proof.
  intros HQ. apply map_eq. intros R. rewrite a_drop_lookup. unfold a_restore. rewrite !lookup_union, a_drop_lookup.
  destruct (decide (R ∈ Q)) as [HR|HR]; [|done].
  rewrite (proj2 (lookup_gset_to_gmap_None _ _ _)) by set_solver. done.
Qed.

Lemma rs_rq_comm Q Q' t : Q ## Q' → rs_tree Q (rq_tree Q' t) = rq_tree Q' (rs_tree Q t).
Proof.
  intros HQ. induction t as [a ks IH] using rtree_ind'. rewrite rq_tree_node, !rs_tree_node, rq_tree_node. f_equal.
  - destruct a as [r J]. unfold rs_lab, rq_lab. simpl. f_equal.
    + destruct r; simpl; try done; unfold rs_al, rq_al; simpl; by rewrite a_drop_restore_comm.
    + destruct J as [[Θ G Ω e t Ω']|[Θ s G Ω p t Ω']| |]; simpl; try done; unfold rs_al, rq_al; simpl;
        by rewrite !a_drop_restore_comm.
  - rewrite <-!list_fmap_compose. by apply Forall_fmap_ext_1.
Qed.

Lemma drop9 A : A !! R9q = None → a_drop Q9 A = A.
Proof.
  intros H. apply map_eq. intros R. rewrite a_drop_lookup. destruct (decide (R ∈ Q9)) as [HR|]; [|done].
  unfold Q9 in HR. apply elem_of_singleton in HR as ->. by rewrite H.
Qed.

Lemma rs_tT5 : rs_tree Q9 tT5 = tT5.
Proof.
  unfold tT5, tTl, tTleaf, tA2, tBz2, tBleaf2, tBw2, tBnode2, tBf12, tBf22, tBbox2, jBz2, jBf2, leaf.
  repeat (rewrite !rs_tree_node; cbn [fmap list_fmap]).
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al.
  unfold ΩT, ΩT2, ΩA, ΩB0', ΩBz, ΩBm, ΩBf1, ΩBf2, ΩBe. cbn [ac_A ac_N ac_U].
  repeat (rewrite drop9 by reflexivity). reflexivity.
Qed.

Lemma D0_concl : tconcl D0 = JExp (MkEJ Θh Gs (rq_al Q9 Ωi) eT tBx (rq_al Q9 Ωe)).
Proof. reflexivity. Qed.

Lemma inert9 : InertJ R9q (tconcl D0).
Proof.
  rewrite D0_concl. cbn [InertJ]. unfold AlInert, CtxInert, rq_al, Ωi, ΩT, Gs.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region tBx]. split_and!.
  - apply a_restore_new; [reflexivity|unfold Q9; set_solver].
  - intros l Hl. unfold NA in Hl. set_unfold in Hl. destruct Hl as [[->| ->]| ->]; discriminate.
  - intros l Hl. unfold UT in Hl. set_unfold in Hl. destruct Hl as [-> | ->]; discriminate.
  - by_decide.
  - intros x s Hx. by rewrite lookup_empty in Hx.
  - intros l Hl. unfold ΣT in Hl. set_unfold in Hl. destruct Hl as [-> | ->]; discriminate.
  - intros k le Hk. unfold CT in Hk. map_cases Hk. split; discriminate.
  - discriminate.
Qed.

Lemma unresolved9 Θ : Unresolved DD Θ MT R9q.
Proof. intros L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply keysT in HM. discriminate HM. Qed.

Lemma restriction : InertRestriction DD [] Q9 MT tstep D0.
Proof.
  split_and!.
  - apply TValid_rq; [exact valid_tstep|]. rewrite tstep_concl. intros R HR Hin. unfold Q9 in HR.
    apply elem_of_singleton in HR as ->. revert Hin. by_decide.
  - by eexists.
  - intros R HR. unfold Q9 in HR. apply elem_of_singleton in HR as ->. split; [exact inert9|apply unresolved9].
  - unfold D0. rewrite rs_rq_tree. unfold tstep. rewrite rs_rq_comm by (unfold Q9, Qx; set_solver). rewrite rs_tT5.
    apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma root_j :
  ∃ j, tconcl Droot = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. set_unfold in Hl. by destruct Hl as [-> | ->].
Qed.

Lemma rooted : RootedAt DD [] bN MT tstep Droot D0 Q9 [0].
Proof.
  split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold Droot, D0. rewrite subtree_at_rq. reflexivity.
  - exact restriction.
  - exact root_j.
Qed.

Lemma valid_Droot : TValid DD [] Droot.
Proof.
  apply TValid_rq; [exact valid_troot|]. intros R HR Hin. unfold Q9 in HR. apply elem_of_singleton in HR as ->.
  revert Hin. by_decide.
Qed.

Lemma sort_restore Q A : AOfSort DD Θh A → AOfSort DD Θh (a_restore Q A).
Proof. intros H R f Hf. apply a_restore_cases in Hf as [Hf|(_ & _ & [=])]. by apply H. Qed.

(** *** The invariant at [D_step]'s input *)

Lemma swf : StoreWF DD Θh ΣT CT (a_restore Qx AT) NA UT MT StT.
Proof.
  apply (lem_inert_restore DD Θh); [exact DD_wf|exact wlogT|exact storewfT| |].
  - intros R HR. unfold Qx in HR. apply elem_of_singleton in HR as ->. reflexivity.
  - intros R HR Lx π _ (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply keysT in HM. unfold Qx in HR.
    apply elem_of_singleton in HR as ->. discriminate HM.
Qed.

Lemma static_names a : StaticOcc Gs Ωi a → a ∈ [NAtom Lo; NRegion Ro; NAtom Lc1; NRegion Rx].
Proof.
  unfold StaticOcc, Gs, Ωi, rq_al, ΩT. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold ΣT in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold CT in Hl. map_cases Hl. cbn in Ha. set_solver.
  - destruct H as (R & s & HR & [->|Ho]).
    + apply a_restore_cases in HR as [HR|(_ & HR & _)].
      * unfold AT in HR. apply lookup_singleton_Some in HR as [<- _]. set_solver.
      * unfold Qx in HR. apply elem_of_singleton in HR as ->. set_solver.
    + apply a_restore_cases in HR as [HR|(_ & _ & ->)]; [|done].
      unfold AT in HR. apply lookup_singleton_Some in HR as [_ <-].
      destruct Ho as (π & L & Hf & ->). unfold fT, fam_point in Hf. destruct (decide (π = [κB1])).
      * injection Hf as <-. set_solver.
      * apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold NA in Hl. set_unfold in Hl.
    destruct Hl as [[-> | ->] | ->]; cbn in Ha; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold UT in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_solver.
Qed.

Lemma grounded : Grounded Gs Ωi MT (fill E3 eT) [].
Proof.
  intros a _ Ho. apply static_names in Ho. rewrite !elem_of_app. right; left. set_unfold in Ho.
  destruct Ho as [->|[->|[->|[->|[]]]]]; by_decide.
Qed.

Lemma frame_regions R : af_occ (judg_frame Gs Ωi None (Some eT) StT MT [] (Some bN)) R → R = Ro ∨ R = Rx.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply static_names in Hs. set_unfold in Hs. destruct Hs as [[=]|[[= ->]|[[=]|[[= ->]|[]]]]]; tauto.
  - unfold StT in Hs. cbn in Hs. set_unfold in Hs. destruct Hs as [[= ->]|[[= ->]|[]]]; tauto.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (keysT _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. by left.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma adq_eT : ExprAdq DD Θh eT.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Ro → LocAdq DD Θh l).
  { intros l Hl. exists Box. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold eT, eTl, eA, eBz, eBw, eBnode, eBf1, eBf2, eBx. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma adequate : Adequate DD Θh (judg_frame Gs Ωi None (Some eT) StT MT [] (Some bN)).
Proof.
  split_and!.
  - intros R HR. destruct (frame_regions R HR) as [-> | ->]; by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact adq_eT.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold Gs in HR. cbn [tc_C] in HR.
    change CT with (<[lc1 := LAdvField lout Node 1 (MkLTy P loutN)]> (∅ : CEnv)) in HR.
    apply cenv_starts_insert in HR as [HR|HR].
    + cbn in HR. by apply elem_of_nil in HR.
    + change (cenv_starts ∅) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold Gs in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold CT in Hl. map_cases Hl. cbn in Ht. apply elem_of_list_singleton in Ht as ->.
    exists Box. split_and!; [reflexivity|by_decide|by_decide].
  - intros R HR. destruct (frame_regions R HR) as [-> | ->]; [exists Box|exists P]; (split; [reflexivity|by_decide]).
  - intros b [= <-]. by_decide.
Qed.

Lemma wfinv : WfInv DD [] bN Θh Gs Ωi MT StT eT.
Proof. split_and!; [exact wlogT|exact DD_wf|exact swf|exact adequate]. Qed.

(** *** lem:preservation-lv's configuration hypotheses at [D_step] *)

Theorem hyps : PresHyps DD [] bN Θh StT MT E3 tstep Droot D0 Q9 [0] Gs Ωi eT tBx Ωe Ntgt Utgt.
Proof.
  constructor.
  - exact tstep_concl.
  - exact valid_tstep.
  - exact wfinv.
  - split.
    + apply set_eq. intros x. unfold Ntgt, Ωi, rq_al, ΩT, NA. cbn [ac_N]. set_solver.
    + intros l Hl. unfold Utgt in Hl. set_unfold in Hl. by destruct Hl as [-> | ->].
  - exact grounded.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - exact rooted.
  - exact valid_Droot.
  - eexists _, _, _, _. split; [reflexivity|]. apply sort_restore, sort_restore, AOfSort_AT.
  - apply ClauseComplete_rq, cc_troot.
  - exact MT_wf.
Qed.

(** ** The step *)

Notation lF := (MkLoc LFq ρB).
Notation lFN := (MkLoc LFq pBN).

Definition M' : MEnv := <[lF := tag_next (cTree 0 1)]> MT.
Definition r' : Expr := atom_rename Lc2 LFq eTl.

Lemma tag_next_c : tag_next (cTree 0 1) = cTree 1 1.
Proof. reflexivity. Qed.

Lemma LF_M : NAtom LFq ∉ menv_names MT.
Proof.
  intros (l & c & Hl & Hn)%elem_of_menv_names. unfold MT in Hl. map_cases Hl; revert Hn; by_decide.
Qed.

Lemma freshF : FreshForTransition Θh StT MT E3 eT [] (NAtom LFq).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|exact (LF_M H)|revert H; by_decide|revert H; by_decide].
Qed.

Lemma step : BasicStep DD [] Θh StT MT E3 eT Θh StT M' r'.
Proof. unfold eT, M', r'. apply D_Tags; [exact MT_res_lc1|exact freshF]. Qed.

(** The atom a D-LetLoc-Advance-Tags step adds is determined by its post-[M]. *)
Lemma pick_unique (M : MEnv) ρ Lf Lf' c c' :
  M !! MkLoc Lf' ρ = None → <[MkLoc Lf' ρ := c']> M = <[MkLoc Lf ρ := c]> M → Lf = Lf' ∧ c = c'.
Proof.
  intros HN HM. pose proof (f_equal (lookup (MkLoc Lf' ρ)) HM) as H. rewrite lookup_insert in H.
  destruct (decide (Lf = Lf')) as [->|Hne]; [rewrite lookup_insert in H; by injection H as ->|].
  rewrite lookup_insert_ne in H by congruence. congruence.
Qed.

Lemma MT_lF : MT !! lF = None.
Proof. reflexivity. Qed.

Lemma tgt_L x : x ∈ Ntgt → loc_atom x ≠ Lc2.
Proof. unfold Ntgt. intros ->%elem_of_singleton. done. Qed.

Lemma tgt_Lf Lf c : MT !! MkLoc Lf ρB = None → M' = <[MkLoc Lf ρB := c]> MT → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf.
Proof.
  intros HN HM x Hx. unfold M' in HM. destruct (pick_unique MT ρB Lf LFq c _ MT_lF HM) as [-> _].
  unfold Ntgt in Hx. apply elem_of_singleton in Hx as ->. done.
Qed.

Lemma ren_tgt : rn_locset (sd_ren (lt_sd Lc2 LFq Lc1 ρB Node)) Ntgt = Ntgt.
Proof.
  cbn [sd_ren lt_sd ls_ren rn_locset]. apply am_locset_fix. unfold Ntgt.
  intros (l & Hl & Hn)%elem_of_locset_names. apply elem_of_singleton in Hl as ->. revert Hn. by_decide.
Qed.

Lemma chain_root : ChainRoot CT lc1 lout.
Proof. eapply CR_step; [reflexivity|done|]. apply CR_base. by apply notin_fieldlinks_none. Qed.

(** [D_step]'s own override of [A] at [Desc(R_o, (MkBox,1))]. *)
Definition Adesc : AEnv := <[Ro := Started (fam_desc DD Box [κB1] LFq fT)]> (a_restore Qx AT).

Lemma desc_eq : a_desc DD Θh (a_restore Qx AT) Ro [κB1] LFq = Some Adesc.
Proof. apply a_desc_Some. eexists _, _. split_and!; [reflexivity|apply PathOf_Box_B1|exact ATx_Ro|reflexivity]. Qed.

(** ** Items 1, 2, 4, 5 and 6: the theorem at the actual step *)
Theorem exlt_main :
  (* the step and its exact reduct *)
  BasicStep DD [] Θh StT MT E3 eT Θh StT M' r' ∧ NAtom LFq ∈ expr_names r' ∧ NAtom Lc2 ∉ expr_names r' ∧
  (* item 1: the advance stands at a nonempty base path *)
  loc_pos lc1 = ρB ∧ pos_path ρB = [κB1] ∧
  (* item 2: the new key's resolutions, the root index incremented, the nonempty projection equal *)
  tag_next (cTree 0 1) = cTree 1 1 ∧ cur_idx (tag_next (cTree 0 1)) = S (cur_idx (cTree 0 1)) ∧
  proj (tag_next (cTree 0 1)) [κN1] = proj (cTree 0 1) [κN1] ∧ proj (cTree 0 1) [κN1] = Some (cP 1) ∧
  (∀ q c', MRes DD Θh M' (MkLoc LFq q) c' ↔ (q = ρB ∧ c' = cTree 1 1) ∨ (q = pBN ∧ c' = cP 1)) ∧
  (* the family's two positions: [ρB] unwritten, [ρB.(Node,1)] written *)
  max_idx StT ρB = (-1)%Z ∧ max_idx StT pBN = 0%Z ∧
  (* old resolutions are [M]'s *)
  (∀ l c', loc_atom l ≠ LFq → MRes DD Θh M' l c' ↔ MRes DD Θh MT l c') ∧
  MRes DD Θh M' lc1 (cTree 0 1) ∧ MRes DD Θh M' loutN (cP 0) ∧ MWF DD Θh M' ∧
  (* at Foundations' declarations the rule's N_r is empty here *)
  (¬ ∃ κ π', PathsAt DD Θh ρB (κ :: π') ∧ kcon κ ≠ Node) ∧
  ∃ N'' A'' A''' D'',
    (* N'' = N ∪ L_f's family beneath ρB, old members kept *)
    (∀ x, x ∈ N'' ↔ x ∈ NA ∨ x = lF ∨ x = lFN) ∧ lo0 ∈ N'' ∧ lout ∈ N'' ∧ lc1 ∈ N'' ∧ lF ∈ N'' ∧ lFN ∈ N'' ∧
    (* item 4: the override is local to Desc(R_o, (MkBox,1)), which holds neither R_o.ε nor R_o.(MkBox,2) *)
    AEnvEq Adesc A'' ∧ ¬ Desc DD Box [κB1] [] ∧ ¬ Desc DD Box [κB1] [κB2] ∧
    ObsAt DD Θh A'' ρB (OLoc lF) ∧ ObsAt DD Θh A'' pBN (OLoc lFN) ∧
    ObsAt DD Θh (a_restore Qx AT) ρB (OLoc lc1) ∧ ObsAt DD Θh (a_restore Qx AT) pBN (OLoc loutN) ∧
    ObsAt DD Θh A'' (MkPos Ro []) (OLoc lo0) ∧ ObsAt DD Θh (a_restore Qx AT) (MkPos Ro []) (OLoc lo0) ∧
    ObsAt DD Θh A'' pB2 (OLoc lpB) ∧ ObsAt DD Θh (a_restore Qx AT) pB2 (OLoc lpB) ∧
    ObsAt DD Θh A'' (MkPos Rx []) OPhi ∧ ObsAt DD Θh (a_restore Qx AT) (MkPos Rx []) OPhi ∧
    (* item 6: discharge, both sides nonempty *)
    rn_locset (sd_ren (lt_sd Lc2 LFq Lc1 ρB Node)) Ntgt = Ntgt ∧ l2q ∈ Ntgt ∧ N'' ∩ Ntgt = ∅ ∧
    A''' = am_aenv (repl Lc2 LFq) (ac_A Ωe) ∧
    ReductPackageAt DD [] bN tstep (MkEJ Θh Gs Ωi eT tBx Ωe) Ntgt Utgt StT MT Θh StT M' r' E3 CHole
      (lt_sd Lc2 LFq Lc1 ρB Node) ΣT (<[lF := LAdvTags lc1 Node]> CT) A'' N'' UT A''' ∅ D''.
Proof.
  destruct (lem_preservation_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hyps step tgt_L tgt_Lf)
    as (Lf & c & L0 & N'' & A'' & A''' & D'' & _ & Hc & _ & _ & HM & _ & _ & _ & Hroot & HN'' & HA'' & HA''' &
        _ & _ & HMwf & Hpkg).
  assert (c = cTree 0 1) as -> by exact (MRes_functional _ _ _ _ MT_unique Hc MT_res_lc1).
  unfold M' in HM. destruct (pick_unique MT ρB Lf LFq _ _ MT_lF HM) as [-> _].
  assert (L0 = Lo) as ->.
  { pose proof (ChainRoot_functional _ _ _ _ Hroot chain_root) as H. by injection H. }
  assert (HA : AEnvEq Adesc A'').
  { assert (H : opt_rel AEnvEq (Some Adesc) (Some A'')) by (rewrite <-desc_eq; exact HA''). exact H. }
  assert (Hob : ∀ q o, ObsAt DD Θh Adesc q o → ObsAt DD Θh A'' q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [exact HA|exact Ho]. }
  assert (HN : ∀ x, x ∈ N'' ↔ x ∈ NA ∨ x = lF ∨ x = lFN).
  { intros x. rewrite HN''. unfold TagsN. change (ac_N Ωi) with NA. split.
    - intros ([Hx|(q & (τR & HR & Hd) & ->)] & _); [by left|]. simpl in HR. injection HR as <-. simpl in Hd.
      apply desc_B1 in Hd as [-> | ->]; [right; left|right; right]; reflexivity.
    - intros H. split.
      + destruct H as [Hx|[-> | ->]]; [by left|right; exists [κB1]|right; exists [κB1; κN1]];
          (split; [exists Box; split; [reflexivity|apply desc_B1; tauto]|reflexivity]).
      + intros (κ & π' & Hp & Hne & _). apply PathsAt_ρB in Hp as [|[= -> ->]]; done. }
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & [Hdis _] & _). rewrite ren_tgt in Hdis.
  assert (Hres : ∀ q c', MRes DD Θh M' (MkLoc LFq q) c' ↔ (q = ρB ∧ c' = cTree 1 1) ∨ (q = pBN ∧ c' = cP 1)).
  { intros q c'. unfold M'. rewrite (tags_mres_new MT LFq ρB Tree (cTree 0 1) q c' LF_M tyat_ρB). split.
    - intros (πc & -> & Hp & Hpr). apply paths_Tree in Hp as [-> | ->]; cbn in Hpr; injection Hpr as <-;
        [left|right]; split; reflexivity.
    - intros [[-> ->]|[-> ->]]; [exists []|exists [κN1]]; split_and!; try reflexivity; [constructor|apply PathOf_Tree_N1]. }
  split_and!.
  - exact step.
  - by_decide.
  - by_decide.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hres.
  - reflexivity.
  - reflexivity.
  - intros l c' Hl. exact (tags_mres_old MT LFq ρB (cTree 0 1) l c' Hl).
  - apply (tags_mres_old MT LFq ρB (cTree 0 1) lc1 (cTree 0 1)); [done|exact MT_res_lc1].
  - apply (tags_mres_old MT LFq ρB (cTree 0 1) loutN (cP 0)); [done|exact MT_res_loutN].
  - exact HMwf.
  - intros (κ & π' & Hp & Hne). apply PathsAt_ρB in Hp as [|[= -> ->]]; done.
  - exists N'', A'', A''', D''. split_and!.
    + exact HN.
    + apply HN. left. unfold NA. set_solver.
    + apply HN. left. unfold NA. set_solver.
    + apply HN. left. unfold NA. set_solver.
    + apply HN. by right; left.
    + apply HN. by right; right.
    + exact HA.
    + intros Hd%desc_B1. naive_solver.
    + intros Hd%desc_B1. naive_solver.
    + apply Hob. obs.
    + apply Hob. obs.
    + obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + exact ren_tgt.
    + unfold Ntgt. set_solver.
    + exact Hdis.
    + exact HA'''.
    + exact Hpkg.
Qed.

(** ** The package's existential form and its focused nodes, at the same step *)
Theorem exlt_focus :
  TagsStepOf MT M' eT r' (lt_sd Lc2 LFq Lc1 ρB Node) ∧
  ReductPackage DD [] bN tstep (MkEJ Θh Gs Ωi eT tBx Ωe) Ntgt Utgt StT MT Θh StT M' r' E3 CHole
    (lt_sd Lc2 LFq Lc1 ρB Node) ∧
  ∃ N'' D'' jB'', TValid DD [] D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
    PendUp DD (PR_Tags LFq ρB) tstep N''.
Proof.
  destruct (TagsStepOf_step DD [] Θh StT MT E3 Lc2 ρB Lc1 Node eTl Θh StT M' r' step)
    as (Lf0 & c0 & _ & _ & _ & _ & HM0 & _ & Hsd).
  unfold M' in HM0. destruct (pick_unique MT ρB Lf0 LFq _ _ MT_lF HM0) as [-> _].
  assert (Hpin : ∀ Lf, TagsStepOf MT M' eT r' (lt_sd Lc2 Lf Lc1 ρB Node) → Lf = LFq).
  { intros Lf H. pose proof (TagsStepOf_unique _ _ _ _ _ _ H Hsd) as Heq. injection Heq. intros. congruence. }
  destruct (lem_preservation_lt_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hyps step tgt_L tgt_Lf)
    as (Lf & HsdL & Hpkg). rewrite (Hpin Lf HsdL) in Hpkg.
  destruct (lt_focus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hyps step tgt_L tgt_Lf)
    as (Lf' & HsdL' & HF). rewrite (Hpin Lf' HsdL') in HF.
  split_and!; [exact Hsd|exact Hpkg|exact HF].
Qed.

(** ** Item 5: the rooted node, read through [PresHyps] directly *)
Theorem exlt_rooted_general :
  Q9 ≠ ∅ ∧ E3 ≠ CHole ∧ ac_A Ωi !! R9q = None ∧ ac_A (rq_al Q9 Ωi) !! R9q = Some Unstarted ∧
  (* the region the context starts is unstarted at D_step, restored there by lem:inert-weaken's transform *)
  ac_A Ωi !! Rx = Some Unstarted ∧ ac_A ΩT !! Rx = None ∧
  tconcl Droot = JExp (MkEJ Θh Gs (rq_al Q9 Ωi) (fill E3 eT) tBx (rq_al Q9 Ωd)) ∧
  subtree_at Droot [0] = Some D0 ∧ tconcl D0 = JExp (MkEJ Θh Gs (rq_al Q9 Ωi) eT tBx (rq_al Q9 Ωe)) ∧
  (* the target pending set is the one the outer continuation's T-Let reads; the root's own is empty *)
  subtree_at troot [1; 0] = Some tlk ∧ (∃ j, tconcl tlk = JExp j ∧ ac_N (ej_in j) = Ntgt) ∧
  ac_N Ωd = ∅ ∧ ac_U Ωd = Utgt ∧ Ntgt ≠ ∅ ∧ ac_N Ωi ≠ ∅ ∧
  PresHyps DD [] bN Θh StT MT E3 tstep Droot D0 Q9 [0] Gs Ωi eT tBx Ωe Ntgt Utgt ∧
  BasicStep DD [] Θh StT MT E3 eT Θh StT M' r'.
Proof.
  split_and!.
  - unfold Q9. apply non_empty_singleton_L.
  - discriminate.
  - reflexivity.
  - apply a_restore_new; [reflexivity|unfold Q9; set_solver].
  - exact ATx_Rx.
  - reflexivity.
  - reflexivity.
  - unfold Droot, D0. rewrite subtree_at_rq. reflexivity.
  - exact D0_concl.
  - reflexivity.
  - eexists. split; reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold Ntgt. apply non_empty_singleton_L.
  - change (ac_N Ωi) with NA. unfold NA. intros H. assert (Hl : lo0 ∈ ({[lo0; lout; lc1]} : LocSet)) by set_solver.
    rewrite H in Hl. by apply not_elem_of_empty in Hl.
  - exact hyps.
  - exact step.
Qed.

(** ** Item 2, the bounds beneath [ρB]: [lt_root_bounds] at the theorem's own hypotheses

    Derived at the root (lem:family-frontier, lem:advance-claim-below at
    D₀ in D_root), not supplied. At the written descendant [ρB.(Node,1)]
    ([MaxIdx = 0]) [c]'s projection has index [1]; the written consumable
    [L_o^{ρB.(Node,1)} ∈ U] ends at [⟨1⟩], within [c(Node,1) = 1]. *)
Theorem exlt_root_bounds :
  (Z.of_nat (cur_idx (cTree 0 1)) > max_idx StT ρB)%Z ∧
  (∀ πc, PathOf DD Tree πc → πc ≠ [] →
     ∃ k, root_at (cTree 0 1) πc = Some k ∧ (Z.of_nat k > max_idx StT (pos_extend ρB πc))%Z) ∧
  root_at (cTree 0 1) [κN1] = Some 1 ∧ max_idx StT pBN = 0%Z ∧
  loutN ∈ ac_U Ωi ∧ pos_extend ρB [κN1] = pBN ∧ EndOf DD Θh StT MT loutN (cP 1) ∧
  ∃ a b, root_at (cP 1) [] = Some a ∧ root_at (cTree 0 1) ([κN1] ++ []) = Some b ∧ a ≤ b.
Proof.
  destruct (lt_root_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hyps MT_res_lc1 tyat_ρB)
    as (H1 & H2 & H3).
  assert (HE : EndOf DD Θh StT MT loutN (cP 1)) by (exists (cP 0), P; split_and!; [exact MT_res_loutN|tyat|exact vwfT_loutN]).
  assert (HU : loutN ∈ ac_U Ωi) by (change (ac_U Ωi) with UT; unfold UT; set_solver).
  split_and!; [exact H1|exact H2|reflexivity|reflexivity|exact HU|reflexivity|exact HE|].
  destruct (H3 [κN1] Lo PathOf_Tree_N1 ltac:(done) HU) as (κ & _ & H4).
  apply (H4 (cP 1) P []); [exact HE|apply type_at_exact_spec; reflexivity|constructor].
Qed.

(** ** Item 3: a meaningful [N_r], at a second declaration list (component lemma)

    At Foundations' [DD] the rule's [N_r] is always empty: an advance needs
    a constructor with a self-recursive field ([Node] of [Tree], [Succ] of
    [Nat]), and the only nonempty path key of [Tree] is [(Node, 1)], of
    [Node] itself, while [Nat] has none. [DD2] adds
    [data T₂ = C_A P T₂ | C_B P T₂] ([⊢data], [DD2_wf]): at an advance past
    [C_A], the other constructor's payload position [(C_B, 1)] is a path
    with [kcon ≠ C_A]. *)

Notation T2 := (MkTy 10).
Notation CA := (MkCon 10).
Notation CB := (MkCon 11).
Notation κA := (MkKey CA 1).
Notation κB := (MkKey CB 1).
Notation Rd := (MkRegion 450).
Notation Ld := (MkAtom 451).
Notation Lfd := (MkAtom 452).
Notation L0d := (MkAtom 453).
Notation L'd := (MkAtom 454).
Notation ρd := (MkPos Rd []).

Definition DD2 : Decls := [MkDataDecl P [(MkP, [])]; MkDataDecl T2 [(CA, [P; T2]); (CB, [P; T2])]].
Definition Θd : Theta := {[Rd := T2]}.

Definition rank2 (τ : Ty) : nat := match ty_id τ with 10 => 1 | _ => 0 end.

Lemma DD2_Packs τ τ' : Packs DD2 τ τ' → rank2 τ' < rank2 τ.
Proof.
  intros (K & τs & (d & Hd & Hn & Hc) & Hin & Hne). cbv delta [DD2] in Hd.
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=; list_mem Hin; simplify_eq/=; unfold rank2; cbn;
    lia || by destruct Hne.
Qed.

Theorem DD2_wf : WfDecl DD2.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [DD2] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [DD2] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 1.
    + ordered 1.
  - apply (Packs_acyclic_of_rank rank2), DD2_Packs.
  - intros d Hd. cbv delta [DD2] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma Fac_T2 κ : InFac DD2 T2 κ ↔ κ = κA ∨ κ = κB.
Proof.
  split.
  - intros (τs & τj & (d & Hd & Hn & Hc) & Hj & Hl & Hne). destruct κ as [K j]; simpl in *. cbv delta [DD2] in Hd.
    list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=; destruct j as [|[|[|j]]]; simplify_eq/=; auto; lia.
  - intros [-> | ->]; exists [P; T2], P; (split_and!; [by_decide|simpl; lia|reflexivity|done]).
Qed.

Lemma Fac_P2 κ : ¬ InFac DD2 P κ.
Proof.
  intros (τs & τj & (d & Hd & Hn & Hc) & Hj & Hl & Hne). destruct κ as [K j]; simpl in *. cbv delta [DD2] in Hd.
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=; destruct j as [|j]; simplify_eq/=; lia.
Qed.

Lemma tof2 K τ' : (K = CA ∨ K = CB) → TypeOfField DD2 K 1 τ' ↔ τ' = P.
Proof.
  intros HK. split.
  - intros (τ & τs & (d & Hd & Hn & Hc) & _ & _ & Hl). cbv delta [DD2] in Hd.
    list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=; destruct HK as [[=]|[=]]; done.
  - intros ->. exists T2, [P; T2]. split_and!; [destruct HK as [-> | ->]; by_decide| |done|reflexivity].
    intros τ2 τs2 (d & Hd & Hn & Hc). cbv delta [DD2] in Hd.
    list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=; destruct HK as [[=]|[=]]; done.
Qed.

Lemma paths_T2 π : PathOf DD2 T2 π ↔ π = [] ∨ π = [κA] ∨ π = [κB].
Proof.
  split.
  - intros Hp. destruct π as [|κ π]; [by left|right].
    apply PathOf_cons_inv in Hp as (Hf & τj & Htf & Hp). apply Fac_T2 in Hf as [-> | ->];
      (apply tof2 in Htf as ->; [|tauto]); (destruct π as [|κ' π']; [tauto|]);
      apply PathOf_cons_inv in Hp as (Hf' & _); by apply Fac_P2 in Hf'.
  - intros [-> |[-> | ->]]; [constructor| |]; (econstructor; [apply Fac_T2; tauto|apply tof2; tauto|constructor]).
Qed.

Lemma desc_d q : DescAt DD2 Θd ρd q ↔ q = [] ∨ q = [κA] ∨ q = [κB].
Proof.
  rewrite <-paths_T2. split.
  - intros (τR & HR & Hd). injection HR as <-. by apply Desc_root in Hd.
  - intros Hp. exists T2. split; [reflexivity|]. by apply Desc_root.
Qed.

Lemma pathsat_d πc : PathsAt DD2 Θd ρd πc ↔ PathOf DD2 T2 πc.
Proof.
  split.
  - intros (τ & (τR & HR & Ht) & Hp). injection HR as <-. apply TypeAt_nil_inv in Ht as ->. done.
  - intros Hp. exists T2. split; [|done]. exists T2. split; [reflexivity|constructor].
Qed.

(** The input pending set: the chain root's [C_B] payload position, and the
    argument; the continuation's, by T-LetLoc-Advance-Tags' membership
    premise ([TagsN]): [N ∪ {L^{R}, L^{R.(C_A,1)}, L^{R.(C_B,1)}}] less
    [N_r = {L_0^{R.(C_B,1)}}]. *)
Definition N2 : LocSet := {[MkLoc L0d (MkPos Rd [κB]); MkLoc L'd ρd]}.
Definition Nk2 : LocSet := {[MkLoc L'd ρd; MkLoc Ld ρd; MkLoc Ld (MkPos Rd [κA]); MkLoc Ld (MkPos Rd [κB])]}.

Lemma tagsN_d x : x ∈ Nk2 ↔ TagsN DD2 Θd N2 Ld L0d ρd CA x.
Proof.
  unfold TagsN. split.
  - intros Hx. unfold Nk2 in Hx. set_unfold in Hx. split.
    + destruct Hx as [[[-> | ->] | ->] | ->]; [left; unfold N2; set_solver|right; exists []|right; exists [κA]|
        right; exists [κB]]; (split; [apply desc_d; tauto|reflexivity]).
    + intros (κ & π' & _ & _ & Hx'). destruct Hx as [[[-> | ->] | ->] | ->]; injection Hx' as Ha _; discriminate Ha.
  - intros ([Hx|(q & Hq & ->)] & Hnot).
    + unfold N2 in Hx. set_unfold in Hx. destruct Hx as [-> | ->].
      * exfalso. apply Hnot. exists κB, []. split_and!; [apply pathsat_d, paths_T2; tauto|done|reflexivity].
      * unfold Nk2. set_solver.
    + cbn [pos_region]. apply desc_d in Hq as [-> |[-> | ->]]; unfold Nk2; set_solver.
Qed.

Example exlt_nr_subtraction :
  WfDecl DD2 ∧ PathsAt DD2 Θd ρd [κB] ∧ kcon κB ≠ CA ∧ PathsAt DD2 Θd ρd [κA] ∧
  MkLoc L0d (MkPos Rd [κB]) ∈ N2 ∧ MkLoc L'd ρd ∈ N2 ∧
  (∀ x, x ∈ Nk2 ↔ TagsN DD2 Θd N2 Ld L0d ρd CA x) ∧
  (∀ x, x ∈ am_locset (repl Ld Lfd) Nk2 ↔ TagsN DD2 Θd N2 Lfd L0d ρd CA x) ∧
  (* N_r's member is subtracted, the other input member is kept *)
  MkLoc L0d (MkPos Rd [κB]) ∉ am_locset (repl Ld Lfd) Nk2 ∧ MkLoc L'd ρd ∈ am_locset (repl Ld Lfd) Nk2 ∧
  (* the fresh atom's family beneath ρ, both constructors' payload positions included *)
  MkLoc Lfd ρd ∈ am_locset (repl Ld Lfd) Nk2 ∧ MkLoc Lfd (MkPos Rd [κA]) ∈ am_locset (repl Ld Lfd) Nk2 ∧
  MkLoc Lfd (MkPos Rd [κB]) ∈ am_locset (repl Ld Lfd) Nk2 ∧ MkLoc Ld ρd ∉ am_locset (repl Ld Lfd) Nk2.
Proof.
  assert (HN : NAtom Ld ∉ locset_names N2).
  { intros (l & Hl & Hn)%elem_of_locset_names. unfold N2 in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; revert Hn; by_decide. }
  pose proof (lt_family_ren DD2 Θd N2 Ld Lfd L0d ρd CA Nk2 HN ltac:(done) ltac:(done) tagsN_d) as Hren.
  assert (Hnot : ∀ La, La ≠ L0d → ∀ x, loc_atom x = La →
    ¬ ∃ κ π', PathsAt DD2 Θd ρd (κ :: π') ∧ kcon κ ≠ CA ∧ x = MkLoc L0d (pos_extend ρd (κ :: π'))).
  { intros La HLa x Hx (κ & π' & _ & _ & ->). by apply HLa. }
  split_and!.
  - exact DD2_wf.
  - apply pathsat_d, paths_T2. tauto.
  - done.
  - apply pathsat_d, paths_T2. tauto.
  - unfold N2. set_solver.
  - unfold N2. set_solver.
  - exact tagsN_d.
  - exact Hren.
  - rewrite Hren. intros [_ Hn]. apply Hn. exists κB, []. split_and!; [apply pathsat_d, paths_T2; tauto|done|reflexivity].
  - apply Hren. split; [left; unfold N2; set_solver|by apply (Hnot L'd)].
  - apply Hren. split; [right; exists []; split; [apply desc_d; tauto|reflexivity]|by apply (Hnot Lfd)].
  - apply Hren. split; [right; exists [κA]; split; [apply desc_d; tauto|reflexivity]|by apply (Hnot Lfd)].
  - apply Hren. split; [right; exists [κB]; split; [apply desc_d; tauto|reflexivity]|by apply (Hnot Lfd)].
  - rewrite Hren. intros [[Hx|(q & _ & Hq)] _].
    + unfold N2 in Hx. set_unfold in Hx. destruct Hx as [Hx|Hx]; injection Hx as Ha; discriminate Ha.
    + injection Hq as Ha. discriminate Ha.
Qed.
