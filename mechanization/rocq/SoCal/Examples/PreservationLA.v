(** * lem:preservation-la: examples

    Typed instances, each run through [lem_preservation_la] at an actual
    D-LetLoc-After [BasicStep] over a real T-LetLoc-After node, every
    [PresHyps] field discharged (no [CfgWF] is assumed, except where
    [la_package_cfg] is the subject). Labels: "complete theorem application"
    means the conclusion is read off [lem_preservation_la] (or
    [lem_preservation_la_package], [la_focus], [la_package_cfg]) applied to
    that step; "complete theorem hypotheses" means [PresHyps] and the step
    are exhibited and read directly; "component lemma" means a lemma the
    theorem's proof uses, applied at a concrete state; there is no
    predicate-only check here. In each application the theorem's own
    witnesses are pinned: [L_f] and [c'] by the step's post-[M]
    ([pick_unique]), [c] by resolution functionality, and at section 1 also
    [c'] by lem:vwf-fun (1), [EndOf_functional] and [Front_functional]. The
    [max_idx] and [root_at] values beside the conclusions are computed facts
    of the concrete store and cursors, not theorem outputs.

    Section 1 (a rooted After at a nonempty path): [Examples.AdvanceClaimBelow]'s
    [tA = letloc Lc3^ρB = after(Tree@Lc2^ρB) in eBz], [ρB = R_o.(MkBox,1)],
    restored at [R_x], so [D_step = rq_tree {R_x} tA]; store [St4] (payload
    [ρB.(Node,1)[0]], [Leaf] at [ρB[1]], [R_o.(MkBox,2)[0]]), map [M3],
    [N = {L_o^{R_o}, L_o^ρB, Lc1^ρB}], [U = {L_o^{ρB.(Node,1)}, Lc2^ρB, L_o^{R_o.(MkBox,2)}}],
    under [Examples.PreservationLT]'s [E₃ = let z : Box@L_o^{R_o} = □ in
    letloc L₂^{R_x} = start R_x P in let q = MkP L₂^{R_x} in z], [Q = {R₉}],
    [p = [0]], [N_tgt = {L₂^{R_x}}], [U_tgt] the root's output [U]. The step
    picks [L_f = exla_LF], [c = ⟨1⟩(⟨1⟩)], [c' = ⟨2⟩(⟨1⟩)].

    - [exla_main] (complete theorem application; items 2, 4 (written), 5, 6,
      7): the After at the nonempty path [(MkBox,1)], so inside the theorem
      the nonempty route runs ([lem_future_claim_rooted], lem:live-prefix,
      lem:field-projection, [la_dagger_deep]). The family's two positions are
      both written ([MaxIdx(ρB) = 1 < 2], [MaxIdx(ρB.(Node,1)) = 0 < 1]); the
      new key resolves exactly at [ρB ↦ ⟨2⟩(⟨1⟩)] and [ρB.(Node,1) ↦ ⟨1⟩]
      ([after_mres_new]); every other atom's resolution is [M]'s
      ([after_mres_old]), the allocated positions do not move
      ([lem_allocpos_step_after]). [N'' = N ∪ {L_f^ρB, L_f^{ρB.(Node,1)}}],
      nothing subtracted. The override (up to [AEnvEq]) observes [L_f] at
      [ρB] and [ρB.(Node,1)], where [A] observed [Lc2]; [R_o.ε] and
      [R_o.(MkBox,2)], shown outside [Desc(R_o, (MkBox,1))], keep [L_o], and
      the other region [R_x] keeps [φ]. Discharge: [ρN_tgt = N_tgt ∋ L₂^{R_x}],
      rp:settled gives [N'' ∩ N_tgt = ∅], both nonempty, at [Q ≠ ∅] under
      [E₃ ≠ □].
    - [exla_focus] (complete theorem application of
      [lem_preservation_la_package] and [la_focus]; items 2, 6, 7): the
      existential package and the reduct derivation's focused node with
      D-LetLoc-After's row [PR_After L_f ρB] at [D_step], the step data pinned
      by [AfterStepOf_step] and [AfterStepOf_unique].
    - [exla_rooted_general] (complete theorem hypotheses; items 6, 7):
      [R₉] restored at the root's input only, [R_x] unstarted at [D_step] and
      absent from [tA]'s own input; [N_tgt] is the input pending set of the
      continuation's T-Let, the root's own output pending set is [∅].
    - [exla_deep_route] (component lemmas [lem_future_claim_rooted],
      [la_dagger_deep], [la_root_bounds], at the theorem's own hypotheses;
      item 2): the consumer of [(MkBox,1)] on a branch through [D₀], pinned
      ([L_x = L_o], the [MkBox] at [[0;0;1;1;0;0]]); the parent entry
      [E = L_o^{R_o}] with its projection [⟨0⟩(⟨0⟩)]; the written-consumable
      data at [L_o^{ρB.(Node,1)} ∈ U].

    Section 2 (region roots), both at [D_step = D_root = D₀], [E = □], [Q = ∅],
    [N_tgt = ∅].

    - [exla_root_main] (complete theorem application; items 1, 4 (unwritten)):
      [t9 = letloc L2^R = after(Tree@L^R) in let z = Leaf L2^R in L^R], store
      [St9 = [R[0] ↦ Leaf]]. [π = ε], so the [la_dagger_root] route. [R.ε] is
      written ([MaxIdx = 0 < 1]), the descendant [R.(Node,1)] is unwritten
      ([MaxIdx = -1 < 0], [written_at = ∅]); the new key resolves at
      [R.ε ↦ ⟨1⟩(⟨0⟩)] and [R.(Node,1) ↦ ⟨0⟩]. The override at [Desc(R, ε)] is
      the whole region.
    - [exla_root_nested] (complete theorem application; items 1, 4 (written
      strict descendant)): [t5] at [Γ₄ ≠ ∅], [N = {L^R, L1^R}], store [St2],
      [L2^R] a written nested [Node]: [c' = ⟨4⟩(⟨2⟩)],
      [MaxIdx(R) = 3 < 4], [MaxIdx(R.(Node,1)) = 1 < 2], the new key at
      [R.(Node,1) ↦ ⟨2⟩].
    - [exla_root_route] (component lemmas [la_dagger_root], [after_end_front],
      [la_root_bounds]; item 1): at [t9]; no consumable stands strictly below
      [R.ε], so the third bound is vacuous there.

    Section 3 (a deeper position; a fresh declaration list).

    - [exla_deeper_main] (complete theorem application; item 3, with item 2):
      [data S = Nil | Cons S S], [data M = MkM S], [data O = MkO M]
      ([exla_DD3_wf]); [letloc L2^ρ = after(S@L1^ρ) in let b = Nil L2^ρ in
      let c = Cons L_z^ρ [L1^ρ, b] in …] at [ρ = R.(MkO,1).(MkM,1)], so
      [π = π₀ ++ [κ]] with [π₀ = (MkO,1) ≠ ε], [κ = (MkM,1)]; store
      [[ρ[1] ↦ Nil]], map [{L_z^{R.ε} ↦ ⟨0⟩(⟨0⟩(⟨0⟩)), L1^ρ ↦ ⟨1⟩}], all
      fourteen clauses proved here ([exla_storewf]). The consumer is [MkM] at
      [L_z^{R.(MkO,1)}], pinned; the parent entry is [L_z^{R.(MkO,1)}], with
      projection [⟨0⟩ = M(L_z^ρ)]; [MaxIdx(ρ) = 1 < 2], the strict ancestors
      [R.(MkO,1)], [R.ε] keep [L_z].
    - The argument that this needs a fresh list, in section 3's opening
      comment, is prose, not a mechanized statement.

    Section 4 (components and the corollary).

    - [exla_storewf_after] (component lemma [storewf_after]): section 1's
      post-state, the family bounds from [la_root_bounds].
    - [exla_cfg_main] (complete theorem application of [la_package_cfg]):
      section 3's state as a configuration ([exla_cfg]), [Q = ∅], the two
      target conditions derived by the corollary.

    Gaps.
    - Items 3 and 6/7 are not combined: [exla_deeper_main] is at [E = □],
      [Q = ∅], [N_tgt = ∅]; only section 1 has [Q ≠ ∅], an outer context and a
      nonempty [N_tgt].
    - [S] has no factored field, so at section 3 the family is the single
      position [ρ] and [lem_family_frontier_after]'s strict-descendant case
      and the consumable bound are not reached at [π₀ ≠ ε].
    - An unwritten strict descendant at a nonempty path is not built: at
      section 1 [(Node,1)] holds the payload the enclosing [Node]'s field chain
      has written. The unwritten descendant is at the region root ([t9]).

    Not exercised: a nonempty [FD]; a D-LetLoc-After step other than as the
    first step of its state (no state here is literally another's reduct). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Admission Results.Admission
  Dynamic Results.Dynamic Rename Results.Rename Results.Adequacy StoreWF Results.StoreWF Alloc Results.Alloc Resolve
  Results.Resolve Chains Results.Chains Results.Descent Package Results.Restriction Results.InertRestore
  Results.InertWeaken Results.Rooted Prepare Results.Prepare Results.PreservationLV AtomMap Results.AtomMap
  Results.MapFresh Results.LSBridge Results.PreservationLS Results.FutureClaimBranch Results.LABridge
  Results.StoreTags Results.StoreAfter Results.PreservationLA Flow Results.Flow Results.ClaimFlow
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.ClaimDescends Examples.ClaimBelowWrapper Examples.AdvanceClaimBelow Examples.PreservationLT
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.EntryFollows Examples.ClaimBelow Examples.FutureClaim.

(** ** 1. The rooted After at [ρB = R_o.(MkBox,1)]: [tA] restored at [R_x], under [E₃], [Q = {R₉}] *)

Notation exla_LF := (MkAtom 450).
Notation exla_lF := (MkLoc (MkAtom 450) ρB).
Notation exla_lFN := (MkLoc (MkAtom 450) pBN).

Definition exla_tstep : rtree TLabel := rq_tree Qx tA.
Definition exla_Gs : TyCtx := MkTyCtx ∅ ΣB0 CBr2.
Definition exla_Ωi : AlCtx := rq_al Qx ΩA.

Definition exla_Gc : TyCtx := MkTyCtx (<[zq := tBx]> ∅) (ΣB0 ∪ {[lo0]}) CBr2.
Definition exla_C2 : CEnv := <[l2q := LStart Rx P]> CBr2.
Definition exla_Gc' : TyCtx := MkTyCtx (<[zq := tBx]> ∅) (ΣB0 ∪ {[lo0]}) exla_C2.

Definition exla_tdata : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh exla_Gc' Ωs (EData MkP l2q []) (MkLTy P l2q) Ωd).
Definition exla_tlk : rtree TLabel :=
  RNode (MkTLabel (RLet Ωd) (JExp (MkEJ Θh exla_Gc' Ωs (ELet qq (MkLTy P l2q) (EData MkP l2q []) (EVal (VVar zq))) tBx Ωd)))
    [exla_tdata;
     leaf RVar (MkEJ Θh (MkTyCtx (<[qq := MkLTy P l2q]> (<[zq := tBx]> ∅)) (ΣB0 ∪ {[lo0]} ∪ {[l2q]}) exla_C2) Ωd
       (EVal (VVar zq)) tBx Ωd)].
Definition exla_tk : rtree TLabel := RNode (MkTLabel RStart (JExp (MkEJ Θh exla_Gc Ωe k3 tBx Ωd))) [exla_tlk].
Definition exla_troot : rtree TLabel :=
  RNode (MkTLabel (RLet Ωe) (JExp (MkEJ Θh exla_Gs exla_Ωi (fill E3 eA) tBx Ωd))) [exla_tstep; exla_tk].

Definition exla_Droot : rtree TLabel := rq_tree Q9 exla_troot.
Definition exla_D0 : rtree TLabel := rq_tree Q9 exla_tstep.

Lemma exla_tstep_concl : tconcl exla_tstep = JExp (MkEJ Θh exla_Gs exla_Ωi eA tBx Ωe).
Proof. reflexivity. Qed.

Lemma exla_valid_tstep : TValid DD [] exla_tstep.
Proof.
  apply TValid_rq; [exact valid_tA|]. intros R HR Hin. unfold Qx in HR. apply elem_of_singleton in HR as ->.
  revert Hin. by_decide.
Qed.

Lemma exla_cc_tstep : ClauseComplete exla_tstep.
Proof. apply ClauseComplete_rq, cc_tA. Qed.

Lemma exla_valid_tdata : TValid DD [] exla_tdata.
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
  - eapply notin_fieldlinks_other; [unfold exla_C2; by rewrite lookup_insert|done].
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

Ltac exla_fresh_set := apply Fresh_locset_iff; intros ?x ?Hx; unfold ΣB0, Ωe, ΩBe in *; cbn [ac_N ac_U rq_al] in Hx;
  set_unfold in Hx; repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst;
  first [done|by_decide].

Lemma exla_valid_tk : TValid DD [] exla_tk.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + exists P. split_and!; [reflexivity|constructor|]. left. split; [exact ABcx_Rx|done].
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exla_Gc Ωe rq_al ΩBe].
      split_and!; [apply Fresh_tenv_iff; intros x t Hx; map_cases Hx; split; [done|by_decide]|exla_fresh_set|
        apply Fresh_cenv_iff; intros l le Hx; unfold CBr2 in Hx; map_cases Hx; split; by_decide|
        exact AFresh_L2q|exla_fresh_set|exla_fresh_set].
    + set_solver.
    + intros [=].
  - exists exla_tlk. split_and!; [done| |].
    + unfold exla_tlk. apply adequacy_Let. eexists _, _. split_and!; [done|exact exla_valid_tdata| |eprem|eprem].
      apply adequacy_Var; split; [|done]; simpl; split_and!;
        [rewrite ?lookup_insert, ?lookup_insert_ne by done; reflexivity|set_solver|tyat|reflexivity].
    + simpl. unfold ΩBe. cbn [ac_N ac_U ac_A]. split_and!; try done.
      intros x. split.
      * intros ->%elem_of_singleton. right. exists []. split; [by apply paths_Rx|done].
      * intros [Hx|(π & Hp & ->)]; [set_solver|]. apply paths_Rx in Hp as ->. set_solver.
Qed.

Lemma exla_fill_E3 : fill E3 eA = ELet zq tBx eA k3.
Proof. reflexivity. Qed.

Lemma exla_valid_troot : TValid DD [] exla_troot.
Proof.
  unfold exla_troot, exla_Gs. rewrite exla_fill_E3. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exla_valid_tstep|exact exla_valid_tk|eprem|eprem].
Qed.

Lemma exla_cc_troot : ClauseComplete exla_troot.
Proof.
  unfold exla_troot. apply ClauseComplete_node. split; [intros ? Hn; discriminate Hn|].
  apply Forall_cons_2; [exact exla_cc_tstep|]. apply Forall_cons_2; [|apply Forall_nil_2].
  unfold exla_tk, exla_tlk, exla_tdata, leaf. cc_tac.
Qed.

(** *** The restriction at [Q = {R₉}] *)

Lemma exla_rs_tA : rs_tree Q9 tA = tA.
Proof.
  unfold tA, tBz', tBleaf', tBw, tBnode, tBf1, tBf2, tBbox, jBz, jBf, leaf.
  repeat (rewrite !rs_tree_node; cbn [fmap list_fmap]).
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al.
  unfold ΩA, ΩB0', ΩBz, ΩBm, ΩBf1, ΩBf2, ΩBe. cbn [ac_A ac_N ac_U].
  repeat (rewrite drop9 by reflexivity). reflexivity.
Qed.

Lemma exla_D0_concl : tconcl exla_D0 = JExp (MkEJ Θh exla_Gs (rq_al Q9 exla_Ωi) eA tBx (rq_al Q9 Ωe)).
Proof. reflexivity. Qed.

Lemma exla_inert9 : InertJ R9q (tconcl exla_D0).
Proof.
  rewrite exla_D0_concl. cbn [InertJ]. unfold AlInert, CtxInert, rq_al, exla_Ωi, ΩA, exla_Gs.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region tBx]. split_and!.
  - apply a_restore_new; [reflexivity|unfold Q9; set_solver].
  - intros l Hl. unfold NA in Hl. set_unfold in Hl. destruct Hl as [[->| ->]| ->]; discriminate.
  - intros l Hl. unfold UB0 in Hl. set_unfold in Hl. destruct Hl as [[-> | ->]| ->]; discriminate.
  - by_decide.
  - intros x s Hx. by rewrite lookup_empty in Hx.
  - intros l Hl. unfold ΣB0 in Hl. set_unfold in Hl. destruct Hl as [[-> | ->]| ->]; discriminate.
  - intros k le Hk. unfold CBr2 in Hk. map_cases Hk; split; discriminate.
  - discriminate.
Qed.

Lemma exla_unresolved9 Θ : Unresolved DD Θ M3 R9q.
Proof. intros L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply keys3 in HM. discriminate HM. Qed.

Lemma exla_restriction : InertRestriction DD [] Q9 M3 exla_tstep exla_D0.
Proof.
  split_and!.
  - apply TValid_rq; [exact exla_valid_tstep|]. rewrite exla_tstep_concl. intros R HR Hin. unfold Q9 in HR.
    apply elem_of_singleton in HR as ->. revert Hin. by_decide.
  - by eexists.
  - intros R HR. unfold Q9 in HR. apply elem_of_singleton in HR as ->. split; [exact exla_inert9|apply exla_unresolved9].
  - unfold exla_D0. rewrite rs_rq_tree. unfold exla_tstep. rewrite rs_rq_comm by (unfold Q9, Qx; set_solver). rewrite exla_rs_tA.
    apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exla_root_j :
  ∃ j, tconcl exla_Droot = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. set_unfold in Hl. by destruct Hl as [-> | ->].
Qed.

Lemma exla_rooted : RootedAt DD [] bN M3 exla_tstep exla_Droot exla_D0 Q9 [0].
Proof.
  split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold exla_Droot, exla_D0. rewrite subtree_at_rq. reflexivity.
  - exact exla_restriction.
  - exact exla_root_j.
Qed.

Lemma exla_valid_Droot : TValid DD [] exla_Droot.
Proof.
  apply TValid_rq; [exact exla_valid_troot|]. intros R HR Hin. unfold Q9 in HR. apply elem_of_singleton in HR as ->.
  revert Hin. by_decide.
Qed.

(** *** The invariant at [D_step]'s input *)

Lemma exla_swf : StoreWF DD Θh ΣB0 CBr2 (a_restore Qx AA) NA UB0 M3 St4.
Proof.
  apply (lem_inert_restore DD Θh); [exact DD_wf|exact wlog3|exact storewf3| |].
  - intros R HR. unfold Qx in HR. apply elem_of_singleton in HR as ->. reflexivity.
  - intros R HR Lx π _ (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply keys3 in HM. unfold Qx in HR.
    apply elem_of_singleton in HR as ->. discriminate HM.
Qed.

Lemma exla_static_names a : StaticOcc exla_Gs exla_Ωi a → a ∈ [NAtom Lo; NRegion Ro; NAtom Lc1; NAtom Lc2; NRegion Rx].
Proof.
  unfold StaticOcc, exla_Gs, exla_Ωi, rq_al, ΩA. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold ΣB0 in Hl. set_unfold in Hl.
    destruct Hl as [[-> | ->] | ->]; cbn in Ha; set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold CBr2 in Hl. map_cases Hl; cbn in Ha; set_solver.
  - destruct H as (R & s & HR & [->|Ho]).
    + apply a_restore_cases in HR as [HR|(_ & HR & _)].
      * unfold AA in HR. apply lookup_singleton_Some in HR as [<- _]. set_solver.
      * unfold Qx in HR. apply elem_of_singleton in HR as ->. set_solver.
    + apply a_restore_cases in HR as [HR|(_ & _ & ->)]; [|done].
      unfold AA in HR. apply lookup_singleton_Some in HR as [_ <-].
      destruct Ho as (π & L & Hf & ->). unfold fA, fam_point in Hf.
      destruct (decide (π = [κB1; κN1])); [injection Hf as <-; set_solver|].
      destruct (decide (π = [κB1])); [injection Hf as <-; set_solver|].
      apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold NA in Hl. set_unfold in Hl.
    destruct Hl as [[-> | ->] | ->]; cbn in Ha; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold UB0 in Hl. set_unfold in Hl.
    destruct Hl as [[-> | ->] | ->]; cbn in Ha; set_solver.
Qed.

Lemma exla_grounded : Grounded exla_Gs exla_Ωi M3 (fill E3 eA) [].
Proof.
  intros a _ Ho. apply exla_static_names in Ho. rewrite !elem_of_app. set_unfold in Ho.
  destruct Ho as [->|[->|[->|[->|[->|[]]]]]];
    [left; apply elem_of_menv_names; exists lo0, (cBox 0 0 0 0); (split; [reflexivity|cbn; set_solver])
    |left; apply elem_of_menv_names; exists lo0, (cBox 0 0 0 0); (split; [reflexivity|cbn; set_solver])
    |left; apply elem_of_menv_names; exists lc1, (cTree 0 1); (split; [reflexivity|cbn; set_solver])
    |left; apply elem_of_menv_names; exists lc2, (cTree 1 1); (split; [reflexivity|cbn; set_solver])
    |right; left; by_decide].
Qed.

Lemma exla_frame_regions R : af_occ (judg_frame exla_Gs exla_Ωi None (Some eA) St4 M3 [] (Some bN)) R → R = Ro ∨ R = Rx.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exla_static_names in Hs. set_unfold in Hs. destruct Hs as [[=]|[[= ->]|[[=]|[[=]|[[= ->]|[]]]]]]; tauto.
  - unfold St4 in Hs. cbn in Hs. set_unfold in Hs. destruct Hs as [[= ->]|[[= ->]|[[= ->]|[]]]]; tauto.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (keys3 _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. by left.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exla_adq_eA : ExprAdq DD Θh eA.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Ro → LocAdq DD Θh l).
  { intros l Hl. exists Box. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold eA, eBz, eBw, eBnode, eBf1, eBf2, eBx. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma exla_adequate : Adequate DD Θh (judg_frame exla_Gs exla_Ωi None (Some eA) St4 M3 [] (Some bN)).
Proof.
  split_and!.
  - intros R HR. destruct (exla_frame_regions R HR) as [-> | ->]; by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact exla_adq_eA.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exla_Gs in HR. cbn [tc_C] in HR.
    change (cenv_starts CBr2) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exla_Gs in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold CBr2 in Hl. map_cases Hl; cbn in Ht; [|by apply elem_of_nil in Ht].
    apply elem_of_list_singleton in Ht as ->. exists Box. split_and!; [reflexivity|by_decide|by_decide].
  - intros R HR. destruct (exla_frame_regions R HR) as [-> | ->]; [exists Box|exists P]; (split; [reflexivity|by_decide]).
  - intros b [= <-]. by_decide.
Qed.

Lemma exla_wfinv : WfInv DD [] bN Θh exla_Gs exla_Ωi M3 St4 eA.
Proof. split_and!; [exact wlog3|exact DD_wf|exact exla_swf|exact exla_adequate]. Qed.

Theorem exla_hyps : PresHyps DD [] bN Θh St4 M3 E3 exla_tstep exla_Droot exla_D0 Q9 [0] exla_Gs exla_Ωi eA tBx Ωe Ntgt Utgt.
Proof.
  constructor.
  - exact exla_tstep_concl.
  - exact exla_valid_tstep.
  - exact exla_wfinv.
  - split.
    + apply set_eq. intros x. unfold Ntgt, exla_Ωi, rq_al, ΩA, NA. cbn [ac_N]. set_solver.
    + intros l Hl. unfold Utgt in Hl. set_unfold in Hl. by destruct Hl as [-> | ->].
  - exact exla_grounded.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - exact exla_rooted.
  - exact exla_valid_Droot.
  - eexists _, _, _, _. split; [reflexivity|]. apply sort_restore, sort_restore, AOfSort_AA.
  - apply ClauseComplete_rq, exla_cc_troot.
  - exact M3_wf.
Qed.

(** ** The step: [L_f = exla_LF], [c = M(Lc2^ρB) = ⟨1⟩(⟨1⟩)], [c' = ⟨2⟩(⟨1⟩)] *)

Definition exla_M' : MEnv := <[exla_lF := cTree 2 1]> M3.
Definition exla_r' : Expr := atom_rename Lc3 exla_LF eBz.

Lemma exla_LF_M : NAtom exla_LF ∉ menv_names M3.
Proof.
  intros (l & c & Hl & Hn)%elem_of_menv_names. unfold M3 in Hl. map_cases Hl; revert Hn; by_decide.
Qed.

Lemma exla_fresh : FreshForTransition Θh St4 M3 E3 eA [] (NAtom exla_LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|exact (exla_LF_M H)|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exla_step : BasicStep DD [] Θh St4 M3 E3 eA Θh St4 exla_M' exla_r'.
Proof. unfold eA, exla_M', exla_r'. eapply D_After; [exact M3_res_lc2|exact vwf_lc2|exact exla_fresh]. Qed.

Lemma exla_M3_lF : M3 !! exla_lF = None.
Proof. reflexivity. Qed.

Lemma exla_tgt_L x : x ∈ Ntgt → loc_atom x ≠ Lc3.
Proof. unfold Ntgt. intros ->%elem_of_singleton. done. Qed.

Lemma exla_tgt_Lf Lf c : M3 !! MkLoc Lf ρB = None → exla_M' = <[MkLoc Lf ρB := c]> M3 → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf.
Proof.
  intros HN HM x Hx. unfold exla_M' in HM. destruct (pick_unique M3 ρB Lf exla_LF c _ exla_M3_lF HM) as [-> _].
  unfold Ntgt in Hx. apply elem_of_singleton in Hx as ->. done.
Qed.

Lemma exla_ren_tgt : rn_locset (sd_ren (la_sd Lc3 exla_LF Lc2 ρB Tree)) Ntgt = Ntgt.
Proof.
  cbn [sd_ren la_sd ls_ren rn_locset]. apply am_locset_fix. unfold Ntgt.
  intros (l & Hl & Hn)%elem_of_locset_names. apply elem_of_singleton in Hl as ->. revert Hn. by_decide.
Qed.

(** [D_step]'s own override of [A] at [Desc(R_o, (MkBox,1))]. *)
Definition exla_Adesc : AEnv := <[Ro := Started (fam_desc DD Box [κB1] exla_LF fA)]> (a_restore Qx AA).

Lemma exla_AA_Ro : a_restore Qx AA !! Ro = Some (Started fA).
Proof. by apply a_restore_old. Qed.

Lemma exla_desc_eq : a_desc DD Θh (a_restore Qx AA) Ro [κB1] exla_LF = Some exla_Adesc.
Proof. apply a_desc_Some. eexists _, _. split_and!; [reflexivity|apply PathOf_Box_B1|exact exla_AA_Ro|reflexivity]. Qed.

(** ** Items 2, 4 (written descendant), 5, 6, 7: the theorem at the actual step *)
Theorem exla_main :
  (* the step and its exact reduct *)
  BasicStep DD [] Θh St4 M3 E3 eA Θh St4 exla_M' exla_r' ∧ NAtom exla_LF ∈ expr_names exla_r' ∧
  NAtom Lc3 ∉ expr_names exla_r' ∧
  (* item 2: the After stands at the nonempty path (MkBox,1) *)
  loc_pos lc3 = ρB ∧ pos_path ρB = [κB1] ∧ pos_path ρB ≠ [] ∧
  (* item 4: the two positions of the family, both written here, and their bounds *)
  max_idx St4 ρB = 1%Z ∧ max_idx St4 pBN = 0%Z ∧ root_at (cTree 2 1) [] = Some 2 ∧ root_at (cTree 2 1) [κN1] = Some 1 ∧
  (∀ q c0, MRes DD Θh exla_M' (MkLoc exla_LF q) c0 ↔ (q = ρB ∧ c0 = cTree 2 1) ∨ (q = pBN ∧ c0 = cP 1)) ∧
  (* old resolutions and allocated positions *)
  (∀ l c0, loc_atom l ≠ exla_LF → MRes DD Θh exla_M' l c0 ↔ MRes DD Θh M3 l c0) ∧
  MRes DD Θh exla_M' lc2 (cTree 1 1) ∧ MRes DD Θh exla_M' lc2N (cP 1) ∧ MRes DD Θh exla_M' lo0 (cBox 0 0 0 0) ∧
  (∀ ρ', AllocPos DD Θh exla_M' ρ' ↔ AllocPos DD Θh M3 ρ') ∧
  ∃ N'' A'' A''' D'',
    (* the theorem's own witnesses: the step's traversal end is [c'], with [EndOf], [Front] *)
    FreshForTransition Θh St4 M3 E3 eA [] (NAtom exla_LF) ∧
    MRes DD Θh M3 lc2 (cTree 1 1) ∧ VWF DD St4 ρB (cTree 1 1) Tree (cTree 2 1) ∧
    EndOf DD Θh St4 M3 lc2 (cTree 2 1) ∧ Front DD Θh St4 M3 NA lc2 (cTree 2 1) ∧
    (∀ c1, VWF DD St4 ρB (cTree 1 1) Tree c1 → c1 = cTree 2 1) ∧ (∀ c1, EndOf DD Θh St4 M3 lc2 c1 → c1 = cTree 2 1) ∧
    (∀ cf, Front DD Θh St4 M3 NA lc2 cf → cf = cTree 2 1) ∧
    exla_M' = <[exla_lF := cTree 2 1]> M3 ∧ exla_r' = am_expr (repl Lc3 exla_LF) eBz ∧
    AfterStepOf M3 exla_M' eA exla_r' (la_sd Lc3 exla_LF Lc2 ρB Tree) ∧
    (* (†): strict *)
    (Z.of_nat (cur_idx (cTree 2 1)) > max_idx St4 ρB)%Z ∧
    (* N'' = N ∪ L_f's family beneath ρB, no subtraction *)
    (∀ x, x ∈ N'' ↔ x ∈ NA ∨ x = exla_lF ∨ x = exla_lFN) ∧ lo0 ∈ N'' ∧ lout ∈ N'' ∧ lc1 ∈ N'' ∧ exla_lF ∈ N'' ∧ exla_lFN ∈ N'' ∧
    (* item 5: the override, up to [AEnvEq]; [R_o.ε] and [R_o.(MkBox,2)] lie outside Desc(R_o, (MkBox,1)) *)
    AEnvEq exla_Adesc A'' ∧ Desc DD Box [κB1] [κB1] ∧ Desc DD Box [κB1] [κB1; κN1] ∧
    ¬ Desc DD Box [κB1] [] ∧ ¬ Desc DD Box [κB1] [κB2] ∧
    ObsAt DD Θh A'' ρB (OLoc exla_lF) ∧ ObsAt DD Θh (a_restore Qx AA) ρB (OLoc lc2) ∧
    ObsAt DD Θh A'' pBN (OLoc exla_lFN) ∧ ObsAt DD Θh (a_restore Qx AA) pBN (OLoc lc2N) ∧
    ObsAt DD Θh A'' (MkPos Ro []) (OLoc lo0) ∧ ObsAt DD Θh (a_restore Qx AA) (MkPos Ro []) (OLoc lo0) ∧
    ObsAt DD Θh A'' pB2 (OLoc lpB) ∧ ObsAt DD Θh (a_restore Qx AA) pB2 (OLoc lpB) ∧
    ObsAt DD Θh A'' (MkPos Rx []) OPhi ∧ ObsAt DD Θh (a_restore Qx AA) (MkPos Rx []) OPhi ∧
    (* items 6, 7: discharge, both sides nonempty, at the rooted node *)
    rn_locset (sd_ren (la_sd Lc3 exla_LF Lc2 ρB Tree)) Ntgt = Ntgt ∧ l2q ∈ Ntgt ∧ N'' ∩ Ntgt = ∅ ∧
    A''' = am_aenv (repl Lc3 exla_LF) (ac_A Ωe) ∧
    AOfSort DD Θh A'' ∧ AOfSort DD Θh A''' ∧ MWF DD Θh exla_M' ∧
    ReductPackageAt DD [] bN exla_tstep (MkEJ Θh exla_Gs exla_Ωi eA tBx Ωe) Ntgt Utgt St4 M3 Θh St4 exla_M' exla_r' E3 CHole
      (la_sd Lc3 exla_LF Lc2 ρB Tree) ΣB0 (<[exla_lF := LAfter (MkLTy Tree lc2)]> CBr2) A'' N'' UB0 A''' ∅ D''.
Proof.
  destruct (lem_preservation_la _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps exla_step exla_tgt_L exla_tgt_Lf)
    as (Lf & c & c' & N'' & A'' & A''' & D'' & Hfr & Hc & Hv & Hend & Hfront & _ & _ & HM & Hr & Hren & Hsd & HN'' & HA'' & HA''' &
        Hdag & HsA & HsA' & HMwf & Hpkg).
  assert (c = cTree 1 1) as -> by exact (MRes_functional _ _ _ _ M3_unique Hc M3_res_lc2).
  unfold exla_M' in HM. destruct (pick_unique M3 ρB Lf exla_LF _ _ exla_M3_lF HM) as [-> ->].
  assert (HA : AEnvEq exla_Adesc A'').
  { assert (H : opt_rel AEnvEq (Some exla_Adesc) (Some A'')) by (rewrite <-exla_desc_eq; exact HA''). exact H. }
  assert (Hob : ∀ q o, ObsAt DD Θh exla_Adesc q o → ObsAt DD Θh A'' q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [exact HA|exact Ho]. }
  assert (HN : ∀ x, x ∈ N'' ↔ x ∈ NA ∨ x = exla_lF ∨ x = exla_lFN).
  { intros x. rewrite HN''. unfold AfterN. change (ac_N exla_Ωi) with NA. split.
    - intros [Hx|(q & (τR & HR & Hd) & ->)]; [by left|]. simpl in HR. injection HR as <-. simpl in Hd.
      apply desc_B1 in Hd as [-> | ->]; [right; left|right; right]; reflexivity.
    - intros [Hx|[-> | ->]]; [by left|right; exists [κB1]|right; exists [κB1; κN1]];
        (split; [exists Box; split; [reflexivity|apply desc_B1; tauto]|reflexivity]). }
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & [Hdis _] & _). rewrite exla_ren_tgt in Hdis.
  assert (Hres : ∀ q c0, MRes DD Θh exla_M' (MkLoc exla_LF q) c0 ↔ (q = ρB ∧ c0 = cTree 2 1) ∨ (q = pBN ∧ c0 = cP 1)).
  { intros q c0. unfold exla_M'. rewrite (after_mres_new M3 exla_LF ρB Tree (cTree 2 1) q c0 exla_LF_M tyat_ρB). split.
    - intros (πc & -> & Hp & Hpr). apply paths_Tree in Hp as [-> | ->]; cbn in Hpr; injection Hpr as <-;
        [left|right]; split; reflexivity.
    - intros [[-> ->]|[-> ->]]; [exists []|exists [κN1]]; split_and!; try reflexivity; [constructor|apply PathOf_Tree_N1]. }
  split_and!.
  - exact exla_step.
  - by_decide.
  - by_decide.
  - reflexivity.
  - reflexivity.
  - done.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hres.
  - intros l c0 Hl. exact (after_mres_old M3 exla_LF ρB (cTree 2 1) l c0 Hl).
  - apply (after_mres_old M3 exla_LF ρB (cTree 2 1) lc2 (cTree 1 1)); [done|exact M3_res_lc2].
  - apply (after_mres_old M3 exla_LF ρB (cTree 2 1) lc2N (cP 1)); [done|exact M3_res_lc2N].
  - apply (after_mres_old M3 exla_LF ρB (cTree 2 1) lo0 (cBox 0 0 0 0)); [done|exact M3_res_lo0].
  - intros ρ'. exact (lem_allocpos_step_after M3 St4 exla_LF Lc2 ρB Tree (cTree 1 1) (cTree 2 1) ρ' exla_LF_M tyat_ρB M3_res_lc2 vwf_lc2).
  - exists N'', A'', A''', D''. split_and!.
    + exact exla_fresh.
    + exact M3_res_lc2.
    + exact vwf_lc2.
    + exact Hend.
    + exact Hfront.
    + intros c1 H. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo H vwf_lc2).
    + intros c1 H. exact (EndOf_functional _ _ _ _ _ DD_wf M3_unique H Hend).
    + intros cf H. exact (Front_functional _ _ _ _ _ _ DD_wf M3_unique H Hfront).
    + reflexivity.
    + exact Hren.
    + exact Hsd.
    + exact Hdag.
    + exact HN.
    + apply HN. left. unfold NA. set_solver.
    + apply HN. left. unfold NA. set_solver.
    + apply HN. left. unfold NA. set_solver.
    + apply HN. by right; left.
    + apply HN. by right; right.
    + exact HA.
    + apply desc_B1. by left.
    + apply desc_B1. by right.
    + intros Hd%desc_B1. naive_solver.
    + intros Hd%desc_B1. naive_solver.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + exact exla_ren_tgt.
    + unfold Ntgt. set_solver.
    + exact Hdis.
    + exact HA'''.
    + exact HsA.
    + exact HsA'.
    + exact HMwf.
    + exact Hpkg.
Qed.

(** ** The package's existential form and its focused nodes, at the same step *)
Theorem exla_focus :
  AfterStepOf M3 exla_M' eA exla_r' (la_sd Lc3 exla_LF Lc2 ρB Tree) ∧
  ReductPackage DD [] bN exla_tstep (MkEJ Θh exla_Gs exla_Ωi eA tBx Ωe) Ntgt Utgt St4 M3 Θh St4 exla_M' exla_r' E3 CHole
    (la_sd Lc3 exla_LF Lc2 ρB Tree) ∧
  ∃ N'' D'' jB'', TValid DD [] D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = exla_r' ∧ ac_N (ej_in jB'') = N'' ∧
    PendUp DD (PR_After exla_LF ρB) exla_tstep N''.
Proof.
  destruct (AfterStepOf_step DD [] Θh St4 M3 E3 Lc3 ρB Lc2 Tree eBz Θh St4 exla_M' exla_r' exla_step)
    as (Lf0 & c0 & c1 & _ & _ & _ & _ & _ & HM0 & _ & Hsd).
  unfold exla_M' in HM0. destruct (pick_unique M3 ρB Lf0 exla_LF _ _ exla_M3_lF HM0) as [-> _].
  assert (Hpin : ∀ Lf, AfterStepOf M3 exla_M' eA exla_r' (la_sd Lc3 Lf Lc2 ρB Tree) → Lf = exla_LF).
  { intros Lf H. pose proof (AfterStepOf_unique _ _ _ _ _ _ H Hsd) as Heq. injection Heq. intros. congruence. }
  destruct (lem_preservation_la_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps exla_step exla_tgt_L exla_tgt_Lf)
    as (Lf & HsdL & Hpkg). rewrite (Hpin Lf HsdL) in Hpkg.
  destruct (la_focus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps exla_step exla_tgt_L exla_tgt_Lf)
    as (Lf' & HsdL' & HF). rewrite (Hpin Lf' HsdL') in HF.
  split_and!; [exact Hsd|exact Hpkg|exact HF].
Qed.

(** ** Items 6, 7: the rooted node, read through [PresHyps] directly *)
Theorem exla_rooted_general :
  Q9 ≠ ∅ ∧ E3 ≠ CHole ∧ ac_A exla_Ωi !! R9q = None ∧ ac_A (rq_al Q9 exla_Ωi) !! R9q = Some Unstarted ∧
  ac_A exla_Ωi !! Rx = Some Unstarted ∧ ac_A ΩA !! Rx = None ∧
  tconcl exla_Droot = JExp (MkEJ Θh exla_Gs (rq_al Q9 exla_Ωi) (fill E3 eA) tBx (rq_al Q9 Ωd)) ∧
  subtree_at exla_Droot [0] = Some exla_D0 ∧
  tconcl exla_D0 = JExp (MkEJ Θh exla_Gs (rq_al Q9 exla_Ωi) eA tBx (rq_al Q9 Ωe)) ∧
  subtree_at exla_troot [1; 0] = Some exla_tlk ∧ (∃ j, tconcl exla_tlk = JExp j ∧ ac_N (ej_in j) = Ntgt) ∧
  ac_N Ωd = ∅ ∧ ac_U Ωd = Utgt ∧ Ntgt ≠ ∅ ∧ ac_N exla_Ωi ≠ ∅ ∧
  PresHyps DD [] bN Θh St4 M3 E3 exla_tstep exla_Droot exla_D0 Q9 [0] exla_Gs exla_Ωi eA tBx Ωe Ntgt Utgt ∧
  BasicStep DD [] Θh St4 M3 E3 eA Θh St4 exla_M' exla_r'.
Proof.
  split_and!.
  - unfold Q9. apply non_empty_singleton_L.
  - discriminate.
  - reflexivity.
  - apply a_restore_new; [reflexivity|unfold Q9; set_solver].
  - apply a_restore_new; [reflexivity|unfold Qx; set_solver].
  - reflexivity.
  - reflexivity.
  - unfold exla_Droot, exla_D0. rewrite subtree_at_rq. reflexivity.
  - exact exla_D0_concl.
  - reflexivity.
  - eexists. split; reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold Ntgt. apply non_empty_singleton_L.
  - change (ac_N exla_Ωi) with NA. unfold NA. intros H. assert (Hl : lo0 ∈ ({[lo0; lout; lc1]} : LocSet)) by set_solver.
    rewrite H in Hl. by apply not_elem_of_empty in Hl.
  - exact exla_hyps.
  - exact exla_step.
Qed.

(** ** Item 2: the nonempty route's components, at the theorem's own hypotheses

    The theorem's proof at this instance applies [lem_future_claim_rooted],
    lem:live-prefix, lem:field-projection and [la_dagger_deep]. Here
    [lem_future_claim_rooted] is applied to [exla_hyps] itself and its
    consumer pinned; [la_dagger_deep] is applied at the parent entry
    [E = L_o^{R_o}], with [L_v = L_o], [κ = (MkBox,1)], whose projection
    [⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)(MkBox,1) = ⟨0⟩(⟨0⟩) = M(L_o^ρB)]; [la_root_bounds]
    gives the bound at the written descendant and the advance claim at the
    written consumable [L_o^{ρB.(Node,1)} ∈ U]. *)
Definition exla_c : NodeAddr := [0; 0; 1; 1; 0; 0].

Lemma exla_Droot_data : data_addrs_ok exla_Droot [[0; 0; 0]; [0; 0; 1; 0]; exla_c; [1; 0; 0]] = true.
Proof. reflexivity. Qed.

Theorem exla_deep_route :
  (* the factored-field consumer of (MkBox,1) on some branch through D₀, pinned *)
  (∃ Br Ωr, Branch exla_Droot Br ∧ MkBnd [0] SIn ∈ Br ∧ Ωr = rq_al Q9 exla_Ωi ∧
     FactoredFieldConsumer DD exla_Droot Θh exla_Gs Ωr Br Ro [] MkBox 1) ∧
  (∀ Lx c lC τs Ls Ls' Θc Gc Ωc args τC Ωc',
     lC = MkLoc Lx (MkPos Ro []) →
     label_at exla_Droot c = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θc Gc Ωc (EData MkBox lC args) τC Ωc'))) →
     Lx = Lo ∧ c = exla_c) ∧
  (* the parent entry: lem:live-prefix's and lem:field-projection's conclusions, at this state *)
  ObsAt DD Θh (a_restore Qx AA) (MkPos Ro []) (OLoc lo0) ∧ lo0 ∈ NA ∧ lout ∈ NA ∧
  proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0) ∧ MRes DD Θh M3 lout (cTree 0 0) ∧
  (* la_dagger_deep *)
  (Z.of_nat (cur_idx (cTree 2 1)) > max_idx St4 ρB)%Z ∧
  (* la_root_bounds *)
  (∀ πc, PathOf DD Tree πc → ∃ k, root_at (cTree 2 1) πc = Some k ∧ (Z.of_nat k > max_idx St4 (pos_extend ρB πc))%Z) ∧
  loutN ∈ UB0 ∧ EndOf DD Θh St4 M3 loutN (cP 1) ∧ root_at (cP 1) [] = Some 1 ∧ root_at (cTree 2 1) [κN1] = Some 1.
Proof.
  destruct (la_root_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps M3_res_lc2 vwf_lc2)
    as (_ & H2 & _).
  split_and!.
  - destruct (lem_future_claim_rooted DD [] bN Θh St4 M3 E3 exla_tstep exla_Droot exla_D0 Q9 [0] exla_Gs exla_Ωi lc3
      (MkLTy Tree lc2) eBz tBx Ωe Ntgt Utgt Ro [] MkBox 1 exla_hyps exfc_lc3_pos)
      as (Ωr & τr & Ωr' & Ω0 & Ω0' & Hc & _ & _ & Hl & HΩ & _ & Br & HBr & Hin & H).
    injection Hc as <- _ _. exists Br, (rq_al Q9 exla_Ωi). split_and!; done.
  - intros Lx c lC τs Ls Ls' Θc Gc Ωc args τC Ωc' -> Hl.
    pose proof (exfc_data_at exla_Droot _ c _ exla_Droot_data Hl ltac:(by eexists _, _, _)) as Hq.
    repeat (apply elem_of_cons in Hq as [->|Hq]); [| | | |by apply not_elem_of_nil in Hq];
      [discriminate Hl|discriminate Hl|simplify_eq Hl; intros; subst; done|discriminate Hl].
  - obs.
  - by_decide.
  - by_decide.
  - reflexivity.
  - exact M3_res_lout.
  - exact (la_dagger_deep (DD := DD) (Θ := Θh) ΣB0 CBr2 (a_restore Qx AA) NA UB0 M3 St4 Lc2 Lo ρB Tree (cTree 1 1) (cTree 2 1) [] κB1 lo0
      exla_swf M3_wf ltac:(obs) tyat_ρB lc2_notNA M3_res_lc2 vwf_lc2 eq_refl ltac:(obs) lo0_NA ltac:(by_decide)
      (λ cE cx HE Hx, eq_ind_r (λ z, proj z [κB1] = Some cx)
        (eq_ind_r (λ z, proj (cBox 0 0 0 0) [κB1] = Some z) eq_refl
          (MRes_functional _ _ _ _ M3_unique Hx M3_res_lout))
        (MRes_functional _ _ _ _ M3_unique HE M3_res_lo0))).
  - exact H2.
  - unfold UB0. set_solver.
  - exists (cP 0), P. split_and!; [exact M3_res_loutN|tyat|exact vwf_loutN].
  - reflexivity.
  - reflexivity.
Qed.

(** ** 2. After at a region root: [t9] (an unwritten descendant) and [t5] (a written nested [Node])

    Both at [D_step = D_root = D₀], [E = □], [Q = ∅], [p = []], [N_tgt = ∅]: the
    [π = ε] route of the theorem, [la_dagger_root]. *)

Notation exla_lR := (MkLoc (MkAtom 450) pR).
Notation exla_lRN := (MkLoc (MkAtom 450) pRN).

Lemma exla_rooted_self M t G Ω e τ Ω' Θ :
  tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → TValid DD [] t → SinglyBoundAgainst e [] (b_atom bN) (b_reg bN) →
  Discharged (ac_N Ω) (ac_N Ω') (ac_U Ω') →
  RootedAt DD [] bN M t t t ∅ [].
Proof.
  intros Hc Hv Hs Hd. split_and!.
  - done.
  - by destruct t.
  - apply restriction_empty; [exact Hv|by eexists].
  - eexists. split; [exact Hc|]. split; [exact Hd|exact Hs].
Qed.

(** *** [t9]: [letloc L2^R = after(Tree@L^R) in let z = Leaf L2^R in L^R] *)

Definition exla_G9 : TyCtx := MkTyCtx ∅ Σ9 ∅.

Lemma exla_static9 a : StaticOcc exla_G9 Ωf a → a ∈ [NAtom Lb; NRegion Rb].
Proof.
  unfold StaticOcc, exla_G9, Ωf. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold Σ9 in Hl. apply elem_of_singleton in Hl as ->.
    cbn in Ha. set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). by rewrite lookup_empty in Hl.
  - destruct H as (R & s & HR & [->|Ho]).
    + apply lookup_singleton_Some in HR as [<- _]. set_solver.
    + apply lookup_singleton_Some in HR as [_ <-]. destruct Ho as (π & L & Hf & ->).
      apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & _). by apply not_elem_of_empty in Hl.
  - apply elem_of_locset_names in H as (l & Hl & Ha). apply elem_of_singleton in Hl as ->. cbn in Ha. set_solver.
Qed.

Lemma exla_grounded9 : Grounded exla_G9 Ωf M9 (fill CHole e9) [].
Proof.
  intros a _ Ho. apply exla_static9 in Ho. rewrite !elem_of_app. left. apply elem_of_menv_names. set_unfold in Ho.
  destruct Ho as [->|[->|[]]]; exists (lr Lb), (cTree 0 0); (split; [reflexivity|cbn; set_solver]).
Qed.

Lemma exla_frame9 R : af_occ (judg_frame exla_G9 Ωf None (Some e9) St9 M9 [] (Some bN)) R → R = Rb.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exla_static9 in Hs. set_unfold in Hs. destruct Hs as [[=]|[[= ->]|[]]]. done.
  - unfold St9 in Hs. cbn in Hs. set_unfold in Hs. destruct Hs as [[= ->]|[]]. done.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (keys9 _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. done.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exla_adq_e9 : ExprAdq DD Θb e9.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Rb → LocAdq DD Θb l).
  { intros l Hl. exists Tree. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold e9, e9l, e9v. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma exla_adequate9 : Adequate DD Θb (judg_frame exla_G9 Ωf None (Some e9) St9 M9 [] (Some bN)).
Proof.
  split_and!.
  - intros R HR. rewrite (exla_frame9 R HR). by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact exla_adq_e9.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exla_G9 in HR. cbn [tc_C] in HR.
    change (cenv_starts ∅) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exla_G9 in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|by rewrite lookup_empty in Hl].
  - intros R HR. rewrite (exla_frame9 R HR). exists Tree. split; [reflexivity|by_decide].
  - intros b [= <-]. by_decide.
Qed.

Theorem exla_hyps9 : PresHyps DD [] bN Θb St9 M9 CHole t9 t9 t9 ∅ [] exla_G9 Ωf e9 tT Ω9' ∅ U9'.
Proof.
  constructor.
  - reflexivity.
  - exact valid_t9.
  - split_and!; [exact wlog9|exact DD_wf|exact storewf9|exact exla_adequate9].
  - split; [set_solver|exact out_root_Ω9'].
  - exact exla_grounded9.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - apply (exla_rooted_self _ t9 exla_G9 Ωf e9 tT Ω9' Θb eq_refl valid_t9); [sb_ok|]. split; [set_solver|exact out_root_Ω9'].
  - exact valid_t9.
  - eexists _, _, _, _. split; [reflexivity|]. exact (AOfSort_const Θb Rb Tree Lb eq_refl).
  - exact cc_t9.
  - exact M9_wf.
Qed.

Definition exla_M9' : MEnv := <[exla_lR := cTree 1 0]> M9.
Definition exla_r9' : Expr := atom_rename L2 exla_LF e9l.

Lemma exla_LF_M9 : NAtom exla_LF ∉ menv_names M9.
Proof. intros (l & c & Hl & Hn)%elem_of_menv_names. unfold M9 in Hl. map_cases Hl; revert Hn; by_decide. Qed.

Lemma exla_fresh9 : FreshForTransition Θb St9 M9 CHole e9 [] (NAtom exla_LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|exact (exla_LF_M9 H)|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exla_step9 : BasicStep DD [] Θb St9 M9 CHole e9 Θb St9 exla_M9' exla_r9'.
Proof. unfold e9, exla_M9', exla_r9'. eapply D_After; [exact M9_res_Lb|exact vwf9_Lb|exact exla_fresh9]. Qed.

Lemma exla_tgt_empty (a : Atom) x : x ∈ (∅ : LocSet) → loc_atom x ≠ a.
Proof. intros Hx. by apply not_elem_of_empty in Hx. Qed.

Definition exla_Adesc9 : AEnv := <[Rb := Started (fam_desc DD Tree [] exla_LF (fam_const DD Tree Lb))]> (Ac Lb).

Lemma exla_desc9 : a_desc DD Θb (Ac Lb) Rb [] exla_LF = Some exla_Adesc9.
Proof. apply a_desc_Some. eexists _, _. split_and!; [reflexivity|constructor|apply lookup_singleton|reflexivity]. Qed.

(** Items 1 and 4 (a written position and an unwritten descendant). *)
Theorem exla_root_main :
  BasicStep DD [] Θb St9 M9 CHole e9 Θb St9 exla_M9' exla_r9' ∧
  (* item 1 *)
  loc_pos (lr L2) = pR ∧ pos_path pR = [] ∧
  (* item 4: [R.ε] written, [R.(Node,1)] unwritten; both resolutions of the new key *)
  max_idx St9 pR = 0%Z ∧ max_idx St9 pRN = (-1)%Z ∧ written_at St9 pRN = ∅ ∧
  root_at (cTree 1 0) [] = Some 1 ∧ root_at (cTree 1 0) [κN1] = Some 0 ∧
  (∀ q c0, MRes DD Θb exla_M9' (MkLoc exla_LF q) c0 ↔ (q = pR ∧ c0 = cTree 1 0) ∨ (q = pRN ∧ c0 = cP 0)) ∧
  (∀ l c0, loc_atom l ≠ exla_LF → MRes DD Θb exla_M9' l c0 ↔ MRes DD Θb M9 l c0) ∧
  ∃ N'' A'' A''' D'',
    MRes DD Θb M9 (lr Lb) (cTree 0 0) ∧ VWF DD St9 pR (cTree 0 0) Tree (cTree 1 0) ∧
    EndOf DD Θb St9 M9 (lr Lb) (cTree 1 0) ∧ Front DD Θb St9 M9 ∅ (lr Lb) (cTree 1 0) ∧
    AfterStepOf M9 exla_M9' e9 exla_r9' (la_sd L2 exla_LF Lb pR Tree) ∧
    exla_r9' = am_expr (repl L2 exla_LF) e9l ∧
    (Z.of_nat (cur_idx (cTree 1 0)) > max_idx St9 pR)%Z ∧
    (∀ x, x ∈ N'' ↔ x = exla_lR ∨ x = exla_lRN) ∧
    (* the override at [Desc(R, ε)] is the whole region *)
    AEnvEq exla_Adesc9 A'' ∧
    ObsAt DD Θb A'' pR (OLoc exla_lR) ∧ ObsAt DD Θb (Ac Lb) pR (OLoc (lr Lb)) ∧
    ObsAt DD Θb A'' pRN (OLoc exla_lRN) ∧ ObsAt DD Θb (Ac Lb) pRN (OLoc lf) ∧
    A''' = am_aenv (repl L2 exla_LF) (ac_A Ω9') ∧
    ReductPackageAt DD [] bN t9 (MkEJ Θb exla_G9 Ωf e9 tT Ω9') ∅ U9' St9 M9 Θb St9 exla_M9' exla_r9' CHole CHole
      (la_sd L2 exla_LF Lb pR Tree) Σ9 (<[exla_lR := LAfter (MkLTy Tree (lr Lb))]> ∅) A'' N'' U9 A''' ∅ D''.
Proof.
  destruct (lem_preservation_la _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps9 exla_step9
    (exla_tgt_empty _) (λ _ _ _ _, exla_tgt_empty _))
    as (Lf & c & c' & N'' & A'' & A''' & D'' & _ & Hc & _ & Hend & Hfront & _ & _ & HM & _ & Hren & Hsd & HN'' & HA'' & HA''' &
        Hdag & _ & _ & _ & Hpkg).
  assert (c = cTree 0 0) as -> by exact (MRes_functional _ _ _ _ M9_unique Hc M9_res_Lb).
  unfold exla_M9' in HM. destruct (pick_unique M9 pR Lf exla_LF _ _ eq_refl HM) as [-> ->].
  assert (HA : AEnvEq exla_Adesc9 A'').
  { assert (H : opt_rel AEnvEq (Some exla_Adesc9) (Some A'')) by (rewrite <-exla_desc9; exact HA''). exact H. }
  assert (Hob : ∀ q o, ObsAt DD Θb exla_Adesc9 q o → ObsAt DD Θb A'' q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [exact HA|exact Ho]. }
  split_and!.
  - exact exla_step9.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply set_eq. intros i. rewrite written_at_spec. split; [|set_solver]. intros Hi. exfalso. revert Hi. by_decide.
  - reflexivity.
  - reflexivity.
  - intros q c0. unfold exla_M9'. rewrite (after_mres_new M9 exla_LF pR Tree (cTree 1 0) q c0 exla_LF_M9 tyat_pR). split.
    + intros (πc & -> & Hp & Hpr). apply paths_Tree in Hp as [-> | ->]; cbn in Hpr; injection Hpr as <-;
        [left|right]; split; reflexivity.
    + intros [[-> ->]|[-> ->]]; [exists []|exists [κN1]]; split_and!; try reflexivity; [constructor|apply PathOf_Tree_N1].
  - intros l c0 Hl. exact (after_mres_old M9 exla_LF pR (cTree 1 0) l c0 Hl).
  - exists N'', A'', A''', D''. split_and!.
    + exact M9_res_Lb.
    + exact vwf9_Lb.
    + exact Hend.
    + exact Hfront.
    + exact Hsd.
    + exact Hren.
    + exact Hdag.
    + intros x. rewrite HN''. unfold AfterN. change (ac_N Ωf) with (∅ : LocSet). split.
      * intros [Hx|(q & Hq%DescAt_root_Tree & ->)]; [by apply not_elem_of_empty in Hx|].
        destruct Hq as [-> | ->]; [by left|by right].
      * intros [-> | ->]; right; [exists []|exists [κN1]]; (split; [apply DescAt_root_Tree; tauto|reflexivity]).
    + exact HA.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + exact HA'''.
    + exact Hpkg.
Qed.

(** *** [t5]: [letloc L3^R = after(Tree@L2^R) in …], [L2^R] a written nested [Node], [Γ ≠ ∅], [N ≠ ∅] *)

Notation exla_Ct5 := Examples.Typing.C2.

Definition exla_G5 : TyCtx := MkTyCtx Γ4 Σ4 exla_Ct5.

Lemma exla_static5 a : StaticOcc exla_G5 Ω4 a → a ∈ [NAtom Lb; NRegion Rb; NAtom L1; NAtom L2; NVar vp; NVar vy].
Proof.
  unfold StaticOcc, exla_G5, Ω4. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & [->|Ha]); unfold Γ4, Γ1 in Hx; map_cases Hx; try (cbn in Ha); set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold Σ4, Σ1 in Hl. set_unfold in Hl.
    destruct Hl as [[[]| ->]| ->]; cbn in Ha; set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold Examples.Typing.C2, Examples.Typing.C1, Examples.Typing.C0 in Hl. map_cases Hl; cbn in Ha; set_solver.
  - destruct H as (R & s & HR & [->|Ho]).
    + apply lookup_singleton_Some in HR as [<- _]. set_solver.
    + apply lookup_singleton_Some in HR as [_ <-]. destruct Ho as (π & L & Hf & ->).
      apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold N4 in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold U4 in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_solver.
Qed.

Lemma exla_grounded5 : Grounded exla_G5 Ω4 M2 (fill CHole e5) [].
Proof.
  intros a Hs Ho. apply exla_static5 in Ho. rewrite !elem_of_app. left. apply elem_of_menv_names. set_unfold in Ho.
  destruct Ho as [->|[->|[->|[->|[->|[->|[]]]]]]];
    [exists (lr Lb), (cTree 0 0)|exists (lr Lb), (cTree 0 0)|exists (lr L1), (cTree 0 1)|exists (lr L2), (cTree 1 1)|done|done];
    (split; [reflexivity|cbn; set_solver]).
Qed.

Lemma exla_frame5 R : af_occ (judg_frame exla_G5 Ω4 None (Some e5) St2 M2 [] (Some bN)) R → R = Rb.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exla_static5 in Hs. set_unfold in Hs. destruct Hs as [[=]|[[= ->]|[[=]|[[=]|[[=]|[[=]|[]]]]]]]. done.
  - unfold St2 in Hs. cbn in Hs. set_unfold in Hs. repeat destruct Hs as [[= ->]|Hs]; first [done|contradiction].
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (keys2 _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. done.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exla_adq_e5 : ExprAdq DD Θb e5.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Rb → LocAdq DD Θb l).
  { intros l Hl. exists Tree. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold e5, e6, e7. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma exla_adequate5 : Adequate DD Θb (judg_frame exla_G5 Ω4 None (Some e5) St2 M2 [] (Some bN)).
Proof.
  split_and!.
  - intros R HR. rewrite (exla_frame5 R HR). by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact exla_adq_e5.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exla_G5 in HR. cbn [tc_C] in HR.
    change (cenv_starts exla_Ct5) with [(Rb, Tree)] in HR. apply elem_of_list_singleton in HR. by injection HR as -> ->.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exla_G5 in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]].
    + unfold Γ4, Γ1 in Hx. map_cases Hx; exists Tree; split_and!; first [reflexivity|by_decide].
    + unfold Examples.Typing.C2, Examples.Typing.C1, Examples.Typing.C0 in Hl. map_cases Hl; cbn in Ht; try by apply elem_of_nil in Ht.
      apply elem_of_list_singleton in Ht as ->. exists Tree. split_and!; first [reflexivity|by_decide].
  - intros R HR. rewrite (exla_frame5 R HR). exists Tree. split; [reflexivity|by_decide].
  - intros b [= <-]. by_decide.
Qed.

Lemma exla_out_f : ∀ l, l ∈ ac_U Ωf → pos_path (loc_pos l) = [].
Proof. intros l Hl. cbn in Hl. by apply elem_of_singleton in Hl as ->. Qed.

Theorem exla_hyps5 : PresHyps DD [] bN Θb St2 M2 CHole t5 t5 t5 ∅ [] exla_G5 Ω4 e5 tT Ωf ∅ (ac_U Ωf).
Proof.
  constructor.
  - reflexivity.
  - exact valid_t5.
  - split_and!; [exact wlog2|exact DD_wf|exact storewf2|exact exla_adequate5].
  - split; [set_solver|exact exla_out_f].
  - exact exla_grounded5.
  - intros z s Hz. unfold exla_G5, Γ4, Γ1, Σ4, Σ1 in *. cbn [tc_G tc_S] in *. map_cases Hz; cbn; set_solver.
  - sb_ok.
  - apply (exla_rooted_self _ t5 exla_G5 Ω4 e5 tT Ωf Θb eq_refl valid_t5); [sb_ok|]. split; [cbn; set_solver|exact exla_out_f].
  - exact valid_t5.
  - eexists _, _, _, _. split; [reflexivity|]. exact (AOfSort_const Θb Rb Tree L2 eq_refl).
  - exact cc_t5.
  - exact M2_wf.
Qed.

Definition exla_M5' : MEnv := <[exla_lR := cTree 4 2]> M2.
Definition exla_r5' : Expr := atom_rename L3 exla_LF e6.

Lemma exla_LF_M2 : NAtom exla_LF ∉ menv_names M2.
Proof. intros (l & c & Hl & Hn)%elem_of_menv_names. unfold M2 in Hl. map_cases Hl; revert Hn; by_decide. Qed.

Lemma exla_fresh5 : FreshForTransition Θb St2 M2 CHole e5 [] (NAtom exla_LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|exact (exla_LF_M2 H)|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exla_step5 : BasicStep DD [] Θb St2 M2 CHole e5 Θb St2 exla_M5' exla_r5'.
Proof. unfold e5, exla_M5', exla_r5'. eapply D_After; [exact M2_res_L2|exact vwf2_L2|exact exla_fresh5]. Qed.

Definition exla_Adesc5 : AEnv := <[Rb := Started (fam_desc DD Tree [] exla_LF (fam_const DD Tree L2))]> (Ac L2).

Lemma exla_desc5 : a_desc DD Θb (Ac L2) Rb [] exla_LF = Some exla_Adesc5.
Proof. apply a_desc_Some. eexists _, _. split_and!; [reflexivity|constructor|apply lookup_singleton|reflexivity]. Qed.

(** Items 1 and 4 (a written strict descendant, at a region root); nonempty [Γ] and [N]. *)
Theorem exla_root_nested :
  BasicStep DD [] Θb St2 M2 CHole e5 Θb St2 exla_M5' exla_r5' ∧ Γ4 ≠ ∅ ∧ pos_path pR = [] ∧
  max_idx St2 pR = 3%Z ∧ max_idx St2 pRN = 1%Z ∧ root_at (cTree 4 2) [] = Some 4 ∧ root_at (cTree 4 2) [κN1] = Some 2 ∧
  (∀ q c0, MRes DD Θb exla_M5' (MkLoc exla_LF q) c0 ↔ (q = pR ∧ c0 = cTree 4 2) ∨ (q = pRN ∧ c0 = cP 2)) ∧
  MRes DD Θb exla_M5' (lr L2) (cTree 1 1) ∧
  ∃ N'' A'' A''' D'',
    MRes DD Θb M2 (lr L2) (cTree 1 1) ∧ VWF DD St2 pR (cTree 1 1) Tree (cTree 4 2) ∧
    EndOf DD Θb St2 M2 (lr L2) (cTree 4 2) ∧ Front DD Θb St2 M2 N4 (lr L2) (cTree 4 2) ∧
    AfterStepOf M2 exla_M5' e5 exla_r5' (la_sd L3 exla_LF L2 pR Tree) ∧
    (Z.of_nat (cur_idx (cTree 4 2)) > max_idx St2 pR)%Z ∧
    (∀ x, x ∈ N'' ↔ x ∈ N4 ∨ x = exla_lR ∨ x = exla_lRN) ∧ lr Lb ∈ N'' ∧ lr L1 ∈ N'' ∧
    AEnvEq exla_Adesc5 A'' ∧
    ObsAt DD Θb A'' pR (OLoc exla_lR) ∧ ObsAt DD Θb (Ac L2) pR (OLoc (lr L2)) ∧
    ObsAt DD Θb A'' pRN (OLoc exla_lRN) ∧ ObsAt DD Θb (Ac L2) pRN (OLoc L2N) ∧
    ReductPackageAt DD [] bN t5 (MkEJ Θb exla_G5 Ω4 e5 tT Ωf) ∅ (ac_U Ωf) St2 M2 Θb St2 exla_M5' exla_r5' CHole CHole
      (la_sd L3 exla_LF L2 pR Tree) Σ4 (<[exla_lR := LAfter (MkLTy Tree (lr L2))]> exla_Ct5) A'' N'' U4 A''' ∅ D''.
Proof.
  destruct (lem_preservation_la _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps5 exla_step5
    (exla_tgt_empty _) (λ _ _ _ _, exla_tgt_empty _))
    as (Lf & c & c' & N'' & A'' & A''' & D'' & _ & Hc & _ & Hend & Hfront & _ & _ & HM & _ & _ & Hsd & HN'' & HA'' & HA''' &
        Hdag & _ & _ & _ & Hpkg).
  assert (c = cTree 1 1) as -> by exact (MRes_functional _ _ _ _ M2_unique Hc M2_res_L2).
  unfold exla_M5' in HM. destruct (pick_unique M2 pR Lf exla_LF _ _ eq_refl HM) as [-> ->].
  assert (HA : AEnvEq exla_Adesc5 A'').
  { assert (H : opt_rel AEnvEq (Some exla_Adesc5) (Some A'')) by (rewrite <-exla_desc5; exact HA''). exact H. }
  assert (Hob : ∀ q o, ObsAt DD Θb exla_Adesc5 q o → ObsAt DD Θb A'' q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [exact HA|exact Ho]. }
  assert (HN : ∀ x, x ∈ N'' ↔ x ∈ N4 ∨ x = exla_lR ∨ x = exla_lRN).
  { intros x. rewrite HN''. unfold AfterN. change (ac_N Ω4) with N4. split.
    - intros [Hx|(q & Hq%DescAt_root_Tree & ->)]; [by left|].
      destruct Hq as [-> | ->]; [by right; left|by right; right].
    - intros [Hx|[-> | ->]]; [by left|right; exists []|right; exists [κN1]]; (split; [apply DescAt_root_Tree; tauto|reflexivity]). }
  split_and!.
  - exact exla_step5.
  - intros H. assert (Hl : Γ4 !! vy = None) by (rewrite H; apply lookup_empty). discriminate Hl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros q c0. unfold exla_M5'. rewrite (after_mres_new M2 exla_LF pR Tree (cTree 4 2) q c0 exla_LF_M2 tyat_pR). split.
    + intros (πc & -> & Hp & Hpr). apply paths_Tree in Hp as [-> | ->]; cbn in Hpr; injection Hpr as <-;
        [left|right]; split; reflexivity.
    + intros [[-> ->]|[-> ->]]; [exists []|exists [κN1]]; split_and!; try reflexivity; [constructor|apply PathOf_Tree_N1].
  - apply (after_mres_old M2 exla_LF pR (cTree 4 2) (lr L2) (cTree 1 1)); [done|exact M2_res_L2].
  - exists N'', A'', A''', D''. split_and!.
    + exact M2_res_L2.
    + exact vwf2_L2.
    + exact Hend.
    + exact Hfront.
    + exact Hsd.
    + exact Hdag.
    + exact HN.
    + apply HN. left. unfold N4. set_solver.
    + apply HN. left. unfold N4. set_solver.
    + exact HA.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + obs.
    + exact Hpkg.
Qed.

(** ** 3. A deeper position, [π = π₀ ++ [κ]], [π₀ ≠ []]: a fresh declaration list

    At Foundations' [DD] the only position at depth two is
    [(MkBox,1).(Node,1)], of type [P]. An After there cannot stand in a rooted
    derivation: its [L_f] is bound, so outside the output [N], and it must be
    consumed; [P] has no self-recursive field, so [L_f] can only be the
    destination of [MkP] (or a call), which leaves it in [U] at a nonempty
    path, and nothing removes it ([Node] removes only [L^{ρ.(Node,1)}] for its
    own destination atom [L], and [L_f^{ρ}] is not in [N]), against the
    root's discharge. So the depth-two position must have a self-recursive
    type: [data S = Nil | Cons S S], [data M = MkM S], [data O = MkO M]. *)

Local Notation tS3 := (MkTy 30).
Local Notation tM3 := (MkTy 31).
Local Notation tO3 := (MkTy 32).
Local Notation cNil3 := (MkCon 30).
Local Notation cCons3 := (MkCon 31).
Local Notation cMkM3 := (MkCon 32).
Local Notation cMkO3 := (MkCon 33).
Local Notation κa3 := (MkKey (MkCon 33) 1).
Local Notation κb3 := (MkKey (MkCon 32) 1).
Local Notation R3 := (MkRegion 70).
Local Notation Lz3 := (MkAtom 70).
Local Notation L13 := (MkAtom 71).
Local Notation L23 := (MkAtom 72).
Local Notation Lm3 := (MkAtom 73).
Local Notation Ln3 := (MkAtom 74).
Local Notation vb3 := (MkVar 70).
Local Notation vc3 := (MkVar 71).
Local Notation vd3 := (MkVar 72).
Local Notation p03 := (MkPos (MkRegion 70) []).
Local Notation pa3 := (MkPos (MkRegion 70) [MkKey (MkCon 33) 1]).
Local Notation pb3 := (MkPos (MkRegion 70) [MkKey (MkCon 33) 1; MkKey (MkCon 32) 1]).
Local Notation z03 := (MkLoc (MkAtom 70) (MkPos (MkRegion 70) [])).
Local Notation za3 := (MkLoc (MkAtom 70) (MkPos (MkRegion 70) [MkKey (MkCon 33) 1])).
Local Notation zb3 := (MkLoc (MkAtom 70) (MkPos (MkRegion 70) [MkKey (MkCon 33) 1; MkKey (MkCon 32) 1])).
Local Notation l1b3 := (MkLoc (MkAtom 71) (MkPos (MkRegion 70) [MkKey (MkCon 33) 1; MkKey (MkCon 32) 1])).
Local Notation l2b3 := (MkLoc (MkAtom 72) (MkPos (MkRegion 70) [MkKey (MkCon 33) 1; MkKey (MkCon 32) 1])).
Local Notation lma3 := (MkLoc (MkAtom 73) (MkPos (MkRegion 70) [MkKey (MkCon 33) 1])).
Local Notation ln03 := (MkLoc (MkAtom 74) (MkPos (MkRegion 70) [])).

Definition exla_DD3 : Decls := [
  MkDataDecl tS3 [(cNil3, []); (cCons3, [tS3; tS3])];
  MkDataDecl tM3 [(cMkM3, [tS3])];
  MkDataDecl tO3 [(cMkO3, [tM3])]
].

Ltac exla_ctors_inv H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [exla_DD3] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Definition exla_rank (τ : Ty) : nat := match ty_id τ with 32 => 2 | 31 => 1 | _ => 0 end.

Lemma exla_DD3_Packs τ τ' : Packs exla_DD3 τ τ' → exla_rank τ' < exla_rank τ.
Proof.
  intros (K & τs & Hc & Hin & Hne). exla_ctors_inv Hc; list_mem Hin; simplify_eq/=;
    unfold exla_rank; cbn; lia || by destruct Hne.
Qed.

Theorem exla_DD3_wf : WfDecl exla_DD3.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [exla_DD3] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [exla_DD3] in Hd. list_mem Hd; simplify_eq/=;
      list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 0.
    + ordered 1.
    + ordered 1.
  - apply (Packs_acyclic_of_rank exla_rank), exla_DD3_Packs.
  - intros d Hd. cbv delta [exla_DD3] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma exla_paths_S π : PathOf exla_DD3 tS3 π ↔ π = [].
Proof. rewrite <-(paths_of_spec _ _ exla_DD3_wf). change (paths_of exla_DD3 tS3) with [@nil Key]. set_solver. Qed.

Lemma exla_paths_M π : PathOf exla_DD3 tM3 π ↔ π = [] ∨ π = [κb3].
Proof. rewrite <-(paths_of_spec _ _ exla_DD3_wf). change (paths_of exla_DD3 tM3) with [[]; [κb3]]. set_solver. Qed.

Lemma exla_paths_O π : PathOf exla_DD3 tO3 π ↔ π = [] ∨ π = [κa3] ∨ π = [κa3; κb3].
Proof. rewrite <-(paths_of_spec _ _ exla_DD3_wf). change (paths_of exla_DD3 tO3) with [[]; [κa3]; [κa3; κb3]]. set_solver. Qed.

Definition exla_Θ3 : Theta := {[R3 := tO3]}.

Lemma exla_tyat_pb : TyAt exla_DD3 exla_Θ3 pb3 tS3.
Proof. tyat. Qed.
Lemma exla_tyat_pa : TyAt exla_DD3 exla_Θ3 pa3 tM3.
Proof. tyat. Qed.
Lemma exla_tyat_p0 : TyAt exla_DD3 exla_Θ3 p03 tO3.
Proof. tyat. Qed.

Lemma exla_desc_b π : Desc exla_DD3 tO3 [κa3; κb3] π ↔ π = [κa3; κb3].
Proof.
  split.
  - intros (τ & πc & Ht & Hp & ->). assert (τ = tS3) as ->.
    { apply (TypeAt_functional _ _ _ _ Ht). apply type_at_exact_spec. reflexivity. }
    apply exla_paths_S in Hp as ->. reflexivity.
  - intros ->. exists tS3, []. split_and!; [apply type_at_exact_spec; reflexivity|constructor|reflexivity].
Qed.

Lemma exla_desc_a π : Desc exla_DD3 tO3 [κa3] π ↔ π = [κa3] ∨ π = [κa3; κb3].
Proof.
  split.
  - intros (τ & πc & Ht & Hp & ->). assert (τ = tM3) as ->.
    { apply (TypeAt_functional _ _ _ _ Ht). apply type_at_exact_spec. reflexivity. }
    apply exla_paths_M in Hp as [-> | ->]; [left|right]; reflexivity.
  - intros [-> | ->]; exists tM3; [exists []|exists [κb3]];
      (split_and!; [apply type_at_exact_spec; reflexivity|apply exla_paths_M; tauto|reflexivity]).
Qed.

Lemma exla_DescAt_pb q : DescAt exla_DD3 exla_Θ3 pb3 q ↔ q = [κa3; κb3].
Proof.
  unfold DescAt. simpl. split.
  - intros (τR & [= <-] & Hd). by apply exla_desc_b.
  - intros Hq. exists tO3. split; [done|]. by apply exla_desc_b.
Qed.

Lemma exla_PathsAt_pb πc : PathsAt exla_DD3 exla_Θ3 pb3 πc ↔ πc = [].
Proof.
  unfold PathsAt. split.
  - intros (τ & Hτ & Hp). assert (τ = tS3) as -> by (eapply TyAt_functional; [exact Hτ|exact exla_tyat_pb]).
    by apply exla_paths_S.
  - intros ->. exists tS3. split; [exact exla_tyat_pb|constructor].
Qed.

Lemma exla_tof_M : TypeOfField exla_DD3 cMkM3 1 tS3.
Proof. apply (TypeOfField_of_InCtors tM3 _ [tS3]); [apply wf_names_unique, exla_DD3_wf| |lia|done]. by_decide. Qed.

Lemma exla_tof_O : TypeOfField exla_DD3 cMkO3 1 tM3.
Proof. apply (TypeOfField_of_InCtors tO3 _ [tM3]); [apply wf_names_unique, exla_DD3_wf| |lia|done]. by_decide. Qed.

Lemma exla_desc_singleton (Θ : Theta) R τR π L f g : Θ !! R = Some τR → PathOf exla_DD3 τR π →
  FamEq (fam_desc exla_DD3 τR π L f) g →
  opt_rel AEnvEq (a_desc exla_DD3 Θ {[R := Started f]} R π L) (Some {[R := Started g]}).
Proof.
  intros HΘ Hp Hfg.
  assert (a_desc exla_DD3 Θ {[R := Started f]} R π L =
    Some (<[R := Started (fam_desc exla_DD3 τR π L f)]> {[R := Started f]}))
    as -> by (apply a_desc_Some; exists τR, f; split_and!; [done|done|apply lookup_singleton|done]).
  simpl. rewrite insert_singleton. intros R'.
  destruct (decide (R' = R)) as [->|Hne]; [rewrite !lookup_singleton; exact Hfg|by rewrite !lookup_singleton_ne].
Qed.

Lemma exla_PathOf_b : PathOf exla_DD3 tO3 [κa3; κb3].
Proof. apply exla_paths_O. tauto. Qed.
Lemma exla_PathOf_a : PathOf exla_DD3 tO3 [κa3].
Proof. apply exla_paths_O. tauto. Qed.

Lemma exla_famdesc_b L f g :
  (∀ π, π ≠ [κa3; κb3] → f π = g π) → g [κa3; κb3] = Some L → FamEq (fam_desc exla_DD3 tO3 [κa3; κb3] L f) g.
Proof.
  intros H1 H2 π. unfold fam_desc. case_decide as Hd; [by apply exla_desc_b in Hd as ->|].
  apply H1. intros ->. apply Hd, exla_desc_b. done.
Qed.

Lemma exla_point_ne f π π' L : π' ≠ π → fam_point f π L π' = f π'.
Proof. intros Hne. unfold fam_point. by rewrite decide_False. Qed.

Lemma exla_point_eq f π L : fam_point f π L π = Some L.
Proof. unfold fam_point. by rewrite decide_True. Qed.

Lemma exla_const_b L : fam_const exla_DD3 tO3 L [κa3; κb3] = Some L.
Proof. unfold fam_const. rewrite decide_True; [done|exact exla_PathOf_b]. Qed.
Lemma exla_const_a L : fam_const exla_DD3 tO3 L [κa3] = Some L.
Proof. unfold fam_const. rewrite decide_True; [done|exact exla_PathOf_a]. Qed.

(** *** The contexts, the term and the derivation *)

Local Notation exla_Ac := ({[R3 := Started (fam_const exla_DD3 tO3 Lz3)]} : AEnv).

Definition exla_f0 : Family := fam_point (fam_const exla_DD3 tO3 Lz3) [κa3; κb3] L13.
Definition exla_f1 : Family := fam_point (fam_const exla_DD3 tO3 Lz3) [κa3; κb3] L23.
Definition exla_A0 : AEnv := {[R3 := Started exla_f0]}.
Definition exla_A1 : AEnv := {[R3 := Started exla_f1]}.
Definition exla_A4 : AEnv := {[R3 := Started (fam_point (fam_const exla_DD3 tO3 Lz3) [κa3] Lm3)]}.
Definition exla_A6 : AEnv := {[R3 := Started (fam_point (fam_const exla_DD3 tO3 Lz3) [] Ln3)]}.

Definition exla_C0 : CEnv := {[l1b3 := LAdvTags zb3 cCons3]}.
Definition exla_C1 : CEnv := <[l2b3 := LAfter (MkLTy tS3 l1b3)]> exla_C0.
Definition exla_C3 : CEnv := <[lma3 := LAdvField za3 cMkM3 1 (MkLTy tS3 zb3)]> exla_C1.
Definition exla_C5 : CEnv := <[ln03 := LAdvField z03 cMkO3 1 (MkLTy tM3 za3)]> exla_C3.

Definition exla_Γ1 : TEnv := <[vb3 := MkLTy tS3 l2b3]> ∅.
Definition exla_Γ2 : TEnv := <[vc3 := MkLTy tS3 zb3]> exla_Γ1.
Definition exla_Γ3 : TEnv := <[vd3 := MkLTy tM3 za3]> exla_Γ2.
Definition exla_Σ0 : LocSet := {[l1b3]}.
Definition exla_Σ1 : LocSet := exla_Σ0 ∪ {[l2b3]}.
Definition exla_Σ2 : LocSet := exla_Σ1 ∪ {[zb3]}.
Definition exla_Σ3 : LocSet := exla_Σ2 ∪ {[za3]}.

Definition exla_N0 : LocSet := {[z03; za3; zb3]}.
Definition exla_N1 : LocSet := {[z03; za3; zb3; l2b3]}.
Definition exla_N3 : LocSet := {[z03; za3]}.
Definition exla_N4 : LocSet := exla_N3 ∪ {[lma3]}.
Definition exla_N5 : LocSet := {[z03]}.
Definition exla_N6 : LocSet := exla_N5 ∪ {[ln03]}.
Definition exla_U0 : LocSet := {[l1b3]}.
Definition exla_U1 : LocSet := {[l1b3; l2b3]}.
Definition exla_U3 : LocSet := {[zb3]}.
Definition exla_U5 : LocSet := {[za3]}.
Definition exla_Uf : LocSet := {[z03]}.

Definition exla_Ω0 : AlCtx := MkAlCtx exla_A0 exla_N0 exla_U0.
Definition exla_Ω1 : AlCtx := MkAlCtx exla_A1 exla_N1 exla_U0.
Definition exla_Ω2 : AlCtx := MkAlCtx exla_A1 exla_N0 exla_U1.
Definition exla_Ω3 : AlCtx := MkAlCtx exla_Ac exla_N3 exla_U3.
Definition exla_Ω4 : AlCtx := MkAlCtx exla_A4 exla_N4 exla_U3.
Definition exla_Ω5 : AlCtx := MkAlCtx exla_Ac exla_N5 exla_U5.
Definition exla_Ω6 : AlCtx := MkAlCtx exla_A6 exla_N6 exla_U5.
Definition exla_Ωf : AlCtx := MkAlCtx exla_Ac ∅ exla_Uf.
Definition exla_tz : LTy := MkLTy tO3 z03.

Definition exla_e9 : Expr := EData cMkO3 z03 [VVar vd3].
Definition exla_e8 : Expr := ELetLoc ln03 (LAdvField z03 cMkO3 1 (MkLTy tM3 za3)) exla_e9.
Definition exla_e7 : Expr := ELet vd3 (MkLTy tM3 za3) (EData cMkM3 za3 [VVar vc3]) exla_e8.
Definition exla_e6 : Expr := ELetLoc lma3 (LAdvField za3 cMkM3 1 (MkLTy tS3 zb3)) exla_e7.
Definition exla_e5 : Expr := ELet vc3 (MkLTy tS3 zb3) (EData cCons3 zb3 [VLoc l1b3; VVar vb3]) exla_e6.
Definition exla_e4 : Expr := ELet vb3 (MkLTy tS3 l2b3) (EData cNil3 l2b3 []) exla_e5.
Definition exla_e3 : Expr := ELetLoc l2b3 (LAfter (MkLTy tS3 l1b3)) exla_e4.

Definition exla_G3 : TyCtx := MkTyCtx ∅ exla_Σ0 exla_C0.

Definition exla_d9 : rtree TLabel :=
  RNode (MkTLabel (RData [tM3] [Ln3] [])
    (JExp (MkEJ exla_Θ3 (MkTyCtx exla_Γ3 exla_Σ3 exla_C5) exla_Ω6 exla_e9 exla_tz exla_Ωf)))
    [leaf RVar (MkEJ exla_Θ3 (MkTyCtx exla_Γ3 exla_Σ3 exla_C5) exla_Ω6 (EVal (VVar vd3)) (MkLTy tM3 za3) exla_Ω6)].
Definition exla_d8 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ exla_Θ3 (MkTyCtx exla_Γ3 exla_Σ3 exla_C3) exla_Ω5 exla_e8 exla_tz exla_Ωf))) [exla_d9].
Definition exla_d7k : rtree TLabel :=
  RNode (MkTLabel (RData [tS3] [Lm3] [])
    (JExp (MkEJ exla_Θ3 (MkTyCtx exla_Γ2 exla_Σ2 exla_C3) exla_Ω4 (EData cMkM3 za3 [VVar vc3]) (MkLTy tM3 za3) exla_Ω5)))
    [leaf RVar (MkEJ exla_Θ3 (MkTyCtx exla_Γ2 exla_Σ2 exla_C3) exla_Ω4 (EVal (VVar vc3)) (MkLTy tS3 zb3) exla_Ω4)].
Definition exla_d7 : rtree TLabel :=
  RNode (MkTLabel (RLet exla_Ω5) (JExp (MkEJ exla_Θ3 (MkTyCtx exla_Γ2 exla_Σ2 exla_C3) exla_Ω4 exla_e7 exla_tz exla_Ωf)))
    [exla_d7k; exla_d8].
Definition exla_d6 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ exla_Θ3 (MkTyCtx exla_Γ2 exla_Σ2 exla_C1) exla_Ω3 exla_e6 exla_tz exla_Ωf))) [exla_d7].
Definition exla_d5c : rtree TLabel :=
  RNode (MkTLabel (RData [tS3; tS3] [] [L13; L23])
    (JExp (MkEJ exla_Θ3 (MkTyCtx exla_Γ1 exla_Σ1 exla_C1) exla_Ω2 (EData cCons3 zb3 [VLoc l1b3; VVar vb3]) (MkLTy tS3 zb3) exla_Ω3)))
    [leaf RConcLoc (MkEJ exla_Θ3 (MkTyCtx exla_Γ1 exla_Σ1 exla_C1) exla_Ω2 (EVal (VLoc l1b3)) (MkLTy tS3 l1b3) exla_Ω2);
     leaf RVar (MkEJ exla_Θ3 (MkTyCtx exla_Γ1 exla_Σ1 exla_C1) exla_Ω2 (EVal (VVar vb3)) (MkLTy tS3 l2b3) exla_Ω2)].
Definition exla_d5 : rtree TLabel :=
  RNode (MkTLabel (RLet exla_Ω3) (JExp (MkEJ exla_Θ3 (MkTyCtx exla_Γ1 exla_Σ1 exla_C1) exla_Ω2 exla_e5 exla_tz exla_Ωf)))
    [exla_d5c; exla_d6].
Definition exla_d4n : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exla_Θ3 (MkTyCtx ∅ exla_Σ0 exla_C1) exla_Ω1 (EData cNil3 l2b3 []) (MkLTy tS3 l2b3) exla_Ω2).
Definition exla_d4 : rtree TLabel :=
  RNode (MkTLabel (RLet exla_Ω2) (JExp (MkEJ exla_Θ3 (MkTyCtx ∅ exla_Σ0 exla_C1) exla_Ω1 exla_e4 exla_tz exla_Ωf)))
    [exla_d4n; exla_d5].
Definition exla_d3 : rtree TLabel :=
  RNode (MkTLabel RAfter (JExp (MkEJ exla_Θ3 exla_G3 exla_Ω0 exla_e3 exla_tz exla_Ωf))) [exla_d4].

Ltac exla_unf := unfold exla_Ω0, exla_Ω1, exla_Ω2, exla_Ω3, exla_Ω4, exla_Ω5, exla_Ω6, exla_Ωf, exla_G3,
  exla_Γ3, exla_Γ2, exla_Γ1, exla_Σ3, exla_Σ2, exla_Σ1, exla_Σ0, exla_C5, exla_C3, exla_C1, exla_C0,
  exla_N0, exla_N1, exla_N3, exla_N4, exla_N5, exla_N6, exla_U0, exla_U1, exla_U3, exla_U5, exla_Uf in *.
Ltac exla_fset := apply Fresh_locset_iff; intros ?x ?Hx; exla_unf; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac exla_ftenv := apply Fresh_tenv_iff; intros ?x ?t ?Hx; exla_unf; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac exla_fcenv := apply Fresh_cenv_iff; intros ?l ?le ?Hx; exla_unf; map_cases Hx; (split; by_decide).

Lemma exla_valid_var G Ω x t :
  tc_G G !! x = Some t → lty_loc t ∈ tc_S G → TyAt exla_DD3 exla_Θ3 (loc_pos (lty_loc t)) (lty_ty t) →
  TValid exla_DD3 [] (leaf RVar (MkEJ exla_Θ3 G Ω (EVal (VVar x)) t Ω)).
Proof.
  intros H1 H2 H3. destruct G as [Γ Σ C]. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity.
Qed.

(** [MkO L_z^{R.ε} [d]] *)
Lemma exla_valid_d9 : TValid exla_DD3 [] exla_d9.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [tM3] tO3) with 1. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists Ln3, Lz3, tM3. split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + exla_unf. set_solver.
    + eapply notin_fieldlinks_none; reflexivity.
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. exla_unf. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x Hx. exla_unf. set_unfold in Hx. by repeat destruct Hx as [Hx|Hx]; subst x.
    + intros H. lia.
    + intros _. exists Ln3. split_and!; [done|obs|exla_unf; set_solver].
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exla_unf. set_solver.
    + intros tt a Ha. done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|by apply const_support in Hf].
    + intros x. exla_unf. split; [set_solver|]. intros (Hx & Hne & Hn & _). set_unfold in Hx.
      destruct Hx as [-> | ->]; [done|]. exfalso. by apply (Hn Ln3); [left|].
    + intros x. exla_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & _)| ->]; [|set_solver]. exfalso. set_unfold in Hx. subst x.
        exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl).
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [tM3] (lty_ty exla_tz) = 1) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; simplify_eq.
    split_and!; [apply exla_valid_var; [reflexivity|exla_unf; set_solver|tyat]| |intros ?; lia].
    intros _. exists tM3. split; [done|]. eprem.
Qed.

Lemma exla_fresh_d8 : FreshCtx (NAtom Ln3) (MkTyCtx exla_Γ3 exla_Σ3 exla_C3) exla_Ω5.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exla_Ω5].
  split_and!; [exla_ftenv|exla_fset|exla_fcenv|by apply AFresh_atom_const|exla_fset|exla_fset].
Qed.

(** [letloc L_n^{R.ε} = advField(L_z^{R.ε}, MkO, 1, M@L_z^{R.(MkO,1)})] *)
Lemma exla_valid_d8 : TValid exla_DD3 [] exla_d8.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + exla_unf. set_solver.
    + exla_unf. set_solver.
    + exla_unf. set_solver.
    + apply exla_tof_O.
    + by apply FieldChain_one.
    + apply exla_fresh_d8.
    + set_solver.
    + done.
  - exists exla_d9. split_and!; [done|apply exla_valid_d9|]. simpl. split_and!; done.
Qed.

(** [MkM L_z^{R.(MkO,1)} [c]] *)
Lemma exla_valid_d7k : TValid exla_DD3 [] exla_d7k.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [tS3] tM3) with 1. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists Lm3, Lz3, tS3. split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + exla_unf. set_solver.
    + eapply notin_fieldlinks_none; reflexivity.
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. exla_unf. set_solver.
    + intros π' Lx' Hp Hne Hin. apply exla_paths_M in Hp as [-> | ->]; [done|]. exfalso. exla_unf. simpl in Hin.
      set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; discriminate Hin.
    + intros H. lia.
    + intros _. exists Lm3. split_and!; [done|obs|exla_unf; set_solver].
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exla_unf. set_solver.
    + intros tt a Ha. done.
    + apply (exla_desc_singleton _ _ tO3); [reflexivity|exact exla_PathOf_a|].
      intros π. unfold fam_desc. case_decide as Hd.
      * apply exla_desc_a in Hd as [-> | ->]; rewrite ?exla_const_a, ?exla_const_b; done.
      * rewrite exla_point_ne; [done|]. intros ->. apply Hd, exla_desc_a. by left.
    + intros x. exla_unf. split.
      * intros ->%elem_of_singleton. split_and!; [set_solver|done|intros a ->%elem_of_list_singleton; done|].
        intros (K' & j' & π' & _ & _ & Heq). discriminate Heq.
      * intros (Hx & Hne & Hn & _). set_unfold in Hx. destruct Hx as [[-> | ->]| ->]; [set_solver|done|].
        exfalso. by apply (Hn Lm3); [left|].
    + intros x. exla_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & _)| ->]; [|set_solver]. exfalso. set_unfold in Hx. subst x.
        exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl).
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [tS3] (lty_ty (MkLTy tM3 za3)) = 1) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; simplify_eq.
    split_and!; [apply exla_valid_var; [reflexivity|exla_unf; set_solver|tyat]| |intros ?; lia].
    intros _. exists tS3. split; [done|]. eprem.
Qed.

Lemma exla_valid_d7 : TValid exla_DD3 [] exla_d7.
Proof.
  apply adequacy_Let. exists exla_d7k, exla_d8.
  split_and!; [done|apply exla_valid_d7k|apply exla_valid_d8|eprem|eprem].
Qed.

Lemma exla_fresh_d6 : FreshCtx (NAtom Lm3) (MkTyCtx exla_Γ2 exla_Σ2 exla_C1) exla_Ω3.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exla_Ω3].
  split_and!; [exla_ftenv|exla_fset|exla_fcenv|by apply AFresh_atom_const|exla_fset|exla_fset].
Qed.

(** [letloc L_m^{R.(MkO,1)} = advField(L_z^{R.(MkO,1)}, MkM, 1, S@L_z^{R.(MkO,1).(MkM,1)})] *)
Lemma exla_valid_d6 : TValid exla_DD3 [] exla_d6.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + exla_unf. set_solver.
    + exla_unf. set_solver.
    + exla_unf. set_solver.
    + apply exla_tof_M.
    + by apply FieldChain_one.
    + apply exla_fresh_d6.
    + set_solver.
    + done.
  - exists exla_d7. split_and!; [done|apply exla_valid_d7|]. simpl. split_and!; done.
Qed.

(** [Cons L_z^ρ [L1^ρ, b]] *)
Lemma exla_valid_d5c : TValid exla_DD3 [] exla_d5c.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [tS3; tS3] tS3) with 0. simpl. split_and!.
    + done.
    + by_decide.
    + exact exla_tyat_pb.
    + done.
    + done.
    + done.
    + intros jj H1 H2. lia.
    + intros _. exists L13, Lz3. split_and!; reflexivity.
    + intros k H1 H2. assert (k = 1) as -> by lia. exists L23, L13. split_and!; reflexivity.
    + exla_unf. set_solver.
    + apply notin_fieldlinks_none. reflexivity.
    + intros jj a H1 H2. lia.
    + intros π' Lx' Hp Hne. apply exla_paths_S in Hp. done.
    + intros _. exists L23. split; [reflexivity|obs].
    + intros H. lia.
    + intros jj H1 H2. lia.
    + intros tt a Ha. destruct tt as [|[|tt]]; simpl in Ha; simplify_eq; exla_unf; set_solver.
    + apply (exla_desc_singleton _ _ tO3); [reflexivity|exact exla_PathOf_b|].
      apply exla_famdesc_b; [|apply exla_const_b]. intros π Hπ. unfold exla_f1. by apply exla_point_ne.
    + intros x. exla_unf. split.
      * intros Hx. split_and!; [set_solver|set_solver|intros a Ha; set_unfold in Ha; done|].
        intros (K' & j' & π' & Hp & _). apply exla_paths_S in Hp. done.
      * intros (Hx & Hne & _ & _). set_unfold in Hx. destruct Hx as [[-> | ->]| ->]; [set_solver|set_solver|done].
    + intros x. exla_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & _ & Hn)| ->]; [|set_solver]. exfalso. set_unfold in Hx.
        destruct Hx as [-> | ->]; [by apply (Hn L13); [left|]|by apply (Hn L23); [right; left|]].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [tS3; tS3] (lty_ty (MkLTy tS3 zb3)) = 0) by reflexivity. rewrite Hm.
    destruct i as [|[|i]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [apply adequacy_ConcLoc; split; [|done]; simpl; split_and!; [done|exla_unf; set_solver|exact exla_tyat_pb|reflexivity]|intros ?; lia|].
      intros _. exists L13. split; [done|]. eprem.
    + split_and!; [apply exla_valid_var; [reflexivity|exla_unf; set_solver|exact exla_tyat_pb]|intros ?; lia|].
      intros _. exists L23. split; [done|]. eprem.
Qed.

Lemma exla_valid_d5 : TValid exla_DD3 [] exla_d5.
Proof.
  apply adequacy_Let. exists exla_d5c, exla_d6.
  split_and!; [done|apply exla_valid_d5c|apply exla_valid_d6|eprem|eprem].
Qed.

(** [Nil L2^ρ] *)
Lemma exla_valid_d4n : TValid exla_DD3 [] exla_d4n.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] tS3) with 0. simpl. split_and!.
  - done.
  - by_decide.
  - exact exla_tyat_pb.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - exla_unf. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply exla_paths_S in Hp. done.
  - intros H. lia.
  - intros _. exists L23. split_and!; [done|obs|exla_unf; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exla_desc_singleton _ _ tO3); [reflexivity|exact exla_PathOf_b|].
    apply exla_famdesc_b; [done|apply exla_point_eq].
  - intros x. exla_unf. split.
    + intros Hx. split_and!; [set_solver|set_solver|intros a Ha; set_unfold in Ha; done|].
      intros (K' & j' & π' & Hp & _). apply exla_paths_S in Hp. done.
    + intros (Hx & Hne & _ & _). set_unfold in Hx.
      destruct Hx as [[[-> | ->]| ->]| ->]; [set_solver|set_solver|set_solver|done].
  - intros x. exla_unf. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [-> | ->]; [left|by right].
      split_and!; [set_solver|intros jj H1 H2; lia|intros a Ha; by apply elem_of_nil in Ha].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exla_valid_d4 : TValid exla_DD3 [] exla_d4.
Proof.
  apply adequacy_Let. exists exla_d4n, exla_d5.
  split_and!; [done|apply exla_valid_d4n|apply exla_valid_d5|eprem|eprem].
Qed.

Lemma exla_fresh_d3 : FreshCtx (NAtom L23) exla_G3 exla_Ω0.
Proof.
  unfold FreshCtx, exla_G3, exla_Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [apply Fresh_tenv_iff; intros ? ? Hx; done|exla_fset|exla_fcenv| |exla_fset|exla_fset].
  apply AFresh_atom. intros R f π L' HA Hf. unfold exla_A0 in HA.
  apply lookup_singleton_Some in HA as [_ [= <-]]. unfold exla_f0, fam_point in Hf.
  destruct (decide (π = [κa3; κb3])); [by injection Hf as <-|]. by apply fam_const_Some in Hf as [-> _].
Qed.

(** [letloc L2^ρ = after(S@L1^ρ)], [ρ = R.(MkO,1).(MkM,1)]: the redex *)
Lemma exla_valid_d3 : TValid exla_DD3 [] exla_d3.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + exla_unf. set_solver.
    + exact exla_tyat_pb.
    + exla_unf. set_solver.
    + exla_unf. set_solver.
    + intros _. exists Lz3. exla_unf. set_solver.
    + intros πc Lx' Hp Hne. apply exla_PathsAt_pb in Hp. done.
    + apply exla_fresh_d3.
    + set_solver.
    + done.
  - exists exla_d4. split_and!; [done|apply exla_valid_d4|]. simpl. split_and!; try done.
    + apply (exla_desc_singleton _ _ tO3); [reflexivity|exact exla_PathOf_b|].
      apply exla_famdesc_b; [|apply exla_point_eq]. intros π Hπ. unfold exla_f0, exla_f1. by rewrite !exla_point_ne.
    + intros x. exla_unf. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by left; set_solver|by right; exists [κa3; κb3]; split; [apply exla_DescAt_pb|]].
      * intros [Hx|(q & Hq%exla_DescAt_pb & ->)]; [set_solver|]. subst q. set_solver.
Qed.

Lemma exla_cc_d3 : ClauseComplete exla_d3.
Proof.
  unfold exla_d3, exla_d4, exla_d4n, exla_d5, exla_d5c, exla_d6, exla_d7, exla_d7k, exla_d8, exla_d9, leaf. cc_tac.
Qed.

(** *** The pre-state: [S = [ρ[1] ↦ Nil]], [M = {L_z^{R.ε} ↦ ⟨0⟩(⟨0⟩(⟨0⟩)), L1^ρ ↦ ⟨1⟩}] *)

Definition exla_cS (i : nat) : cursor := CMk i ∅.
Definition exla_cM (j k : nat) : cursor := CMk j {[κb3 := exla_cS k]}.
Definition exla_cO (i j k : nat) : cursor := CMk i {[κa3 := exla_cM j k]}.

Definition exla_S3 : Store := [(MkAddr pb3 1, cNil3)].
Definition exla_M3 : MEnv := {[z03 := exla_cO 0 0 0; l1b3 := exla_cS 1]}.

Lemma exla_Fac_S κ : ¬ InFac exla_DD3 tS3 κ.
Proof.
  intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
  exla_ctors_inv Hc; destruct j as [|[|[|j]]]; simplify_eq/=; done || lia.
Qed.

Lemma exla_Fac_M κ : InFac exla_DD3 tM3 κ ↔ κ = κb3.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    exla_ctors_inv Hc; destruct j as [|[|j]]; simplify_eq/=; done || lia.
  - intros ->. exists [tS3], tS3. split_and!; [by_decide|done|done|done].
Qed.

Lemma exla_Fac_O κ : InFac exla_DD3 tO3 κ ↔ κ = κa3.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    exla_ctors_inv Hc; destruct j as [|[|j]]; simplify_eq/=; done || lia.
  - intros ->. exists [tM3], tM3. split_and!; [by_decide|done|done|done].
Qed.

Lemma exla_cS_IsCursor i : IsCursor exla_DD3 tS3 (exla_cS i).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, tS3)).
  - intros κ. rewrite lookup_empty. split; [by intros []|intros H; by apply exla_Fac_S in H].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

Lemma exla_cM_IsCursor j k : IsCursor exla_DD3 tM3 (exla_cM j k).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, tS3)).
  - intros κ. rewrite exla_Fac_M. destruct (decide (κ = κb3)) as [->|Hne].
    + rewrite lookup_singleton. split; [done|by eexists].
    + rewrite lookup_singleton_ne by done. split; [by intros []|done].
  - intros κ c'. destruct (decide (κ = κb3)) as [->|Hne]; [intros; apply exla_tof_M|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. destruct (decide (κ = κb3)) as [->|Hne].
    + rewrite lookup_singleton. intros [= <-]. apply exla_cS_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.

Lemma exla_cO_IsCursor i j k : IsCursor exla_DD3 tO3 (exla_cO i j k).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, tM3)).
  - intros κ. rewrite exla_Fac_O. destruct (decide (κ = κa3)) as [->|Hne].
    + rewrite lookup_singleton. split; [done|by eexists].
    + rewrite lookup_singleton_ne by done. split; [by intros []|done].
  - intros κ c'. destruct (decide (κ = κa3)) as [->|Hne]; [intros; apply exla_tof_O|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. destruct (decide (κ = κa3)) as [->|Hne].
    + rewrite lookup_singleton. intros [= <-]. apply exla_cM_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.

Lemma exla_S3_wo : WriteOnce exla_S3.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma exla_res_z0 : MRes exla_DD3 exla_Θ3 exla_M3 z03 (exla_cO 0 0 0).
Proof. apply (MRes_at _ _ _ _ _ tO3 tO3); [reflexivity|reflexivity|constructor]. Qed.
Lemma exla_res_za : MRes exla_DD3 exla_Θ3 exla_M3 za3 (exla_cM 0 0).
Proof. exists [], [κa3], tO3, tO3, (exla_cO 0 0 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact exla_PathOf_a|reflexivity]. Qed.
Lemma exla_res_zb : MRes exla_DD3 exla_Θ3 exla_M3 zb3 (exla_cS 0).
Proof. exists [], [κa3; κb3], tO3, tO3, (exla_cO 0 0 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact exla_PathOf_b|reflexivity]. Qed.
Lemma exla_res_l1 : MRes exla_DD3 exla_Θ3 exla_M3 l1b3 (exla_cS 1).
Proof. apply (MRes_at _ _ _ _ _ tO3 tS3); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.

Lemma exla_M3_unique : MAtomsUnique exla_M3.
Proof. atoms_unique exla_M3. Qed.

Lemma exla_M3_wf : MWF exla_DD3 exla_Θ3 exla_M3.
Proof.
  split; [|exact exla_M3_unique]. intros l c Hl. unfold exla_M3 in Hl. map_cases Hl.
  - eexists _, _; split_and!; [reflexivity|constructor|apply exla_cO_IsCursor].
  - eexists _, _; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply exla_cS_IsCursor].
Qed.

Lemma exla_wlog : WLog (AllocPos exla_DD3 exla_Θ3 exla_M3) exla_S3.
Proof.
  split; [|exact exla_S3_wo]. intros e He. apply elem_of_list_singleton in He as ->. simpl.
  exists Lz3, (exla_cS 0). exact exla_res_zb.
Qed.

Definition exla_tnil : vtree :=
  VNode (VInst pb3 1 ∅ tS3 cNil3 [] 0 0 0 [CMk 1 ∅] [] [CMk 2 ∅]) [].

Lemma exla_valid_nil : Valid exla_DD3 exla_S3 exla_tnil.
Proof.
  constructor.
  - split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
      first [by split; [exact exla_S3_wo|by exists 0]|by_decide|reflexivity
            |(intros j0 dj gj Hd Hg; destruct j0 as [|j0]; cbn in Hd, Hg; simplify_eq)
            |(intros dm Hd; cbn in Hd; simplify_eq; reflexivity)|apply exla_cS_IsCursor].
  - reflexivity.
  - by intros ? ?%not_elem_of_nil.
Qed.

Lemma exla_vwf_l1 : VWF exla_DD3 exla_S3 pb3 (exla_cS 1) tS3 (exla_cS 2).
Proof. apply VWF_iff_tree. exists exla_tnil. split; [exact exla_valid_nil|reflexivity]. Qed.

Lemma exla_written ρ i : i ∈ written_at exla_S3 ρ ↔ ρ = pb3 ∧ i = 1.
Proof.
  rewrite written_at_spec. change (Store.addrs exla_S3) with [MkAddr pb3 1]. rewrite elem_of_list_singleton. split.
  - intros [= -> ->]. done.
  - intros [-> ->]. done.
Qed.

Lemma exla_obs_cases R π E :
  Observe exla_DD3 exla_Θ3 exla_A0 R π (OLoc E) →
  (R = R3 ∧ π = [] ∧ E = z03) ∨ (R = R3 ∧ π = [κa3] ∧ E = za3) ∨ (R = R3 ∧ π = [κa3; κb3] ∧ E = l1b3).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - unfold exla_A0 in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold exla_A0 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold exla_Θ3 in HΘ. rewrite lookup_singleton in HΘ. injection HΘ as <-.
    injection HE as ->. apply exla_paths_O in Hp as [->|[-> | ->]]; [left|right; left|right; right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma exla_N_res l c : l ∈ exla_N0 → MRes exla_DD3 exla_Θ3 exla_M3 l c →
  (l = z03 ∧ c = exla_cO 0 0 0) ∨ (l = za3 ∧ c = exla_cM 0 0) ∨ (l = zb3 ∧ c = exla_cS 0).
Proof.
  intros Hn Hc. unfold exla_N0 in Hn. set_unfold in Hn. destruct Hn as [[-> | ->]| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ exla_M3_unique Hc exla_res_z0).
  - right; left. split; [done|]. exact (MRes_functional _ _ _ _ exla_M3_unique Hc exla_res_za).
  - right; right. split; [done|]. exact (MRes_functional _ _ _ _ exla_M3_unique Hc exla_res_zb).
Qed.

Lemma exla_end_l1 : EndOf exla_DD3 exla_Θ3 exla_S3 exla_M3 l1b3 (exla_cS 2).
Proof. exists (exla_cS 1), tS3. split_and!; [exact exla_res_l1|exact exla_tyat_pb|exact exla_vwf_l1]. Qed.

Lemma exla_bound_cases lx c : MemBoundary exla_DD3 exla_Θ3 exla_S3 exla_M3 exla_N0 exla_U0 lx c →
  (lx = z03 ∧ c = exla_cO 0 0 0) ∨ (lx = za3 ∧ c = exla_cM 0 0) ∨ (lx = zb3 ∧ c = exla_cS 0) ∨ (lx = l1b3 ∧ c = exla_cS 2).
Proof.
  intros [[Hn Hc]|[Hu He]].
  - destruct (exla_N_res _ _ Hn Hc) as [H|[H|H]]; tauto.
  - unfold exla_U0 in Hu. apply elem_of_singleton in Hu as ->. right; right; right. split; [done|].
    exact (EndOf_functional _ _ _ _ _ exla_DD3_wf exla_M3_unique He exla_end_l1).
Qed.

Lemma exla_l1_notN : l1b3 ∉ exla_N0.
Proof. unfold exla_N0. set_solver. Qed.

Lemma exla_front_z0 : Front exla_DD3 exla_Θ3 exla_S3 exla_M3 exla_N0 z03 (exla_cO 0 0 0).
Proof. apply Front_pending; [unfold exla_N0; set_solver|exact exla_res_z0]. Qed.
Lemma exla_front_za : Front exla_DD3 exla_Θ3 exla_S3 exla_M3 exla_N0 za3 (exla_cM 0 0).
Proof. apply Front_pending; [unfold exla_N0; set_solver|exact exla_res_za]. Qed.
Lemma exla_front_l1 : Front exla_DD3 exla_Θ3 exla_S3 exla_M3 exla_N0 l1b3 (exla_cS 2).
Proof.
  apply (Front_traversal _ _ _ _ (exla_cS 1) tS3); [exact exla_l1_notN|exact exla_res_l1|exact exla_tyat_pb|exact exla_vwf_l1].
Qed.

Lemma exla_storewf : StoreWF exla_DD3 exla_Θ3 exla_Σ0 exla_C0 exla_A0 exla_N0 exla_U0 exla_M3 exla_S3.
Proof.
  split_and!.
  - (* swf:complete *)
    intros l Hl. unfold exla_Σ0 in Hl. apply elem_of_singleton in Hl as ->.
    exists (exla_cS 1). split; [exact exla_res_l1|]. exists tS3, (exla_cS 2). split; [exact exla_tyat_pb|exact exla_vwf_l1].
  - (* the constraint environment *)
    intros l le Hl. unfold exla_C0 in Hl. map_cases Hl. apply Realizes_Tags_iff. split; [done|].
    exists (exla_cS 1), (exla_cS 0). split_and!; [exact exla_res_l1|exact exla_res_zb|reflexivity].
  - (* AllocWF *)
    split.
    + intros R HR. unfold exla_A0 in HR. apply lookup_singleton_Some in HR as [_ [=]].
    + intros R π E HO. destruct (exla_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]].
      * exists (exla_cO 0 0 0), tO3. split_and!; [exact exla_res_z0|exact exla_tyat_p0| |].
        -- intros Hn. exfalso. apply Hn. unfold exla_N0. set_solver.
        -- intros _. unfold EntryPending. by_decide.
      * exists (exla_cM 0 0), tM3. split_and!; [exact exla_res_za|exact exla_tyat_pa| |].
        -- intros Hn. exfalso. apply Hn. unfold exla_N0. set_solver.
        -- intros _. unfold EntryPending. by_decide.
      * exists (exla_cS 1), tS3. split_and!; [exact exla_res_l1|exact exla_tyat_pb| |].
        -- intros _. left. exists (exla_cS 2). exact exla_vwf_l1.
        -- intros Hn. exfalso. exact (exla_l1_notN Hn).
  - (* swf:nursery *)
    intros l Hl. unfold exla_N0 in Hl. set_unfold in Hl. destruct Hl as [[-> | ->]| ->].
    + exists (exla_cO 0 0 0). split; [exact exla_res_z0|]. intros [[=] _]%exla_written.
    + exists (exla_cM 0 0). split; [exact exla_res_za|]. intros [[=] _]%exla_written.
    + exists (exla_cS 0). split; [exact exla_res_zb|]. intros [_ [=]]%exla_written.
  - (* swf:claims-walk *)
    intros l Hl. unfold exla_U0 in Hl. apply elem_of_singleton in Hl as ->.
    exists (exla_cS 1). split_and!; [exact exla_res_l1|by apply exla_written|].
    exists tS3, (exla_cS 2). split; [exact exla_tyat_pb|exact exla_vwf_l1].
  - (* swf:claims-cover *)
    intros ρ i _ [-> ->]%exla_written.
    exists l1b3, [], tS3, (exla_cS 1), (exla_cS 2), 1, 2. split_and!;
      [unfold exla_U0; set_solver|exact exla_tyat_pb|constructor|reflexivity|exact exla_res_l1|exact exla_end_l1
      |reflexivity|reflexivity|lia|lia].
  - (* swf:claims-disjoint: one member *)
    intros l1 l2 X1 X2 Hl1 Hl2 Hne. exfalso. apply Hne. unfold exla_U0 in Hl1, Hl2.
    apply elem_of_singleton in Hl1 as ->. by apply elem_of_singleton in Hl2 as ->.
  - (* swf:chains *)
    split_and!.
    + intros x y cx cy Hx Hy Hp Hcx Hcy.
      destruct (exla_N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
        destruct (exla_N_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hp; try discriminate Hp;
        simpl; (split; [intros _; reflexivity|intros _; reflexivity]) || (split; [intros _; by apply FieldJoined_refl|intros _; reflexivity]).
    + intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold exla_C0 in H1, H2. map_cases H1; map_cases H2. reflexivity.
    + intros R π E HO HE (l1 & le & Hl1 & Hs). unfold exla_C0 in Hl1. map_cases Hl1. simpl in Hs. injection Hs as <-.
      destruct (exla_obs_cases _ _ _ HO) as [(_ & _ & H)|[(_ & _ & H)|(_ & _ & H)]]; discriminate H.
  - (* swf:entry-max *)
    intros R π E x cx cE HO Hx Hpx Hcx HcE.
    destruct (exla_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]];
      destruct (exla_N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hpx; try discriminate Hpx.
    + rewrite (MRes_functional _ _ _ _ exla_M3_unique HcE exla_res_z0). simpl. lia.
    + rewrite (MRes_functional _ _ _ _ exla_M3_unique HcE exla_res_za). simpl. lia.
    + rewrite (MRes_functional _ _ _ _ exla_M3_unique HcE exla_res_l1). simpl. lia.
  - (* swf:node-order: one member, a nullary value *)
    apply NodeOrder_intro; [exact exla_DD3_wf|exact exla_M3_unique|]. intros lu Hlu.
    unfold exla_U0 in Hlu. apply elem_of_singleton in Hlu as ->.
    exists (exla_cS 1), tS3, (exla_cS 2), exla_tnil. split_and!; [exact exla_res_l1|exact exla_tyat_pb|exact exla_valid_nil|reflexivity|].
    intros t' a Ht' Ha Hne. unfold exla_tnil in Ht'. cbn in Ht'. apply elem_of_list_singleton in Ht' as ->.
    exfalso. apply Hne. cbn in Ha. set_solver.
  - (* swf:cursor-cut: one cell *)
    intros lx c τ π1 π3 k1 k2 i1 i2 _ _ _ _ _ Hk1 Hk2 Hi1 Hlt Hi2 Hle. exfalso.
    apply exla_written in Hi1 as [Hp1 ->]. apply exla_written in Hi2 as [Hp2 ->].
    rewrite <-Hp1 in Hp2. unfold Below in Hp2. apply pos_extend_inj in Hp2.
    assert (π3 = []) as -> by (apply (app_inv_head π1); rewrite app_nil_r; done).
    rewrite app_nil_r in Hk2. rewrite Hk1 in Hk2. injection Hk2 as <-. lia.
  - (* swf:straddler *)
    intros R π E x HO Hx Hpos (π' & τ & Hne & HT & Hp & _).
    unfold exla_N0 in Hx. set_unfold in Hx. destruct Hx as [[-> | ->]| ->]; simpl in Hpos; injection Hpos as <- <-.
    + destruct (exla_obs_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & H & _)|(_ & H & _)]]; try discriminate H.
      apply CR_base. by apply notin_fieldlinks_none.
    + destruct (exla_obs_cases _ _ _ HO) as [(_ & H & _)|[(_ & _ & ->)|(_ & H & _)]]; try discriminate H.
      apply CR_base. by apply notin_fieldlinks_none.
    + exfalso. assert (τ = tS3) as -> by (eapply TyAt_functional; [exact HT|exact exla_tyat_pb]).
      by apply exla_paths_S in Hp.
  - (* swf:member-front *)
    intros R π E lx HO Hlx Hpx _.
    assert (Hlx' : lx = z03 ∨ lx = za3 ∨ lx = zb3 ∨ lx = l1b3).
    { unfold exla_N0, exla_U0 in Hlx. set_unfold in Hlx. tauto. }
    assert (Hbd : ∃ cb, MemBoundary exla_DD3 exla_Θ3 exla_S3 exla_M3 exla_N0 exla_U0 lx cb).
    { destruct Hlx' as [->|[->|[-> | ->]]].
      - exists (exla_cO 0 0 0). left. split; [unfold exla_N0; set_solver|exact exla_res_z0].
      - exists (exla_cM 0 0). left. split; [unfold exla_N0; set_solver|exact exla_res_za].
      - exists (exla_cS 0). left. split; [unfold exla_N0; set_solver|exact exla_res_zb].
      - exists (exla_cS 2). right. split; [unfold exla_U0; set_solver|exact exla_end_l1]. }
    destruct Hbd as [cb0 Hb0].
    split.
    + exists cb0. destruct (exla_obs_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]];
        [exists (exla_cO 0 0 0); split; [done|exact exla_front_z0]
        |exists (exla_cM 0 0); split; [done|exact exla_front_za]
        |exists (exla_cS 2); split; [done|exact exla_front_l1]].
    + intros cb cf τ π' Hb Hf HT Hπ'.
      destruct (exla_bound_cases _ _ Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
        destruct (exla_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]; simpl in Hpx; try discriminate Hpx.
      * rewrite (Front_functional _ _ _ _ _ _ exla_DD3_wf exla_M3_unique Hf exla_front_z0).
        assert (τ = tO3) as -> by (eapply TyAt_functional; [exact HT|exact exla_tyat_p0]).
        apply exla_paths_O in Hπ' as [->|[-> | ->]]; do 2 eexists; split_and!; [reflexivity|reflexivity|lia|reflexivity|reflexivity|lia|reflexivity|reflexivity|lia].
      * rewrite (Front_functional _ _ _ _ _ _ exla_DD3_wf exla_M3_unique Hf exla_front_za).
        assert (τ = tM3) as -> by (eapply TyAt_functional; [exact HT|exact exla_tyat_pa]).
        apply exla_paths_M in Hπ' as [-> | ->]; do 2 eexists; split_and!; [reflexivity|reflexivity|lia|reflexivity|reflexivity|lia].
      * rewrite (Front_functional _ _ _ _ _ _ exla_DD3_wf exla_M3_unique Hf exla_front_l1).
        assert (τ = tS3) as -> by (eapply TyAt_functional; [exact HT|exact exla_tyat_pb]).
        apply exla_paths_S in Hπ' as ->. do 2 eexists. split_and!; [reflexivity|reflexivity|cbn; lia].
      * rewrite (Front_functional _ _ _ _ _ _ exla_DD3_wf exla_M3_unique Hf exla_front_l1).
        assert (τ = tS3) as -> by (eapply TyAt_functional; [exact HT|exact exla_tyat_pb]).
        apply exla_paths_S in Hπ' as ->. do 2 eexists. split_and!; [reflexivity|reflexivity|lia].
  - (* swf:nursery-cross: one member per position *)
    intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
    destruct (exla_N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
      destruct (exla_N_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hp; try discriminate Hp;
      rewrite H1 in H2; injection H2 as <-; lia.
Qed.

(** *** lem:preservation-lv's configuration hypotheses at [D_step = D_root = exla_d3] *)

Definition exla_b3 : Boot := MkBoot R3 Lz3 tO3.

Lemma exla_static3 a : StaticOcc exla_G3 exla_Ω0 a → a ∈ [NAtom Lz3; NRegion R3; NAtom L13].
Proof.
  unfold StaticOcc, exla_G3, exla_Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold exla_Σ0 in Hl. apply elem_of_singleton in Hl as ->.
    cbn in Ha. set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold exla_C0 in Hl. map_cases Hl. cbn in Ha. set_solver.
  - destruct H as (R & s & HR & [->|Ho]).
    + unfold exla_A0 in HR. apply lookup_singleton_Some in HR as [<- _]. set_solver.
    + unfold exla_A0 in HR. apply lookup_singleton_Some in HR as [_ <-]. destruct Ho as (π & L & Hf & ->).
      unfold exla_f0, fam_point in Hf. destruct (decide (π = [κa3; κb3])); [injection Hf as <-; set_solver|].
      apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold exla_N0 in Hl. set_unfold in Hl.
    destruct Hl as [[-> | ->]| ->]; cbn in Ha; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold exla_U0 in Hl. apply elem_of_singleton in Hl as ->.
    cbn in Ha. set_solver.
Qed.

Lemma exla_grounded3 : Grounded exla_G3 exla_Ω0 exla_M3 (fill CHole exla_e3) [].
Proof.
  intros a _ Ho. apply exla_static3 in Ho. rewrite !elem_of_app. left. apply elem_of_menv_names. set_unfold in Ho.
  destruct Ho as [->|[->|[->|[]]]];
    [exists z03, (exla_cO 0 0 0)|exists z03, (exla_cO 0 0 0)|exists l1b3, (exla_cS 1)];
    (split; [reflexivity|cbn; set_solver]).
Qed.

Lemma exla_keys3 l c : exla_M3 !! l = Some c → pos_region (loc_pos l) = R3.
Proof. intros Hl. unfold exla_M3 in Hl. map_cases Hl; reflexivity. Qed.

Lemma exla_frame3 R : af_occ (judg_frame exla_G3 exla_Ω0 None (Some exla_e3) exla_S3 exla_M3 [] (Some exla_b3)) R → R = R3.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exla_static3 in Hs. set_unfold in Hs. destruct Hs as [[=]|[[= ->]|[[=]|[]]]]. done.
  - unfold exla_S3 in Hs. cbn in Hs. set_unfold in Hs. destruct Hs as [[= ->]|[]]. done.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (exla_keys3 _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. done.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exla_adq_e3 : ExprAdq exla_DD3 exla_Θ3 exla_e3.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = R3 → LocAdq exla_DD3 exla_Θ3 l).
  { intros l Hl. exists tO3. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold exla_e3, exla_e4, exla_e5, exla_e6, exla_e7, exla_e8, exla_e9. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma exla_adequate3 : Adequate exla_DD3 exla_Θ3 (judg_frame exla_G3 exla_Ω0 None (Some exla_e3) exla_S3 exla_M3 [] (Some exla_b3)).
Proof.
  split_and!.
  - intros R HR. rewrite (exla_frame3 R HR). by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact exla_adq_e3.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exla_G3 in HR. cbn [tc_C] in HR.
    change (cenv_starts exla_C0) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exla_G3 in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold exla_C0 in Hl. map_cases Hl. cbn in Ht. by apply elem_of_nil in Ht.
  - intros R HR. rewrite (exla_frame3 R HR). exists tO3. split; [reflexivity|by_decide].
  - intros b [= <-]. by_decide.
Qed.

Lemma exla_out3 : ∀ l, l ∈ ac_U exla_Ωf → pos_path (loc_pos l) = [].
Proof. intros l Hl. cbn in Hl. unfold exla_Uf in Hl. by apply elem_of_singleton in Hl as ->. Qed.

Lemma exla_AOfSort_A0 : AOfSort exla_DD3 exla_Θ3 exla_A0.
Proof.
  intros R' f Hf. unfold exla_A0 in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists tO3. split; [reflexivity|]. intros π. unfold exla_f0, fam_point, fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|exact exla_PathOf_b|by destruct H'].
Qed.

Theorem exla_hyps3 :
  PresHyps exla_DD3 [] exla_b3 exla_Θ3 exla_S3 exla_M3 CHole exla_d3 exla_d3 exla_d3 ∅ [] exla_G3 exla_Ω0 exla_e3 exla_tz exla_Ωf
    ∅ exla_Uf.
Proof.
  constructor.
  - reflexivity.
  - exact exla_valid_d3.
  - split_and!; [exact exla_wlog|exact exla_DD3_wf|exact exla_storewf|exact exla_adequate3].
  - split; [set_solver|exact exla_out3].
  - exact exla_grounded3.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - by_decide.
  - split_and!.
    + done.
    + reflexivity.
    + apply restriction_empty; [exact exla_valid_d3|by eexists].
    + eexists. split; [reflexivity|]. split; [|by_decide]. split; [cbn; set_solver|exact exla_out3].
  - exact exla_valid_d3.
  - eexists _, _, _, _. split; [reflexivity|exact exla_AOfSort_A0].
  - exact exla_cc_d3.
  - exact exla_M3_wf.
Qed.

Local Notation lF3 := (MkLoc (MkAtom 450) (MkPos (MkRegion 70) [MkKey (MkCon 33) 1; MkKey (MkCon 32) 1])).

Definition exla_M3' : MEnv := <[lF3 := exla_cS 2]> exla_M3.
Definition exla_r3' : Expr := atom_rename L23 exla_LF exla_e4.

Lemma exla_LF_M3 : NAtom exla_LF ∉ menv_names exla_M3.
Proof. intros (l & c & Hl & Hn)%elem_of_menv_names. unfold exla_M3 in Hl. map_cases Hl; revert Hn; by_decide. Qed.

Lemma exla_fresh3 : FreshForTransition exla_Θ3 exla_S3 exla_M3 CHole exla_e3 [] (NAtom exla_LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|exact (exla_LF_M3 H)|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exla_step3 : BasicStep exla_DD3 [] exla_Θ3 exla_S3 exla_M3 CHole exla_e3 exla_Θ3 exla_S3 exla_M3' exla_r3'.
Proof. unfold exla_e3, exla_M3', exla_r3'. eapply D_After; [exact exla_res_l1|exact exla_vwf_l1|exact exla_fresh3]. Qed.

Definition exla_Adesc3 : AEnv := <[R3 := Started (fam_desc exla_DD3 tO3 [κa3; κb3] exla_LF exla_f0)]> exla_A0.

Lemma exla_desc3 : a_desc exla_DD3 exla_Θ3 exla_A0 R3 [κa3; κb3] exla_LF = Some exla_Adesc3.
Proof. apply a_desc_Some. eexists _, _. split_and!; [reflexivity|exact exla_PathOf_b|apply lookup_singleton|reflexivity]. Qed.

Definition exla_c3 : NodeAddr := [0; 1; 1; 0; 0].

Lemma exla_d3_data : data_addrs_ok exla_d3 [[0; 0]; [0; 1; 0]; exla_c3; [0; 1; 1; 0; 1; 0]] = true.
Proof. reflexivity. Qed.

Lemma exla_l23_pos : loc_pos l2b3 = MkPos R3 ([κa3] ++ [MkKey cMkM3 1]).
Proof. reflexivity. Qed.

(** Item 3 (with item 2, [π₀ = (MkO,1) ≠ ε]). *)
Theorem exla_deeper_main :
  WfDecl exla_DD3 ∧
  BasicStep exla_DD3 [] exla_Θ3 exla_S3 exla_M3 CHole exla_e3 exla_Θ3 exla_S3 exla_M3' exla_r3' ∧
  (* item 3: π = π₀ ++ [κ], π₀ ≠ ε *)
  pos_path pb3 = [κa3] ++ [κb3] ∧ [κa3] ≠ [] ∧
  (* the factored-field consumer of (MkM,1) at the nonempty parent R.(MkO,1), on some branch, pinned *)
  (∃ Br, Branch exla_d3 Br ∧ MkBnd [] SIn ∈ Br ∧ FactoredFieldConsumer exla_DD3 exla_d3 exla_Θ3 exla_G3 exla_Ω0 Br R3 [κa3] cMkM3 1) ∧
  (∀ Lx c lC τs Ls Ls' Θc Gc Ωc args τC Ωc',
     lC = MkLoc Lx pa3 →
     label_at exla_d3 c = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θc Gc Ωc (EData cMkM3 lC args) τC Ωc'))) →
     Lx = Lz3 ∧ c = exla_c3) ∧
  (* the parent entry and its projection *)
  ObsAt exla_DD3 exla_Θ3 exla_A0 pa3 (OLoc za3) ∧ za3 ∈ exla_N0 ∧ zb3 ∈ exla_N0 ∧
  proj (exla_cM 0 0) [κb3] = Some (exla_cS 0) ∧ MRes exla_DD3 exla_Θ3 exla_M3 zb3 (exla_cS 0) ∧
  (* the bound, by la_dagger_deep at that entry; the theorem below returns it too *)
  max_idx exla_S3 pb3 = 1%Z ∧
  (Z.of_nat (cur_idx (exla_cS 2)) > max_idx exla_S3 pb3)%Z ∧
  (∀ q c0, MRes exla_DD3 exla_Θ3 exla_M3' (MkLoc exla_LF q) c0 ↔ q = pb3 ∧ c0 = exla_cS 2) ∧
  (∀ l c0, loc_atom l ≠ exla_LF → MRes exla_DD3 exla_Θ3 exla_M3' l c0 ↔ MRes exla_DD3 exla_Θ3 exla_M3 l c0) ∧
  ∃ N'' A'' A''' D'',
    MRes exla_DD3 exla_Θ3 exla_M3 l1b3 (exla_cS 1) ∧ VWF exla_DD3 exla_S3 pb3 (exla_cS 1) tS3 (exla_cS 2) ∧
    EndOf exla_DD3 exla_Θ3 exla_S3 exla_M3 l1b3 (exla_cS 2) ∧ Front exla_DD3 exla_Θ3 exla_S3 exla_M3 exla_N0 l1b3 (exla_cS 2) ∧
    AfterStepOf exla_M3 exla_M3' exla_e3 exla_r3' (la_sd L23 exla_LF L13 pb3 tS3) ∧
    (* N'' = N ∪ {L_f^ρ} *)
    (∀ x, x ∈ N'' ↔ x ∈ exla_N0 ∨ x = lF3) ∧ z03 ∈ N'' ∧ za3 ∈ N'' ∧ zb3 ∈ N'' ∧
    (* the override: [ρ] changes; its strict ancestors, outside Desc(R, π), do not *)
    AEnvEq exla_Adesc3 A'' ∧ ¬ Desc exla_DD3 tO3 [κa3; κb3] [κa3] ∧ ¬ Desc exla_DD3 tO3 [κa3; κb3] [] ∧
    ObsAt exla_DD3 exla_Θ3 A'' pb3 (OLoc lF3) ∧ ObsAt exla_DD3 exla_Θ3 exla_A0 pb3 (OLoc l1b3) ∧
    ObsAt exla_DD3 exla_Θ3 A'' pa3 (OLoc za3) ∧ ObsAt exla_DD3 exla_Θ3 A'' p03 (OLoc z03) ∧
    A''' = am_aenv (repl L23 exla_LF) (ac_A exla_Ωf) ∧
    ReductPackageAt exla_DD3 [] exla_b3 exla_d3 (MkEJ exla_Θ3 exla_G3 exla_Ω0 exla_e3 exla_tz exla_Ωf) ∅ exla_Uf exla_S3 exla_M3
      exla_Θ3 exla_S3 exla_M3' exla_r3' CHole CHole (la_sd L23 exla_LF L13 pb3 tS3) exla_Σ0
      (<[lF3 := LAfter (MkLTy tS3 l1b3)]> exla_C0) A'' N'' exla_U0 A''' ∅ D''.
Proof.
  destruct (lem_preservation_la _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps3 exla_step3
    (exla_tgt_empty _) (λ _ _ _ _, exla_tgt_empty _))
    as (Lf & c & c' & N'' & A'' & A''' & D'' & _ & Hc & _ & Hend & Hfront & _ & _ & HM & _ & _ & Hsd & HN'' & HA'' & HA''' &
        Hdag & _ & _ & _ & Hpkg).
  assert (c = exla_cS 1) as -> by exact (MRes_functional _ _ _ _ exla_M3_unique Hc exla_res_l1).
  unfold exla_M3' in HM. destruct (pick_unique exla_M3 pb3 Lf exla_LF _ _ eq_refl HM) as [-> ->].
  assert (HA : AEnvEq exla_Adesc3 A'').
  { assert (H : opt_rel AEnvEq (Some exla_Adesc3) (Some A'')) by (rewrite <-exla_desc3; exact HA''). exact H. }
  assert (Hob : ∀ q o, ObsAt exla_DD3 exla_Θ3 exla_Adesc3 q o → ObsAt exla_DD3 exla_Θ3 A'' q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [exact HA|exact Ho]. }
  assert (HN : ∀ x, x ∈ N'' ↔ x ∈ exla_N0 ∨ x = lF3).
  { intros x. rewrite HN''. unfold AfterN. change (ac_N exla_Ω0) with exla_N0. split.
    - intros [Hx|(q & Hq%exla_DescAt_pb & ->)]; [by left|]. subst q. by right.
    - intros [Hx| ->]; [by left|]. right. exists [κa3; κb3]. split; [by apply exla_DescAt_pb|reflexivity]. }
  split_and!.
  - exact exla_DD3_wf.
  - exact exla_step3.
  - reflexivity.
  - done.
  - destruct (lem_future_claim_rooted exla_DD3 [] exla_b3 exla_Θ3 exla_S3 exla_M3 CHole exla_d3 exla_d3 exla_d3 ∅ [] exla_G3 exla_Ω0 l2b3
      (MkLTy tS3 l1b3) exla_e4 exla_tz exla_Ωf ∅ exla_Uf R3 [κa3] cMkM3 1 exla_hyps3 exla_l23_pos)
      as (Ωr & τr & Ωr' & Ω0 & Ω0' & Hc0 & _ & _ & Hl & HΩ & _ & Br & HBr & Hin & H).
    injection Hc0 as <- _ _. exists Br. split_and!; done.
  - intros Lx c0 lC τs Ls Ls' Θc Gc Ωc args τC Ωc' -> Hl.
    pose proof (exfc_data_at exla_d3 _ c0 _ exla_d3_data Hl ltac:(by eexists _, _, _)) as Hq.
    repeat (apply elem_of_cons in Hq as [->|Hq]); [| | | |by apply not_elem_of_nil in Hq];
      [discriminate Hl|discriminate Hl|simplify_eq Hl; intros; subst; done|discriminate Hl].
  - obs.
  - unfold exla_N0. set_solver.
  - unfold exla_N0. set_solver.
  - reflexivity.
  - exact exla_res_zb.
  - reflexivity.
  - exact (la_dagger_deep (DD := exla_DD3) (Θ := exla_Θ3) exla_Σ0 exla_C0 exla_A0 exla_N0 exla_U0 exla_M3 exla_S3 L13 Lz3 pb3 tS3
      (exla_cS 1) (exla_cS 2) [κa3] κb3 za3 exla_storewf exla_M3_wf ltac:(obs) exla_tyat_pb exla_l1_notN exla_res_l1 exla_vwf_l1
      eq_refl ltac:(obs) ltac:(unfold exla_N0; set_solver) ltac:(unfold exla_N0; set_solver)
      (λ cE cx HE Hx, eq_ind_r (λ z, proj z [κb3] = Some cx)
        (eq_ind_r (λ z, proj (exla_cM 0 0) [κb3] = Some z) eq_refl
          (MRes_functional _ _ _ _ exla_M3_unique Hx exla_res_zb))
        (MRes_functional _ _ _ _ exla_M3_unique HE exla_res_za))).
  - intros q c0. unfold exla_M3'. rewrite (after_mres_new exla_M3 exla_LF pb3 tS3 (exla_cS 2) q c0 exla_LF_M3 exla_tyat_pb). split.
    + intros (πc & -> & Hp & Hpr). apply exla_paths_S in Hp as ->. cbn in Hpr. injection Hpr as <-. split; reflexivity.
    + intros [-> ->]. exists []. split_and!; [reflexivity|constructor|reflexivity].
  - intros l c0 Hl. exact (after_mres_old exla_M3 exla_LF pb3 (exla_cS 2) l c0 Hl).
  - exists N'', A'', A''', D''. split_and!.
    + exact exla_res_l1.
    + exact exla_vwf_l1.
    + exact Hend.
    + exact Hfront.
    + exact Hsd.
    + exact HN.
    + apply HN. left. unfold exla_N0. set_solver.
    + apply HN. left. unfold exla_N0. set_solver.
    + apply HN. left. unfold exla_N0. set_solver.
    + exact HA.
    + intros Hd%exla_desc_b. discriminate Hd.
    + intros Hd%exla_desc_b. discriminate Hd.
    + apply Hob. obs.
    + obs.
    + apply Hob. obs.
    + apply Hob. obs.
    + exact HA'''.
    + exact Hpkg.
Qed.

(** ** 4. Component checks and the configuration corollary *)

(** [storewf_after] at section 1's state, every hypothesis supplied: the
    family bounds from [la_root_bounds] at the theorem's own hypotheses. *)
Theorem exla_storewf_after :
  ∀ N'', (∀ x, x ∈ N'' ↔ x ∈ NA ∨ ∃ q, DescAt DD Θh ρB q ∧ x = MkLoc exla_LF (MkPos Ro q)) →
    StoreWF DD Θh ΣB0 (<[exla_lF := LAfter (MkLTy Tree lc2)]> CBr2) exla_Adesc N'' UB0 exla_M' St4.
Proof.
  intros N'' HN.
  destruct (la_root_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps M3_res_lc2 vwf_lc2)
    as (_ & Hff & Hacb).
  pose proof (exla_static_names (NAtom exla_LF)) as Hst.
  assert (HS : ¬ StaticOcc exla_Gs exla_Ωi (NAtom exla_LF)).
  { intros H. apply Hst in H. revert H. by_decide. }
  apply (storewf_after ΣB0 CBr2 (a_restore Qx AA) exla_Adesc NA UB0 M3 St4 Lc2 exla_LF ρB Tree (cTree 1 1) (cTree 2 1) N'');
    try assumption.
  - exact M3_wf.
  - exact exla_swf.
  - obs.
  - exact lc2_notNA.
  - unfold UB0. set_solver.
  - exact tyat_ρB.
  - intros πc Lx Hp Hne Hin. unfold NA in Hin. set_unfold in Hin.
    destruct πc; [done|]. repeat destruct Hin as [Hin|Hin]; simplify_eq.
  - exact M3_res_lc2.
  - exact vwf_lc2.
  - cbn [pos_region pos_path]. rewrite exla_desc_eq. simpl. reflexivity.
  - exact exla_LF_M.
  - intros H. apply HS. by right; left.
  - intros H. apply HS. by right; right; left.
  - intros H. apply HS. by do 3 right; left.
  - intros H. apply HS. by do 4 right; left.
  - intros H. apply HS. by do 5 right.
Qed.

(** The root route's components at [t9]: [la_dagger_root], [after_end_front],
    [la_root_bounds]; no consumable stands strictly below [R.ε], so the third
    bound of [la_root_bounds] is vacuous here. *)
Theorem exla_root_route :
  (Z.of_nat (cur_idx (cTree 1 0)) > max_idx St9 pR)%Z ∧
  EndOf DD Θb St9 M9 (lr Lb) (cTree 1 0) ∧ Front DD Θb St9 M9 ∅ (lr Lb) (cTree 1 0) ∧
  (∀ πc, PathOf DD Tree πc → ∃ k, root_at (cTree 1 0) πc = Some k ∧ (Z.of_nat k > max_idx St9 (pos_extend pR πc))%Z) ∧
  (∀ Lu, MkLoc Lu pRN ∉ U9).
Proof.
  destruct (after_end_front (DD := DD) (Θ := Θb) St9 M9 ∅ Lb pR Tree (cTree 0 0) (cTree 1 0) tyat_pR M9_res_Lb vwf9_Lb
    ltac:(set_solver)) as [HE HF].
  destruct (la_root_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exla_hyps9 M9_res_Lb vwf9_Lb)
    as (_ & H2 & _).
  split_and!.
  - exact (la_dagger_root (DD := DD) (Θ := Θb) Σ9 ∅ (Ac Lb) ∅ U9 M9 St9 Lb pR (cTree 1 0) M9_wf storewf9 DD_wf wlog9
      (AOfSort_const Θb Rb Tree Lb eq_refl) ltac:(obs) eq_refl HF).
  - exact HE.
  - exact HF.
  - exact H2.
  - intros Lu. unfold U9. set_solver.
Qed.

(** The configuration corollary [la_package_cfg] at section 3's state, which
    is a configuration: [Q = ∅], the two target conditions derived. *)
Lemma exla_cfg : CfgWF exla_DD3 [] exla_b3 exla_Θ3 exla_S3 exla_M3 (fill CHole exla_e3) tO3.
Proof.
  split_and!.
  - exact exla_DD3_wf.
  - intros fd Hfd. by apply elem_of_nil in Hfd.
  - exists exla_d3, exla_G3, exla_Ω0, z03, exla_Ωf. split_and!.
    + reflexivity.
    + exact exla_valid_d3.
    + reflexivity.
    + split; [cbn; set_solver|exact exla_out3].
    + by_decide.
    + exact exla_grounded3.
    + split_and!; [exact exla_wlog|exact exla_DD3_wf|exact exla_storewf|exact exla_adequate3].
    + exists (exla_cO 0 0 0). exact exla_res_z0.
    + split_and!.
      * exact (proj1 exla_M3_wf).
      * exact exla_M3_unique.
      * exact exla_AOfSort_A0.
      * intros R' f Hf. unfold exla_Ωf in Hf. cbn [ac_A] in Hf.
        apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-. exists tO3. split; [reflexivity|].
        intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
Qed.

Theorem exla_cfg_main :
  ∃ c c' t G Ω lr Ω' Dstep Ω0 τ0 Ωc N'' A'' A''' D'',
    c = exla_cS 1 ∧ c' = exla_cS 2 ∧
    CfgWFAt exla_DD3 [] exla_b3 exla_Θ3 exla_S3 exla_M3 (fill CHole exla_e3) tO3 t G Ω lr Ω' ∧
    subtree_at t [] = Some Dstep ∧ RootedAt exla_DD3 [] exla_b3 exla_M3 Dstep t Dstep ∅ [] ∧
    AfterStepOf exla_M3 exla_M3' exla_e3 exla_r3' (la_sd L23 exla_LF L13 pb3 tS3) ∧
    (∀ x, x ∈ N'' ↔ AfterN exla_DD3 exla_Θ3 (ac_N Ω0) exla_LF pb3 x) ∧
    ReductPackageAt exla_DD3 [] exla_b3 Dstep (MkEJ exla_Θ3 G Ω0 exla_e3 τ0 Ωc) (ac_N Ω') (ac_U Ω') exla_S3 exla_M3 exla_Θ3 exla_S3
      exla_M3' exla_r3' CHole CHole (la_sd L23 exla_LF L13 pb3 tS3) (tc_S G)
      (<[lF3 := LAfter (MkLTy tS3 l1b3)]> (tc_C G)) A'' N'' (ac_U Ω0) A''' ∅ D''.
Proof.
  destruct (la_package_cfg exla_DD3 [] exla_b3 exla_Θ3 exla_S3 exla_M3 CHole L23 L13 pb3 tS3 exla_e4 tO3
    exla_Θ3 exla_S3 exla_M3' exla_r3' exla_cfg exla_step3)
    as (Lf & c & c' & t & G & Ω & lr & Ω' & Dstep & Ω0 & τ0 & Ωc & N'' & A'' & A''' & D'' & Hw & Hs & _ & Hr & Hc & _ & _ & _ & HM & _ &
        Hsd & HN & Hpkg).
  assert (c = exla_cS 1) as -> by exact (MRes_functional _ _ _ _ exla_M3_unique Hc exla_res_l1).
  unfold exla_M3' in HM. destruct (pick_unique exla_M3 pb3 Lf exla_LF _ _ eq_refl HM) as [-> ->].
  exists (exla_cS 1), (exla_cS 2), t, G, Ω, lr, Ω', Dstep, Ω0, τ0, Ωc, N'', A'', A''', D''.
  split_and!; done.
Qed.
