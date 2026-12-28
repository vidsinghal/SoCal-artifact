(** * lem:name-census: the region case

    One complete theorem application of [lem_name_census] reaching its
    second disjunct: a region that occurs statically at the T-Case
    judgment's input and in a clause, and is not a name of [M], hence occurs
    in every clause, is started by the output's [A] and not by the input's.
    The lem:preservation-ca examples ([Examples.PreservationCA]'s
    [exca_census]) read only the atom conjunct.

    State: [Examples.PreservationCA]'s ([exca_Θ]; [exca_G0], [exca_Ω0] with
    [R_x] unstarted in [A]; the map [exca_M0], with no location at [R_x];
    the store [exca_S]; all fourteen [StoreWF] clauses, [exca_storewf];
    [AOfSort], [exca_sort_A0]). New here: the T-Case derivation
    [excd_nc_tcase] at the scrutinee [L_s^{R_o.(MkBox,1)}], both clauses
    (the [Leaf] clause, and the [Node] clause with [exca_bs]'s binders)
    running [letloc L₂^{R_x} = start R_x P in let q = MkP L₂^{R_x} in
    MkP L_p^{R_y}], output [exca_Ωd] ([A(R_x)] started at [L₂], [N = ∅],
    [U = {L_b, L_p, L₂}]); valid ([excd_nc_valid], from [excd_nc_valid_d2],
    [excd_nc_valid_dp], [excd_nc_valid_tB], [excd_nc_fresh]) and
    clause-complete ([excd_nc_cc]).

    - [excd_nc_region] (complete theorem application): [R_x] occurs in [A]
      ([excd_nc_static]) and in both clauses ([excd_nc_in]) but not in
      [menv_names M] ([excd_nc_notM]), so the first disjunct fails and the
      theorem's second gives, at each clause, [R_x] in every clause,
      [A'(R_x)] started and [A(R_x)] not started. The occurrence and
      non-occurrence facts, [A(R_x) = Unstarted] and [A'(R_x) = Started]
      at [L₂] are computed facts of the state, stated beside the conclusion.

    Labels: no core or component application and no predicate-only check
    here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Admission Results.Admission
  Dynamic Results.Dynamic StoreWF Results.StoreWF Alloc Results.Alloc Resolve Results.Resolve Results.MapFresh
  Results.NameCensus Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing
  Examples.ClaimDescends Examples.ClaimBelowWrapper Examples.PreservationLT Examples.PreservationCA.

(** ** The case: both clauses start [R_x] *)

(** [letloc L₂^{R_x} = start R_x P in let q = MkP L₂^{R_x} in MkP L_p^{R_y}]. *)
Definition excd_nc_eB1 : Expr := ELet exca_q (MkLTy P exca_l2) (EData MkP exca_l2 []) exca_edata.
Definition excd_nc_eB : Expr := ELetLoc exca_l2 (LStart exca_Rx P) excd_nc_eB1.
Definition excd_nc_pats : list Pat := [PClause Leaf [] excd_nc_eB; PClause Node exca_bs excd_nc_eB].

(** The body's intermediate components: after the start, [L₂] pending;
    after [MkP L₂], consumable. The output is [exca_Ωd]. *)
Definition excd_nc_Ωs : AlCtx := MkAlCtx exca_A3 {[exca_lp; exca_l2]} exca_U0.
Definition excd_nc_Ωm : AlCtx := MkAlCtx exca_A3 {[exca_lp]} {[exca_lb; exca_l2]}.

Definition excd_nc_tB (Γ : TEnv) (Σ : LocSet) : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ exca_Θ (MkTyCtx Γ Σ exca_C0) exca_Ω0 excd_nc_eB exca_tp exca_Ωd)))
    [RNode (MkTLabel (RLet excd_nc_Ωm)
        (JExp (MkEJ exca_Θ (MkTyCtx Γ Σ exca_C2) excd_nc_Ωs excd_nc_eB1 exca_tp exca_Ωd)))
      [leaf (RData [] [] []) (MkEJ exca_Θ (MkTyCtx Γ Σ exca_C2) excd_nc_Ωs (EData MkP exca_l2 []) (MkLTy P exca_l2)
         excd_nc_Ωm);
       leaf (RData [] [] []) (MkEJ exca_Θ (MkTyCtx (<[exca_q := MkLTy P exca_l2]> Γ) (Σ ∪ {[exca_l2]}) exca_C2)
         excd_nc_Ωm exca_edata exca_tp exca_Ωd)]].

Definition excd_nc_tcase : rtree TLabel :=
  RNode (MkTLabel (RCase (MkLTy Tree exca_ls))
      (JExp (MkEJ exca_Θ exca_G0 exca_Ω0 (ECase (VLoc exca_ls) excd_nc_pats) exca_tp exca_Ωd)))
    [leaf RConcLoc (MkEJ exca_Θ exca_G0 exca_Ω0 (EVal (VLoc exca_ls)) (MkLTy Tree exca_ls) exca_Ω0);
     RNode (MkTLabel RPattern (JPat (MkPJ exca_Θ (MkLTy Tree exca_ls) exca_G0 exca_Ω0 (PClause Leaf [] excd_nc_eB)
       exca_tp exca_Ωd))) [excd_nc_tB exca_ΓL exca_ΣL];
     RNode (MkTLabel RPattern (JPat (MkPJ exca_Θ (MkLTy Tree exca_ls) exca_G0 exca_Ω0 (PClause Node exca_bs excd_nc_eB)
       exca_tp exca_Ωd))) [excd_nc_tB exca_Γ1 exca_Σ1]].

(** ** Validity *)

Lemma excd_nc_A3_Ry : exca_A3 !! exca_Ry = Some (Started (fam_const DD P exca_Lp)).
Proof. reflexivity. Qed.

Lemma excd_nc_valid_d2 Γ Σ :
  TValid DD [] (leaf (RData [] [] []) (MkEJ exca_Θ (MkTyCtx Γ Σ exca_C2) excd_nc_Ωs (EData MkP exca_l2 [])
    (MkLTy P exca_l2) excd_nc_Ωm)).
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data, excd_nc_Ωs, excd_nc_Ωm. simpl. change (num_factored [] P) with 0. simpl. split_and!.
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
  - eapply notin_fieldlinks_other; [unfold exca_C2; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists exca_L2. split_and!; [done| |set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P exca_L2), exca_L2.
    split_and!; [exact exca_A3_Rx|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_keep exca_Θ exca_A3 exca_Rx P exca_L2); [reflexivity|exact exca_A3_Rx].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. unfold exca_U0. split.
    + set_unfold. intros [-> | ->]; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma excd_nc_valid_dp Γ Σ :
  TValid DD [] (leaf (RData [] [] []) (MkEJ exca_Θ (MkTyCtx Γ Σ exca_C2) excd_nc_Ωm exca_edata exca_tp exca_Ωd)).
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data, excd_nc_Ωm, exca_Ωd, exca_edata, exca_tp. simpl. change (num_factored [] P) with 0. simpl.
  split_and!.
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
  - eapply notin_fieldlinks_other;
      [unfold exca_C2, exca_C0; rewrite lookup_insert_ne by done; by rewrite lookup_singleton|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists exca_Lp. split_and!; [done| |set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P exca_Lp), exca_Lp.
    split_and!; [exact excd_nc_A3_Ry|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_keep exca_Θ exca_A3 exca_Ry P exca_Lp); [reflexivity|exact excd_nc_A3_Ry].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. unfold exca_Utgt. split.
    + set_unfold. intros [[-> | ->] | ->]; [left; split_and!; [by left|intros jj H1 H2; lia|intros a Ha; set_solver]
        |by right|left; split_and!; [by right|intros jj H1 H2; lia|intros a Ha; set_solver]].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma excd_nc_valid_tB Γ Σ : FreshCtx (NAtom exca_L2) (MkTyCtx Γ Σ exca_C0) exca_Ω0 → TValid DD [] (excd_nc_tB Γ Σ).
Proof.
  intros Hf. apply adequacy_Start. split.
  - unfold Rule_Start, exca_Ωd. simpl. split_and!.
    + done.
    + exists P. split_and!; [reflexivity|constructor|]. left. split; [reflexivity|done].
    + reflexivity.
    + exact Hf.
    + unfold exca_N0. set_solver.
    + intros [=].
  - eexists. split_and!; [done| |].
    + apply (adequacy_Let excd_nc_Ωm). eexists _, _.
      split_and!; [done|apply excd_nc_valid_d2|apply excd_nc_valid_dp|eprem|eprem].
    + simpl. unfold exca_Ω0, excd_nc_Ωs. cbn [ac_N ac_U ac_A]. split_and!; try done.
      intros x. split.
      * intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left; unfold exca_N0; set_solver|].
        right. exists []. split; [by apply exca_paths_Rx|done].
      * intros [Hx|(π & Hp & ->)]; [unfold exca_N0 in Hx; set_solver|]. apply exca_paths_Rx in Hp as ->. set_solver.
Qed.

(** [L₂] is fresh at both clauses' contexts (T-LetLoc-Start's premise). *)
Lemma excd_nc_fresh Γ Σ : (Γ = exca_ΓL ∧ Σ = exca_ΣL) ∨ (Γ = exca_Γ1 ∧ Σ = exca_Σ1) →
  FreshCtx (NAtom exca_L2) (MkTyCtx Γ Σ exca_C0) exca_Ω0.
Proof.
  intros HG. unfold FreshCtx, exca_Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
  - apply Fresh_tenv_iff. intros x t Hx.
    destruct HG as [[-> _]|[-> _]]; unfold exca_ΓL, exca_Γ1, bind_vars, exca_bs in Hx; simpl in Hx; map_cases Hx;
      (split; [done|by_decide]).
  - apply Fresh_locset_iff. intros x Hx.
    destruct HG as [[_ ->]|[_ ->]]; unfold exca_ΣL, exca_Σ1, bind_locs, exca_bs, exca_Σ0 in Hx; simpl in Hx;
      set_unfold in Hx; repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
      first [done|by_decide].
  - apply Fresh_cenv_iff. intros l le Hx. unfold exca_C0 in Hx. map_cases Hx. split; by_decide.
  - apply exca_fresh_A. tauto.
  - apply Fresh_locset_iff. intros x Hx. unfold exca_N0 in Hx. set_unfold in Hx. subst. by_decide.
  - apply Fresh_locset_iff. intros x Hx. unfold exca_U0 in Hx. set_unfold in Hx. subst. by_decide.
Qed.

Lemma excd_nc_valid : TValid DD [] excd_nc_tcase.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - eexists. split_and!; [reflexivity| |eprem]. apply adequacy_ConcLoc. split; [|done].
    simpl. split_and!; [done|unfold exca_Σ0; set_solver|exca_tyat|reflexivity].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!; try done.
        -- apply InCtors_Tree_Leaf.
        -- constructor.
        -- constructor.
      * exists (excd_nc_tB exca_ΓL exca_ΣL).
        split_and!; [done|apply excd_nc_valid_tB, excd_nc_fresh; tauto|eprem].
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern, exca_bs. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
        -- apply InCtors_Tree_Node.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; apply exca_fresh_G0; auto.
        -- by_decide.
        -- by_decide.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; done.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; done.
      * exists (excd_nc_tB exca_Γ1 exca_Σ1).
        split_and!; [done|apply excd_nc_valid_tB, excd_nc_fresh; tauto|eprem].
Qed.

Lemma excd_nc_cc : ClauseComplete excd_nc_tcase.
Proof.
  unfold excd_nc_tcase, excd_nc_tB, leaf.
  apply ClauseComplete_node. split; [intros n [= <-]; lia|].
  repeat (lazymatch goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split; [intros ? Hn; discriminate Hn|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end).
Qed.

(** ** The census at [R_x] *)

Lemma excd_nc_static : StaticOcc exca_G0 exca_Ω0 (NRegion exca_Rx).
Proof. right; right; right; left. exists exca_Rx, Unstarted. split; [reflexivity|by left]. Qed.

Lemma excd_nc_notM : NRegion exca_Rx ∉ menv_names exca_M0.
Proof. intros (l & c & Hl & Hn)%elem_of_menv_names. unfold exca_M0 in Hl. map_cases Hl; revert Hn; by_decide. Qed.

Lemma excd_nc_in j p : excd_nc_pats !! j = Some p → NRegion exca_Rx ∈ pat_names p.
Proof.
  intros Hp. destruct j as [|[|j]]; simpl in Hp; simplify_eq; apply elem_of_list_In; simpl;
    repeat (first [left; reflexivity|right]).
Qed.

(** lem:name-census at [excd_nc_tcase] (complete theorem application): the
    first disjunct fails at [R_x] ([excd_nc_notM]), so the conclusion is the
    second, read at each clause. *)
Example excd_nc_region :
  StaticOcc exca_G0 exca_Ω0 (NRegion exca_Rx) ∧ NRegion exca_Rx ∉ menv_names exca_M0 ∧
  exca_A0 !! exca_Rx = Some Unstarted ∧ exca_A3 !! exca_Rx = Some (Started (fam_const DD P exca_L2)) ∧
  ∀ j p, excd_nc_pats !! j = Some p →
    NRegion exca_Rx ∈ pat_names p ∧
    (∀ i q, excd_nc_pats !! i = Some q → NRegion exca_Rx ∈ pat_names q) ∧
    (∃ g, ac_A exca_Ωd !! exca_Rx = Some (Started g)) ∧ ¬ ∃ f, ac_A exca_Ω0 !! exca_Rx = Some (Started f).
Proof.
  split_and!; [exact excd_nc_static|exact excd_nc_notM|reflexivity|exact exca_A3_Rx|].
  intros j p Hp. split; [exact (excd_nc_in j p Hp)|].
  assert (HΓ : ∀ y s, tc_G exca_G0 !! y = Some s → lty_loc s ∈ tc_S exca_G0).
  { intros y s Hy. cbn in Hy. by rewrite lookup_empty in Hy. }
  destruct (proj2 (lem_name_census DD [] excd_nc_tcase exca_Θ exca_G0 exca_Ω0 (VLoc exca_ls) excd_nc_pats exca_tp
    exca_Ωd exca_M0 exca_S excd_nc_valid excd_nc_cc eq_refl exca_storewf exca_sort_A0 HΓ j p Hp)
    exca_Rx excd_nc_static (excd_nc_in j p Hp)) as [Hm|H]; [by apply excd_nc_notM in Hm|exact H].
Qed.
