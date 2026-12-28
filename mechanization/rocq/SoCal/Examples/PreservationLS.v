(** * lem:preservation-ls: examples

    One typed instance, run through [lem_preservation_ls] at an actual
    D-LetLoc-Start [BasicStep], every [PresHyps] field discharged (no
    [CfgWF] is assumed). Labels: "complete theorem application" means the
    conclusion is read off [lem_preservation_ls] applied to that step;
    "step relation" means only [BasicStep]/[FreshForTransition] are read.

    The pre-state extends [Examples.PreservationLV]'s:
    [Θ = {R_b ↦ Tree, R₂ ↦ P, R_P ↦ P, R_T ↦ Tree}],
    [S = [(R_b.ε[0], Leaf)]], [M = {L_b^{R_b} ↦ ⟨0⟩(⟨0⟩), L_P^{R_P} ↦ ⟨0⟩}],
    [Σ = {L_b^{R_b}}], [C = {L_P^{R_P} ↦ start R_P P}],
    [A = {R₂ ↦ φ, R_P ↦ L_P const, R_T ↦ φ}], [N = {L_P^{R_P}}],
    [U = {L_b^{R_b}}]. Its store well-formedness ([exls_swf]) is not
    re-proved clause by clause: [exlv_storewf] at [Θ_LV], [StoreWF_cov]
    (lem:world-weaken's runtime part) to [Θ], [lem_inert_restore] to add
    [R_P, R_T ↦ φ], and [storewf_start] for the earlier [start R_P].

    The redex [e = letloc L_T^{R_T} = start R_T Tree in
    let y : Tree@L_T^{R_T} = Leaf L_T^{R_T} in let q : P@L_P^{R_P} =
    MkP L_P^{R_P} in L_b^{R_b}] stands under
    [E₃ = let z : tT = □ in letloc L₂^{R₂} = start R₂ in let q = MkP L₂^{R₂} in z]
    with [Q = {R₉}]; the step picks [L_f = LF], [c = ⟨0⟩(⟨0⟩)].

    - [exls_main] (complete theorem application; items 1, 2, 4, 6):
      the family [L_f const] is defined exactly on [paths(Tree) = {ε, (Node,1)}],
      [(Node,1)] the factored [P] descendant; the root resolves to [c] and
      the strict descendant [L_f^{R_T.(Node,1)}] to [⟨0⟩], index 0
      ([start_mres_desc]). [S] is unchanged (its [Leaf] in [R_b]), [M]'s old
      keys and resolutions stay, and [N'' = {L_P^{R_P}, L_f^{R_T}, L_f^{R_T.(Node,1)}}]
      keeps the old member. With [N_tgt = {L₂^{R₂}}], [ρN_tgt = N_tgt] and
      the package's rp:settled gives [N'' ∩ ρN_tgt = ∅], both nonempty. The
      reduct [let y : Tree@L_f^{R_T} = Leaf L_f^{R_T} in …] names [L_f] and
      not [L_T].
    - [exls_rooted_general] (complete theorem hypotheses; item 3): [Q ≠ ∅],
      [E₃ ≠ □], [R₉] restored at the root input only, [PresHyps] and the step.
      [N_tgt] is the pending set the outer continuation's T-Let reads; the
      root's own output pending set is [∅].
    - [exls_context_fresh] (step relation; item 5): [L₂] occurs only in
      [E₃]: it is no [FreshForTransition] pick and no step of the redex binds
      it; [LF] is a pick. The theorem's second target condition is
      discharged at the actual step ([exls_tgt_Lf]).

    Gaps. A nonempty [N_tgt] cannot be a rooted root's own output pending
    set: only T-LetLoc-Start adds pending locations, on its bound atom,
    which lem:bound-not-pending keeps out of a clause-complete output, and
    [DischargedOutright] makes the root's input and output disjoint, so the
    root's output [N] is [∅] (an argument from the rules' shapes, not
    mechanized here). [N_tgt] is the theorem's
    free parameter, instantiated by a pending set occurring inside [D_root].
    No [CfgWF] instance ([ls_package_cfg]) is built. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Subst Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc Admission Results.Admission
  Rename Dynamic Results.Dynamic StoreWF Results.StoreWF Package Prepare Results.Prepare
  Results.Restriction Results.InertRestore Results.InertWeaken Results.Rooted Results.DAppCensus Results.PreservationLV
  AtomMap Results.AtomMap Results.WorldWeaken Results.OutputAtoms Results.MapFresh Results.LSBridge Results.StoreStart Results.PreservationLS
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission
  Examples.PreservationLV.

(** ** The pre-state *)

Notation RT := (MkRegion 401).
Notation LT := (MkAtom 401).
Notation RP := (MkRegion 402).
Notation LP := (MkAtom 402).
Notation LF := (MkAtom 410).
Notation yT := (MkVar 401).
Notation qP := (MkVar 402).
Notation lT := (MkLoc LT (MkPos RT [])).
Notation lTN := (MkLoc LT (MkPos RT [κN1])).
Notation lP := (MkLoc LP (MkPos RP [])).

Definition exls_Θ : Theta := <[RT := Tree]> (<[RP := P]> exlv_Θ).
Definition exls_A0 : AEnv := <[RT := Unstarted]> (<[RP := Unstarted]> exlv_A2).
Definition exls_A : AEnv := <[RP := Started (fam_const DD P LP)]> exls_A0.
Definition exls_C : CEnv := <[lP := LStart RP P]> ∅.
Definition exls_N : LocSet := {[lP]}.
Definition exls_M : MEnv := <[lP := cP 0]> exlv_M.

Lemma exls_ext : ThetaExt exlv_Θ exls_Θ.
Proof.
  intros R τ H. unfold exls_Θ. assert (R ≠ RT ∧ R ≠ RP) as [H1 H2].
  { unfold exlv_Θ in H. split; intros ->; revert H; by_decide. }
  by rewrite !lookup_insert_ne by congruence.
Qed.

Lemma exls_mcov : MCov exlv_Θ exlv_M.
Proof. intros l c Hl. rewrite (exlv_keys l c Hl). by eexists. Qed.

Lemma exls_acov : ACov exlv_Θ exlv_A2.
Proof. intros R s H. unfold exlv_A2 in H. apply lookup_singleton_Some in H as [<- _]. by eexists. Qed.

Lemma exls_restore : a_restore {[RP; RT]} exlv_A2 = exls_A0.
Proof.
  apply map_eq. intros R. unfold exls_A0. destruct (decide (R = RT)) as [->|H1].
  - rewrite lookup_insert. apply a_restore_new; [reflexivity|set_solver].
  - rewrite lookup_insert_ne by done. destruct (decide (R = RP)) as [->|H2].
    + rewrite lookup_insert. apply a_restore_new; [reflexivity|set_solver].
    + rewrite lookup_insert_ne by done. apply a_restore_out. set_solver.
Qed.

Lemma exls_keys0 l c : exlv_M !! l = Some c → l = lr Lb.
Proof. intros Hl. unfold exlv_M in Hl. by apply lookup_singleton_Some in Hl as [<- _]. Qed.

Lemma exls_swf0 : StoreWF DD exls_Θ exlv_Σ ∅ exls_A0 ∅ exlv_U exlv_M exlv_S.
Proof.
  rewrite <-exls_restore. apply (lem_inert_restore DD exls_Θ); [exact DD_wf| | | |].
  - apply (proj2 (WLog_cov DD exlv_Θ exls_Θ exls_ext exlv_M exls_mcov exlv_S)). exact exlv_wlog.
  - apply (proj2 (StoreWF_cov DD exlv_Θ exls_Θ exls_ext exlv_M exls_mcov exlv_A2 exls_acov exlv_S _ _ _ _)).
    apply exlv_storewf, exlv_AOk_A2.
  - intros R HR. set_unfold in HR. by destruct HR as [-> | ->].
  - intros R HR Lx π _ (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply exlv_keys in HM. set_unfold in HR.
    destruct HR as [-> | ->]; discriminate HM.
Qed.

Lemma exls_wlog0 : WLog (AllocPos DD exls_Θ exlv_M) exlv_S.
Proof. apply (proj2 (WLog_cov DD exlv_Θ exls_Θ exls_ext exlv_M exls_mcov exlv_S)). exact exlv_wlog. Qed.

Lemma exls_LP_M0 : NAtom LP ∉ menv_names exlv_M.
Proof. rewrite exlv_menv_names. set_solver. Qed.

Lemma exls_ΘRP : exls_Θ !! RP = Some P.
Proof. reflexivity. Qed.

Lemma exls_ΘRT : exls_Θ !! RT = Some Tree.
Proof. reflexivity. Qed.

Lemma exls_paths_P R π : exls_Θ !! R = Some P → PathsReg DD exls_Θ R π ↔ π = [].
Proof.
  intros HR. split.
  - intros (τR & HR' & Hp). rewrite HR in HR'. injection HR' as <-. by apply paths_P.
  - intros ->. exists P. split; [done|constructor].
Qed.

(** The pre-state's store well-formedness: [R_P] started at [L_P]. *)
Theorem exls_swf : StoreWF DD exls_Θ exlv_Σ exls_C exls_A exls_N exlv_U exls_M exlv_S.
Proof.
  apply (storewf_start exlv_Σ ∅ exls_A0 ∅ exlv_U exlv_M exlv_S LP RP P (cP 0) exls_N exls_wlog0 exls_swf0).
  - reflexivity.
  - reflexivity.
  - exact zero_P.
  - exact exls_LP_M0.
  - unfold exlv_Σ. rewrite locset_names_singleton. set_solver.
  - change (cenv_names ∅) with (@nil Name). set_solver.
  - intros (R & s & HR & Ho). unfold exls_A0, exlv_A2 in HR.
    apply lookup_insert_Some in HR as [[_ <-]|[_ HR]]; [by destruct Ho as [[=]|Ho]|].
    apply lookup_insert_Some in HR as [[_ <-]|[_ HR]]; [by destruct Ho as [[=]|Ho]|].
    apply lookup_singleton_Some in HR as [_ <-]. by destruct Ho as [[=]|Ho].
  - by apply locset_names_empty.
  - unfold exlv_U. rewrite locset_names_singleton. set_solver.
  - intros x. unfold exls_N. rewrite elem_of_singleton. split.
    + intros ->. right. exists []. split; [by apply exls_paths_P|done].
    + intros [Hx|(π & Hp & ->)]; [set_solver|]. apply exls_paths_P in Hp as ->; [done|reflexivity].
Qed.

Lemma exls_wlog : WLog (AllocPos DD exls_Θ exls_M) exlv_S.
Proof. apply start_wlog; [exact exls_LP_M0|exact exls_wlog0]. Qed.

Lemma exls_mwf : MWF DD exls_Θ exls_M.
Proof.
  apply start_mwf with (τ := P); [|reflexivity|exact zero_P|exact exls_LP_M0].
  apply (proj2 (MWF_cov DD exlv_Θ exls_Θ exls_ext exlv_M exls_mcov)). exact exlv_mwf.
Qed.

(** ** The redex and its derivation *)

Definition exls_G : TyCtx := MkTyCtx ∅ exlv_Σ exls_C.
Definition exls_Ω : AlCtx := MkAlCtx exls_A exls_N exlv_U.
Definition exls_k2 : Expr := ELet qP (MkLTy P lP) (EData MkP lP []) (EVal (VLoc (lr Lb))).
Definition exls_k : Expr := ELet yT (MkLTy Tree lT) (EData Leaf lT []) exls_k2.
Definition exls_e : Expr := ELetLoc lT (LStart RT Tree) exls_k.

Definition exls_CT : CEnv := <[lT := LStart RT Tree]> exls_C.
Definition exls_AS : AEnv := <[RT := Started (fam_const DD Tree LT)]> exls_A.
Definition exls_NS : LocSet := {[lP; lT; lTN]}.
Definition exls_U1 : LocSet := exlv_U ∪ {[lT]}.
Definition exls_U2 : LocSet := exls_U1 ∪ {[lP]}.
Definition exls_GS : TyCtx := MkTyCtx ∅ exlv_Σ exls_CT.
Definition exls_ΩS : AlCtx := MkAlCtx exls_AS exls_NS exlv_U.
Definition exls_Ω1 : AlCtx := MkAlCtx exls_AS exls_N exls_U1.
Definition exls_Ω2 : AlCtx := MkAlCtx exls_AS ∅ exls_U2.
Definition exls_G2 : TyCtx := MkTyCtx (<[yT := MkLTy Tree lT]> ∅) (exlv_Σ ∪ {[lT]}) exls_CT.
Definition exls_G3 : TyCtx :=
  MkTyCtx (<[qP := MkLTy P lP]> (<[yT := MkLTy Tree lT]> ∅)) (exlv_Σ ∪ {[lT]} ∪ {[lP]}) exls_CT.

Definition exls_tleaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exls_Θ exls_GS exls_ΩS (EData Leaf lT []) (MkLTy Tree lT) exls_Ω1).
Definition exls_tmkp : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exls_Θ exls_G2 exls_Ω1 (EData MkP lP []) (MkLTy P lP) exls_Ω2).
Definition exls_tval : rtree TLabel := leaf RConcLoc (MkEJ exls_Θ exls_G3 exls_Ω2 (EVal (VLoc (lr Lb))) tT exls_Ω2).
Definition exls_tlet2 : rtree TLabel :=
  RNode (MkTLabel (RLet exls_Ω2) (JExp (MkEJ exls_Θ exls_G2 exls_Ω1 exls_k2 tT exls_Ω2))) [exls_tmkp; exls_tval].
Definition exls_tlet1 : rtree TLabel :=
  RNode (MkTLabel (RLet exls_Ω1) (JExp (MkEJ exls_Θ exls_GS exls_ΩS exls_k tT exls_Ω2))) [exls_tleaf; exls_tlet2].
Definition exls_tstep : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ exls_Θ exls_G exls_Ω exls_e tT exls_Ω2))) [exls_tlet1].

Lemma exls_paths_T π : PathsReg DD exls_Θ RT π ↔ π = [] ∨ π = [κN1].
Proof.
  split.
  - intros (τR & HR & Hp). injection HR as <-. by apply paths_Tree.
  - intros Hp. exists Tree. split; [reflexivity|]. by apply paths_Tree.
Qed.

(** A descent at the root of a constant family keeps it, pointwise. *)
Lemma exls_desc_keep Θ A Rr τ La :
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

Lemma exls_AS_RT : exls_AS !! RT = Some (Started (fam_const DD Tree LT)).
Proof. unfold exls_AS. by rewrite lookup_insert. Qed.

Lemma exls_AS_RP : exls_AS !! RP = Some (Started (fam_const DD P LP)).
Proof. reflexivity. Qed.

Lemma exls_valid_tleaf : TValid DD [] exls_tleaf.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - eexists. split; [reflexivity|constructor].
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold exls_NS. set_solver.
  - eapply notin_fieldlinks_other; [unfold exls_CT; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. unfold exls_NS in Hin. set_unfold in Hin.
    assert (Lx = LT) as -> by (destruct Hin as [[H|H]|H]; inversion H; done).
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists LT. split_and!; [done| |unfold exls_NS; set_solver].
    exists Tree. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD Tree LT), LT.
    split_and!; [exact exls_AS_RT|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exls_desc_keep exls_Θ exls_AS RT Tree LT); [reflexivity|exact exls_AS_RT].
  - intros x. unfold exls_N, exls_NS. split.
    + intros ->%elem_of_singleton. split; [set_solver|]. split; [intros [=]; done|]. split; [intros a Ha; set_solver|].
      intros (K' & j' & π' & _ & _ & He). injection He as HL _. done.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold exls_U1. split.
    + intros [Hx| ->%elem_of_singleton]%elem_of_union; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exls_valid_tmkp : TValid DD [] exls_tmkp.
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
  - unfold exls_N. set_solver.
  - eapply notin_fieldlinks_other; [unfold exls_CT, exls_C; rewrite lookup_insert_ne by done; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists LP. split_and!; [done| |unfold exls_N; set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P LP), LP.
    split_and!; [exact exls_AS_RP|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exls_desc_keep exls_Θ exls_AS RP P LP); [reflexivity|exact exls_AS_RP].
  - intros x. unfold exls_N. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. unfold exls_U2. split.
    + intros [Hx| ->%elem_of_singleton]%elem_of_union; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exls_valid_tlet2 : TValid DD [] exls_tlet2.
Proof.
  unfold exls_tlet2, exls_G2, exls_k2. apply adequacy_Let. eexists _, _. split_and!; [done|exact exls_valid_tmkp| |eprem|eprem].
  unfold exls_tval, exls_G3. exlv_loc.
Qed.

Lemma exls_valid_tlet1 : TValid DD [] exls_tlet1.
Proof.
  unfold exls_tlet1, exls_GS, exls_k. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exls_valid_tleaf|exact exls_valid_tlet2|eprem|eprem].
Qed.

Lemma exls_AFresh_LT : AFresh (NAtom LT) exls_A.
Proof.
  apply AFresh_atom. intros r f π L' HA Hf. unfold exls_A, exls_A0, exlv_A2 in HA.
  apply lookup_insert_Some in HA as [[_ [= <-]]|[_ HA]]; [apply fam_const_Some in Hf as [-> _]; done|].
  apply lookup_insert_Some in HA as [[_ [=]]|[_ HA]].
  apply lookup_insert_Some in HA as [[_ [=]]|[_ HA]].
  by apply lookup_singleton_Some in HA as [_ [=]].
Qed.

Ltac exls_fresh_set := apply Fresh_locset_iff; intros ?x ?Hx;
  unfold exlv_Σ, exlv_U, exls_N, exls_NS, exls_U1, exls_U2 in *; set_unfold in Hx;
  repeat match goal with H : _ ∨ _ |- _ => destruct H end; subst; first [done|by_decide].

Lemma exls_valid_tstep : TValid DD [] exls_tstep.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + exists Tree. split_and!; [reflexivity|constructor|]. left. split; [reflexivity|done].
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exls_G exls_Ω].
      split_and!; [apply Fresh_tenv_iff; intros x t Hx; by rewrite lookup_empty in Hx|exls_fresh_set|
        apply Fresh_cenv_iff; intros l le Hx; unfold exls_C in Hx; map_cases Hx; split; by_decide|
        exact exls_AFresh_LT|exls_fresh_set|exls_fresh_set].
    + set_solver.
    + intros [=].
  - exists exls_tlet1. split_and!; [done|exact exls_valid_tlet1|]. simpl. split_and!; try done.
    + intros x. unfold exls_NS, exls_N. split.
      * intros Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [by left|right; exists []|right; exists [κN1]];
          (split; [apply exls_paths_T; by (left + right)|done]).
      * intros [Hx|(π & Hp%exls_paths_T & ->)]; [set_solver|]. destruct Hp as [->| ->]; set_solver.
Qed.

Lemma exls_cc_tstep : ClauseComplete exls_tstep.
Proof. unfold exls_tstep, exls_tlet1, exls_tlet2, exls_tleaf, exls_tmkp, exls_tval, leaf. exlv_cc_tac. Qed.

(** ** Names, containment and adequacy at the pre-state *)

Definition exls_names : list Name := [NAtom Lb; NRegion Rb; NAtom LP; NRegion RP; NRegion exlv_R2; NRegion RT].

Lemma exls_static_names a : StaticOcc exls_G exls_Ω a → a ∈ exls_names.
Proof.
  unfold exls_names, StaticOcc, exls_G, exls_Ω. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply (proj1 (locset_names_singleton a (lr Lb))) in H. unfold loc_names, pos_names in H. simpl in H.
    apply elem_of_cons in H as [->|H]; [set_solver|]. apply elem_of_list_singleton in H as ->. set_solver.
  - unfold exls_C in H. apply cenv_names_insert in H as [H|[H|H]]; [cbn in H; set_solver|cbn in H; set_solver|].
    change (cenv_names ∅) with (@nil Name) in H. set_solver.
  - destruct H as (R & s & HR & [->|Ho]); unfold exls_A, exls_A0, exlv_A2 in HR.
    + apply lookup_insert_Some in HR as [[<- _]|[_ HR]]; [set_solver|].
      apply lookup_insert_Some in HR as [[<- _]|[_ HR]]; [set_solver|].
      apply lookup_insert_Some in HR as [[<- _]|[_ HR]]; [set_solver|].
      apply lookup_singleton_Some in HR as [<- _]. set_solver.
    + apply lookup_insert_Some in HR as [[_ <-]|[_ HR]].
      * destruct Ho as (π & L & Hf & ->). apply fam_const_Some in Hf as [-> _]. set_solver.
      * apply lookup_insert_Some in HR as [[_ <-]|[_ HR]]; [done|].
        apply lookup_insert_Some in HR as [[_ <-]|[_ HR]]; [done|].
        by apply lookup_singleton_Some in HR as [_ <-].
  - apply (proj1 (locset_names_singleton a lP)) in H. unfold loc_names, pos_names in H. simpl in H.
    apply elem_of_cons in H as [->|H]; [set_solver|]. apply elem_of_list_singleton in H as ->. set_solver.
  - apply (proj1 (locset_names_singleton a (lr Lb))) in H. unfold loc_names, pos_names in H. simpl in H.
    apply elem_of_cons in H as [->|H]; [set_solver|]. apply elem_of_list_singleton in H as ->. set_solver.
Qed.

Lemma exls_menv_names a : a ∈ menv_names exls_M → a ∈ [NAtom Lb; NRegion Rb; NAtom LP; NRegion RP].
Proof.
  intros (l & c & Hl & Ha)%elem_of_menv_names. unfold exls_M, exlv_M in Hl.
  apply lookup_insert_Some in Hl as [[<- _]|[_ Hl]]; [cbn in Ha; set_solver|].
  apply lookup_singleton_Some in Hl as [<- _]. cbn in Ha. set_solver.
Qed.

Lemma exls_menv_names_in a : a ∈ [NAtom Lb; NRegion Rb; NAtom LP; NRegion RP] → a ∈ menv_names exls_M.
Proof.
  intros Ha. apply elem_of_menv_names. set_unfold in Ha.
  destruct Ha as [->|[->|[->|[->|[]]]]]; [exists (lr Lb), (cTree 0 0)|exists (lr Lb), (cTree 0 0)|exists lP, (cP 0)|
    exists lP, (cP 0)]; (split; [reflexivity|cbn; set_solver]).
Qed.

(** def:grounded at the pre-state, for a whole expression naming [R₂] and [R_T]. *)
Lemma exls_grounded e : NRegion exlv_R2 ∈ expr_names e → NRegion RT ∈ expr_names e →
  Grounded exls_G exls_Ω exls_M e [].
Proof.
  intros H2 HT a _ Ho. apply exls_static_names in Ho. rewrite !elem_of_app.
  unfold exls_names in Ho. set_unfold in Ho.
  destruct Ho as [->|[->|[->|[->|[->|[->|[]]]]]]]; try (left; apply exls_menv_names_in; set_solver); by right; left.
Qed.

Lemma exls_frame_regions e R :
  af_occ (judg_frame exls_G exls_Ω None (Some e) exlv_S exls_M [] (Some bN)) R →
  R = Rb ∨ R = exlv_R2 ∨ R = RP ∨ R = RT.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exls_static_names in Hs. unfold exls_names in Hs. set_unfold in Hs.
    destruct Hs as [[=]|[[= ->]|[[=]|[[= ->]|[[= ->]|[[= ->]|[]]]]]]]; tauto.
  - cbn in Hs. apply elem_of_list_singleton in Hs. injection Hs as ->. by left.
  - apply exls_menv_names in Hm. set_unfold in Hm. destruct Hm as [[=]|[[= ->]|[[=]|[[= ->]|[]]]]]; tauto.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exls_adequate e : ExprAdq DD exls_Θ e →
  Adequate DD exls_Θ (judg_frame exls_G exls_Ω None (Some e) exlv_S exls_M [] (Some bN)).
Proof.
  intros He. split_and!.
  - intros R HR. destruct (exls_frame_regions e R HR) as [-> |[-> |[-> | ->]]]; by eexists.
  - intros b [= <-]. by eexists.
  - by apply Forall_singleton.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exls_G in HR. cbn [tc_C] in HR. unfold exls_C in HR.
    apply cenv_starts_insert in HR as [HR|HR].
    + cbn in HR. apply elem_of_list_singleton in HR. by injection HR as -> ->.
    + change (cenv_starts ∅) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exls_G in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold exls_C in Hl. apply lookup_insert_Some in Hl as [[_ <-]|[_ Hl]]; [cbn in Ht; by apply elem_of_nil in Ht|].
    by rewrite lookup_empty in Hl.
  - intros R HR. destruct (exls_frame_regions e R HR) as [-> |[-> |[-> | ->]]].
    + exists Tree. split; [reflexivity|exact exlv_declared_Tree].
    + exists P. split; [reflexivity|exact exlv_declared_P].
    + exists P. split; [reflexivity|exact exlv_declared_P].
    + exists Tree. split; [reflexivity|exact exlv_declared_Tree].
  - intros b [= <-]. exact exlv_declared_Tree.
Qed.

Lemma exls_adq_e : ExprAdq DD exls_Θ exls_e.
Proof.
  assert (HP : ∀ l, exls_Θ !! pos_region (loc_pos l) = Some P → LocAdq DD exls_Θ l)
    by (intros l H; exists P; split; [done|exact exlv_declared_P]).
  assert (HT : ∀ l, exls_Θ !! pos_region (loc_pos l) = Some Tree → LocAdq DD exls_Θ l)
    by (intros l H; exists Tree; split; [done|exact exlv_declared_Tree]).
  cbn. split_and!; try (apply HT; reflexivity); try (apply HP; reflexivity); try apply Forall_nil_2;
    try reflexivity; try exact exlv_declared_Tree.
  - split; [apply HT; reflexivity|]. exists Tree. split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity].
  - split; [apply HP; reflexivity|]. exists P. split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity].
Qed.

Lemma exls_wfinv : WfInv DD [] bN exls_Θ exls_G exls_Ω exls_M exlv_S exls_e.
Proof. split_and!; [exact exls_wlog|exact DD_wf|exact exls_swf|apply exls_adequate, exls_adq_e]. Qed.

(** ** The root: [D_step] under [E₃ = let z : tT = □ in letloc L₂^{R₂} = start R₂ in
    let q = MkP L₂^{R₂} in z], [Q = {R₉}] *)

Definition exls_C2 : CEnv := <[exlv_l2 := LStart exlv_R2 P]> exls_C.
Definition exls_Gc : TyCtx := MkTyCtx (<[exlv_z := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) exls_C.
Definition exls_Gc' : TyCtx := MkTyCtx (<[exlv_z := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) exls_C2.
Definition exls_A3 : AEnv := <[exlv_R2 := Started (fam_const DD P exlv_L2)]> exls_AS.
Definition exls_Ωs : AlCtx := MkAlCtx exls_A3 {[exlv_l2]} exls_U2.
Definition exls_Ωd : AlCtx := MkAlCtx exls_A3 ∅ (exls_U2 ∪ {[exlv_l2]}).

Definition exls_tdata : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exls_Θ exls_Gc' exls_Ωs (EData MkP exlv_l2 []) (MkLTy P exlv_l2) exls_Ωd).
Definition exls_tlk : rtree TLabel :=
  RNode (MkTLabel (RLet exls_Ωd) (JExp (MkEJ exls_Θ exls_Gc' exls_Ωs
      (ELet exlv_q (MkLTy P exlv_l2) (EData MkP exlv_l2 []) (EVal (VVar exlv_z))) tT exls_Ωd)))
    [exls_tdata;
     leaf RVar (MkEJ exls_Θ (MkTyCtx (<[exlv_q := MkLTy P exlv_l2]> (<[exlv_z := tT]> ∅))
       (exlv_Σ ∪ {[lr Lb]} ∪ {[exlv_l2]}) exls_C2) exls_Ωd (EVal (VVar exlv_z)) tT exls_Ωd)].
Definition exls_tk : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ exls_Θ exls_Gc exls_Ω2 exlv_k3 tT exls_Ωd))) [exls_tlk].
Definition exls_troot : rtree TLabel :=
  RNode (MkTLabel (RLet exls_Ω2) (JExp (MkEJ exls_Θ exls_G exls_Ω (fill exlv_E3 exls_e) tT exls_Ωd)))
    [exls_tstep; exls_tk].

Lemma exls_A3_R2 : exls_A3 !! exlv_R2 = Some (Started (fam_const DD P exlv_L2)).
Proof. unfold exls_A3. by rewrite lookup_insert. Qed.

Lemma exls_valid_tdata : TValid DD [] exls_tdata.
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
  - eapply notin_fieldlinks_other; [unfold exls_C2; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists exlv_L2. split_and!; [done| |set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P exlv_L2), exlv_L2.
    split_and!; [exact exls_A3_R2|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exls_desc_keep exls_Θ exls_A3 exlv_R2 P exlv_L2); [reflexivity|exact exls_A3_R2].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split.
    + intros [Hx| ->%elem_of_singleton]%elem_of_union; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exls_AFresh_L2 : AFresh (NAtom exlv_L2) exls_AS.
Proof.
  apply AFresh_atom. intros r f π L' HA Hf. unfold exls_AS, exls_A, exls_A0, exlv_A2 in HA.
  apply lookup_insert_Some in HA as [[_ [= <-]]|[_ HA]]; [apply fam_const_Some in Hf as [-> _]; done|].
  apply lookup_insert_Some in HA as [[_ [= <-]]|[_ HA]]; [apply fam_const_Some in Hf as [-> _]; done|].
  apply lookup_insert_Some in HA as [[_ [=]]|[_ HA]].
  apply lookup_insert_Some in HA as [[_ [=]]|[_ HA]].
  by apply lookup_singleton_Some in HA as [_ [=]].
Qed.

Lemma exls_valid_tk : TValid DD [] exls_tk.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + exists P. split_and!; [reflexivity|constructor|]. left. split; [reflexivity|done].
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exls_Gc exls_Ω2].
      split_and!; [apply Fresh_tenv_iff; intros x t Hx; map_cases Hx; split; [done|by_decide]|exls_fresh_set|
        apply Fresh_cenv_iff; intros l le Hx; unfold exls_C in Hx; map_cases Hx; split; by_decide|
        exact exls_AFresh_L2|exls_fresh_set|exls_fresh_set].
    + set_solver.
    + intros [=].
  - exists exls_tlk. split_and!; [done| |].
    + unfold exls_tlk. apply adequacy_Let. eexists _, _. split_and!; [done|exact exls_valid_tdata|exlv_var|eprem|eprem].
    + simpl. split_and!; try done.
      intros x. split.
      * intros ->%elem_of_singleton. right. exists []. split; [by apply exls_paths_P|done].
      * intros [Hx|(π & Hp & ->)]; [set_solver|]. apply exls_paths_P in Hp as ->; [set_solver|reflexivity].
Qed.

Lemma exls_fill : fill exlv_E3 exls_e = ELet exlv_z tT exls_e exlv_k3.
Proof. reflexivity. Qed.

Lemma exls_valid_troot : TValid DD [] exls_troot.
Proof.
  unfold exls_troot, exls_G. rewrite exls_fill. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exls_valid_tstep|exact exls_valid_tk|eprem|eprem].
Qed.

Lemma exls_cc_troot : ClauseComplete exls_troot.
Proof.
  unfold exls_troot, exls_tstep, exls_tlet1, exls_tlet2, exls_tleaf, exls_tmkp, exls_tval, exls_tk, exls_tlk,
    exls_tdata, leaf. exlv_cc_tac.
Qed.

Definition exls_Droot : rtree TLabel := rq_tree exlv_Q exls_troot.
Definition exls_D0 : rtree TLabel := rq_tree exlv_Q exls_tstep.

Lemma exls_drop9 A : A !! exlv_R9 = None → a_drop exlv_Q A = A.
Proof.
  intros H. apply map_eq. intros R. rewrite a_drop_lookup. destruct (decide (R ∈ exlv_Q)) as [HR|]; [|done].
  unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. by rewrite H.
Qed.

Lemma exls_rs_tstep : rs_tree exlv_Q exls_tstep = exls_tstep.
Proof.
  unfold exls_tstep, exls_tlet1, exls_tlet2, exls_tleaf, exls_tmkp, exls_tval, leaf.
  repeat (rewrite !rs_tree_node; cbn [fmap list_fmap]).
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al, exls_Ω, exls_ΩS, exls_Ω1, exls_Ω2. cbn [ac_A ac_N ac_U].
  repeat (rewrite exls_drop9 by reflexivity). reflexivity.
Qed.

Lemma exls_subj_tstep : SubjAvoid exlv_Q (tconcl exls_tstep).
Proof. intros R HR Hin. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. revert Hin. by_decide. Qed.

Lemma exls_subj_root : SubjAvoid exlv_Q (tconcl exls_troot).
Proof. intros R HR Hin. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. revert Hin. by_decide. Qed.

Lemma exls_valid_D0 : TValid DD [] exls_D0.
Proof. apply TValid_rq; [exact exls_valid_tstep|exact exls_subj_tstep]. Qed.

Lemma exls_valid_Droot : TValid DD [] exls_Droot.
Proof. apply TValid_rq; [exact exls_valid_troot|exact exls_subj_root]. Qed.

Lemma exls_unresolved Θ : Unresolved DD Θ exls_M exlv_R9.
Proof.
  intros L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). unfold exls_M in HM.
  apply lookup_insert_Some in HM as [[[=] _]|[_ HM]]. apply exlv_keys in HM. discriminate HM.
Qed.

Lemma exls_inert : InertJ exlv_R9 (tconcl exls_D0).
Proof.
  cbn [exls_D0 tconcl rq_tree tmap rlabel rq_lab lconcl exls_tstep rq_judg InertJ]. unfold AlInert, CtxInert, rq_al.
  unfold exls_Ω, exls_G. cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region tT]. split_and!.
  - apply a_restore_new; [reflexivity|set_solver].
  - intros l Hl. unfold exls_N in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - intros l Hl. unfold exlv_U in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - by_decide.
  - intros x s Hx. by rewrite lookup_empty in Hx.
  - intros l Hl. unfold exlv_Σ in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - intros k le Hk. unfold exls_C in Hk. map_cases Hk. split; discriminate.
  - discriminate.
Qed.

Lemma exls_restriction : InertRestriction DD [] exlv_Q exls_M exls_tstep exls_D0.
Proof.
  split_and!.
  - exact exls_valid_D0.
  - by eexists.
  - intros R HR. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. split; [exact exls_inert|apply exls_unresolved].
  - unfold exls_D0. rewrite rs_rq_tree, exls_rs_tstep. apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exls_root_j :
  ∃ j, tconcl exls_Droot = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. unfold exls_U2, exls_U1, exlv_U in Hl. set_unfold in Hl.
  by destruct Hl as [[[->| ->]| ->]| ->].
Qed.

Lemma exls_rooted : RootedAt DD [] bN exls_M exls_tstep exls_Droot exls_D0 exlv_Q [0].
Proof.
  split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold exls_Droot, exls_D0. rewrite subtree_at_rq. reflexivity.
  - exact exls_restriction.
  - exact exls_root_j.
Qed.

Lemma exls_sort_A : AOfSort DD exls_Θ exls_A.
Proof.
  intros R f Hf. unfold exls_A in Hf. apply lookup_insert_Some in Hf as [[<- [= <-]]|[_ Hf]].
  - exists P. split; [reflexivity|]. intros π. apply fam_const_is_Some.
  - unfold exls_A0, exlv_A2 in Hf. apply lookup_insert_Some in Hf as [[_ [=]]|[_ Hf]].
    apply lookup_insert_Some in Hf as [[_ [=]]|[_ Hf]]. by apply lookup_singleton_Some in Hf as [_ [=]].
Qed.

Lemma exls_sort_restore Q A : AOfSort DD exls_Θ A → AOfSort DD exls_Θ (a_restore Q A).
Proof. intros H R f Hf. apply a_restore_cases in Hf as [Hf|(_ & _ & [=])]. by apply H. Qed.

(** The target pair: [N_tgt = {L₂^{R₂}}], the pending set the outer
    continuation's [T-Let] reads after its [start R₂]; [U_tgt] the root's
    output [U]. *)
Definition exls_Ntgt : LocSet := {[exlv_l2]}.
Definition exls_Utgt : LocSet := exls_U2 ∪ {[exlv_l2]}.

Theorem exls_hyps :
  PresHyps DD [] bN exls_Θ exlv_S exls_M exlv_E3 exls_tstep exls_Droot exls_D0 exlv_Q [0]
    exls_G exls_Ω exls_e tT exls_Ω2 exls_Ntgt exls_Utgt.
Proof.
  constructor.
  - reflexivity.
  - exact exls_valid_tstep.
  - exact exls_wfinv.
  - split.
    + apply set_eq. intros x. unfold exls_Ntgt, exls_Ω, exls_N. cbn [ac_N]. set_solver.
    + intros l Hl. unfold exls_Utgt, exls_U2, exls_U1, exlv_U in Hl. set_unfold in Hl.
      by destruct Hl as [[[->| ->]| ->]| ->].
  - apply exls_grounded; by_decide.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - exact exls_rooted.
  - exact exls_valid_Droot.
  - eexists _, _, _, _. split; [reflexivity|]. apply exls_sort_restore, exls_sort_A.
  - apply ClauseComplete_rq, exls_cc_troot.
  - exact exls_mwf.
Qed.

(** ** The step *)

Notation lF := (MkLoc LF (MkPos RT [])).
Notation lFN := (MkLoc LF (MkPos RT [κN1])).

Definition exls_M' : MEnv := <[lF := cTree 0 0]> exls_M.
Definition exls_r : Expr :=
  ELet yT (MkLTy Tree lF) (EData Leaf lF []) exls_k2.

Lemma exls_r_eq : atom_rename LT LF exls_k = exls_r.
Proof. reflexivity. Qed.

Lemma exls_fresh_M a : a ∈ menv_names exls_M → a ≠ NAtom LF ∧ a ≠ NAtom exlv_L2.
Proof. intros Ha%exls_menv_names. set_unfold in Ha. by destruct Ha as [->|[->|[->|[->|[]]]]]. Qed.

Lemma exls_freshF : FreshForTransition exls_Θ exlv_S exls_M exlv_E3 exls_e [] (NAtom LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|by apply exls_fresh_M in H as [? _]|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exls_step :
  BasicStep DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r.
Proof. rewrite <-exls_r_eq. apply D_Start; [reflexivity|exact zero_Tree|exact exls_freshF]. Qed.

(** The atom a D-LetLoc-Start step adds is determined by its post-[M]. *)
Lemma exls_pick_unique (M : MEnv) R Lf Lf' c c' :
  M !! MkLoc Lf' (MkPos R []) = None → <[MkLoc Lf' (MkPos R []) := c']> M = <[MkLoc Lf (MkPos R []) := c]> M →
  Lf = Lf' ∧ c = c'.
Proof.
  intros HN HM. pose proof (f_equal (lookup (MkLoc Lf' (MkPos R []))) HM) as H. rewrite lookup_insert in H.
  destruct (decide (Lf = Lf')) as [->|Hne]; [rewrite lookup_insert in H; by injection H as ->|].
  rewrite lookup_insert_ne in H by congruence. congruence.
Qed.

Lemma exls_M_LF : exls_M !! lF = None.
Proof. reflexivity. Qed.

Lemma exls_tgt_L x : x ∈ exls_Ntgt → loc_atom x ≠ LT.
Proof. unfold exls_Ntgt. intros ->%elem_of_singleton. done. Qed.

Lemma exls_tgt_Lf Lf c : exls_M !! MkLoc Lf (MkPos RT []) = None → exls_M' = <[MkLoc Lf (MkPos RT []) := c]> exls_M →
  ∀ x, x ∈ exls_Ntgt → loc_atom x ≠ Lf.
Proof.
  intros HN HM x Hx. unfold exls_M' in HM. destruct (exls_pick_unique exls_M RT Lf LF c (cTree 0 0) exls_M_LF HM) as [-> _].
  unfold exls_Ntgt in Hx. apply elem_of_singleton in Hx as ->. done.
Qed.

Lemma exls_ren_tgt : rn_locset (sd_ren (ls_sd LT LF RT Tree)) exls_Ntgt = exls_Ntgt.
Proof.
  cbn [sd_ren ls_sd ls_ren rn_locset]. apply am_locset_fix. unfold exls_Ntgt.
  intros H%(proj1 (locset_names_singleton _ exlv_l2)). cbn in H. set_solver.
Qed.

Lemma exls_LF_M : NAtom LF ∉ menv_names exls_M.
Proof. intros H. by apply exls_fresh_M in H as [? _]. Qed.

(** ** Items 1–4 and 6: the theorem at the actual step *)
Theorem exls_main :
  (* item 6: the reduct names L_f where the continuation used L *)
  exls_r = atom_rename LT LF exls_k ∧ NAtom LF ∈ expr_names exls_r ∧ NAtom LT ∉ expr_names exls_r ∧
  BasicStep DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r ∧
  (* item 1: the fresh family covers paths(Tree), and the zero cursors *)
  (∀ π, is_Some (fam_const DD Tree LF π) ↔ PathsReg DD exls_Θ RT π) ∧
  (∀ π, PathsReg DD exls_Θ RT π ↔ π = [] ∨ π = [κN1]) ∧
  IsZeroCursor DD Tree (cTree 0 0) ∧ MRes DD exls_Θ exls_M' lF (cTree 0 0) ∧
  (∃ c', proj (cTree 0 0) [κN1] = Some c' ∧ MRes DD exls_Θ exls_M' lFN c' ∧ cur_idx c' = 0 ∧ c' = cP 0) ∧
  (* item 2: the old store and the old keys and resolutions stay *)
  exlv_S = [(MkAddr pR 0, Leaf)] ∧ exls_M' !! lr Lb = Some (cTree 0 0) ∧ exls_M' !! lP = Some (cP 0) ∧
  MRes DD exls_Θ exls_M' (lr Lb) (cTree 0 0) ∧ MRes DD exls_Θ exls_M' lP (cP 0) ∧
  ∃ N'' A''' D'',
    (∀ x, x ∈ N'' ↔ x ∈ exls_N ∨ ∃ π, PathsReg DD exls_Θ RT π ∧ x = MkLoc LF (MkPos RT π)) ∧
    lP ∈ N'' ∧ lF ∈ N'' ∧ lFN ∈ N'' ∧
    (* item 4: discharge with both sides nonempty *)
    rn_locset (sd_ren (ls_sd LT LF RT Tree)) exls_Ntgt = exls_Ntgt ∧ exlv_l2 ∈ exls_Ntgt ∧ N'' ∩ exls_Ntgt = ∅ ∧
    A''' = am_aenv (repl LT LF) (ac_A exls_Ω2) ∧
    ReductPackageAt DD [] bN exls_tstep (MkEJ exls_Θ exls_G exls_Ω exls_e tT exls_Ω2) exls_Ntgt exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' exls_r exlv_E3 CHole (ls_sd LT LF RT Tree) exlv_Σ (<[lF := LStart RT Tree]> exls_C)
      (<[RT := Started (fam_const DD Tree LF)]> exls_A) N'' exlv_U A''' ∅ D''.
Proof.
  destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exls_hyps exls_step
    exls_tgt_L exls_tgt_Lf)
    as (Lf & c & N'' & A''' & D'' & _ & _ & _ & _ & HM & _ & _ & _ & HN'' & HA''' & _ & _ & HMwf & Hpkg).
  unfold exls_M' in HM. destruct (exls_pick_unique exls_M RT Lf LF c (cTree 0 0) exls_M_LF HM) as [-> ->].
  assert (Hfam : ∀ π, PathsReg DD exls_Θ RT π ↔ π = [] ∨ π = [κN1]) by apply exls_paths_T.
  assert (Hres : ∀ l c0, exls_M' !! l = Some c0 → MRes DD exls_Θ exls_M' l c0)
    by (intros l c0 Hl; apply MRes_exact; [apply HMwf|done]).
  destruct (start_mres_desc (Θ := exls_Θ) exls_M LF RT Tree (cTree 0 0) [κN1] exls_LF_M eq_refl zero_Tree PathOf_Tree_N1)
    as (c' & Hp & Hc' & Hi & _ & _).
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & [Hdis _] & _). rewrite exls_ren_tgt in Hdis.
  split_and!; [done|by_decide|by_decide|exact exls_step| |exact Hfam|exact zero_Tree|apply Hres; reflexivity| |
    reflexivity|reflexivity|reflexivity|apply Hres; reflexivity|apply Hres; reflexivity|].
  - intros π. rewrite fam_const_is_Some, Hfam. apply paths_Tree.
  - exists c'. split_and!; [done|done|done|]. cbn in Hp. by injection Hp as <-.
  - exists N'', A''', D''. split_and!; [exact HN''| | | |exact exls_ren_tgt|unfold exls_Ntgt; set_solver|exact Hdis|
      exact HA'''|exact Hpkg].
    + apply HN''. left. unfold exls_N. set_solver.
    + apply HN''. right. exists []. split; [apply Hfam; by left|done].
    + apply HN''. right. exists [κN1]. split; [apply Hfam; by right|done].
Qed.

(** ** Item 3: the rooted instance, read through [PresHyps] directly *)
Theorem exls_rooted_general :
  exlv_Q ≠ ∅ ∧ exlv_E3 ≠ CHole ∧ exls_A !! exlv_R9 = None ∧ ac_A (rq_al exlv_Q exls_Ω) !! exlv_R9 = Some Unstarted ∧
  tconcl exls_Droot = JExp (MkEJ exls_Θ exls_G (rq_al exlv_Q exls_Ω) (fill exlv_E3 exls_e) tT (rq_al exlv_Q exls_Ωd)) ∧
  (* the target pending set is the one the outer continuation's T-Let reads; the root's own is empty *)
  subtree_at exls_troot [1; 0] = Some exls_tlk ∧
  (∃ j, tconcl exls_tlk = JExp j ∧ ac_N (ej_in j) = exls_Ntgt) ∧ ac_N exls_Ωd = ∅ ∧ ac_U exls_Ωd = exls_Utgt ∧
  exls_Ntgt ≠ ∅ ∧ exls_N ≠ ∅ ∧
  PresHyps DD [] bN exls_Θ exlv_S exls_M exlv_E3 exls_tstep exls_Droot exls_D0 exlv_Q [0]
    exls_G exls_Ω exls_e tT exls_Ω2 exls_Ntgt exls_Utgt ∧
  BasicStep DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r.
Proof.
  split_and!.
  - unfold exlv_Q. apply non_empty_singleton_L.
  - discriminate.
  - reflexivity.
  - apply a_restore_new; [reflexivity|set_solver].
  - reflexivity.
  - reflexivity.
  - eexists. split; reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold exls_Ntgt. apply non_empty_singleton_L.
  - unfold exls_N. apply non_empty_singleton_L.
  - exact exls_hyps.
  - exact exls_step.
Qed.

(** ** Item 5: an atom occurring only in the surrounding context

    [L₂] occurs in [E₃] (its [letloc L₂^{R₂} = start R₂]) and nowhere in the
    redex, [S] or [M]: transition freshness rejects it, and no step of this
    redex binds it. This is what discharges the theorem's second target
    condition at [N_tgt = {L₂^{R₂}}]. *)
Theorem exls_context_fresh :
  NAtom exlv_L2 ∉ expr_names exls_e ∧ NAtom exlv_L2 ∉ store_names exlv_S ∧ NAtom exlv_L2 ∉ menv_names exls_M ∧
  NAtom exlv_L2 ∈ expr_names (fill exlv_E3 exls_e) ∧
  ¬ FreshForTransition exls_Θ exlv_S exls_M exlv_E3 exls_e [] (NAtom exlv_L2) ∧
  (∀ Θ' S' M' r', BasicStep DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e Θ' S' M' r' →
     ∀ c, M' ≠ <[MkLoc exlv_L2 (MkPos RT []) := c]> exls_M) ∧
  FreshForTransition exls_Θ exlv_S exls_M exlv_E3 exls_e [] (NAtom LF).
Proof.
  assert (Hnf : ¬ FreshForTransition exls_Θ exlv_S exls_M exlv_E3 exls_e [] (NAtom exlv_L2)).
  { intros [Hf _]. apply Hf. unfold transition_names. rewrite !elem_of_app. right. right. left. by_decide. }
  split_and!; [by_decide|by_decide|intros H; by apply exls_fresh_M in H as [_ ?]|by_decide|exact Hnf| |exact exls_freshF].
  intros Θ' S' M' r' Hst c ->.
  destruct (StartStepOf_step DD [] exls_Θ exlv_S exls_M exlv_E3 LT RT Tree exls_k _ _ _ _ Hst)
    as (Lf' & c' & Hfr & _ & _ & _ & _ & HM & _).
  assert (HN : exls_M !! MkLoc exlv_L2 (MkPos RT []) = None) by reflexivity.
  destruct (exls_pick_unique exls_M RT Lf' exlv_L2 c' c HN HM) as [-> _]. exact (Hnf Hfr).
Qed.
