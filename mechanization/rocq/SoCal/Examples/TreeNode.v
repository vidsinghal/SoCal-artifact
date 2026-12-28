(** * The source program example ex-tree-node

    The program of the source's "Building a tree node" paragraph, at its own
    declarations: the running example's [data P = MkP] and
    [data Tree = Leaf | Node P Tree Tree] and nothing else ([DDt]; the shared
    [Examples.Foundations.DD] also declares [Box] and [Nat], so
    [Examples.Typing.prog_node] is the same main expression in a program with
    two more declarations). Bootstrap data [b = (R, L, Tree)]. The program is
    generated from mechanization/examples/programs/L07.program.json into
    [SoCal.Examples.Programs.L07]; its listing is on
    mechanization/examples/legal/L07-tree-node.md.

    Concrete names: [R = Rb = MkRegion 0], [L = Lb = MkAtom 0], [L1 L2 L3 =
    MkAtom 1 2 3]; the variables [p l r] are [vp vy vz = MkVar 0 1 2].

    Proved (each against the production definitions):
    - [tn_admitted]: def:admitted at the computed [Θ_{P;b} = {R ↦ Tree}], with
      the T-Program derivation [tprog] (module [TN], the derivation of
      [Examples.Typing] re-checked at [DDt]); its root inputs [tn_root_inputs];
      the final constructor's chain [tn_node_chain], the advanceTags chain
      [tn_tags_chain] and the [after]'s readiness [tn_after_ready];
    - [tn_three_forms]: each advancing location form occurs once;
    - the run: the ten transitions [tn_step1] … [tn_step10] from the initial
      configuration ([tn_init]), the trace of eleven configurations
      [tn_trace] with [tn_trace_steps] and the length-indexed certificate
      [tn_run_nsteps : nsteps Step 10], and [tn_run : Steps]; [Θ] the same at
      every configuration ([tn_trace_theta]);
    - [tn_final_store]: the four events in write order, payload, left [Leaf],
      right [Leaf], [Node]; [tn_event_order]: the root tag at index 0 is the
      last event;
    - [tn_readback]: the traversal of [Tree] from the bootstrap zero cursor
      over the final store reads [Node(MkP, Leaf, Leaf)] (the derivation, its
      read set, the four tags);
    - [tn_safe_initial], [tn_safe_final], [tn_type_safe]: thm:type-safety at
      the initial and final configurations and at every reachable one.

    Only this run is claimed; no determinism or termination. *)

From stdpp Require Import prelude gmap relations.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Resolve Results.Resolve
  Traversal Results.Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Admission
  Results.Admission StoreWF Results.StoreWF Rename Subst OpSubst Prepare Results.Prepare Dynamic Results.Dynamic
  Results.CfgPreservation Results.TypeSafety Results.PermSafety
  Examples.Foundations Examples.TypingLib Examples.ProgRun.
From SoCal Require Export Examples.Programs.L07.
From SoCal Require Examples.Traversal.
Module TV := SoCal.Examples.Traversal.

(** ** The source's declarations: [DDt], with the program ([e1] … [e7], [prog_node]) and [tn_boot],
    generated into [SoCal.Examples.Programs.L07] from mechanization/examples/programs/L07.program.json *)

Ltac ctors_inv_t H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [DDt] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Definition rank_t (τ : Ty) : nat := match ty_id τ with 1 => 1 | _ => 0 end.

Lemma DDt_Packs τ τ' : Packs DDt τ τ' → rank_t τ' < rank_t τ.
Proof.
  intros (K & τs & Hc & Hin & Hne). ctors_inv_t Hc; list_mem Hin; simplify_eq/=;
    unfold rank_t; cbn; lia || by destruct Hne.
Qed.

Theorem DDt_wf : WfDecl DDt.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [DDt] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [DDt] in Hd. list_mem Hd; simplify_eq/=;
      list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 0.
    + ordered 1.
  - apply (Packs_acyclic_of_rank rank_t), DDt_Packs.
  - intros d Hd. cbv delta [DDt] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma DDt_names_unique : NamesUnique DDt.
Proof. apply wf_names_unique, DDt_wf. Qed.

Lemma InCtors_Node_t : InCtors DDt Tree Node [P; Tree; Tree].
Proof. by_decide. Qed.

Lemma tof_Node_1_t : TypeOfField DDt Node 1 P.
Proof. apply (TypeOfField_of_InCtors Tree _ [P; Tree; Tree]); [apply DDt_names_unique|apply InCtors_Node_t|lia|done].
Qed.

Lemma Fac_Tree_t κ : InFac DDt Tree κ ↔ κ = MkKey Node 1.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    ctors_inv_t Hc; destruct j as [|[|[|[|j]]]]; simplify_eq/=; done || lia.
  - intros ->. exists [P; Tree; Tree], P. split_and!; [apply InCtors_Node_t|done|done|done].
Qed.

Lemma Fac_P_t κ : ¬ InFac DDt P κ.
Proof.
  intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
  ctors_inv_t Hc; destruct j as [|j]; simplify_eq/=; lia.
Qed.

Lemma paths_Tree_t π : PathOf DDt Tree π ↔ π = [] ∨ π = [MkKey Node 1].
Proof.
  split.
  - intros Hp. destruct π as [|κ π]; [by left|right].
    apply PathOf_cons_inv in Hp as (Hf & τj & Htf & Hp).
    apply Fac_Tree_t in Hf as ->. rewrite (TypeOfField_functional _ _ _ _ Htf tof_Node_1_t) in Hp.
    destruct π as [|κ' π']; [done|]. apply PathOf_cons_inv in Hp as (Hf' & _). by apply Fac_P_t in Hf'.
  - intros [-> | ->]; [constructor|]. econstructor; [by apply Fac_Tree_t|apply tof_Node_1_t|constructor].
Qed.

Lemma cP_IsCursor_t i : IsCursor DDt P (cP i).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, P)).
  - intros κ. rewrite lookup_empty. split; [by intros []|by intros ?%Fac_P_t].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

Lemma cTree_IsCursor_t i j : IsCursor DDt Tree (cTree i j).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, P)).
  - intros κ. rewrite Fac_Tree_t. destruct (decide (κ = MkKey Node 1)) as [->|Hne].
    + rewrite lookup_singleton. split; [done|by eexists].
    + rewrite lookup_singleton_ne by done. split; [by intros []|done].
  - intros κ c'. destruct (decide (κ = MkKey Node 1)) as [->|Hne]; [intros; apply tof_Node_1_t|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. destruct (decide (κ = MkKey Node 1)) as [->|Hne].
    + rewrite lookup_singleton. intros [= <-]. apply cP_IsCursor_t.
    + by rewrite lookup_singleton_ne.
Qed.

(** The traversal builders of [Examples.Traversal] ([leaf], [mkp], [node]
    carry no declarations) are valid at [DDt]. *)
Ltac solve_instok_t :=
  split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
  first
    [ assumption
    | by_decide
    | reflexivity
    | (intros j0 dj gj Hd Hg; destruct j0 as [|[|[|j0]]]; cbn in Hd, Hg; simplify_eq; reflexivity)
    | (intros dm Hd; cbn in Hd; simplify_eq; reflexivity)
    | apply cP_IsCursor_t | apply cTree_IsCursor_t
    | idtac ].

Lemma leaf_valid_t St ρ i j : TagAt St ρ i Leaf → Valid DDt St (TV.leaf ρ i j).
Proof. intros Ht. constructor; [solve_instok_t|reflexivity|by intros ? ?%not_elem_of_nil]. Qed.

Lemma mkp_valid_t St ρ i : TagAt St ρ i MkP → Valid DDt St (TV.mkp ρ i).
Proof. intros Ht. constructor; [solve_instok_t|reflexivity|by intros ? ?%not_elem_of_nil]. Qed.

Lemma node_valid_t St ρ i j :
  TagAt St ρ i Node → TagAt St (pos_child ρ (MkKey Node 1)) j MkP →
  TagAt St ρ (S i) Leaf → TagAt St ρ (S (S i)) Leaf → Valid DDt St (TV.node ρ i j).
Proof.
  intros Hn Hp Hl1 Hl2. constructor; [solve_instok_t|reflexivity|].
  intros t Ht. list_mem Ht; subst; [by apply mkp_valid_t|by apply leaf_valid_t|by apply leaf_valid_t].
Qed.

(** ** The derivation (module [TN])

    [Examples.Typing]'s derivation of the same main expression, node for
    node, re-checked at [DDt]. *)

Module TN.
(** ** The datatypes' paths *)

Lemma paths_P π : PathOf DDt P π ↔ π = [].
Proof. rewrite <-(paths_of_spec _ _ DDt_wf). change (paths_of DDt P) with [@nil Key]. set_solver. Qed.

Lemma paths_Tree' π : PathOf DDt Tree π ↔ π = [] ∨ π = [MkKey Node 1].
Proof. apply paths_Tree_t. Qed.

Lemma InCtors_Tree_Node : InCtors DDt Tree Node [P; Tree; Tree].
Proof. by_decide. Qed.

Lemma InCtors_Tree_Leaf : InCtors DDt Tree Leaf [].
Proof. by_decide. Qed.

Lemma InCtors_P_MkP : InCtors DDt P MkP [].
Proof. by_decide. Qed.

Lemma Ctors_Tree K τs : InCtors DDt Tree K τs → K = Leaf ∨ K = Node.
Proof. intros H. ctors_inv_t H; auto. Qed.

(** ** A program building [Node(MkP, Leaf, Leaf)] in its bootstrap region

    The program [prog_node] (main expression [e1], generated; listing on
    mechanization/examples/legal/L07-tree-node.md, with the variables [y], [z]
    of this module written [l], [r] there), at bootstrap region [R] of type [Tree] and atom [L]. It exercises
    T-Program, T-Let, T-DataConstructor (nullary, factored and
    self-recursive fields), T-Var, T-LetLoc-Advance-Field,
    T-LetLoc-Advance-Tags and T-LetLoc-After. *)

Notation Rb := (MkRegion 0).
Notation Lb := (MkAtom 0).
Notation L1 := (MkAtom 1).
Notation L2 := (MkAtom 2).
Notation L3 := (MkAtom 3).
Notation vp := (MkVar 0).
Notation vy := (MkVar 1).
Notation vz := (MkVar 2).
Notation κN1 := (MkKey Node 1).
Notation pR := (MkPos Rb []).
Notation pRN := (MkPos Rb [MkKey Node 1]).
Notation lr a := (MkLoc a pR).
Notation lf := (MkLoc Lb pRN).
Notation Ac a := ({[Rb := Started (fam_const DDt Tree a)]} : AEnv).

Definition Θb : Theta := {[Rb := Tree]}.
Definition C0 : CEnv := {[lr Lb := LStart Rb Tree]}.
Definition C1 : CEnv := <[lr L1 := LAdvField (lr Lb) Node 1 (MkLTy P lf)]> C0.
Definition C2 : CEnv := <[lr L2 := LAdvTags (lr L1) Node]> C1.
Definition C3 : CEnv := <[lr L3 := LAfter (MkLTy Tree (lr L2))]> C2.
Definition Γ1 : TEnv := <[vp := MkLTy P lf]> ∅.
Definition Σ1 : LocSet := ∅ ∪ {[lf]}.
Definition Γ4 : TEnv := <[vy := MkLTy Tree (lr L2)]> Γ1.
Definition Σ4 : LocSet := Σ1 ∪ {[lr L2]}.
Definition Γ6 : TEnv := <[vz := MkLTy Tree (lr L3)]> Γ4.
Definition Σ6 : LocSet := Σ4 ∪ {[lr L3]}.
Definition A2 : AEnv := {[Rb := Started (fam_point (fam_const DDt Tree Lb) [] L1)]}.

Definition N0 : LocSet := {[lr Lb; lf]}.
Definition N1 : LocSet := {[lr Lb]}.
Definition N2 : LocSet := N1 ∪ {[lr L1]}.
Definition N3 : LocSet := {[lr Lb; lr L1; lr L2; MkLoc L2 pRN]}.
Definition N4 : LocSet := {[lr Lb; lr L1]}.
Definition N5 : LocSet := {[lr Lb; lr L1; lr L3; MkLoc L3 pRN]}.
Definition U1 : LocSet := {[lf]}.
Definition U4 : LocSet := {[lf; lr L2]}.
Definition U6 : LocSet := {[lf; lr L2; lr L3]}.

Definition Ω0 : AlCtx := MkAlCtx (Ac Lb) N0 ∅.
Definition Ω1 : AlCtx := MkAlCtx (Ac Lb) N1 U1.
Definition Ω2 : AlCtx := MkAlCtx A2 N2 U1.
Definition Ω3 : AlCtx := MkAlCtx (Ac L2) N3 U1.
Definition Ω4 : AlCtx := MkAlCtx (Ac L2) N4 U4.
Definition Ω5 : AlCtx := MkAlCtx (Ac L3) N5 U4.
Definition Ω6 : AlCtx := MkAlCtx (Ac L3) N4 U6.
Definition Ωf : AlCtx := MkAlCtx (Ac Lb) ∅ {[lr Lb]}.

Definition tT : LTy := MkLTy Tree (lr Lb).

(** The three variable leaves under the final constructor. *)
Definition jv (x : Var) (t : LTy) : EJ := MkEJ Θb (MkTyCtx Γ6 Σ6 C3) Ω6 (EVal (VVar x)) t Ω6.

Definition t7 : rtree TLabel :=
  RNode (MkTLabel (RData [P; Tree; Tree] [L1] [L2; L3]) (JExp (MkEJ Θb (MkTyCtx Γ6 Σ6 C3) Ω6 e7 tT Ωf)))
    [leaf RVar (jv vp (MkLTy P lf)); leaf RVar (jv vy (MkLTy Tree (lr L2))); leaf RVar (jv vz (MkLTy Tree (lr L3)))].
Definition t6leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θb (MkTyCtx Γ4 Σ4 C3) Ω5 (EData Leaf (lr L3) []) (MkLTy Tree (lr L3)) Ω6).
Definition t6 : rtree TLabel := RNode (MkTLabel (RLet Ω6) (JExp (MkEJ Θb (MkTyCtx Γ4 Σ4 C3) Ω5 e6 tT Ωf))) [t6leaf; t7].
Definition t5 : rtree TLabel := RNode (MkTLabel RAfter (JExp (MkEJ Θb (MkTyCtx Γ4 Σ4 C2) Ω4 e5 tT Ωf))) [t6].
Definition t4leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θb (MkTyCtx Γ1 Σ1 C2) Ω3 (EData Leaf (lr L2) []) (MkLTy Tree (lr L2)) Ω4).
Definition t4 : rtree TLabel := RNode (MkTLabel (RLet Ω4) (JExp (MkEJ Θb (MkTyCtx Γ1 Σ1 C2) Ω3 e4 tT Ωf))) [t4leaf; t5].
Definition t3 : rtree TLabel :=
  RNode (MkTLabel (RTags [P; Tree; Tree] Lb) (JExp (MkEJ Θb (MkTyCtx Γ1 Σ1 C1) Ω2 e3 tT Ωf))) [t4].
Definition t2 : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θb (MkTyCtx Γ1 Σ1 C0) Ω1 e2 tT Ωf))) [t3].
Definition t1leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 (EData MkP lf []) (MkLTy P lf) Ω1).
Definition t1 : rtree TLabel := RNode (MkTLabel (RLet Ω1) (JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 e1 tT Ωf))) [t1leaf; t2].

Definition tprog : rtree TLabel := RNode (MkTLabel (RProgram Rb Lb) (JProg (MkPrJ Θb prog_node tT Ωf))) [t1].

Lemma Θb_Rb : Θb !! Rb = Some Tree.
Proof. reflexivity. Qed.

Lemma PathOf_Tree_N1 : PathOf DDt Tree [κN1].
Proof. apply paths_Tree_t. by right. Qed.

(** *** The leaf [MkP L^{R.(Node,1)}] *)

Lemma valid_t1leaf : TValid DDt [] t1leaf.
Proof.
  apply adequacy_Data. split_and!; [|done|]; cycle 1.
  { intros i v k Hv. done. }
  simpl. change (num_factored [] P) with 0. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. simpl in *. lia.
  - intros H. simpl in *. lia.
  - intros k H1 H2. simpl in *. lia.
  - unfold N0. set_solver.
  - apply notin_fieldlinks_none. unfold C0. by rewrite lookup_singleton_ne.
  - intros jj a H1 H2. simpl in *. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. simpl in *. lia.
  - intros _. exists Lb. split_and!; [done|obs|unfold N0; set_solver].
  - intros jj H1 H2. simpl in *. lia.
  - intros tt a Ha. done.
  - apply desc_const_singleton; [reflexivity|apply PathOf_Tree_N1].
  - intros x. unfold N0, N1. split.
    + intros ->%elem_of_singleton. split_and!; [set_solver|done|set_solver|].
      intros (K' & j' & π' & Hp & _). apply paths_P in Hp. done.
    + intros (Hx & Hne & _ & _). set_solver.
  - intros x. unfold U1. set_solver.
Qed.

Lemma N4_roots x : x ∈ N4 → pos_path (loc_pos x) = [].
Proof. unfold N4. set_unfold. by intros [->| ->]. Qed.

(** *** The variable leaves and the constructor [Node L^R [p; y; z]] *)

Lemma valid_jv x t : Γ6 !! x = Some t → lty_loc t ∈ Σ6 → TyAt DDt Θb (loc_pos (lty_loc t)) (lty_ty t) →
  TValid DDt [] (leaf RVar (jv x t)).
Proof. intros H1 H2 H3. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity. Qed.

Lemma valid_t7 : TValid DDt [] t7.
Proof.
  apply adequacy_Data. split_and!.
  - (* the rule's conditions and outputs *)
    unfold Rule_Data. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. simpl. split_and!.
    + done.
    + apply InCtors_Tree_Node.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists L1, Lb, P. split_and!; reflexivity.
    + intros _. exists L2, L1. split_and!; reflexivity.
    + intros k H1 H2. simpl in H2. assert (k = 1) as -> by lia. exists L3, L2. split_and!; reflexivity.
    + unfold N4. set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. unfold N4. set_solver.
    + intros π' Lx Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [apply N4_roots|done].
    + intros _. exists L3. split; [reflexivity|obs].
    + intros H. simpl in H. lia.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. unfold U6. set_solver.
    + intros tt a Ha. destruct tt as [|[|tt]]; simpl in Ha; simplify_eq; unfold U6; set_solver.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. by apply fam_const_Some in Hf as [_ ?].
    + intros x. split; [set_solver|]. intros (Hx & Hne & Hn & _). unfold N4 in Hx.
      apply elem_of_union in Hx as [->%elem_of_singleton| ->%elem_of_singleton]; [done|].
      exfalso. by apply (Hn L1); [left|].
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & Hn)| ->]; [|set_solver]. exfalso. unfold U6 in Hx.
        apply elem_of_union in Hx as [Hx| ->%elem_of_singleton]; [apply elem_of_union in Hx as [->%elem_of_singleton| ->%elem_of_singleton]|].
        -- by apply (Hj 1).
        -- by apply (Hn L2); [left|].
        -- by apply (Hn L3); [right; left|].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [P; Tree; Tree] (lty_ty tT) = 1) by reflexivity. rewrite Hm.
    destruct i as [|[|[|i]]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [apply valid_jv; [reflexivity|unfold Σ6, Σ4, Σ1; set_solver|tyat]| |intros ?; lia].
      intros _. exists P. split; [done|]. eprem.
    + split_and!; [apply valid_jv; [reflexivity|unfold Σ6, Σ4, Σ1; set_solver|tyat]|intros ?; lia|].
      intros _. exists L2. split; [done|]. eprem.
    + split_and!; [apply valid_jv; [reflexivity|unfold Σ6, Σ4, Σ1; set_solver|tyat]|intros ?; lia|].
      intros _. exists L3. split; [done|]. eprem.
Qed.

(** *** Paths and descendants at the root of the [Tree] region *)

Lemma TyAt_root_Tree τ : TyAt DDt Θb pR τ ↔ τ = Tree.
Proof.
  split.
  - intros (τR & HΘ & Ht). simpl in *. injection HΘ as <-. by apply TypeAt_nil_inv in Ht.
  - intros ->. tyat.
Qed.

Lemma PathsAt_root_Tree πc : PathsAt DDt Θb pR πc ↔ πc = [] ∨ πc = [κN1].
Proof.
  unfold PathsAt. split.
  - intros (τ & Hτ%TyAt_root_Tree & Hp). subst. by apply paths_Tree_t.
  - intros Hπ. exists Tree. split; [by apply TyAt_root_Tree|by apply paths_Tree_t].
Qed.

Lemma DescAt_root_Tree q : DescAt DDt Θb pR q ↔ q = [] ∨ q = [κN1].
Proof.
  unfold DescAt. simpl. split.
  - intros (τR & [= <-] & Hd). by apply paths_Tree_t, Desc_root.
  - intros Hq. exists Tree. split; [done|]. by apply Desc_root, paths_Tree_t.
Qed.

Lemma PathsReg_Tree π : PathsReg DDt Θb Rb π ↔ π = [] ∨ π = [κN1].
Proof.
  unfold PathsReg. split.
  - intros (τR & [= <-] & Hp). by apply paths_Tree_t.
  - intros Hπ. exists Tree. split; [done|by apply paths_Tree_t].
Qed.

(** *** [Leaf L3^R] and [Leaf L2^R] *)

Lemma valid_t6leaf : TValid DDt [] t6leaf.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold N5. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne Hin. apply paths_Tree_t in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold N5 in Hin. set_unfold in Hin. destruct Hin as [[[[=]|[=]]|[=]]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists L3. split_and!; [done|obs|unfold N5; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold N4, N5. split.
    + intros Hx. split_and!; [set_solver|set_solver|set_solver|].
      intros (K' & j' & π' & _ & _ & ->). set_solver.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [set_solver|set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold U4, U6. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [left|left|by right];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_t4leaf : TValid DDt [] t4leaf.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold N3. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne Hin. apply paths_Tree_t in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold N3 in Hin. set_unfold in Hin. destruct Hin as [[[[=]|[=]]|[=]]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists L2. split_and!; [done|obs|unfold N3; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold N3, N4. split.
    + intros Hx. split_and!; [set_solver|set_solver|set_solver|].
      intros (K' & j' & π' & _ & _ & ->). set_solver.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [set_solver|set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold U1, U4. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left|by right]; split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

(** *** The [let]s *)

Lemma valid_t6 : TValid DDt [] t6.
Proof.
  apply adequacy_Let. exists t6leaf, t7. split_and!; [done|apply valid_t6leaf|apply valid_t7|eprem|eprem].
Qed.

(** *** Freshness, member by member *)

Ltac unfold_ex := unfold Γ6, Γ4, Γ1, Σ6, Σ4, Σ1, C3, C2, C1, C0, N0, N1, N2, N3, N4, N5, U1, U4, U6 in *.
Ltac fresh_set := apply Fresh_locset_iff; intros ?x ?Hx; unfold_ex; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold_ex; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac fresh_cenv := apply Fresh_cenv_iff; intros ?l ?le ?Hx; unfold_ex; map_cases Hx; (split; by_decide).

Lemma fresh_t5 : FreshCtx (NAtom L3) (MkTyCtx Γ4 Σ4 C2) (MkAlCtx (Ac L2) N4 U4).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [fresh_tenv|fresh_set|fresh_cenv|by apply AFresh_atom_const|fresh_set|fresh_set].
Qed.

Lemma fresh_t3 : FreshCtx (NAtom L2) (MkTyCtx Γ1 Σ1 C1) (MkAlCtx A2 N2 U1).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [fresh_tenv|fresh_set|fresh_cenv| |fresh_set|fresh_set].
  apply AFresh_atom. intros R f π L' HA Hf. unfold A2 in HA.
  apply lookup_singleton_Some in HA as [_ [= <-]]. unfold fam_point in Hf.
  destruct (decide (π = [])); [by injection Hf as <-|]. by apply fam_const_Some in Hf as [-> _].
Qed.

Lemma fresh_t2 : FreshCtx (NAtom L1) (MkTyCtx Γ1 Σ1 C0) (MkAlCtx (Ac Lb) N1 U1).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [fresh_tenv|fresh_set|fresh_cenv|by apply AFresh_atom_const|fresh_set|fresh_set].
Qed.

(** *** [letloc L3^R = after(Tree@L2^R)] *)

Lemma valid_t5 : TValid DDt [] t5.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold Σ4. set_solver.
    + tyat.
    + unfold U4. set_solver.
    + unfold N4. set_solver.
    + done.
    + intros πc Lx _ Hne. apply root_set_no_descendant; [apply N4_roots|done].
    + apply fresh_t5.
    + set_solver.
    + done.
  - exists t6. split_and!; [done|apply valid_t6|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. unfold N4, N5. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by left; set_solver
                |by right; exists []; split; [apply DescAt_root_Tree; by left|]
                |by right; exists [κN1]; split; [apply DescAt_root_Tree; by right|]].
      * intros [Hx|(q & Hq%DescAt_root_Tree & ->)]; [set_solver|destruct Hq as [->| ->]; set_solver].
Qed.

Lemma valid_t4 : TValid DDt [] t4.
Proof.
  apply adequacy_Let. exists t4leaf, t5. split_and!; [done|apply valid_t4leaf|apply valid_t5|eprem|eprem].
Qed.

(** *** [letloc L2^R = advanceTags(L1^R, Node)] *)

Lemma N2_roots x : x ∈ N2 → pos_path (loc_pos x) = [].
Proof. unfold N2, N1. set_unfold. by intros [->| ->]. Qed.

Lemma valid_t3 : TValid DDt [] t3.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + unfold N2. set_solver.
    + exists Tree. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!; [tyat|apply InCtors_Tree_Node|simpl; lia|].
      split_and!; [lia|done|]. exists [Lb; L1]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists L1, Lb, P. split_and!; [done|done|apply tof_Node_1_t|reflexivity].
    + eapply CR_step; [reflexivity|done|]. apply CR_base. eapply notin_fieldlinks_other; [reflexivity|done].
    + intros κ π' Lx _ Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [apply N2_roots|done].
    + apply fresh_t3.
    + set_solver.
    + done.
  - exists t4. split_and!; [done|apply valid_t4|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|by apply const_support in Hf].
    + intros x. unfold N2, N1, N3. split.
      * intros Hx. split.
        -- set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
             first [by left; set_solver
                   |by right; exists []; split; [apply DescAt_root_Tree; by left|]
                   |by right; exists [κN1]; split; [apply DescAt_root_Tree; by right|]].
        -- intros (κ & π' & Hp%PathsAt_root_Tree & Hne & _). destruct Hp as [|[= -> ->]]; [done|]. done.
      * intros [[Hx|(q & Hq%DescAt_root_Tree & ->)] _]; [set_solver|]. destruct Hq as [->| ->]; set_solver.
Qed.

(** *** [letloc L1^R = advanceField(L^R, Node, 1, P@L^{R.(Node,1)})] *)

Lemma valid_t2 : TValid DDt [] t2.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold N1. set_solver.
    + unfold Σ1. set_solver.
    + unfold U1. set_solver.
    + apply tof_Node_1_t.
    + by apply FieldChain_one.
    + apply fresh_t2.
    + set_solver.
    + done.
  - exists t3. split_and!; [done|apply valid_t3|]. simpl. split_and!; try done.
Qed.

Lemma valid_t1 : TValid DDt [] t1.
Proof.
  apply adequacy_Let. exists t1leaf, t2. split_and!; [done|apply valid_t1leaf|apply valid_t2|eprem|eprem].
Qed.

(** *** The program *)

Lemma valid_tprog : TValid DDt [] tprog.
Proof.
  apply adequacy_Program. split_and!.
  - unfold Rule_Program. simpl. split_and!.
    + done.
    + done.
    + apply DDt_wf.
    + constructor.
    + constructor.
    + reflexivity.
    + by exists Tree.
    + set_solver.
    + intros x ->%elem_of_singleton. done.
  - done.
  - intros i fd k Hfd. done.
  - exists t1. split_and!; [done|apply valid_t1|]. simpl. split_and!; try done.
    + exists Tree. split; [done|reflexivity].
    + exists Tree. split; [done|reflexivity].
    + intros x. unfold N0. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by exists []; split; [apply PathsReg_Tree; by left|]
                |by exists [κN1]; split; [apply PathsReg_Tree; by right|]].
      * intros (π & Hπ%PathsReg_Tree & ->). destruct Hπ as [->| ->]; set_solver.
Qed.

(** The program has a derivation; by correspondence, the judgment is
    derivable by the rules. *)
Theorem ex_program_node : Derives DDt [] tprog (JProg (MkPrJ Θb prog_node tT Ωf)).
Proof. split; [apply valid_tprog|done]. Qed.

Corollary ex_program_node_typing : Typing DDt [] (JProg (MkPrJ Θb prog_node tT Ωf)).
Proof. apply Typing_iff_tree. eexists. apply ex_program_node. Qed.

End TN.

Import TN.

(** ** The program and its admission *)

Definition tn_prog : Top := prog_node.
Definition tn_main : Expr := e1.

Lemma tn_prog_eq : tn_prog = MkTop DDt [] tn_main.
Proof. reflexivity. Qed.

(** The main expression, written out. *)
Lemma tn_main_eq :
  tn_main =
  ELet vp (MkLTy P lf) (EData MkP lf [])
    (ELetLoc (lr L1) (LAdvField (lr Lb) Node 1 (MkLTy P lf))
      (ELetLoc (lr L2) (LAdvTags (lr L1) Node)
        (ELet vy (MkLTy Tree (lr L2)) (EData Leaf (lr L2) [])
          (ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2)))
            (ELet vz (MkLTy Tree (lr L3)) (EData Leaf (lr L3) [])
              (EData Node (lr Lb) [VVar vp; VVar vy; VVar vz])))))).
Proof. reflexivity. Qed.

(** The bound location expressions of the [letloc]s, in order. *)
Fixpoint letloc_exprs (e : Expr) : list LocExpr :=
  match e with
  | ELet _ _ e1 e2 => letloc_exprs e1 ++ letloc_exprs e2
  | ELetLoc _ le e => le :: letloc_exprs e
  | ELetRegion _ _ e => letloc_exprs e
  | ECase _ pats => mjoin ((λ p, match p with PClause _ _ e => letloc_exprs e end) <$> pats)
  | _ => []
  end.

(** Each of the three advancing location forms once, and no [start]. *)
Theorem tn_three_forms :
  letloc_exprs tn_main =
    [LAdvField (lr Lb) Node 1 (MkLTy P lf); LAdvTags (lr L1) Node; LAfter (MkLTy Tree (lr L2))].
Proof. reflexivity. Qed.

Lemma tn_theta : program_theta tn_prog tn_boot = Some Θb ∧ Θb = {[Rb := Tree]}.
Proof. split; reflexivity. Qed.

(** def:admitted at [b], with the derivation. *)
Theorem tn_admitted : AdmittedWith tn_prog tn_boot Θb tprog tT Ωf.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - apply Consistent_iff. by_decide.
  - by_decide.
  - by_decide.
  - reflexivity.
  - split; [apply (proj1 ex_program_node)|reflexivity].
Qed.

Corollary tn_is_admitted : IsAdmitted tn_prog tn_boot.
Proof. exists Θb, tprog, tT, Ωf. apply tn_admitted. Qed.

(** T-Program's main premise: [Γ = Σ = ∅], [C = {L^R ↦ start R : Tree}], the
    whole bootstrap family pending, [N = {L^R, L^{R.(Node,1)}}], [U = ∅], and
    [A(R.ε) = L]. *)
Theorem tn_root_inputs :
  rkids tprog = [t1] ∧
  tconcl t1 = JExp (MkEJ Θb (MkTyCtx ∅ ∅ {[lr Lb := LStart Rb Tree]})
                     (MkAlCtx (Ac Lb) {[lr Lb; lf]} ∅) tn_main tT Ωf) ∧
  ObsAt DDt Θb (Ac Lb) pR (OLoc (lr Lb)).
Proof. split_and!; [reflexivity|reflexivity|obs]. Qed.

(** T-DataConstructor at [Node L^R [p, l, r]]: the chain read back from [C],
    [A(R.ε) = L3], [p], [l], [r]'s locations consumable before, [L^R]
    alone after. *)
Theorem tn_node_chain :
  tconcl t7 = JExp (MkEJ Θb (MkTyCtx Γ6 Σ6 C3) Ω6 e7 tT Ωf) ∧
  C3 !! lr L1 = Some (LAdvField (lr Lb) Node 1 (MkLTy P lf)) ∧
  C3 !! lr L2 = Some (LAdvTags (lr L1) Node) ∧
  C3 !! lr L3 = Some (LAfter (MkLTy Tree (lr L2))) ∧
  ObsAt DDt Θb (ac_A Ω6) pR (OLoc (lr L3)) ∧
  ac_U Ω6 = {[lf; lr L2; lr L3]} ∧ ac_U Ωf = {[lr Lb]}.
Proof. split_and!; try reflexivity. obs. Qed.

(** ** The run *)

(** The fresh atoms the three [letloc] steps choose. *)
Notation Ln := (MkAtom 10).
Notation Lt := (MkAtom 11).
Notation La := (MkAtom 12).

Definition tTr (a : Atom) : LTy := MkLTy Tree (lr a).

Definition tn_M0 : MEnv := init_menv DDt tn_boot.
Definition tn_M3 : MEnv := <[lr Ln := cTree 0 1]> tn_M0.
Definition tn_M4 : MEnv := <[lr Lt := cTree 1 1]> tn_M3.
Definition tn_M7 : MEnv := <[lr La := cTree 2 1]> tn_M4.

Definition tn_S1 : Store := [(MkAddr pRN 0, MkP)].
Definition tn_S5 : Store := tn_S1 ++ [(MkAddr pR 1, Leaf)].
Definition tn_S8 : Store := tn_S5 ++ [(MkAddr pR 2, Leaf)].
Definition tn_S10 : Store := tn_S8 ++ [(MkAddr pR 0, Node)].

(** The expressions of the run. [x_k] is the expression after step [k]. *)
Definition x9 : Expr := EData Node (lr Lb) [VLoc lf; VLoc (lr Lt); VLoc (lr La)].
Definition x8 : Expr := ELet vz (tTr La) (EVal (VLoc (lr La))) (EData Node (lr Lb) [VLoc lf; VLoc (lr Lt); VVar vz]).
Definition x7 : Expr := ELet vz (tTr La) (EData Leaf (lr La) []) (EData Node (lr Lb) [VLoc lf; VLoc (lr Lt); VVar vz]).
Definition x6 : Expr :=
  ELetLoc (lr L3) (LAfter (tTr Lt))
    (ELet vz (tTr L3) (EData Leaf (lr L3) []) (EData Node (lr Lb) [VLoc lf; VLoc (lr Lt); VVar vz])).
Definition x4rest : Expr :=
  ELetLoc (lr L3) (LAfter (tTr Lt))
    (ELet vz (tTr L3) (EData Leaf (lr L3) []) (EData Node (lr Lb) [VLoc lf; VVar vy; VVar vz])).
Definition x5 : Expr := ELet vy (tTr Lt) (EVal (VLoc (lr Lt))) x4rest.
Definition x4 : Expr := ELet vy (tTr Lt) (EData Leaf (lr Lt) []) x4rest.
Definition x3pre : Expr :=
  ELetLoc (lr L2) (LAdvTags (lr L1) Node)
    (ELet vy (tTr L2) (EData Leaf (lr L2) [])
      (ELetLoc (lr L3) (LAfter (tTr L2))
        (ELet vz (tTr L3) (EData Leaf (lr L3) []) (EData Node (lr Lb) [VLoc lf; VVar vy; VVar vz])))).
Definition x3 : Expr :=
  ELetLoc (lr L2) (LAdvTags (lr Ln) Node)
    (ELet vy (tTr L2) (EData Leaf (lr L2) [])
      (ELetLoc (lr L3) (LAfter (tTr L2))
        (ELet vz (tTr L3) (EData Leaf (lr L3) []) (EData Node (lr Lb) [VLoc lf; VVar vy; VVar vz])))).
Definition x2 : Expr := ELetLoc (lr L1) (LAdvField (lr Lb) Node 1 (MkLTy P lf)) x3pre.
Definition x1 : Expr := ELet vp (MkLTy P lf) (EVal (VLoc lf)) e2.
Definition x10 : Expr := EVal (VLoc (lr Lb)).

Lemma tn_M0_eq : tn_M0 = {[lr Lb := cTree 0 0]}.
Proof. reflexivity. Qed.

Lemma tn_init : init_cfg tn_prog tn_boot Θb = MkCfg Θb [] tn_M0 tn_main.
Proof. reflexivity. Qed.

Lemma tn_res_root M : M !! lr Lb = Some (cTree 0 0) → MRes DDt Θb M (lr Lb) (cTree 0 0).
Proof. intros HM. apply (MRes_at _ _ _ _ _ Tree Tree); [exact HM|reflexivity|constructor]. Qed.

Lemma tn_res_lf : MRes DDt Θb tn_M0 lf (cP 0).
Proof.
  exists [], [κN1], Tree, Tree, (cTree 0 0).
  split_and!; [reflexivity|reflexivity|reflexivity|constructor|apply PathOf_Tree_N1|reflexivity].
Qed.

Ltac tn_fresh := unfold tn_M7, tn_M4, tn_M3; fft.

Definition x3body : Expr :=
  ELet vy (tTr L2) (EData Leaf (lr L2) [])
    (ELetLoc (lr L3) (LAfter (tTr L2))
      (ELet vz (tTr L3) (EData Leaf (lr L3) []) (EData Node (lr Lb) [VLoc lf; VVar vy; VVar vz]))).
Definition x6body : Expr :=
  ELet vz (tTr L3) (EData Leaf (lr L3) []) (EData Node (lr Lb) [VLoc lf; VLoc (lr Lt); VVar vz]).

Definition cfg (S : Store) (M : MEnv) (e : Expr) : Cfg := MkCfg Θb S M e.

(** 1. D-DataConstructor: [MkP] at [L^{R.(Node,1)}], under [let p = □ in …];
    cell [R.(Node,1)[0]]. *)
Lemma tn_step1 : Step DDt [] (cfg [] tn_M0 tn_main) (cfg tn_S1 tn_M0 x1).
Proof.
  exact (D_Ctx DDt [] Θb [] tn_M0 (CLet vp (MkLTy P lf) CHole e2) (EData MkP lf []) Θb tn_S1 tn_M0 _
    (D_Data DDt [] Θb [] tn_M0 _ MkP lf [] 0 ∅ tn_res_lf)).
Qed.

(** 2. D-Let-Val for [p]. *)
Lemma tn_step2 : Step DDt [] (cfg tn_S1 tn_M0 x1) (cfg tn_S1 tn_M0 x2).
Proof.
  refine (D_Ctx DDt [] Θb tn_S1 tn_M0 CHole x1 Θb tn_S1 tn_M0 x2
    (D_LetVal DDt [] Θb tn_S1 tn_M0 CHole vp (MkLTy P lf) (VLoc lf) e2 _)); by_decide.
Qed.

(** 3. D-LetLoc-Advance-Field from [L^R]: the payload's traversal from
    [⟨0⟩] ends at [⟨1⟩]; the fresh [Ln] is bound at [R] to
    [⟨0⟩ (Node,1, ⟨1⟩)]. *)
Lemma tn_step3 : Step DDt [] (cfg tn_S1 tn_M0 x2) (cfg tn_S1 tn_M3 x3).
Proof.
  apply (D_Ctx DDt [] Θb tn_S1 tn_M0 CHole x2 Θb tn_S1 tn_M3 x3).
  eapply bs_conv; [apply (D_Field DDt [] Θb tn_S1 tn_M0 CHole L1 pR Lb Node 1 P Lb x3pre Ln (cTree 0 0) (cP 0) (cP 1))|reflexivity|reflexivity].
  - by apply tn_res_root.
  - reflexivity.
  - apply VWF_iff_tree. exists (TV.mkp pRN 0). split; [|reflexivity].
    apply mkp_valid_t. split; [by_decide|by exists 0].
  - tn_fresh.
Qed.

(** 4. D-LetLoc-Advance-Tags from [Ln^R]: the fresh [Lt] at
    [tagNext(⟨0⟩ (Node,1, ⟨1⟩)) = ⟨1⟩ (Node,1, ⟨1⟩)]. *)
Lemma tn_step4 : Step DDt [] (cfg tn_S1 tn_M3 x3) (cfg tn_S1 tn_M4 x4).
Proof.
  apply (D_Ctx DDt [] Θb tn_S1 tn_M3 CHole x3 Θb tn_S1 tn_M4 x4).
  eapply bs_conv; [apply (D_Tags DDt [] Θb tn_S1 tn_M3 CHole L2 pR Ln Node x3body Lt (cTree 0 1))|reflexivity|reflexivity].
  - apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
  - tn_fresh.
Qed.

(** 5. D-DataConstructor: the left [Leaf] at [Lt^R], cell [R.ε[1]], under
    [let l = □ in …]. *)
Lemma tn_step5 : Step DDt [] (cfg tn_S1 tn_M4 x4) (cfg tn_S5 tn_M4 x5).
Proof.
  exact (D_Ctx DDt [] Θb tn_S1 tn_M4 (CLet vy (tTr Lt) CHole x4rest) (EData Leaf (lr Lt) []) Θb tn_S5 tn_M4 _
    (D_Data DDt [] Θb tn_S1 tn_M4 _ Leaf (lr Lt) [] 1 {[κN1 := cP 1]}
      (MRes_at Θb tn_M4 Lt pR (cTree 1 1) Tree Tree eq_refl eq_refl (TypeAt_nil _ _)))).
Qed.

(** 6. D-Let-Val for [l]. *)
Lemma tn_step6 : Step DDt [] (cfg tn_S5 tn_M4 x5) (cfg tn_S5 tn_M4 x6).
Proof.
  refine (D_Ctx DDt [] Θb tn_S5 tn_M4 CHole x5 Θb tn_S5 tn_M4 x6
    (D_LetVal DDt [] Θb tn_S5 tn_M4 CHole vy (tTr Lt) (VLoc (lr Lt)) x4rest _)); by_decide.
Qed.

(** 7. D-LetLoc-After from [Lt^R]: the left [Leaf]'s traversal from
    [⟨1⟩ (Node,1, ⟨1⟩)] ends at [⟨2⟩ (Node,1, ⟨1⟩)]; the fresh [La] is bound
    there. *)
Lemma tn_step7 : Step DDt [] (cfg tn_S5 tn_M4 x6) (cfg tn_S5 tn_M7 x7).
Proof.
  apply (D_Ctx DDt [] Θb tn_S5 tn_M4 CHole x6 Θb tn_S5 tn_M7 x7).
  eapply bs_conv; [apply (D_After DDt [] Θb tn_S5 tn_M4 CHole L3 pR Tree Lt x6body La (cTree 1 1) (cTree 2 1))|reflexivity|reflexivity].
  - apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
  - apply VWF_iff_tree. exists (TV.leaf pR 1 1). split; [|reflexivity].
    apply leaf_valid_t. split; [by_decide|by exists 1].
  - tn_fresh.
Qed.

(** 8. D-DataConstructor: the right [Leaf] at [La^R], cell [R.ε[2]], under
    [let r = □ in …]. *)
Lemma tn_step8 : Step DDt [] (cfg tn_S5 tn_M7 x7) (cfg tn_S8 tn_M7 x8).
Proof.
  exact (D_Ctx DDt [] Θb tn_S5 tn_M7 (CLet vz (tTr La) CHole (EData Node (lr Lb) [VLoc lf; VLoc (lr Lt); VVar vz]))
    (EData Leaf (lr La) []) Θb tn_S8 tn_M7 _
    (D_Data DDt [] Θb tn_S5 tn_M7 _ Leaf (lr La) [] 2 {[κN1 := cP 1]}
      (MRes_at Θb tn_M7 La pR (cTree 2 1) Tree Tree eq_refl eq_refl (TypeAt_nil _ _)))).
Qed.

(** 9. D-Let-Val for [r]. *)
Lemma tn_step9 : Step DDt [] (cfg tn_S8 tn_M7 x8) (cfg tn_S8 tn_M7 x9).
Proof.
  refine (D_Ctx DDt [] Θb tn_S8 tn_M7 CHole x8 Θb tn_S8 tn_M7 x9
    (D_LetVal DDt [] Θb tn_S8 tn_M7 CHole vz (tTr La) (VLoc (lr La)) _ _)); by_decide.
Qed.

(** 10. D-DataConstructor: [Node] at [L^R], cell [R.ε[0]]. *)
Lemma tn_step10 : Step DDt [] (cfg tn_S8 tn_M7 x9) (cfg tn_S10 tn_M7 x10).
Proof.
  exact (D_Ctx DDt [] Θb tn_S8 tn_M7 CHole x9 Θb tn_S10 tn_M7 x10
    (D_Data DDt [] Θb tn_S8 tn_M7 CHole Node (lr Lb) _ 0 {[κN1 := cP 0]} (tn_res_root tn_M7 eq_refl))).
Qed.

(** The eleven configurations of the run, in order. *)
Definition tn_trace : list Cfg :=
  [cfg [] tn_M0 tn_main; cfg tn_S1 tn_M0 x1; cfg tn_S1 tn_M0 x2; cfg tn_S1 tn_M3 x3; cfg tn_S1 tn_M4 x4;
   cfg tn_S5 tn_M4 x5; cfg tn_S5 tn_M4 x6; cfg tn_S5 tn_M7 x7; cfg tn_S8 tn_M7 x8; cfg tn_S8 tn_M7 x9;
   cfg tn_S10 tn_M7 x10].

Lemma tn_trace_length : length tn_trace = 11.
Proof. reflexivity. Qed.

(** Consecutive configurations of the trace are production steps. *)
Theorem tn_trace_steps : RunChain (Step DDt []) tn_trace.
Proof.
  split; [exact tn_step1|]. split; [exact tn_step2|]. split; [exact tn_step3|]. split; [exact tn_step4|].
  split; [exact tn_step5|]. split; [exact tn_step6|]. split; [exact tn_step7|]. split; [exact tn_step8|].
  split; [exact tn_step9|]. split; [exact tn_step10|]. exact I.
Qed.

(** Ten steps, as a length-indexed run. *)
Theorem tn_run_nsteps : nsteps (Step DDt []) 10 (init_cfg tn_prog tn_boot Θb) (cfg tn_S10 tn_M7 x10).
Proof.
  rewrite tn_init.
  eapply nsteps_l; [exact tn_step1|]. eapply nsteps_l; [exact tn_step2|].
  eapply nsteps_l; [exact tn_step3|]. eapply nsteps_l; [exact tn_step4|].
  eapply nsteps_l; [exact tn_step5|]. eapply nsteps_l; [exact tn_step6|].
  eapply nsteps_l; [exact tn_step7|]. eapply nsteps_l; [exact tn_step8|].
  eapply nsteps_l; [exact tn_step9|]. eapply nsteps_l; [exact tn_step10|].
  apply nsteps_O.
Qed.

Theorem tn_run : Steps DDt [] (init_cfg tn_prog tn_boot Θb) (MkCfg Θb tn_S10 tn_M7 (EVal (VLoc (lr Lb)))).
Proof. eapply rtc_nsteps_2. exact tn_run_nsteps. Qed.

(** The program binds no region: every configuration of the run has [Θ_{P;b}]. *)
Theorem tn_trace_theta : Forall (λ c, cf_theta c = Θb) tn_trace.
Proof. repeat constructor. Qed.

(** ** The final store and the read-back *)

Theorem tn_final_store :
  tn_S10 = [(MkAddr pRN 0, MkP); (MkAddr pR 1, Leaf); (MkAddr pR 2, Leaf); (MkAddr pR 0, Node)] ∧
  tn_S10 = TV.St_node.
Proof. split; reflexivity. Qed.

(** Event order is not address order: the root tag, at index [0] of [R], is
    the last of the four events, after the payload at [R.(Node,1)] and the
    subtrees at indices [1] and [2]. *)
Theorem tn_event_order :
  tn_S10 !! 3 = Some (MkAddr pR 0, Node) ∧
  (∀ k a K, tn_S10 !! k = Some (a, K) → k < 3 → a ≠ MkAddr pR 0) ∧
  addr_idx <$> (fst <$> tn_S10) = [0; 1; 2; 0].
Proof.
  split_and!; [reflexivity| |reflexivity].
  intros k a K Hk Hlt. destruct k as [|[|[|k]]]; [| | |lia]; simpl in Hk; injection Hk as <- _; done.
Qed.

(** The traversal of [Tree] from the bootstrap zero cursor [M_0(L^R)] at
    [R.ε] over the final store: [Node] at [R.ε[0]], its payload [MkP] at
    [R.(Node,1)[0]], its subtrees [Leaf] at [R.ε[1]] and [R.ε[2]]. It reads
    exactly those four cells and ends at [⟨3⟩ (Node,1, ⟨1⟩)]. *)
Theorem tn_readback :
  tn_M0 !! lr Lb = Some (zero_cursor DDt Tree) ∧ zero_cursor DDt Tree = cTree 0 0 ∧
  VWF DDt tn_S10 pR (cTree 0 0) Tree (cTree 3 1) ∧
  Valid DDt tn_S10 (TV.node pR 0 0) ∧ vconcl (TV.node pR 0 0) = VJ pR (cTree 0 0) Tree (cTree 3 1) ∧
  reads (TV.node pR 0 0) = {[MkAddr pR 0; MkAddr pRN 0; MkAddr pR 1; MkAddr pR 2]} ∧
  vi_con (vt_inst (TV.node pR 0 0)) = Node ∧
  (vi_con ∘ vt_inst) <$> vt_kids (TV.node pR 0 0) = [MkP; Leaf; Leaf] ∧
  TagAt tn_S10 pR 0 Node ∧ TagAt tn_S10 pRN 0 MkP ∧ TagAt tn_S10 pR 1 Leaf ∧ TagAt tn_S10 pR 2 Leaf.
Proof.
  assert (Hv : Valid DDt tn_S10 (TV.node pR 0 0)).
  { apply node_valid_t; (split; [by_decide|]); [by exists 3|by exists 0|by exists 1|by exists 2]. }
  split_and!; [reflexivity|reflexivity| |exact Hv|reflexivity|simpl; set_solver|reflexivity|reflexivity
              |split; [by_decide|by exists 3]|split; [by_decide|by exists 0]
              |split; [by_decide|by exists 1]|split; [by_decide|by exists 2]].
  apply VWF_iff_tree. exists (TV.node pR 0 0). split; [exact Hv|reflexivity].
Qed.

(** ** Type safety, instantiated *)

Theorem tn_type_safe : TypeSafeAt tn_prog tn_boot Θb Tree.
Proof. intros c Hs. destruct c as [Θk Sk Mk ek]. exact (thm_type_safety_at tn_prog tn_boot Θb tprog tT Ωf Θk Sk Mk ek tn_admitted Hs). Qed.

Theorem tn_safe_initial : SafeCfg tn_prog tn_boot Θb Tree (init_cfg tn_prog tn_boot Θb).
Proof. apply tn_type_safe, rtc_refl. Qed.

Theorem tn_safe_final :
  ThetaExt Θb Θb ∧ CfgWF DDt [] tn_boot Θb tn_S10 tn_M7 (EVal (VLoc (lr Lb))) Tree.
Proof.
  destruct (thm_type_safety_at tn_prog tn_boot Θb tprog tT Ωf Θb tn_S10 tn_M7 _ tn_admitted tn_run) as (H1 & H2 & _).
  split; [exact H1|exact H2].
Qed.

(** Every configuration of the run is well formed, by preservation from the
    admission along the run's own prefix. *)
Theorem tn_trace_safe : Forall (SafeCfg tn_prog tn_boot Θb Tree) tn_trace.
Proof.
  eapply Forall_impl; [exact (chain_reach _ _ _ tn_trace_steps)|]. intros c Hc. apply tn_type_safe.
  rewrite tn_init. exact Hc.
Qed.

(** ** Two readings of the derivation *)

(** T-LetLoc-Advance-Tags at [L2^R]: the chain root of [L1] is [L], and the
    field chain from [L] to [L1] for [Node] at [m + 1 = 2] holds through the
    one [advanceField] entry. *)
Theorem tn_tags_chain :
  TValid DDt [] t3 ∧ rlabel t3 = MkTLabel (RTags [P; Tree; Tree] Lb) (JExp (MkEJ Θb (MkTyCtx Γ1 Σ1 C1) Ω2 e3 tT Ωf)) ∧
  ChainRoot C1 (lr L1) (lr Lb) ∧ FieldChain DDt C1 (lr Lb) Node 2 (lr L1).
Proof.
  split_and!; [apply valid_t3|reflexivity| |].
  - eapply CR_step; [reflexivity|done|]. apply CR_base. eapply notin_fieldlinks_other; [reflexivity|done].
  - split_and!; [lia|done|]. exists [Lb; L1]. split_and!; [done|done|done|].
    intros k H1 H2. assert (k = 1) as -> by lia. exists L1, Lb, P. split_and!; [done|done|apply tof_Node_1_t|reflexivity].
Qed.

(** T-LetLoc-After at [L3^R]: after the left [Leaf], [L2^R] is complete
    ([∈ Σ]), consumable ([∈ U]) and no longer pending ([∉ N]). *)
Theorem tn_after_ready :
  TValid DDt [] t5 ∧ tconcl t5 = JExp (MkEJ Θb (MkTyCtx Γ4 Σ4 C2) Ω4 e5 tT Ωf) ∧
  lr L2 ∈ Σ4 ∧ lr L2 ∈ ac_U Ω4 ∧ lr L2 ∉ ac_N Ω4.
Proof. split_and!; [apply valid_t5|reflexivity|unfold Σ4, Σ1; set_solver|simpl; unfold U4; set_solver|simpl; unfold N4; set_solver]. Qed.

(** ** The catalog's claims

    Each theorem below states one claim of
    [mechanization/examples/programs/L07.claims.json] in the shape
    [SoCal.Examples.ClaimShapes] gives its kind; the generated
    [SoCal.Examples.Programs.Claims] checks it against the claims file.
    Admission is [tn_is_admitted] itself. *)

From SoCal Require Import Examples.ClaimShapes.

(** Claim [L07.execution]: ten steps ([tn_run_nsteps]) to [locval(L^R)];
    that final store ([tn_final_store]) has these events at [R], in write
    order, and reads [Node(MkP, Leaf, Leaf)] ([tn_readback]): one final
    configuration. *)
Theorem tn_claim_execution :
  ClaimExecSteps tn_prog tn_boot 10
    [(MkAddr pRN 0, MkP); (MkAddr pR 1, Leaf); (MkAddr pR 2, Leaf); (MkAddr pR 0, Node)]
    (RVNode Node [RVNode MkP []; RVNode Leaf []; RVNode Leaf []]).
Proof.
  destruct tn_readback as (_ & Hz & _ & Hv & Hc & _).
  exists Θb, (cfg tn_S10 tn_M7 x10).
  split_and!; [reflexivity|exact tn_run_nsteps|reflexivity|reflexivity|].
  exists (TV.node pR 0 0), (cTree 3 1). split_and!; [exact Hv| |reflexivity].
  rewrite Hc, <-Hz. reflexivity.
Qed.

(** Claim [L07.type-safety]: [tn_type_safe] at [Θ_{P;b}]. *)
Theorem tn_claim_type_safety : ClaimTypeSafety tn_prog tn_boot.
Proof. exists Θb, Tree. split; [reflexivity|exact tn_type_safe]. Qed.
