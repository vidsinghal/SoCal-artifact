(** * Typing examples

    Kernel-checked derivations by the static rules, as valid rule-instance
    trees, over the declarations of [SoCal.Examples.Foundations]
    ([data P = MkP], [data Tree = Leaf | Node P Tree Tree]); rejections; and
    chain roots on a cyclic [C]. The cyclic constructor instance is in
    [SoCal.Examples.TypingCycle]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Examples.Foundations Examples.TypingLib.

(** ** The datatypes' paths *)

Lemma paths_P π : PathOf DD P π ↔ π = [].
Proof. rewrite <-(paths_of_spec _ _ DD_wf). change (paths_of DD P) with [@nil Key]. set_solver. Qed.

Lemma paths_Tree' π : PathOf DD Tree π ↔ π = [] ∨ π = [MkKey Node 1].
Proof. apply paths_Tree. Qed.

Lemma InCtors_Tree_Node : InCtors DD Tree Node [P; Tree; Tree].
Proof. by_decide. Qed.

Lemma InCtors_Tree_Leaf : InCtors DD Tree Leaf [].
Proof. by_decide. Qed.

Lemma InCtors_P_MkP : InCtors DD P MkP [].
Proof. by_decide. Qed.

Lemma Ctors_Tree K τs : InCtors DD Tree K τs → K = Leaf ∨ K = Node.
Proof. intros H. ctors_inv H; auto. Qed.

(** ** A program building [Node(MkP, Leaf, Leaf)] in its bootstrap region

    [let p : P@L^{R.(Node,1)} = MkP L^{R.(Node,1)} in
     letloc L1^R = advanceField(L^R, Node, 1, P@L^{R.(Node,1)}) in
     letloc L2^R = advanceTags(L1^R, Node) in
     let y : Tree@L2^R = Leaf L2^R in
     letloc L3^R = after(Tree@L2^R) in
     let z : Tree@L3^R = Leaf L3^R in
     Node L^R [p; y; z]],
    at bootstrap region [R] of type [Tree] and atom [L]. It exercises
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
Notation Ac a := ({[Rb := Started (fam_const DD Tree a)]} : AEnv).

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
Definition A2 : AEnv := {[Rb := Started (fam_point (fam_const DD Tree Lb) [] L1)]}.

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

Definition e7 : Expr := EData Node (lr Lb) [VVar vp; VVar vy; VVar vz].
Definition e6 : Expr := ELet vz (MkLTy Tree (lr L3)) (EData Leaf (lr L3) []) e7.
Definition e5 : Expr := ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2))) e6.
Definition e4 : Expr := ELet vy (MkLTy Tree (lr L2)) (EData Leaf (lr L2) []) e5.
Definition e3 : Expr := ELetLoc (lr L2) (LAdvTags (lr L1) Node) e4.
Definition e2 : Expr := ELetLoc (lr L1) (LAdvField (lr Lb) Node 1 (MkLTy P lf)) e3.
Definition e1 : Expr := ELet vp (MkLTy P lf) (EData MkP lf []) e2.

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

Definition prog_node : Top := MkTop DD [] e1.
Definition tprog : rtree TLabel := RNode (MkTLabel (RProgram Rb Lb) (JProg (MkPrJ Θb prog_node tT Ωf))) [t1].

Lemma Θb_Rb : Θb !! Rb = Some Tree.
Proof. reflexivity. Qed.

Lemma PathOf_Tree_N1 : PathOf DD Tree [κN1].
Proof. apply paths_Tree. by right. Qed.

(** *** The leaf [MkP L^{R.(Node,1)}] *)

Lemma valid_t1leaf : TValid DD [] t1leaf.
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

Lemma valid_jv x t : Γ6 !! x = Some t → lty_loc t ∈ Σ6 → TyAt DD Θb (loc_pos (lty_loc t)) (lty_ty t) →
  TValid DD [] (leaf RVar (jv x t)).
Proof. intros H1 H2 H3. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity. Qed.

Lemma valid_t7 : TValid DD [] t7.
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

Lemma TyAt_root_Tree τ : TyAt DD Θb pR τ ↔ τ = Tree.
Proof.
  split.
  - intros (τR & HΘ & Ht). simpl in *. injection HΘ as <-. by apply TypeAt_nil_inv in Ht.
  - intros ->. tyat.
Qed.

Lemma PathsAt_root_Tree πc : PathsAt DD Θb pR πc ↔ πc = [] ∨ πc = [κN1].
Proof.
  unfold PathsAt. split.
  - intros (τ & Hτ%TyAt_root_Tree & Hp). subst. by apply paths_Tree.
  - intros Hπ. exists Tree. split; [by apply TyAt_root_Tree|by apply paths_Tree].
Qed.

Lemma DescAt_root_Tree q : DescAt DD Θb pR q ↔ q = [] ∨ q = [κN1].
Proof.
  unfold DescAt. simpl. split.
  - intros (τR & [= <-] & Hd). by apply paths_Tree, Desc_root.
  - intros Hq. exists Tree. split; [done|]. by apply Desc_root, paths_Tree.
Qed.

Lemma PathsReg_Tree π : PathsReg DD Θb Rb π ↔ π = [] ∨ π = [κN1].
Proof.
  unfold PathsReg. split.
  - intros (τR & [= <-] & Hp). by apply paths_Tree.
  - intros Hπ. exists Tree. split; [done|by apply paths_Tree].
Qed.

(** *** [Leaf L3^R] and [Leaf L2^R] *)

Lemma valid_t6leaf : TValid DD [] t6leaf.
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
  - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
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

Lemma valid_t4leaf : TValid DD [] t4leaf.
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
  - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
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

Lemma valid_t6 : TValid DD [] t6.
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

Lemma valid_t5 : TValid DD [] t5.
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

Lemma valid_t4 : TValid DD [] t4.
Proof.
  apply adequacy_Let. exists t4leaf, t5. split_and!; [done|apply valid_t4leaf|apply valid_t5|eprem|eprem].
Qed.

(** *** [letloc L2^R = advanceTags(L1^R, Node)] *)

Lemma N2_roots x : x ∈ N2 → pos_path (loc_pos x) = [].
Proof. unfold N2, N1. set_unfold. by intros [->| ->]. Qed.

Lemma valid_t3 : TValid DD [] t3.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + unfold N2. set_solver.
    + exists Tree. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!; [tyat|apply InCtors_Tree_Node|simpl; lia|].
      split_and!; [lia|done|]. exists [Lb; L1]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists L1, Lb, P. split_and!; [done|done|apply tof_Node_1|reflexivity].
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

Lemma valid_t2 : TValid DD [] t2.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold N1. set_solver.
    + unfold Σ1. set_solver.
    + unfold U1. set_solver.
    + apply tof_Node_1.
    + by apply FieldChain_one.
    + apply fresh_t2.
    + set_solver.
    + done.
  - exists t3. split_and!; [done|apply valid_t3|]. simpl. split_and!; try done.
Qed.

Lemma valid_t1 : TValid DD [] t1.
Proof.
  apply adequacy_Let. exists t1leaf, t2. split_and!; [done|apply valid_t1leaf|apply valid_t2|eprem|eprem].
Qed.

(** *** The program *)

Lemma valid_tprog : TValid DD [] tprog.
Proof.
  apply adequacy_Program. split_and!.
  - unfold Rule_Program. simpl. split_and!.
    + done.
    + done.
    + apply DD_wf.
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
Theorem ex_program_node : Derives DD [] tprog (JProg (MkPrJ Θb prog_node tT Ωf)).
Proof. split; [apply valid_tprog|done]. Qed.

Corollary ex_program_node_typing : Typing DD [] (JProg (MkPrJ Θb prog_node tT Ωf)).
Proof. apply Typing_iff_tree. eexists. apply ex_program_node. Qed.
