(** * An After at a function's result root; D₂ at a nonempty output prefix

    [h : ∀_{L_x^{R_x}, L^R}. P@L_x^{R_x} → Tree@L^R], whose body is
    [Examples.Typing]'s [Node(MkP, Leaf, Leaf)] builder [e1] (its argument
    unused):
    [let p = MkP L^{R.(Node,1)} in letloc L1^R = advanceField(L^R, Node, 1, …) in
     letloc L2^R = advanceTags(L1^R, Node) in let y = Leaf L2^R in
     letloc L3^R = after(Tree@L2^R) in let z = Leaf L3^R in Node L^R [p; y; z]].
    - [ex_after_root_occupied]: the T-LetLoc-After node binds [L3^{R.ε}], at
      the result region's root; lem:function-result-root-pending, applied at
      its address in [h]'s T-FunctionDef derivation, gives a location at
      [R.ε] in its own input pending set ([L^R], still pending: the
      constructor at the end writes it).
    - [ex_call_stage_prefix]: the call [h [L_a^{R_o.(MkBox,2)}; L_o^{R_o.(MkBox,1)}] (a)]
      in a caller typed by T-App: the output location is at the nonempty
      prefix [(MkBox,1)] in [R_o : Box], and the argument's location
      shares the actual region [R_o] at another field. With the supply
      [p', L1', L2', y', L3', z'] (nonempty), [call_stage_dapp] builds [D₂]
      from [h]'s own body child, and [D₃] deriving D-App's
      location-substitution stage.
    - [ex_after_guard]: at the After node's address, [D₂]'s node is a
      T-LetLoc-After at [R_o.(MkBox,1)]: the rule's guard ([π ≠ [] → ∃ L_x,
      L_x^{ρ} ∈ N]) is live there, and holds ([D₂] is valid).
    - [ex_call_stage_at]: [call_stage_at] at the step itself (premises by
      inversion): the reduct is [dapp_prepare]'s at the step's own supply.
    - Raw rule test ([raw_after_guard]): the After rule instance at that
      position, its input pending set emptied, fails at the guard alone. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage
  Examples.Foundations Examples.TypingLib Examples.Typing.

Notation Rx := (MkRegion 91).
Notation Lx := (MkAtom 91).
Notation vx := (MkVar 91).
Notation Ro := (MkRegion 92).
Notation Lo := (MkAtom 92).
Notation La := (MkAtom 93).
Notation va := (MkVar 93).
Notation vh := (MkVar 94).
Notation vp' := (MkVar 95).
Notation vy' := (MkVar 96).
Notation vz' := (MkVar 97).
Notation L1' := (MkAtom 95).
Notation L2' := (MkAtom 96).
Notation L3' := (MkAtom 97).
Notation lx := (MkLoc Lx (MkPos Rx [])).
Notation κB1 := (MkKey MkBox 1).
Notation κB2 := (MkKey MkBox 2).
Notation lout := (MkLoc Lo (MkPos Ro [κB1])).
Notation loutN := (MkLoc Lo (MkPos Ro [κB1; κN1])).
Notation la := (MkLoc La (MkPos Ro [κB2])).

(** [Examples.Typing]'s body, at given binders. *)
Definition body (p y z : Var) (a1 a2 a3 : Atom) : Expr :=
  ELet p (MkLTy P lf) (EData MkP lf [])
    (ELetLoc (lr a1) (LAdvField (lr Lb) Node 1 (MkLTy P lf))
      (ELetLoc (lr a2) (LAdvTags (lr a1) Node)
        (ELet y (MkLTy Tree (lr a2)) (EData Leaf (lr a2) [])
          (ELetLoc (lr a3) (LAfter (MkLTy Tree (lr a2)))
            (ELet z (MkLTy Tree (lr a3)) (EData Leaf (lr a3) [])
              (EData Node (lr Lb) [VVar p; VVar y; VVar z])))))).

Lemma body_e1 : body vp vy vz L1 L2 L3 = e1.
Proof. reflexivity. Qed.

Definition ts_h : Scheme := MkScheme [(Lx, Rx); (Lb, Rb)] [MkLTy P lx] tT.
Definition fd_h : FunDecl := MkFunDecl vh ts_h [vx] e1.
Definition FDh : list FunDecl := [fd_h].

Definition Θh : Theta := {[Rb := Tree; Rx := P; Ro := Box]}.

(** ** The body's derivation, at T-FunctionDef's contexts *)

Definition Γ0 : TEnv := <[vx := MkLTy P lx]> ∅.
Definition Σ0 : LocSet := {[lx]} ∪ ∅.
Definition Ch1 : CEnv := <[lr L1 := LAdvField (lr Lb) Node 1 (MkLTy P lf)]> ∅.
Definition Ch2 : CEnv := <[lr L2 := LAdvTags (lr L1) Node]> Ch1.
Definition Ch3 : CEnv := <[lr L3 := LAfter (MkLTy Tree (lr L2))]> Ch2.
Definition Γh1 : TEnv := <[vp := MkLTy P lf]> Γ0.
Definition Σh1 : LocSet := Σ0 ∪ {[lf]}.
Definition Γh4 : TEnv := <[vy := MkLTy Tree (lr L2)]> Γh1.
Definition Σh4 : LocSet := Σh1 ∪ {[lr L2]}.
Definition Γh6 : TEnv := <[vz := MkLTy Tree (lr L3)]> Γh4.
Definition Σh6 : LocSet := Σh4 ∪ {[lr L3]}.

Lemma fun_ctx_h : fun_ctx fd_h = MkTyCtx Γ0 Σ0 ∅.
Proof. reflexivity. Qed.

Definition jvh (x : Var) (t : LTy) : EJ := MkEJ Θh (MkTyCtx Γh6 Σh6 Ch3) Ω6 (EVal (VVar x)) t Ω6.

Definition h7 : rtree TLabel :=
  RNode (MkTLabel (RData [P; Tree; Tree] [L1] [L2; L3]) (JExp (MkEJ Θh (MkTyCtx Γh6 Σh6 Ch3) Ω6 e7 tT Ωf)))
    [leaf RVar (jvh vp (MkLTy P lf)); leaf RVar (jvh vy (MkLTy Tree (lr L2))); leaf RVar (jvh vz (MkLTy Tree (lr L3)))].
Definition h6leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx Γh4 Σh4 Ch3) Ω5 (EData Leaf (lr L3) []) (MkLTy Tree (lr L3)) Ω6).
Definition h6 : rtree TLabel := RNode (MkTLabel (RLet Ω6) (JExp (MkEJ Θh (MkTyCtx Γh4 Σh4 Ch3) Ω5 e6 tT Ωf))) [h6leaf; h7].
Definition h5 : rtree TLabel := RNode (MkTLabel RAfter (JExp (MkEJ Θh (MkTyCtx Γh4 Σh4 Ch2) Ω4 e5 tT Ωf))) [h6].
Definition h4leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx Γh1 Σh1 Ch2) Ω3 (EData Leaf (lr L2) []) (MkLTy Tree (lr L2)) Ω4).
Definition h4 : rtree TLabel := RNode (MkTLabel (RLet Ω4) (JExp (MkEJ Θh (MkTyCtx Γh1 Σh1 Ch2) Ω3 e4 tT Ωf))) [h4leaf; h5].
Definition h3 : rtree TLabel :=
  RNode (MkTLabel (RTags [P; Tree; Tree] Lb) (JExp (MkEJ Θh (MkTyCtx Γh1 Σh1 Ch1) Ω2 e3 tT Ωf))) [h4].
Definition h2 : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx Γh1 Σh1 ∅) Ω1 e2 tT Ωf))) [h3].
Definition h1leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx Γ0 Σ0 ∅) Ω0 (EData MkP lf []) (MkLTy P lf) Ω1).
Definition h1 : rtree TLabel := RNode (MkTLabel (RLet Ω1) (JExp (MkEJ Θh (MkTyCtx Γ0 Σ0 ∅) Ω0 e1 tT Ωf))) [h1leaf; h2].

Lemma valid_h1leaf : TValid DD FDh h1leaf.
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
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. simpl in *. lia.
  - intros π' Lx' Hp Hne. apply paths_P in Hp. done.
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

Lemma valid_jvh x t : Γh6 !! x = Some t → lty_loc t ∈ Σh6 → TyAt DD Θh (loc_pos (lty_loc t)) (lty_ty t) →
  TValid DD FDh (leaf RVar (jvh x t)).
Proof. intros H1 H2 H3. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity. Qed.

Lemma valid_h7 : TValid DD FDh h7.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. simpl. split_and!.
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
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. unfold N4. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [apply N4_roots|done].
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
    + split_and!; [apply valid_jvh; [reflexivity|unfold Σh6, Σh4, Σh1; set_solver|tyat]| |intros ?; lia].
      intros _. exists P. split; [done|]. eprem.
    + split_and!; [apply valid_jvh; [reflexivity|unfold Σh6, Σh4, Σh1; set_solver|tyat]|intros ?; lia|].
      intros _. exists L2. split; [done|]. eprem.
    + split_and!; [apply valid_jvh; [reflexivity|unfold Σh6, Σh4, Σh1; set_solver|tyat]|intros ?; lia|].
      intros _. exists L3. split; [done|]. eprem.
Qed.

Lemma TyAt_root_Tree_h τ : TyAt DD Θh pR τ ↔ τ = Tree.
Proof.
  split.
  - intros (τR & HΘ & Ht). simpl in *. injection HΘ as <-. by apply TypeAt_nil_inv in Ht.
  - intros ->. tyat.
Qed.

Lemma PathsAt_root_Tree_h πc : PathsAt DD Θh pR πc ↔ πc = [] ∨ πc = [κN1].
Proof.
  unfold PathsAt. split.
  - intros (τ & Hτ%TyAt_root_Tree_h & Hp). subst. by apply paths_Tree.
  - intros Hπ. exists Tree. split; [by apply TyAt_root_Tree_h|by apply paths_Tree].
Qed.

Lemma DescAt_root_Tree_h q : DescAt DD Θh pR q ↔ q = [] ∨ q = [κN1].
Proof.
  unfold DescAt. simpl. split.
  - intros (τR & [= <-] & Hd). by apply paths_Tree, Desc_root.
  - intros Hq. exists Tree. split; [done|]. by apply Desc_root, paths_Tree.
Qed.

Lemma valid_h6leaf : TValid DD FDh h6leaf.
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
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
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

Lemma valid_h4leaf : TValid DD FDh h4leaf.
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
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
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

Lemma valid_h6 : TValid DD FDh h6.
Proof. apply adequacy_Let. exists h6leaf, h7. split_and!; [done|apply valid_h6leaf|apply valid_h7|eprem|eprem]. Qed.

Ltac unfold_h := unfold Γh6, Γh4, Γh1, Γ0, Σh6, Σh4, Σh1, Σ0, Ch3, Ch2, Ch1, N0, N1, N2, N3, N4, N5, U1, U4, U6 in *.
Ltac fresh_set_h := apply Fresh_locset_iff; intros ?x ?Hx; unfold_h; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv_h := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold_h; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac fresh_cenv_h := apply Fresh_cenv_iff; intros ?l ?le ?Hx; unfold_h; map_cases Hx; (split; by_decide).

Lemma fresh_h5 : FreshCtx (NAtom L3) (MkTyCtx Γh4 Σh4 Ch2) (MkAlCtx (Ac L2) N4 U4).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [fresh_tenv_h|fresh_set_h|fresh_cenv_h|by apply AFresh_atom_const|fresh_set_h|fresh_set_h].
Qed.

Lemma fresh_h3 : FreshCtx (NAtom L2) (MkTyCtx Γh1 Σh1 Ch1) (MkAlCtx A2 N2 U1).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [fresh_tenv_h|fresh_set_h|fresh_cenv_h| |fresh_set_h|fresh_set_h].
  apply AFresh_atom. intros R f π L' HA Hf. unfold A2 in HA.
  apply lookup_singleton_Some in HA as [_ [= <-]]. unfold fam_point in Hf.
  destruct (decide (π = [])); [by injection Hf as <-|]. by apply fam_const_Some in Hf as [-> _].
Qed.

Lemma fresh_h2 : FreshCtx (NAtom L1) (MkTyCtx Γh1 Σh1 ∅) (MkAlCtx (Ac Lb) N1 U1).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [fresh_tenv_h|fresh_set_h|unfold Fresh; by_decide|by apply AFresh_atom_const|fresh_set_h|fresh_set_h].
Qed.

Lemma valid_h5 : TValid DD FDh h5.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold Σh4. set_solver.
    + tyat.
    + unfold U4. set_solver.
    + unfold N4. set_solver.
    + done.
    + intros πc Lx' _ Hne. apply root_set_no_descendant; [apply N4_roots|done].
    + apply fresh_h5.
    + set_solver.
    + done.
  - exists h6. split_and!; [done|apply valid_h6|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. unfold N4, N5. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by left; set_solver
                |by right; exists []; split; [apply DescAt_root_Tree_h; by left|]
                |by right; exists [κN1]; split; [apply DescAt_root_Tree_h; by right|]].
      * intros [Hx|(q & Hq%DescAt_root_Tree_h & ->)]; [set_solver|destruct Hq as [->| ->]; set_solver].
Qed.

Lemma valid_h4 : TValid DD FDh h4.
Proof. apply adequacy_Let. exists h4leaf, h5. split_and!; [done|apply valid_h4leaf|apply valid_h5|eprem|eprem]. Qed.

Lemma valid_h3 : TValid DD FDh h3.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + unfold N2. set_solver.
    + exists Tree. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!; [tyat|apply InCtors_Tree_Node|simpl; lia|].
      split_and!; [lia|done|]. exists [Lb; L1]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists L1, Lb, P. split_and!; [done|done|apply tof_Node_1|reflexivity].
    + eapply CR_step; [reflexivity|done|]. apply CR_base. by apply notin_fieldlinks_none.
    + intros κ π' Lx' _ Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [apply N2_roots|done].
    + apply fresh_h3.
    + set_solver.
    + done.
  - exists h4. split_and!; [done|apply valid_h4|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|by apply const_support in Hf].
    + intros x. unfold N2, N1, N3. split.
      * intros Hx. split.
        -- set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
             first [by left; set_solver
                   |by right; exists []; split; [apply DescAt_root_Tree_h; by left|]
                   |by right; exists [κN1]; split; [apply DescAt_root_Tree_h; by right|]].
        -- intros (κ & π' & Hp%PathsAt_root_Tree_h & Hne & _). destruct Hp as [|[= -> ->]]; [done|]. done.
      * intros [[Hx|(q & Hq%DescAt_root_Tree_h & ->)] _]; [set_solver|]. destruct Hq as [->| ->]; set_solver.
Qed.

Lemma valid_h2 : TValid DD FDh h2.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold N1. set_solver.
    + unfold Σh1. set_solver.
    + unfold U1. set_solver.
    + apply tof_Node_1.
    + by apply FieldChain_one.
    + apply fresh_h2.
    + set_solver.
    + done.
  - exists h3. split_and!; [done|apply valid_h3|]. simpl. split_and!; try done.
Qed.

Lemma valid_h1 : TValid DD FDh h1.
Proof. apply adequacy_Let. exists h1leaf, h2. split_and!; [done|apply valid_h1leaf|apply valid_h2|eprem|eprem]. Qed.

Lemma cc_h1 : ClauseComplete h1.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) h1)
    by (unfold h1, h1leaf, h2, h3, h4, h4leaf, h5, h6, h6leaf, h7, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

(** ** [h]'s T-FunctionDef derivation *)

Lemma N0_iff_h x : x ∈ N0 ↔ ∃ π, PathsReg DD Θh Rb π ∧ x = MkLoc Lb (MkPos Rb π).
Proof.
  unfold N0, PathsReg. assert (HΘ : Θh !! Rb = Some Tree) by reflexivity. rewrite HΘ. split.
  - intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]];
      (split; [|done]); exists Tree; (split; [done|]); apply paths_Tree; by (left + right).
  - intros (π & (τR & [= <-] & Hp%paths_Tree) & ->). destruct Hp as [->| ->]; set_solver.
Qed.

Lemma form_h : SchemeForm ts_h.
Proof.
  split_and!; [done| |by exists (Lb, Rb)].
  intros [|i] a Ha; simpl in Ha; [|by destruct i]. injection Ha as <-. by exists (Lx, Rx).
Qed.

Definition tfun_h : rtree TLabel := RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θh fd_h))) [h1].

Lemma valid_tfun_h : TValid DD FDh tfun_h.
Proof.
  apply adequacy_FunDef. split.
  - unfold Rule_FunDef. simpl. split_and!.
    + apply form_h.
    + done.
    + by_decide.
    + apply NoDup_singleton.
    + by exists Tree.
    + set_solver.
  - exists h1. split_and!; [done|apply valid_h1|]. simpl. split_and!; try done.
    + exists Tree. split; done.
    + intros x. apply N0_iff_h.
    + exists Tree. split; done.
Qed.

Lemma cc_tfun_h : ClauseComplete tfun_h.
Proof. apply ClauseComplete_node. split; [by intros n Hn|]. constructor; [|constructor]. apply cc_h1. Qed.

(** ** The call *)

Definition main_h : Expr := EApp vh [la; lout] [VVar va].
Definition Γc : TEnv := {[va := MkLTy P la]}.
Definition Σc : LocSet := {[la]}.
Definition Acall : AEnv := {[Ro := Started (fam_const DD Box Lo)]}.
Definition Ncall : LocSet := {[lout; loutN]}.
Definition Ωcall : AlCtx := MkAlCtx Acall Ncall ∅.

Definition tapp_h : rtree TLabel :=
  RNode (MkTLabel (RApp ts_h [vx] e1)
    (JExp (MkEJ Θh (MkTyCtx Γc Σc ∅) Ωcall main_h (MkLTy Tree lout) (MkAlCtx Acall ∅ (∅ ∪ {[lout]})))))
    [leaf RVar (MkEJ Θh (MkTyCtx Γc Σc ∅) Ωcall (EVal (VVar va)) (MkLTy P la) Ωcall)].

Lemma lookup_h : FunctionLookup FDh vh ts_h [vx] e1.
Proof. exists fd_h. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'. Qed.

Lemma cons_h : ∀ i k qi qk li lk, sch_quant ts_h !! i = Some qi → sch_quant ts_h !! k = Some qk →
  [la; lout] !! i = Some li → [la; lout] !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk.
Proof. intros [|[|i]] [|[|k]] qi qk li lk Hi Hk Hli Hlk Hr; simpl in *; simplify_eq; done. Qed.

Lemma valid_tapp_h : TValid DD FDh tapp_h.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply lookup_h.
    + apply form_h.
    + done.
    + done.
    + apply cons_h.
    + done.
    + done.
    + tyat.
    + unfold Ncall. set_solver.
    + by apply notin_fieldlinks_none.
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * by apply notin_fieldlinks_none.
      * intros (l1 & le & Hl1 & _). done.
      * intros Lx' Hin. unfold Ncall in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
    + reflexivity.
    + intros x. unfold Ncall. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
      set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
    + done.
  - done.
  - intros [|i] v k Hv Hk; simpl in *; simplify_eq. split.
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σc; set_solver|tyat|reflexivity].
    + exists (MkLTy P lx), la. split_and!; [done|done|]. eprem.
Qed.

Definition sup_h : list Name := [NVar vp'; NAtom L1'; NAtom L2'; NVar vy'; NAtom L3'; NVar vz'].
Definition e1' : Expr := body vp' vy' vz' L1' L2' L3'.

Lemma freshen_h : freshen sup_h e1 = Some e1'.
Proof. reflexivity. Qed.

Lemma picks_h : FreshPicks Θh [] ∅ CHole main_h FDh sup_h.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [apply fresh_transition_iff; by_decide|]). apply Forall_nil_2. Qed.

Lemma sb_main_h : SinglyBoundAgainst (fill CHole main_h) FDh (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma step_h θ : vec_subst [vx] [VVar va] = Some θ →
  BasicStep DD FDh Θh [] ∅ CHole main_h Θh [] ∅ (vsub θ (dapp_stage2 ts_h [la; lout] e1')).
Proof.
  intros Hθ.
  apply (D_App DD FDh Θh [] ∅ CHole vh [la; lout] [VVar va] ts_h [vx] e1 [(Lx, Rx); (Lb, Rb)] [MkLTy P lx] tT sup_h).
  - apply lookup_h.
  - reflexivity.
  - apply form_h.
  - done.
  - done.
  - done.
  - apply cons_h.
  - apply dapp_sigma_wf; [done|by_decide|apply cons_h].
  - apply picks_h.
  - apply freshen_h.
  - exact Hθ.
  - by_decide.
Qed.

Lemma ok_h : ∀ fd, fd ∈ FDh → fd_name fd = vh → ∃ Nb ks,
  TValid DD FDh (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θh fd))) ks) ∧
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θh fd))) ks).
Proof. intros fd ->%elem_of_list_singleton _. exists ∅, [h1]. split; [apply valid_tfun_h|apply cc_tfun_h]. Qed.

Lemma agree_h : ∀ fd, fd ∈ FDh → SchemeAgree DD Θh (fd_scheme fd).
Proof.
  intros fd ->%elem_of_list_singleton. split; [|reflexivity].
  intros a Ha. apply elem_of_list_singleton in Ha as ->. reflexivity.
Qed.

(** ** The After at the result root is occupied *)

(** The After node sits at address [[0; 1; 0; 0; 1]] of [h]'s
    T-FunctionDef derivation (body child, T-Let's continuation,
    advanceField, advanceTags, T-Let's continuation), binding [L3^{R.ε}].
    The theorem, at that address of the body child, gives a location at
    [R.ε] in the node's own input pending set. Here it is [L^R]; the
    allocation entry the node reads, [L2^R], is not pending. *)
Example ex_after_root_occupied :
  label_at tfun_h [0; 1; 0; 0; 1] = Some (rlabel h5) ∧ lrule (rlabel h5) = RAfter ∧
  lconcl (rlabel h5) = JExp (MkEJ Θh (MkTyCtx Γh4 Σh4 Ch2) (MkAlCtx (Ac L2) N4 U4)
    (ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2))) e6) tT Ωf) ∧
  loc_pos (lr L3) = MkPos (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd_h))))) [] ∧
  (∃ Lx', MkLoc Lx' (MkPos Rb []) ∈ N4) ∧
  lr Lb ∈ N4 ∧ lr L2 ∉ N4.
Proof.
  do 4 (split; [reflexivity|]). split.
  - destruct (lem_function_result_root_pending DD FDh Θh (fill CHole main_h) (MkAtom 120) (MkRegion 120) 0 fd_h ∅ [h1]
      sb_main_h eq_refl valid_tfun_h cc_tfun_h) as (k & Hk & Hall).
    injection Hk as <-.
    exact (Hall [1; 0; 0; 1] (rlabel h5) eq_refl _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl).
  - unfold N4. split; set_solver.
Qed.

(** ** D₂ and D₃ at the call, at a nonempty output prefix *)

Example ex_call_stage_prefix :
  TValid DD FDh tapp_h ∧
  (∃ θ, vec_subst [vx] [VVar va] = Some θ ∧
        BasicStep DD FDh Θh [] ∅ CHole main_h Θh [] ∅ (vsub θ (dapp_stage2 ts_h [la; lout] e1'))) ∧
  pos_path (loc_pos lout) = [κB1] ∧ pos_region (loc_pos la) = pos_region (loc_pos lout) ∧
  let t' := subst_fresh_tree sup_h (tc_G (fun_ctx fd_h)) e1 Θh h1 in
  let D2 := sl_tree Lb Rb Lo Ro [κB1] t' in
  let D3 := rl_tree (par_loc (dapp_sigma ts_h [la; lout]) Rb Ro) D2 in
  TValid DD FDh t' ∧ ClauseComplete t' ∧ AllNodes (AfterOK Rb) t' ∧
  TValid DD FDh D2 ∧ ClauseComplete D2 ∧ TValid DD FDh D3 ∧ ClauseComplete D3 ∧
  (∃ j, tconcl D3 = JExp j ∧ ej_e j = dapp_stage2 ts_h [la; lout] e1' ∧ ej_t j = MkLTy Tree lout).
Proof.
  split; [apply valid_tapp_h|]. split; [eexists; split; [reflexivity|apply step_h; reflexivity]|].
  split; [reflexivity|]. split; [reflexivity|]. cbv zeta.
  destruct (call_stage_dapp DD FDh Θh [] ∅ CHole vh [la; lout] [VVar va] ts_h [vx] e1 sup_h e1'
    (MkAtom 120) (MkRegion 120) ts_h [vx] e1 Γc Σc ∅ Acall Ncall ∅ (MkLTy Tree lout) (MkAlCtx Acall ∅ (∅ ∪ {[lout]}))
    [leaf RVar (MkEJ Θh (MkTyCtx Γc Σc ∅) Ωcall (EVal (VVar va)) (MkLTy P la) Ωcall)] fd_h ∅ [h1]
    lookup_h form_h eq_refl cons_h picks_h freshen_h valid_tapp_h sb_main_h ok_h agree_h ltac:(by left) eq_refl
    valid_tfun_h cc_tfun_h)
    as (_ & _ & _ & k & A2' & N0' & Ω2 & _ & Hk & _ & _ & _ & H).
  injection Hk as <-. cbv zeta in H.
  destruct H as (Hv' & Hcc' & _ & _ & _ & _ & _ & _ & H5 & HD2v & HD2cc & _ & HD3v & HD3cc & HD3c).
  change (loc_atom (lty_loc (sch_res ts_h))) with Lb in HD2v, HD2cc, HD3v, HD3cc, HD3c.
  change (pos_region (loc_pos (lty_loc (sch_res ts_h)))) with Rb in H5, HD2v, HD2cc, HD3v, HD3cc, HD3c.
  change (loc_atom lout) with Lo in HD2v, HD2cc, HD3v, HD3cc, HD3c.
  change (pos_region (loc_pos lout)) with Ro in HD2v, HD2cc, HD3v, HD3cc, HD3c.
  change (pos_path (loc_pos lout)) with [κB1] in HD2v, HD2cc, HD3v, HD3cc, HD3c.
  split; [exact Hv'|]. split; [exact Hcc'|]. split; [exact H5|]. split; [exact HD2v|]. split; [exact HD2cc|].
  split; [exact HD3v|]. split; [exact HD3cc|].
  eexists. split; [exact HD3c|split; reflexivity].
Qed.

(** ** The After guard in [D₂] *)

Definition D2h : rtree TLabel := sl_tree Lb Rb Lo Ro [κB1] (subst_fresh_tree sup_h (tc_G (fun_ctx fd_h)) e1 Θh h1).

(** At the After node's address, [D₂]'s node is a T-LetLoc-After binding
    [L3'^{R_o.(MkBox,1)}] (freshened, then sent by [σ_out]). *)
Lemma D2h_after : ∃ Θ0 Γ' Σ' C' A0 N U t0 e0 τ Ω0 ks,
  subtree_at D2h [1; 0; 0; 1] = Some (RNode (MkTLabel RAfter (JExp (MkEJ Θ0 (MkTyCtx Γ' Σ' C') (MkAlCtx A0 N U)
    (ELetLoc (MkLoc L3' (MkPos Ro [κB1])) (LAfter t0) e0) τ Ω0))) ks).
Proof. do 12 eexists. reflexivity. Qed.

(** Its position's path is nonempty, so Rule_After's guard requires a
    location at [R_o.(MkBox,1)] in the node's input pending set; [D₂] is
    valid ([ex_call_stage_prefix]), so its rule instance holds there and
    the guard supplies one. *)
Example ex_after_guard : ∃ Θ0 G0 A0 N U t0 e0 τ Ω0 ks,
  subtree_at D2h [1; 0; 0; 1] = Some (RNode (MkTLabel RAfter (JExp (MkEJ Θ0 G0 (MkAlCtx A0 N U)
    (ELetLoc (MkLoc L3' (MkPos Ro [κB1])) (LAfter t0) e0) τ Ω0))) ks) ∧
  Rule_After DD (MkEJ Θ0 G0 (MkAlCtx A0 N U) (ELetLoc (MkLoc L3' (MkPos Ro [κB1])) (LAfter t0) e0) τ Ω0) ∧
  pos_path (MkPos Ro [κB1]) ≠ [] ∧ ∃ Lx', MkLoc Lx' (MkPos Ro [κB1]) ∈ N.
Proof.
  destruct D2h_after as (Θ0 & Γ' & Σ' & C' & A0 & N & U & t0 & e0 & τ & Ω0 & ks & Hs).
  destruct ex_call_stage_prefix as (_ & _ & _ & _ & H). cbv zeta in H. destruct H as (_ & _ & _ & HD2v & _).
  pose proof (TValid_subtree _ _ _ HD2v Hs) as Hv. apply adequacy_After in Hv as [Hr _].
  exists Θ0, (MkTyCtx Γ' Σ' C'), A0, N, U, t0, e0, τ, Ω0, ks. split_and!; [exact Hs|exact Hr|done|].
  pose proof Hr as Hr'. unfold Rule_After in Hr'. destruct Hr' as (_ & _ & _ & _ & _ & _ & Hg & _). by apply Hg.
Qed.

(** Raw rule test: at that position, an After instance whose input
    pending set is empty fails, whatever its other components; its other
    conditions read [N] only as [l' ∉ N], [MkLoc Lx (ρ.π_c) ∉ N] and
    freshness for [N], each holding at [∅], so the guard alone rejects it.
    At a region root the guard is vacuous ([Examples.SubstLoc.ex_after_root]). *)
Example raw_after_guard Θ0 G0 A0 U t0 e0 τ Ω0 :
  ¬ Rule_After DD (MkEJ Θ0 G0 (MkAlCtx A0 ∅ U) (ELetLoc (MkLoc L3' (MkPos Ro [κB1])) (LAfter t0) e0) τ Ω0).
Proof.
  destruct G0 as [Γ' Σ' C']. unfold Rule_After. intros (_ & _ & _ & _ & _ & _ & Hg & _).
  destruct Hg as [Lx' Hx]; [done|]. by apply elem_of_empty in Hx.
Qed.

(** ** The step-level form *)

(** [call_stage_at] at the step itself: its premises are recovered by
    inversion, and the reduct is the executable preparation's at the
    step's own supply. *)
Example ex_call_stage_at :
  ∃ r', BasicStep DD FDh Θh [] ∅ CHole main_h Θh [] ∅ r' ∧
    ∃ sup, FreshPicks Θh [] ∅ CHole main_h FDh sup ∧ dapp_prepare FDh vh [la; lout] [VVar va] sup = Some r'.
Proof.
  pose proof (step_h _ eq_refl) as Hs. eexists. split; [exact Hs|].
  destruct (call_stage_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fd_h ∅ [h1]
    Hs valid_tapp_h sb_main_h ok_h agree_h ltac:(by left) eq_refl valid_tfun_h cc_tfun_h)
    as (ts & xs & e & sup & e1 & θ & k & A2' & N0' & Ω2 & _ & Hpk & _ & _ & _ & _ & _ & _ & Hprep & _).
  exists sup. split; [exact Hpk|exact Hprep].
Qed.
