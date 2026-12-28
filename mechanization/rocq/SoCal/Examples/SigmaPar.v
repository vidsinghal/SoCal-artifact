(** * Item ss:carry's [σ_par] step at a call of a typed function: example

    No T-App node is built: the argument's located type, and the
    caller's sets [Σ = {L_a^{R_a}}], [N = {L_o^{R_o}}] (which the step does
    not read), are given directly.

    [h : ∀_{L_p^{R_p}, L_h^{R_h}}. P@L_p^{R_p} → Tree@L_h^{R_h}],
    [h x = letregion R₉ : P in let y : P@L_p^{R_p} = x in Leaf L_h^{R_h}],
    called as [h [L_a^{R_a}, L_o^{R_o}] (L_a^{R_a})].

    - [valid_tfun_h]: T-FunctionDef types [h]; the body is read under the
      local region at [Θ[R₉ ↦ P]].
    - [freshen_h]: the supply [R₉', y'] (nonempty) freshens the body to
      [letregion R₉' in let y' = x in Leaf L_h^{R_h}]; the picks are fresh
      for the transition ([picks_h]).
    - [D2_h]: lem:subst-loc ([lem_subst_loc], every condition checked)
      carries the freshened body's derivation by [σ_out = [L_h^{R_h} ↦
      L_o^{R_o}]]. This instance of item ss:carry's hypothesis is
      established here directly; it is not derived in general.
    - [ex_sigma_par_call]: [sigma_par_carry_call] carries that derivation
      by [σ_par]: the parameter [L_p^{R_p}] goes to the actual [L_a^{R_a}],
      the local region [R₉'] is fixed, and the result is [Tree@L_o^{R_o}];
      the carried term is [σ]'s own image of the freshened body. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Subst Results.Subst
  Results.OutputAtoms LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare Admission Results.Admission
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar
  Examples.Foundations Examples.TypingLib Examples.Typing.

Notation Rp := (MkRegion 71).
Notation Rh := (MkRegion 72).
Notation Ra := (MkRegion 73).
Notation Ro := (MkRegion 74).
Notation R9 := (MkRegion 75).
Notation R9' := (MkRegion 76).
Notation Lp := (MkAtom 71).
Notation Lh := (MkAtom 72).
Notation La := (MkAtom 73).
Notation Lo := (MkAtom 74).
Notation vh := (MkVar 71).
Notation vx := (MkVar 72).
Notation vy := (MkVar 73).
Notation vy' := (MkVar 74).
Notation lp := (MkLoc Lp (MkPos Rp [])).
Notation lh := (MkLoc Lh (MkPos Rh [])).
Notation lhN := (MkLoc Lh (MkPos Rh [κN1])).
Notation la := (MkLoc La (MkPos Ra [])).
Notation lout := (MkLoc Lo (MkPos Ro [])).

Definition ts_h : Scheme := MkScheme [(Lp, Rp); (Lh, Rh)] [MkLTy P (loc_root Lp Rp)] (MkLTy Tree (loc_root Lh Rh)).
Definition body_h (R : Region) (y : Var) : Expr :=
  ELetRegion R P (ELet y (MkLTy P lp) (EVal (VVar vx)) (EData Leaf lh [])).
Definition fd_h : FunDecl := MkFunDecl vh ts_h [vx] (body_h R9 vy).
Definition FDh : list FunDecl := [fd_h].

Definition Θh : Theta := {[Rp := P; Rh := Tree; Ra := P; Ro := Tree]}.
Definition Ah : AEnv := {[Rh := Started (fam_const DD Tree Lh)]}.
Definition Nh : LocSet := {[lh; lhN]}.
Definition Γh : TEnv := list_to_map (zip [vx] [MkLTy P (loc_root Lp Rp)]).
Definition Σh : LocSet := list_to_set [loc_root Lp Rp].

Lemma fun_ctx_h : fun_ctx fd_h = MkTyCtx Γh Σh ∅.
Proof. reflexivity. Qed.

(** ** The body's derivation, at a fresh local region [R] and variable [y] *)

Section body.
  Context (R : Region) (y : Var) (HR : Θh !! R = None) (HRn : R ≠ Rh ∧ R ≠ Rp ∧ R ≠ Ra ∧ R ≠ Ro).
  Notation ΘR := (<[R := P]> Θh).
  Notation AR := (<[R := Unstarted]> Ah).

  Definition tv_h : rtree TLabel :=
    leaf RVar (MkEJ ΘR (MkTyCtx Γh Σh ∅) (MkAlCtx AR Nh ∅) (EVal (VVar vx)) (MkLTy P lp) (MkAlCtx AR Nh ∅)).
  Definition tleaf_h : rtree TLabel :=
    leaf (RData [] [] []) (MkEJ ΘR (MkTyCtx (<[y := MkLTy P lp]> Γh) (Σh ∪ {[lp]}) ∅) (MkAlCtx AR Nh ∅)
      (EData Leaf lh []) (MkLTy Tree lh) (MkAlCtx AR ∅ {[lh]})).
  Definition tlet_h : rtree TLabel :=
    RNode (MkTLabel (RLet (MkAlCtx AR Nh ∅)) (JExp (MkEJ ΘR (MkTyCtx Γh Σh ∅) (MkAlCtx AR Nh ∅)
      (ELet y (MkLTy P lp) (EVal (VVar vx)) (EData Leaf lh [])) (MkLTy Tree lh) (MkAlCtx AR ∅ {[lh]})))) [tv_h; tleaf_h].
  Definition tbody_h : rtree TLabel :=
    RNode (MkTLabel (RLetRegion AR {[lh]}) (JExp (MkEJ Θh (MkTyCtx Γh Σh ∅) (MkAlCtx Ah Nh ∅) (body_h R y)
      (MkLTy Tree lh) (MkAlCtx Ah ∅ {[lh]})))) [tlet_h].

  Lemma desc_AR : opt_rel AEnvEq (a_desc DD ΘR AR Rh [] Lh) (Some AR).
  Proof.
    assert (a_desc DD ΘR AR Rh [] Lh = Some (<[Rh := Started (fam_desc DD Tree [] Lh (fam_const DD Tree Lh))]> AR))
      as -> by (apply a_desc_Some; eexists _, _; split_and!;
        [rewrite lookup_insert_ne by naive_solver; reflexivity|constructor|
         rewrite lookup_insert_ne by naive_solver; reflexivity|done]).
    simpl. intros r. destruct (decide (r = Rh)) as [->|Hne].
    - rewrite lookup_insert, lookup_insert_ne by naive_solver. unfold Ah. rewrite lookup_singleton. simpl.
      intros π. unfold fam_desc, fam_const.
      destruct (decide (Desc DD Tree [] π)) as [Hd|Hd]; [by rewrite decide_True by (by apply Desc_root)|].
      by rewrite decide_False by (by rewrite <-Desc_root).
    - rewrite lookup_insert_ne by done. destruct (AR !! r) as [[]|]; simpl; done.
  Qed.

  Lemma valid_tleaf_h : TValid DD FDh tleaf_h.
  Proof.
    apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
    unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
    - done.
    - apply InCtors_Tree_Leaf.
    - eexists. split; [rewrite lookup_insert_ne by naive_solver; reflexivity|apply type_at_exact_spec; reflexivity].
    - done.
    - done.
    - done.
    - intros jj H1 H2. lia.
    - intros H. lia.
    - intros k H1 H2. lia.
    - unfold Nh. set_solver.
    - by apply notin_fieldlinks_none.
    - intros jj a H1 H2. lia.
    - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
      unfold Nh in Hin. set_unfold in Hin. destruct Hin as [[=]|[= ->]].
      split; [done|]. by exists Node, 1, [].
    - intros H. lia.
    - intros _. exists Lh. split_and!; [done| |unfold Nh; set_solver].
      exists Tree. split_and!; [rewrite lookup_insert_ne by naive_solver; reflexivity|constructor|].
      right. exists (fam_const DD Tree Lh), Lh. split_and!; [rewrite lookup_insert_ne by naive_solver; reflexivity|
        apply fam_const_Some; split; [done|constructor]|done].
    - intros jj H1 H2. lia.
    - intros tt a Ha. done.
    - apply desc_AR.
    - intros x. unfold Nh. split; [set_solver|].
      intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [->| ->]; [done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
    - intros x. split.
      + intros ->%elem_of_singleton. by right.
      + intros [(Hx & _ & _)| ->]; set_solver.
  Qed.

  Lemma valid_tbody_h : TValid DD FDh tbody_h.
  Proof.
    apply adequacy_LetRegion. split.
    - unfold Rule_LetRegion. simpl. split_and!.
      + done.
      + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
        * apply Fresh_tenv_iff. intros x t Hx. unfold Γh in Hx. simpl in Hx. map_cases Hx.
          split; [intros [=]|]. unfold lty_names, loc_names, pos_names. simpl. set_solver.
        * apply Fresh_locset_iff. intros x Hx. unfold Σh in Hx. simpl in Hx. apply elem_of_union in Hx as [->%elem_of_singleton|Hx];
            [|set_solver]. unfold loc_names, pos_names. simpl. set_solver.
        * unfold Fresh. simpl. set_solver.
        * intros Ho. apply AEnvOcc_region in Ho as Ho'. unfold Ah in Ho'. destruct Ho' as [s Hs].
          apply lookup_singleton_Some in Hs as [Hs _]. naive_solver.
        * apply Fresh_locset_iff. intros x Hx. unfold Nh in Hx. set_unfold in Hx.
          destruct Hx as [->| ->]; unfold loc_names, pos_names; simpl; set_solver.
        * unfold Fresh. simpl. set_solver.
      + simpl. naive_solver.
      + set_solver.
      + intros x Hx Hr. apply elem_of_singleton in Hx as ->. done.
      + unfold a_remove. rewrite delete_insert; [done|]. unfold Ah. rewrite lookup_singleton_ne; naive_solver.
      + apply set_eq. intros x. rewrite elem_of_filter. split; [|set_solver]. intros Hx. split; [|done].
        apply elem_of_singleton in Hx as ->. simpl. naive_solver.
    - exists tlet_h. split_and!; [done| |].
      + apply adequacy_Let. exists tv_h, tleaf_h. split_and!; [done| |apply valid_tleaf_h|eprem|eprem].
        apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σh; set_solver| |reflexivity].
        eexists. split; [rewrite lookup_insert_ne by naive_solver; reflexivity|constructor].
      + simpl. split_and!; try done. unfold a_insert, Ah. rewrite lookup_singleton_ne by naive_solver. done.
  Qed.

  Lemma cc_tbody_h : ClauseComplete tbody_h.
  Proof.
    intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tbody_h)
      by (unfold tbody_h, tlet_h, tv_h, tleaf_h, leaf;
          repeat match goal with
          | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
          | |- Forall _ _ => constructor
          end).
    by rewrite (H p lab Hl) in Hn.
  Qed.

  Lemma afterok_tbody_h : AllNodes (AfterOK Rh) tbody_h.
  Proof.
    unfold tbody_h, tlet_h, tv_h, tleaf_h, leaf.
    repeat match goal with
    | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [intros ?????????? Hr; discriminate|]
    | |- Forall _ _ => constructor
    end.
  Qed.
End body.

Lemma Nh_iff x : x ∈ Nh ↔ ∃ π, PathsReg DD Θh Rh π ∧ x = MkLoc Lh (MkPos Rh π).
Proof.
  unfold Nh, PathsReg. assert (HΘ : Θh !! Rh = Some Tree) by reflexivity. rewrite HΘ. split.
  - intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [MkKey Node 1]];
      (split; [|done]); exists Tree; (split; [done|]); apply paths_Tree; by (left + right).
  - intros (π & (τR & [= <-] & Hp%paths_Tree) & ->). destruct Hp as [->| ->]; set_solver.
Qed.

Definition tfun_h : rtree TLabel := RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θh fd_h))) [tbody_h R9 vy].

Lemma valid_tfun_h : TValid DD FDh tfun_h.
Proof.
  apply adequacy_FunDef. split.
  - unfold Rule_FunDef. simpl. split_and!.
    + split_and!; [done| |].
      * intros [|i] a Ha; simpl in Ha; [injection Ha as <-|done]. by exists (Lp, Rp).
      * by exists (Lh, Rh).
    + done.
    + by_decide.
    + apply NoDup_singleton.
    + by exists Tree.
    + set_solver.
  - exists (tbody_h R9 vy). split_and!; [done|apply valid_tbody_h; [reflexivity|naive_solver]|]. simpl. split_and!; try done.
    + exists Tree. split; done.
    + intros x. apply Nh_iff.
    + exists Tree. split; done.
Qed.

Lemma cc_tfun_h : ClauseComplete tfun_h.
Proof.
  apply ClauseComplete_node. split; [by intros n Hn|]. constructor; [|constructor]. apply cc_tbody_h.
Qed.

Lemma FunctionLookup_h : FunctionLookup FDh vh ts_h [vx] (body_h R9 vy).
Proof.
  exists fd_h. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'.
Qed.

(** ** The call and its supply *)

Definition main_h : Expr := EApp vh [la; lout] [VLoc la].
Definition sup_h : list Name := [NRegion R9'; NVar vy'].

Lemma freshen_h : freshen sup_h (body_h R9 vy) = Some (body_h R9' vy').
Proof. reflexivity. Qed.

Lemma picks_h : FreshPicks Θh [] ∅ CHole main_h FDh sup_h.
Proof.
  split; [by_decide|]. repeat constructor.
  - unfold Fresh. by_decide.
  - intros R0 [= <-]. rewrite not_elem_of_dom. reflexivity.
  - unfold Fresh. by_decide.
  - by intros R0 [=].
Qed.

Lemma sb_main_h : SinglyBoundAgainst (fill CHole main_h) FDh (MkAtom 79) (MkRegion 79).
Proof. by_decide. Qed.

(** A name absent from the body's root context, its allocation
    environment aside. *)
Ltac static_h H :=
  destruct H as [H|[H|[H|[H|[H|H]]]]]; cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in H;
  [apply elem_of_tenv_names in H as (x & t & Hx & [Hn|Hn]); unfold Γh in Hx; simpl in Hx; map_cases Hx;
     [discriminate|revert Hn; by_decide]
  |apply elem_of_locset_names in H as (l & Hl & Hn); unfold Σh in Hl; simpl in Hl;
     apply elem_of_union in Hl as [->%elem_of_singleton|Hl]; [revert Hn; by_decide|by apply elem_of_empty in Hl]
  |apply elem_of_cenv_names in H as (l & le & Hl & _); by rewrite lookup_empty in Hl
  |
  |apply elem_of_locset_names in H as (l & Hl & Hn); unfold Nh in Hl; set_unfold in Hl;
     destruct Hl as [->| ->]; revert Hn; by_decide
  |apply elem_of_locset_names in H as (l & Hl & Hn); by apply elem_of_empty in Hl].

(** ** [D₂]: lem:subst-loc at [σ_out] *)

Definition D2_h : rtree TLabel := sl_tree Lh Rh Lo Ro [] (tbody_h R9' vy').

Lemma D2_h_spec :
  TValid DD FDh D2_h ∧ ClauseComplete D2_h ∧
  tconcl D2_h = JExp (sl_ej Lh Rh Lo Ro [] (MkEJ Θh (MkTyCtx Γh Σh ∅) (MkAlCtx Ah Nh ∅) (body_h R9' vy')
    (MkLTy Tree lh) (MkAlCtx Ah ∅ {[lh]}))).
Proof.
  apply (lem_subst_loc DD FDh (tbody_h R9' vy') Θh Γh Σh ∅ Ah Nh ∅ (body_h R9' vy') (MkLTy Tree lh)
    (MkAlCtx Ah ∅ {[lh]})).
  - apply valid_tbody_h; [reflexivity|naive_solver].
  - apply cc_tbody_h.
  - reflexivity.
  - intros [H|H]; [revert H; by_decide|]. static_h H.
    destruct H as (r & s & Hs & [Hr|Ho]); unfold Ah in Hs; apply lookup_singleton_Some in Hs as [<- <-]; [done|].
    destruct Ho as (π & L1 & Hf & [=]).
  - right. intros [H|H]; [revert H; by_decide|]. static_h H.
    destruct H as (r & s & Hs & [Hr|Ho]); unfold Ah in Hs; apply lookup_singleton_Some in Hs as [<- <-]; [done|].
    destruct Ho as (π & L1 & Hf & HL1). injection HL1 as HL1. subst L1. apply fam_const_Some in Hf as [[=] _].
  - intros n Hn. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    repeat match type of Hn with _ ∨ _ => destruct Hn as [Hn|Hn] end; subst; try done; by_decide.
  - by_decide.
  - by_decide.
  - apply afterok_tbody_h.
  - exists Tree, Tree. split_and!; [reflexivity|reflexivity|constructor].
  - eexists. reflexivity.
Qed.

(** ** The [σ_par] step *)

Example ex_sigma_par_call :
  let σ := dapp_sigma ts_h [la; lout] in
  let par := par_loc σ Rh Ro in
  TValid DD FDh (rl_tree par D2_h) ∧ ClauseComplete (rl_tree par D2_h) ∧
  tconcl (rl_tree par D2_h) =
    JExp (MkEJ Θh (MkTyCtx (ls_lty σ <$> Γh) (set_map (ls_loc σ) Σh) (sl_cenv Lh Rh Lo Ro [] ∅))
      (sl_alctx Lh Rh Lo Ro [] (MkAlCtx Ah Nh ∅)) (ls_expr σ (body_h R9' vy')) (MkLTy Tree lout)
      (sl_alctx Lh Rh Lo Ro [] (MkAlCtx Ah ∅ {[lh]}))) ∧
  ls_expr σ (body_h R9' vy') = ELetRegion R9' P (ELet vy' (MkLTy P la) (EVal (VVar vx)) (EData Leaf lout [])) ∧
  par lp = la ∧ par (MkLoc Lh (MkPos R9' [])) = MkLoc Lh (MkPos R9' []).
Proof.
  intros σ par. destruct D2_h_spec as (Hv & Hcc & Hc).
  destruct (sigma_par_carry_call DD FDh Θh Θh [] ∅ CHole vh [la; lout] [VLoc la] ts_h [vx] (body_h R9 vy)
    (MkAtom 79) (MkRegion 79) sup_h (body_h R9' vy') lout {[la]} {[lout]} fd_h Ah Nh (MkAlCtx Ah ∅ {[lh]}) D2_h)
    as (H1 & H2 & H3).
  - apply DD_wf.
  - apply sb_main_h.
  - apply FunctionLookup_h.
  - intros fd' Hfd' _. apply elem_of_list_singleton in Hfd' as ->. exists ∅, [tbody_h R9 vy].
    split; [apply valid_tfun_h|apply cc_tfun_h].
  - apply picks_h.
  - apply freshen_h.
  - reflexivity.
  - intros i k qi qk li lk Hi Hk Hli Hlk Hr.
    destruct i as [|[|i]]; [idtac|idtac|by rewrite lookup_ge_None_2 in Hi by (simpl; lia)];
    (destruct k as [|[|k]]; [idtac|idtac|by rewrite lookup_ge_None_2 in Hk by (simpl; lia)]);
    simpl in Hi, Hk, Hli, Hlk; injection Hi as <-; injection Hk as <-; injection Hli as <-; injection Hlk as <-;
    simpl in Hr; first [done|discriminate].
  - reflexivity.
  - set_solver.
  - intros l Hl. cbn in Hl. apply elem_of_list_singleton in Hl as ->. by apply elem_of_singleton.
  - apply set_eq. intros x. rewrite elem_of_intersection, !elem_of_singleton. split; [|intros []%elem_of_empty].
    intros [-> He]. discriminate.
  - intros [|i] a l Ha Hl; simpl in Ha, Hl; [|done]. injection Ha as <-. injection Hl as <-. tyat.
  - intros a Ha. simpl in Ha. apply elem_of_list_singleton in Ha as ->. reflexivity.
  - by left.
  - done.
  - exists Tree. split; [reflexivity|done].
  - intros x. apply Nh_iff.
  - exact Hv.
  - exact Hcc.
  - exact Hc.
  - split_and!; [exact H1|exact H2|exact H3|reflexivity|reflexivity|reflexivity].
Qed.
