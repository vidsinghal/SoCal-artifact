(** * D-App's argument stage: examples

    - [ex_arg_stage_two]: [k : ∀_{L_x^{R_x}, L_y^{R_y}, L_f^{R_f}}. P@L_x^{R_x} →
      P@L_y^{R_y} → Tree@L_f^{R_f}], [k x₁ x₂ = let z₁ = x₁ in let z₂ = x₂ in
      Leaf L_f^{R_f}], two parameters both used. The call [k [L_a^{R_a};
      L_a^{R_a}; L_o^{R_o}] (a; L_a^{R_a})] passes a variable argument and a
      location argument at one shared actual location ([σ] sends both
      parameter roots to [L_a^{R_a}], non-injectively). Its D-App step,
      with the supply [z₁', z₂'], substitutes both: the argument stage's
      tree derives the step's exact reduct [let z₁' = a in let z₂' =
      L_a^{R_a} in Leaf L_o^{R_o}] at the argument environment [{a ↦
      P@L_a^{R_a}}].
    - [ex_arg_stage_h]: [Examples.ResultRoot]'s [h] call (supply of six
      names, a variable argument), at its concrete [θ = {x ↦ a}]: the
      argument stage at the exact final [vsub θ] term of the step
      [step_h] ([h]'s body does not use its parameter, so the term is the
      location-substituted body itself).
    - [ex_arg_stage_two] also has [arg_env] drop a caller entry that is
      not an argument.

    - [ex_arg_stage_swap]: [k (x₂; x₁)], the caller's own variables named
      as [k]'s parameters, swapped: [θ = {x₁ ↦ x₂, x₂ ↦ x₁}]; the step's
      reduct [let z₁' = x₂ in let z₂' = x₁ in Leaf …] is derived, and one
      substitution at a time on these names gives another term.

    These are tests of the argument stage at [D₃]'s own contexts; the
    caller-context form ([arg_stage_caller]) is conditional on a weakened
    derivation and is not instantiated here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage Traces Results.SimSubst Results.ArgStage
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.ResultRoot.

(** ** The two-parameter function *)

Notation Rx2 := (MkRegion 111).
Notation Ry2 := (MkRegion 112).
Notation Rf2 := (MkRegion 113).
Notation Ra2 := (MkRegion 114).
Notation Ro2 := (MkRegion 115).
Notation Lx2 := (MkAtom 111).
Notation Ly2 := (MkAtom 112).
Notation Lf2 := (MkAtom 113).
Notation La2 := (MkAtom 114).
Notation Lo2 := (MkAtom 115).
Notation vk := (MkVar 110).
Notation x1 := (MkVar 111).
Notation x2 := (MkVar 112).
Notation z1 := (MkVar 113).
Notation z2 := (MkVar 114).
Notation z1' := (MkVar 115).
Notation z2' := (MkVar 116).
Notation va2 := (MkVar 117).
Notation lx2 := (MkLoc Lx2 (MkPos Rx2 [])).
Notation ly2 := (MkLoc Ly2 (MkPos Ry2 [])).
Notation lf2 := (MkLoc Lf2 (MkPos Rf2 [])).
Notation lf2N := (MkLoc Lf2 (MkPos Rf2 [κN1])).
Notation la2 := (MkLoc La2 (MkPos Ra2 [])).
Notation lo2 := (MkLoc Lo2 (MkPos Ro2 [])).
Notation lo2N := (MkLoc Lo2 (MkPos Ro2 [κN1])).

Definition ts_k : Scheme := MkScheme [(Lx2, Rx2); (Ly2, Ry2); (Lf2, Rf2)] [MkLTy P lx2; MkLTy P ly2] (MkLTy Tree lf2).
Definition body_k (a b : Var) : Expr :=
  ELet a (MkLTy P lx2) (EVal (VVar x1)) (ELet b (MkLTy P ly2) (EVal (VVar x2)) (EData Leaf lf2 [])).
Definition fd_k : FunDecl := MkFunDecl vk ts_k [x1; x2] (body_k z1 z2).
Definition FDk : list FunDecl := [fd_k].

Definition Θk : Theta := {[Rx2 := P; Ry2 := P; Rf2 := Tree; Ra2 := P; Ro2 := Tree]}.

Definition Γk0 : TEnv := tc_G (fun_ctx fd_k).
Definition Σk0 : LocSet := tc_S (fun_ctx fd_k).
Definition Γk1 : TEnv := <[z1 := MkLTy P lx2]> Γk0.
Definition Σk1 : LocSet := Σk0 ∪ {[lx2]}.
Definition Γk2 : TEnv := <[z2 := MkLTy P ly2]> Γk1.
Definition Σk2 : LocSet := Σk1 ∪ {[ly2]}.
Definition Ak0 : AEnv := {[Rf2 := Started (fam_const DD Tree Lf2)]}.
Definition Nk0 : LocSet := {[lf2; lf2N]}.
Definition Ωk0 : AlCtx := MkAlCtx Ak0 Nk0 ∅.
Definition Ωkf : AlCtx := MkAlCtx Ak0 ∅ {[lf2]}.

Definition kleaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θk (MkTyCtx Γk2 Σk2 ∅) Ωk0 (EData Leaf lf2 []) (MkLTy Tree lf2) Ωkf).
Definition klet2 : rtree TLabel :=
  RNode (MkTLabel (RLet Ωk0) (JExp (MkEJ Θk (MkTyCtx Γk1 Σk1 ∅) Ωk0
    (ELet z2 (MkLTy P ly2) (EVal (VVar x2)) (EData Leaf lf2 [])) (MkLTy Tree lf2) Ωkf)))
    [leaf RVar (MkEJ Θk (MkTyCtx Γk1 Σk1 ∅) Ωk0 (EVal (VVar x2)) (MkLTy P ly2) Ωk0); kleaf].
Definition kbody : rtree TLabel :=
  RNode (MkTLabel (RLet Ωk0) (JExp (MkEJ Θk (MkTyCtx Γk0 Σk0 ∅) Ωk0 (body_k z1 z2) (MkLTy Tree lf2) Ωkf)))
    [leaf RVar (MkEJ Θk (MkTyCtx Γk0 Σk0 ∅) Ωk0 (EVal (VVar x1)) (MkLTy P lx2) Ωk0); klet2].
Definition tfun_k : rtree TLabel := RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θk fd_k))) [kbody].

Lemma valid_kleaf : TValid DD FDk kleaf.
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
  - unfold Nk0. set_solver.
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold Nk0 in Hin. set_unfold in Hin. destruct Hin as [[=]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lf2. split_and!; [done|obs|unfold Nk0; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold Nk0. split; [set_solver|].
    intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [->| ->]; [done|].
    exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. split.
    + intros ->%elem_of_singleton. by right.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_kbody : TValid DD FDk kbody.
Proof.
  apply adequacy_Let. eexists _, _. split_and!; [done| | |eprem|eprem].
  - apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σk0; simpl; set_solver|tyat|reflexivity].
  - apply adequacy_Let. eexists _, _. split_and!; [done| |apply valid_kleaf|eprem|eprem].
    apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σk1, Σk0; simpl; set_solver|tyat|reflexivity].
Qed.

Lemma Nk0_iff l : l ∈ Nk0 ↔ ∃ π, PathsReg DD Θk Rf2 π ∧ l = MkLoc Lf2 (MkPos Rf2 π).
Proof.
  unfold Nk0, PathsReg. assert (HΘ : Θk !! Rf2 = Some Tree) by reflexivity. rewrite HΘ. split.
  - intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]];
      (split; [|done]); exists Tree; (split; [done|]); apply paths_Tree; by (left + right).
  - intros (π & (τR & [= <-] & Hp%paths_Tree) & ->). destruct Hp as [->| ->]; set_solver.
Qed.

Lemma form_k : SchemeForm ts_k.
Proof.
  split_and!; [done| |by exists (Lf2, Rf2)].
  intros [|[|i]] a Ha; simpl in Ha; try done; injection Ha as <-; [by exists (Lx2, Rx2)|by exists (Ly2, Ry2)].
Qed.

Lemma valid_tfun_k : TValid DD FDk tfun_k.
Proof.
  apply adequacy_FunDef. split.
  - unfold Rule_FunDef. simpl. split_and!; [apply form_k|done|by_decide|by_decide|by exists Tree|set_solver].
  - exists kbody. split_and!; [done|apply valid_kbody|]. simpl. split_and!; try done.
    + exists Tree. split; done.
    + intros l. apply Nk0_iff.
    + exists Tree. split; done.
Qed.

Lemma cc_tfun_k : ClauseComplete tfun_k.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tfun_k)
    by (unfold tfun_k, kbody, klet2, kleaf, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

(** ** The call, with a variable argument and a location argument sharing
    one actual location *)

Definition main_k : Expr := EApp vk [la2; la2; lo2] [VVar va2; VLoc la2].
Definition Γck : TEnv := {[va2 := MkLTy P la2; MkVar 118 := MkLTy P la2]}.
Definition Σck : LocSet := {[la2]}.
Definition Ack : AEnv := {[Ro2 := Started (fam_const DD Tree Lo2)]}.
Definition Nck : LocSet := {[lo2; lo2N]}.
Definition Ωck : AlCtx := MkAlCtx Ack Nck ∅.

Definition tapp_k : rtree TLabel :=
  RNode (MkTLabel (RApp ts_k [x1; x2] (body_k z1 z2))
    (JExp (MkEJ Θk (MkTyCtx Γck Σck ∅) Ωck main_k (MkLTy Tree lo2) (MkAlCtx Ack ∅ (∅ ∪ {[lo2]})))))
    [leaf RVar (MkEJ Θk (MkTyCtx Γck Σck ∅) Ωck (EVal (VVar va2)) (MkLTy P la2) Ωck);
     leaf RConcLoc (MkEJ Θk (MkTyCtx Γck Σck ∅) Ωck (EVal (VLoc la2)) (MkLTy P la2) Ωck)].

Lemma lookup_k : FunctionLookup FDk vk ts_k [x1; x2] (body_k z1 z2).
Proof. exists fd_k. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'. Qed.

Lemma cons_k : ∀ i k qi qk li lk, sch_quant ts_k !! i = Some qi → sch_quant ts_k !! k = Some qk →
  [la2; la2; lo2] !! i = Some li → [la2; la2; lo2] !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk.
Proof. intros [|[|[|i]]] [|[|[|k]]] qi qk li lk Hi Hk Hli Hlk Hr; simpl in *; simplify_eq; done. Qed.

Lemma valid_tapp_k : TValid DD FDk tapp_k.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply lookup_k.
    + apply form_k.
    + done.
    + done.
    + apply cons_k.
    + done.
    + done.
    + tyat.
    + unfold Nck. set_solver.
    + by apply notin_fieldlinks_none.
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * by apply notin_fieldlinks_none.
      * intros (l1 & le & Hl1 & _). done.
      * intros Lx' Hin. unfold Nck in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
    + reflexivity.
    + intros x. unfold Nck. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
      set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
    + done.
  - done.
  - intros [|[|i]] v k Hv Hk; simpl in *; simplify_eq; split.
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σck; set_solver|tyat|reflexivity].
    + exists (MkLTy P lx2), la2. split_and!; [done|done|]. eprem.
    + apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold Σck; set_solver|tyat|reflexivity].
    + exists (MkLTy P ly2), la2. split_and!; [done|done|]. eprem.
Qed.

Definition sup_k : list Name := [NVar z1'; NVar z2'].

Lemma freshen_k : freshen sup_k (body_k z1 z2) = Some (body_k z1' z2').
Proof. reflexivity. Qed.

Lemma picks_k : FreshPicks Θk [] ∅ CHole main_k FDk sup_k.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [apply fresh_transition_iff; by_decide|]). apply Forall_nil_2. Qed.

Lemma sb_main_k : SinglyBoundAgainst (fill CHole main_k) FDk (MkAtom 130) (MkRegion 130).
Proof. by_decide. Qed.

Lemma ok_k : ∀ fd, fd ∈ FDk → fd_name fd = vk → ∃ Nb ks,
  TValid DD FDk (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θk fd))) ks) ∧
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θk fd))) ks).
Proof. intros fd ->%elem_of_list_singleton _. exists ∅, [kbody]. split; [apply valid_tfun_k|apply cc_tfun_k]. Qed.

Lemma agree_k : ∀ fd, fd ∈ FDk → SchemeAgree DD Θk (fd_scheme fd).
Proof.
  intros fd ->%elem_of_list_singleton. split; [|reflexivity].
  intros a Ha. simpl in Ha. apply elem_of_cons in Ha as [->|Ha]; [reflexivity|]. apply elem_of_list_singleton in Ha as ->.
  reflexivity.
Qed.

Definition θk : gmap Var Val := list_to_map (zip [x1; x2] [VVar va2; VLoc la2]).

Lemma vec_subst_k : vec_subst [x1; x2] [VVar va2; VLoc la2] = Some θk.
Proof. reflexivity. Qed.

(** The D-App step, from the same premises. *)
Lemma step_k : BasicStep DD FDk Θk [] ∅ CHole main_k Θk [] ∅ (vsub θk (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2'))).
Proof.
  apply (D_App DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VVar va2; VLoc la2] ts_k [x1; x2] (body_k z1 z2)
    [(Lx2, Rx2); (Ly2, Ry2); (Lf2, Rf2)] [MkLTy P lx2; MkLTy P ly2] (MkLTy Tree lf2) sup_k (body_k z1' z2') θk).
  - apply lookup_k.
  - reflexivity.
  - apply form_k.
  - done.
  - done.
  - done.
  - apply cons_k.
  - apply dapp_sigma_wf; [done|by_decide|apply cons_k].
  - apply picks_k.
  - apply freshen_k.
  - apply vec_subst_k.
  - by_decide.
Qed.

Example ex_arg_stage_two :
  BasicStep DD FDk Θk [] ∅ CHole main_k Θk [] ∅ (vsub θk (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2'))) ∧
  dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2') =
    ELet z1' (MkLTy P la2) (EVal (VVar x1)) (ELet z2' (MkLTy P la2) (EVal (VVar x2)) (EData Leaf lo2 [])) ∧
  vsub θk (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2')) =
    ELet z1' (MkLTy P la2) (EVal (VVar va2)) (ELet z2' (MkLTy P la2) (EVal (VLoc la2)) (EData Leaf lo2 [])) ∧
  ∃ D4 Σ4 C4 Ω4 Ω4', TValid DD FDk D4 ∧ ClauseComplete D4 ∧
    tconcl D4 = JExp (MkEJ Θk (MkTyCtx (arg_env Γck [VVar va2; VLoc la2]) Σ4 C4) Ω4
      (vsub θk (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2'))) (MkLTy Tree lo2) Ω4') ∧
    arg_env Γck [VVar va2; VLoc la2] = {[va2 := MkLTy P la2]}.
Proof.
  split; [apply step_k|]. split; [reflexivity|]. split; [reflexivity|].
  pose proof (arg_stage_dapp DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VVar va2; VLoc la2] ts_k [x1; x2] (body_k z1 z2)
    sup_k (body_k z1' z2') θk (MkAtom 130) (MkRegion 130) ts_k [x1; x2] (body_k z1 z2) Γck Σck ∅ Ack Nck ∅
    (MkLTy Tree lo2) (MkAlCtx Ack ∅ (∅ ∪ {[lo2]})) _ fd_k ∅ [kbody]
    lookup_k form_k eq_refl cons_k picks_k freshen_k vec_subst_k valid_tapp_k sb_main_k ok_k agree_k
    ltac:(by left) eq_refl valid_tfun_k cc_tfun_k) as H.
  cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & k & A2 & N0 & Ω2 & _ & _ & H).
  destruct H as (_ & _ & _ & _ & HD4v & HD4cc & HD4c & _).
  eexists _, _, _, _, _. split_and!; [exact HD4v|exact HD4cc|exact HD4c|].
  apply map_eq. intros w. unfold arg_env. rewrite map_lookup_filter.
  destruct (decide (w = va2)) as [->|Hne]; [reflexivity|]. rewrite lookup_singleton_ne by done.
  destruct (decide (w = MkVar 118)) as [->|Hne']; [reflexivity|]. unfold Γck.
  rewrite lookup_insert_ne, lookup_singleton_ne by done. reflexivity.
Qed.

(** ** [h]'s call (Examples.ResultRoot), through the exact final term *)

Example ex_arg_stage_h :
  let θ : gmap Var Val := list_to_map (zip [vx] [VVar va]) in
  vec_subst [vx] [VVar va] = Some θ ∧
  (* [h]'s body does not use its parameter: the substitution is the identity on the term *)
  vsub θ (dapp_stage2 ts_h [la; lout] e1') = dapp_stage2 ts_h [la; lout] e1' ∧
  BasicStep DD FDh Θh [] ∅ CHole main_h Θh [] ∅ (vsub θ (dapp_stage2 ts_h [la; lout] e1')) ∧
  ∃ D4 Σ4 C4 Ω4 Ω4', TValid DD FDh D4 ∧ ClauseComplete D4 ∧
    tconcl D4 = JExp (MkEJ Θh (MkTyCtx (arg_env Γc [VVar va]) Σ4 C4) Ω4
      (vsub θ (dapp_stage2 ts_h [la; lout] e1')) (MkLTy Tree lout) Ω4').
Proof.
  cbv zeta. assert (Hθ : vec_subst [vx] [VVar va] = Some (list_to_map (zip [vx] [VVar va]))) by reflexivity.
  split; [done|]. split; [reflexivity|]. split; [by apply step_h|].
  pose proof (arg_stage_dapp DD FDh Θh [] ∅ CHole vh [la; lout] [VVar va] ts_h [vx] e1 sup_h e1' (list_to_map (zip [vx] [VVar va]))
    (MkAtom 120) (MkRegion 120) ts_h [vx] e1 Γc Σc ∅ Acall Ncall ∅ (MkLTy Tree lout) (MkAlCtx Acall ∅ (∅ ∪ {[lout]}))
    _ fd_h ∅ [h1] lookup_h form_h eq_refl cons_h picks_h freshen_h Hθ valid_tapp_h sb_main_h ok_h agree_h
    ltac:(by left) eq_refl valid_tfun_h cc_tfun_h) as H.
  cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & k & A2 & N0 & Ω2 & _ & _ & H).
  destruct H as (_ & _ & _ & _ & HD4v & HD4cc & HD4c & _).
  eexists _, _, _, _, _. split_and!; [exact HD4v|exact HD4cc|exact HD4c].
Qed.

(** ** Arguments naming the parameters, swapped *)

Definition main_ksw : Expr := EApp vk [la2; la2; lo2] [VVar x2; VVar x1].
Definition Γsw : TEnv := {[x1 := MkLTy P la2; x2 := MkLTy P la2]}.

Definition tapp_ksw : rtree TLabel :=
  RNode (MkTLabel (RApp ts_k [x1; x2] (body_k z1 z2))
    (JExp (MkEJ Θk (MkTyCtx Γsw Σck ∅) Ωck main_ksw (MkLTy Tree lo2) (MkAlCtx Ack ∅ (∅ ∪ {[lo2]})))))
    [leaf RVar (MkEJ Θk (MkTyCtx Γsw Σck ∅) Ωck (EVal (VVar x2)) (MkLTy P la2) Ωck);
     leaf RVar (MkEJ Θk (MkTyCtx Γsw Σck ∅) Ωck (EVal (VVar x1)) (MkLTy P la2) Ωck)].

Lemma valid_tapp_ksw : TValid DD FDk tapp_ksw.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply lookup_k.
    + apply form_k.
    + done.
    + done.
    + apply cons_k.
    + done.
    + done.
    + tyat.
    + unfold Nck. set_solver.
    + by apply notin_fieldlinks_none.
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * by apply notin_fieldlinks_none.
      * intros (l1 & le & Hl1 & _). done.
      * intros Lx' Hin. unfold Nck in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
    + reflexivity.
    + intros x. unfold Nck. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
      set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
    + done.
  - done.
  - intros [|[|i]] v k Hv Hk; simpl in *; simplify_eq; split.
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σck; set_solver|tyat|reflexivity].
    + exists (MkLTy P lx2), la2. split_and!; [done|done|]. eprem.
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σck; set_solver|tyat|reflexivity].
    + exists (MkLTy P ly2), la2. split_and!; [done|done|]. eprem.
Qed.

Lemma picks_ksw : FreshPicks Θk [] ∅ CHole main_ksw FDk sup_k.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [apply fresh_transition_iff; by_decide|]). apply Forall_nil_2. Qed.

Lemma sb_main_ksw : SinglyBoundAgainst (fill CHole main_ksw) FDk (MkAtom 130) (MkRegion 130).
Proof. by_decide. Qed.

Definition θsw : gmap Var Val := list_to_map (zip [x1; x2] [VVar x2; VVar x1]).

Example ex_arg_stage_swap :
  vsub θsw (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2')) =
    ELet z1' (MkLTy P la2) (EVal (VVar x2)) (ELet z2' (MkLTy P la2) (EVal (VVar x1)) (EData Leaf lo2 [])) ∧
  vsub {[x2 := VVar x1]} (vsub {[x1 := VVar x2]} (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2'))) =
    ELet z1' (MkLTy P la2) (EVal (VVar x1)) (ELet z2' (MkLTy P la2) (EVal (VVar x1)) (EData Leaf lo2 [])) ∧
  ∃ D4 Σ4 C4 Ω4 Ω4', TValid DD FDk D4 ∧ ClauseComplete D4 ∧
    tconcl D4 = JExp (MkEJ Θk (MkTyCtx (arg_env Γsw [VVar x2; VVar x1]) Σ4 C4) Ω4
      (vsub θsw (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2'))) (MkLTy Tree lo2) Ω4').
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  pose proof (arg_stage_dapp DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VVar x2; VVar x1] ts_k [x1; x2] (body_k z1 z2)
    sup_k (body_k z1' z2') θsw (MkAtom 130) (MkRegion 130) ts_k [x1; x2] (body_k z1 z2) Γsw Σck ∅ Ack Nck ∅
    (MkLTy Tree lo2) (MkAlCtx Ack ∅ (∅ ∪ {[lo2]})) _ fd_k ∅ [kbody]
    lookup_k form_k eq_refl cons_k picks_ksw freshen_k eq_refl valid_tapp_ksw sb_main_ksw ok_k agree_k
    ltac:(by left) eq_refl valid_tfun_k cc_tfun_k) as H.
  cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & k & A2 & N0 & Ω2 & _ & _ & H).
  destruct H as (_ & _ & _ & _ & HD4v & HD4cc & HD4c & _).
  eexists _, _, _, _, _. split_and!; [exact HD4v|exact HD4cc|exact HD4c].
Qed.
