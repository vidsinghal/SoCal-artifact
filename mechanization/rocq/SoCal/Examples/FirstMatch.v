(** * The first-match readings: examples

    Step-level examples establish the step (or its absence) in the
    relation named; operation-level tests (marked) compute an operation
    only.

    1. Distinct parameters, one shared actual argument ([exfm_share]):
       [Examples.ArgStage]'s typed declaration [k x₁ x₂] (T-FunctionDef,
       [valid_tfun_k]) called as [k [L_a; L_a; L_o] (L_a; L_a)]. The
       production step exists, both parameters receive [L_a], and the
       first-match relation takes the same step to the same reduct
       ([bstep_fm_of], its declaration hypothesis derived from [k]'s own
       T-FunctionDef by [fundef_nodup]). Repeated actual arguments are not a
       duplicate domain.
    2. D-Case with three fields and distinct binders ([exfm_case]): the
       well-formed configuration [Examples.PreservationCA.exca_cfg], whose
       redex selects [Node (x1 : P@La1^{ρ.(Node,1)}) (x2 : Tree@La2^ρ)
       (x3 : Tree@La3^ρ)]: its production step is a [StepFM] and a
       [StepTxFM] step to the same configuration ([step_fm_iff],
       [step_txfm_iff]), and Lean's substitution stage, transcribed, gives
       the step's reduct ([cfg_dcase_lean]).
    3. A typed term with nested clauses ([exfm_typed_clauses]):
       [Examples.TypingMore]'s [case y of Leaf → w | Node (x₇ x₈ x₉) → w],
       typed under the variable environment [{y, w}] (the shape of a
       declaration body): [ClND] from its derivation ([typing_clnd]), and
       (operation level) both Freshen readings give the same term at a
       six-name supply. No example declaration in the development has a
       clause in its body; this is a typed term, not a declaration.
    4. Raw duplicate domains, production rejection against a first-match
       step:
       - [exfm_dup_param]: [k x₁ x₁ = x₁] called with [(L_a; L_o)]: no
         production step at all ([BasicStep] is empty there: [vec_subst]
         fails), while [BasicStepFM] steps to [L_a], the first argument;
       - [exfm_dup_binder]: a callee body [case L_a of Leaf (z : …)(z : …) →
         z] with a clause binding [z] twice: Freshen is not defined on it
         (the body is not clause-distinct), so the production relation
         takes no step, while [BasicStepFM] steps with the earlier binder
         winning. The two Freshen helper functions still differ on this
         body ([exfm_freshen_differ]): production's lets the later binder
         win. Only the guard keeps that difference out of the step.
    5. A nonempty sequence ([exfm_node_runs]): [prog_node]'s three-step run
       ([Examples.TypeSafety]) is a [StepsFM] and a [StepsTxFM] run, and
       [thm_type_safety_fm], [thm_type_safety_txfm] apply, every hypothesis
       from [ex_admitted_node].

    Not claimed: that a run is the only run, or that it terminates. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs Resolve Traversal Deriv Results.Deriv Typing Results.Typing Admission
  Results.Admission StoreWF Results.StoreWF Subst Results.Subst Rename Results.Rename OpSubst Prepare Results.Prepare
  Dynamic Results.Dynamic Results.InitCfg Results.CfgPreservation Results.TypeSafety Results.SemanticsReadings
  Results.FirstMatchOps Results.FirstMatchSteps
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.Admission Examples.TypeSafety
  Examples.PreservationCA Examples.TypingMore Examples.ResultRoot Examples.ArgStage.

Ltac exfm_fresh := apply fresh_transition_iff; by_decide.

(** ** 1. Distinct parameters, a shared actual argument *)

Definition exfm_main_sh : Expr := EApp vk [la2; la2; lo2] [VLoc la2; VLoc la2].
Definition exfm_θsh : gmap Var Val := list_to_map (zip [x1; x2] [VLoc la2; VLoc la2]).

Lemma exfm_picks_sh : FreshPicks Θk [] ∅ CHole exfm_main_sh FDk sup_k.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [exfm_fresh|]). apply Forall_nil_2. Qed.

Lemma exfm_step_sh :
  BasicStep DD FDk Θk [] ∅ CHole exfm_main_sh Θk [] ∅ (vsub exfm_θsh (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2'))).
Proof.
  apply (D_App DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VLoc la2; VLoc la2] ts_k [x1; x2] (body_k z1 z2)
    [(Lx2, Rx2); (Ly2, Ry2); (Lf2, Rf2)] [MkLTy P lx2; MkLTy P ly2] (MkLTy Tree lf2) sup_k (body_k z1' z2') exfm_θsh).
  - apply lookup_k.
  - reflexivity.
  - apply form_k.
  - done.
  - done.
  - done.
  - apply cons_k.
  - apply dapp_sigma_wf; [done|by_decide|apply cons_k].
  - apply exfm_picks_sh.
  - apply freshen_k.
  - reflexivity.
  - by_decide.
Qed.

(** [k]'s declaration hypothesis, from its own T-FunctionDef derivation. *)
Lemma exfm_declsnd_k : DeclsND FDk.
Proof.
  intros fn ts xs e (fd & Hin & _ & <- & <- & <- & _). apply elem_of_list_singleton in Hin as ->.
  apply (fundef_nodup DD FDk Θk fd_k). apply (proj2 (Typing_iff_tree _)). exists tfun_k. split; [apply valid_tfun_k|done].
Qed.

Theorem exfm_share :
  BasicStep DD FDk Θk [] ∅ CHole exfm_main_sh Θk [] ∅
    (ELet z1' (MkLTy P la2) (EVal (VLoc la2)) (ELet z2' (MkLTy P la2) (EVal (VLoc la2)) (EData Leaf lo2 []))) ∧
  BasicStepFM DD FDk Θk [] ∅ CHole exfm_main_sh Θk [] ∅
    (ELet z1' (MkLTy P la2) (EVal (VLoc la2)) (ELet z2' (MkLTy P la2) (EVal (VLoc la2)) (EData Leaf lo2 []))) ∧
  exfm_θsh !! x1 = Some (VLoc la2) ∧ exfm_θsh !! x2 = Some (VLoc la2).
Proof.
  pose proof exfm_step_sh as Hs. split_and!; [exact Hs| |reflexivity|reflexivity].
  exact (bstep_fm_of _ _ _ _ _ _ _ _ _ Hs exfm_declsnd_k).
Qed.

(** ** 2. D-Case with three fields, from a well-formed configuration *)

Lemma exfm_case_step :
  Step DD [] (MkCfg exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls))) (MkCfg exca_Θ exca_S exca_M1 (fill exca_E exca_r1)).
Proof. constructor. exact exca_step1. Qed.

Theorem exfm_case :
  StepFM DD [] (MkCfg exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls))) (MkCfg exca_Θ exca_S exca_M1 (fill exca_E exca_r1)) ∧
  StepTxFM DD [] (MkCfg exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls))) (MkCfg exca_Θ exca_S exca_M1 (fill exca_E exca_r1)) ∧
  ∃ i CF K τ0 τs κ bs eκ n m (cj f : nat → cursor) Lfs,
    MRes DD exca_Θ exca_M0 exca_ls (CMk i CF) ∧ TagAt exca_S (loc_pos exca_ls) i K ∧ InCtors DD τ0 K τs ∧
    exca_pats !! κ = Some (PClause K bs eκ) ∧ n = length τs ∧ length bs = n ∧ m = num_factored τs τ0 ∧
    length Lfs = n ∧ FreshPicks exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) [] (NAtom <$> Lfs) ∧
    exca_Θ = exca_Θ ∧ exca_S = exca_S ∧
    exca_M1 = list_to_map (case_binds Lfs (case_poss (loc_pos exca_ls) K m n) (case_starts cj f m n)) ∪ exca_M0 ∧
    exca_r1 = lsubst (lvec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos exca_ls) K m n))) (rn (case_ren bs Lfs) eκ).
Proof.
  split_and!.
  - exact (proj1 (step_fm_iff (b := exca_b) P (MkCfg exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls))) _ exca_cfg) exfm_case_step).
  - exact (proj1 (step_txfm_iff (b := exca_b) P (MkCfg exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls))) _ exca_cfg) exfm_case_step).
  - exact (cfg_dcase_lean exca_b _ _ _ _ _ _ P _ _ _ _ exca_cfg exca_step1).
Qed.

(** ** 3. A typed term with nested clauses *)

Definition exfm_sup6 : list Name :=
  [NVar (MkVar 921); NAtom (MkAtom 921); NVar (MkVar 922); NAtom (MkAtom 922); NVar (MkVar 923); NAtom (MkAtom 923)].

Theorem exfm_typed_clauses :
  ClND ecase ∧ freshen_fm exfm_sup6 ecase = freshen exfm_sup6 ecase ∧ is_Some (freshen exfm_sup6 ecase).
Proof.
  assert (Hc : ClND ecase).
  { apply (expr_clnd DD [] Θg Gc Ωc ecase tw Ωc). apply (proj2 (Typing_iff_tree _)). exists tcase.
    split; [apply valid_tcase|done]. }
  split_and!; [exact Hc|by apply freshen_fm_agree|by eexists].
Qed.

(** ** 4. Raw duplicate domains *)

(** A declaration with a repeated parameter: [k x₁ x₁ = x₁]. *)
Definition exfm_fd_d : FunDecl := MkFunDecl vk ts_k [x1; x1] (EVal (VVar x1)).
Definition exfm_FDd : list FunDecl := [exfm_fd_d].
Definition exfm_main_d : Expr := EApp vk [la2; la2; lo2] [VLoc la2; VLoc lo2].

Lemma exfm_lookup_d : FunctionLookup exfm_FDd vk ts_k [x1; x1] (EVal (VVar x1)).
Proof. exists exfm_fd_d. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'. Qed.

Lemma exfm_picks_d : FreshPicks Θk [] ∅ CHole exfm_main_d exfm_FDd [].
Proof. split; [by_decide|]. apply Forall_nil_2. Qed.

(** Operation level: production's map is undefined, first match's sends
    [x₁] to the first argument. *)
Lemma exfm_dup_maps :
  vec_subst [x1; x1] [VLoc la2; VLoc lo2] = None ∧
  vec_subst_fm [x1; x1] [VLoc la2; VLoc lo2] = Some (list_to_map (zip [x1; x1] [VLoc la2; VLoc lo2])) ∧
  (list_to_map (zip [x1; x1] [VLoc la2; VLoc lo2]) : gmap Var Val) !! x1 = Some (VLoc la2).
Proof. split_and!; reflexivity. Qed.

Theorem exfm_dup_param :
  (∀ Θ' S' M' r', ¬ BasicStep DD exfm_FDd Θk [] ∅ CHole exfm_main_d Θ' S' M' r') ∧
  BasicStepFM DD exfm_FDd Θk [] ∅ CHole exfm_main_d Θk [] ∅ (EVal (VLoc la2)).
Proof.
  split.
  - intros Θ' S' M' r' Hs.
    apply inv_app in Hs as (ts & xs & e & quant & args & res & sup & e1 & θ & Hl & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      Hθ & _).
    destruct Hl as (fd & Hin & _ & _ & Hxs & _). apply elem_of_list_singleton in Hin as ->. simpl in Hxs. subst xs.
    discriminate Hθ.
  - assert (Hr : vsub (list_to_map (zip [x1; x1] [VLoc la2; VLoc lo2])) (ls_expr (dapp_sigma ts_k [la2; la2; lo2]) (EVal (VVar x1)))
                 = EVal (VLoc la2)) by reflexivity.
    rewrite <-Hr.
    apply (DF_App DD exfm_FDd Θk [] ∅ CHole vk [la2; la2; lo2] [VLoc la2; VLoc lo2] ts_k [x1; x1] (EVal (VVar x1))
      [(Lx2, Rx2); (Ly2, Ry2); (Lf2, Rf2)] [MkLTy P lx2; MkLTy P ly2] (MkLTy Tree lf2) [] (EVal (VVar x1))
      (list_to_map (zip [x1; x1] [VLoc la2; VLoc lo2]))).
    + apply exfm_lookup_d.
    + reflexivity.
    + apply form_k.
    + done.
    + done.
    + done.
    + apply cons_k.
    + apply exfm_picks_d.
    + reflexivity.
    + reflexivity.
Qed.

(** A callee body whose clause binds [z] twice. *)
Notation zz := (MkVar 930).
Definition exfm_body_r : Expr :=
  ECase (VLoc la2) [PClause Leaf [(zz, MkLTy P lx2); (zz, MkLTy P ly2)] (EVal (VVar zz))].
Definition exfm_fd_r : FunDecl := MkFunDecl vk ts_k [x1; x2] exfm_body_r.
Definition exfm_FDr : list FunDecl := [exfm_fd_r].
Definition exfm_sup_r : list Name := [NVar (MkVar 931); NAtom (MkAtom 931); NVar (MkVar 932); NAtom (MkAtom 932)].

Definition exfm_body_last : Expr :=
  ECase (VLoc la2) [PClause Leaf [(MkVar 931, MkLTy P (MkLoc (MkAtom 931) (MkPos Rx2 [])));
                                  (MkVar 932, MkLTy P (MkLoc (MkAtom 932) (MkPos Ry2 [])))] (EVal (VVar (MkVar 932)))].
Definition exfm_body_first : Expr :=
  ECase (VLoc la2) [PClause Leaf [(MkVar 931, MkLTy P (MkLoc (MkAtom 931) (MkPos Rx2 [])));
                                  (MkVar 932, MkLTy P (MkLoc (MkAtom 932) (MkPos Ry2 [])))] (EVal (VVar (MkVar 931)))].

(** Operation level: the two Freshen readings differ on this body. *)
Lemma exfm_freshen_differ :
  freshen exfm_sup_r exfm_body_r = Some exfm_body_last ∧ freshen_fm exfm_sup_r exfm_body_r = Some exfm_body_first ∧
  exfm_body_last ≠ exfm_body_first.
Proof. split_and!; [reflexivity|reflexivity|discriminate]. Qed.

Lemma exfm_lookup_r : FunctionLookup exfm_FDr vk ts_k [x1; x2] exfm_body_r.
Proof. exists exfm_fd_r. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'. Qed.

Lemma exfm_picks_r : FreshPicks Θk [] ∅ CHole exfm_main_sh exfm_FDr exfm_sup_r.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [exfm_fresh|]). apply Forall_nil_2. Qed.

Theorem exfm_dup_binder :
  (∀ Θ' S' M' r', ¬ BasicStep DD exfm_FDr Θk [] ∅ CHole exfm_main_sh Θ' S' M' r') ∧
  BasicStepFM DD exfm_FDr Θk [] ∅ CHole exfm_main_sh Θk [] ∅
    (vsub exfm_θsh (ls_expr (dapp_sigma ts_k [la2; la2; lo2]) exfm_body_first)) ∧
  vsub exfm_θsh (ls_expr (dapp_sigma ts_k [la2; la2; lo2]) exfm_body_last) ≠
    vsub exfm_θsh (ls_expr (dapp_sigma ts_k [la2; la2; lo2]) exfm_body_first).
Proof.
  split_and!.
  - intros Θ' S' M' r' Hs. apply app_step_guards in Hs as (ts & xs & e & Hl & _ & _ & Hc).
    destruct Hl as (fd & Hin & _ & _ & _ & Hb & _). apply elem_of_list_singleton in Hin as ->. simpl in Hb. subst e.
    apply clnd_spec in Hc. cbv in Hc. discriminate Hc.
  - apply (DF_App DD exfm_FDr Θk [] ∅ CHole vk [la2; la2; lo2] [VLoc la2; VLoc la2] ts_k [x1; x2] exfm_body_r
      [(Lx2, Rx2); (Ly2, Ry2); (Lf2, Rf2)] [MkLTy P lx2; MkLTy P ly2] (MkLTy Tree lf2) exfm_sup_r exfm_body_first exfm_θsh).
    + apply exfm_lookup_r.
    + reflexivity.
    + apply form_k.
    + done.
    + done.
    + done.
    + apply cons_k.
    + apply exfm_picks_r.
    + reflexivity.
    + reflexivity.
  - intros H. cbv in H. discriminate H.
Qed.

(** ** 5. A nonempty run under both comparison relations *)

Theorem exfm_node_runs :
  StepsFM DD [] (init_cfg prog_node bN Θb) (MkCfg Θb exts_S1 exts_M3 exts_e3') ∧
  StepsTxFM DD [] (init_cfg prog_node bN Θb) (MkCfg Θb exts_S1 exts_M3 exts_e3') ∧
  CfgWF DD [] bN Θb exts_S1 exts_M3 exts_e3' Tree ∧
  (∃ Θ1 S1 M1 e1', ThetaExt Θb Θ1 ∧ StepFM DD [] (MkCfg Θb exts_S1 exts_M3 exts_e3') (MkCfg Θ1 S1 M1 e1')) ∧
  (∃ Θ1 S1 M1 e1', ThetaExt Θb Θ1 ∧ StepTxFM DD [] (MkCfg Θb exts_S1 exts_M3 exts_e3') (MkCfg Θ1 S1 M1 e1')).
Proof.
  pose proof (lem_initial_cfgwf _ _ _ _ _ _ ex_admitted_node) as H0.
  assert (Hf : StepsFM DD [] (init_cfg prog_node bN Θb) (MkCfg Θb exts_S1 exts_M3 exts_e3')).
  { exact (proj1 (steps_fm_iff (b := bN) (lty_ty tT) (init_cfg prog_node bN Θb) _ H0) exts_node_steps). }
  assert (Ht : StepsTxFM DD [] (init_cfg prog_node bN Θb) (MkCfg Θb exts_S1 exts_M3 exts_e3')).
  { exact (proj1 (steps_txfm_iff (b := bN) (lty_ty tT) (init_cfg prog_node bN Θb) _ H0) exts_node_steps). }
  destruct (thm_type_safety_fm _ _ _ _ _ _ _ _ _ _ ex_admitted_node Hf) as (_ & Hw & [[v Hv]|Hs1]);
    [by destruct (exts_e3'_not_val v Hv)|].
  destruct (thm_type_safety_txfm _ _ _ _ _ _ _ _ _ _ ex_admitted_node Ht) as (_ & _ & [[v Hv]|Hs2]);
    [by destruct (exts_e3'_not_val v Hv)|].
  split_and!; [exact Hf|exact Ht|exact Hw|exact Hs1|exact Hs2].
Qed.
