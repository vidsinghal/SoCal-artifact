(** * lem:world-adequacy: examples

    Each example applies a Results theorem at an actual valid,
    clause-complete derivation and an actual production [Step], every
    hypothesis discharged directly (no configuration witness is used;
    [exwa_open] and [exwa_region_ctx] reuse derivations at which
    [PresHyps] is proved elsewhere, [exlv_hyps2] and [exlr_hypsB], unused
    here):
    - [exwa_open] (the source's statement [lem_world_adequacy]): an open
      D-Let-Val, [Examples.PreservationLV]'s
      [let x : tT = y in let y : tT = L_b^{R_b} in x] at [Γ = {y ↦ tT}]. The
      substituted value is a variable; the step's exact [osub] reduct
      renames the inner binder, [let y_f : tT = L_b^{R_b} in y]. Adequacy
      for the judgment's frame (result [tT], no bootstrap) is proved
      ([exwa_frame2]).
    - [exwa_region_ctx] ([world_adequacy_core]): a used region under a
      nonempty context: [Examples.PreservationLR]'s
      [let z : tT = (letregion R : P in letregion R' : P in
         letloc L^R = start R in let q = MkP L^R in L_b^{R_b}) in
       letloc L₂^{R₂} = start R₂ in let q = MkP L₂^{R₂} in z].
      D-LetRegion picks [R_f]; [Θ'' = Θ[R_f ↦ P]]; the reduct's nested
      [letregion R'] is read at [Θ''[R' ↦ P]], and the context's
      continuation, which starts [R₂ ∈ dom Θ], is carried to [Θ''].
    - [exwa_decl] ([world_adequacy_core]): declarations across a region
      extension: [Examples.PendingOut]'s [g], whose body
      [letregion R₅ : P in letloc L₅^{R₅} = start R₅ in …] binds a region,
      at [FD = [g]], the body itself stepping by D-LetRegion to
      [R_f = 130]. Afterwards [g]'s body, binder [R₅] included, is adequate
      at [Θ_g[R_f ↦ P]] ([R₅ ≠ R_f], [R₅ ∉ dom Θ_g[R_f ↦ P]]).
    - [exwa_app_local] ([world_adequacy_core]): D-App at a nonempty
      Freshen supply with local-region behaviour: the call [g [L_o^{R_o}] ()]
      ([tapp_g], built here), supply [R₅'; L₅'; y'; q'], contractum
      [σ(letregion R₅' : P in letloc L₅'^{R₅'} = start R₅' in …)]: the
      renamed binder is read at [Θ_g[R₅' ↦ P]], and [σ] moves [g]'s result
      region [R_h] to the call's [R_o].

    Unexercised here: D-Case, the [letloc] contractions and
    D-DataConstructor at [world_adequacy_core] (their cases are proved in
    [world_basic]); D-App with arguments. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Subst Rename Results.Rename Prepare Results.Prepare Admission
  Results.Admission Dynamic Results.Dynamic Results.AllocDomain RegionMap Results.WorldAdequacy
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.PreservationLV Examples.PreservationLR
  Examples.PendingOut.

Lemma exwa_menv_empty R : NRegion R ∉ menv_names (∅ : MEnv).
Proof. unfold menv_names. rewrite map_to_list_empty. simpl. by intros ?%elem_of_nil. Qed.

(** ** 1. An open D-Let-Val, at the source's statement *)

Lemma exwa_frame_regions2 R :
  af_occ (judg_frame exlv_G2 exlv_Ω1 (Some tT) (Some exlv_e2) exlv_S exlv_M [] None) R → R = Rb ∨ R = exlv_R2.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [= <-] & Hn)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - destruct (exlv_static_names exlv_Γ2 ∅ (NRegion R) (exlv_ΓOk_one exlv_y) exlv_AOk_empty ltac:(cbn; lia) Hs)
      as [[=]|[[= ->]|[[= ->] _]]]; tauto.
  - destruct (exlv_names_tT _ Hn) as [[=]|[= ->]]. by left.
  - cbn in Hs. apply elem_of_list_singleton in Hs. injection Hs as ->. by left.
  - rewrite exlv_menv_names in Hm. apply elem_of_cons in Hm as [[=]|Hm]. apply elem_of_list_singleton in Hm.
    injection Hm as ->. by left.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exwa_adq_e2 : ExprAdq DD exlv_Θ exlv_e2.
Proof. cbn. split_and!; [exact exlv_adq_tT|done|exact exlv_adq_tT|exact exlv_adq_lb|done]. Qed.

Lemma exwa_frame2 : Adequate DD exlv_Θ (judg_frame exlv_G2 exlv_Ω1 (Some tT) (Some exlv_e2) exlv_S exlv_M [] None).
Proof.
  split_and!.
  - intros R HR. destruct (exwa_frame_regions2 R HR) as [-> | ->]; by eexists.
  - by intros b [=].
  - apply Forall_singleton. exact exwa_adq_e2.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts tc_C] in HR. change (cenv_starts ∅) with (@nil (Region * Ty)) in HR.
    by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - by intros b [=].
  - intros t Ht. unfold exlv_G2 in Ht. cbn [judg_frame af_ltys tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & _)|[= <-]]]; [|by rewrite lookup_empty in Hl|exact exlv_coherent_tT].
    rewrite (exlv_ΓOk_one exlv_y _ _ Hx). exact exlv_coherent_tT.
  - intros R HR. destruct (exwa_frame_regions2 R HR) as [-> | ->].
    + exists Tree. split; [reflexivity|exact exlv_declared_Tree].
    + exists P. split; [reflexivity|exact exlv_declared_P].
  - by intros b [=].
Qed.

Example exwa_open :
  ThetaExt exlv_Θ exlv_Θ ∧
  Adequate DD exlv_Θ (rt_frame exlv_S exlv_M (ELet (MkVar 52) tT (EVal (VLoc (lr Lb))) (EVal (VVar exlv_y))) []).
Proof.
  rewrite <-exlv_r2_eq.
  apply (lem_world_adequacy (DD := DD) (FD := []) exlv_t2 exlv_Θ exlv_G2 exlv_Ω1 exlv_e2 tT exlv_Ω1 exlv_S exlv_M).
  - exact DD_wf.
  - intros fd Hfd. by apply elem_of_nil in Hfd.
  - exact exlv_valid_t2.
  - exact exlv_cc_t2.
  - reflexivity.
  - exact exwa_frame2.
  - exact (D_Ctx DD [] exlv_Θ exlv_S exlv_M CHole exlv_e2 exlv_Θ exlv_S exlv_M exlv_r2 exlv_step2).
Qed.

(** ** 2. A used region under a nonempty context *)

Lemma exwa_adq_k3 : ExprAdq DD exlv_Θ exlv_k3.
Proof.
  assert (HP : LocAdq DD exlv_Θ exlv_l2) by (exists P; split; [reflexivity|exact exlv_declared_P]).
  cbn. split_and!; [exact HP|reflexivity|exact exlv_declared_P| |exact HP|apply Forall_nil_2|done].
  split; [exact HP|]. exists P. split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity].
Qed.

Lemma exwa_rt_lv e : ExprAdq DD exlv_Θ e → RtAdq DD exlv_Θ exlv_S exlv_M e [].
Proof.
  intros He. split_and!; [|done|intros fd Hfd; by apply elem_of_nil in Hfd|intros fd p Hfd; by apply elem_of_nil in Hfd].
  intros R [HR|[HR|(fd & Hfd & _)]]; [| |by apply elem_of_nil in Hfd].
  - cbn in HR. apply elem_of_list_singleton in HR. injection HR as ->. exists Tree. split; [reflexivity|exact exlv_declared_Tree].
  - rewrite exlv_menv_names in HR. apply elem_of_cons in HR as [[=]|HR]. apply elem_of_list_singleton in HR.
    injection HR as ->. exists Tree. split; [reflexivity|exact exlv_declared_Tree].
Qed.

Example exwa_region_ctx :
  ThetaExt exlv_Θ exlr_Θ'' ∧ exlr_Θ'' !! Rfr = Some P ∧
  RtAdq DD exlr_Θ'' exlv_S exlv_M (fill exlv_E3 exlr_rB) [] ∧
  ExprAdq DD (<[Rn := P]> exlr_Θ'')
    (ELetLoc lRf (LStart Rfr P) (ELet qB (MkLTy P lRf) (EData MkP lRf []) (EVal (VLoc (lr Lb))))) ∧
  ExprAdq DD exlr_Θ'' exlv_k3.
Proof.
  assert (H : ThetaExt exlv_Θ exlr_Θ'' ∧ RtAdq DD exlr_Θ'' exlv_S exlv_M (fill exlv_E3 exlr_rB) []).
  { rewrite <-exlr_rB_lex.
    apply (world_adequacy_core (DD := DD) (FD := []) exlr_troot exlv_Θ exlv_G3 exlv_Ω3 (fill exlv_E3 exlr_eB) tT exlv_Ωd
      exlv_S exlv_M).
    - exact exlr_valid_troot.
    - exact exlr_cc_troot.
    - reflexivity.
    - apply exwa_rt_lv. rewrite exlr_fill. cbn [ExprAdq]. split_and!; [exact exlv_adq_tT|exact exlr_adq_eB|exact exwa_adq_k3].
    - exact (D_Ctx DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB exlr_Θ'' exlv_S exlv_M _ exlr_stepB). }
  destruct H as [Hx Hr]. split_and!; [done|reflexivity|done| |].
  - destruct Hr as (_ & Hw & _). cbn in Hw. destruct Hw as (_ & (_ & _ & Hb) & _). exact Hb.
  - destruct Hr as (_ & Hw & _). cbn in Hw. destruct Hw as (_ & _ & Hk). exact Hk.
Qed.

(** ** 3. Declarations that bind a region, across a region extension *)

Notation Rg := (MkRegion 130).

Definition exwa_bg : Expr := body_g R5 L5 vy vq.
Definition exwa_ig : Expr :=
  ELetLoc (MkLoc L5 (MkPos R5 [])) (LStart R5 P)
    (ELet vy (MkLTy Tree lh) (EData Leaf lh [])
      (ELet vq (MkLTy P (MkLoc L5 (MkPos R5 []))) (EData MkP (MkLoc L5 (MkPos R5 [])) []) (EVal (VVar vy)))).

Lemma exwa_bg_eq : exwa_bg = ELetRegion R5 P exwa_ig.
Proof. reflexivity. Qed.

Ltac exwa_adq_solve HT HP :=
  repeat split; try reflexivity; try apply Forall_nil_2; try exact exlv_declared_P; try exact exlv_declared_Tree;
  try exact HT; try exact HP;
  try (eexists; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]).

Lemma exwa_adq_bg : ExprAdq DD Θg exwa_bg.
Proof.
  assert (HT : LocAdq DD (<[R5 := P]> Θg) lh) by (exists Tree; split; [reflexivity|exact exlv_declared_Tree]).
  assert (HP : LocAdq DD (<[R5 := P]> Θg) (MkLoc L5 (MkPos R5 []))) by (exists P; split; [reflexivity|exact exlv_declared_P]).
  cbn. exwa_adq_solve HT HP.
Qed.

Lemma exwa_rt_g e : ExprAdq DD Θg e → RtAdq DD Θg [] ∅ e FDg.
Proof.
  intros He. split_and!; [|done| |].
  - intros R [HR|[HR|(fd & Hfd & HR)]]; [by apply elem_of_nil in HR|by apply exwa_menv_empty in HR|].
    apply elem_of_list_singleton in Hfd as ->. apply elem_of_list_In in HR. cbn in HR.
    assert (R = Rh) as -> by (intuition congruence). exists Tree. split; [reflexivity|exact exlv_declared_Tree].
  - intros fd Hfd. apply elem_of_list_singleton in Hfd as ->. exact exwa_adq_bg.
  - intros fd p Hfd Hp. apply elem_of_list_singleton in Hfd as ->. cbn in Hp.
    apply elem_of_list_singleton in Hp as ->. reflexivity.
Qed.

Lemma exwa_fresh_g : FreshForTransition Θg [] ∅ CHole exwa_bg FDg (NRegion Rg).
Proof. split; [fresh_lists|]. intros R [= <-]. apply not_elem_of_dom. reflexivity. Qed.

Lemma exwa_step_g : Step DD FDg (MkCfg Θg [] ∅ exwa_bg) (MkCfg (<[Rg := P]> Θg) [] ∅ (region_rename R5 Rg exwa_ig)).
Proof. exact (D_Ctx DD FDg Θg [] ∅ CHole exwa_bg _ [] ∅ _ (D_LetRegion DD FDg Θg [] ∅ CHole R5 P exwa_ig Rg exwa_fresh_g)). Qed.

Example exwa_decl :
  ThetaExt Θg (<[Rg := P]> Θg) ∧ (<[Rg := P]> Θg) !! R5 = None ∧
  ExprAdq DD (<[Rg := P]> Θg) (fd_body fd_g) ∧
  ExprAdq DD (<[Rg := P]> Θg) (region_rename R5 Rg exwa_ig) ∧
  region_rename R5 Rg exwa_ig =
    ELetLoc (MkLoc L5 (MkPos Rg [])) (LStart Rg P)
      (ELet vy (MkLTy Tree lh) (EData Leaf lh [])
        (ELet vq (MkLTy P (MkLoc L5 (MkPos Rg []))) (EData MkP (MkLoc L5 (MkPos Rg [])) []) (EVal (VVar vy)))).
Proof.
  pose proof (valid_t_body R5 L5 vy vq ltac:(reflexivity) ltac:(done) ltac:(done) ltac:(done)) as Hv.
  pose proof (cc_t_body R5 L5 vy vq) as Hcc.
  destruct (world_adequacy_core (DD := DD) (FD := FDg) (t_body R5 L5 vy vq) Θg (fun_ctx fd_g) (MkAlCtx A0 N0 ∅) exwa_bg
    (sch_res ts_g) _ [] ∅ _ _ _ _ Hv Hcc eq_refl (exwa_rt_g _ exwa_adq_bg) exwa_step_g) as [Hx (_ & He & Hb & _)].
  split_and!; [done|reflexivity| |done|reflexivity]. apply Hb. by left.
Qed.

(** ** 4. D-App with a nonempty supply and a local region *)

Notation loutNg := (MkLoc Lo (MkPos Ro [κN1])).

Definition Ag : AEnv := {[Ro := Started (fam_const DD Tree Lo)]}.
Definition Ng : LocSet := {[lout; loutNg]}.
Definition Ωg' : AlCtx := MkAlCtx Ag ∅ (∅ ∪ {[lout]}).
Definition tapp_g : rtree TLabel :=
  leaf (RApp ts_g [] (body_g R5 L5 vy vq)) (MkEJ Θg (MkTyCtx ∅ ∅ ∅) (MkAlCtx Ag Ng ∅) main_g (MkLTy Tree lout) Ωg').

Lemma valid_tapp_g : TValid DD FDg tapp_g.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply lookup_g.
  - split_and!; [done|intros i a Ha; done|]. exists (Lh, Rh). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - unfold Ng. set_solver.
  - by apply notin_fieldlinks_none.
  - obs.
  - intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
    + by apply notin_fieldlinks_none.
    + intros (l1 & le & Hl1 & _). by rewrite lookup_empty in Hl1.
    + intros Lx Hin. unfold Ng in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
  - reflexivity.
  - intros x. unfold Ng. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
    set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
  - done.
Qed.

Lemma cc_tapp_g : ClauseComplete tapp_g.
Proof. apply ClauseComplete_node. split; [by intros n Hn|]. constructor. Qed.

Lemma exwa_step_app : Step DD FDg (MkCfg Θg [] ∅ main_g)
  (MkCfg Θg [] ∅ (vsub ∅ (ls_expr (dapp_sigma ts_g [lout]) (body_g R5' L5' vy' vq')))).
Proof.
  apply (D_Ctx DD FDg Θg [] ∅ CHole main_g Θg [] ∅).
  apply (D_App DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) [(Lh, Rh)] [] (MkLTy Tree (loc_root Lh Rh))
    sup_g (body_g R5' L5' vy' vq') ∅).
  - apply lookup_g.
  - reflexivity.
  - split_and!; [done|intros i a Ha; done|]. exists (Lh, Rh). split; done.
  - done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - apply dapp_sigma_wf; [done|by_decide|]. intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - apply picks_g.
  - apply freshen_g.
  - reflexivity.
  - by_decide.
Qed.

Lemma exwa_adq_main_g : ExprAdq DD Θg main_g.
Proof.
  cbn. split; [|apply Forall_nil_2]. apply Forall_singleton. exists Tree. split; [reflexivity|exact exlv_declared_Tree].
Qed.

Example exwa_app_local :
  RtAdq DD Θg [] ∅ (vsub ∅ (ls_expr (dapp_sigma ts_g [lout]) (body_g R5' L5' vy' vq'))) FDg ∧
  vsub ∅ (ls_expr (dapp_sigma ts_g [lout]) (body_g R5' L5' vy' vq')) =
    ELetRegion R5' P (ELetLoc (MkLoc L5' (MkPos R5' [])) (LStart R5' P)
      (ELet vy' (MkLTy Tree (MkLoc Lo (MkPos Ro []))) (EData Leaf (MkLoc Lo (MkPos Ro [])) [])
        (ELet vq' (MkLTy P (MkLoc L5' (MkPos R5' []))) (EData MkP (MkLoc L5' (MkPos R5' [])) []) (EVal (VVar vy'))))) ∧
  Θg !! R5' = None.
Proof.
  split_and!; [|reflexivity|reflexivity].
  exact (proj2 (world_adequacy_core (DD := DD) (FD := FDg) tapp_g Θg (MkTyCtx ∅ ∅ ∅) (MkAlCtx Ag Ng ∅) main_g
    (MkLTy Tree lout) Ωg' [] ∅ _ _ _ _ valid_tapp_g cc_tapp_g eq_refl (exwa_rt_g _ exwa_adq_main_g) exwa_step_app)).
Qed.
