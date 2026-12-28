(** * lem:type-safety-general and thm:type-safety: examples

    Complete applications of [Results.TypeSafety] to concrete runs of the
    encoded semantics. Each run is an actual [Steps] derivation, built from
    actual [Step]s; no configuration after the start is proved well formed
    by hand, and no next step is supplied: the well-formedness and the
    value-or-step alternative are the theorems' conclusions.

    Program-level applications (every hypothesis of thm:type-safety
    discharged from the program's admission proof, the initial
    configuration derived, never supplied):
    - [prog_node] ([Examples.Typing], admitted by
      [Examples.Admission.ex_admitted_node]): D-DataConstructor writing
      [MkP] at [L_b^{R_b.(Node,1)}] under [let p = □ in …], D-Let-Val, then
      D-LetLoc-Advance-Field, which binds a new atom [L_n] at [R_b] in [M]
      ([exts_node_alloc]). The reached expression is a [letloc], not a
      value, so the theorem's other alternative holds: a next step from the
      reached configuration, with [Θ_b ⊑ Θ₁] ([exts_node_run]).
    - [prog_f] ([Examples.TypingMore], admitted by
      [Examples.Admission.ex_admitted_f]): zero steps (the initial call is
      not a value, so a next step exists: [exts_f_zero]); one D-App step,
      reaching [Leaf L_b^{R_b}], not a value, so a next step exists
      ([exts_f_call]); D-App then D-DataConstructor, reaching the value
      [L_b^{R_b}] ([exts_f_value]).

    Applications of the general lemma from a configuration proved well
    formed elsewhere (not from a program's admission):
    - [exts_lr_value]: D-LetRegion then D-Let-Val
      ([Examples.CfgPreservation.excfg_steps_lr]): [Θ] extended by a region
      not in the initial [Θ], ending at a value.

    Not claimed: that any run shown is the only run from its start
    configuration, that any run terminates, or which next step is taken:
    the step alternative is an existential, read off the theorem.

    Within this file, no program-level run changes [Θ], and no run takes a
    D-Case or a D-LetLoc-Start step. [Examples.Copy] has a program-level run
    with all three: its admitted program's fifteen-step run starts with
    D-LetRegion, takes D-LetLoc-Start and two D-Case steps, and every one of
    its configurations is well formed by thm:type-safety ([cp_trace_safe]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Admission Results.Admission StoreWF Results.StoreWF Rename Subst OpSubst Prepare Results.Prepare
  Dynamic Results.Dynamic Results.CfgPreservation Results.TypeSafety
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.PartA Examples.DAppCfg
  Examples.PreservationLV Examples.PreservationLR Examples.CfgPreservation
  Examples.TypingMore Examples.Typing Examples.Admission.

Lemma exts_vwf {St ρ c τ' c'} t : Valid DD St t → vconcl t = VJ ρ c τ' c' → VWF DD St ρ c τ' c'.
Proof. intros Hv Hc. apply VWF_iff_tree. by exists t. Qed.

(** ** 1. [prog_node]: a run that binds a new location *)

Definition exts_M0 : MEnv := init_menv DD bN.
Definition exts_S1 : Store := [(MkAddr pRN 0, MkP)].
Definition exts_E1 : Ctx := CLet vp (MkLTy P lf) CHole e2.

Lemma exts_M0_eq : exts_M0 = {[lr Lb := cTree 0 0]}.
Proof. reflexivity. Qed.

Lemma exts_res_lf : MRes DD Θb exts_M0 lf (cP 0).
Proof.
  exists [], [κN1], Tree, Tree, (cTree 0 0).
  split_and!; [reflexivity|reflexivity|reflexivity|constructor|apply PathOf_Tree_N1|reflexivity].
Qed.

Lemma exts_res_root : MRes DD Θb exts_M0 (lr Lb) (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

(** Step 1, D-DataConstructor under [let p = □ in e2]: [MkP] at [R_b.(Node,1)][0]. *)
Lemma exts_node_s1 :
  Step DD [] (MkCfg Θb [] exts_M0 e1) (MkCfg Θb exts_S1 exts_M0 (fill exts_E1 (EVal (VLoc lf)))).
Proof.
  exact (D_Ctx DD [] Θb [] exts_M0 exts_E1 (EData MkP lf []) Θb exts_S1 exts_M0 _
    (D_Data DD [] Θb [] exts_M0 exts_E1 MkP lf [] 0 ∅ exts_res_lf)).
Qed.

(** [e2] with [p := L_b^{R_b.(Node,1)}]: the reduct D-Let-Val computes. *)
Definition exts_e7 : Expr := EData Node (lr Lb) [VLoc lf; VVar vy; VVar vz].
Definition exts_e6 : Expr := ELet vz (MkLTy Tree (lr L3)) (EData Leaf (lr L3) []) exts_e7.
Definition exts_e5 : Expr := ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2))) exts_e6.
Definition exts_e4 : Expr := ELet vy (MkLTy Tree (lr L2)) (EData Leaf (lr L2) []) exts_e5.
Definition exts_e3 : Expr := ELetLoc (lr L2) (LAdvTags (lr L1) Node) exts_e4.
Definition exts_e2 : Expr := ELetLoc (lr L1) (LAdvField (lr Lb) Node 1 (MkLTy P lf)) exts_e3.

Lemma exts_node_s2 :
  Step DD [] (MkCfg Θb exts_S1 exts_M0 (fill exts_E1 (EVal (VLoc lf)))) (MkCfg Θb exts_S1 exts_M0 exts_e2).
Proof.
  refine (D_Ctx DD [] Θb exts_S1 exts_M0 CHole (fill exts_E1 (EVal (VLoc lf))) Θb exts_S1 exts_M0 exts_e2
    (D_LetVal DD [] Θb exts_S1 exts_M0 CHole vp (MkLTy P lf) (VLoc lf) e2 _)); by_decide.
Qed.

(** Step 3, D-LetLoc-Advance-Field: the [MkP] field from [⟨0⟩] ends at
    [⟨1⟩]; the new atom [L_n] is bound at [R_b] to [⟨0⟩ (Node,1, ⟨1⟩)]. *)
Notation Ln := (MkAtom 900).

Definition exts_M3 : MEnv := <[MkLoc Ln pR := cTree 0 1]> exts_M0.
Definition exts_e3' : Expr := atom_rename L1 Ln exts_e3.

Ltac exts_fresh := apply fresh_transition_iff; by_decide.

Lemma exts_node_s3 : Step DD [] (MkCfg Θb exts_S1 exts_M0 exts_e2) (MkCfg Θb exts_S1 exts_M3 exts_e3').
Proof.
  apply (D_Ctx DD [] Θb exts_S1 exts_M0 CHole exts_e2 Θb exts_S1 exts_M3 exts_e3').
  apply (D_Field DD [] Θb exts_S1 exts_M0 CHole L1 pR Lb Node 1 P Lb exts_e3 Ln (cTree 0 0) (cP 0) (cP 1)).
  - exact exts_res_root.
  - reflexivity.
  - apply (exts_vwf (mkp pRN 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
  - exts_fresh.
Qed.

Lemma exts_node_steps :
  Steps DD [] (init_cfg prog_node bN Θb) (MkCfg Θb exts_S1 exts_M3 exts_e3').
Proof.
  eapply rtc_l; [exact exts_node_s1|]. eapply rtc_l; [exact exts_node_s2|].
  eapply rtc_l; [exact exts_node_s3|]. apply rtc_refl.
Qed.

(** The run binds a location the initial map does not. *)
Lemma exts_node_alloc : exts_M0 !! MkLoc Ln pR = None ∧ exts_M3 !! MkLoc Ln pR = Some (cTree 0 1).
Proof. split; reflexivity. Qed.

Lemma exts_e3'_not_val : ∀ v, exts_e3' ≠ EVal v.
Proof. intros v H. cbv in H. discriminate H. Qed.

(** thm:type-safety at [prog_node], every hypothesis from
    [ex_admitted_node]: the reached configuration is well formed at
    [Tree], and, not being a value, steps. *)
Theorem exts_node_run :
  ThetaExt Θb Θb ∧ CfgWF DD [] bN Θb exts_S1 exts_M3 exts_e3' Tree ∧
  ∃ Θ1 S1 M1 e1', ThetaExt Θb Θ1 ∧ Step DD [] (MkCfg Θb exts_S1 exts_M3 exts_e3') (MkCfg Θ1 S1 M1 e1').
Proof.
  destruct ex_admitted_node as (Hc & Hd & Hsb & HΘ & Hp).
  destruct (thm_type_safety prog_node bN Θb tprog Tree (lr Lb) Ωf Θb exts_S1 exts_M3 exts_e3'
    Hc Hd Hsb HΘ Hp exts_node_steps) as (Hext & Hw & [[v Hv]|Hst]).
  - by destruct (exts_e3'_not_val v Hv).
  - split_and!; [exact Hext|exact Hw|exact Hst].
Qed.

(** ** 2. [prog_f]: zero steps, a call, and a run to a value *)

Lemma exts_f_init : init_cfg prog_f bN Θf = MkCfg Θf [] Mf main_f.
Proof. reflexivity. Qed.

(** Zero steps: the call [f [L_b^{R_b}] ()] is not a value, so it steps. *)
Theorem exts_f_zero :
  CfgWF DD FDf bN Θf [] Mf main_f Tree ∧
  ∃ Θ1 S1 M1 e1', ThetaExt Θf Θ1 ∧ Step DD FDf (MkCfg Θf [] Mf main_f) (MkCfg Θ1 S1 M1 e1').
Proof.
  destruct (thm_type_safety_at prog_f bN Θf tprog_f tT Ωm Θf [] Mf main_f ex_admitted_f (rtc_refl _ _))
    as (_ & Hw & [[v Hv]|Hst]); [discriminate Hv|].
  split; [exact Hw|exact Hst].
Qed.

(** One D-App step: the reduct [Leaf L_b^{R_b}] is well formed at [Tree]
    and, not being a value, steps. *)
Theorem exts_f_call :
  CfgWF DD FDf bN Θf [] Mf (EData Leaf (lr Lb) []) Tree ∧
  ∃ Θ1 S1 M1 e1', ThetaExt Θf Θ1 ∧
    Step DD FDf (MkCfg Θf [] Mf (EData Leaf (lr Lb) [])) (MkCfg Θ1 S1 M1 e1').
Proof.
  destruct (thm_type_safety_at prog_f bN Θf tprog_f tT Ωm Θf [] Mf (EData Leaf (lr Lb) []) ex_admitted_f
    (rtc_once _ _ excfg_dapp_step)) as (_ & Hw & [[v Hv]|Hst]); [discriminate Hv|].
  split; [exact Hw|exact Hst].
Qed.

(** D-App then D-DataConstructor: the reached expression is the value
    [L_b^{R_b}], well formed at [Tree], the store one event longer. *)
Theorem exts_f_value :
  ThetaExt Θf Θf ∧ CfgWF DD FDf bN Θf excfg_Sf Mf (EVal (VLoc (lr Lb))) Tree ∧
  ((∃ v, EVal (VLoc (lr Lb)) = EVal v) ∨
   ∃ Θ1 S1 M1 e1', ThetaExt Θf Θ1 ∧ Step DD FDf (MkCfg Θf excfg_Sf Mf (EVal (VLoc (lr Lb)))) (MkCfg Θ1 S1 M1 e1')) ∧
  excfg_Sf = snoc [] (MkAddr pR 0) Leaf.
Proof.
  destruct (thm_type_safety_at prog_f bN Θf tprog_f tT Ωm Θf excfg_Sf Mf (EVal (VLoc (lr Lb))) ex_admitted_f
    excfg_steps_f) as (Hext & Hw & Halt).
  split_and!; [exact Hext|exact Hw|exact Halt|reflexivity].
Qed.

(** ** 3. A run that extends [Θ], from a configuration proved well formed *)

Theorem exts_lr_value :
  ThetaExt exlv_Θ excfg_Θr ∧ exlv_Θ !! RfU = None ∧ excfg_Θr !! RfU = Some P ∧
  CfgWF DD [] bN excfg_Θr exlv_S exlv_M (EVal (VLoc (lr Lb))) Tree ∧
  ((∃ v, EVal (VLoc (lr Lb)) = EVal v) ∨
   ∃ Θ1 S1 M1 e1', ThetaExt excfg_Θr Θ1 ∧
     Step DD [] (MkCfg excfg_Θr exlv_S exlv_M (EVal (VLoc (lr Lb)))) (MkCfg Θ1 S1 M1 e1')).
Proof.
  destruct (lem_type_safety_general _ _ _ _ _ _ _ _ _ excfg_lr_cfgwf excfg_steps_lr) as (Hext & Hw & Halt).
  split_and!; [exact Hext|reflexivity|reflexivity|exact Hw|exact Halt].
Qed.
