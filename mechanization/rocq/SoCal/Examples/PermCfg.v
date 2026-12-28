(** * Examples: runtime and configuration equivariance (thm:equivariance item 2)

    Applications of [Results.PermStore], [Results.PermStoreWF] and
    [Results.PermCfg]. The configuration-level examples are complete
    applications at configurations already proved well formed elsewhere; the
    component examples (labelled) read the laws at parts of those states or
    at small ad hoc environments:
    - the D-DataConstructor root configuration
      [⟨Θh; St4; M4; let z = Leaf Lc3^ρB in eBw⟩ : Box]
      ([Examples.PreservationDC.expd_cfgwf], witness [Examples.DCRoot.exdr_cfg]):
      a store of three events, a location map of four keys with a key
      resolved only by projection, pending and consumable members at an
      entry's position, a [C] chain;
    - [prog_f]'s initial configuration [⟨Θ_f; ε; M_f; f [L_b^{R_b}] ()⟩ : Tree]
      with its declaration ([Examples.CfgPreservation.excfg_cfgwf_f]);
    - the local-region configuration
      [⟨Θ; S; M; letregion R_U : P in let y = L_b^{R_b} in y⟩ : Tree]
      ([Examples.CfgPreservation.excfg_lr_cfgwf]).

    The permutations are swaps, except [exf_pm] ([SoCal.Examples.Perm]),
    whose atom bijection moves every atom; the theorems themselves take an
    arbitrary bijection.
    - [pcd] swaps the atoms [L_o ↔ Lc3], the regions [R_o ↔ R_b] (both keys
      of [Θh], at different types) and the variables [z ↔ w] (both [let]
      binders of the term).

    Examples:
    - [ex_pcfg_store] (component, at the actual store): the permuted store
      is the same three events in the same order, each address moved through
      its region; stamps [0, 1, 2] are read at the moved addresses through
      [Stamp_pm]; a written index and the maximum index through
      [written_at_pm] and [max_idx_pm]; write-once through [WriteOnce_pm].
    - [ex_pcfg_projection] (component, at the actual location map): [L_o^ρB]
      is no key of [M4] and resolves only by projection from [L_o^{R_o}]; its
      image is no key of the permuted map and resolves there to the same
      cursor.
    - [ex_pcfg_cases] (components): three different undefined or [φ]
      situations, each carried separately: (a) a location no binding of [M4]
      resolves; (b) an unstarted region, observed as [φ]; (c) a partial
      family undefined at a path of its region's type ([Apart],
      [SoCal.Examples.Perm]), whose observation stays undefined.
    - [ex_pcfg_member_front] (at the permuted configuration, from the
      transported [StoreWF]): swf:member-front's premises hold at the entry
      [Lc3^ρB]'s image with the consumable member [Lc2^ρB]'s image, so
      the clause is used, not vacuous; it yields a boundary (an end cursor,
      since the member is consumable) and a frontier, with the bound at [ε].
    - [ex_pcfg_dc]: [⊢ ⟨πΘh; πSt4; πM4; πe⟩ : Box] at [π b], by [CfgWF_pm];
      the region typing environment's two keys exchange types.
    - [ex_pcfg_reverse]: from the permuted configuration's well-formedness
      alone, at an arbitrary witness, the original's, by
      [CfgWFAt_pm_bwd] (not by the original's proof).
    - [ex_pcfg_decls]: [prog_f]'s configuration under [exf_pm], which moves
      the declared name [f]: configuration well-formedness is carried without
      [FixesFuns], which fails here. The call and the declaration keep [f].
      Function-name fixing enters at the full occurrence lists only: the
      permuted term's list differs from the image of the original's at the
      call ([NVar f] against [NVar x₁₁]), while their atom and region
      entries agree ([NVRel]); item 2 reads only the latter.
    - [ex_pcfg_local_region]: the local region's binder [R_U] exchanged with
      the root region [R_b]: the permuted configuration binds [R_b] locally
      and has [R_U] at its root.

    - [ex_pcfg_front_fallback] (component, actual store and map, empty
      pending set): the frontier's fallback at an unwritten root, where no
      traversal exists, carried by [Front_pm]; no traversal exists at the image
      either.

    Gaps. No example builds a configuration with nested [letregion]s: none
    of the proved configurations has one. The [MemberFront] example uses one
    entry and one member; the clause is carried at every reading by the
    theorem. The frontier's fallback is exercised at a component (empty
    pending set), not at a configuration's entry, where it does not arise. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Alloc Results.Alloc
  StoreWF Results.StoreWF Package Prepare Results.Prepare Rename Subst OpSubst Dynamic Results.Dynamic
  Results.LRBridge Results.PreservationLV Results.PreservationDC Results.Rooted Results.DAppPackage Results.CABridge
  Results.StepMeta Results.LELinked Results.CfgPreservation
  Perm Results.PermLaws Results.PermTyping Results.PermStore Results.PermStoreWF Results.PermCfg
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.StoreWF Examples.DAppCfg Examples.PartA Examples.PreservationLV
  Examples.PreservationLR Examples.PreservationAP Examples.ClaimDescends Examples.ChainWalk Examples.DCRoot
  Examples.PreservationDC Examples.CfgPreservation Examples.DCStoreWF Examples.Perm.

Definition pcd : NamePerm := swap_perm vzB vbB Lo Lc3 Ro Rb.

(** ** The store: events, order, stamps *)

Theorem ex_pcfg_store :
  pm_store pcd St4 =
    [(MkAddr (MkPos Rb [κB1; κN1]) 0, MkP); (MkAddr (MkPos Rb [κB1]) 1, Leaf); (MkAddr (MkPos Rb [κB2]) 0, MkP)] ∧
  Stamp (pm_store pcd St4) (MkAddr (MkPos Rb [κB1; κN1]) 0) 0 ∧
  Stamp (pm_store pcd St4) (MkAddr (MkPos Rb [κB1]) 1) 1 ∧
  Stamp (pm_store pcd St4) (MkAddr (MkPos Rb [κB2]) 0) 2 ∧
  1 ∈ written_at (pm_store pcd St4) (MkPos Rb [κB1]) ∧
  max_idx (pm_store pcd St4) (MkPos Rb [κB1]) = 1%Z ∧
  WriteOnce (pm_store pcd St4).
Proof.
  split_and!.
  - reflexivity.
  - apply (Stamp_pm pcd St4 (MkAddr (MkPos Ro [κB1; κN1]) 0) 0). by exists MkP.
  - apply (Stamp_pm pcd St4 (MkAddr ρB 1) 1). by exists Leaf.
  - apply (Stamp_pm pcd St4 (MkAddr (MkPos Ro [κB2]) 0) 2). by exists MkP.
  - change (MkPos Rb [κB1]) with (pm_pos pcd ρB). rewrite written_at_pm, written_at_spec. unfold St4, addrs. simpl.
    set_solver.
  - change (MkPos Rb [κB1]) with (pm_pos pcd ρB). rewrite max_idx_pm. reflexivity.
  - apply WriteOnce_pm. exact (proj2 (CfgWFAt_wlog _ _ _ _ _ exdr_cfg)).
Qed.

(** ** Resolution through projection *)

Lemma M4_lout_none : M4 !! lout = None.
Proof.
  unfold M4. rewrite lookup_insert_ne; [|by intros [=]]. rewrite lookup_insert_ne; [|by intros [=]].
  rewrite lookup_insert_ne; [|by intros [=]]. rewrite lookup_singleton_ne; [done|by intros [=]].
Qed.

Theorem ex_pcfg_projection :
  pm_loc pcd lout = MkLoc Lc3 (MkPos Rb [κB1]) ∧
  pm_menv pcd M4 !! pm_loc pcd lout = None ∧
  MRes DD (pm_theta pcd Θh) (pm_menv pcd M4) (pm_loc pcd lout) (cTree 0 0).
Proof.
  split_and!.
  - reflexivity.
  - rewrite lookup_pm_menv. apply M4_lout_none.
  - apply MRes_pm, M4_res_lout.
Qed.

(** ** Missing resolution, an unstarted region, an undefined family entry *)

Definition Θu : Theta := {[Rb := Tree]}.
Definition Au : AEnv := {[Rb := Unstarted]}.

Lemma M4_no_999 : ¬ MDef DD Θh M4 (MkLoc (MkAtom 999) (MkPos Ro [])).
Proof.
  intros (c & π0 & π1 & τR & τ0 & c0 & HM & _). cbn [loc_atom loc_pos pos_region] in HM. unfold M4 in HM.
  rewrite lookup_insert_ne in HM; [|by intros [=]]. rewrite lookup_insert_ne in HM; [|by intros [=]].
  rewrite lookup_insert_ne in HM; [|by intros [=]]. rewrite lookup_singleton_ne in HM; [done|by intros [=]].
Qed.

Theorem ex_pcfg_cases :
  (* (a) no binding of the permuted map resolves the image location *)
  ¬ MDef DD (pm_theta pcd Θh) (pm_menv pcd M4) (pm_loc pcd (MkLoc (MkAtom 999) (MkPos Ro []))) ∧
  (* (b) an unstarted region is observed as φ at its image *)
  pr pcd Rb = Ro ∧ Observe DD (pm_theta pcd Θu) (pm_aenv pcd Au) (pr pcd Rb) [] OPhi ∧
  (* (c) a partial family's undefined entry stays undefined: no observation at all *)
  observe DD (pm_theta exf_pm Θpart) (pm_aenv exf_pm Apart) (pr exf_pm Rb) [MkKey Node 1] = None.
Proof.
  split_and!.
  - rewrite MDef_pm. apply M4_no_999.
  - reflexivity.
  - apply Observe_phi_pm. apply observe_spec. reflexivity.
  - apply ex_perm_partial_family.
Qed.

(** ** swf:member-front at the permuted configuration *)

Lemma TyAt_ρB : TyAt DD Θh ρB Tree.
Proof. exists Box. split; [reflexivity|]. apply type_at_exact_spec. reflexivity. Qed.

Local Notation pΘ := (pm_theta pcd Θh).
Local Notation pS := (pm_store pcd St4).
Local Notation pM := (pm_menv pcd M4).
Local Notation pN := (pm_locset pcd NB0).
Local Notation pU := (pm_locset pcd UB0).

Theorem ex_pcfg_member_front :
  (* the clause's premises hold: an entry, a consumable member at its position, resolved *)
  Observe DD pΘ (pm_aenv pcd AB0) (pr pcd Ro) [κB1] (OLoc (pm_loc pcd lc3)) ∧
  pm_loc pcd lc2 ∈ pU ∧ pm_loc pcd lc2 ∉ pN ∧ MDef DD pΘ pM (pm_loc pcd lc2) ∧
  (* so a boundary (here an end cursor) and a frontier exist, with the bound at ε *)
  ∃ cb cf, MemBoundary DD pΘ pS pM pN pU (pm_loc pcd lc2) cb ∧ EndOf DD pΘ pS pM (pm_loc pcd lc2) cb ∧
    Front DD pΘ pS pM pN (pm_loc pcd lc3) cf ∧
    ∃ kb kf, root_at cb [] = Some kb ∧ root_at cf [] = Some kf ∧ kb ≤ kf.
Proof.
  pose proof (StoreWF_pm_fwd pcd DD Θh _ _ _ _ _ _ _ (CfgWFAt_storewf _ _ _ _ _ exdr_cfg)) as Hwf.
  destruct Hwf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmf & _).
  assert (HO : Observe DD pΘ (pm_aenv pcd AB0) (pr pcd Ro) [κB1] (OLoc (pm_loc pcd lc3))).
  { apply Observe_loc_pm. apply exsw_obs4. }
  assert (HU : pm_loc pcd lc2 ∈ pU) by (apply pm_locset_bij; unfold UB0; set_solver).
  assert (HN : pm_loc pcd lc2 ∉ pN) by (rewrite pm_locset_bij; unfold NB0; set_unfold; intros [[[H|H]|H]|H]; discriminate H).
  assert (HD : MDef DD pΘ pM (pm_loc pcd lc2)) by (apply MDef_pm; exists (cTree 1 1); apply M4_res_lc2).
  split; [exact HO|]. split; [exact HU|]. split; [exact HN|]. split; [exact HD|].
  destruct (Hmf (pr pcd Ro) [κB1] (pm_loc pcd lc3) (pm_loc pcd lc2) HO (elem_of_union_r _ _ _ HU) eq_refl HD)
    as [(cb & cf & Hb & Hf) Hall].
  assert (He : EndOf DD pΘ pS pM (pm_loc pcd lc2) cb) by (destruct Hb as [[Hn _]|[_ He0]]; [contradiction|exact He0]).
  exists cb, cf. split; [exact Hb|]. split; [exact He|]. split; [exact Hf|].
  apply (Hall cb cf Tree []); [exact Hb|exact Hf| |constructor].
  change (MkPos (pr pcd Ro) [κB1]) with (pm_pos pcd ρB). apply TyAt_pm, TyAt_ρB.
Qed.

(** ** The frontier's fallback: no traversal from an unwritten root

    Component example at the actual store and map, with the pending set
    taken empty (not the configuration's): [Lc3^ρB]'s root index [2] is
    unwritten at [ρB], so no traversal starts there, and the frontier is
    [M(Lc3^ρB)] by the write-once fallback. Its image is carried by
    [Front_pm], through the two-way law for [VWF]. *)

Lemma St4_no_vwf_lc3 : ¬ ∃ τ c1, TyAt DD Θh ρB τ ∧ VWF DD St4 ρB (cTree 2 1) τ c1.
Proof.
  intros (τ & c1 & _ & Hv). inversion Hv; subst.
  match goal with H : TagAt _ _ _ _ |- _ => destruct H as [_ (n & Hn)] end.
  destruct n as [|[|[|n]]]; simpl in Hn; inversion Hn.
Qed.

Theorem ex_pcfg_front_fallback :
  Front DD (pm_theta pcd Θh) (pm_store pcd St4) (pm_menv pcd M4) (pm_locset pcd ∅) (pm_loc pcd lc3) (cTree 2 1) ∧
  ¬ ∃ τ c1, TyAt DD (pm_theta pcd Θh) (pm_pos pcd ρB) τ ∧ VWF DD (pm_store pcd St4) (pm_pos pcd ρB) (cTree 2 1) τ c1.
Proof.
  split.
  - apply Front_pm. exists (cTree 2 1). split; [exact M4_res_lc3|]. right. split; [|done]. right.
    split; [exact (proj2 (CfgWFAt_wlog _ _ _ _ _ exdr_cfg))|exact St4_no_vwf_lc3].
  - intros (τ & c1 & Ht & Hv). apply St4_no_vwf_lc3. exists τ, c1. rewrite TyAt_pm in Ht. rewrite VWF_pm in Hv. done.
Qed.

(** ** The whole configuration, both directions *)

Theorem ex_pcfg_dc :
  CfgWF DD [] (pm_boot pcd exdr_bO) (pm_theta pcd Θh) (pm_store pcd St4) (pm_menv pcd M4)
    (pm_expr pcd (fill exdr_E expd_eL)) Box ∧
  pm_boot pcd exdr_bO = MkBoot Rb Lc3 Box ∧
  Θh !! Ro = Some Box ∧ Θh !! Rb = Some Tree ∧
  pm_theta pcd Θh !! Rb = Some Box ∧ pm_theta pcd Θh !! Ro = Some Tree.
Proof.
  split_and!.
  - exact (proj1 (CfgWF_pm pcd DD Θh [] exdr_bO St4 M4 (fill exdr_E expd_eL) Box) expd_cfgwf).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite lookup_pm_theta'. reflexivity.
  - rewrite lookup_pm_theta'. reflexivity.
Qed.

(** The converse, from the permuted configuration's well-formedness alone:
    any witness of it is pulled back by the inverse permutation. *)
Theorem ex_pcfg_reverse :
  CfgWF DD [] (pm_boot pcd exdr_bO) (pm_theta pcd Θh) (pm_store pcd St4) (pm_menv pcd M4)
    (pm_expr pcd (fill exdr_E expd_eL)) Box →
  ∃ t G Ω l Ω', CfgWFAt DD [] exdr_bO Θh St4 M4 (fill exdr_E expd_eL) Box t G Ω l Ω'.
Proof.
  intros (_ & _ & t' & G' & Ω1 & l' & Ω2 & H).
  exists (pm_tree (perm_inv pcd) t'), (pm_tyctx (perm_inv pcd) G'), (pm_alctx (perm_inv pcd) Ω1),
    (pm_loc (perm_inv pcd) l'), (pm_alctx (perm_inv pcd) Ω2).
  exact (CfgWFAt_pm_bwd pcd DD Θh [] exdr_bO St4 M4 (fill exdr_E expd_eL) Box t' G' Ω1 l' Ω2 H).
Qed.

(** ** Declarations: where function-name fixing enters *)

Theorem ex_pcfg_decls :
  CfgWF DD (pm_funs exf_pm FDf) (pm_boot exf_pm bN) (pm_theta exf_pm Θf) [] (pm_menv exf_pm Mf)
    (pm_expr exf_pm main_f) Tree ∧
  (* the source's condition fails: the variable bijection moves the declared name *)
  ¬ FixesFuns exf_pm FDf ∧
  (* the declaration and the call keep [f] *)
  fd_name <$> pm_funs exf_pm FDf = [vf] ∧ pm_expr exf_pm main_f = EApp vf [MkLoc (MkAtom 1) (MkPos Rf [])] [] ∧
  (* the full occurrence lists differ at the call ... *)
  expr_names (pm_expr exf_pm main_f) ≠ pm_name exf_pm <$> expr_names main_f ∧
  (* ... while their atom and region entries, all that item 2 reads, agree *)
  NVRel exf_pm (expr_names (pm_expr exf_pm main_f)) (expr_names main_f).
Proof.
  split_and!.
  - exact (proj1 (CfgWF_pm exf_pm DD Θf FDf bN [] Mf main_f Tree) excfg_cfgwf_f).
  - intros H. specialize (H fd_f ltac:(by left)). simpl in H. discriminate.
  - reflexivity.
  - reflexivity.
  - apply expr_names_call_pm. simpl. discriminate.
  - apply expr_names_nv.
Qed.

(** ** A local region exchanged with a root region *)

Definition plr : NamePerm := swap_perm vzB vzB Lb Lb RU Rb.

Theorem ex_pcfg_local_region :
  CfgWF DD [] (pm_boot plr bN) (pm_theta plr exlv_Θ) (pm_store plr exlv_S) (pm_menv plr exlv_M)
    (pm_expr plr exlr_eU) Tree ∧
  (match pm_expr plr exlr_eU with ELetRegion R _ _ => R = Rb | _ => False end) ∧
  b_reg (pm_boot plr bN) = RU ∧ pm_theta plr exlv_Θ !! RU = Some Tree ∧ pm_theta plr exlv_Θ !! Rb = None.
Proof.
  split_and!.
  - exact (proj1 (CfgWF_pm plr DD exlv_Θ [] bN exlv_S exlv_M exlr_eU Tree) excfg_lr_cfgwf).
  - reflexivity.
  - reflexivity.
  - rewrite lookup_pm_theta'. reflexivity.
  - rewrite lookup_pm_theta'. reflexivity.
Qed.
