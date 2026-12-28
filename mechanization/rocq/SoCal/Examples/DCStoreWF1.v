(** * lem:preservation-dc, post-state allocation and seven store clauses: examples

    [Results.DCWhere], [Results.DCAlloc] and [Results.DCStoreWF1] applied at
    the three T-DataConstructor witnesses of [Examples.CoverDatacon] (each
    the root, or a node with the root's input, of an actual valid
    derivation with a store and map carrying all fourteen [StoreWF] clauses,
    the write log, [MWF], [⊢data]) and at the rooted contracts of
    [SoCal.Results.DCRoot] ([Examples.DCRoot]). No store witness is rebuilt.

    Labels. "complete theorem application": [dc_post_eleven] or
    [dc_allocwf] applied to a [PresHyps] and the actual [BasicStep], the
    conclusion read off. "complete core application": [dc_allocwf_core],
    [dc_complete_core], [CReal_extend], [dc_nursery_core],
    [NurseryCross_sub], [dc_chains_core], [dc_straddler_core],
    [dc_entrymax_core] applied with every premise discharged: input clauses
    from the witness's [StoreWF], [DCFamFacts] from restoration
    ([lem_constructor_restores] / [constructor_restores_core] through
    [DCRestores_famfacts]), [DCReady] from [lem_ready_nursery_root],
    the three consumable clauses from [lem_cover_datacon_core];
    write-once and [Extends] of [S⁺] are computed facts. "complete
    application" of a [DCWhere] lemma: its only hypothesis is the rule
    instance, here the derivation's own ([adequacy_Data]). "component":
    [dc_U'] (the rule's [U'] equation) or a [DCWhere] lemma at the
    hand-built store-free rule instance [exds_ruleX]. Cursors and types the
    theorems return are pinned by resolution, [TyAt], [TypeAt] and
    lem:vwf-fun (1) functionality; which disjunct of awf:entry-written
    holds is decided by a computed [written_at] fact; observations of the
    input environments and [max_idx] values are computed.

    Reading lemmas take a conclusion as hypothesis ([exds_leaf_alloc_read]
    / [exds_LeafAllocR], [exds_leaf_read] / [exds_LeafR],
    [exds_node_alloc_read], [exds_node_read]), so cores and rooted theorems
    feed the same reading.

    1. [exds_node_override] (complete applications of [dcw_A],
       [dcw_obs_in], [dcw_fam_obs]): at the mixed [Node] ([t8], [ρ = R.ε])
       the input [Ac L3] observes the last self-recursive chain atom
       [L3^R], [L3^{R.(Node,1)}]; the output [L^R], [L^{R.(Node,1)}]; the
       families read off [dcw_A]. At the [MkBox] ([tK], [R_o.ε]): [L2x^{R_o}]
       becomes [L_o^{R_o}]. [exds_ruleX_where] (component): a deeper typed
       descendant, [ρB.(Node,1)], changes from [L_o^{ρB.(Node,1)}] to
       [Lc3^{ρB.(Node,1)}] under a nullary [Leaf] at [ρB].
    2. [exds_leaf_outside] (complete applications of [dcw_observe_out],
       [dcw_fam_untyped]): at the [Leaf] ([tBleaf]), [R_o.ε] and
       [R_o.(MkBox,2)] (same region, outside the family) observe
       [L_o^{R_o}], [L_o^{R_o.(MkBox,2)}] in both; [ρB.(MkBox,2)] (family,
       not a path of [Tree]) observes nothing. At [tBleaf] [A_o = A]
       ([AB0]), so this agreement is literal there; [exds_ruleX_where]
       (component) shows the same agreement where [A_o ≠ A].
    3. [exds_leaf_survivors] (complete core application of
       [dc_nursery_core]; [dcw_N_out], [dcw_N_sub]): [N_o = {L_o^{R_o},
       L_o^ρB, Lc1^ρB}]; each resolution pinned, each root cell unwritten in
       [S⁺]; [ρB[2]] is the destination's.
    4. [exds_leaf_retained] ([dcw_U_cases], [dcw_U_out] complete; [dc_U']
       component): [L_o^{ρB.(Node,1)}], [Lc2^ρB] kept (both in the family),
       [L_o^{R_o.(MkBox,2)}] by agreement. [exds_consumed_absent] ([dc_U']
       component, [dcw_U_cases] complete): the [Node]'s payload and two
       self-recursive children, the [MkBox]'s two fields, absent from [U'].
    5. [exds_node_cores] (complete core application, [m = 1], [p = 2]):
       [exds_node_post] ([SWFEleven]); swf:allocation at [R.ε] ([L^R],
       [⟨0⟩(⟨0⟩)], traversal to [⟨5⟩(⟨2⟩)]) and at [R.(Node,1)] (the
       consumed payload's location [L^{R.(Node,1)}], [⟨0⟩], traversal
       branch); swf:complete, -constraints, -claims-walk, -claims-cover
       ([R.(Node,1)[1]] bracketed by [L^R] at [(Node,1)], [[0, 2)]).
    6–7. [exds_leaf_cores] (complete core application, nullary, prefix
       [(MkBox,1) ≠ ε]): [exds_leaf_post]; [DCReady]'s bound at [Lc1^ρB],
       [0 ≤ 2]; [DCFamFacts] at [(Node,1)]; [exds_LeafAllocR]:
       swf:allocation inside the overridden family at [ρB.(Node,1)]
       ([Lc3^{ρB.(Node,1)}], [i_{(Node,1)} = ⟨1⟩], [P], unwritten branch) and
       at [ρB] ([⟨2⟩(⟨1⟩)], traversal branch), outside at [R_o.ε]
       ([L_o^{R_o} ∈ N_o], awf:above-mark [0 > -1]); [exds_LeafR]: one
       instance of each of the eleven clauses, with the guards: swf:chains
       conjunct 3 at the entry [L_o^{R_o} ∈ N_o] outside the family,
       conjunct 1 at [L_o^ρB], [Lc1^ρB] in both directions, conjunct 2 at
       [L_o^ρB] (named only by [Lc1^ρB]'s entry); swf:straddler at the spanning
       [L_o^{R_o}] ([L_o^ρB ∈ N_o]), chain root [L_o^{R_o}] itself;
       swf:entry-max at [ρB], entry [Lc3^ρB], survivors [Lc1^ρB], [L_o^ρB]
       ([0 ≤ 2]); swf:nursery-cross at [L_o^ρB], [Lc1^ρB], strict lead
       [0 < 1] at [(Node,1)].
    8. [exds_rooted_Q] (complete theorem applications of [dc_post_eleven]
       and [dc_allocwf] at [exdr_hyps], [Q = {R_x}], [E = let z = □ in eBw],
       step [exdr_step]): [i = 2], [CF4], [S' = St4 · (ρB[2], Leaf)],
       [f = ⟨3⟩(⟨1⟩)]; agreement at [L_o^{R_o.(MkBox,2)}], [L_o^{R_o}],
       [R_o.ε]; [A_o(R_x)] undefined; [DCFamFacts]; [exds_LeafR],
       [exds_LeafAllocR]. [exds_rooted_empty]: [Q = ∅] through [exdr_hyps0]
       and through [cfg_dc_hyps] at [exdr_cfg].
    9. [exds_box_cores] (complete core application, [m = 2], [p = 0]):
       [exds_box_post]; swf:allocation at the composite descendant
       [R_o.(MkBox,1).(Node,1)] (unwritten branch) and at [R_o.(MkBox,1)]
       (the consumed field's location, traversal branch).
    10. [exds_env_where] (complete applications of [dcw_sort], [dcw_dom],
       [dcw_unstarted], [dcw_dest_started]).

    Gaps and vacuity.
    - At [tBleaf] the rule's [A_o] is [A]: no derivation witness has a
      destination at a nonempty prefix whose override changes an
      observation, nor a state with a same-region position outside the
      family where [A_o ≠ A] ([t8], [tK] are region roots, the family is
      the whole region). Both are shown only at the store-free
      [exds_ruleX] (component).
    - The rooted theorems are applied at the [Leaf] only (the only
      [PresHyps] built, [SoCal.Examples.DCRoot]); the [Node] and [MkBox]
      run through the cores.
    - At [t8] and [tK], [N_o = ∅]: swf:nursery, swf:chains (all three
      conjuncts), swf:entry-max, swf:straddler, swf:nursery-cross and
      [DCReady] are vacuous there, and [U_o] is a singleton, so
      swf:claims-disjoint is vacuous. At [tBleaf] every one of the eleven
      clauses has a non-vacuous instance.
    - Vacuous by the theorems themselves (no example possible): the
      in-family branches of swf:chains conjunct 3 and swf:straddler, and of
      swf:entry-max strictly below [ρ]; every in-family instance read here
      has its entry outside [N_o].
    - swf:nursery-cross: the only strict lead at [tBleaf]'s post-state is
      at [π₁ = (Node,1)], forcing [π₃ = ε] ([Tree]'s paths); the clause's
      deeper [π₃] is not exercised. Its straddler instance has the entry
      its own chain root (no [advanceField] link).
    - Not exercised: [p = 1]; purely self-recursive ([m = 0], [p > 0]); a
      [J] under a T-LetRegion (local [Θ]); [FD ≠ []]; a positional-family
      position with an observation whose suffix is untyped (impossible by
      [dcw_fam_obs]); [dca_entry] and [dcw_obs_out_desc] are applied only
      inside the cores and [dcw_obs_out]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Dynamic Results.Dynamic
  Results.Adequacy Results.MapFresh Results.Descent Package Results.Restriction Results.InertRestore
  Results.InertWeaken Results.Rooted Results.Inversion Results.PreservationLV
  Results.ChainWalk Results.DCStep Results.WriteOnceDatacon Results.CoverDatacon Results.ReadyNursery
  Results.CtorOutEntry Results.ConstructorRestores Results.DCRoot
  Results.DCWhere Results.DCAlloc Results.DCStoreWF1
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.CoverDatacon Examples.ConstructorRestores Examples.DCRoot.

(** ** The two derivation instances, restated with their components *)

Lemma exds_rule4 :
  Rule_Data DD [] [] []
    (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) (MkAlCtx AB0 NB0 UB0) (EData Leaf lc3 []) (MkLTy Tree lc3) (MkAlCtx AB0 NBz UBz)).
Proof. exact excd_rule4. Qed.

Lemma exds_rule8 :
  Rule_Data DD [P; Tree; Tree] [L1] [L2; L3]
    (MkEJ Θh (MkTyCtx ∅ U6 Ch3) (MkAlCtx (Ac L3) N4 U6) (EData Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)])
      (MkLTy Tree (lr Lb)) (MkAlCtx (Ac Lb) ∅ {[lr Lb]})).
Proof. exact excd_rule8. Qed.

Lemma exds_rule5 :
  Rule_Data DD [Tree; P] [L1x; L2x] []
    (MkEJ Θh (MkTyCtx ∅ ΣK CBk) (MkAlCtx ABp2 NBf2 UBm) (EData MkBox lo0 [VLoc lout; VLoc lpB]) (MkLTy Box lo0)
      (MkAlCtx ABc ∅ {[lo0]})).
Proof. exact excd_rule5. Qed.

(** ** The premises of the cores, each from its source theorem *)

(** [DCFamFacts] at the [Leaf]: lem:constructor-restores at [tBz]'s [[0]]
    (the source form with freshness, [lem_constructor_restores]), read
    through [DCRestores_famfacts]. *)
Lemma exds_famfacts4 : DCFamFacts DD Θh S4'' M4 lc3 Tree AB0 NBz.
Proof.
  excr_on4 (@lem_constructor_restores DD []) H.
  destruct (H 2 CF4 M4_res_lc3 excr_fresh4) as (f & _ & _ & Hall).
  exact (DCRestores_famfacts DD Θh St4 M4 lc3 Leaf Tree 2 CF4 f AB0 NBz UBz Hall).
Qed.

(** [DCFamFacts] at the [Node]: [constructor_restores_core] at [t8]'s root. *)
Lemma exds_famfacts8 : DCFamFacts DD Θh S8'' M8 (lr Lb) Tree (Ac Lb) ∅.
Proof.
  excr_on8 (@constructor_restores_core DD []) H.
  destruct (H 0 CF8 M8_res_Lb) as (f & _ & _ & Hall).
  exact (DCRestores_famfacts DD Θh St8 M8 (lr Lb) Node Tree 0 CF8 f (Ac Lb) ∅ {[lr Lb]} Hall).
Qed.

(** [DCReady] at the [Leaf]: lem:ready-nursery (its root form, [lem_ready_nursery_root]) at
    [tBleaf], its clauses from [storewf4]. *)
Lemma exds_ready4 : DCReady DD Θh M4 NBz lc3.
Proof.
  intros x c cx Hx Hpos Hl Hxc.
  destruct storewf4 as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & Hem & _).
  exact (lem_ready_nursery_root (FD := []) tBleaf Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz St4 M4
    x valid_tBleaf eq_refl DD_wf M4_wf wlog4 Hcr Hnur Hwalk Hem Hpos Hx c cx Hl Hxc).
Qed.

(** [DCReady] at the [Node] ([N' = ∅]: vacuous, still the theorem's). *)
Lemma exds_ready8 : DCReady DD Θh M8 ∅ (lr Lb).
Proof.
  intros x c cx Hx Hpos Hl Hxc.
  destruct storewf8 as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & Hem & _).
  exact (lem_ready_nursery_root (FD := []) t8 Θh G8 Ω6 Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf St8
    M8 x valid_t8 eq_refl DD_wf M8_wf wlog8 Hcr Hnur Hwalk Hem Hpos Hx c cx Hl Hxc).
Qed.

(** The appended stores: write-once, extending the input (computed facts). *)
Lemma exds_wo4 : WriteOnce S4''.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma exds_ext4 : Extends St4 S4''.
Proof. apply Extends_snoc. exact excr_fresh4. Qed.

Lemma exds_wo8 : WriteOnce S8''.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma exds_ext8 : Extends St8 S8''.
Proof. apply Extends_snoc. by_decide. Qed.

(** ** The cores at the [Leaf] (nullary, nonempty prefix [ρB = R_o.(MkBox,1)])

    [dc_allocwf_core] and the seven clause cores, every premise discharged:
    the input clauses from [storewf4], [DCFamFacts] from restoration,
    [DCReady] from readiness; [lem_cover_datacon_core] supplies the
    three consumable clauses. *)
Theorem exds_leaf_post : SWFEleven DD Θh (ΣB0 ∪ {[lc3]}) CBr AB0 NBz UBz M4 S4''.
Proof.
  pose proof storewf4 as (Hcomp & Hcr & Halloc & Hnur & Hwalk & Hcov & Hdis & Hch & Hem & _ & _ & Hstr & _ & Hnc).
  destruct (lem_cover_datacon_core (DD := DD) (FD := []) [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 []
    (MkLTy Tree lc3) AB0 NBz UBz [] valid_tBleaf St4 M4 M4_wf DD_wf wlog4 Hcr Hnur Hwalk 2 CF4 M4_res_lc3 Hcov Hdis)
    as (_ & Hw' & Hcv' & _ & Hd').
  split_and!.
  - exact (dc_complete_core St4 S4'' M4 ΣB0 lc3 (cTree 2 1) Tree (cTree 3 1) Hcomp exds_ext4 exds_wo4 M4_res_lc3
      ltac:(tyat) leaf4_vwf).
  - exact (CReal_extend St4 S4'' CBr M4 exds_ext4 exds_wo4 Hcr).
  - exact (dc_allocwf_core exds_rule4 St4 M4 2 Halloc exds_wo4 exds_famfacts4).
  - exact (dc_nursery_core exds_rule4 St4 M4 2 CF4 Hnur Hch M4_res_lc3).
  - exact Hw'.
  - exact Hcv'.
  - exact Hd'.
  - exact (dc_chains_core exds_rule4 (DCFamFacts_obs exds_famfacts4) M4 Hch).
  - exact (dc_entrymax_core exds_rule4 (DCFamFacts_obs exds_famfacts4) M4 Hem exds_ready4).
  - exact (dc_straddler_core exds_rule4 (DCFamFacts_obs exds_famfacts4) Hstr).
  - exact (NurseryCross_sub M4 NB0 NBz (dcw_N_sub exds_rule4) Hnc).
Qed.

(** ** The cores at the mixed [Node] ([m = 1], [p = 2], [R.ε]) *)
Theorem exds_node_post : SWFEleven DD Θh (U6 ∪ {[lr Lb]}) Ch3 (Ac Lb) ∅ {[lr Lb]} M8 S8''.
Proof.
  pose proof storewf8 as (Hcomp & Hcr & Halloc & Hnur & Hwalk & Hcov & Hdis & Hch & Hem & _ & _ & Hstr & _ & Hnc).
  destruct (lem_cover_datacon_core (DD := DD) (FD := []) [P; Tree; Tree] [L1] [L2; L3] Θh ∅ U6 Ch3 (Ac L3) N4 U6
    Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT (Ac Lb) ∅ {[lr Lb]} _ valid_t8 St8 M8 M8_wf DD_wf wlog8
    Hcr Hnur Hwalk 0 CF8 M8_res_Lb Hcov Hdis) as (_ & Hw' & Hcv' & _ & Hd').
  split_and!.
  - exact (dc_complete_core St8 S8'' M8 U6 (lr Lb) (cTree 0 0) Tree (cTree 5 2) Hcomp exds_ext8 exds_wo8 M8_res_Lb
      ltac:(tyat) node8_vwf).
  - exact (CReal_extend St8 S8'' Ch3 M8 exds_ext8 exds_wo8 Hcr).
  - exact (dc_allocwf_core exds_rule8 St8 M8 0 Halloc exds_wo8 exds_famfacts8).
  - exact (dc_nursery_core exds_rule8 St8 M8 0 CF8 Hnur Hch M8_res_Lb).
  - exact Hw'.
  - exact Hcv'.
  - exact Hd'.
  - exact (dc_chains_core exds_rule8 (DCFamFacts_obs exds_famfacts8) M8 Hch).
  - exact (dc_entrymax_core exds_rule8 (DCFamFacts_obs exds_famfacts8) M8 Hem exds_ready8).
  - exact (dc_straddler_core exds_rule8 (DCFamFacts_obs exds_famfacts8) Hstr).
  - exact (NurseryCross_sub M8 N4 ∅ (dcw_N_sub exds_rule8) Hnc).
Qed.

(** ** Reading the post-state at the [Leaf]

    The reading lemmas take a conclusion as hypothesis, so the core
    application ([exds_leaf_post]) and the rooted ones ([dc_post_eleven],
    [dc_allocwf]) feed the same reading. Cursors and types returned
    existentially are pinned by resolution, [TyAt] and lem:vwf-fun (1)
    functionality; which disjunct of awf:entry-written holds is decided by
    a computed fact of [S⁺] ([written_at]). *)

Lemma exds_written4_B2 : 2 ∈ written_at S4'' ρB.
Proof. rewrite written_at_spec. by_decide. Qed.

Lemma exds_vwf4_fun g : VWF DD S4'' ρB (cTree 2 1) Tree g → g = cTree 3 1.
Proof. intros Hv. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ leaf4_valid) Hv leaf4_vwf). Qed.

Lemma exds_reads4_lc3 : MemberReads DD Θh S4'' M4 lc3 {[MkAddr ρB 2]}.
Proof.
  exists (cTree 2 1), Tree, (cTree 3 1), (tleaf ρB 2 1). split_and!; [exact M4_res_lc3|tyat|exact leaf4_valid
    |reflexivity|]. simpl. set_solver.
Qed.

Lemma exds_reads4_lc2 : MemberReads DD Θh S4'' M4 lc2 {[MkAddr ρB 1]}.
Proof.
  exists (cTree 1 1), Tree, (cTree 2 1), (tleaf ρB 1 1). split_and!; [exact M4_res_lc2|tyat| |reflexivity|].
  - apply leaf_valid. tagat.
  - simpl. set_solver.
Qed.

Lemma exds_notfam_B2 : ¬ DCFam ρB pRB2.
Proof. intros [_ [k Hk]]. simpl in Hk. discriminate Hk. Qed.

Lemma exds_notfam_R0 : ¬ DCFam ρB pR0.
Proof. intros [_ [k Hk]]. simpl in Hk. discriminate Hk. Qed.

(** swf:allocation at the [Leaf]'s post-state, at three positions.
    - Inside the overridden family, [ρB.(Node,1)]: the output observation
      [Lc3^{ρB.(Node,1)}] (from [dcw_obs_in]), its resolution
      [i_{(Node,1)} = ⟨1⟩] at type [P], not pending; the disjunction holds
      by its unwritten branch ([⟨1⟩]'s root cell is not written in [S⁺];
      no traversal exists).
    - Inside the family at [ρB] itself: [Lc3^ρB], [⟨2⟩(⟨1⟩)], [Tree], not
      pending; the traversal branch (to [⟨3⟩(⟨1⟩)]).
    - Outside it, [R_o.ε]: [L_o^{R_o} ∈ N_o], [⟨0⟩(…)]; awf:above-mark:
      [0 > MaxIdx(R_o.ε, S⁺) = -1]. *)
Definition exds_LeafAllocR : Prop :=
  (ObsAt DD Θh AB0 pN (OLoc lc3N) ∧ lc3N ∉ NBz ∧
   (∃ c τ, MRes DD Θh M4 lc3N c ∧ TyAt DD Θh pN τ ∧ c = cP 1 ∧ τ = P ∧
      cur_idx c ∉ written_at S4'' pN ∧ ¬ ∃ g, VWF DD S4'' pN c τ g)) ∧
  (ObsAt DD Θh AB0 ρB (OLoc lc3) ∧ lc3 ∉ NBz ∧
   (∃ c τ, MRes DD Θh M4 lc3 c ∧ TyAt DD Θh ρB τ ∧ c = cTree 2 1 ∧ τ = Tree ∧
      VWF DD S4'' ρB c τ (cTree 3 1) ∧ cur_idx c ∈ written_at S4'' ρB)) ∧
  (Observe DD Θh AB0 Ro [] (OLoc lo0) ∧ lo0 ∈ NBz ∧
   (∃ c, MRes DD Θh M4 lo0 c ∧ c = cBox 0 0 0 0 ∧ EntryPending S4'' pR0 c) ∧ max_idx S4'' pR0 = (-1)%Z).

Lemma exds_leaf_alloc_read : AllocWF DD Θh S4'' M4 AB0 NBz → exds_LeafAllocR.
Proof.
  unfold exds_LeafAllocR.
  intros [_ Hent].
  pose proof (dcw_obs_in exds_rule4 [κN1] PathOf_Tree_N1) as HoN. change (ObsAt DD Θh AB0 pN (OLoc lc3N)) in HoN.
  pose proof (dcw_obs_in exds_rule4 [] excr_Tree_nil) as Ho0. change (ObsAt DD Θh AB0 ρB (OLoc lc3)) in Ho0.
  assert (HoR : Observe DD Θh AB0 Ro [] (OLoc lo0)) by (apply observe_spec; reflexivity).
  split_and!.
  - exact HoN.
  - unfold NBz. set_solver.
  - destruct (Hent _ _ _ HoN) as (c & τ & Hc & Hτ & Hw & _).
    pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3N) as ->.
    assert (τ = P) as -> by (eapply TyAt_functional; [exact Hτ|tyat]).
    assert (Hn : ¬ ∃ g, VWF DD S4'' pN (cP 1) P g) by (intros [g Hg]; exact (excr_unw4 (VWF_root_written _ _ _ _ _ Hg))).
    destruct (Hw ltac:(unfold NBz; set_solver)) as [Hv|Hu]; [by destruct (Hn Hv)|].
    exists (cP 1), P. split_and!; [exact Hc|exact Hτ|reflexivity|reflexivity|exact Hu|exact Hn].
  - exact Ho0.
  - unfold NBz. set_solver.
  - destruct (Hent _ _ _ Ho0) as (c & τ & Hc & Hτ & Hw & _).
    pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3) as ->.
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact Hτ|tyat]).
    destruct (Hw ltac:(unfold NBz; set_solver)) as [[g Hv]|Hu]; [|by destruct (Hu exds_written4_B2)].
    pose proof (exds_vwf4_fun g Hv) as ->.
    exists (cTree 2 1), Tree. split_and!; [exact Hc|exact Hτ|reflexivity|reflexivity|exact Hv|exact exds_written4_B2].
  - exact HoR.
  - unfold NBz. set_solver.
  - destruct (Hent _ _ _ HoR) as (c & τ & Hc & _ & _ & Hp).
    pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lo0) as ->.
    exists (cBox 0 0 0 0). split_and!; [exact Hc|reflexivity|apply Hp; unfold NBz; set_solver].
  - reflexivity.
Qed.

(** At least one instance of each of the eleven clauses at the [Leaf]'s
    post-state [Σ ∪ {Lc3^ρB}, C, A_o, N_o, U_o, M, S⁺]. *)
Definition exds_LeafR : Prop :=
  (* swf:complete: the new member [Lc3^ρB], and the retained [Lc2^ρB] *)
  VWF DD S4'' ρB (cTree 2 1) Tree (cTree 3 1) ∧ (∃ c', VWF DD S4'' ρB (cTree 1 1) Tree c') ∧
  (* swf:constraints at [Lc3^ρB ↦ after(Tree@Lc2^ρB)] *)
  CBr !! lc3 = Some (LAfter (MkLTy Tree lc2)) ∧ Realizes DD Θh S4'' M4 lc3 (LAfter (MkLTy Tree lc2)) ∧
  (* swf:allocation: see [exds_leaf_alloc_read] *)
  (∃ c τ, MRes DD Θh M4 lc3N c ∧ TyAt DD Θh pN τ ∧ c = cP 1 ∧ τ = P ∧ cur_idx c ∉ written_at S4'' pN) ∧
  (* swf:nursery at the survivors [L_o^{R_o}] ([⟨0⟩…], [R_o[0]]) and [Lc1^ρB] ([⟨0⟩(⟨1⟩)], [ρB[0]]), and at
     every member *)
  0 ∉ written_at S4'' pR0 ∧ 0 ∉ written_at S4'' ρB ∧
  (∀ x c, x ∈ NBz → MRes DD Θh M4 x c → cur_idx c ∉ written_at S4'' (loc_pos x)) ∧
  (* swf:claims-walk at the new consumable [Lc3^ρB] *)
  (∃ c, MRes DD Θh M4 lc3 c ∧ cur_idx c ∈ written_at S4'' ρB ∧ ∃ τ c', TyAt DD Θh ρB τ ∧ VWF DD S4'' ρB c τ c') ∧
  (* swf:claims-cover at the appended cell [ρB[2]]: [Lc3^ρB] at [ε], [2 ≤ 2 < 3] *)
  excd_brk S4'' M4 UBz lc3 [] ρB 2 2 3 ∧
  (* swf:claims-disjoint at [Lc3^ρB] and [Lc2^ρB] *)
  ({[MkAddr ρB 2]} ∩ {[MkAddr ρB 1]} : gset Addr) = ∅ ∧
  (* swf:chains: conjunct 1 at [L_o^ρB], [Lc1^ρB] in both directions (equal roots [0] give the field
     join, and the field join gives equal roots); conjunct 2 at [L_o^ρB]: [Lc1^ρB]'s entry is the only
     entry of [dom C] naming it; conjunct 3 at the entry [L_o^{R_o} ∈ N_o], outside the family *)
  FieldJoined CBr ρB lout lc1 ∧ cur_idx (cTree 0 0) = cur_idx (cTree 0 1) ∧
  (∀ l2 le2, CBr !! l2 = Some le2 → le_source le2 = Some lout → l2 = lc1) ∧ ¬ InSources CBr lo0 ∧
  (* swf:entry-max at [ρB], entry [Lc3^ρB] ([⟨2⟩]), the surviving [Lc1^ρB] ([⟨0⟩(⟨1⟩)]) and [L_o^ρB] *)
  cur_idx (cTree 0 1) ≤ cur_idx (cTree 2 1) ∧ cur_idx (cTree 0 0) ≤ cur_idx (cTree 2 1) ∧
  (* swf:straddler at the spanning [L_o^{R_o}] ([L_o^ρB ∈ N_o]): its own chain root *)
  Spans DD Θh NBz Lo pR0 ∧ ChainRoot CBr lo0 lo0 ∧
  (* swf:nursery-cross at [L_o^ρB], [Lc1^ρB]: strict lead [0 < 1] at [(Node,1)], [π₃ = ε] *)
  root_at (cTree 0 0) [κN1] = Some 0 ∧ root_at (cTree 0 1) [κN1] = Some 1 ∧ 0 ≤ 1.

Lemma exds_leaf_read : SWFEleven DD Θh (ΣB0 ∪ {[lc3]}) CBr AB0 NBz UBz M4 S4'' → exds_LeafR.
Proof.
  unfold exds_LeafR.
  intros (Hcomp & Hcr & Halloc & Hnur & Hwalk & Hcov & Hdis & (Hroots & Huses & Hentry) & Hem & Hstr & Hnc).
  destruct (exds_leaf_alloc_read Halloc) as ((_ & _ & HaN) & _ & _).
  assert (HoR : Observe DD Θh AB0 Ro [] (OLoc lo0)) by (apply observe_spec; reflexivity).
  assert (HoB : Observe DD Θh AB0 Ro [κB1] (OLoc lc3)) by (apply observe_spec; reflexivity).
  assert (Hspan : Spans DD Θh NBz Lo pR0).
  { exists [κB1], Box. split_and!; [done|tyat|apply PathOf_Box_B1|]. unfold NBz, Below, pos_extend. simpl. set_solver. }
  split_and!.
  - destruct (Hcomp lc3 ltac:(set_solver)) as (c & Hc & τ & c' & Hτ & Hv).
    pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3) as ->.
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact Hτ|tyat]).
    pose proof (exds_vwf4_fun c' Hv) as ->. exact Hv.
  - destruct (Hcomp lc2 ltac:(unfold ΣB0; set_solver)) as (c & Hc & τ & c' & Hτ & Hv).
    pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc2) as ->.
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact Hτ|tyat]). by exists c'.
  - reflexivity.
  - by apply Hcr.
  - destruct HaN as (c & τ & H1 & H2 & H3 & H4 & H5 & _). exists c, τ. split_and!; done.
  - destruct (Hnur lo0 ltac:(unfold NBz; set_solver)) as (c & Hc & Hu).
    by rewrite (MRes_functional _ _ _ _ M4_unique Hc M4_res_lo0) in Hu.
  - destruct (Hnur lc1 ltac:(unfold NBz; set_solver)) as (c & Hc & Hu).
    by rewrite (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc1) in Hu.
  - intros x c Hx Hc. destruct (Hnur x Hx) as (c0 & Hc0 & Hu).
    by rewrite (MRes_functional _ _ _ _ M4_unique Hc Hc0).
  - destruct (Hwalk lc3 ltac:(unfold UBz; set_solver)) as (c & Hc & Hw & τ & c' & Hτ & Hv).
    exists c. split_and!; [exact Hc|exact Hw|]. by exists τ, c'.
  - assert (Hap : AllocPos DD Θh M4 ρB) by (exists Lc3, (cTree 2 1); exact M4_res_lc3).
    destruct (Hcov ρB 2 Hap exds_written4_B2) as (lu & π' & τ & c & ce & k1 & k2 & Hb).
    assert (Hb' : excd_brk S4'' M4 UBz lu π' ρB 2 k1 k2) by (exists τ, c, ce; exact Hb).
    pose proof Hb' as Hb''. apply excd_leaf_root_only in Hb'' as (-> & -> & -> & ->). exact Hb'.
  - apply (Hdis lc3 lc2); [unfold UBz; set_solver|unfold UBz; set_solver|done|exact exds_reads4_lc3
      |exact exds_reads4_lc2].
  - apply (proj1 (Hroots lout lc1 (cTree 0 0) (cTree 0 1) ltac:(unfold NBz; set_solver) ltac:(unfold NBz; set_solver)
      eq_refl M4_res_lout M4_res_lc1)). reflexivity.
  - apply (proj2 (Hroots lout lc1 (cTree 0 0) (cTree 0 1) ltac:(unfold NBz; set_solver) ltac:(unfold NBz; set_solver)
      eq_refl M4_res_lout M4_res_lc1)).
    apply (proj1 (Hroots lout lc1 (cTree 0 0) (cTree 0 1) ltac:(unfold NBz; set_solver) ltac:(unfold NBz; set_solver)
      eq_refl M4_res_lout M4_res_lc1)). reflexivity.
  - intros l2 le2 Hl2 Hs. symmetry.
    exact (Huses lout lc1 l2 (LAdvField lout Node 1 (MkLTy P loutN)) le2 ltac:(unfold NBz; set_solver)
      ltac:(reflexivity) Hl2 eq_refl Hs).
  - apply (Hentry Ro [] lo0 HoR). unfold NBz. set_solver.
  - exact (Hem Ro [κB1] lc3 lc1 (cTree 0 1) (cTree 2 1) HoB ltac:(unfold NBz; set_solver) eq_refl M4_res_lc1
      M4_res_lc3).
  - exact (Hem Ro [κB1] lc3 lout (cTree 0 0) (cTree 2 1) HoB ltac:(unfold NBz; set_solver) eq_refl M4_res_lout
      M4_res_lc3).
  - exact Hspan.
  - exact (Hstr Ro [] lo0 lo0 HoR ltac:(unfold NBz; set_solver) eq_refl Hspan).
  - reflexivity.
  - reflexivity.
  - exact (Hnc lout lc1 (cTree 0 0) (cTree 0 1) Tree [κN1] [] 0 1 0 1 ltac:(unfold NBz; set_solver)
      ltac:(unfold NBz; set_solver) eq_refl M4_res_lout M4_res_lc1 ltac:(tyat) PathOf_Tree_N1 PathOf_Tree_N1
      eq_refl eq_refl eq_refl eq_refl ltac:(lia)).
Qed.

(** ** Reading the post-state at the [Node] *)

Lemma exds_written8_R0 : 0 ∈ written_at S8'' pR.
Proof. rewrite written_at_spec. by_decide. Qed.

Lemma exds_written8_N0 : 0 ∈ written_at S8'' pRN.
Proof. rewrite written_at_spec. by_decide. Qed.

Lemma exds_vwf8_fun g : VWF DD S8'' pR (cTree 0 0) Tree g → g = cTree 5 2.
Proof. intros Hv. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ node8_valid) Hv node8_vwf). Qed.

(** swf:allocation inside the overridden family at the [Node]: both
    observations are the override's ([dcw_obs_in]); both entries are
    complete ([N_o = ∅]) and the disjunction holds by its traversal
    branch at both. At [R.(Node,1)] the entry is the consumed payload's own
    location [L^{R.(Node,1)}], resolution [⟨0⟩] at [P], its cell written
    in [S] already. *)
Definition exds_NodeAllocR : Prop :=
  (ObsAt DD Θh (Ac Lb) pR (OLoc (lr Lb)) ∧
   ∃ c τ, MRes DD Θh M8 (lr Lb) c ∧ TyAt DD Θh pR τ ∧ c = cTree 0 0 ∧ τ = Tree ∧ VWF DD S8'' pR c τ (cTree 5 2) ∧
     cur_idx c ∈ written_at S8'' pR) ∧
  (ObsAt DD Θh (Ac Lb) pRN (OLoc lf) ∧
   ∃ c τ, MRes DD Θh M8 lf c ∧ TyAt DD Θh pRN τ ∧ c = cP 0 ∧ τ = P ∧ (∃ g, VWF DD S8'' pRN c τ g) ∧
     cur_idx c ∈ written_at S8'' pRN).

Lemma exds_node_alloc_read : AllocWF DD Θh S8'' M8 (Ac Lb) ∅ → exds_NodeAllocR.
Proof.
  unfold exds_NodeAllocR.
  intros [_ Hent].
  pose proof (dcw_obs_in exds_rule8 [] excr_Tree_nil) as Ho0. change (ObsAt DD Θh (Ac Lb) pR (OLoc (lr Lb))) in Ho0.
  pose proof (dcw_obs_in exds_rule8 [κN1] PathOf_Tree_N1) as HoN. change (ObsAt DD Θh (Ac Lb) pRN (OLoc lf)) in HoN.
  split; split; [exact Ho0| |exact HoN|].
  - destruct (Hent _ _ _ Ho0) as (c & τ & Hc & Hτ & Hw & _).
    pose proof (MRes_functional _ _ _ _ M8_unique Hc M8_res_Lb) as ->.
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact Hτ|tyat]).
    destruct (Hw ltac:(set_solver)) as [[g Hv]|Hu]; [|by destruct (Hu exds_written8_R0)].
    pose proof (exds_vwf8_fun g Hv) as ->.
    exists (cTree 0 0), Tree. split_and!; [exact Hc|exact Hτ|reflexivity|reflexivity|exact Hv|exact exds_written8_R0].
  - destruct (Hent _ _ _ HoN) as (c & τ & Hc & Hτ & Hw & _).
    pose proof (MRes_functional _ _ _ _ M8_unique Hc M8_res_lf) as ->.
    assert (τ = P) as -> by (eapply TyAt_functional; [exact Hτ|tyat]).
    destruct (Hw ltac:(set_solver)) as [Hv|Hu]; [|by destruct (Hu exds_written8_N0)].
    exists (cP 0), P. split_and!; [exact Hc|exact Hτ|reflexivity|reflexivity|exact Hv|exact exds_written8_N0].
Qed.

(** The eleven clauses at the [Node]'s post-state: the non-vacuous
    instances. [N_o = ∅] makes swf:nursery, swf:chains (all three
    conjuncts), swf:entry-max, swf:straddler and swf:nursery-cross
    vacuous; [U_o = {L^R}] makes swf:claims-disjoint vacuous. *)
Definition exds_NodeR : Prop :=
  (* swf:complete: the new member [L^R], and the retained payload [L^{R.(Node,1)}] *)
  VWF DD S8'' pR (cTree 0 0) Tree (cTree 5 2) ∧ (∃ c', VWF DD S8'' pRN (cP 0) P c') ∧
  (* swf:constraints at [L3^R ↦ after(Tree@L2^R)], transported to [S⁺] *)
  Ch3 !! lr L3 = Some (LAfter (MkLTy Tree (lr L2))) ∧ Realizes DD Θh S8'' M8 (lr L3) (LAfter (MkLTy Tree (lr L2))) ∧
  (* swf:allocation: see [exds_node_alloc_read] *)
  (∃ c, MRes DD Θh M8 lf c ∧ c = cP 0 ∧ ∃ g, VWF DD S8'' pRN c P g) ∧
  (* swf:claims-walk at [L^R] *)
  (∃ c, MRes DD Θh M8 (lr Lb) c ∧ cur_idx c ∈ written_at S8'' pR) ∧
  (* swf:claims-cover at the nested [Node]'s payload [R.(Node,1)[1]]: [L^R] at [(Node,1)], [0 ≤ 1 < 2] *)
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [κN1] pRN 1 0 2 ∧
  (* the vacuous clauses at [N_o = ∅] *)
  Nursery DD Θh S8'' M8 ∅ ∧ Chains DD Θh Ch3 (Ac Lb) M8 ∅ ∧ EntryMax DD Θh (Ac Lb) M8 ∅ ∧
  Straddler DD Θh Ch3 (Ac Lb) ∅ ∧ NurseryCross DD Θh M8 ∅ ∧ ClaimsDisjoint DD Θh S8'' M8 {[lr Lb]}.

Lemma exds_node_read : SWFEleven DD Θh (U6 ∪ {[lr Lb]}) Ch3 (Ac Lb) ∅ {[lr Lb]} M8 S8'' → exds_NodeR.
Proof.
  unfold exds_NodeR.
  intros (Hcomp & Hcr & Halloc & Hnur & Hwalk & Hcov & Hdis & Hch & Hem & Hstr & Hnc).
  destruct (exds_node_alloc_read Halloc) as (_ & _ & c & τ & Hc & _ & -> & -> & Hv & _).
  split_and!; [| | |by apply Hcr| | | |exact Hnur|exact Hch|exact Hem|exact Hstr|exact Hnc|exact Hdis].
  - destruct (Hcomp (lr Lb) ltac:(set_solver)) as (c0 & Hc0 & τ0 & c' & Hτ & Hv').
    pose proof (MRes_functional _ _ _ _ M8_unique Hc0 M8_res_Lb) as ->.
    assert (τ0 = Tree) as -> by (eapply TyAt_functional; [exact Hτ|tyat]).
    pose proof (exds_vwf8_fun c' Hv') as ->. exact Hv'.
  - destruct (Hcomp lf ltac:(unfold U6; set_solver)) as (c0 & Hc0 & τ0 & c' & Hτ & Hv').
    pose proof (MRes_functional _ _ _ _ M8_unique Hc0 M8_res_lf) as ->.
    assert (τ0 = P) as -> by (eapply TyAt_functional; [exact Hτ|tyat]). by exists c'.
  - reflexivity.
  - exists (cP 0). split_and!; [exact Hc|reflexivity|exact Hv].
  - destruct (Hwalk (lr Lb) ltac:(set_solver)) as (c0 & Hc0 & Hw & _). by exists c0.
  - assert (Hap : AllocPos DD Θh M8 pRN) by (exists Lb, (cP 0); exact M8_res_lf).
    assert (Hw1 : 1 ∈ written_at S8'' pRN) by (rewrite written_at_spec; by_decide).
    destruct (Hcov pRN 1 Hap Hw1) as (lu & π' & τ0 & c0 & ce & k1 & k2 & Hb).
    assert (Hb' : excd_brk S8'' M8 {[lr Lb]} lu π' pRN 1 k1 k2) by (exists τ0, c0, ce; exact Hb).
    pose proof Hb' as Hb''. apply excd_node_L2pay_only in Hb'' as (-> & -> & -> & ->). exact Hb'.
Qed.

(** ** 1. A descendant override that changes observations

    At the mixed [Node] ([t8]'s root, [ρ = R.ε], [τ = Tree]): the input
    [A = Ac L3] observes the last self-recursive chain atom [L3] at
    [R.ε] and [R.(Node,1)]; the output [A_o = Ac Lb], by [dcw_A] /
    [dcw_obs_in], observes the destination's atom there:
    [L^R ≠ L3^R] and [L^{R.(Node,1)} ≠ L3^{R.(Node,1)}] (complete
    application of [dcw_A], [dcw_obs_in], [dcw_fam_obs]; the input
    observations are computed). At the [MkBox] ([tK]'s root, [R_o.ε]): the
    input [ABp2] observes [L2x^{R_o}] (the field chain's last atom), the
    output [L_o^{R_o}]. *)
Example exds_node_override :
  Observe DD Θh (Ac L3) Rb [] (OLoc (lr L3)) ∧ Observe DD Θh (Ac L3) Rb [κN1] (OLoc L3N) ∧
  ObsAt DD Θh (Ac Lb) pR (OLoc (lr Lb)) ∧ ObsAt DD Θh (Ac Lb) pRN (OLoc lf) ∧
  lr L3 ≠ lr Lb ∧ L3N ≠ lf ∧
  (∃ F F', Ac L3 !! Rb = Some (Started F) ∧ Ac Lb !! Rb = Some (Started F') ∧
     F [] = Some L3 ∧ F [κN1] = Some L3 ∧ F' [] = Some Lb ∧ F' [κN1] = Some Lb) ∧
  (* the observed position is a typed descendant: [(Node,1)] a path of [Tree], its type [P] *)
  (∃ π', MkPos Rb [κN1] = pos_extend pR π' ∧ PathOf DD Tree π' ∧ ∀ τ', TyAt DD Θh pRN τ' → TypeAt DD Tree π' τ') ∧
  (* MkBox *)
  Observe DD Θh ABp2 Ro [] (OLoc l2x) ∧ ObsAt DD Θh ABc pR0 (OLoc lo0) ∧ l2x ≠ lo0.
Proof.
  destruct (dcw_A exds_rule8) as (τR & F & F' & HΘ & _ & HF & HF' & _ & Hin & _ & _ & _).
  change (pos_region (loc_pos (lr Lb))) with Rb in *. change (pos_path (loc_pos (lr Lb))) with (@nil Key) in *.
  change (loc_atom (lr Lb)) with Lb in *.
  rewrite (eq_refl : Θh !! Rb = Some Tree) in HΘ. injection HΘ as <-.
  rewrite lookup_singleton in HF. injection HF as <-.
  assert (Hd0 : Desc DD Tree [] []).
  { exists Tree, []. split_and!; [apply type_at_exact_spec; reflexivity|constructor|reflexivity]. }
  assert (Hd1 : Desc DD Tree [] [κN1]).
  { exists Tree, [κN1]. split_and!; [apply type_at_exact_spec; reflexivity|exact PathOf_Tree_N1|reflexivity]. }
  split_and!.
  - apply observe_spec. reflexivity.
  - apply observe_spec. reflexivity.
  - exact (dcw_obs_in exds_rule8 [] excr_Tree_nil).
  - exact (dcw_obs_in exds_rule8 [κN1] PathOf_Tree_N1).
  - done.
  - done.
  - exists (fam_const DD Tree L3), F'. split_and!; [apply lookup_singleton|exact HF'| | |exact (Hin [] Hd0)
      |exact (Hin [κN1] Hd1)]; unfold fam_const; rewrite decide_True; [done|constructor|done|exact PathOf_Tree_N1].
  - exact (dcw_fam_obs exds_rule8 (Ac Lb) Rb [κN1] _ (DCFam_extend pR [κN1])
      (dcw_obs_in exds_rule8 [κN1] PathOf_Tree_N1)).
  - apply observe_spec. reflexivity.
  - exact (dcw_obs_in exds_rule5 [] ltac:(constructor)).
  - done.
Qed.

(** ** 2. Same-region observations outside the family

    At the [Leaf] ([tBleaf], [ρB = R_o.(MkBox,1)]): [R_o.ε] and
    [R_o.(MkBox,2)] lie in the destination's region, outside its
    positional family; [dcw_observe_out] equates the computed optional
    observations there ([L_o^{R_o}], [L_o^{R_o.(MkBox,2)}]). At this
    derivation the rule's output [A_o] is [A] itself ([AB0]; the
    destination's family already carries [Lc3]), so the equation is also
    literal. [R_o.(MkBox,1).(MkBox,2)] is in the positional family but
    [(MkBox,2)] is not a path of [Tree]: neither environment observes
    anything there ([dcw_fam_untyped]). (Complete applications.) *)
Example exds_leaf_outside :
  ¬ DCFam ρB pR0 ∧ ¬ DCFam ρB pRB2 ∧
  observe DD Θh AB0 Ro [] = observe DD Θh AB0 Ro [] ∧ observe DD Θh AB0 Ro [] = Some (OLoc lo0) ∧
  observe DD Θh AB0 Ro [κB2] = Some (OLoc lpB) ∧
  DCFam ρB (MkPos Ro [κB1; κB2]) ∧ ¬ PathOf DD Tree [κB2] ∧
  (∀ o, ¬ Observe DD Θh AB0 Ro [κB1; κB2] o).
Proof.
  split_and!; [exact exds_notfam_R0|exact exds_notfam_B2|exact (dcw_observe_out exds_rule4 Ro [] exds_notfam_R0)
    |reflexivity|reflexivity|exact (DCFam_extend ρB [κB2])| |].
  - intros [Hq|Hq]%paths_Tree; discriminate Hq.
  - intros o. assert (Hn : ¬ PathOf DD Tree [κB2]) by (intros [Hq|Hq]%paths_Tree; discriminate Hq).
    exact (proj1 (dcw_fam_untyped exds_rule4 [κB2] o Hn)).
Qed.

(** A store-free rule instance at the same position where the override
    does change the region's family ("component": a hand-built
    [Rule_Data] at which the [DCWhere] lemmas, whose only hypothesis is the
    rule instance, are applied; it is not a node of a derivation and no
    store is attached). Input [A_X]: [Lc3] at [ρB] only, [L_o] elsewhere in
    [R_o] (in particular at [ρB.(Node,1)]); [N = {Lc3^ρB}], [U = ∅]; the
    nullary [Leaf Lc3^ρB] outputs [AB0] ([Lc3] on [Desc(R_o, (MkBox,1))]),
    [N' = ∅], [U' = {Lc3^ρB}]. *)
Definition exds_fX : Family := fam_point (fam_const DD Box Lo) [κB1] Lc3.
Definition exds_AX : AEnv := {[Ro := Started exds_fX]}.

Lemma exds_FamEq_X : FamEq (fam_desc DD Box [κB1] Lc3 exds_fX) fB.
Proof.
  intros π. unfold fam_desc. case_decide as Hd.
  - unfold fB, fam_point. apply desc_B1 in Hd as [->| ->]; reflexivity.
  - unfold exds_fX, fB, fam_point.
    repeat case_decide; subst; try done; exfalso; apply Hd, desc_B1; tauto.
Qed.

Lemma exds_ruleX :
  Rule_Data DD [] [] []
    (MkEJ Θh (MkTyCtx ∅ ∅ ∅) (MkAlCtx exds_AX {[lc3]} ∅) (EData Leaf lc3 []) (MkLTy Tree lc3)
      (MkAlCtx AB0 ∅ {[lc3]})).
Proof.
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
  - set_solver.
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. exfalso. apply elem_of_singleton in Hin. unfold pos_extend in Hin. simpl in Hin.
    injection Hin as _ Hπ. apply Hne. destruct π'; [done|discriminate].
  - intros H. lia.
  - intros _. exists Lc3. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply exds_FamEq_X].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). apply elem_of_singleton in Hx. done.
  - intros x. split.
    + intros ->%elem_of_singleton. by right.
    + intros [(Hx & _)| ->]; set_solver.
Qed.

(** At the rule instance (component): the override changes the
    observation at the typed descendant [ρB.(Node,1)] from [L_o^{ρB.(Node,1)}]
    to [Lc3^{ρB.(Node,1)}] ([dcw_obs_in]) and keeps [Lc3^ρB] at [ρB]; at
    [R_o.ε] and [R_o.(MkBox,2)], same region, outside the family, the two
    environments (now different) observe alike ([dcw_observe_out]); at
    [ρB.(MkBox,2)], untyped, neither observes ([dcw_fam_untyped]);
    [dcw_A] names the families. *)
Example exds_ruleX_where :
  Observe DD Θh exds_AX Ro [κB1; κN1] (OLoc loutN) ∧ ObsAt DD Θh AB0 pN (OLoc lc3N) ∧ loutN ≠ lc3N ∧
  Observe DD Θh exds_AX Ro [κB1] (OLoc lc3) ∧ ObsAt DD Θh AB0 ρB (OLoc lc3) ∧
  observe DD Θh AB0 Ro [] = observe DD Θh exds_AX Ro [] ∧ observe DD Θh exds_AX Ro [] = Some (OLoc lo0) ∧
  observe DD Θh AB0 Ro [κB2] = observe DD Θh exds_AX Ro [κB2] ∧ observe DD Θh exds_AX Ro [κB2] = Some (OLoc lpB) ∧
  (∀ o, ¬ Observe DD Θh AB0 Ro [κB1; κB2] o ∧ ¬ Observe DD Θh exds_AX Ro [κB1; κB2] o) ∧
  (∃ F F', exds_AX !! Ro = Some (Started F) ∧ AB0 !! Ro = Some (Started F') ∧ F [κB1; κN1] = Some Lo ∧
     F' [κB1; κN1] = Some Lc3 ∧ F' [] = F []).
Proof.
  assert (Hn : ¬ PathOf DD Tree [κB2]) by (intros [Hq|Hq]%paths_Tree; discriminate Hq).
  destruct (dcw_A exds_ruleX) as (τR & F & F' & HΘ & _ & HF & HF' & _ & Hin & Hout & _ & _).
  change (pos_region (loc_pos lc3)) with Ro in *. change (pos_path (loc_pos lc3)) with [κB1] in *.
  change (loc_atom lc3) with Lc3 in *.
  rewrite (eq_refl : Θh !! Ro = Some Box) in HΘ. injection HΘ as <-.
  split_and!.
  - apply observe_spec. reflexivity.
  - exact (dcw_obs_in exds_ruleX [κN1] PathOf_Tree_N1).
  - done.
  - apply observe_spec. reflexivity.
  - exact (dcw_obs_in exds_ruleX [] excr_Tree_nil).
  - exact (dcw_observe_out exds_ruleX Ro [] exds_notfam_R0).
  - reflexivity.
  - exact (dcw_observe_out exds_ruleX Ro [κB2] exds_notfam_B2).
  - reflexivity.
  - intros o. exact (dcw_fam_untyped exds_ruleX [κB2] o Hn).
  - exists F, F'. split_and!; [exact HF|exact HF'| | |].
    + unfold exds_AX in HF; rewrite lookup_singleton in HF. injection HF as <-. reflexivity.
    + apply Hin. apply desc_B1. by right.
    + rewrite (Hout []); [done|]. intros Hd%desc_B1. by destruct Hd.
Qed.

(** ** 3. Surviving pending locations at the [Leaf]

    [dc_nursery_core] (complete core application, premises from
    [storewf4] and [M4]): [N_o = {L_o^{R_o}, L_o^ρB, Lc1^ρB}] is nonempty;
    each survivor resolves and its root cell is unwritten in [S⁺]
    ([R_o[0]], [ρB[0]], [ρB[0]]), while the destination [Lc3^ρB] left [N]
    and its cell [ρB[2]] is the one appended. [L_o^{R_o}] stands outside
    the family ([dcw_N_out]); the two survivors at [ρB] stand in it. *)
Example exds_leaf_survivors :
  lc3 ∈ NB0 ∧ lc3 ∉ NBz ∧ 2 ∈ written_at S4'' ρB ∧
  Nursery DD Θh S4'' M4 NBz ∧
  (∃ c, MRes DD Θh M4 lo0 c ∧ c = cBox 0 0 0 0 ∧ cur_idx c ∉ written_at S4'' pR0) ∧
  (∃ c, MRes DD Θh M4 lout c ∧ c = cTree 0 0 ∧ cur_idx c ∉ written_at S4'' ρB) ∧
  (∃ c, MRes DD Θh M4 lc1 c ∧ c = cTree 0 1 ∧ cur_idx c ∉ written_at S4'' ρB) ∧
  (lo0 ∈ NBz ↔ lo0 ∈ NB0) ∧ (∀ x, x ∈ NBz → x ∈ NB0) ∧ DCFam ρB (loc_pos lout) ∧ DCFam ρB (loc_pos lc1).
Proof.
  pose proof storewf4 as (_ & _ & _ & Hnur & _ & _ & _ & Hch & _).
  pose proof (dc_nursery_core exds_rule4 St4 M4 2 CF4 Hnur Hch M4_res_lc3) as Hn.
  split_and!; [unfold NB0; set_solver|unfold NBz; set_solver|exact exds_written4_B2|exact Hn| | | | | |
    exact (DCFam_self ρB)|exact (DCFam_self ρB)].
  - destruct (Hn lo0 ltac:(unfold NBz; set_solver)) as (c & Hc & Hu).
    pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lo0) as ->. by exists (cBox 0 0 0 0).
  - destruct (Hn lout ltac:(unfold NBz; set_solver)) as (c & Hc & Hu).
    pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lout) as ->. by exists (cTree 0 0).
  - destruct (Hn lc1 ltac:(unfold NBz; set_solver)) as (c & Hc & Hu).
    pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc1) as ->. by exists (cTree 0 1).
  - exact (dcw_N_out exds_rule4 lo0 exds_notfam_R0).
  - exact (dcw_N_sub exds_rule4).
Qed.

(** ** 4. Retained consumables and consumed children

    At the [Leaf]: the retained [L_o^{ρB.(Node,1)}] and [Lc2^ρB] stand in
    the positional family (so [dcw_U_out] says nothing about them); the
    rule's own [U' = (U − K_J) ∪ {l}] ([dc_U'], component) keeps them
    since [K_J = ∅]; [dcw_U_cases] reads [U' ⊆ U ∪ {l}] at them and at the
    new [Lc3^ρB]; [L_o^{R_o.(MkBox,2)}] (outside) by [dcw_U_out]. At the
    [Node] and the [MkBox]: every consumed child ([K_J]) is absent from
    [U'] by [dc_U'] (component), and [U' ⊆ U ∪ {l}] by [dcw_U_cases]. *)
Example exds_leaf_retained :
  DCFam ρB (loc_pos loutN) ∧ DCFam ρB (loc_pos lc2) ∧ loutN ∈ UB0 ∧ lc2 ∈ UB0 ∧
  loutN ∈ UBz ∧ lc2 ∈ UBz ∧
  (loutN = lc3 ∨ loutN ∈ UB0) ∧ (lc2 = lc3 ∨ lc2 ∈ UB0) ∧ (lc3 = lc3 ∨ lc3 ∈ UB0) ∧ lc3 ∉ UB0 ∧
  (lpB ∈ UBz ↔ lpB ∈ UB0) ∧ lpB ∈ UB0.
Proof.
  assert (HU : ∀ x, x ∈ UB0 → ¬ dc_consumed Leaf lc3 0 [] x → x ∈ UBz).
  { intros x Hx Hn. apply (proj2 (dc_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exds_rule4 x)). left. by split. }
  assert (H1 : loutN ∈ UBz) by (apply HU; [unfold UB0; set_solver|apply excd_leaf_notKJ]).
  assert (H2 : lc2 ∈ UBz) by (apply HU; [unfold UB0; set_solver|apply excd_leaf_notKJ]).
  split_and!; [exact (DCFam_extend ρB [κN1])|exact (DCFam_self ρB)|unfold UB0; set_solver|unfold UB0; set_solver
    |exact H1|exact H2|exact (dcw_U_cases exds_rule4 _ H1)|exact (dcw_U_cases exds_rule4 _ H2)
    |exact (dcw_U_cases exds_rule4 lc3 ltac:(unfold UBz; set_solver))|unfold UB0; set_solver
    |exact (dcw_U_out exds_rule4 lpB exds_notfam_B2)|].
  apply (dcw_U_out exds_rule4 lpB exds_notfam_B2). unfold UBz. set_solver.
Qed.

Example exds_consumed_absent :
  (* Node: the factored payload and both self-recursive children are consumed and gone *)
  lf ∈ U6 ∧ lr L2 ∈ U6 ∧ lr L3 ∈ U6 ∧
  lf ∉ ({[lr Lb]} : LocSet) ∧ lr L2 ∉ ({[lr Lb]} : LocSet) ∧ lr L3 ∉ ({[lr Lb]} : LocSet) ∧
  (∀ x, x ∈ ({[lr Lb]} : LocSet) → x = lr Lb ∨ x ∈ U6) ∧
  (* MkBox: both factored fields consumed *)
  lout ∈ UBm ∧ lpB ∈ UBm ∧ lout ∉ ({[lo0]} : LocSet) ∧ lpB ∉ ({[lo0]} : LocSet).
Proof.
  assert (H8 : ∀ x, dc_consumed Node (lr Lb) 1 [L2; L3] x → x ≠ lr Lb → x ∉ ({[lr Lb]} : LocSet)).
  { intros x Hk Hne Hx. apply (proj1 (dc_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exds_rule8 x)) in Hx as [[_ Hn]| ->];
      [exact (Hn Hk)|done]. }
  assert (H5 : ∀ x, dc_consumed MkBox lo0 2 [] x → x ≠ lo0 → x ∉ ({[lo0]} : LocSet)).
  { intros x Hk Hne Hx. apply (proj1 (dc_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exds_rule5 x)) in Hx as [[_ Hn]| ->];
      [exact (Hn Hk)|done]. }
  split_and!; [unfold U6; set_solver|unfold U6; set_solver|unfold U6; set_solver
    |exact (H8 _ excd_KJ8_lf ltac:(done))|exact (H8 _ excd_KJ8_L2 ltac:(done))|exact (H8 _ excd_KJ8_L3 ltac:(done))
    |exact (dcw_U_cases exds_rule8)|unfold UBm; set_solver|unfold UBm; set_solver
    |exact (H5 _ excd_KJ5_lout ltac:(done))|exact (H5 _ excd_KJ5_lpB ltac:(done))].
Qed.

(** ** 5. The mixed [Node] ([m = 1], [p = 2]): the cores, every premise discharged

    [DCFamFacts] from [constructor_restores_core] at [t8]'s root, [DCReady] from
    [lem_ready_nursery_root] at [t8] (vacuous: [N_o = ∅]), the input clauses
    from [storewf8]; [exds_node_post] is [dc_allocwf_core] and the seven cores
    with lem:cover-datacon's consumable clauses. Read: [exds_NodeAllocR] (both
    entries in the overridden family by their traversal branch) and
    [exds_NodeR]. (Complete core application.) *)
Example exds_node_cores :
  DCFamFacts DD Θh S8'' M8 (lr Lb) Tree (Ac Lb) ∅ ∧ DCReady DD Θh M8 ∅ (lr Lb) ∧
  SWFEleven DD Θh (U6 ∪ {[lr Lb]}) Ch3 (Ac Lb) ∅ {[lr Lb]} M8 S8'' ∧ exds_NodeAllocR ∧ exds_NodeR.
Proof.
  pose proof exds_node_post as H. pose proof H as (_ & _ & Ha & _).
  split_and!; [exact exds_famfacts8|exact exds_ready8|exact H|exact (exds_node_alloc_read Ha)|exact (exds_node_read H)].
Qed.

(** ** 6–7. The nullary [Leaf] at the nonempty prefix [ρB = R_o.(MkBox,1)]: the cores

    [DCFamFacts] from [lem_constructor_restores] at [tBz]'s [[0]],
    [DCReady] from [lem_ready_nursery_root] at [tBleaf]; its bound at
    the surviving [Lc1^ρB] read concretely ([0 ≤ 2]); [DCFamFacts] read at
    [(Node,1)]: [⟨1⟩], the unwritten branch, nothing of [N_o] there.
    (Complete core application.) *)
Example exds_leaf_cores :
  pos_path ρB = [κB1] ∧ pos_path ρB ≠ [] ∧
  DCFamFacts DD Θh S4'' M4 lc3 Tree AB0 NBz ∧ DCReady DD Θh M4 NBz lc3 ∧
  cur_idx (cTree 0 1) ≤ cur_idx (cTree 2 1) ∧
  (∃ iπ τ', MRes DD Θh M4 lc3N iπ ∧ iπ = cP 1 ∧ τ' = P ∧ EntryWritten DD S4'' pN iπ τ' ∧
     ∀ x, x ∈ NBz → loc_pos x ≠ pN) ∧
  SWFEleven DD Θh (ΣB0 ∪ {[lc3]}) CBr AB0 NBz UBz M4 S4'' ∧ exds_LeafAllocR ∧ exds_LeafR.
Proof.
  pose proof exds_leaf_post as H. pose proof H as (_ & _ & Ha & _).
  split_and!; [reflexivity|done|exact exds_famfacts4|exact exds_ready4| | |exact H|exact (exds_leaf_alloc_read Ha)
    |exact (exds_leaf_read H)].
  - exact (exds_ready4 lc1 (cTree 2 1) (cTree 0 1) ltac:(unfold NBz; set_solver) eq_refl M4_res_lc3 M4_res_lc1).
  - destruct (exds_famfacts4 [κN1] PathOf_Tree_N1) as (iπ & τ' & Hτ & _ & _ & Hres & Hw & H3).
    pose proof (MRes_functional _ _ _ _ M4_unique Hres M4_res_lc3N) as ->.
    pose proof (TypeAt_functional _ _ _ _ Hτ excr_ty_N1) as ->.
    exists (cP 1), P. split_and!; [exact Hres|reflexivity|reflexivity|exact Hw|exact (H3 ltac:(done))].
Qed.

(** ** 8. The rooted applications

    [Q = {R_x} ≠ ∅] under [E = let z = □ in eBw] ([exdr_hyps]) and
    the actual D-DataConstructor step ([exdr_step]): [dc_post_eleven] and
    [dc_allocwf] (complete theorem applications). Read from the conclusion:
    the step's [i = 2], [CF4], [S' = St4 · (ρB[2], Leaf)], [f = ⟨3⟩(⟨1⟩)];
    the where-clause agreement at [L_o^{R_o.(MkBox,2)}] (in [U] and [U_o],
    not in [N], [N_o]), at [L_o^{R_o}] (in [N], [N_o]) and the observation at
    [R_o.ε]; [A_o(R_x)] undefined; [DCFamFacts]; the eleven clauses through
    [exds_LeafR], swf:allocation through [exds_LeafAllocR]. *)
Example exds_rooted_Q :
  exdr_Q ≠ ∅ ∧ exdr_E ≠ CHole ∧
  S4'' = snoc St4 (MkAddr ρB 2) Leaf ∧ VWF DD S4'' ρB (CMk 2 CF4) Tree (cTree 3 1) ∧
  (lpB ∈ NBz ↔ lpB ∈ NB0) ∧ (lpB ∈ UBz ↔ lpB ∈ UB0) ∧ lpB ∈ UBz ∧ lpB ∈ UB0 ∧
  (lo0 ∈ NBz ↔ lo0 ∈ NB0) ∧ lo0 ∈ NBz ∧ lo0 ∈ NB0 ∧
  (Observe DD Θh AB0 Ro [] (OLoc lo0) ↔ Observe DD Θh AB0 Ro [] (OLoc lo0)) ∧
  AB0 !! Rx = None ∧
  DCFamFacts DD Θh S4'' M4 lc3 Tree AB0 NBz ∧ exds_LeafR ∧ exds_LeafAllocR ∧
  (* dc_allocwf at the same contract and step *)
  exds_LeafAllocR.
Proof.
  destruct (dc_post_eleven exdr_hyps Θh S4'' M4 (EVal (VLoc lc3)) exdr_step)
    as (i & CF & f & _ & Hu & _ & _ & _ & HS & Hf & _ & Hout & Hobs & HQ & HF & H11).
  pose proof (Hu _ M4_res_lc3) as Hi. change (cTree 2 1) with (CMk 2 CF4) in Hi. injection Hi as <- <-.
  pose proof (exds_vwf4_fun f Hf) as ->.
  destruct (Hout lpB exds_notfam_B2) as [HN HU]. destruct (Hout lo0 exds_notfam_R0) as [HN0 _].
  destruct (dc_allocwf exdr_hyps Θh S4'' M4 (EVal (VLoc lc3)) exdr_step) as (i' & CF' & _ & _ & _ & _ & Ha).
  split_and!; [exact exdr_Q_nonempty|discriminate|exact HS|exact Hf|exact HN|exact HU|unfold UBz; set_solver
    |apply HU; unfold UBz; set_solver|exact HN0|unfold NBz; set_solver|apply HN0; unfold NBz; set_solver
    |exact (Hobs Ro [] (OLoc lo0) exds_notfam_R0)|exact (HQ Rx exdr_Rx_Q)|exact HF|exact (exds_leaf_read H11)
    |exact (exds_leaf_alloc_read (proj1 (proj2 (proj2 H11))))|exact (exds_leaf_alloc_read Ha)].
Qed.

(** [Q = ∅]: the contract built directly ([exdr_hyps0]) and the one
    [cfg_dc_hyps] returns at the configuration [exdr_cfg] (complete
    applications of [dc_post_eleven] and [dc_allocwf]); the same reading. *)
Example exds_rooted_empty :
  (exds_LeafR ∧ exds_LeafAllocR ∧ exds_LeafAllocR) ∧ (exds_LeafR ∧ exds_LeafAllocR).
Proof.
  split.
  - destruct (dc_post_eleven exdr_hyps0 Θh S4'' M4 (EVal (VLoc lc3)) exdr_step)
      as (i & CF & f & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H11).
    destruct (dc_allocwf exdr_hyps0 Θh S4'' M4 (EVal (VLoc lc3)) exdr_step) as (i' & CF' & _ & _ & _ & _ & Ha).
    split_and!; [exact (exds_leaf_read H11)|exact (exds_leaf_alloc_read (proj1 (proj2 (proj2 H11))))
      |exact (exds_leaf_alloc_read Ha)].
  - destruct (cfg_dc_hyps DD [] exdr_bO Θh St4 M4 exdr_E Leaf lc3 [] Box tBz GB0 ΩB0 lo0 ΩBe exdr_cfg)
      as (Dstep & Ω0 & τ & Ωc & Hsub & HΩ & H).
    assert (Hs0 : subtree_at tBz (ctx_addr exdr_E) = Some tBleaf) by reflexivity.
    rewrite Hs0 in Hsub. injection Hsub as <-.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    change (JExp (MkEJ Θh GB0 ΩB0 exdr_eL exdr_tL ΩBz) = JExp (MkEJ Θh GB0 Ω0 exdr_eL τ Ωc)) in Hc.
    injection Hc; intros; subst.
    destruct (dc_post_eleven H Θh S4'' M4 (EVal (VLoc lc3)) exdr_step)
      as (i & CF & f & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H11).
    split; [exact (exds_leaf_read H11)|exact (exds_leaf_alloc_read (proj1 (proj2 (proj2 H11))))].
Qed.

(** ** 9. The [MkBox] ([m = 2], [p = 0], two consumed factored fields): the cores

    [DCFamFacts] from [constructor_restores_core] at [tK]'s root,
    [DCReady] from [lem_ready_nursery_root] at [tK] ([N_o = ∅]: vacuous),
    input clauses from [storewf5] (complete core application). Read:
    swf:allocation at the composite descendant [R_o.(MkBox,1).(Node,1)]
    ([Desc(Box, ε)] is all of [R_o]): the output entry
    [L_o^{R_o.(MkBox,1).(Node,1)}] ([dcw_obs_in]), [⟨0⟩] at [P], unwritten
    in [S⁺] (unwritten branch); at [R_o.(MkBox,1)] the consumed field's own
    location [L_o^ρB], [⟨0⟩(⟨0⟩)] at [Tree], its [Leaf] written in [S]
    (traversal branch). *)
Lemma exds_famfacts5 : DCFamFacts DD Θh S5'' M5 lo0 Box ABc ∅.
Proof.
  excr_on5 (@constructor_restores_core DD []) H.
  destruct (H 0 CF5 M5_res_lo0) as (f & _ & _ & Hall).
  exact (DCRestores_famfacts DD Θh St5 M5 lo0 MkBox Box 0 CF5 f ABc ∅ {[lo0]} Hall).
Qed.

Lemma exds_ready5 : DCReady DD Θh M5 ∅ lo0.
Proof.
  intros x c cx Hx Hpos Hl Hxc.
  destruct storewf5 as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & Hem & _).
  exact (lem_ready_nursery_root (FD := []) tK Θh GK ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB] tBx ΩBe St5 M5
    x valid_tK eq_refl DD_wf M5_wf wlog5 Hcr Hnur Hwalk Hem Hpos Hx c cx Hl Hxc).
Qed.

Lemma exds_wo5 : WriteOnce S5''.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma exds_ext5 : Extends St5 S5''.
Proof. apply Extends_snoc. by_decide. Qed.

Theorem exds_box_post : SWFEleven DD Θh (ΣK ∪ {[lo0]}) CBk ABc ∅ {[lo0]} M5 S5''.
Proof.
  pose proof storewf5 as (Hcomp & Hcr & Halloc & Hnur & Hwalk & Hcov & Hdis & Hch & Hem & _ & _ & Hstr & _ & Hnc).
  destruct (lem_cover_datacon_core (DD := DD) (FD := []) [Tree; P] [L1x; L2x] [] Θh ∅ ΣK CBk ABp2 NBf2 UBm MkBox
    lo0 [VLoc lout; VLoc lpB] tBx ABc ∅ {[lo0]} _ valid_tK St5 M5 M5_wf DD_wf wlog5 Hcr Hnur Hwalk 0 CF5 M5_res_lo0
    Hcov Hdis) as (_ & Hw' & Hcv' & _ & Hd').
  split_and!.
  - exact (dc_complete_core St5 S5'' M5 ΣK lo0 (cBox 0 0 0 0) Box (cBox 1 1 0 1) Hcomp exds_ext5 exds_wo5 M5_res_lo0
      ltac:(tyat) box5_vwf).
  - exact (CReal_extend St5 S5'' CBk M5 exds_ext5 exds_wo5 Hcr).
  - exact (dc_allocwf_core exds_rule5 St5 M5 0 Halloc exds_wo5 exds_famfacts5).
  - exact (dc_nursery_core exds_rule5 St5 M5 0 CF5 Hnur Hch M5_res_lo0).
  - exact Hw'.
  - exact Hcv'.
  - exact Hd'.
  - exact (dc_chains_core exds_rule5 (DCFamFacts_obs exds_famfacts5) M5 Hch).
  - exact (dc_entrymax_core exds_rule5 (DCFamFacts_obs exds_famfacts5) M5 Hem exds_ready5).
  - exact (dc_straddler_core exds_rule5 (DCFamFacts_obs exds_famfacts5) Hstr).
  - exact (NurseryCross_sub M5 NBf2 ∅ (dcw_N_sub exds_rule5) Hnc).
Qed.

Example exds_box_cores :
  SWFEleven DD Θh (ΣK ∪ {[lo0]}) CBk ABc ∅ {[lo0]} M5 S5'' ∧
  (ObsAt DD Θh ABc pN (OLoc loutN) ∧
   ∃ c τ, MRes DD Θh M5 loutN c ∧ TyAt DD Θh pN τ ∧ c = cP 0 ∧ τ = P ∧ cur_idx c ∉ written_at S5'' pN ∧
     ¬ ∃ g, VWF DD S5'' pN c τ g) ∧
  (ObsAt DD Θh ABc ρB (OLoc lout) ∧
   ∃ c τ, MRes DD Θh M5 lout c ∧ TyAt DD Θh ρB τ ∧ c = cTree 0 0 ∧ τ = Tree ∧ (∃ g, VWF DD S5'' ρB c τ g) ∧
     cur_idx c ∈ written_at S5'' ρB).
Proof.
  pose proof exds_box_post as H. pose proof H as (_ & _ & [_ Hent] & _).
  pose proof (dcw_obs_in exds_rule5 [κB1; κN1] ltac:(apply paths_Box; tauto)) as HoN.
  change (ObsAt DD Θh ABc pN (OLoc loutN)) in HoN.
  pose proof (dcw_obs_in exds_rule5 [κB1] PathOf_Box_B1) as HoB. change (ObsAt DD Θh ABc ρB (OLoc lout)) in HoB.
  assert (Hu0 : 0 ∉ written_at S5'' pN) by (rewrite written_at_spec; by_decide).
  assert (Hw0 : 0 ∈ written_at S5'' ρB) by (rewrite written_at_spec; by_decide).
  split; [exact H|]. split; split; [exact HoN| |exact HoB|].
  - destruct (Hent _ _ _ HoN) as (c & τ & Hc & Hτ & Hw & _).
    pose proof (MRes_functional _ _ _ _ M5_unique Hc M5_res_loutN) as ->.
    assert (τ = P) as -> by (eapply TyAt_functional; [exact Hτ|tyat]).
    assert (Hn : ¬ ∃ g, VWF DD S5'' pN (cP 0) P g) by (intros [g Hg]; exact (Hu0 (VWF_root_written _ _ _ _ _ Hg))).
    destruct (Hw ltac:(set_solver)) as [Hv|Hu]; [by destruct (Hn Hv)|].
    exists (cP 0), P. split_and!; [exact Hc|exact Hτ|reflexivity|reflexivity|exact Hu|exact Hn].
  - destruct (Hent _ _ _ HoB) as (c & τ & Hc & Hτ & Hw & _).
    pose proof (MRes_functional _ _ _ _ M5_unique Hc M5_res_lout) as ->.
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact Hτ|tyat]).
    destruct (Hw ltac:(set_solver)) as [Hv|Hu]; [|by destruct (Hu Hw0)].
    exists (cTree 0 0), Tree. split_and!; [exact Hc|exact Hτ|reflexivity|reflexivity|exact Hv|exact Hw0].
Qed.

(** ** 10. The environment's other where-clause readings (complete applications)

    [dcw_sort] (the output of the region's sort, from the input's),
    [dcw_dom] and [dcw_unstarted] at a region of [Θh] absent from both
    environments ([R_x]) and at the destination's ([R_o], [R]), and
    [dcw_dest_started]. *)
Example exds_env_where :
  AOfSort DD Θh AB0 ∧ AOfSort DD Θh (Ac Lb) ∧ AOfSort DD Θh ABc ∧
  (is_Some (AB0 !! Rx) ↔ is_Some (AB0 !! Rx)) ∧ (is_Some ((Ac Lb) !! Rx) ↔ is_Some ((Ac L3) !! Rx)) ∧
  ((Ac Lb) !! Rb = Some Unstarted ↔ (Ac L3) !! Rb = Some Unstarted) ∧ (Ac L3) !! Rb ≠ Some Unstarted ∧
  (∃ F F', ABp2 !! Ro = Some (Started F) ∧ ABc !! Ro = Some (Started F')).
Proof.
  split_and!.
  - exact (dcw_sort exds_rule4 AOfSort_AB0).
  - exact (dcw_sort exds_rule8 (AOfSort_const Θh Rb Tree L3 eq_refl)).
  - exact (dcw_sort exds_rule5 AOfSort_ABp2).
  - exact (dcw_dom exds_rule4 Rx).
  - exact (dcw_dom exds_rule8 Rx).
  - exact (dcw_unstarted exds_rule8 Rb).
  - rewrite lookup_singleton. done.
  - exact (dcw_dest_started exds_rule5).
Qed.
