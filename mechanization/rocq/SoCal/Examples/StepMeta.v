(** * The actual step's metadata and the linked inner package: examples

    Labels. "complete application": a theorem of [Results.StepMeta] or
    [Results.LELinked] applied at an actual [BasicStep] (and, for
    [le_carry_linked] / [le_pending_transfer], at an actual valid,
    clause-complete T-Let and an inner [ReductPackageAt] produced by
    [lem_preservation_ls] from a fully discharged [PresHyps]), every
    hypothesis discharged; the linked [StepData] pinned by [step_meta_unique]
    against the bridge ([step_meta_of_*]) at the step's own data.
    "component": a lemma applied alone, outside such a chain.
    "predicate-only": none here. [FD = []] throughout.

    1. Metadata at actual steps.
       (a) [exsm_identity] (complete application; [exdr_step], D-DataConstructor
           [Leaf Lc3^ρB] under [let z = □ in eBw]): every linked [sd] is
           [dc_sd Lc3^ρB]; [sd_ren = sr_ren SR_id = ren_id], [sd_bound = None],
           no fresh name, step_meta_row's data reading: row [PR_Data],
           written destination [Lc3^ρB].
       (b) [exsm_atom] (complete application; [exls_step], D-LetLoc-Start under
           [E₃]): [sd = ls_sd L_T L_f R_T Tree]; [sd_ren = sr_ren (SR_atom L_T L_f)];
           [sd_bound = (L_f^{R_T.ε}, start R_T Tree)], read through
           [step_meta_bound] as the redex's own entry at the one key the step
           adds to [M] ([c = ⟨0⟩(⟨0⟩)]), [L_f ∈ sd_atoms] and fresh at the step;
           row [PR_Start L_f R_T]; [sd_ren_fix]: the renaming fixes the
           T-Let's [Σ], [C]. The new [C] entry itself is item 3.
       (c) [exsm_region] (complete application; [exlr_stepB], D-LetRegion):
           [sd = lr_sd R R_f], [sd_ren = sr_ren (SR_region R R_f)],
           [sd_regions = sd_QB = [R_f]], [R_f ∉ dom Θ] and fresh,
           [Θ' = Θ[R_f ↦ P]] with [P] the redex's.
       (d) [exsm_case] (complete application; [exca_step1], D-Case at [L_s^ρ],
           three picks, [E = let z = □ in …]): every linked [sd] is [ca_sd L]
           with [CasePicks] and [L ≡ₚ [L_f1; L_f2; L_f3]]; identity renaming,
           no entry, row [PR_Same], every pick fresh. The swapped order
           [[L_f1; L_f3; L_f2]] (the two picks at the shared position [ρ])
           satisfies [CasePicks] but is not linked ([exsm_ca_perm_not],
           component: [CaseStepOf] read directly): the reduct names each pick at
           its binder, so here the order is fixed.
           [exsm_case_orders] (complete application of [step_meta_unique];
           step relation, the redex is not typed): the same scrutinee, state,
           context and picks with a [Node] clause body naming no binder
           ([exsm_cig]); the actual D-Case step [exsm_step_ig] is linked at
           both orders, the two data differ, and [step_meta_unique] yields its
           permutation disjunct.
    2. [exsm_reject] (complete application of [step_meta_unique],
       [step_meta_case]): at the actual steps, unrelated data fail the link —
       another pick [L_f' ≠ L_f] (including [L₂], named only by the context),
       the step's data with an extra atom [L₂], another rule's data
       ([dc_sd], [lv_sd]) at the D-LetLoc-Start step, another destination at
       D-DataConstructor, another region at D-LetRegion, a strict subset of the
       D-Case picks. These test [StepMeta]; a standalone [ReductPackageAt],
       whose [StepData] is a free parameter, is not what is tested.
    3. [exsm_carry] (complete application of [le_carry_linked], at
       [exls_troot], [E_out = E' = □]): the inner package is
       [lem_preservation_ls] at the [le_Q]-restricted contract ([exle_ls_inner]:
       [Q' = {R₂}], [R₂]'s key really dropped from [A]) and the actual step;
       [C'' = C[L_f^{R_T} ↦ start R_T Tree] ⊋ C]. Derived: the renaming
       [k = SR_atom L_T L_f] (pinned by [step_ren_unique]) with
       [sd_ren sd = sr_ren k]; every added entry is the contracted [letloc]'s
       own at the step's new key, read at the one key ([l = L_f^{R_T}],
       [le = start R_T Tree], [L = L_T], [c = ⟨0⟩(⟨0⟩)]); the weakened renamed
       continuation is valid, clause-complete, concluded at [Σ ∪ {L_b}] and
       [C''], and keeps the read of [R₂.ε].
    4. Nonempty contexts.
       [exsm_contexts] (complete application of [step_meta_ctx],
       [step_meta_unique], [step_meta_ren], [step_meta_fresh], [step_meta_row];
       step relation, the whole expression is not typed):
       [E_out = let x : tT = □ in L₂^{R₂}], [E' = let w : tT = □ in w],
       [ctx_addr = [0; 0; 0]]; the same step and data at
       [E_out ∘ (let z = E' in e₂)] and [(E_out ∘ (let z = □ in e₂)) ∘ E'];
       [L₂] (only in [E_out]) is not the pick.
       [exsm_carry_outer] (complete application of [le_carry_linked], with
       [le_inner_hyps] and [lem_preservation_ls]): a new typed root
       [let x : tT = (let z : tT = exls_e in k3) in x], [E_out = let x = □ in x],
       contract at the T-Let ([Q = ∅], [p = [0]], every [PresHyps] field
       discharged), one link deeper at [Q' = {R₂}] ([p = [0; 0]]), the inner
       package at the actual step under the two-link context, and
       [le_carry_linked] with [E_out ≠ □] and nonempty [Q'].
    5. [exsm_pending] (complete application of [le_pending_transfer]; the
       package of item 3): row [PR_Start L_f R_T]; the row holds at the
       restricted [D₁⁻] and at the original first premise [exls_tstep], which
       is the T-Let's node at [ctx_addr (let z = □ in k3) = 0 :: ctx_addr □];
       [N'' = {L_P^{R_P}} ∪ {L_f^{R_T}, L_f^{R_T.(Node,1)}}], [L_T^{R_T} ∉ N''].

    Gaps.
    - Continuation T-App nodes: [le_carry_linked]'s value restriction
      ([TAppNoPred]) is supplied by [exlc_tk_noapp] — the continuation has no
      T-App node, so the premise holds vacuously; no application has a T-App
      node in the continuation.
    - [E' ≠ □] is exercised only at [StepMeta] / [step_meta_ctx]
      ([exsm_contexts], untyped). Every inner package here comes from a
      per-rule package theorem, whose focus is [□]; an inner package at a
      nonempty focus would be a let package (the case under construction),
      so [le_carry_linked] and [le_pending_transfer] are applied only with
      [E' = □] (focus address [ctx_addr □ = ε], T-Let address [[0]]).
    - The D-Case data with two linked orders ([exsm_case_orders]) are at an
      untyped redex: step relation and [StepMeta] only, no package. At the
      typed [exca_step1] the order is fixed by the reduct.
    - Only the row [PR_Start] is transferred; [PR_Tags] (an Advance-Tags node's
      own [L₀] and tags) is not exercised.
    - Rules not exercised: D-Let-Val, D-LetLoc-Advance-Tags/Field, D-LetLoc-After,
      D-App ([FD = []]).
    - The region renaming's action on sets is not computed ([exsm_region]
      reads [sd_ren] only as [sr_ren (SR_region R R_f)]).
    - [exsm_identity] uses the pinned [sd] to exclude step_meta_row's
      [PR_Same] disjunct (that disjunct does not name the redex shape). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Subst Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc Admission Results.Admission
  Rename Dynamic Results.Dynamic StoreWF Results.StoreWF Package Prepare Results.Prepare Flow Chains Traces Results.Traces
  AtomMap Results.AtomMap RegionMap Results.RegionMap Results.WorldWeaken Results.TransportDefs Results.Weaken
  OpSubst Results.OpSubst Results.OutputAtoms Results.Descent Results.Restriction Results.Rooted Results.PreservationLV Results.PreservationDC Results.PreservationLS
  Results.LSBridge Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge Results.CABridge Results.LEScope Results.LECarry Results.LEKeyRestrict
  Results.LEWeaken Results.LERemoval Results.StepMeta Results.LELinked
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot
  Examples.PreservationLV Examples.PreservationLS Examples.PreservationLR Examples.LERemoval Examples.LECarry
  Examples.PreservationCA.

(** A helper: [StepMeta] at a [case] redex is its [CaseStepOf] (the
    other eight relations fix another redex shape). *)
Ltac exsm_unpack := repeat match goal with
  | H : ∃ _, _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  end.

Lemma exsm_meta_caseof DD0 FD0 Θ S M E v pats Θ' S' M' r' sd :
  StepMeta DD0 FD0 Θ S M E (ECase v pats) Θ' S' M' r' sd → CaseStepOf DD0 FD0 Θ S M E (ECase v pats) r' sd.
Proof.
  intros [_ H]. destruct H as [H|[H|[H|[H|[H|[H|[H|[[H _]|H]]]]]]]]; [| | | | | | |exact H|];
    unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, DAppStepOf in H;
    exsm_unpack; discriminate.
Qed.

(** ** 1(a). The identity: the actual D-DataConstructor [exdr_step]

    [Leaf Lc3^ρB] under [E = let z = □ in eBw]; [S'' = St4 · (ρB[2], Leaf)]. *)

Lemma exsm_dc_of : DataStepOf DD Θh St4 M4 (EData Leaf lc3 []) (EVal (VLoc lc3)) S4'' (dc_sd lc3).
Proof. exact (proj2 (proj2 (DataStepOf_step DD [] Θh St4 M4 exdr_E Leaf lc3 [] Θh S4'' M4 (EVal (VLoc lc3)) exdr_step))). Qed.

Lemma exsm_dc_meta : StepMeta DD [] Θh St4 M4 exdr_E (EData Leaf lc3 []) Θh S4'' M4 (EVal (VLoc lc3)) (dc_sd lc3).
Proof. apply step_meta_of_dc; first [exact exdr_step|exact exsm_dc_of]. Qed.

Lemma exsm_dc_ren : StepRenOf [] Θh St4 M4 exdr_E (EData Leaf lc3 []) Θh M4 (EVal (VLoc lc3)) SR_id.
Proof. split_and!; [done|by intros ???|by intros ???]. Qed.

Example exsm_identity :
  exdr_E ≠ CHole ∧
  (∃ sd, StepMeta DD [] Θh St4 M4 exdr_E (EData Leaf lc3 []) Θh S4'' M4 (EVal (VLoc lc3)) sd) ∧
  ∀ sd, StepMeta DD [] Θh St4 M4 exdr_E (EData Leaf lc3 []) Θh S4'' M4 (EVal (VLoc lc3)) sd →
    sd = dc_sd lc3 ∧ sd_ren sd = sr_ren SR_id ∧ sd_ren sd = ren_id ∧ sd_bound sd = None ∧
    sd_atoms sd = [] ∧ sd_regions sd = [] ∧
    (∃ K l vs, EData Leaf lc3 [] = EData K l vs ∧ sd_row sd = PR_Data ∧ sd_wdest sd = Some l ∧ sd_callOut sd = None ∧
       sd_QB sd = []) ∧
    sd_row sd = PR_Data ∧ sd_wdest sd = Some lc3.
Proof.
  split_and!; [discriminate|exact (step_meta_exists DD [] _ _ _ _ _ _ _ _ _ exdr_step)|].
  intros sd Hm.
  assert (Hsd : sd = dc_sd lc3).
  { destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_dc_meta) as [->|(L1 & L2 & _ & H2 & _)];
      [done|discriminate H2]. }
  pose proof (step_meta_ren DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_dc_ren) as Hren.
  assert (Hb : sd_bound sd = None) by (apply (step_meta_bound_none DD [] _ _ _ _ _ _ _ _ _ _ Hm); by intros ???).
  destruct (step_meta_row DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [_ Hrow].
  assert (Hdata : ∃ K l vs, EData Leaf lc3 [] = EData K l vs ∧ sd_row sd = PR_Data ∧ sd_wdest sd = Some l ∧
            sd_callOut sd = None ∧ sd_QB sd = []).
  { destruct (Hrow Hb) as [(Hr & _)|[Hd|(fn & locs & vs & ts0 & xs0 & ef0 & lo0 & Happ & _)]];
      [rewrite Hsd in Hr; discriminate Hr|exact Hd|discriminate Happ]. }
  pose proof Hdata as (K & l & vs & Heq & Hr1 & Hw1 & _). injection Heq as <- <- <-.
  split_and!; try done; by rewrite Hsd.
Qed.

(** ** 1(b). An atom renaming with a real new [C] entry: the actual D-LetLoc-Start [exls_step]

    [letloc L_T^{R_T} = start R_T Tree in …] under [E₃ = let z : tT = □ in k3]. *)

Lemma exsm_ls_of : StartStepOf exls_M exls_M' exls_e exls_r (ls_sd LT LF RT Tree).
Proof. exists LT, RT, Tree, exls_k, LF, (cTree 0 0). split_and!; [reflexivity|exact exls_M_LF|reflexivity|reflexivity|reflexivity]. Qed.

Lemma exsm_ls_meta : StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree).
Proof. apply step_meta_of_ls; first [exact exls_step|exact exsm_ls_of]. Qed.

Lemma exsm_LT_Σ : NAtom LT ∉ locset_names exlv_Σ.
Proof. intros (l & Hl & Ha)%atom_locset. unfold exlv_Σ in Hl. apply elem_of_singleton in Hl as ->. discriminate Ha. Qed.

Lemma exsm_LT_C : NAtom LT ∉ cenv_names exls_C.
Proof.
  intros (l & le & Hl & Ha)%elem_of_cenv_names. unfold exls_C in Hl.
  apply lookup_insert_Some in Hl as [[<- <-]|[_ Hl]]; [|by rewrite lookup_empty in Hl].
  destruct Ha as [Ha|Ha]; revert Ha; by_decide.
Qed.

Example exsm_atom :
  exlv_E3 ≠ CHole ∧ StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree) ∧
  ∀ sd, StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r sd →
    sd = ls_sd LT LF RT Tree ∧
    (* the renaming is the step's own [L_T ↦ L_f] *)
    sd_ren sd = sr_ren (SR_atom LT LF) ∧
    (* the recorded entry: the redex's own [start R_T Tree] at the one key the step adds, on a fresh atom *)
    sd_bound sd = Some (lF, LStart RT Tree) ∧
    exls_e = ELetLoc (MkLoc LT (loc_pos lF)) (LStart RT Tree) exls_k ∧ exls_M !! lF = None ∧
    exls_M' = <[lF := cTree 0 0]> exls_M ∧ LF ∈ sd_atoms sd ∧
    sd_atoms sd = [LF] ∧ sd_regions sd = [] ∧ FreshForTransition exls_Θ exlv_S exls_M exlv_E3 exls_e [] (NAtom LF) ∧
    (* the row, from the entry *)
    sd_row sd = PR_Start LF RT ∧ sd_callOut sd = None ∧ sd_wdest sd = None ∧ sd_QB sd = [] ∧
    (* the renaming fixes the T-Let's [Σ] and [C], neither naming [L_T] *)
    rn_locset (sd_ren sd) exlv_Σ = exlv_Σ ∧ rn_cenv (sd_ren sd) exls_C = exls_C.
Proof.
  split_and!; [discriminate|exact exsm_ls_meta|]. intros sd Hm.
  assert (Hsd : sd = ls_sd LT LF RT Tree).
  { destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_ls_meta) as [->|(L1 & L2 & _ & H2 & _)];
      [done|discriminate H2]. }
  pose proof (step_meta_ren DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exlc_ls_ren) as Hren.
  assert (Hb : sd_bound sd = Some (lF, LStart RT Tree)) by (by rewrite Hsd).
  destruct (step_meta_bound DD [] _ _ _ _ _ _ _ _ _ _ _ _ Hm Hb) as (L & e & c & He & HM0 & HM' & HLF).
  unfold exls_e in He. injection He as <- <-.
  unfold exls_M' in HM'. destruct (exls_pick_unique exls_M RT LF LF c (cTree 0 0) exls_M_LF HM') as [_ ->].
  destruct (step_meta_fresh DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [Hfa _].
  destruct (step_meta_row DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [Hrow _].
  destruct (Hrow _ _ Hb) as (Hr & Hc & Hw & Hq).
  destruct (sd_ren_fix DD [] _ _ _ _ _ _ _ _ _ sd exlv_Σ exls_C Hm) as [HΣ HC].
  { intros L0 ρ le e0 He0. unfold exls_e in He0. injection He0 as <- _ _ _. split; [exact exsm_LT_Σ|exact exsm_LT_C]. }
  { intros R τ e0 He0. discriminate He0. }
  split_and!; [exact Hsd|exact Hren|exact Hb|reflexivity|exact HM0|reflexivity|exact HLF|by rewrite Hsd|by rewrite Hsd
    |exact (Hfa LF HLF)|exact Hr|exact Hc|exact Hw|exact Hq|exact HΣ|exact HC].
Qed.

(** ** 1(c). A region renaming: the actual D-LetRegion [exlr_stepB]

    [letregion R : P in letregion R_N : P in …] under [E₃]; [R_f] the region
    the step adds to [Θ]. *)

Lemma exsm_lr_of : LetRegionStepOf exlv_Θ (<[Rfr := P]> exlv_Θ) exlr_eB (region_rename Rr Rfr exlr_eN) (lr_sd Rr Rfr).
Proof. exists Rr, P, exlr_eN, Rfr. split_and!; reflexivity. Qed.

Lemma exsm_lr_meta :
  StepMeta DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB (<[Rfr := P]> exlv_Θ) exlv_S exlv_M (region_rename Rr Rfr exlr_eN)
    (lr_sd Rr Rfr).
Proof. apply step_meta_of_lr; first [exact exlr_stepB|exact exsm_lr_of]. Qed.

Example exsm_region :
  StepMeta DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB (<[Rfr := P]> exlv_Θ) exlv_S exlv_M (region_rename Rr Rfr exlr_eN)
    (lr_sd Rr Rfr) ∧
  ∀ sd, StepMeta DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB (<[Rfr := P]> exlv_Θ) exlv_S exlv_M
          (region_rename Rr Rfr exlr_eN) sd →
    sd = lr_sd Rr Rfr ∧ sd_ren sd = sr_ren (SR_region Rr Rfr) ∧
    sd_regions sd = [Rfr] ∧ sd_atoms sd = [] ∧ FreshForTransition exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB [] (NRegion Rfr) ∧
    exlv_Θ !! Rfr = None ∧ sd_bound sd = None ∧
    (* step_meta_row's D-LetRegion reading: [Θ' = Θ[R_f ↦ τ]], [Q_B = [R_f]], [τ] the redex's *)
    (∃ R τ e Rf, exlr_eB = ELetRegion R τ e ∧ <[Rfr := P]> exlv_Θ = <[Rf := τ]> exlv_Θ ∧ sd_QB sd = [Rf]) ∧
    sd_QB sd = [Rfr] ∧ sd_row sd = PR_Same ∧ sd_wdest sd = None ∧ sd_callOut sd = None.
Proof.
  split; [exact exsm_lr_meta|]. intros sd Hm.
  assert (Hsd : sd = lr_sd Rr Rfr).
  { destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_lr_meta) as [->|(L1 & L2 & _ & H2 & _)];
      [done|discriminate H2]. }
  pose proof (step_meta_ren DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exlc_lr_ren) as Hren.
  assert (Hb : sd_bound sd = None) by (apply (step_meta_bound_none DD [] _ _ _ _ _ _ _ _ _ _ Hm); by intros ???).
  destruct (step_meta_fresh DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [_ Hfr].
  destruct (step_meta_row DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [_ Hrow].
  destruct (Hrow Hb) as [(Hr & Hc & Hw & [Hq|Hq])|[(K & l & vs & Hd & _)|(fn & locs & vs & ts0 & xs0 & ef0 & lo0 & Happ & _)]];
    [by rewrite Hsd in Hq| |discriminate Hd|discriminate Happ].
  split_and!; [exact Hsd|exact Hren|by rewrite Hsd|by rewrite Hsd| |reflexivity|exact Hb|exact Hq|by rewrite Hsd|exact Hr
    |exact Hw|exact Hc].
  apply Hfr. rewrite Hsd. by apply elem_of_list_singleton.
Qed.

(** ** 1(d). D-Case: the actual [exca_step1] ([Node] selected at [L_s^ρ], three picks) *)

Definition exsm_Lfs' : list Atom := [exca_Lf1; exca_Lf3; exca_Lf2].
Definition exsm_θ2 : gmap Var Val :=
  {[exca_x1 := VLoc exca_lf1; exca_x2 := VLoc exca_lf3; exca_x3 := VLoc exca_lf2]}.
Definition exsm_r1' : Expr :=
  ELet exca_v0 exca_tv (EVal (VLoc exca_lv))
    (ELet exca_v1 (MkLTy P exca_lf1) (EVal (VLoc exca_lf1))
      (ELet exca_v2 (MkLTy Tree exca_lf3) (EVal (VLoc exca_lf3))
        (ELet exca_v3 (MkLTy Tree exca_lf2) (EVal (VLoc exca_lf2)) exca_edata))).

Lemma exsm_vec2 : vec_subst exca_bs.*1 (case_vals exsm_Lfs' (case_poss exca_ρB1 Node 1 3)) = Some exsm_θ2.
Proof. reflexivity. Qed.

Lemma exsm_reduct1' :
  osub (footprint [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) ++ (NAtom <$> exsm_Lfs')) exsm_θ2
    (rn (case_ren exca_bs exsm_Lfs') exca_eN) = exsm_r1'.
Proof. reflexivity. Qed.

Lemma exsm_perm : exsm_Lfs' ≡ₚ exca_Lfs.
Proof. unfold exsm_Lfs', exca_Lfs. by apply perm_skip, perm_swap. Qed.

Lemma exsm_picks_perm : CasePicks exca_M0 exca_M1 exsm_Lfs'.
Proof.
  destruct exca_picks as [Hnd H]. split; [exact (proj2 (NoDup_Permutation_proper _ _ exsm_perm) Hnd)|].
  intros a. transitivity (a ∈ exca_Lfs); [exact (elem_of_Permutation_proper a _ _ exsm_perm)|exact (H a)].
Qed.

(** The swapped picks (the two atoms at the shared position [ρ]) satisfy
    [CasePicks] but not [CaseStepOf]: the reduct names each pick at its own
    binder, so it fixes the order. *)
Lemma exsm_ca_perm_not :
  ¬ CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_r1 (ca_sd exsm_Lfs').
Proof.
  intros (ls & pats & i & CF & τ & τs & κ & K & bs & eκ & m & Lfs & θ & Hr & HM & HT & HI & Hm & Hp & Hu & Hlen & Hvec & Hr'
    & Hsd).
  apply (f_equal sd_atoms) in Hsd. cbn in Hsd. subst Lfs.
  unfold exca_case in Hr. injection Hr as <- <-.
  destruct κ as [|[|κ]]; simpl in Hp; try discriminate Hp; injection Hp as <- <- <-.
  - simpl in Hlen. discriminate Hlen.
  - destruct (InCtors_unique _ _ _ _ _ (wf_names_unique _ DD_wf) HI InCtors_Tree_Node) as [-> ->].
    subst m. assert (Hθ : Some θ = Some exsm_θ2) by (rewrite <-Hvec; reflexivity). injection Hθ as ->.
    rewrite exsm_reduct1' in Hr'. unfold exca_r1, exsm_r1' in Hr'. discriminate Hr'.
Qed.

Lemma exsm_ca_meta :
  StepMeta DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_Θ exca_S exca_M1 exca_r1 (ca_sd exca_Lfs).
Proof. apply step_meta_of_ca; first [exact exca_step1|exact (proj1 exca_focus)|exact exca_picks]. Qed.

Lemma exsm_ca_ren : StepRenOf [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_Θ exca_M1 exca_r1 SR_id.
Proof. split_and!; [done|by intros ???|by intros ???]. Qed.

Example exsm_case :
  exca_E ≠ CHole ∧
  StepMeta DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_Θ exca_S exca_M1 exca_r1 (ca_sd exca_Lfs) ∧
  (∀ sd, StepMeta DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_Θ exca_S exca_M1 exca_r1 sd →
     (∃ Lfs, sd = ca_sd Lfs ∧ CasePicks exca_M0 exca_M1 Lfs ∧ Lfs ≡ₚ exca_Lfs) ∧
     sd_ren sd = sr_ren SR_id ∧ sd_bound sd = None ∧ sd_regions sd = [] ∧
     (∀ a, a ∈ sd_atoms sd ↔ a ∈ exca_Lfs) ∧
     (∀ a, a ∈ sd_atoms sd → FreshForTransition exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) [] (NAtom a)) ∧
     sd_row sd = PR_Same ∧ sd_callOut sd = None ∧ sd_wdest sd = None ∧ sd_QB sd = []) ∧
  (* the swapped picks: CasePicks holds, the link does not *)
  CasePicks exca_M0 exca_M1 exsm_Lfs' ∧ exsm_Lfs' ≡ₚ exca_Lfs ∧ exsm_Lfs' ≠ exca_Lfs ∧
  ¬ StepMeta DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_Θ exca_S exca_M1 exca_r1 (ca_sd exsm_Lfs').
Proof.
  split_and!; [discriminate|exact exsm_ca_meta| |exact exsm_picks_perm|exact exsm_perm|unfold exsm_Lfs', exca_Lfs; congruence|].
  - intros sd Hm.
    destruct (step_meta_case DD [] _ _ _ _ _ _ _ _ _ _ Hm ltac:(by eexists _, _)) as (Lfs & -> & Hp).
    pose proof (exca_picks_unique Lfs Hp) as Hperm.
    pose proof (step_meta_ren DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_ca_ren) as Hren.
    assert (Hb : sd_bound (ca_sd Lfs) = None)
      by (apply (step_meta_bound_none DD [] _ _ _ _ _ _ _ _ _ _ Hm); intros ??? H; discriminate H).
    destruct (step_meta_fresh DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [Hfa _].
    destruct (step_meta_row DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [_ Hrow].
    destruct (Hrow Hb) as [(Hr & Hc & Hw & [Hq|(R & τ & e & Rf & Hlr & _)])|[(K & l & vs & Hd & _)|(fn & locs & vs & ts0 & xs0 & ef0 & lo0 & Happ & _)]];
      [|discriminate Hlr|discriminate Hd|discriminate Happ].
    split_and!; [by exists Lfs|exact Hren|exact Hb|reflexivity| |exact Hfa|exact Hr|exact Hc|exact Hw|exact Hq].
    intros a. cbn [sd_atoms ca_sd]. by rewrite Hperm.
  - intros Hm. exact (exsm_ca_perm_not (exsm_meta_caseof _ _ _ _ _ _ _ _ _ _ _ _ _ Hm)).
Qed.


(** ** 1(d), continued. Two orders both linked: a clause body that ignores its binders

    The same scrutinee, state, context and picks, with the [Node] clause's
    body [MkP L_p^{R_y}] (no binder, no binder atom): the reduct no longer
    names the picks, so [CaseStepOf] holds at both orders of the picks
    (step relation; the redex is not typed). *)

Definition exsm_pats : list Pat := [PClause Leaf [] exca_eL; PClause Node exca_bs exca_edata].
Definition exsm_cig : Expr := ECase (VLoc exca_ls) exsm_pats.

Lemma exsm_reduct_ig1 :
  osub (footprint [] exca_Θ exca_S exca_M0 exca_E exsm_cig ++ (NAtom <$> exca_Lfs)) exca_θ1
    (rn (case_ren exca_bs exca_Lfs) exca_edata) = exca_edata.
Proof. reflexivity. Qed.

Lemma exsm_reduct_ig2 :
  osub (footprint [] exca_Θ exca_S exca_M0 exca_E exsm_cig ++ (NAtom <$> exsm_Lfs')) exsm_θ2
    (rn (case_ren exca_bs exsm_Lfs') exca_edata) = exca_edata.
Proof. reflexivity. Qed.

Lemma exsm_fresh_ig a : a ∈ exca_Lfs → FreshForTransition exca_Θ exca_S exca_M0 exca_E exsm_cig [] (NAtom a).
Proof.
  intros Ha. split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  pose proof (exca_Lfs_M a Ha) as HM. unfold exca_Lfs in Ha. set_unfold in Ha.
  intros [H|[H|[H|H]]]; [revert H|exact (HM H)|revert H|revert H]; destruct Ha as [->|[->|[->|[]]]]; by_decide.
Qed.

Lemma exsm_picks_ig : FreshPicks exca_Θ exca_S exca_M0 exca_E exsm_cig [] (NAtom <$> exca_Lfs).
Proof. split; [by_decide|]. apply Forall_fmap, Forall_forall. intros a Ha. exact (exsm_fresh_ig a Ha). Qed.

Lemma exsm_step_ig : BasicStep DD [] exca_Θ exca_S exca_M0 exca_E exsm_cig exca_Θ exca_S exca_M1 exca_edata.
Proof.
  rewrite <-exsm_reduct_ig1. unfold exsm_cig, exca_M1, exca_starts.
  apply (D_Case DD [] exca_Θ exca_S exca_M0 exca_E exca_ls exsm_pats 0 {[exca_κN1 := cP 0]} Node Tree [P; Tree; Tree] 1
    exca_bs exca_edata 3 1 2 exca_d (λ _, cP 1) exca_f (λ _, P) (λ _, cP 0) exca_Lfs).
  - exact exca_res_ls.
  - exca_tag.
  - apply InCtors_Tree_Node.
  - reflexivity.
  - intros [|[|κ']] p' Hp' Hc; [|done|by destruct κ'].
    simpl in Hp'. injection Hp' as <-. discriminate Hc.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros j H1 H2. rewrite (exca_one j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (exca_one j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (exca_one j H1 H2). exact exca_vwf_pay.
  - intros j H1 H2. rewrite (exca_one j H1 H2). reflexivity.
  - reflexivity.
  - intros [|[|[|k]]] H1 H2; [lia| | |lia].
    + exact exca_vwf_leaf1.
    + exact exca_vwf_leaf2.
  - intros [|[|[|h]]] b Hb; simpl in Hb; [injection Hb as <-..|done]; split; reflexivity.
  - reflexivity.
  - exact exsm_picks_ig.
  - by_decide.
  - reflexivity.
  - by_decide.
Qed.

Lemma exsm_ig_uniq : ∀ κ' p', exsm_pats !! κ' = Some p' → pat_con p' = Node → κ' = 1.
Proof. intros [|[|κ']] p' Hp' Hc; [|done|by destruct κ']. simpl in Hp'. injection Hp' as <-. discriminate Hc. Qed.

Lemma exsm_ig_of1 : CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E exsm_cig exca_edata (ca_sd exca_Lfs).
Proof.
  exists exca_ls, exsm_pats, 0, {[exca_κN1 := cP 0]}, Tree, [P; Tree; Tree], 1, Node, exca_bs, exca_edata, 1, exca_Lfs,
    exca_θ1.
  split_and!; [reflexivity|exact exca_res_ls|exca_tag|apply InCtors_Tree_Node|reflexivity|reflexivity|exact exsm_ig_uniq
    |reflexivity|exact exca_vec1|symmetry; exact exsm_reduct_ig1|reflexivity].
Qed.

Lemma exsm_ig_of2 : CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E exsm_cig exca_edata (ca_sd exsm_Lfs').
Proof.
  exists exca_ls, exsm_pats, 0, {[exca_κN1 := cP 0]}, Tree, [P; Tree; Tree], 1, Node, exca_bs, exca_edata, 1, exsm_Lfs',
    exsm_θ2.
  split_and!; [reflexivity|exact exca_res_ls|exca_tag|apply InCtors_Tree_Node|reflexivity|reflexivity|exact exsm_ig_uniq
    |reflexivity|exact exsm_vec2|symmetry; exact exsm_reduct_ig2|reflexivity].
Qed.

Example exsm_case_orders :
  StepMeta DD [] exca_Θ exca_S exca_M0 exca_E exsm_cig exca_Θ exca_S exca_M1 exca_edata (ca_sd exca_Lfs) ∧
  StepMeta DD [] exca_Θ exca_S exca_M0 exca_E exsm_cig exca_Θ exca_S exca_M1 exca_edata (ca_sd exsm_Lfs') ∧
  ca_sd exca_Lfs ≠ ca_sd exsm_Lfs' ∧
  (* step_meta_unique's reading at the two: not equal, the permutation disjunct *)
  (∃ L1 L2, ca_sd exca_Lfs = ca_sd L1 ∧ ca_sd exsm_Lfs' = ca_sd L2 ∧ L1 ≡ₚ L2) ∧
  (* the actual step's [M''] keys the picks in the first order: [L_f2] at [⟨1⟩(⟨1⟩)], [L_f3] at [⟨2⟩(⟨1⟩)] *)
  exca_M1 !! exca_lf2 = Some (cTree 1 1) ∧ exca_M1 !! exca_lf3 = Some (cTree 2 1).
Proof.
  assert (H1 : StepMeta DD [] exca_Θ exca_S exca_M0 exca_E exsm_cig exca_Θ exca_S exca_M1 exca_edata (ca_sd exca_Lfs))
    by (apply step_meta_of_ca; first [exact exsm_step_ig|exact exsm_ig_of1|exact exca_picks]).
  assert (H2 : StepMeta DD [] exca_Θ exca_S exca_M0 exca_E exsm_cig exca_Θ exca_S exca_M1 exca_edata (ca_sd exsm_Lfs'))
    by (apply step_meta_of_ca; first [exact exsm_step_ig|exact exsm_ig_of2|exact exsm_picks_perm]).
  assert (Hne : ca_sd exca_Lfs ≠ ca_sd exsm_Lfs').
  { intros Heq. apply (f_equal sd_atoms) in Heq. cbn in Heq. unfold exca_Lfs, exsm_Lfs' in Heq. congruence. }
  split_and!; [exact H1|exact H2|exact Hne| |exact exca_M1_lf2|exact exca_M1_lf3].
  destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ H1 H2) as [Heq|Hp]; [by destruct Hne|exact Hp].
Qed.

(** ** 2. Focused rejection: data unrelated to the step fails the link

    Each item is a [StepMeta] (step-linked) rejection; a standalone
    [ReductPackageAt] reading, whose [StepData] is a free parameter, is not
    what is tested here. *)

Definition exsm_sd_extra : StepData :=
  MkSD (ls_ren LT LF) [] None (Some (lF, LStart RT Tree)) [LF; exlv_L2] [] None (PR_Start LF RT).

Example exsm_reject :
  (* another pick at the D-LetLoc-Start step *)
  (∀ Lf', Lf' ≠ LF →
     ¬ StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT Lf' RT Tree)) ∧
  (* the step's data with an extra, unrelated atom *)
  ¬ StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r exsm_sd_extra ∧
  (* another rule's data at the same step *)
  ¬ StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r (dc_sd lF) ∧
  ¬ StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r lv_sd ∧
  (* another destination at the D-DataConstructor step *)
  (∀ l', l' ≠ lc3 → ¬ StepMeta DD [] Θh St4 M4 exdr_E (EData Leaf lc3 []) Θh S4'' M4 (EVal (VLoc lc3)) (dc_sd l')) ∧
  (* another region at the D-LetRegion step *)
  (∀ Rf', Rf' ≠ Rfr → ¬ StepMeta DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB (<[Rfr := P]> exlv_Θ) exlv_S exlv_M
                          (region_rename Rr Rfr exlr_eN) (lr_sd Rr Rf')) ∧
  (* a strict subset of the D-Case picks *)
  ¬ StepMeta DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_Θ exca_S exca_M1 exca_r1
      (ca_sd [exca_Lf1; exca_Lf2]).
Proof.
  split_and!.
  - intros Lf' Hne Hm.
    destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_ls_meta) as [Heq|(L1 & L2 & H1 & _)];
      [|discriminate H1].
    apply (f_equal sd_atoms) in Heq. cbn in Heq. injection Heq as Heq. exact (Hne Heq).
  - intros Hm.
    destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_ls_meta) as [Heq|(L1 & L2 & H1 & _)];
      [|discriminate H1].
    apply (f_equal sd_atoms) in Heq. discriminate Heq.
  - intros Hm.
    destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_ls_meta) as [Heq|(L1 & L2 & H1 & _)];
      [|discriminate H1].
    apply (f_equal sd_bound) in Heq. discriminate Heq.
  - intros Hm.
    destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_ls_meta) as [Heq|(L1 & L2 & H1 & H2 & _)];
      [|apply (f_equal sd_bound) in H2; discriminate H2].
    apply (f_equal sd_bound) in Heq. discriminate Heq.
  - intros l' Hne Hm.
    destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_dc_meta) as [Heq|(L1 & L2 & H1 & _)];
      [|discriminate H1].
    apply (f_equal sd_wdest) in Heq. cbn in Heq. injection Heq as Heq. exact (Hne Heq).
  - intros Rf' Hne Hm.
    destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_lr_meta) as [Heq|(L1 & L2 & H1 & _)];
      [|discriminate H1].
    apply (f_equal sd_regions) in Heq. cbn in Heq. injection Heq as Heq. exact (Hne Heq).
  - intros Hm. destruct (step_meta_case DD [] _ _ _ _ _ _ _ _ _ _ Hm ltac:(by eexists _, _)) as (Lfs & Heq & Hp).
    apply (f_equal sd_atoms) in Heq. cbn in Heq. subst Lfs.
    pose proof (Permutation_length (exca_picks_unique _ Hp)) as Hl. cbn in Hl. discriminate Hl.
Qed.

(** ** 4. A nonempty inner context [E'] under a nonempty outer context [E_out]

    [let x : tT = (let z : tT = (let w : tT = □ in w) in letregion R_U : P in z) in L₂^{R₂}]
    around [exls_e]: [E_out = let x : tT = □ in L₂^{R₂}], [E' = let w : tT = □ in w].
    Step relation and [StepMeta] only (the whole expression is not typed). *)

Notation exsm_w := (MkVar 690).
Definition exsm_E' : Ctx := CLet exsm_w tT CHole (EVal (VVar exsm_w)).
Definition exsm_E : Ctx := ctx_comp exlc_Eout (CLet exlv_z tT exsm_E' exlc_e2).

Lemma exsm_freshE : FreshForTransition exls_Θ exlv_S exls_M exsm_E exls_e [] (NAtom LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|by apply exls_fresh_M in H as [? _]|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exsm_stepE : BasicStep DD [] exls_Θ exlv_S exls_M exsm_E exls_e exls_Θ exlv_S exls_M' exls_r.
Proof. rewrite <-exls_r_eq. apply D_Start; [reflexivity|exact zero_Tree|exact exsm_freshE]. Qed.

Lemma exsm_metaE : StepMeta DD [] exls_Θ exlv_S exls_M exsm_E exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree).
Proof. apply step_meta_of_ls; first [exact exsm_stepE|exact exsm_ls_of]. Qed.

Lemma exsm_renE : StepRenOf [] exls_Θ exlv_S exls_M exsm_E exls_e exls_Θ exls_M' exls_r (SR_atom LT LF).
Proof.
  split; [done|]. exists (MkPos RT []), (LStart RT Tree), exls_k, (cTree 0 0).
  split_and!; [reflexivity|reflexivity|reflexivity|exact exsm_freshE].
Qed.

Example exsm_contexts :
  exlc_Eout ≠ CHole ∧ exsm_E' ≠ CHole ∧ ctx_addr exsm_E = [0; 0; 0] ∧
  fill exsm_E exls_e =
    ELet exlv_x tT (ELet exlv_z tT (ELet exsm_w tT exls_e (EVal (VVar exsm_w))) exlc_e2) (EVal (VLoc exlv_l2)) ∧
  StepMeta DD [] exls_Θ exlv_S exls_M exsm_E exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree) ∧
  (* the same step, presented as [(E_out ∘ (let z = □ in e₂)) ∘ E'] *)
  StepMeta DD [] exls_Θ exlv_S exls_M (ctx_comp (ctx_comp exlc_Eout (CLet exlv_z tT CHole exlc_e2)) exsm_E') exls_e
    exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree) ∧
  (∀ sd, StepMeta DD [] exls_Θ exlv_S exls_M exsm_E exls_e exls_Θ exlv_S exls_M' exls_r sd →
     sd = ls_sd LT LF RT Tree ∧ sd_ren sd = sr_ren (SR_atom LT LF) ∧ sd_bound sd = Some (lF, LStart RT Tree) ∧
     sd_row sd = PR_Start LF RT ∧ FreshForTransition exls_Θ exlv_S exls_M exsm_E exls_e [] (NAtom LF)) ∧
  (* [L₂], named only by [E_out], is not the step's pick *)
  NAtom exlv_L2 ∈ expr_names (fill exsm_E exls_e) ∧ NAtom exlv_L2 ∉ expr_names exls_e ∧
  ¬ StepMeta DD [] exls_Θ exlv_S exls_M exsm_E exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT exlv_L2 RT Tree).
Proof.
  assert (Hctx : StepMeta DD [] exls_Θ exlv_S exls_M (ctx_comp (ctx_comp exlc_Eout (CLet exlv_z tT CHole exlc_e2)) exsm_E')
      exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree)).
  { apply (step_meta_ctx DD [] _ _ _ exlc_Eout exlv_z tT exsm_E' exlc_e2). exact exsm_metaE. }
  split_and!; [discriminate|discriminate|reflexivity|reflexivity|exact exsm_metaE|exact Hctx| |by_decide|by_decide|].
  - intros sd Hm.
    assert (Hsd : sd = ls_sd LT LF RT Tree).
    { destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_metaE) as [->|(L1 & L2 & _ & H2 & _)];
        [done|discriminate H2]. }
    pose proof (step_meta_ren DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_renE) as Hren.
    destruct (step_meta_fresh DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [Hfa _].
    assert (Hb : sd_bound sd = Some (lF, LStart RT Tree)) by (by rewrite Hsd).
    destruct (step_meta_row DD [] _ _ _ _ _ _ _ _ _ _ Hm) as [Hrow _].
    destruct (Hrow _ _ Hb) as (Hr & _).
    split_and!; try done. apply Hfa. rewrite Hsd. by apply elem_of_list_singleton.
  - intros Hm.
    destruct (step_meta_unique DD [] _ _ _ _ _ _ _ _ _ _ _ Hm exsm_metaE) as [Heq|(L1 & L2 & H1 & _)];
      [|discriminate H1].
    apply (f_equal sd_atoms) in Heq. cbn in Heq. discriminate Heq.
Qed.


(** ** 3. [le_carry_linked] at [exls_troot], the linked inner package at [rs_tree {R₂} exls_tstep]

    The inner contract is [SoCal.Examples.LERemoval]'s ([exle_ls_inner]: [Q'
    = {R₂}], [D₁⁻ = rs_tree {R₂} exls_tstep], at [E₃ = □ ∘ (let z = □ in
    k3)], target pair [(∅, U₂ ∪ {L₂^{R₂}})]); the inner package is
    [lem_preservation_ls] at it and the actual step [exls_step]: [C'' =
    C[L_f^{R_T} ↦ start R_T Tree]]. *)

Definition exsm_C1 : CEnv := <[lF := LStart RT Tree]> exls_C.

Lemma exsm_inner_hyps :
  PresHyps DD [] bN exls_Θ exlv_S exls_M exlv_E3 (rs_tree {[exlv_R2]} exls_tstep) exls_Droot exls_D0
    (exlv_Q ∪ {[exlv_R2]}) [0] exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2) ∅ exls_Utgt.
Proof. destruct exle_ls_inner as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H). exact H. Qed.

Lemma exsm_tgt1 : ∀ x : Loc, x ∈ (∅ : LocSet) → loc_atom x ≠ LT.
Proof. intros x Hx. by apply elem_of_empty in Hx. Qed.

Lemma exsm_tgt2 : ∀ Lf c, exls_M !! MkLoc Lf (MkPos RT []) = None →
  exls_M' = <[MkLoc Lf (MkPos RT []) := c]> exls_M → ∀ x : Loc, x ∈ (∅ : LocSet) → loc_atom x ≠ Lf.
Proof. intros Lf c _ _ x Hx. by apply elem_of_empty in Hx. Qed.

Lemma exsm_inner_pkg :
  ∃ N'' A''' D'',
    (∀ x, x ∈ N'' ↔ x ∈ exls_N ∨ ∃ π, PathsReg DD exls_Θ RT π ∧ x = MkLoc LF (MkPos RT π)) ∧
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exls_tstep)
      (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' exls_r exlv_E3 CHole (ls_sd LT LF RT Tree) exlv_Σ exsm_C1
      (<[RT := Started (fam_const DD Tree LF)]> (ac_A (rs_al {[exlv_R2]} exls_Ω))) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω))
      A''' ∅ D''.
Proof.
  destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exsm_inner_hyps exls_step
    exsm_tgt1 exsm_tgt2)
    as (Lf & c & N'' & A''' & D'' & _ & _ & _ & _ & HM & _ & _ & _ & HN'' & _ & _ & _ & _ & Hpkg).
  unfold exls_M' in HM. destruct (exls_pick_unique exls_M RT Lf LF c (cTree 0 0) exls_M_LF HM) as [-> ->].
  exists N'', A''', D''. split; [exact HN''|exact Hpkg].
Qed.

(** The value restriction on the continuation (supplied: it has no T-App node). *)
Lemma exsm_val : ∀ D2, subtree_at exls_troot [1] = Some D2 → TAppNoPred DD exsm_C1 exls_C D2.
Proof. intros D2 HD2. cbn in HD2. injection HD2 as <-. apply exlc_tk_noapp. Qed.

Definition exsm_D2w : rtree TLabel :=
  wk_tree (MkWk ∅ (exlv_Σ ∪ {[lr Lb]}) exsm_C1 ∅) (sr_tree (SR_atom LT LF) exls_Θ exls_tk).

Example exsm_carry :
  (* [Q'] nonempty and really restricting: [R₂]'s key leaves [A] *)
  exls_A !! exlv_R2 = Some Unstarted ∧ ac_A (rs_al {[exlv_R2]} exls_Ω) !! exlv_R2 = None ∧
  (* [C] really grows: the package's [C''] has the step's new key *)
  exls_C !! lF = None ∧ exsm_C1 !! lF = Some (LStart RT Tree) ∧ exls_C ⊆ exsm_C1 ∧
  (* the conclusion: the renaming is the step's, and is the package's *)
  StepRenOf [] exls_Θ exlv_S exls_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exls_M' exls_r
    (SR_atom LT LF) ∧
  sd_ren (ls_sd LT LF RT Tree) = sr_ren (SR_atom LT LF) ∧
  (* every added entry is the contracted letloc's own at the step's new key *)
  (∀ l le, exsm_C1 !! l = Some le → exls_C !! l = None →
     ∃ L e c, exls_e = ELetLoc (MkLoc L (loc_pos l)) le e ∧ exls_M !! l = None ∧ exls_M' = <[l := c]> exls_M ∧
       loc_atom l ∈ sd_atoms (ls_sd LT LF RT Tree)) ∧
  (* read at the one added key: [l = L_f^{R_T}], [le = start R_T Tree] the redex's, [L = L_T], [c = ⟨0⟩(⟨0⟩)] *)
  (∀ l le, exsm_C1 !! l = Some le → exls_C !! l = None →
     l = lF ∧ le = LStart RT Tree ∧ exls_e = ELetLoc (MkLoc LT (loc_pos l)) le exls_k ∧
     exls_M' = <[l := cTree 0 0]> exls_M) ∧
  (* the weakened, renamed continuation: valid, clause-complete, at [Σ ∪ {L_b}] and [C''], its root *)
  TValid DD [] exsm_D2w ∧ ClauseComplete exsm_D2w ∧
  tconcl exsm_D2w =
    JExp (MkEJ exls_Θ (MkTyCtx (<[exlv_z := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) exsm_C1) (sr_alctx (SR_atom LT LF) exls_Ω2)
      exlv_k3 tT (sr_alctx (SR_atom LT LF) exls_Ωd)) ∧
  MustAgree DD exsm_D2w (MkPos exlv_R2 []).
Proof.
  destruct exsm_inner_pkg as (N'' & A''' & D'' & _ & Hpkg).
  destruct (le_carry_linked DD [] DD_wf bN exls_Θ exlv_S exls_M CHole exlv_z tT CHole exls_e exlv_k3 exls_Θ exlv_S exls_M'
    exls_r ∅ exlv_Σ exls_C exls_Ω tT exls_Ωd exls_troot (b_atom bN) (b_reg bN) (ls_sd LT LF RT Tree)
    {[exlv_R2]} exls_tstep exls_Ω exls_Ω2 ∅ exls_Utgt exls_r exlv_Σ exsm_C1 _ N'' _ A''' ∅ D''
    exsm_ls_meta exls_valid_troot exls_cc_troot eq_refl exlc_ls_sb exlc_ls_gr eq_refl eq_refl Hpkg exsm_val)
    as (k & mid & D1' & D2 & Ωin' & O1' & Ω1 & Ωo2 & Hk & Hren & Hbound & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hrest).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_ls_ren) as ->.
  unfold exls_troot in HD. injection HD; intros; subst mid D1' D2.
  unfold exls_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exls_tk in *.
  destruct Hrest as (Hv & Hcc & Hc & _ & _ & _ & HMA & _).
  assert (HC1 : exsm_C1 !! lF = Some (LStart RT Tree)) by (unfold exsm_C1; by rewrite lookup_insert).
  split_and!.
  - reflexivity.
  - cbn [rs_al ac_A]. rewrite a_drop_lookup, decide_True by set_solver. reflexivity.
  - exact exlc_C_lF.
  - exact HC1.
  - unfold exsm_C1. by apply insert_subseteq, exlc_C_lF.
  - exact Hk.
  - exact Hren.
  - exact Hbound.
  - intros l le H1 H2. destruct (Hbound l le H1 H2) as (L & e & c & He & HM0 & HM' & _).
    assert (Hl : l = lF).
    { unfold exls_M' in HM'. exact (eq_sym (insert_fresh_eq exls_M lF l _ _ exls_M_LF HM0 HM')). }
    subst l. unfold exls_e in He. injection He as <- <- <-.
    unfold exls_M' in HM'. destruct (exls_pick_unique exls_M RT LF LF c (cTree 0 0) exls_M_LF HM') as [_ ->].
    split_and!; reflexivity.
  - exact Hv.
  - exact Hcc.
  - refine (eq_trans Hc _). reflexivity.
  - apply HMA. exists (MkPos exlv_R2 []). split; [reflexivity|exact exlc_ma_tk].
Qed.

(** ** 5. The pending-update row through the restriction: [PR_Start L_f R_T]

    rp:pending of the same inner package, read at the restricted first
    premise's focus ([ctx_addr □ = ε]), transferred to the original first
    premise [exls_tstep] at [0 :: ctx_addr □] in the T-Let [exls_troot]. *)

Lemma exsm_rpa_concl DD0 FD0 b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'' :
  ReductPackageAt DD0 FD0 b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'' →
  tconcl D'' = JExp (MkEJ Θ'' (MkTyCtx (tc_G (ej_ty J)) Σ'' C'') (MkAlCtx A'' N'' U'') e'' (rn_lty (sd_ren sd) (ej_t J))
    (MkAlCtx A''' (rn_locset (sd_ren sd) (ac_N (ej_out J))) (rn_locset (sd_ren sd) (ac_U (ej_out J)) ∪ V))).
Proof. unfold ReductPackageAt. cbv zeta. intros H. decompose [and] H. assumption. Qed.

Example exsm_pending :
  sd_row (ls_sd LT LF RT Tree) = PR_Start LF RT ∧
  ctx_addr (CLet exlv_z tT CHole exlv_k3) = 0 :: ctx_addr CHole ∧
  subtree_at exls_troot (ctx_addr (CLet exlv_z tT CHole exlv_k3)) = Some exls_tstep ∧
  ∃ N'' D'' jB'',
    tconcl D'' = JExp jB'' ∧ ac_N (ej_in jB'') = N'' ∧
    (* the row at the original first premise, and at its restriction *)
    PendUp DD (PR_Start LF RT) exls_tstep N'' ∧ PendUp DD (PR_Start LF RT) (rs_tree {[exlv_R2]} exls_tstep) N'' ∧
    (* read concretely: [N'' = N ∪ {L_f^{R_T.π} | π ∈ paths(Tree)}] *)
    lP ∈ N'' ∧ lF ∈ N'' ∧ lFN ∈ N'' ∧ lT ∉ N'' ∧ ac_N exls_Ω = {[lP]}.
Proof.
  destruct exsm_inner_pkg as (N'' & A''' & D'' & _ & Hpkg).
  pose proof (exsm_rpa_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hcon.
  destruct (le_pending_transfer DD [] bN (rlabel exls_troot) exls_tstep exls_tk {[exlv_R2]} _ ∅ exls_Utgt exlv_S exls_M
    exls_Θ exlv_S exls_M' exls_r (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exlv_z tT CHole exlv_k3
    (ls_sd LT LF RT Tree) _ _ _ _ _ _ _ D'' (rs_tree {[exlv_R2]} exls_tstep) D'' _ Hpkg eq_refl eq_refl Hcon)
    as (u & Hu & Hrs & Haddr & Hp & HpR).
  cbn in Hu. injection Hu as <-.
  assert (HN : ∀ x, x ∈ N'' ↔ x ∈ exls_N ∨ ∃ π, PathsReg DD exls_Θ RT π ∧ x = MkLoc LF (MkPos RT π)).
  { destruct Hp as (j & Hj & Hx). cbn in Hj. injection Hj as <-. exact Hx. }
  split_and!; [reflexivity|reflexivity|reflexivity|].
  eexists N'', D'', _. split_and!; [exact Hcon|reflexivity|exact Hp|exact HpR| | | | |reflexivity].
  - apply HN. left. unfold exls_N. set_solver.
  - apply HN. right. exists []. split; [apply exls_paths_T; by left|done].
  - apply HN. right. exists [κN1]. split; [apply exls_paths_T; by right|done].
  - intros Hx. apply HN in Hx as [Hx|(π & _ & Hx)]; [unfold exls_N in Hx; apply elem_of_singleton in Hx; discriminate Hx|].
    injection Hx as Hx. discriminate Hx.
Qed.


(** ** 4, continued. An outer context at [le_carry_linked], with [Q' = {R₂}]

    A new typed root [let x : tT = (let z : tT = exls_e in k3) in x]
    ([exsm_Droot], the T-Let [exls_troot] its first premise, a T-Var its
    continuation), [E_out = let x : tT = □ in x]. The contract at the T-Let
    ([exsm_hyps_outer], [Q = ∅], [p = [0]]) goes one link deeper by
    [le_inner_hyps] ([Q' = {R₂}], [D₁⁻ = rs_tree {R₂} exls_tstep], at
    [E_out ∘ (let z = □ in k3)], [p = [0; 0]]); the inner package is
    [lem_preservation_ls] there, at the actual step under the two-link
    context; [le_carry_linked] is applied with [E_out ≠ □]. [E' = □]. *)

Notation exsm_x := (MkVar 691).
Definition exsm_Eo : Ctx := CLet exsm_x tT CHole (EVal (VVar exsm_x)).
Definition exsm_tx : rtree TLabel :=
  leaf RVar (MkEJ exls_Θ (MkTyCtx (<[exsm_x := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) exls_C) exls_Ωd (EVal (VVar exsm_x)) tT
    exls_Ωd).
Definition exsm_Droot : rtree TLabel :=
  RNode (MkTLabel (RLet exls_Ωd)
    (JExp (MkEJ exls_Θ exls_G exls_Ω (ELet exsm_x tT exle_e (EVal (VVar exsm_x))) tT exls_Ωd))) [exls_troot; exsm_tx].

Lemma exsm_valid_tx : TValid DD [] exsm_tx.
Proof. unfold exsm_tx. exlv_var. Qed.

Lemma exsm_valid_Droot : TValid DD [] exsm_Droot.
Proof.
  unfold exsm_Droot, exls_G. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exls_valid_troot|exact exsm_valid_tx|eprem|eprem].
Qed.

Lemma exsm_cc_Droot : ClauseComplete exsm_Droot.
Proof.
  unfold exsm_Droot, exsm_tx, exls_troot, exls_tstep, exls_tlet1, exls_tlet2, exls_tleaf, exls_tmkp, exls_tval, exls_tk,
    exls_tlk, exls_tdata, leaf. exlv_cc_tac.
Qed.

Theorem exsm_hyps_outer :
  PresHyps DD [] bN exls_Θ exlv_S exls_M exsm_Eo exls_troot exsm_Droot exls_troot ∅ [0]
    exls_G exls_Ω exle_e tT exls_Ωd ∅ exls_Utgt.
Proof.
  constructor.
  - reflexivity.
  - exact exls_valid_troot.
  - split_and!; [exact exls_wlog|exact DD_wf|exact exls_swf|apply exls_adequate, exle_adq_e].
  - split; [set_solver|].
    intros l Hl. unfold exls_Utgt, exls_U2, exls_U1, exlv_U in Hl. set_unfold in Hl.
    by destruct Hl as [[[->| ->]| ->]| ->].
  - apply exls_grounded; by_decide.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - split_and!.
    + unfold exsm_Droot. cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
    + reflexivity.
    + apply restriction_empty; [exact exls_valid_troot|by eexists].
    + eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
      intros l Hl. cbn in Hl. unfold exls_U2, exls_U1, exlv_U in Hl. set_unfold in Hl.
      by destruct Hl as [[[->| ->]| ->]| ->].
  - exact exsm_valid_Droot.
  - eexists _, _, _, _. split; [reflexivity|]. exact exls_sort_A.
  - exact exsm_cc_Droot.
  - exact exls_mwf.
Qed.

Lemma exsm_inner_outer :
  ∃ D01 Qo po, subtree_at exsm_Droot po = Some D01 ∧ po = [0; 0] ∧ Qo = ∅ ∪ {[exlv_R2]} ∧
    PresHyps DD [] bN exls_Θ exlv_S exls_M (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3))
      (rs_tree {[exlv_R2]} exls_tstep) exsm_Droot D01 Qo po exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT
      (rs_al {[exlv_R2]} exls_Ω2) ∅ exls_Utgt.
Proof.
  destruct (le_inner_hyps exsm_hyps_outer) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & _ & _ & _ & Hsub & _ & _ & Hph).
  rewrite exle_Q_ls in Hph.
  unfold exls_troot in HD. injection HD; intros; subst k0 k1 mid.
  cbn in Hc0. injection Hc0; intros; subst A0 O0.
  exists D01, (∅ ∪ {[exlv_R2]}), ([0] ++ [0]). split_and!; [exact Hsub|reflexivity|reflexivity|exact Hph].
Qed.

Lemma exsm_freshO :
  FreshForTransition exls_Θ exlv_S exls_M (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3)) exls_e [] (NAtom LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|by apply exls_fresh_M in H as [? _]|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exsm_stepO :
  BasicStep DD [] exls_Θ exlv_S exls_M (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exlv_S exls_M'
    exls_r.
Proof. rewrite <-exls_r_eq. apply D_Start; [reflexivity|exact zero_Tree|exact exsm_freshO]. Qed.

Lemma exsm_metaO :
  StepMeta DD [] exls_Θ exlv_S exls_M (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exlv_S exls_M'
    exls_r (ls_sd LT LF RT Tree).
Proof. apply step_meta_of_ls; first [exact exsm_stepO|exact exsm_ls_of]. Qed.

Lemma exsm_renO :
  StepRenOf [] exls_Θ exlv_S exls_M (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exls_M' exls_r
    (SR_atom LT LF).
Proof.
  split; [done|]. exists (MkPos RT []), (LStart RT Tree), exls_k, (cTree 0 0).
  split_and!; [reflexivity|reflexivity|reflexivity|exact exsm_freshO].
Qed.

Lemma exsm_outer_pkg :
  ∃ N'' A''' D'',
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exls_tstep)
      (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' exls_r (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3)) CHole (ls_sd LT LF RT Tree)
      exlv_Σ exsm_C1 (<[RT := Started (fam_const DD Tree LF)]> (ac_A (rs_al {[exlv_R2]} exls_Ω))) N''
      (ac_U (rs_al {[exlv_R2]} exls_Ω)) A''' ∅ D''.
Proof.
  destruct exsm_inner_outer as (D01 & Qo & po & _ & _ & _ & H).
  destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H exsm_stepO exsm_tgt1 exsm_tgt2)
    as (Lf & c & N'' & A''' & D'' & _ & _ & _ & _ & HM & _ & _ & _ & _ & _ & _ & _ & _ & Hpkg).
  unfold exls_M' in HM. destruct (exls_pick_unique exls_M RT Lf LF c (cTree 0 0) exls_M_LF HM) as [-> ->].
  exists N'', A''', D''. exact Hpkg.
Qed.

Lemma exsm_grO :
  Grounded (MkTyCtx ∅ exlv_Σ exls_C) exls_Ω exls_M (fill exsm_Eo (ELet exlv_z tT (fill CHole exls_e) exlv_k3)) [].
Proof. apply exls_grounded; by_decide. Qed.

Example exsm_carry_outer :
  exsm_Eo ≠ CHole ∧ TValid DD [] exsm_Droot ∧ ClauseComplete exsm_Droot ∧
  subtree_at exsm_Droot [0] = Some exls_troot ∧ subtree_at exsm_Droot [0; 0] = Some exls_tstep ∧
  fill exsm_Eo exle_e = ELet exsm_x tT (ELet exlv_z tT exls_e exlv_k3) (EVal (VVar exsm_x)) ∧
  ac_A (rs_al {[exlv_R2]} exls_Ω) !! exlv_R2 = None ∧
  sd_ren (ls_sd LT LF RT Tree) = sr_ren (SR_atom LT LF) ∧
  (∀ l le, exsm_C1 !! l = Some le → exls_C !! l = None →
     l = lF ∧ le = LStart RT Tree ∧ exls_e = ELetLoc (MkLoc LT (loc_pos l)) le exls_k) ∧
  TValid DD [] exsm_D2w ∧ ClauseComplete exsm_D2w ∧
  tconcl exsm_D2w =
    JExp (MkEJ exls_Θ (MkTyCtx (<[exlv_z := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) exsm_C1) (sr_alctx (SR_atom LT LF) exls_Ω2)
      exlv_k3 tT (sr_alctx (SR_atom LT LF) exls_Ωd)).
Proof.
  destruct exsm_outer_pkg as (N'' & A''' & D'' & Hpkg).
  destruct (le_carry_linked DD [] DD_wf bN exls_Θ exlv_S exls_M exsm_Eo exlv_z tT CHole exls_e exlv_k3 exls_Θ exlv_S
    exls_M' exls_r ∅ exlv_Σ exls_C exls_Ω tT exls_Ωd exls_troot (b_atom bN) (b_reg bN) (ls_sd LT LF RT Tree)
    {[exlv_R2]} exls_tstep exls_Ω exls_Ω2 ∅ exls_Utgt exls_r exlv_Σ exsm_C1 _ N'' _ A''' ∅ D''
    exsm_metaO exls_valid_troot exls_cc_troot eq_refl exlc_ls_sb exsm_grO eq_refl eq_refl Hpkg exsm_val)
    as (k & mid & D1' & D2 & Ωin' & O1' & Ω1 & Ωo2 & Hk & Hren & Hbound & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hrest).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exsm_renO) as ->.
  unfold exls_troot in HD. injection HD; intros; subst mid D1' D2.
  unfold exls_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exls_tk in *.
  destruct Hrest as (Hv & Hcc & Hc & _).
  split_and!.
  - discriminate.
  - exact exsm_valid_Droot.
  - exact exsm_cc_Droot.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn [rs_al ac_A]. rewrite a_drop_lookup, decide_True by set_solver. reflexivity.
  - exact Hren.
  - intros l le H1 H2. destruct (Hbound l le H1 H2) as (L & e & c & He & HM0 & HM' & _).
    assert (Hl : l = lF).
    { unfold exls_M' in HM'. exact (eq_sym (insert_fresh_eq exls_M lF l _ _ exls_M_LF HM0 HM')). }
    subst l. unfold exls_e in He. injection He as <- <- <-. split_and!; reflexivity.
  - exact Hv.
  - exact Hcc.
  - refine (eq_trans Hc _). reflexivity.
Qed.
