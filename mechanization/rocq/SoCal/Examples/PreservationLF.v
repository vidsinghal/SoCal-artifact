(** * lem:preservation-lf: examples

    Three typed instances, each run through [lem_preservation_lf] at an
    actual D-LetLoc-Advance-Field [BasicStep], every [PresHyps] field
    discharged (no [CfgWF] is assumed). Labels: "complete theorem
    application" means the conclusion is read off [lem_preservation_lf] (or
    its corollaries [lem_preservation_lf_package], [lf_focus]) applied to
    that step; "complete theorem hypotheses" means [PresHyps] and the step
    are exhibited and read directly; "component lemma" means a lemma the
    theorem's proof uses, applied at a concrete state. The theorem's own
    witnesses [c], [c_K], [g] are identified by resolution functionality and
    lem:vwf-fun (1), its [L_f] by the post-[M] ([pick_unique]).

    Section 1 (the nested field, [ρB = R_o.(MkBox,1)]): the redex
    [letloc Lc1^ρB = advanceField L_o^ρB (Node,1) P@L_o^{ρB.(Node,1)} in eT],
    its continuation [Examples.AdvanceClaimBelow]'s [tT5]. Pre-state
    [Θ = Θh], [S = StT = [ρB.(Node,1)[0] ↦ MkP, R_o.(MkBox,2)[0] ↦ MkP]],
    [M = M₀ = {L_o^{R_o} ↦ ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)}], [Σ = U = {L_o^{ρB.(Node,1)}, L_o^{R_o.(MkBox,2)}}],
    [C = ∅], [A = ABc] ([L_o] constant on [Box]), [N = {L_o^{R_o}, L_o^ρB}]
    ([exlf_storewfC], all fourteen clauses proved here), restored at [R_x]
    and placed under [Examples.PreservationLT]'s
    [E₃ = let z : Box@L_o^{R_o} = □ in letloc L₂^{R_x} = start R_x P in …]
    with [Q = {R₉}], [p = [0]], [N_tgt = {L₂^{R_x}}]. The step picks
    [L_f = exlf_LF], [c = ⟨0⟩(⟨0⟩)], [c_K = ⟨0⟩], [g = ⟨1⟩].

    Section 2 (the two [MkBox] fields at [R_o.ε]): [letloc L1x = advanceField
    L_o^{R_o} (MkBox,1) Tree@L_o^ρB in letloc L2x = advanceField L1x^{R_o}
    (MkBox,2) P@L_o^{R_o.(MkBox,2)} in MkBox …], the constructor node
    [Examples.ConstructorClaimBelow]'s [tK], store [St5] (a [Leaf] at
    [ρB[0]], [MkP] at [R_o.(MkBox,2)[0]]), [D_step = D_root], [E = □],
    [Q = ∅], [N_tgt = ∅]. First step: [M₀], [C = ∅], [A = ABc],
    [N = {L_o^{R_o}}] ([exlf_storewfA], proved here); [c = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)],
    [c_K = ⟨0⟩(⟨0⟩)], [g = ⟨1⟩(⟨0⟩)]. Second step: [M = M₀[L1x^{R_o} ↦ c[(MkBox,1) := g]]],
    the first step's own replacement, [C = {L1x^{R_o} ↦ advanceField …}],
    [A = ABp1], [N = {L_o^{R_o}, L1x^{R_o}}], its store well-formedness by
    [storewf_field] from the first pre-state's; [c = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨0⟩)],
    [c_K = ⟨0⟩], [g = ⟨1⟩].

    - [exlf_nested_main] (complete theorem application; items 1, 3, 5, 6,
      7): the field [(Node,1)] (item 1) at [pos_path ρB = [(MkBox,1)] ≠ []]
      (item 3). [g = ⟨1⟩ ≠ c_K = ⟨0⟩], [c[(Node,1) := g] = ⟨0⟩(⟨1⟩)] with
      root index [0] kept ([field_root_idx], [field_proj_in]), the
      theorem's [EndOf(L_o^{ρB.(Node,1)}) = g] (item 5; [Tree] has no other
      projection). The new key resolves exactly at [ρB ↦ ⟨0⟩(⟨1⟩)] and
      [ρB.(Node,1) ↦ ⟨1⟩] ([field_mres_new]); every other resolution is
      [M]'s ([field_mres_old]), [M(L_o^ρB)] in particular is still
      [⟨0⟩(⟨0⟩)]; allocated positions do not move
      ([lem_allocpos_step_field]). [A''] is the point update at [ρB] (up to
      [AEnvEq]): it observes [L_f] at [ρB], where [A] observed [L_o^ρB];
      the strict descendant [ρB.(Node,1)] keeps its old observation
      [L_o^{ρB.(Node,1)}] in [A''] and does not observe [L_f] — unlike
      Advance-Tags' override on [Desc(R_o, (MkBox,1))]
      ([Examples.PreservationLT]'s [exlt_main], where [A''] observes [L_f]
      at [ρB.(Node,1)]); every observation of [A''] off [ρB] is [A]'s
      ([point_obs_old]). [N'' = N ∪ {L_f^ρB}] holds no position beneath
      [ρB]. Discharge: [ρN_tgt = N_tgt ∋ L₂^{R_x}], rp:settled gives
      [N'' ∩ N_tgt = ∅], both nonempty (item 6), at the rooted node with
      [Q ≠ ∅] under [E₃ ≠ □] (item 7).
    - [exlf_nested_focus] (complete theorem application of
      [lem_preservation_lf_package] and [lf_focus]; items 3, 6, 7): the
      existential package and the reduct derivation's focused node with
      D-LetLoc-Advance-Field's row [PR_Field L_f ρB] at [D_step], the step
      data pinned by [FieldStepOf_step] and [FieldStepOf_unique].
    - [exlf_nested_rooted] (complete theorem hypotheses; item 7): [Q ≠ ∅],
      [E₃ ≠ □], [R₉] restored at the root's input only, [R_x] unstarted at
      [D_step] and absent from [exlf_tC]'s own input; [N_tgt] is the input
      pending set of the continuation's T-Let, the root's own output
      pending set is [∅]; [PresHyps] and the step.
    - [exlf_box1_main] (complete theorem application; items 1, 4, 5): the
      field [(MkBox,1)] (item 1), whose type [Tree] has the further path
      [(Node,1)] (item 4). [g = ⟨1⟩(⟨0⟩) ≠ c_K = ⟨0⟩(⟨0⟩)],
      [c[(MkBox,1) := g] = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨0⟩)]: root index [0] kept, the
      other field's projection [(MkBox,2) ↦ ⟨0⟩] kept ([field_proj_out],
      [field_root_out]), the nested [(MkBox,1)(Node,1)] read from [g]; the
      new key resolves along the four paths of [Box]. [A''] observes [L_f]
      at [R_o.ε] and keeps [L_o] at [ρB], [ρB.(Node,1)] and
      [R_o.(MkBox,2)], all strict descendants (item 5's preservation, the
      descendant check again).
    - [exlf_box2_main] (complete theorem application; items 2, 5): the
      later field [(MkBox,2)] after [(MkBox,1)]'s replacement, its argument
      [L1x^{R_o}] bound in [C] by the earlier [advanceField] and resolved
      to that replacement in [M]; the field chain runs through the earlier
      link. [g = ⟨1⟩ ≠ c_K = ⟨0⟩], [c[(MkBox,2) := g] = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]:
      the earlier replacement [(MkBox,1) ↦ ⟨1⟩(⟨0⟩)] survives, root index
      kept. [A''] observes [L_f] at [R_o.ε] where [A] observed [L1x]; the
      reduct is [MkBox …] itself ([L2x] occurs only in the data rule's
      label).
    - [exlf_box1_components] (component lemmas [lf_inversion], [lf_typing],
      [grounded_lf] at the first [MkBox] step; items 1, 4): the
      continuation premise is [exlf_tK2] at [A]'s point update, the exact
      reduct is typed at [L_f], and containment holds at the reduct.
    - [exlf_box_field_values] (component lemmas [field_value_mres],
      [field_endof], [lem_allocpos_step_field]; item 2): the field value at
      [j = 1] (chain without link) and [j = 2] (the link names
      [L_0^{R_o}], resolved by realization), and their end cursors.

    Gaps.
    - Items 6 and 7 are covered at the nested step only. The two [MkBox]
      steps are rooted at themselves ([E = □], [Q = ∅], [N_tgt = ∅]); their
      [N] and [N''] are nonempty but discharge is then vacuous on the
      target side.
    - Items 2 and 3 are not combined, nor items 3 and 4: at Foundations'
      [DD] the only factored field strictly below a region root is
      [(Node,1)] of [Tree] (index 1, type [P] without a path); [Box]'s
      fields stand at region roots only.
    - The second [MkBox] step's pre-state is the first step's post-state
      with the fresh atom named [L1x] rather than the theorem's pick
      [exlf_LFa] (the continuation's derivation [exlf_tK2] is stated at
      [L1x]); it is not literally [exlf_box1_main]'s reduct.

    Not exercised: [lf_package_cfg] (no [CfgWF] instance is built). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Results.Traversal Results.VWFMeta Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Admission
  Results.Admission Dynamic Results.Dynamic Rename Results.Rename Results.Adequacy StoreWF Results.StoreWF Alloc
  Results.Alloc Resolve Results.Resolve Chains Results.Chains Results.Descent Package Results.Restriction
  Results.InertRestore Results.InertWeaken Results.Rooted Prepare Results.Prepare Results.PreservationLV AtomMap
  Results.AtomMap Results.MapFresh Results.LSBridge Results.PreservationLS Results.LFBridge Results.StoreField
  Results.PreservationLF
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.ClaimDescends Examples.EntryFollows Examples.ClaimBelowWrapper Examples.AdvanceClaimBelow
  Examples.ConstructorClaimBelow
  Examples.PreservationLT.
From SoCal Require Examples.MaxStamp.

Module MSx := Examples.MaxStamp.

(** ** 1. The nested field: [advanceField L_o^ρB (Node,1) P@L_o^{ρB.(Node,1)}] at [ρB = R_o.(MkBox,1)] *)

Notation exlf_LF := (MkAtom 470).
Notation exlf_lF := (MkLoc exlf_LF ρB).

Definition exlf_NC : LocSet := {[lo0; lout]}.
Definition exlf_ΩC : AlCtx := MkAlCtx ABc exlf_NC UT.
Definition exlf_eC : Expr := ELetLoc lc1 (LAdvField lout Node 1 (MkLTy P loutN)) eT.
Definition exlf_tC : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ∅ ΣT ∅) exlf_ΩC exlf_eC tBx ΩBe))) [tT5].

Lemma exlf_fresh_tC : FreshCtx (NAtom Lc1) (MkTyCtx ∅ ΣT ∅) exlf_ΩC.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exlf_ΩC].
  split_and!; [apply Fresh_tenv_iff; intros ? ? Hx; done|fresh_set_T|apply Fresh_cenv_iff; intros ? ? Hx; done
    |by apply AFresh_atom_const| |fresh_set_T].
  apply Fresh_locset_iff. intros x Hx. unfold exlf_NC in Hx. set_unfold in Hx.
  destruct Hx as [-> | ->]; by_decide.
Qed.

Lemma exlf_valid_tC : TValid DD [] exlf_tC.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold exlf_NC. set_solver.
    + unfold ΣT. set_solver.
    + unfold UT. set_solver.
    + apply tof_Node_1.
    + by apply FieldChain_one.
    + apply exlf_fresh_tC.
    + set_solver.
    + done.
  - exists tT5. split_and!; [done|apply valid_tT5|]. simpl. split_and!; try done.
Qed.

Lemma exlf_cc_tC : ClauseComplete exlf_tC.
Proof. apply ClauseComplete_node. split; [intros ? Hn; discriminate Hn|]. apply Forall_cons_2; [exact cc_tT5|done]. Qed.

(** *** The location map before either field step, shared by sections 1 and 2 *)

Definition exlf_M0 : MEnv := {[lo0 := cBox 0 0 0 0]}.

Lemma exlf_M0_res_lo0 : MRes DD Θh exlf_M0 lo0 (cBox 0 0 0 0).
Proof. apply (MRes_at _ _ _ _ _ Box Box); [reflexivity|reflexivity|constructor]. Qed.
Lemma exlf_M0_res_lout : MRes DD Θh exlf_M0 lout (cTree 0 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply PathOf_Box_B1|reflexivity]. Qed.
Lemma exlf_M0_res_loutN : MRes DD Θh exlf_M0 loutN (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.
Lemma exlf_M0_res_lpB : MRes DD Θh exlf_M0 lpB (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.

Lemma exlf_M0_unique : MAtomsUnique exlf_M0.
Proof. atoms_unique exlf_M0. Qed.

Lemma exlf_M0_wf : MWF DD Θh exlf_M0.
Proof.
  split; [|exact exlf_M0_unique]. intros l c Hl. unfold exlf_M0 in Hl. map_cases Hl.
  eexists _, _. split_and!; [reflexivity|constructor|apply cBox_IsCursor].
Qed.

Lemma exlf_M0_keys l c : exlf_M0 !! l = Some c → pos_region (loc_pos l) = Ro.
Proof. intros Hl. unfold exlf_M0 in Hl. map_cases Hl; reflexivity. Qed.

Lemma exlf_AOfSort_ABc : AOfSort DD Θh ABc.
Proof.
  intros R' f Hf. unfold ABc in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists Box. split; [reflexivity|]. intros π. unfold fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists. by destruct H'.
Qed.

Lemma exlf_obs0_cases R π E :
  Observe DD Θh ABc R π (OLoc E) →
  (R = Ro ∧ π = [] ∧ E = lo0) ∨ (R = Ro ∧ π = [κB1] ∧ E = lout) ∨ (R = Ro ∧ π = [κB1; κN1] ∧ E = loutN) ∨
  (R = Ro ∧ π = [κB2] ∧ E = lpB).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - unfold ABc in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold ABc in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θh in HΘ. rewrite lookup_insert_ne, lookup_insert_ne, lookup_singleton in HΘ by done. injection HΘ as <-.
    injection HE as ->. apply paths_Box in Hp as [->|[->|[->| ->]]]; [left|right; left|right; right; left|right; right; right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

(** An observation of [ABc] is [L_o] at its own position. *)
Lemma exlf_obs0_self R π E : Observe DD Θh ABc R π (OLoc E) → E = MkLoc Lo (MkPos R π).
Proof.
  intros HO. destruct (exlf_obs0_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
    reflexivity.
Qed.

(** *** Store well-formedness before the nested field step: [StT], [N = {L_o^{R_o}, L_o^ρB}] *)

Lemma exlf_wlogC : WLog (AllocPos DD Θh exlf_M0) StT.
Proof.
  apply (MSx.wlog_root _ exlf_M0 Lo Ro Box (cBox 0 0 0 0));
    [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|exact StT_wo].
Qed.

Lemma exlf_NC_res l c : l ∈ exlf_NC → MRes DD Θh exlf_M0 l c →
  (l = lo0 ∧ c = cBox 0 0 0 0) ∨ (l = lout ∧ c = cTree 0 0).
Proof.
  intros Hn Hc. unfold exlf_NC in Hn. set_unfold in Hn. destruct Hn as [-> | ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ exlf_M0_unique Hc exlf_M0_res_lo0).
  - right. split; [done|]. exact (MRes_functional _ _ _ _ exlf_M0_unique Hc exlf_M0_res_lout).
Qed.

Lemma exlf_lo0_NC : lo0 ∈ exlf_NC.
Proof. unfold exlf_NC. set_solver. Qed.
Lemma exlf_lout_NC : lout ∈ exlf_NC.
Proof. unfold exlf_NC. set_solver. Qed.
Lemma exlf_loutN_NC : loutN ∉ exlf_NC.
Proof. unfold exlf_NC. set_unfold. by intros [Hx|Hx]. Qed.
Lemma exlf_lpB_NC : lpB ∉ exlf_NC.
Proof. unfold exlf_NC. set_unfold. by intros [Hx|Hx]. Qed.

Definition exlf_msC : list MSx.mem :=
  [MSx.Mem loutN (cP 0) P (cP 1) (tmkp pBN 0); MSx.Mem lpB (cP 0) P (cP 1) (tmkp pB2 0)].

Lemma exlf_msC_locs : MSx.locs exlf_msC = UT.
Proof. unfold MSx.locs, UT. simpl. set_solver. Qed.

Lemma exlf_msC_ok : Forall (MSx.MemOK Θh StT exlf_M0) exlf_msC.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]].
  - split_and!; [exact exlf_M0_res_loutN|tyat|apply mkp_valid; tag1|reflexivity].
  - split_and!; [exact exlf_M0_res_lpB|tyat|apply mkp_valid; tag1|reflexivity].
Qed.

Lemma exlf_boundC_cases lx c :
  lx ∈ exlf_NC ∪ UT → MemBoundary DD Θh StT exlf_M0 exlf_NC UT lx c →
  (lx = lo0 ∧ c = cBox 0 0 0 0) ∨ (lx = lout ∧ c = cTree 0 0) ∨ (lx = loutN ∧ c = cP 1) ∨ (lx = lpB ∧ c = cP 1).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - destruct (exlf_NC_res _ _ Hn Hc) as [H|H]; tauto.
  - rewrite <-exlf_msC_locs in Hu. destruct (MSx.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MSx.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) exlf_msC_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf exlf_M0_unique He He').
    unfold exlf_msC in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma exlf_FrontC_cases E cf :
  (E = lo0 ∨ E = lout ∨ E = loutN ∨ E = lpB) → Front DD Θh StT exlf_M0 exlf_NC E cf →
  (E = lo0 ∧ cf = cBox 0 0 0 0) ∨ (E = lout ∧ cf = cTree 0 0) ∨ (E = loutN ∧ cf = cP 1) ∨ (E = lpB ∧ cf = cP 1).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->|[->|[->| ->]]].
    + exfalso. exact (Hn exlf_lo0_NC).
    + exfalso. exact (Hn exlf_lout_NC).
    + right; right; left. split; [done|]. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_loutN) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf StT_wo Hv vwfT_loutN).
    + right; right; right. split; [done|]. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lpB) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf StT_wo Hv vwfT_lpB).
  - destruct HE as [->|[->|[->| ->]]].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lo0).
    + right; left. split; [done|]. exact (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lout).
    + exfalso. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_loutN) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (exlf_loutN_NC HN)|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwfT_loutN].
    + exfalso. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lpB) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (exlf_lpB_NC HN)|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwfT_lpB].
Qed.

Lemma exlf_completeC : Complete DD Θh StT exlf_M0 ΣT.
Proof.
  intros l Hl. unfold ΣT in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cP 0). split; [exact exlf_M0_res_loutN|]. exists P, (cP 1). split; [tyat|exact vwfT_loutN].
  - exists (cP 0). split; [exact exlf_M0_res_lpB|]. exists P, (cP 1). split; [tyat|exact vwfT_lpB].
Qed.

Lemma exlf_creal_empty S : CReal DD Θh S ∅ exlf_M0.
Proof. intros l le Hl. by rewrite lookup_empty in Hl. Qed.

Lemma exlf_allocwfC : AllocWF DD Θh StT exlf_M0 ABc exlf_NC.
Proof.
  split.
  - intros R HR. unfold ABc in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO.
    destruct (exlf_obs0_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]].
    + exists (cBox 0 0 0 0), Box. split_and!; [exact exlf_M0_res_lo0|tyat| |].
      * intros Hn. exfalso. exact (Hn exlf_lo0_NC).
      * intros _. unfold EntryPending. by_decide.
    + exists (cTree 0 0), Tree. split_and!; [exact exlf_M0_res_lout|tyat| |].
      * intros Hn. exfalso. exact (Hn exlf_lout_NC).
      * intros _. unfold EntryPending. by_decide.
    + exists (cP 0), P. split_and!; [exact exlf_M0_res_loutN|tyat| |].
      * intros _. left. exists (cP 1). exact vwfT_loutN.
      * intros Hn. exfalso. exact (exlf_loutN_NC Hn).
    + exists (cP 0), P. split_and!; [exact exlf_M0_res_lpB|tyat| |].
      * intros _. left. exists (cP 1). exact vwfT_lpB.
      * intros Hn. exfalso. exact (exlf_lpB_NC Hn).
Qed.

Lemma exlf_nurseryC : Nursery DD Θh StT exlf_M0 exlf_NC.
Proof.
  intros l Hl. unfold exlf_NC in Hl. set_unfold in Hl. destruct Hl as [-> | ->].
  - exists (cBox 0 0 0 0). split; [apply exlf_M0_res_lo0|rewrite written_at_spec; by_decide].
  - exists (cTree 0 0). split; [apply exlf_M0_res_lout|rewrite written_at_spec; by_decide].
Qed.

Lemma exlf_walk_cover_orderC :
  ClaimsWalk DD Θh StT exlf_M0 UT ∧ ClaimsCover DD Θh StT exlf_M0 UT ∧ NodeOrder DD Θh StT exlf_M0 UT.
Proof.
  rewrite <-exlf_msC_locs.
  destruct (MSx.clauses_of_checks Θh StT exlf_M0 exlf_msC exlf_M0_wf exlf_msC_ok eq_refl _
    (λ ρ, MSx.alloc_region Θh exlf_M0 Ro Box ρ exlf_M0_keys eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma exlf_disjointC : ClaimsDisjoint DD Θh StT exlf_M0 UT.
Proof. rewrite <-exlf_msC_locs. exact (MSx.disjoint_of_checks Θh StT exlf_M0 exlf_msC exlf_M0_wf exlf_msC_ok eq_refl). Qed.

Lemma exlf_chainsC : Chains DD Θh ∅ ABc exlf_M0 exlf_NC.
Proof.
  split_and!.
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (exlf_NC_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)];
      destruct (exlf_NC_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)]; simpl in Hp; try discriminate Hp;
      simpl; (split; [intros _|intros _; reflexivity]); by apply FieldJoined_refl.
  - intros x l1 l2 le1 le2 _ H1 H2 S1 S2. by rewrite lookup_empty in H1.
  - intros R π E HO HE (l1 & le & Hl1 & Hs). by rewrite lookup_empty in Hl1.
Qed.

Lemma exlf_entrymaxC : EntryMax DD Θh ABc exlf_M0 exlf_NC.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (exlf_obs0_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
    destruct (exlf_NC_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; simpl in Hpx; try discriminate Hpx.
  - rewrite (MRes_functional _ _ _ _ exlf_M0_unique HcE exlf_M0_res_lo0). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ exlf_M0_unique HcE exlf_M0_res_lout). simpl. lia.
Qed.

Lemma exlf_cutC : CursorCut DD Θh StT exlf_M0 exlf_NC UT.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (exlf_boundC_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MSx.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

(** At [C = ∅] every straddled member is its own entry ([ABc] observes [L_o] everywhere). *)
Lemma exlf_straddler0 N : (∀ x, x ∈ N → loc_atom x = Lo) → Straddler DD Θh ∅ ABc N.
Proof.
  intros HN R π E x HO Hx Hpos _. rewrite (exlf_obs0_self _ _ _ HO).
  destruct x as [a q]. simpl in Hpos. subst q. pose proof (HN _ Hx) as Ha. simpl in Ha. subst a.
  apply CR_base. by apply notin_fieldlinks_none.
Qed.

Lemma exlf_memberfrontC : MemberFront DD Θh StT ABc exlf_M0 exlf_NC UT.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lo0 ∨ E = lout ∨ E = loutN ∨ E = lpB).
  { destruct (exlf_obs0_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]]; tauto. }
  assert (Hlx' : lx = lo0 ∨ lx = lout ∨ lx = loutN ∨ lx = lpB).
  { unfold exlf_NC, UT in Hlx. set_unfold in Hlx. tauto. }
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θh StT exlf_M0 exlf_NC UT lx cb).
    { destruct Hlx' as [->|[->|[->| ->]]].
      - exists (cBox 0 0 0 0). left. split; [exact exlf_lo0_NC|exact exlf_M0_res_lo0].
      - exists (cTree 0 0). left. split; [exact exlf_lout_NC|exact exlf_M0_res_lout].
      - exists (cP 1). right. split; [unfold UT; set_solver|]. exists (cP 0), P.
        split_and!; [exact exlf_M0_res_loutN|tyat|exact vwfT_loutN].
      - exists (cP 1). right. split; [unfold UT; set_solver|]. exists (cP 0), P.
        split_and!; [exact exlf_M0_res_lpB|tyat|exact vwfT_lpB]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->|[->|[->| ->]]].
    + exists (cBox 0 0 0 0). split; [done|]. apply Front_pending; [exact exlf_lo0_NC|exact exlf_M0_res_lo0].
    + exists (cTree 0 0). split; [done|]. apply Front_pending; [exact exlf_lout_NC|exact exlf_M0_res_lout].
    + exists (cP 1). split; [done|].
      apply (Front_traversal _ _ _ _ (cP 0) P); [exact exlf_loutN_NC|exact exlf_M0_res_loutN|tyat|exact vwfT_loutN].
    + exists (cP 1). split; [done|].
      apply (Front_traversal _ _ _ _ (cP 0) P); [exact exlf_lpB_NC|exact exlf_M0_res_lpB|tyat|exact vwfT_lpB].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (exlf_obs0_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      destruct (exlf_FrontC_cases _ _ HE Hf) as [(Hx & ->)|[(Hx & ->)|[(Hx & ->)|(Hx & ->)]]]; try discriminate Hx;
      destruct (exlf_boundC_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma exlf_nurserycrossC : NurseryCross DD Θh exlf_M0 exlf_NC.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (exlf_NC_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)];
    destruct (exlf_NC_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)]; simpl in Hp; try discriminate Hp;
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (nc_ok_sound _ _ _ _ _ _ _ _ _ _ Hπ1 Hπ2 H1 H2 H3 H4 Hlt); reflexivity).
Qed.

Lemma exlf_storewfC : StoreWF DD Θh ΣT ∅ ABc exlf_NC UT exlf_M0 StT.
Proof.
  destruct exlf_walk_cover_orderC as (Hw & Hc & Hn).
  split_and!; [exact exlf_completeC|apply exlf_creal_empty|exact exlf_allocwfC|exact exlf_nurseryC|exact Hw|exact Hc
    |exact exlf_disjointC|exact exlf_chainsC|exact exlf_entrymaxC|exact Hn|exact exlf_cutC| |exact exlf_memberfrontC
    |exact exlf_nurserycrossC].
  apply exlf_straddler0. intros x Hx. unfold exlf_NC in Hx. set_unfold in Hx. by destruct Hx as [-> | ->].
Qed.

(** *** The rooted instance: [exlf_tC] restored at [R_x], under [E₃], [Q = {R₉}] *)

Definition exlf_GsC : TyCtx := MkTyCtx ∅ ΣT ∅.
Definition exlf_ΩiC : AlCtx := rq_al Qx exlf_ΩC.
Definition exlf_tstepC : rtree TLabel := rq_tree Qx exlf_tC.

Definition exlf_GcC : TyCtx := MkTyCtx (<[zq := tBx]> ∅) (ΣT ∪ {[lo0]}) ∅.
Definition exlf_C2C : CEnv := <[l2q := LStart Rx P]> ∅.
Definition exlf_GcC' : TyCtx := MkTyCtx (<[zq := tBx]> ∅) (ΣT ∪ {[lo0]}) exlf_C2C.

Definition exlf_tdataC : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh exlf_GcC' Ωs (EData MkP l2q []) (MkLTy P l2q) Ωd).
Definition exlf_tlkC : rtree TLabel :=
  RNode (MkTLabel (RLet Ωd) (JExp (MkEJ Θh exlf_GcC' Ωs (ELet qq (MkLTy P l2q) (EData MkP l2q []) (EVal (VVar zq))) tBx Ωd)))
    [exlf_tdataC;
     leaf RVar (MkEJ Θh (MkTyCtx (<[qq := MkLTy P l2q]> (<[zq := tBx]> ∅)) (ΣT ∪ {[lo0]} ∪ {[l2q]}) exlf_C2C) Ωd
       (EVal (VVar zq)) tBx Ωd)].
Definition exlf_tkC : rtree TLabel := RNode (MkTLabel RStart (JExp (MkEJ Θh exlf_GcC Ωe k3 tBx Ωd))) [exlf_tlkC].
Definition exlf_trootC : rtree TLabel :=
  RNode (MkTLabel (RLet Ωe) (JExp (MkEJ Θh exlf_GsC exlf_ΩiC (fill E3 exlf_eC) tBx Ωd))) [exlf_tstepC; exlf_tkC].

Definition exlf_DrootC : rtree TLabel := rq_tree Q9 exlf_trootC.
Definition exlf_D0C : rtree TLabel := rq_tree Q9 exlf_tstepC.

Lemma exlf_tstepC_concl : tconcl exlf_tstepC = JExp (MkEJ Θh exlf_GsC exlf_ΩiC exlf_eC tBx Ωe).
Proof. reflexivity. Qed.

Lemma exlf_valid_tstepC : TValid DD [] exlf_tstepC.
Proof.
  apply TValid_rq; [exact exlf_valid_tC|]. intros R HR Hin. unfold Qx in HR. apply elem_of_singleton in HR as ->.
  revert Hin. by_decide.
Qed.

Lemma exlf_cc_tstepC : ClauseComplete exlf_tstepC.
Proof. apply ClauseComplete_rq, exlf_cc_tC. Qed.

Lemma exlf_valid_tdataC : TValid DD [] exlf_tdataC.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - eexists. split; [reflexivity|constructor].
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - eapply notin_fieldlinks_other; [unfold exlf_C2C; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists L2q. split_and!; [done| |set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P L2q), L2q.
    split_and!; [exact A3_Rx|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_keep Θh A3 Rx P L2q); [reflexivity|exact A3_Rx].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split.
    + intros [Hx| ->%elem_of_singleton]%elem_of_union; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exlf_valid_tkC : TValid DD [] exlf_tkC.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + exists P. split_and!; [reflexivity|constructor|]. left. split; [exact ABcx_Rx|done].
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exlf_GcC Ωe rq_al ΩBe].
      split_and!; [apply Fresh_tenv_iff; intros x t Hx; map_cases Hx; split; [done|by_decide]|fresh_set_q|
        apply Fresh_cenv_iff; intros l le Hx; by rewrite lookup_empty in Hx|
        exact AFresh_L2q|fresh_set_q|fresh_set_q].
    + set_solver.
    + intros [=].
  - exists exlf_tlkC. split_and!; [done| |].
    + unfold exlf_tlkC. apply adequacy_Let. eexists _, _. split_and!; [done|exact exlf_valid_tdataC| |eprem|eprem].
      apply adequacy_Var; split; [|done]; simpl; split_and!;
        [rewrite ?lookup_insert, ?lookup_insert_ne by done; reflexivity|set_solver|tyat|reflexivity].
    + simpl. unfold ΩBe. cbn [ac_N ac_U ac_A]. split_and!; try done.
      intros x. split.
      * intros ->%elem_of_singleton. right. exists []. split; [by apply paths_Rx|done].
      * intros [Hx|(π & Hp & ->)]; [set_solver|]. apply paths_Rx in Hp as ->. set_solver.
Qed.

Lemma exlf_fill_E3 : fill E3 exlf_eC = ELet zq tBx exlf_eC k3.
Proof. reflexivity. Qed.

Lemma exlf_valid_trootC : TValid DD [] exlf_trootC.
Proof.
  unfold exlf_trootC, exlf_GsC. rewrite exlf_fill_E3. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exlf_valid_tstepC|exact exlf_valid_tkC|eprem|eprem].
Qed.

Lemma exlf_cc_trootC : ClauseComplete exlf_trootC.
Proof.
  unfold exlf_trootC. apply ClauseComplete_node. split; [intros ? Hn; discriminate Hn|].
  apply Forall_cons_2; [exact exlf_cc_tstepC|]. apply Forall_cons_2; [|apply Forall_nil_2].
  unfold exlf_tkC, exlf_tlkC, exlf_tdataC, leaf. cc_tac.
Qed.

Lemma exlf_rs_tC : rs_tree Q9 exlf_tC = exlf_tC.
Proof.
  unfold exlf_tC. rewrite rs_tree_node. cbn [fmap list_fmap]. rewrite rs_tT5.
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al.
  unfold exlf_ΩC, ΩBe. cbn [ac_A ac_N ac_U]. repeat (rewrite drop9 by reflexivity). reflexivity.
Qed.

Lemma exlf_D0C_concl : tconcl exlf_D0C = JExp (MkEJ Θh exlf_GsC (rq_al Q9 exlf_ΩiC) exlf_eC tBx (rq_al Q9 Ωe)).
Proof. reflexivity. Qed.

Lemma exlf_inert9C : InertJ R9q (tconcl exlf_D0C).
Proof.
  rewrite exlf_D0C_concl. cbn [InertJ]. unfold AlInert, CtxInert, rq_al, exlf_ΩiC, exlf_ΩC, exlf_GsC.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region tBx]. split_and!.
  - apply a_restore_new; [reflexivity|unfold Q9; set_solver].
  - intros l Hl. unfold exlf_NC in Hl. set_unfold in Hl. destruct Hl as [-> | ->]; discriminate.
  - intros l Hl. unfold UT in Hl. set_unfold in Hl. destruct Hl as [-> | ->]; discriminate.
  - by_decide.
  - intros x s Hx. by rewrite lookup_empty in Hx.
  - intros l Hl. unfold ΣT in Hl. set_unfold in Hl. destruct Hl as [-> | ->]; discriminate.
  - intros k le Hk. by rewrite lookup_empty in Hk.
  - discriminate.
Qed.

Lemma exlf_unresolved0 Θ R : R ≠ Ro → Unresolved DD Θ exlf_M0 R.
Proof.
  intros HR L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply exlf_M0_keys in HM. simpl in HM. congruence.
Qed.

Lemma exlf_restrictionC : InertRestriction DD [] Q9 exlf_M0 exlf_tstepC exlf_D0C.
Proof.
  split_and!.
  - apply TValid_rq; [exact exlf_valid_tstepC|]. rewrite exlf_tstepC_concl. intros R HR Hin. unfold Q9 in HR.
    apply elem_of_singleton in HR as ->. revert Hin. by_decide.
  - by eexists.
  - intros R HR. unfold Q9 in HR. apply elem_of_singleton in HR as ->.
    split; [exact exlf_inert9C|apply exlf_unresolved0; done].
  - unfold exlf_D0C. rewrite rs_rq_tree. unfold exlf_tstepC. rewrite rs_rq_comm by (unfold Q9, Qx; set_solver).
    rewrite exlf_rs_tC. apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exlf_root_jC :
  ∃ j, tconcl exlf_DrootC = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. set_unfold in Hl. by destruct Hl as [-> | ->].
Qed.

Lemma exlf_rootedC : RootedAt DD [] bN exlf_M0 exlf_tstepC exlf_DrootC exlf_D0C Q9 [0].
Proof.
  split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold exlf_DrootC, exlf_D0C. rewrite subtree_at_rq. reflexivity.
  - exact exlf_restrictionC.
  - exact exlf_root_jC.
Qed.

Lemma exlf_valid_DrootC : TValid DD [] exlf_DrootC.
Proof.
  apply TValid_rq; [exact exlf_valid_trootC|]. intros R HR Hin. unfold Q9 in HR. apply elem_of_singleton in HR as ->.
  revert Hin. by_decide.
Qed.

(** *** The invariant at [D_step]'s input *)

Lemma exlf_swfC : StoreWF DD Θh ΣT ∅ (a_restore Qx ABc) exlf_NC UT exlf_M0 StT.
Proof.
  apply (lem_inert_restore DD Θh); [exact DD_wf|exact exlf_wlogC|exact exlf_storewfC| |].
  - intros R HR. unfold Qx in HR. apply elem_of_singleton in HR as ->. reflexivity.
  - intros R HR Lx π _ (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply exlf_M0_keys in HM. unfold Qx in HR.
    apply elem_of_singleton in HR as ->. discriminate HM.
Qed.

Lemma exlf_static_namesC a : StaticOcc exlf_GsC exlf_ΩiC a → a ∈ [NAtom Lo; NRegion Ro; NRegion Rx].
Proof.
  unfold StaticOcc, exlf_GsC, exlf_ΩiC, rq_al, exlf_ΩC. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold ΣT in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). by rewrite lookup_empty in Hl.
  - destruct H as (R & s & HR & [->|Ho]).
    + apply a_restore_cases in HR as [HR|(_ & HR & _)].
      * unfold ABc in HR. apply lookup_singleton_Some in HR as [<- _]. set_solver.
      * unfold Qx in HR. apply elem_of_singleton in HR as ->. set_solver.
    + apply a_restore_cases in HR as [HR|(_ & _ & ->)]; [|done].
      unfold ABc in HR. apply lookup_singleton_Some in HR as [_ <-].
      destruct Ho as (π & L & Hf & ->). apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold exlf_NC in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold UT in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_solver.
Qed.

Lemma exlf_groundedC : Grounded exlf_GsC exlf_ΩiC exlf_M0 (fill E3 exlf_eC) [].
Proof.
  intros a _ Ho. apply exlf_static_namesC in Ho. rewrite !elem_of_app. right; left. set_unfold in Ho.
  destruct Ho as [->|[->|[->|[]]]]; by_decide.
Qed.

Lemma exlf_frame_regionsC R :
  af_occ (judg_frame exlf_GsC exlf_ΩiC None (Some exlf_eC) StT exlf_M0 [] (Some bN)) R → R = Ro ∨ R = Rx.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exlf_static_namesC in Hs. set_unfold in Hs. destruct Hs as [[=]|[[= ->]|[[= ->]|[]]]]; tauto.
  - unfold StT in Hs. cbn in Hs. set_unfold in Hs. destruct Hs as [[= ->]|[[= ->]|[]]]; tauto.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (exlf_M0_keys _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. by left.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exlf_adq_eC : ExprAdq DD Θh exlf_eC.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Ro → LocAdq DD Θh l).
  { intros l Hl. exists Box. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold exlf_eC, eT, eTl, eA, eBz, eBw, eBnode, eBf1, eBf2, eBx. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma exlf_adequateC : Adequate DD Θh (judg_frame exlf_GsC exlf_ΩiC None (Some exlf_eC) StT exlf_M0 [] (Some bN)).
Proof.
  split_and!.
  - intros R HR. destruct (exlf_frame_regionsC R HR) as [-> | ->]; by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact exlf_adq_eC.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exlf_GsC in HR. cbn [tc_C] in HR.
    change (cenv_starts ∅) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exlf_GsC in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|by rewrite lookup_empty in Hl].
  - intros R HR. destruct (exlf_frame_regionsC R HR) as [-> | ->]; [exists Box|exists P]; (split; [reflexivity|by_decide]).
  - intros b [= <-]. by_decide.
Qed.

Lemma exlf_wfinvC : WfInv DD [] bN Θh exlf_GsC exlf_ΩiC exlf_M0 StT exlf_eC.
Proof. split_and!; [exact exlf_wlogC|exact DD_wf|exact exlf_swfC|exact exlf_adequateC]. Qed.

(** lem:preservation-lv's configuration hypotheses at [D_step]. *)
Theorem exlf_hypsC :
  PresHyps DD [] bN Θh StT exlf_M0 E3 exlf_tstepC exlf_DrootC exlf_D0C Q9 [0] exlf_GsC exlf_ΩiC exlf_eC tBx Ωe Ntgt Utgt.
Proof.
  constructor.
  - exact exlf_tstepC_concl.
  - exact exlf_valid_tstepC.
  - exact exlf_wfinvC.
  - split.
    + apply set_eq. intros x. unfold Ntgt, exlf_ΩiC, rq_al, exlf_ΩC, exlf_NC. cbn [ac_N]. set_solver.
    + intros l Hl. unfold Utgt in Hl. set_unfold in Hl. by destruct Hl as [-> | ->].
  - exact exlf_groundedC.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - exact exlf_rootedC.
  - exact exlf_valid_DrootC.
  - eexists _, _, _, _. split; [reflexivity|]. apply sort_restore, sort_restore, exlf_AOfSort_ABc.
  - apply ClauseComplete_rq, exlf_cc_trootC.
  - exact exlf_M0_wf.
Qed.

(** *** The step: [L_f = exlf_LF], [c = M(L_o^ρB) = ⟨0⟩(⟨0⟩)], [c_K = ⟨0⟩], [g = ⟨1⟩] *)

Definition exlf_M'C : MEnv := <[exlf_lF := replace (cTree 0 0) κN1 (cP 1)]> exlf_M0.
Definition exlf_r'C : Expr := atom_rename Lc1 exlf_LF eT.
Definition exlf_sdC : StepData := lf_sd Lc1 exlf_LF Lo ρB Node 1 (MkLTy P loutN).

Lemma exlf_LF_M0 : NAtom exlf_LF ∉ menv_names exlf_M0.
Proof. intros (l & c & Hl & Hn)%elem_of_menv_names. unfold exlf_M0 in Hl. map_cases Hl; revert Hn; by_decide. Qed.

Lemma exlf_freshC : FreshForTransition Θh StT exlf_M0 E3 exlf_eC [] (NAtom exlf_LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|exact (exlf_LF_M0 H)|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exlf_stepC : BasicStep DD [] Θh StT exlf_M0 E3 exlf_eC Θh StT exlf_M'C exlf_r'C.
Proof.
  unfold exlf_eC, exlf_M'C, exlf_r'C. change loutN with (MkLoc Lo (pos_child ρB (MkKey Node 1))).
  eapply D_Field; [exact exlf_M0_res_lout|reflexivity|exact vwfT_loutN|exact exlf_freshC].
Qed.

Lemma exlf_M0_lF : exlf_M0 !! exlf_lF = None.
Proof. reflexivity. Qed.

Lemma exlf_tgt_L L x : x ∈ Ntgt → L ≠ L2q → loc_atom x ≠ L.
Proof. unfold Ntgt. intros ->%elem_of_singleton HL. simpl. congruence. Qed.

Lemma exlf_tgt_LfC Lf c :
  exlf_M0 !! MkLoc Lf ρB = None → exlf_M'C = <[MkLoc Lf ρB := c]> exlf_M0 → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf.
Proof.
  intros HN HM x Hx. unfold exlf_M'C in HM. destruct (pick_unique exlf_M0 ρB Lf exlf_LF c _ exlf_M0_lF HM) as [-> _].
  by apply exlf_tgt_L.
Qed.

Lemma exlf_ren_tgtC : rn_locset (sd_ren exlf_sdC) Ntgt = Ntgt.
Proof.
  cbn [sd_ren exlf_sdC lf_sd ls_ren rn_locset]. apply am_locset_fix. unfold Ntgt.
  intros (l & Hl & Hn)%elem_of_locset_names. apply elem_of_singleton in Hl as ->. revert Hn. by_decide.
Qed.

(** [A]'s point update at [ρB]: [L_f] at [ρB] only. *)
Definition exlf_ApC : AEnv := <[Ro := Started (fam_point (fam_const DD Box Lo) [κB1] exlf_LF)]> (a_restore Qx ABc).

Lemma exlf_point_C : a_point DD Θh (a_restore Qx ABc) Ro [κB1] exlf_LF = Some exlf_ApC.
Proof.
  apply a_point_Some. eexists _, _. split_and!; [reflexivity|apply PathOf_Box_B1|by apply a_restore_old|reflexivity].
Qed.

(** ** Items 1, 3, 5, 6, 7: the theorem at the actual nested step *)
Theorem exlf_nested_main :
  (* the step and its exact reduct *)
  BasicStep DD [] Θh StT exlf_M0 E3 exlf_eC Θh StT exlf_M'C exlf_r'C ∧
  NAtom exlf_LF ∈ expr_names exlf_r'C ∧ NAtom Lc1 ∉ expr_names exlf_r'C ∧
  (* item 3: a nonempty destination prefix; item 1: the field (Node,1) *)
  pos_path ρB = [κB1] ∧ loc_pos loutN = pos_child ρB (MkKey Node 1) ∧
  ∃ c cK g A'' A''' D'',
    (* the theorem's own step data *)
    c = cTree 0 0 ∧ cK = cP 0 ∧ g = cP 1 ∧ EndOf DD Θh StT exlf_M0 loutN g ∧
    (* item 5: the selected sub-cursor moves, the root index stays *)
    g ≠ cK ∧ replace c κN1 g = cTree 0 1 ∧ cur_idx (replace c κN1 g) = cur_idx c ∧
    proj (replace c κN1 g) [κN1] = Some g ∧ proj c [κN1] = Some cK ∧
    (* the new key resolves at ρB and ρB.(Node,1); every other resolution is M's *)
    (∀ q c', MRes DD Θh exlf_M'C (MkLoc exlf_LF q) c' ↔ (q = ρB ∧ c' = cTree 0 1) ∨ (q = pBN ∧ c' = cP 1)) ∧
    (∀ l c', loc_atom l ≠ exlf_LF → MRes DD Θh exlf_M'C l c' ↔ MRes DD Θh exlf_M0 l c') ∧
    MRes DD Θh exlf_M'C lout (cTree 0 0) ∧ MRes DD Θh exlf_M'C lo0 (cBox 0 0 0 0) ∧
    (∀ ρ', AllocPos DD Θh exlf_M'C ρ' ↔ AllocPos DD Θh exlf_M0 ρ') ∧ MWF DD Θh exlf_M'C ∧
    (* A'': L_f at ρB; the descendant ρB.(Node,1) keeps its old observation *)
    AEnvEq exlf_ApC A'' ∧
    ObsAt DD Θh A'' ρB (OLoc exlf_lF) ∧ ObsAt DD Θh (a_restore Qx ABc) ρB (OLoc lout) ∧
    ObsAt DD Θh A'' pBN (OLoc loutN) ∧ ObsAt DD Θh (a_restore Qx ABc) pBN (OLoc loutN) ∧
    ¬ ObsAt DD Θh A'' pBN (OLoc (MkLoc exlf_LF pBN)) ∧
    (∀ q l, q ≠ ρB → ObsAt DD Θh A'' q (OLoc l) → ObsAt DD Θh (a_restore Qx ABc) q (OLoc l)) ∧
    ObsAt DD Θh A'' (MkPos Ro []) (OLoc lo0) ∧ ObsAt DD Θh A'' pB2 (OLoc lpB) ∧ ObsAt DD Θh A'' (MkPos Rx []) OPhi ∧
    (* N'' = N ∪ {L_f^ρB}: no member beneath ρB *)
    lo0 ∈ exlf_NC ∪ {[exlf_lF]} ∧ lout ∈ exlf_NC ∪ {[exlf_lF]} ∧ exlf_lF ∈ exlf_NC ∪ {[exlf_lF]} ∧
    MkLoc exlf_LF pBN ∉ exlf_NC ∪ {[exlf_lF]} ∧
    (* item 6: discharge, both sides nonempty *)
    rn_locset (sd_ren exlf_sdC) Ntgt = Ntgt ∧ l2q ∈ Ntgt ∧ (exlf_NC ∪ {[exlf_lF]}) ∩ Ntgt = ∅ ∧
    A''' = am_aenv (repl Lc1 exlf_LF) (ac_A Ωe) ∧
    ReductPackageAt DD [] bN exlf_tstepC (MkEJ Θh exlf_GsC exlf_ΩiC exlf_eC tBx Ωe) Ntgt Utgt StT exlf_M0 Θh StT
      exlf_M'C exlf_r'C E3 CHole exlf_sdC ΣT (<[exlf_lF := LAdvField lout Node 1 (MkLTy P loutN)]> ∅) A''
      (exlf_NC ∪ {[exlf_lF]}) UT A''' ∅ D''.
Proof.
  destruct (lem_preservation_lf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlf_hypsC exlf_stepC
    (λ x Hx, exlf_tgt_L Lc1 x Hx ltac:(done)) exlf_tgt_LfC)
    as (Lf & c & cK & g & A'' & A''' & D'' & _ & Hc & HcK & Hv & _ & _ & Hend & _ & _ & HM & _ & _ & _ & HA'' & HA''' &
        _ & _ & HMwf & Hpkg).
  assert (c = cTree 0 0) as -> by exact (MRes_functional _ _ _ _ exlf_M0_unique Hc exlf_M0_res_lout).
  assert (cK = cP 0) as -> by (injection HcK as <-; reflexivity).
  assert (g = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf StT_wo Hv vwfT_loutN).
  unfold exlf_M'C in HM. destruct (pick_unique exlf_M0 ρB Lf exlf_LF _ _ exlf_M0_lF HM) as [-> _].
  assert (HA : AEnvEq exlf_ApC A'').
  { assert (H : opt_rel AEnvEq (Some exlf_ApC) (Some A'')) by (rewrite <-exlf_point_C; exact HA''). exact H. }
  assert (Hob : ∀ q o, ObsAt DD Θh exlf_ApC q o → ObsAt DD Θh A'' q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [exact HA|exact Ho]. }
  assert (Hob' : ∀ q o, ObsAt DD Θh A'' q o → ObsAt DD Θh exlf_ApC q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [symmetry; exact HA|exact Ho]. }
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & [Hdis _] & _).
  change (lf_sd Lc1 exlf_LF Lo ρB Node 1 (MkLTy P loutN)) with exlf_sdC in Hdis. rewrite exlf_ren_tgtC in Hdis.
  assert (Hres : ∀ q c', MRes DD Θh exlf_M'C (MkLoc exlf_LF q) c' ↔ (q = ρB ∧ c' = cTree 0 1) ∨ (q = pBN ∧ c' = cP 1)).
  { intros q c'. unfold exlf_M'C.
    rewrite (field_mres_new exlf_M0 exlf_LF ρB Tree (cTree 0 0) κN1 (cP 1) q c' exlf_LF_M0 tyat_ρB). split.
    - intros (πc & -> & Hp & Hpr). apply paths_Tree in Hp as [-> | ->]; cbn in Hpr; injection Hpr as <-;
        [left|right]; split; reflexivity.
    - intros [[-> ->]|[-> ->]]; [exists []|exists [κN1]]; split_and!; try reflexivity; [constructor|apply PathOf_Tree_N1]. }
  split_and!; [exact exlf_stepC|by_decide|by_decide|reflexivity|reflexivity|].
  exists (cTree 0 0), (cP 0), (cP 1), A'', A''', D''. split_and!.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hend.
  - done.
  - reflexivity.
  - apply field_root_idx.
  - apply field_proj_in.
  - reflexivity.
  - exact Hres.
  - intros l c' Hl. exact (field_mres_old exlf_M0 exlf_LF ρB (cTree 0 0) κN1 (cP 1) l c' Hl).
  - apply (field_mres_old exlf_M0 exlf_LF ρB (cTree 0 0) κN1 (cP 1) lout (cTree 0 0)); [done|exact exlf_M0_res_lout].
  - apply (field_mres_old exlf_M0 exlf_LF ρB (cTree 0 0) κN1 (cP 1) lo0 (cBox 0 0 0 0)); [done|exact exlf_M0_res_lo0].
  - intros ρ'. exact (lem_allocpos_step_field exlf_M0 StT exlf_LF Lo ρB Tree (cTree 0 0) κN1 (cP 0) P (cP 1) ρ'
      exlf_LF_M0 tyat_ρB exlf_M0_res_lout eq_refl vwfT_loutN).
  - exact HMwf.
  - exact HA.
  - apply Hob. obs.
  - obs.
  - apply Hob. obs.
  - obs.
  - intros Ho. assert (Ho2 : ObsAt DD Θh A'' pBN (OLoc loutN)) by (apply Hob; obs). unfold ObsAt in Ho, Ho2.
    pose proof (Observe_functional _ _ _ _ _ Ho Ho2) as Heq. discriminate Heq.
  - intros q l Hq Ho. destruct (point_obs_old DD Θh _ Ro [κB1] exlf_LF A'' q l HA'' Ho) as [[Hq' _]|[_ H]];
      [exfalso; by apply Hq|exact H].
  - apply Hob. obs.
  - apply Hob. obs.
  - apply Hob. obs.
  - set_solver.
  - set_solver.
  - set_solver.
  - set_unfold. intros [[Hx|Hx]|Hx]; discriminate Hx.
  - exact exlf_ren_tgtC.
  - unfold Ntgt. set_solver.
  - exact Hdis.
  - exact HA'''.
  - exact Hpkg.
Qed.

(** ** The package's existential form and its focused nodes, at the same step *)
Theorem exlf_nested_focus :
  FieldStepOf exlf_M0 exlf_M'C exlf_eC exlf_r'C exlf_sdC ∧
  ReductPackage DD [] bN exlf_tstepC (MkEJ Θh exlf_GsC exlf_ΩiC exlf_eC tBx Ωe) Ntgt Utgt StT exlf_M0 Θh StT exlf_M'C
    exlf_r'C E3 CHole exlf_sdC ∧
  ∃ N'' D'' jB'', TValid DD [] D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = exlf_r'C ∧ ac_N (ej_in jB'') = N'' ∧
    PendUp DD (PR_Field exlf_LF ρB) exlf_tstepC N''.
Proof.
  destruct (FieldStepOf_step DD [] Θh StT exlf_M0 E3 Lc1 ρB Lo Node 1 (MkLTy P loutN) eT Θh StT exlf_M'C exlf_r'C exlf_stepC)
    as (Lf0 & c0 & cK0 & g0 & _ & _ & _ & _ & _ & _ & _ & HM0 & _ & Hsd).
  unfold exlf_M'C in HM0. destruct (pick_unique exlf_M0 ρB Lf0 exlf_LF _ _ exlf_M0_lF HM0) as [-> _].
  assert (Hpin : ∀ Lf, FieldStepOf exlf_M0 exlf_M'C exlf_eC exlf_r'C (lf_sd Lc1 Lf Lo ρB Node 1 (MkLTy P loutN)) →
    Lf = exlf_LF).
  { intros Lf H. pose proof (FieldStepOf_unique _ _ _ _ _ _ H Hsd) as Heq. injection Heq. intros. congruence. }
  destruct (lem_preservation_lf_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlf_hypsC exlf_stepC
    (λ x Hx, exlf_tgt_L Lc1 x Hx ltac:(done)) exlf_tgt_LfC) as (Lf & HsdL & Hpkg). rewrite (Hpin Lf HsdL) in Hpkg.
  destruct (lf_focus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlf_hypsC exlf_stepC
    (λ x Hx, exlf_tgt_L Lc1 x Hx ltac:(done)) exlf_tgt_LfC) as (Lf' & HsdL' & HF). rewrite (Hpin Lf' HsdL') in HF.
  split_and!; [exact Hsd|exact Hpkg|exact HF].
Qed.

(** ** Item 7: the rooted node, read through [PresHyps] directly *)
Theorem exlf_nested_rooted :
  Q9 ≠ ∅ ∧ E3 ≠ CHole ∧ ac_A exlf_ΩiC !! R9q = None ∧ ac_A (rq_al Q9 exlf_ΩiC) !! R9q = Some Unstarted ∧
  ac_A exlf_ΩiC !! Rx = Some Unstarted ∧ ac_A exlf_ΩC !! Rx = None ∧
  tconcl exlf_DrootC = JExp (MkEJ Θh exlf_GsC (rq_al Q9 exlf_ΩiC) (fill E3 exlf_eC) tBx (rq_al Q9 Ωd)) ∧
  subtree_at exlf_DrootC [0] = Some exlf_D0C ∧
  tconcl exlf_D0C = JExp (MkEJ Θh exlf_GsC (rq_al Q9 exlf_ΩiC) exlf_eC tBx (rq_al Q9 Ωe)) ∧
  (* the target pending set is the one the outer continuation's T-Let reads; the root's own is empty *)
  subtree_at exlf_trootC [1; 0] = Some exlf_tlkC ∧ (∃ j, tconcl exlf_tlkC = JExp j ∧ ac_N (ej_in j) = Ntgt) ∧
  ac_N Ωd = ∅ ∧ Ntgt ≠ ∅ ∧ ac_N exlf_ΩiC ≠ ∅ ∧
  PresHyps DD [] bN Θh StT exlf_M0 E3 exlf_tstepC exlf_DrootC exlf_D0C Q9 [0] exlf_GsC exlf_ΩiC exlf_eC tBx Ωe Ntgt Utgt ∧
  BasicStep DD [] Θh StT exlf_M0 E3 exlf_eC Θh StT exlf_M'C exlf_r'C.
Proof.
  split_and!.
  - unfold Q9. apply non_empty_singleton_L.
  - discriminate.
  - reflexivity.
  - apply a_restore_new; [reflexivity|unfold Q9; set_solver].
  - apply a_restore_new; [reflexivity|unfold Qx; set_solver].
  - reflexivity.
  - reflexivity.
  - unfold exlf_DrootC, exlf_D0C. rewrite subtree_at_rq. reflexivity.
  - exact exlf_D0C_concl.
  - reflexivity.
  - eexists. split; reflexivity.
  - reflexivity.
  - unfold Ntgt. apply non_empty_singleton_L.
  - cbn [ac_N exlf_ΩiC rq_al exlf_ΩC]. intros H. pose proof exlf_lo0_NC as Hl. rewrite H in Hl.
    by apply not_elem_of_empty in Hl.
  - exact exlf_hypsC.
  - exact exlf_stepC.
Qed.

(** ** 2. The two [MkBox] fields at [R_o.ε]

    [letloc L1x^{R_o} = advanceField L_o^{R_o} (MkBox,1) Tree@L_o^ρB in
     letloc L2x^{R_o} = advanceField L1x^{R_o} (MkBox,2) P@L_o^{R_o.(MkBox,2)} in
     MkBox L_o^{R_o} [L_o^ρB; L_o^{R_o.(MkBox,2)}]], the constructor node
    [Examples.ConstructorClaimBelow]'s [tK], at a store [St5] whose [Tree]
    at [ρB] is a written [Leaf] ([ρB[0]]) and whose [P] at
    [R_o.(MkBox,2)[0]] is written. *)

Notation exlf_ρ0 := (MkPos Ro []).
Notation exlf_LFa := (MkAtom 471).
Notation exlf_LFb := (MkAtom 472).
Notation exlf_lFa := (MkLoc exlf_LFa (MkPos Ro [])).
Notation exlf_lFb := (MkLoc exlf_LFb (MkPos Ro [])).

Definition exlf_CK1 : CEnv := {[l1x := LAdvField lo0 MkBox 1 (MkLTy Tree lout)]}.
Definition exlf_eK2 : Expr := ELetLoc l2x (LAdvField l1x MkBox 2 (MkLTy P lpB)) eMk.
Definition exlf_eK1 : Expr := ELetLoc l1x (LAdvField lo0 MkBox 1 (MkLTy Tree lout)) exlf_eK2.
Definition exlf_GK2 : TyCtx := MkTyCtx ∅ ΣK exlf_CK1.
Definition exlf_GK1 : TyCtx := MkTyCtx ∅ ΣK ∅.
Definition exlf_tK2 : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θh exlf_GK2 ΩBf1 exlf_eK2 tBx ΩBe))) [tK].
Definition exlf_tK1 : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θh exlf_GK1 ΩBm exlf_eK1 tBx ΩBe))) [exlf_tK2].

Ltac exlf_fresh_set := apply Fresh_locset_iff; intros ?x ?Hx; unfold ΣK, NBf1, NBm, UBm in Hx; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.

Lemma exlf_fresh_tK2 : FreshCtx (NAtom L2x) exlf_GK2 ΩBf1.
Proof.
  unfold FreshCtx, exlf_GK2. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩBf1].
  split_and!; [apply Fresh_tenv_iff; intros ? ? Hx; done|exlf_fresh_set| | |exlf_fresh_set|exlf_fresh_set].
  - apply Fresh_cenv_iff. intros ? ? Hx. unfold exlf_CK1 in Hx. map_cases Hx. split; by_decide.
  - apply AFresh_atom. intros R f π L' HA Hf. unfold ABp1 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold fam_point in Hf. destruct (decide (π = [])); [by injection Hf as <-|]. apply fam_const_Some in Hf as [-> _]. done.
Qed.

Lemma exlf_fresh_tK1 : FreshCtx (NAtom L1x) exlf_GK1 ΩBm.
Proof.
  unfold FreshCtx, exlf_GK1. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩBm].
  split_and!; [apply Fresh_tenv_iff; intros ? ? Hx; done|exlf_fresh_set|apply Fresh_cenv_iff; intros ? ? Hx; done
    |by apply AFresh_atom_const|exlf_fresh_set|exlf_fresh_set].
Qed.

Lemma exlf_valid_tK2 : TValid DD [] exlf_tK2.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field, exlf_GK2. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold NBf1. set_solver.
    + unfold ΣK. set_solver.
    + unfold UBm. set_solver.
    + apply tof_MkBox_2.
    + split_and!; [lia|done|]. exists [Lo; L1x]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists L1x, Lo, Tree. split_and!; [done|done|apply tof_MkBox_1|reflexivity].
    + apply exlf_fresh_tK2.
    + set_solver.
    + done.
  - exists tK. split_and!; [done|apply valid_tK|]. simpl. split_and!; try done.
Qed.

Lemma exlf_valid_tK1 : TValid DD [] exlf_tK1.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field, exlf_GK1. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold NBm. set_solver.
    + unfold ΣK. set_solver.
    + unfold UBm. set_solver.
    + apply tof_MkBox_1.
    + by apply FieldChain_one.
    + apply exlf_fresh_tK1.
    + set_solver.
    + done.
  - exists exlf_tK2. split_and!; [done|apply exlf_valid_tK2|]. simpl. split_and!; try done.
Qed.

Lemma exlf_cc_tK2 : ClauseComplete exlf_tK2.
Proof. apply ClauseComplete_node. split; [intros ? Hn; discriminate Hn|]. apply Forall_cons_2; [exact cc_tK|done]. Qed.

Lemma exlf_cc_tK1 : ClauseComplete exlf_tK1.
Proof. apply ClauseComplete_node. split; [intros ? Hn; discriminate Hn|]. apply Forall_cons_2; [exact exlf_cc_tK2|done]. Qed.

(** *** Store well-formedness before the first [MkBox] field step: [St5], [N = {L_o^{R_o}}] *)

Lemma exlf_wlogA : WLog (AllocPos DD Θh exlf_M0) St5.
Proof.
  apply (MSx.wlog_root _ exlf_M0 Lo Ro Box (cBox 0 0 0 0));
    [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|exact St5_wo].
Qed.

Lemma exlf_NBm_res l c : l ∈ NBm → MRes DD Θh exlf_M0 l c → l = lo0 ∧ c = cBox 0 0 0 0.
Proof.
  intros Hn Hc. unfold NBm in Hn. apply elem_of_singleton in Hn as ->. split; [done|].
  exact (MRes_functional _ _ _ _ exlf_M0_unique Hc exlf_M0_res_lo0).
Qed.

Lemma exlf_lout_NBm : lout ∉ NBm.
Proof. unfold NBm. set_unfold. done. Qed.
Lemma exlf_loutN_NBm : loutN ∉ NBm.
Proof. unfold NBm. set_unfold. done. Qed.
Lemma exlf_lpB_NBm : lpB ∉ NBm.
Proof. unfold NBm. set_unfold. done. Qed.

Definition exlf_msA : list MSx.mem :=
  [MSx.Mem lout (cTree 0 0) Tree (cTree 1 0) (tleaf ρB 0 0); MSx.Mem lpB (cP 0) P (cP 1) (tmkp pRB2 0)].

Lemma exlf_msA_locs : MSx.locs exlf_msA = UBm.
Proof. unfold MSx.locs, UBm. simpl. set_solver. Qed.

Lemma exlf_msA_ok : Forall (MSx.MemOK Θh St5 exlf_M0) exlf_msA.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]].
  - split_and!; [exact exlf_M0_res_lout|tyat|apply leaf_valid; tag5|reflexivity].
  - split_and!; [exact exlf_M0_res_lpB|tyat|apply mkp_valid; tag5|reflexivity].
Qed.

Lemma exlf_boundA_cases lx c :
  lx ∈ NBm ∪ UBm → MemBoundary DD Θh St5 exlf_M0 NBm UBm lx c →
  (lx = lo0 ∧ c = cBox 0 0 0 0) ∨ (lx = lout ∧ c = cTree 1 0) ∨ (lx = lpB ∧ c = cP 1).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - left. exact (exlf_NBm_res _ _ Hn Hc).
  - rewrite <-exlf_msA_locs in Hu. destruct (MSx.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MSx.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) exlf_msA_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf exlf_M0_unique He He').
    unfold exlf_msA in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma exlf_FrontA_cases E cf :
  (E = lo0 ∨ E = lout ∨ E = loutN ∨ E = lpB) → Front DD Θh St5 exlf_M0 NBm E cf →
  (E = lo0 ∧ cf = cBox 0 0 0 0) ∨ (E = lout ∧ cf = cTree 1 0) ∨ (E = loutN ∧ cf = cP 0) ∨ (E = lpB ∧ cf = cP 1).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->|[->|[->| ->]]].
    + exfalso. apply Hn. unfold NBm. set_solver.
    + right; left. split; [done|]. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lout) in Hv.
      assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St5_wo Hv vwf5_lout).
    + exfalso. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_loutN) in Hv.
      apply loutN_untraversed. by exists τ, cf.
    + right; right; right. split; [done|]. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lpB) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St5_wo Hv vwf5_lpB).
  - destruct HE as [->|[->|[->| ->]]].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lo0).
    + exfalso. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lout) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (exlf_lout_NBm HN)|].
      apply Hno. exists Tree, (cTree 1 0). split; [tyat|exact vwf5_lout].
    + right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_loutN).
    + exfalso. rewrite (MRes_functional _ _ _ _ exlf_M0_unique Hc0 exlf_M0_res_lpB) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (exlf_lpB_NBm HN)|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwf5_lpB].
Qed.

Lemma exlf_completeA : Complete DD Θh St5 exlf_M0 ΣK.
Proof.
  intros l Hl. unfold ΣK in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cTree 0 0). split; [exact exlf_M0_res_lout|]. exists Tree, (cTree 1 0). split; [tyat|exact vwf5_lout].
  - exists (cP 0). split; [exact exlf_M0_res_lpB|]. exists P, (cP 1). split; [tyat|exact vwf5_lpB].
Qed.

Lemma exlf_allocwfA : AllocWF DD Θh St5 exlf_M0 ABc NBm.
Proof.
  split.
  - intros R HR. unfold ABc in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO.
    destruct (exlf_obs0_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]].
    + exists (cBox 0 0 0 0), Box. split_and!; [exact exlf_M0_res_lo0|tyat| |].
      * intros Hn. exfalso. apply Hn. unfold NBm. set_solver.
      * intros _. unfold EntryPending. by_decide.
    + exists (cTree 0 0), Tree. split_and!; [exact exlf_M0_res_lout|tyat| |].
      * intros _. left. exists (cTree 1 0). exact vwf5_lout.
      * intros Hn. exfalso. exact (exlf_lout_NBm Hn).
    + exists (cP 0), P. split_and!; [exact exlf_M0_res_loutN|tyat| |].
      * intros _. right. rewrite written_at_spec. by_decide.
      * intros Hn. exfalso. exact (exlf_loutN_NBm Hn).
    + exists (cP 0), P. split_and!; [exact exlf_M0_res_lpB|tyat| |].
      * intros _. left. exists (cP 1). exact vwf5_lpB.
      * intros Hn. exfalso. exact (exlf_lpB_NBm Hn).
Qed.

Lemma exlf_nurseryA : Nursery DD Θh St5 exlf_M0 NBm.
Proof.
  intros l Hl. unfold NBm in Hl. apply elem_of_singleton in Hl as ->.
  exists (cBox 0 0 0 0). split; [apply exlf_M0_res_lo0|rewrite written_at_spec; by_decide].
Qed.

Lemma exlf_walk_cover_orderA :
  ClaimsWalk DD Θh St5 exlf_M0 UBm ∧ ClaimsCover DD Θh St5 exlf_M0 UBm ∧ NodeOrder DD Θh St5 exlf_M0 UBm.
Proof.
  rewrite <-exlf_msA_locs.
  destruct (MSx.clauses_of_checks Θh St5 exlf_M0 exlf_msA exlf_M0_wf exlf_msA_ok eq_refl _
    (λ ρ, MSx.alloc_region Θh exlf_M0 Ro Box ρ exlf_M0_keys eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma exlf_disjointA : ClaimsDisjoint DD Θh St5 exlf_M0 UBm.
Proof. rewrite <-exlf_msA_locs. exact (MSx.disjoint_of_checks Θh St5 exlf_M0 exlf_msA exlf_M0_wf exlf_msA_ok eq_refl). Qed.

Lemma exlf_chainsA : Chains DD Θh ∅ ABc exlf_M0 NBm.
Proof.
  split_and!.
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (exlf_NBm_res _ _ Hx Hcx) as (-> & ->). destruct (exlf_NBm_res _ _ Hy Hcy) as (-> & ->).
    split; [intros _|intros _; reflexivity]. by apply FieldJoined_refl.
  - intros x l1 l2 le1 le2 _ H1 H2 S1 S2. by rewrite lookup_empty in H1.
  - intros R π E HO HE (l1 & le & Hl1 & Hs). by rewrite lookup_empty in Hl1.
Qed.

Lemma exlf_entrymaxA : EntryMax DD Θh ABc exlf_M0 NBm.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (exlf_NBm_res _ _ Hx Hcx) as (-> & ->). simpl in Hpx. injection Hpx as <- <-.
  rewrite (exlf_obs0_self _ _ _ HO) in HcE. rewrite (MRes_functional _ _ _ _ exlf_M0_unique HcE exlf_M0_res_lo0).
  simpl. lia.
Qed.

Lemma exlf_cutA : CursorCut DD Θh St5 exlf_M0 NBm UBm.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (exlf_boundA_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MSx.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

Lemma exlf_memberfrontA : MemberFront DD Θh St5 ABc exlf_M0 NBm UBm.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lo0 ∨ E = lout ∨ E = loutN ∨ E = lpB).
  { destruct (exlf_obs0_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]]; tauto. }
  assert (Hlx' : lx = lo0 ∨ lx = lout ∨ lx = lpB).
  { unfold NBm, UBm in Hlx. set_unfold in Hlx. tauto. }
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θh St5 exlf_M0 NBm UBm lx cb).
    { destruct Hlx' as [->|[->| ->]].
      - exists (cBox 0 0 0 0). left. split; [unfold NBm; set_solver|exact exlf_M0_res_lo0].
      - exists (cTree 1 0). right. split; [unfold UBm; set_solver|]. exists (cTree 0 0), Tree.
        split_and!; [exact exlf_M0_res_lout|tyat|exact vwf5_lout].
      - exists (cP 1). right. split; [unfold UBm; set_solver|]. exists (cP 0), P.
        split_and!; [exact exlf_M0_res_lpB|tyat|exact vwf5_lpB]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->|[->|[->| ->]]].
    + exists (cBox 0 0 0 0). split; [done|]. apply Front_pending; [unfold NBm; set_solver|exact exlf_M0_res_lo0].
    + exists (cTree 1 0). split; [done|].
      apply (Front_traversal _ _ _ _ (cTree 0 0) Tree); [exact exlf_lout_NBm|exact exlf_M0_res_lout|tyat|exact vwf5_lout].
    + exists (cP 0). split; [done|]. apply Front_failed; [exact St5_wo|exact exlf_M0_res_loutN|exact loutN_untraversed].
    + exists (cP 1). split; [done|].
      apply (Front_traversal _ _ _ _ (cP 0) P); [exact exlf_lpB_NBm|exact exlf_M0_res_lpB|tyat|exact vwf5_lpB].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (exlf_obs0_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      destruct (exlf_FrontA_cases _ _ HE Hf) as [(Hx & ->)|[(Hx & ->)|[(Hx & ->)|(Hx & ->)]]]; try discriminate Hx;
      destruct (exlf_boundA_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma exlf_nurserycrossA : NurseryCross DD Θh exlf_M0 NBm.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (exlf_NBm_res _ _ Hx Hcx) as (-> & ->). destruct (exlf_NBm_res _ _ Hy Hcy) as (-> & ->).
  rewrite H1 in H2. injection H2 as ->. lia.
Qed.

Lemma exlf_storewfA : StoreWF DD Θh ΣK ∅ ABc NBm UBm exlf_M0 St5.
Proof.
  destruct exlf_walk_cover_orderA as (Hw & Hc & Hn).
  split_and!; [exact exlf_completeA|apply exlf_creal_empty|exact exlf_allocwfA|exact exlf_nurseryA|exact Hw|exact Hc
    |exact exlf_disjointA|exact exlf_chainsA|exact exlf_entrymaxA|exact Hn|exact exlf_cutA| |exact exlf_memberfrontA
    |exact exlf_nurserycrossA].
  apply exlf_straddler0. intros x Hx. unfold NBm in Hx. by apply elem_of_singleton in Hx as ->.
Qed.

(** *** The first field's contract at [D_step = D_root] ([E = □], [Q = ∅]) *)

Definition exlf_Ut : LocSet := {[lo0]}.

Lemma exlf_static_A a : StaticOcc exlf_GK1 ΩBm a → a = NAtom Lo ∨ a = NRegion Ro.
Proof.
  unfold StaticOcc, exlf_GK1, ΩBm. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold ΣK in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_unfold in Ha; tauto.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). by rewrite lookup_empty in Hl.
  - destruct H as (R & s & HR & [->|Ho]).
    + unfold ABc in HR. apply lookup_singleton_Some in HR as [<- _]. tauto.
    + unfold ABc in HR. apply lookup_singleton_Some in HR as [_ <-].
      destruct Ho as (π & L & Hf & ->). apply fam_const_Some in Hf as [-> _]. tauto.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold NBm in Hl. set_unfold in Hl. subst l.
    cbn in Ha; set_unfold in Ha; tauto.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold UBm in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_unfold in Ha; tauto.
Qed.

Lemma exlf_groundedA : Grounded exlf_GK1 ΩBm exlf_M0 (fill CHole exlf_eK1) [].
Proof.
  intros a _ Ho. apply exlf_static_A in Ho. rewrite !elem_of_app. right; left.
  destruct Ho as [-> | ->]; by_decide.
Qed.

Lemma exlf_adq_eK1 : ExprAdq DD Θh exlf_eK1.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Ro → LocAdq DD Θh l).
  { intros l Hl. exists Box. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold exlf_eK1, exlf_eK2, eMk. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma exlf_frame_regionsA R :
  af_occ (judg_frame exlf_GK1 ΩBm None (Some exlf_eK1) St5 exlf_M0 [] (Some bN)) R → R = Ro.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - destruct (exlf_static_A _ Hs) as [[=]|[= ->]]. done.
  - unfold St5 in Hs. cbn in Hs. set_unfold in Hs. destruct Hs as [[= ->]|[[= ->]|[]]]; done.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (exlf_M0_keys _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. done.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exlf_adequateA : Adequate DD Θh (judg_frame exlf_GK1 ΩBm None (Some exlf_eK1) St5 exlf_M0 [] (Some bN)).
Proof.
  split_and!.
  - intros R HR. rewrite (exlf_frame_regionsA R HR). by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact exlf_adq_eK1.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exlf_GK1 in HR. cbn [tc_C] in HR.
    change (cenv_starts ∅) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exlf_GK1 in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|by rewrite lookup_empty in Hl].
  - intros R HR. rewrite (exlf_frame_regionsA R HR). exists Box. split; [reflexivity|by_decide].
  - intros b [= <-]. by_decide.
Qed.

Lemma exlf_root_jA :
  ∃ j, tconcl exlf_tK1 = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. by apply elem_of_singleton in Hl as ->.
Qed.

Theorem exlf_hypsA :
  PresHyps DD [] bN Θh St5 exlf_M0 CHole exlf_tK1 exlf_tK1 exlf_tK1 ∅ [] exlf_GK1 ΩBm exlf_eK1 tBx ΩBe ∅ exlf_Ut.
Proof.
  constructor.
  - reflexivity.
  - exact exlf_valid_tK1.
  - split_and!; [exact exlf_wlogA|exact DD_wf|exact exlf_storewfA|exact exlf_adequateA].
  - split; [set_solver|]. intros l Hl. unfold exlf_Ut in Hl. by apply elem_of_singleton in Hl as ->.
  - exact exlf_groundedA.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - split_and!; [done|reflexivity| |exact exlf_root_jA]. apply restriction_empty; [exact exlf_valid_tK1|by eexists].
  - exact exlf_valid_tK1.
  - eexists _, _, _, _. split; [reflexivity|exact exlf_AOfSort_ABc].
  - exact exlf_cc_tK1.
  - exact exlf_M0_wf.
Qed.

(** *** The first field step: [L_f = exlf_LFa], [c = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)], [c_K = ⟨0⟩(⟨0⟩)], [g = ⟨1⟩(⟨0⟩)] *)

Definition exlf_M'A : MEnv := <[exlf_lFa := replace (cBox 0 0 0 0) κB1 (cTree 1 0)]> exlf_M0.
Definition exlf_r'A : Expr := atom_rename L1x exlf_LFa exlf_eK2.
Definition exlf_sdA : StepData := lf_sd L1x exlf_LFa Lo exlf_ρ0 MkBox 1 (MkLTy Tree lout).

Lemma exlf_LFa_M0 : NAtom exlf_LFa ∉ menv_names exlf_M0.
Proof. intros (l & c & Hl & Hn)%elem_of_menv_names. unfold exlf_M0 in Hl. map_cases Hl; revert Hn; by_decide. Qed.

Lemma exlf_freshA : FreshForTransition Θh St5 exlf_M0 CHole exlf_eK1 [] (NAtom exlf_LFa).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|exact (exlf_LFa_M0 H)|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exlf_stepA : BasicStep DD [] Θh St5 exlf_M0 CHole exlf_eK1 Θh St5 exlf_M'A exlf_r'A.
Proof.
  unfold exlf_eK1, exlf_M'A, exlf_r'A. change lout with (MkLoc Lo (pos_child exlf_ρ0 (MkKey MkBox 1))).
  eapply D_Field; [exact exlf_M0_res_lo0|reflexivity|exact vwf5_lout|exact exlf_freshA].
Qed.

Lemma exlf_M0_lFa : exlf_M0 !! exlf_lFa = None.
Proof. reflexivity. Qed.

Lemma exlf_no_tgt (L : Atom) x : x ∈ (∅ : LocSet) → loc_atom x ≠ L.
Proof. set_solver. Qed.

Definition exlf_ApA : AEnv := <[Ro := Started (fam_point (fam_const DD Box Lo) [] exlf_LFa)]> ABc.

Lemma exlf_point_A : a_point DD Θh ABc Ro [] exlf_LFa = Some exlf_ApA.
Proof. apply a_point_Some. eexists _, _. split_and!; [reflexivity|constructor|reflexivity|reflexivity]. Qed.

(** ** Items 1, 4, 5: the theorem at the actual [(MkBox,1)] step *)
Theorem exlf_box1_main :
  BasicStep DD [] Θh St5 exlf_M0 CHole exlf_eK1 Θh St5 exlf_M'A exlf_r'A ∧
  NAtom exlf_LFa ∈ expr_names exlf_r'A ∧ NAtom L1x ∉ expr_names exlf_r'A ∧
  (* item 4: the field type [Tree] has the further path (Node,1) *)
  TypeOfField DD MkBox 1 Tree ∧ PathOf DD Tree [κN1] ∧
  ∃ c cK g A'' A''' D'',
    (* the theorem's own step data *)
    c = cBox 0 0 0 0 ∧ cK = cTree 0 0 ∧ g = cTree 1 0 ∧ EndOf DD Θh St5 exlf_M0 lout g ∧
    (* item 5: the selected sub-cursor moves; the other field, the root index and c's other entries stay *)
    g ≠ cK ∧ replace c κB1 g = cBox 0 1 0 0 ∧ cur_idx (replace c κB1 g) = cur_idx c ∧
    proj (replace c κB1 g) [κB1] = Some g ∧ proj c [κB1] = Some cK ∧
    proj (replace c κB1 g) [κB2] = proj c [κB2] ∧ proj c [κB2] = Some (cP 0) ∧
    proj (replace c κB1 g) [κB1; κN1] = proj g [κN1] ∧
    root_at (replace c κB1 g) [κB1] = Some 1 ∧ root_at c [κB1] = Some 0 ∧
    root_at (replace c κB1 g) [κB2] = root_at c [κB2] ∧
    (* the new key resolves along the four paths of Box *)
    (∀ q c', MRes DD Θh exlf_M'A (MkLoc exlf_LFa q) c' ↔
       (q = exlf_ρ0 ∧ c' = cBox 0 1 0 0) ∨ (q = ρB ∧ c' = cTree 1 0) ∨ (q = pBN ∧ c' = cP 0) ∨ (q = pB2 ∧ c' = cP 0)) ∧
    (∀ l c', loc_atom l ≠ exlf_LFa → MRes DD Θh exlf_M'A l c' ↔ MRes DD Θh exlf_M0 l c') ∧
    MRes DD Θh exlf_M'A lout (cTree 0 0) ∧ MWF DD Θh exlf_M'A ∧
    (* A'': L_f at R_o.ε; every strict descendant keeps L_o *)
    AEnvEq exlf_ApA A'' ∧
    ObsAt DD Θh A'' exlf_ρ0 (OLoc exlf_lFa) ∧ ObsAt DD Θh ABc exlf_ρ0 (OLoc lo0) ∧
    ObsAt DD Θh A'' ρB (OLoc lout) ∧ ObsAt DD Θh A'' pBN (OLoc loutN) ∧ ObsAt DD Θh A'' pB2 (OLoc lpB) ∧
    (∀ q l, q ≠ exlf_ρ0 → ObsAt DD Θh A'' q (OLoc l) → ObsAt DD Θh ABc q (OLoc l)) ∧
    (* N'' = {L_o^{R_o}, L_f^{R_o}} *)
    lo0 ∈ NBm ∪ {[exlf_lFa]} ∧ exlf_lFa ∈ NBm ∪ {[exlf_lFa]} ∧ MkLoc exlf_LFa ρB ∉ NBm ∪ {[exlf_lFa]} ∧
    A''' = am_aenv (repl L1x exlf_LFa) (ac_A ΩBe) ∧
    ReductPackageAt DD [] bN exlf_tK1 (MkEJ Θh exlf_GK1 ΩBm exlf_eK1 tBx ΩBe) ∅ exlf_Ut St5 exlf_M0 Θh St5
      exlf_M'A exlf_r'A CHole CHole exlf_sdA ΣK (<[exlf_lFa := LAdvField lo0 MkBox 1 (MkLTy Tree lout)]> ∅) A''
      (NBm ∪ {[exlf_lFa]}) UBm A''' ∅ D''.
Proof.
  destruct (lem_preservation_lf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlf_hypsA exlf_stepA
    (exlf_no_tgt L1x) (λ Lf c _ _, exlf_no_tgt Lf))
    as (Lf & c & cK & g & A'' & A''' & D'' & _ & Hc & HcK & Hv & _ & _ & Hend & _ & _ & HM & _ & _ & _ & HA'' & HA''' &
        _ & _ & HMwf & Hpkg).
  assert (c = cBox 0 0 0 0) as -> by exact (MRes_functional _ _ _ _ exlf_M0_unique Hc exlf_M0_res_lo0).
  assert (cK = cTree 0 0) as -> by (injection HcK as <-; reflexivity).
  assert (g = cTree 1 0) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St5_wo Hv vwf5_lout).
  unfold exlf_M'A in HM. destruct (pick_unique exlf_M0 exlf_ρ0 Lf exlf_LFa _ _ exlf_M0_lFa HM) as [-> _].
  assert (HA : AEnvEq exlf_ApA A'').
  { assert (H : opt_rel AEnvEq (Some exlf_ApA) (Some A'')) by (rewrite <-exlf_point_A; exact HA''). exact H. }
  assert (Hob : ∀ q o, ObsAt DD Θh exlf_ApA q o → ObsAt DD Θh A'' q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [exact HA|exact Ho]. }
  assert (HtyR : TyAt DD Θh exlf_ρ0 Box) by tyat.
  assert (Hres : ∀ q c', MRes DD Θh exlf_M'A (MkLoc exlf_LFa q) c' ↔
       (q = exlf_ρ0 ∧ c' = cBox 0 1 0 0) ∨ (q = ρB ∧ c' = cTree 1 0) ∨ (q = pBN ∧ c' = cP 0) ∨ (q = pB2 ∧ c' = cP 0)).
  { intros q c'. unfold exlf_M'A.
    rewrite (field_mres_new exlf_M0 exlf_LFa exlf_ρ0 Box (cBox 0 0 0 0) κB1 (cTree 1 0) q c' exlf_LFa_M0 HtyR). split.
    - intros (πc & -> & Hp & Hpr). apply paths_Box in Hp as [->|[->|[->| ->]]]; cbn in Hpr; injection Hpr as <-;
        [left|right; left|right; right; left|right; right; right]; split; reflexivity.
    - intros [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]; [exists []|exists [κB1]|exists [κB1; κN1]|exists [κB2]];
        (split_and!; [reflexivity|apply paths_Box; tauto|reflexivity]). }
  split_and!; [exact exlf_stepA|by_decide|by_decide|exact tof_MkBox_1|exact PathOf_Tree_N1|].
  exists (cBox 0 0 0 0), (cTree 0 0), (cTree 1 0), A'', A''', D''. split_and!.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hend.
  - done.
  - reflexivity.
  - apply field_root_idx.
  - apply field_proj_in.
  - reflexivity.
  - apply field_proj_out; [done|]. intros β [= _].
  - reflexivity.
  - apply field_proj_in.
  - reflexivity.
  - reflexivity.
  - apply field_root_out. intros β [= _].
  - exact Hres.
  - intros l c' Hl. exact (field_mres_old exlf_M0 exlf_LFa exlf_ρ0 (cBox 0 0 0 0) κB1 (cTree 1 0) l c' Hl).
  - apply (field_mres_old exlf_M0 exlf_LFa exlf_ρ0 (cBox 0 0 0 0) κB1 (cTree 1 0) lout (cTree 0 0));
      [done|exact exlf_M0_res_lout].
  - exact HMwf.
  - exact HA.
  - apply Hob. obs.
  - obs.
  - apply Hob. obs.
  - apply Hob. obs.
  - apply Hob. obs.
  - intros q l Hq Ho. destruct (point_obs_old DD Θh _ Ro [] exlf_LFa A'' q l HA'' Ho) as [[Hq' _]|[_ H]];
      [exfalso; by apply Hq|exact H].
  - set_solver.
  - set_solver.
  - set_unfold. intros [Hx|Hx]; discriminate Hx.
  - exact HA'''.
  - exact Hpkg.
Qed.

(** *** The second field's pre-state: the first replacement bound at [L1x^{R_o}]

    [M = M₀[L1x^{R_o} ↦ c[(MkBox,1) := g]]] with [c], [g] the first step's
    data, [C = {L1x^{R_o} ↦ advanceField L_o^{R_o} (MkBox,1) Tree@L_o^ρB}],
    [A = ABp1] (the point update at [R_o.ε]) and [N = {L_o^{R_o}, L1x^{R_o}}]:
    the first step's post-state with its fresh atom named [L1x].
    Store well-formedness is [storewf_field] at the first field's
    pre-state, not re-proved. *)

Definition exlf_MB : MEnv := <[l1x := replace (cBox 0 0 0 0) κB1 (cTree 1 0)]> exlf_M0.

Lemma exlf_L1x_M0 : NAtom L1x ∉ menv_names exlf_M0.
Proof. intros (l & c & Hl & Hn)%elem_of_menv_names. unfold exlf_M0 in Hl. map_cases Hl; revert Hn; by_decide. Qed.

Lemma exlf_point_B' : a_point DD Θh ABc Ro [] L1x = Some ABp1.
Proof. apply a_point_Some. eexists _, _. split_and!; [reflexivity|constructor|reflexivity|reflexivity]. Qed.

Lemma exlf_point_B : opt_rel AEnvEq (a_point DD Θh ABc Ro [] L1x) (Some ABp1).
Proof. by rewrite exlf_point_B'. Qed.

Lemma exlf_storewfB : StoreWF DD Θh ΣK exlf_CK1 ABp1 NBf1 UBm exlf_MB St5.
Proof.
  exact (storewf_field ΣK ∅ ABc ABp1 NBm UBm exlf_M0 St5 Lo Lo L1x MkBox 1 exlf_ρ0 Box Tree (cBox 0 0 0 0) (cTree 0 0)
    (cTree 1 0) exlf_M0_wf exlf_storewfA ltac:(obs) ltac:(unfold NBm; set_solver) ltac:(unfold UBm; set_solver)
    ltac:(tyat) tof_MkBox_1 (proj2 (FieldChain_one _ _ _ _ _) eq_refl) exlf_M0_res_lo0 eq_refl vwf5_lout exlf_point_B
    exlf_L1x_M0 ltac:(exlf_fresh_set) ltac:(apply Fresh_cenv_iff; intros ? ? Hx; done) ltac:(by apply AFresh_atom_const)
    ltac:(exlf_fresh_set) ltac:(exlf_fresh_set)).
Qed.

Lemma exlf_MB_wf : MWF DD Θh exlf_MB.
Proof.
  exact (field_mwf exlf_M0 St5 L1x Lo exlf_ρ0 Box (cBox 0 0 0 0) MkBox 1 (cTree 0 0) Tree (cTree 1 0) exlf_M0_wf
    ltac:(tyat) exlf_M0_res_lo0 tof_MkBox_1 eq_refl vwf5_lout exlf_L1x_M0).
Qed.

Lemma exlf_wlogB : WLog (AllocPos DD Θh exlf_MB) St5.
Proof. exact (field_wlog exlf_M0 St5 L1x exlf_ρ0 (cBox 0 0 0 0) κB1 (cTree 1 0) exlf_L1x_M0 exlf_wlogA). Qed.

Lemma exlf_AOfSort_ABp1 : AOfSort DD Θh ABp1.
Proof. exact (lf_AOfSort_point DD Θh ABc Ro [] L1x ABp1 exlf_AOfSort_ABc exlf_point_B). Qed.

Lemma exlf_MB_res_l1x : MRes DD Θh exlf_MB l1x (cBox 0 1 0 0).
Proof. apply (MRes_at _ _ _ _ _ Box Box); [reflexivity|reflexivity|constructor]. Qed.

Lemma exlf_static_B a : StaticOcc exlf_GK2 ΩBf1 a → a = NAtom Lo ∨ a = NRegion Ro ∨ a = NAtom L1x.
Proof.
  unfold StaticOcc, exlf_GK2, ΩBf1. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold ΣK in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_unfold in Ha; tauto.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold exlf_CK1 in Hl. map_cases Hl.
    cbn in Ha. set_unfold in Ha. tauto.
  - destruct H as (R & s & HR & [->|Ho]).
    + unfold ABp1 in HR. apply lookup_singleton_Some in HR as [<- _]. tauto.
    + unfold ABp1 in HR. apply lookup_singleton_Some in HR as [_ <-].
      destruct Ho as (π & L & Hf & ->). unfold fam_point in Hf. destruct (decide (π = [])).
      * injection Hf as <-. tauto.
      * apply fam_const_Some in Hf as [-> _]. tauto.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold NBf1, NBm in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_unfold in Ha; tauto.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold UBm in Hl. set_unfold in Hl.
    destruct Hl as [-> | ->]; cbn in Ha; set_unfold in Ha; tauto.
Qed.

Lemma exlf_groundedB : Grounded exlf_GK2 ΩBf1 exlf_MB (fill CHole exlf_eK2) [].
Proof.
  intros a _ Ho. apply exlf_static_B in Ho. rewrite !elem_of_app. right; left.
  destruct Ho as [->|[-> | ->]]; by_decide.
Qed.

Lemma exlf_MB_keys l c : exlf_MB !! l = Some c → pos_region (loc_pos l) = Ro.
Proof. intros Hl. unfold exlf_MB, exlf_M0 in Hl. map_cases Hl; reflexivity. Qed.

Lemma exlf_frame_regionsB R :
  af_occ (judg_frame exlf_GK2 ΩBf1 None (Some exlf_eK2) St5 exlf_MB [] (Some bN)) R → R = Ro.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - destruct (exlf_static_B _ Hs) as [[=]|[[= ->]|[=]]]. done.
  - unfold St5 in Hs. cbn in Hs. set_unfold in Hs. destruct Hs as [[= ->]|[[= ->]|[]]]; done.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (exlf_MB_keys _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. done.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exlf_adequateB : Adequate DD Θh (judg_frame exlf_GK2 ΩBf1 None (Some exlf_eK2) St5 exlf_MB [] (Some bN)).
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Ro → LocAdq DD Θh l).
  { intros l Hl. exists Box. rewrite Hl. split; [reflexivity|by_decide]. }
  split_and!.
  - intros R HR. rewrite (exlf_frame_regionsB R HR). by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. unfold exlf_eK2, eMk. cbn.
    repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
      (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exlf_GK2 in HR. cbn [tc_C] in HR.
    change exlf_CK1 with (<[l1x := LAdvField lo0 MkBox 1 (MkLTy Tree lout)]> (∅ : CEnv)) in HR.
    apply cenv_starts_insert in HR as [HR|HR].
    + cbn in HR. by apply elem_of_nil in HR.
    + change (cenv_starts ∅) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exlf_GK2 in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold exlf_CK1 in Hl. map_cases Hl. cbn in Ht. apply elem_of_list_singleton in Ht as ->.
    exists Box. split_and!; [reflexivity|by_decide|by_decide].
  - intros R HR. rewrite (exlf_frame_regionsB R HR). exists Box. split; [reflexivity|by_decide].
  - intros b [= <-]. by_decide.
Qed.

Lemma exlf_root_jB :
  ∃ j, tconcl exlf_tK2 = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. by apply elem_of_singleton in Hl as ->.
Qed.

Theorem exlf_hypsB :
  PresHyps DD [] bN Θh St5 exlf_MB CHole exlf_tK2 exlf_tK2 exlf_tK2 ∅ [] exlf_GK2 ΩBf1 exlf_eK2 tBx ΩBe ∅ exlf_Ut.
Proof.
  constructor.
  - reflexivity.
  - exact exlf_valid_tK2.
  - split_and!; [exact exlf_wlogB|exact DD_wf|exact exlf_storewfB|exact exlf_adequateB].
  - split; [set_solver|]. intros l Hl. unfold exlf_Ut in Hl. by apply elem_of_singleton in Hl as ->.
  - exact exlf_groundedB.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - split_and!; [done|reflexivity| |exact exlf_root_jB]. apply restriction_empty; [exact exlf_valid_tK2|by eexists].
  - exact exlf_valid_tK2.
  - eexists _, _, _, _. split; [reflexivity|exact exlf_AOfSort_ABp1].
  - exact exlf_cc_tK2.
  - exact exlf_MB_wf.
Qed.

(** *** The second field step: [L_f = exlf_LFb], [c = M(L1x^{R_o}) = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨0⟩)], [c_K = ⟨0⟩], [g = ⟨1⟩] *)

Definition exlf_M'B : MEnv := <[exlf_lFb := replace (cBox 0 1 0 0) κB2 (cP 1)]> exlf_MB.
Definition exlf_r'B : Expr := atom_rename L2x exlf_LFb eMk.
Definition exlf_sdB : StepData := lf_sd L2x exlf_LFb L1x exlf_ρ0 MkBox 2 (MkLTy P lpB).

Lemma exlf_LFb_MB : NAtom exlf_LFb ∉ menv_names exlf_MB.
Proof.
  intros (l & c & Hl & Hn)%elem_of_menv_names. unfold exlf_MB, exlf_M0 in Hl. map_cases Hl; revert Hn; by_decide.
Qed.

Lemma exlf_freshB : FreshForTransition Θh St5 exlf_MB CHole exlf_eK2 [] (NAtom exlf_LFb).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|exact (exlf_LFb_MB H)|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exlf_stepB : BasicStep DD [] Θh St5 exlf_MB CHole exlf_eK2 Θh St5 exlf_M'B exlf_r'B.
Proof.
  unfold exlf_eK2, exlf_M'B, exlf_r'B. change lpB with (MkLoc Lo (pos_child exlf_ρ0 (MkKey MkBox 2))).
  eapply D_Field; [exact exlf_MB_res_l1x|reflexivity|exact vwf5_lpB|exact exlf_freshB].
Qed.

Lemma exlf_MB_lFb : exlf_MB !! exlf_lFb = None.
Proof. reflexivity. Qed.

Definition exlf_ApB : AEnv := <[Ro := Started (fam_point (fam_point (fam_const DD Box Lo) [] L1x) [] exlf_LFb)]> ABp1.

Lemma exlf_point_B2 : a_point DD Θh ABp1 Ro [] exlf_LFb = Some exlf_ApB.
Proof. apply a_point_Some. eexists _, _. split_and!; [reflexivity|constructor|reflexivity|reflexivity]. Qed.

(** ** Item 2: the theorem at the [(MkBox,2)] step, after the [(MkBox,1)] replacement *)
Theorem exlf_box2_main :
  BasicStep DD [] Θh St5 exlf_MB CHole exlf_eK2 Θh St5 exlf_M'B exlf_r'B ∧
  exlf_r'B = eMk ∧ NAtom L2x ∉ expr_names exlf_r'B ∧
  (* item 2: the argument [L1x^{R_o}] is the earlier advanceField's, its replacement in [M] *)
  exlf_CK1 !! l1x = Some (LAdvField lo0 MkBox 1 (MkLTy Tree lout)) ∧ l1x ∈ NBf1 ∧
  FieldChain DD exlf_CK1 (MkLoc Lo exlf_ρ0) MkBox 2 l1x ∧
  exlf_MB = <[l1x := replace (cBox 0 0 0 0) κB1 (cTree 1 0)]> exlf_M0 ∧
  ∃ c cK g A'' A''' D'',
    c = cBox 0 1 0 0 ∧ cK = cP 0 ∧ g = cP 1 ∧ EndOf DD Θh St5 exlf_MB lpB g ∧
    (* the earlier replacement is c's (MkBox,1) entry and survives this one *)
    proj c [κB1] = Some (cTree 1 0) ∧ proj (replace c κB2 g) [κB1] = proj c [κB1] ∧
    g ≠ cK ∧ replace c κB2 g = cBox 0 1 0 1 ∧ cur_idx (replace c κB2 g) = cur_idx c ∧
    proj (replace c κB2 g) [κB2] = Some g ∧ proj c [κB2] = Some cK ∧
    MRes DD Θh exlf_M'B exlf_lFb (cBox 0 1 0 1) ∧ MRes DD Θh exlf_M'B (MkLoc exlf_LFb pB2) (cP 1) ∧
    MRes DD Θh exlf_M'B (MkLoc exlf_LFb ρB) (cTree 1 0) ∧
    MRes DD Θh exlf_M'B l1x (cBox 0 1 0 0) ∧ MRes DD Θh exlf_M'B lo0 (cBox 0 0 0 0) ∧ MWF DD Θh exlf_M'B ∧
    (* A'': L_f at R_o.ε, where A observed L1x; the descendants keep L_o *)
    AEnvEq exlf_ApB A'' ∧ ObsAt DD Θh ABp1 exlf_ρ0 (OLoc l1x) ∧ ObsAt DD Θh A'' exlf_ρ0 (OLoc exlf_lFb) ∧
    ObsAt DD Θh A'' ρB (OLoc lout) ∧ ObsAt DD Θh A'' pB2 (OLoc lpB) ∧
    (* N'' = {L_o^{R_o}, L1x^{R_o}, L_f^{R_o}} *)
    lo0 ∈ NBf1 ∪ {[exlf_lFb]} ∧ l1x ∈ NBf1 ∪ {[exlf_lFb]} ∧ exlf_lFb ∈ NBf1 ∪ {[exlf_lFb]} ∧
    A''' = am_aenv (repl L2x exlf_LFb) (ac_A ΩBe) ∧
    ReductPackageAt DD [] bN exlf_tK2 (MkEJ Θh exlf_GK2 ΩBf1 exlf_eK2 tBx ΩBe) ∅ exlf_Ut St5 exlf_MB Θh St5
      exlf_M'B exlf_r'B CHole CHole exlf_sdB ΣK (<[exlf_lFb := LAdvField l1x MkBox 2 (MkLTy P lpB)]> exlf_CK1) A''
      (NBf1 ∪ {[exlf_lFb]}) UBm A''' ∅ D''.
Proof.
  destruct (lem_preservation_lf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlf_hypsB exlf_stepB
    (exlf_no_tgt L2x) (λ Lf c _ _, exlf_no_tgt Lf))
    as (Lf & c & cK & g & A'' & A''' & D'' & _ & Hc & HcK & Hv & _ & _ & Hend & _ & _ & HM & _ & _ & _ & HA'' & HA''' &
        _ & _ & HMwf & Hpkg).
  assert (c = cBox 0 1 0 0) as -> by exact (MRes_functional _ _ _ _ (proj2 exlf_MB_wf) Hc exlf_MB_res_l1x).
  assert (cK = cP 0) as -> by (injection HcK as <-; reflexivity).
  assert (g = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St5_wo Hv vwf5_lpB).
  unfold exlf_M'B in HM. destruct (pick_unique exlf_MB exlf_ρ0 Lf exlf_LFb _ _ exlf_MB_lFb HM) as [-> _].
  assert (HA : AEnvEq exlf_ApB A'').
  { assert (H : opt_rel AEnvEq (Some exlf_ApB) (Some A'')) by (rewrite <-exlf_point_B2; exact HA''). exact H. }
  assert (Hob : ∀ q o, ObsAt DD Θh exlf_ApB q o → ObsAt DD Θh A'' q o).
  { intros q o Ho. unfold ObsAt in *. eapply Observe_proper_1; [exact HA|exact Ho]. }
  assert (HtyR : TyAt DD Θh exlf_ρ0 Box) by tyat.
  assert (Hnew : ∀ πc c', PathOf DD Box πc → proj (cBox 0 1 0 1) πc = Some c' →
    MRes DD Θh exlf_M'B (MkLoc exlf_LFb (pos_extend exlf_ρ0 πc)) c').
  { intros πc c' Hp Hpr. unfold exlf_M'B.
    apply (field_mres_at exlf_MB exlf_LFb exlf_ρ0 Box (cBox 0 1 0 0) κB2 (cP 1) πc c' exlf_LFb_MB HtyR). by split. }
  split_and!; [exact exlf_stepB|reflexivity|by_decide|reflexivity|unfold NBf1, NBm; set_solver| |reflexivity|].
  { split_and!; [lia|done|]. exists [Lo; L1x]. split_and!; [done|done|done|].
    intros k H1 H2. assert (k = 1) as -> by lia. exists L1x, Lo, Tree. split_and!; [done|done|apply tof_MkBox_1|reflexivity]. }
  exists (cBox 0 1 0 0), (cP 0), (cP 1), A'', A''', D''. split_and!.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hend.
  - reflexivity.
  - apply field_proj_out; [done|]. intros β [= _].
  - done.
  - reflexivity.
  - apply field_root_idx.
  - apply field_proj_in.
  - reflexivity.
  - apply (Hnew []); [constructor|reflexivity].
  - apply (Hnew [κB2]); [apply paths_Box; tauto|reflexivity].
  - apply (Hnew [κB1]); [apply paths_Box; tauto|reflexivity].
  - apply (field_mres_old exlf_MB exlf_LFb exlf_ρ0 (cBox 0 1 0 0) κB2 (cP 1) l1x (cBox 0 1 0 0));
      [done|exact exlf_MB_res_l1x].
  - apply (field_mres_old exlf_MB exlf_LFb exlf_ρ0 (cBox 0 1 0 0) κB2 (cP 1) lo0 (cBox 0 0 0 0)); [done|].
    apply (MRes_at _ _ _ _ _ Box Box); [reflexivity|reflexivity|constructor].
  - exact HMwf.
  - exact HA.
  - obs.
  - apply Hob. obs.
  - apply Hob. obs.
  - apply Hob. obs.
  - unfold NBf1, NBm. set_solver.
  - unfold NBf1, NBm. set_solver.
  - set_solver.
  - exact HA'''.
  - exact Hpkg.
Qed.

(** ** The proof's components at the first [MkBox] field (component lemmas) *)
Example exlf_box1_components :
  (* lf_inversion: the continuation premise is [exlf_tK2], at [A]'s point update and [N ∪ {L1x^{R_o}}] *)
  (∃ k Ak Ok, k = exlf_tK2 ∧ AEnvEq Ak ABp1 ∧ AlCtxEq ΩBe Ok ∧
     tconcl k = JExp (MkEJ Θh (MkTyCtx ∅ ΣK (<[l1x := LAdvField lo0 MkBox 1 (MkLTy Tree lout)]> ∅))
       (MkAlCtx Ak (NBm ∪ {[l1x]}) UBm) exlf_eK2 tBx Ok)) ∧
  (* lf_typing: the exact reduct, typed at [L_f] *)
  am_expr (repl L1x exlf_LFa) exlf_eK2 = exlf_r'A ∧
  opt_rel AEnvEq (a_point DD Θh ABc Ro [] exlf_LFa) (Some (am_aenv (repl L1x exlf_LFa) ABp1)) ∧
  Typing DD [] (JExp (MkEJ Θh (MkTyCtx ∅ ΣK (<[exlf_lFa := LAdvField lo0 MkBox 1 (MkLTy Tree lout)]> ∅))
    (MkAlCtx (am_aenv (repl L1x exlf_LFa) ABp1) (NBm ∪ {[exlf_lFa]}) UBm) (am_expr (repl L1x exlf_LFa) exlf_eK2)
    (am_lty (repl L1x exlf_LFa) tBx)
    (MkAlCtx (am_aenv (repl L1x exlf_LFa) ABc) (am_locset (repl L1x exlf_LFa) ∅) (am_locset (repl L1x exlf_LFa) exlf_Ut)))) ∧
  (* grounded_lf: containment at the reduct *)
  Grounded (MkTyCtx ∅ ΣK (<[exlf_lFa := LAdvField lo0 MkBox 1 (MkLTy Tree lout)]> ∅))
    (MkAlCtx exlf_ApA (NBm ∪ {[exlf_lFa]}) UBm) exlf_M'A (fill CHole exlf_r'A) [].
Proof.
  assert (HSf : ¬ StaticOcc exlf_GK1 ΩBm (NAtom exlf_LFa)) by (intros [H|H]%exlf_static_A; discriminate H).
  split_and!.
  - destruct (lf_inversion DD [] exlf_tK1 Θh ∅ ΣK ∅ ABc NBm UBm L1x Lo exlf_ρ0 MkBox 1 (MkLTy Tree lout) exlf_eK2 tBx ΩBe
      exlf_valid_tK1 eq_refl) as (k & Ak & Ok & HD & _ & Hk & HAk & HOk & _).
    exists k, Ak, Ok. injection HD as <-. split_and!; [done| |done|exact Hk].
    cbn [pos_region pos_path] in HAk. rewrite exlf_point_B' in HAk. by symmetry.
  - reflexivity.
  - apply (lf_typing DD [] exlf_tK2 Θh ∅ ΣK ∅ ABc NBm UBm L1x Lo exlf_ρ0 MkBox 1 (MkLTy Tree lout) exlf_eK2 tBx ABp1
      ΩBe ABc ∅ exlf_Ut exlf_LFa exlf_valid_tK2 exlf_cc_tK2 eq_refl exlf_point_B ltac:(done) ltac:(obs)
      ltac:(unfold ΣK; set_solver) exlf_fresh_tK1 ltac:(by_decide) HSf ltac:(by_decide)).
  - apply (lf_typing DD [] exlf_tK2 Θh ∅ ΣK ∅ ABc NBm UBm L1x Lo exlf_ρ0 MkBox 1 (MkLTy Tree lout) exlf_eK2 tBx ABp1
      ΩBe ABc ∅ exlf_Ut exlf_LFa exlf_valid_tK2 exlf_cc_tK2 eq_refl exlf_point_B ltac:(done) ltac:(obs)
      ltac:(unfold ΣK; set_solver) exlf_fresh_tK1 ltac:(by_decide) HSf ltac:(by_decide)).
  - apply (grounded_lf DD Θh ∅ ΣK ∅ ABc NBm UBm exlf_M0 CHole L1x Lo exlf_ρ0 MkBox 1 (MkLTy Tree lout) exlf_eK2 exlf_r'A
      [] exlf_LFa _ (cBox 0 0 0 0) (cTree 0 0) exlf_ApA exlf_groundedA exlf_fresh_tK1 exlf_M0_lFa exlf_M0_res_lo0
      exlf_M0_res_lout).
    + cbn [pos_region pos_path]. by rewrite exlf_point_A.
    + intros a Ha Hne. unfold exlf_eK2, eMk in Ha. cbn in Ha.
      repeat (apply elem_of_cons in Ha as [->|Ha]; [first [by_decide|done]|]). by apply elem_of_nil in Ha.
Qed.

(** ** The field value at the two [MkBox] steps (component lemmas)

    At [j = 1] the chain is [L_0^ρ = L'^ρ]; at [j = 2] its link
    [L1x^{R_o}] names [L_0^{R_o}], which realization resolves, and the
    projection at [(MkBox,2)] is carried back to [c]. *)
Example exlf_box_field_values :
  MRes DD Θh exlf_M0 lout (cTree 0 0) ∧ EndOf DD Θh St5 exlf_M0 lout (cTree 1 0) ∧
  MRes DD Θh exlf_MB lpB (cP 0) ∧ EndOf DD Θh St5 exlf_MB lpB (cP 1) ∧
  (∀ ρ', AllocPos DD Θh exlf_M'B ρ' ↔ AllocPos DD Θh exlf_MB ρ').
Proof.
  assert (Hch : FieldChain DD exlf_CK1 (MkLoc Lo exlf_ρ0) MkBox 2 l1x).
  { split_and!; [lia|done|]. exists [Lo; L1x]. split_and!; [done|done|done|].
    intros k H1 H2. assert (k = 1) as -> by lia. exists L1x, Lo, Tree. split_and!; [done|done|apply tof_MkBox_1|reflexivity]. }
  pose proof exlf_storewfB as (_ & HcrB & _).
  split_and!.
  - exact (field_value_mres exlf_M0 St5 ∅ Lo Lo exlf_ρ0 Box MkBox 1 Tree (cBox 0 0 0 0) (cTree 0 0) exlf_M0_wf
      (exlf_creal_empty St5) ltac:(tyat) tof_MkBox_1 (proj2 (FieldChain_one _ _ _ _ _) eq_refl) exlf_M0_res_lo0 eq_refl).
  - exact (field_endof exlf_M0 St5 ∅ Lo Lo exlf_ρ0 Box MkBox 1 Tree (cBox 0 0 0 0) (cTree 0 0) (cTree 1 0) exlf_M0_wf
      (exlf_creal_empty St5) ltac:(tyat) tof_MkBox_1 (proj2 (FieldChain_one _ _ _ _ _) eq_refl) exlf_M0_res_lo0 eq_refl
      vwf5_lout).
  - exact (field_value_mres exlf_MB St5 exlf_CK1 Lo L1x exlf_ρ0 Box MkBox 2 P (cBox 0 1 0 0) (cP 0) exlf_MB_wf HcrB
      ltac:(tyat) tof_MkBox_2 Hch exlf_MB_res_l1x eq_refl).
  - exact (field_endof exlf_MB St5 exlf_CK1 Lo L1x exlf_ρ0 Box MkBox 2 P (cBox 0 1 0 0) (cP 0) (cP 1) exlf_MB_wf HcrB
      ltac:(tyat) tof_MkBox_2 Hch exlf_MB_res_l1x eq_refl vwf5_lpB).
  - intros ρ'. exact (lem_allocpos_step_field exlf_MB St5 exlf_LFb L1x exlf_ρ0 Box (cBox 0 1 0 0) κB2 (cP 0) P (cP 1) ρ'
      exlf_LFb_MB (ltac:(tyat) : TyAt DD Θh exlf_ρ0 Box) exlf_MB_res_l1x eq_refl vwf5_lpB).
Qed.
