(** * lem:preservation-lv: examples

    Each example is labelled by what it is checked at:
    - full configuration: a [CfgWF] witness, every clause proved, and an
      actual [BasicStep] fed to [lv_package_cfg] (which follows from
      [lem_preservation_lv]);
    - full step: an actual [BasicStep] at actual valid trees, every field of
      [PresHyps] discharged, fed to [lem_preservation_lv];
    - predicate-only: a predicate evaluated on chosen data.

    No initial configuration has a typable D-Let-Val focus: the value's
    location must be in Σ (T-Concrete-Loc, T-Var with Γ's range in Σ), and
    swf:complete then asks a written value there, while an initial Σ is
    empty. The examples therefore use one hand-built state after a [Leaf]
    is written at the bootstrap location: [Θ = {R_b ↦ Tree, R₂ ↦ P}],
    [S = [(R_b.ε[0], Leaf)]], [M = {L_b^{R_b} ↦ ⟨0⟩(⟨0⟩)}], at components
    [Σ = {L_b^{R_b}}], [C = ∅], [N = ∅], [U = {L_b^{R_b}}] and [A = ∅] or
    [{R₂ ↦ φ}]. Its store well-formedness ([exlv_storewf], all fourteen
    clauses) takes claims-walk, claims-cover, node-order, cursor-cut and
    claims-disjoint from [Examples.MaxStamp]'s checked finite checks; the
    other clauses hold with [N = ∅] and no location observed by [A].
    Adequacy, containment and the write log are [exlv_adequate],
    [exlv_grounded], [exlv_wlog]. [Tree@L_b^{R_b}] is [tT].

    1. [exlv_cfg_loc] (full configuration; item: location-valued
       substitution): [⟨Θ;S;M; let x : tT = L_b^{R_b} in x⟩] is
       well-formed ([exlv_cfgwf1]); its D-Let-Val step's exact reduct is
       [L_b^{R_b}], and the package holds at the witness's node, [Q = ∅].
    2. [exlv_var_subst] (full step; item: variable-valued substitution with
       capture avoidance, Γ nonempty): at Γ = {y ↦ tT} (the binding an
       outer [let y] puts in Γ; [D_step = D_root], [Q = ∅], [p = ε]),
       [let x : tT = y in let y : tT = L_b^{R_b} in x] steps to [osub]'s
       exact reduct [let y_f : tT = L_b^{R_b} in y], [y_f = MkVar 52]: the
       inner binder is renamed and the substituted [y] stays free, bound by
       Γ. Every [PresHyps] field is discharged ([exlv_hyps2]) and
       [ReductPackageAt] holds at the unchanged components.
       [exlv_capture] (predicate-only): plain [vsub] captures [y] there.
    3. [exlv_rooted_unused] (full step; items: rooted step with nonempty
       [Q] under a nonempty context, unused substitution, target pair
       distinct from the redex's own outputs): the whole expression is
       [let z : tT = (let x : tT = L_b^{R_b} in w) in
        letloc L₂^{R₂} = start R₂ P in let q = MkP L₂^{R₂} [] in z] at
       Γ = {w ↦ tT}, [A = {R₂ ↦ φ}]; [E_out = let z = □ in …].
       [Q = {R₉}]: [D_root = rq_tree Q] of the root T-Let (valid by
       [TValid_rq]), [D₀ = rq_tree Q D_step] at [p = [0]], [D_step] its
       restriction ([exlv_rs_tstep3], [exlv_restriction]: [R₉] inert and
       unresolved). The target pair is the root's own outputs
       [(∅, {L_b^{R_b}, L₂^{R₂}})], which differ from [D_step]'s own
       [(∅, {L_b^{R_b}})] (the continuation writes [MkP] at [L₂^{R₂}]).
       [x] is not free in [w]: the reduct is [w], naming neither [L_b] nor
       [R_b] (the annotation's and the value's names); the package's
       containment clause (rp:grounded, at the whole reduct [let z = w in …])
       is exhibited, those names being in [M]. Every [PresHyps] field is
       discharged ([exlv_hyps3]).

    Not covered: a target pair with a nonempty pending set, or a root whose
    outputs differ in [N] (the state has [N = ∅]; a pending location would
    need an observing allocation environment and the store clauses that
    read it). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Subst Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc Admission Results.Admission
  Rename Dynamic Results.Dynamic ValSubst Results.ValSubst OpSubst Results.OpSubst StoreWF Results.StoreWF Package
  Results.Restriction Results.InertRestore Results.InertWeaken Results.Rooted Results.DAppCensus
  Results.PreservationLV Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing
  Examples.Admission.
From SoCal Require Examples.MaxStamp.

Module MS := Examples.MaxStamp.

Notation exlv_vleaf := Examples.Traversal.leaf.
Notation exlv_R2 := (MkRegion 52).
Notation exlv_L2 := (MkAtom 52).
Notation exlv_R9 := (MkRegion 59).
Notation exlv_x := (MkVar 50).
Notation exlv_y := (MkVar 51).
Notation exlv_z := (MkVar 53).
Notation exlv_w := (MkVar 54).
Notation exlv_q := (MkVar 55).

(** ** The state: one [Leaf] written at the bootstrap location *)

Definition exlv_Θ : Theta := {[Rb := Tree; exlv_R2 := P]}.
Definition exlv_S : Store := [(MkAddr pR 0, Leaf)].
Definition exlv_M : MEnv := {[lr Lb := cTree 0 0]}.
Definition exlv_Σ : LocSet := {[lr Lb]}.
Definition exlv_U : LocSet := {[lr Lb]}.
Definition exlv_A2 : AEnv := {[exlv_R2 := Unstarted]}.

(** The allocation environments the examples use: no key, or [R₂] unstarted. *)
Definition exlv_AOk (A : AEnv) : Prop := ∀ R s, A !! R = Some s → R = exlv_R2 ∧ s = Unstarted.

Lemma exlv_AOk_empty : exlv_AOk ∅.
Proof. intros R s H. by rewrite lookup_empty in H. Qed.

Lemma exlv_AOk_A2 : exlv_AOk exlv_A2.
Proof. intros R s H. unfold exlv_A2 in H. by apply lookup_singleton_Some in H as [<- <-]. Qed.

Lemma exlv_ty : MKeysTyped DD exlv_Θ exlv_M.
Proof.
  intros l c Hl. unfold exlv_M in Hl. apply lookup_singleton_Some in Hl as [<- <-].
  exists Tree, Tree. split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply cTree_IsCursor].
Qed.

Lemma exlv_mwf : MWF DD exlv_Θ exlv_M.
Proof.
  split; [apply exlv_ty|]. intros l1 l2 c1 c2 H1 H2 _. unfold exlv_M in H1, H2.
  apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _].
Qed.

Lemma exlv_wo : WriteOnce exlv_S.
Proof. by_decide. Qed.

Lemma exlv_tag : TagAt exlv_S pR 0 Leaf.
Proof. split; [exact exlv_wo|by exists 0]. Qed.

Lemma exlv_res : MRes DD exlv_Θ exlv_M (lr Lb) (cTree 0 0).
Proof. apply MRes_exact; [exact exlv_ty|reflexivity]. Qed.

Lemma exlv_vwf : VWF DD exlv_S pR (cTree 0 0) Tree (cTree 1 0).
Proof. apply VWF_iff_tree. exists (exlv_vleaf pR 0 0). split; [apply leaf_valid, exlv_tag|reflexivity]. Qed.

Lemma exlv_wlog : WLog (AllocPos DD exlv_Θ exlv_M) exlv_S.
Proof.
  apply (MS.wlog_root exlv_Θ exlv_M Lb Rb Tree (cTree 0 0)); [reflexivity|reflexivity|apply cTree_IsCursor|by_decide|exact exlv_wo].
Qed.

Definition exlv_ms : list MS.mem := [MS.Mem (lr Lb) (cTree 0 0) Tree (cTree 1 0) (exlv_vleaf pR 0 0)].

Lemma exlv_ms_locs : MS.locs exlv_ms = exlv_U.
Proof. unfold MS.locs, exlv_U. simpl. set_solver. Qed.

Lemma exlv_ms_ok : Forall (MS.MemOK exlv_Θ exlv_S exlv_M) exlv_ms.
Proof.
  apply Forall_cons; split; [|apply Forall_nil_2].
  split_and!; [exact exlv_res|tyat|apply leaf_valid, exlv_tag|reflexivity].
Qed.

Lemma exlv_keys l c : exlv_M !! l = Some c → pos_region (loc_pos l) = Rb.
Proof. intros Hl. unfold exlv_M in Hl. by apply lookup_singleton_Some in Hl as [<- _]. Qed.

Lemma exlv_claims :
  ClaimsWalk DD exlv_Θ exlv_S exlv_M exlv_U ∧ ClaimsCover DD exlv_Θ exlv_S exlv_M exlv_U ∧
  NodeOrder DD exlv_Θ exlv_S exlv_M exlv_U ∧ CursorCut DD exlv_Θ exlv_S exlv_M ∅ exlv_U ∧
  ClaimsDisjoint DD exlv_Θ exlv_S exlv_M exlv_U.
Proof.
  rewrite <-exlv_ms_locs.
  destruct (MS.clauses_of_checks exlv_Θ exlv_S exlv_M exlv_ms exlv_mwf exlv_ms_ok eq_refl _
    (λ ρ, MS.alloc_region exlv_Θ exlv_M Rb Tree ρ exlv_keys eq_refl) eq_refl) as (? & ? & ? & ?).
  split_and!; try done. exact (MS.disjoint_of_checks exlv_Θ exlv_S exlv_M exlv_ms exlv_mwf exlv_ms_ok eq_refl).
Qed.

Lemma exlv_no_loc_obs A R π E : exlv_AOk A → ¬ Observe DD exlv_Θ A R π (OLoc E).
Proof.
  intros HA (τR & _ & _ & [(_ & [=])|(f & L & Hf & _ & _)]). by destruct (HA _ _ Hf) as [_ [=]].
Qed.

(** All fourteen clauses, at [Σ = {L_b^{R_b}}], [C = ∅], [N = ∅],
    [U = {L_b^{R_b}}]. *)
Theorem exlv_storewf A : exlv_AOk A → StoreWF DD exlv_Θ exlv_Σ ∅ A ∅ exlv_U exlv_M exlv_S.
Proof.
  intros HA. destruct exlv_claims as (Hw & Hc & Hn & Hcut & Hd).
  assert (Hno := exlv_no_loc_obs A). split_and!.
  - intros l Hl. unfold exlv_Σ in Hl. apply elem_of_singleton in Hl as ->. exists (cTree 0 0).
    split; [exact exlv_res|]. exists Tree, (cTree 1 0). split; [tyat|exact exlv_vwf].
  - intros l le Hl. by rewrite lookup_empty in Hl.
  - split.
    + intros R HR (Lx & π & c & _ & (π0 & π1 & τR & τ0 & c0 & HM & _)). destruct (HA _ _ HR) as [-> _].
      apply exlv_keys in HM. discriminate HM.
    + intros R π E HO. by destruct (Hno R π E HA).
  - intros l Hl. by apply not_elem_of_empty in Hl.
  - exact Hw.
  - exact Hc.
  - exact Hd.
  - split_and!.
    + intros x y cx cy Hx. by apply not_elem_of_empty in Hx.
    + intros x l1 l2 le1 le2 Hx. by apply not_elem_of_empty in Hx.
    + intros R π E HO. by destruct (Hno R π E HA).
  - intros R π E x cx cE HO. by destruct (Hno R π E HA).
  - exact Hn.
  - exact Hcut.
  - intros R π E x HO. by destruct (Hno R π E HA).
  - intros R π E lx HO. by destruct (Hno R π E HA).
  - intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx. by apply not_elem_of_empty in Hx.
Qed.

(** ** Names, containment and adequacy at the state *)

(** The typing environments the examples use: every entry [Tree@L_b^{R_b}]. *)
Definition exlv_ΓOk (Γ : TEnv) : Prop := ∀ x t, Γ !! x = Some t → t = tT.

Lemma exlv_menv_names : menv_names exlv_M = [NAtom Lb; NRegion Rb].
Proof. unfold menv_names, exlv_M. by rewrite map_to_list_singleton. Qed.

Lemma exlv_names_tT a : a ∈ lty_names tT → a = NAtom Lb ∨ a = NRegion Rb.
Proof. cbn. intros Ha. apply elem_of_cons in Ha as [->|Ha]; [by left|]. apply elem_of_list_singleton in Ha as ->. by right. Qed.

Lemma exlv_static_names Γ A a : exlv_ΓOk Γ → exlv_AOk A → sort_of a ≠ 2 →
  StaticOcc (MkTyCtx Γ exlv_Σ ∅) (MkAlCtx A ∅ exlv_U) a →
  a = NAtom Lb ∨ a = NRegion Rb ∨ (a = NRegion exlv_R2 ∧ is_Some (A !! exlv_R2)).
Proof.
  intros HΓ HA Hs Hocc. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in Hocc.
  destruct Hocc as [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & [->|Hn]); [exfalso; by apply Hs|]. rewrite (HΓ _ _ Hx) in Hn.
    destruct (exlv_names_tT _ Hn) as [->| ->]; tauto.
  - unfold exlv_Σ in H. apply locset_names_singleton in H. destruct (exlv_names_tT _ H) as [->| ->]; tauto.
  - change (cenv_names ∅) with (@nil Name) in H. by apply elem_of_nil in H.
  - destruct H as (R & s & HR & [->|Hs']); destruct (HA _ _ HR) as [-> ->]; [|done].
    right; right. split; [done|by eexists].
  - by apply locset_names_empty in H.
  - unfold exlv_U in H. apply locset_names_singleton in H. destruct (exlv_names_tT _ H) as [->| ->]; tauto.
Qed.

(** def:grounded at the state, for a whole expression naming [A]'s keys. *)
Lemma exlv_grounded Γ A e : exlv_ΓOk Γ → exlv_AOk A → (is_Some (A !! exlv_R2) → NRegion exlv_R2 ∈ expr_names e) →
  Grounded (MkTyCtx Γ exlv_Σ ∅) (MkAlCtx A ∅ exlv_U) exlv_M e [].
Proof.
  intros HΓ HA He a Hs Hocc. rewrite exlv_menv_names, !elem_of_app.
  destruct (exlv_static_names Γ A a HΓ HA Hs Hocc) as [->|[->|[-> HR]]].
  - left. by left.
  - left. right. by left.
  - right. left. by apply He.
Qed.

Lemma exlv_declared_Tree : Declared DD Tree.
Proof. exists (MkDataDecl Tree [(Leaf, []); (Node, [P; Tree; Tree])]). split; [set_solver|reflexivity]. Qed.

Lemma exlv_declared_P : Declared DD P.
Proof. exists (MkDataDecl P [(MkP, [])]). split; [set_solver|reflexivity]. Qed.

Lemma exlv_coherent_tT : LtyCoherent DD exlv_Θ tT.
Proof. exists Tree. split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]. Qed.

Lemma exlv_frame_regions Γ A e R : exlv_ΓOk Γ → exlv_AOk A →
  af_occ (judg_frame (MkTyCtx Γ exlv_Σ ∅) (MkAlCtx A ∅ exlv_U) None (Some e) exlv_S exlv_M [] (Some bN)) R →
  R = Rb ∨ R = exlv_R2.
Proof.
  intros HΓ HA HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - destruct (exlv_static_names Γ A (NRegion R) HΓ HA ltac:(cbn; lia) Hs) as [[=]|[[= ->]|[[= ->] _]]]; tauto.
  - cbn in Hs. apply elem_of_list_singleton in Hs. injection Hs as ->. by left.
  - rewrite exlv_menv_names in Hm. apply elem_of_cons in Hm as [[=]|Hm]. apply elem_of_list_singleton in Hm.
    injection Hm as ->. by left.
  - by apply elem_of_nil in Hfd.
Qed.

(** def:region-environment-adequacy at the state, the invariant's frame. *)
Lemma exlv_adequate Γ A e : exlv_ΓOk Γ → exlv_AOk A → ExprAdq DD exlv_Θ e →
  Adequate DD exlv_Θ (judg_frame (MkTyCtx Γ exlv_Σ ∅) (MkAlCtx A ∅ exlv_U) None (Some e) exlv_S exlv_M [] (Some bN)).
Proof.
  intros HΓ HA He. split_and!.
  - intros R HR. destruct (exlv_frame_regions Γ A e R HΓ HA HR) as [-> | ->]; by eexists.
  - intros b [= <-]. by eexists.
  - by apply Forall_singleton.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts tc_C] in HR. change (cenv_starts ∅) with (@nil (Region * Ty)) in HR.
    by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & _)|[=]]]; [|by rewrite lookup_empty in Hl].
    rewrite (HΓ _ _ Hx). exact exlv_coherent_tT.
  - intros R HR. destruct (exlv_frame_regions Γ A e R HΓ HA HR) as [-> | ->].
    + exists Tree. split; [reflexivity|exact exlv_declared_Tree].
    + exists P. split; [reflexivity|exact exlv_declared_P].
  - intros b [= <-]. exact exlv_declared_Tree.
Qed.

(** The invariant at the state. *)
Lemma exlv_wfinv Γ A e : exlv_ΓOk Γ → exlv_AOk A → ExprAdq DD exlv_Θ e →
  WfInv DD [] bN exlv_Θ (MkTyCtx Γ exlv_Σ ∅) (MkAlCtx A ∅ exlv_U) exlv_M exlv_S e.
Proof.
  intros HΓ HA He. split_and!; [exact exlv_wlog|exact DD_wf|by apply exlv_storewf|by apply exlv_adequate].
Qed.

Lemma exlv_ΓOk_empty : exlv_ΓOk ∅.
Proof. intros x t H. by rewrite lookup_empty in H. Qed.

Lemma exlv_ΓOk_one x : exlv_ΓOk (<[x := tT]> ∅).
Proof. intros z t H. by apply lookup_singleton_Some in H as [_ <-]. Qed.

Lemma exlv_adq_lb : LocAdq DD exlv_Θ (lr Lb).
Proof. exists Tree. split; [reflexivity|exact exlv_declared_Tree]. Qed.

Lemma exlv_adq_tT : LtyAdq DD exlv_Θ tT.
Proof. split; [exact exlv_adq_lb|exact exlv_coherent_tT]. Qed.

Lemma exlv_aofsort A : exlv_AOk A → AOfSort DD exlv_Θ A.
Proof. intros HA R f Hf. by destruct (HA _ _ Hf) as [_ [=]]. Qed.

Ltac exlv_var := apply adequacy_Var; split; [|done]; simpl; split_and!;
  [rewrite ?lookup_insert, ?lookup_insert_ne by done; reflexivity|set_solver|tyat|reflexivity].
Ltac exlv_loc := apply adequacy_ConcLoc; split; [|done]; simpl; split_and!; [done|set_solver|tyat|reflexivity].

(** ** 1. A location-valued substitution, at a configuration *)

Definition exlv_Ω1 : AlCtx := MkAlCtx ∅ ∅ exlv_U.
Definition exlv_G1 : TyCtx := MkTyCtx ∅ exlv_Σ ∅.
Definition exlv_e1 : Expr := ELet exlv_x tT (EVal (VLoc (lr Lb))) (EVal (VVar exlv_x)).

Definition exlv_t1 : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω1) (JExp (MkEJ exlv_Θ exlv_G1 exlv_Ω1 exlv_e1 tT exlv_Ω1)))
    [leaf RConcLoc (MkEJ exlv_Θ exlv_G1 exlv_Ω1 (EVal (VLoc (lr Lb))) tT exlv_Ω1);
     leaf RVar (MkEJ exlv_Θ (MkTyCtx (<[exlv_x := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) ∅) exlv_Ω1 (EVal (VVar exlv_x)) tT exlv_Ω1)].

Lemma exlv_valid_t1 : TValid DD [] exlv_t1.
Proof.
  unfold exlv_t1, exlv_G1, exlv_e1. apply adequacy_Let. eexists _, _. split_and!; [done|exlv_loc|exlv_var|eprem|eprem].
Qed.

Lemma exlv_cfg1 : CfgWFAt DD [] bN exlv_Θ exlv_S exlv_M exlv_e1 Tree exlv_t1 exlv_G1 exlv_Ω1 (lr Lb) exlv_Ω1.
Proof.
  split_and!.
  - done.
  - exact exlv_valid_t1.
  - reflexivity.
  - split; [set_solver|]. intros l Hl. unfold exlv_Ω1, exlv_U in Hl. simpl in Hl. by apply elem_of_singleton in Hl as ->.
  - sb_ok.
  - apply exlv_grounded; [exact exlv_ΓOk_empty|exact exlv_AOk_empty|intros [? H]; by rewrite lookup_empty in H].
  - apply exlv_wfinv; [exact exlv_ΓOk_empty|exact exlv_AOk_empty|]. cbn. split_and!; [exact exlv_adq_tT|exact exlv_adq_lb|done].
  - exists (cTree 0 0). exact exlv_res.
  - split_and!; [exact exlv_ty|apply exlv_mwf|apply exlv_aofsort, exlv_AOk_empty|apply exlv_aofsort, exlv_AOk_empty].
Qed.

Lemma exlv_cfgwf1 : CfgWF DD [] bN exlv_Θ exlv_S exlv_M exlv_e1 Tree.
Proof. split_and!; [exact DD_wf|intros fd Hfd; by apply elem_of_nil in Hfd|]. eexists _, _, _, _, _. exact exlv_cfg1. Qed.

Definition exlv_r1 : Expr := osub (footprint [] exlv_Θ exlv_S exlv_M CHole exlv_e1) {[exlv_x := VLoc (lr Lb)]} (EVal (VVar exlv_x)).

Lemma exlv_r1_eq : exlv_r1 = EVal (VLoc (lr Lb)).
Proof. reflexivity. Qed.

Lemma exlv_step1 : BasicStep DD [] exlv_Θ exlv_S exlv_M CHole exlv_e1 exlv_Θ exlv_S exlv_M exlv_r1.
Proof. apply D_LetVal. by_decide. Qed.

(** The configuration: the [Q = ∅] instance of the general theorem
    ([lv_package_cfg]). *)
Theorem exlv_cfg_loc :
  exlv_r1 = EVal (VLoc (lr Lb)) ∧
  ∃ t G Ω l Ω' Dstep Ω0 τ Ωc D'',
    CfgWFAt DD [] bN exlv_Θ exlv_S exlv_M (fill CHole exlv_e1) Tree t G Ω l Ω' ∧
    subtree_at t [] = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD [] bN exlv_M Dstep t Dstep ∅ [] ∧
    LetValStepOf [] exlv_Θ exlv_S exlv_M CHole exlv_e1 exlv_r1 lv_sd ∧
    ReductPackageAt DD [] bN Dstep (MkEJ exlv_Θ G Ω0 exlv_e1 τ Ωc) (ac_N Ω') (ac_U Ω') exlv_S exlv_M exlv_Θ exlv_S
      exlv_M exlv_r1 CHole CHole lv_sd (tc_S G) (tc_C G) (ac_A Ω0) (ac_N Ω0) (ac_U Ω0) (ac_A Ωc) ∅ D''.
Proof.
  destruct (lv_package_cfg DD [] bN exlv_Θ exlv_S exlv_M CHole exlv_x tT (VLoc (lr Lb)) (EVal (VVar exlv_x)) Tree
    exlv_Θ exlv_S exlv_M exlv_r1 exlv_cfgwf1 exlv_step1) as (_ & _ & _ & H).
  split; [exact exlv_r1_eq|exact H].
Qed.

(** ** 2. A variable-valued substitution renaming a capturing binder *)

Definition exlv_Γ2 : TEnv := <[exlv_y := tT]> ∅.
Definition exlv_G2 : TyCtx := MkTyCtx exlv_Γ2 exlv_Σ ∅.
Definition exlv_b2 : Expr := ELet exlv_y tT (EVal (VLoc (lr Lb))) (EVal (VVar exlv_x)).
Definition exlv_e2 : Expr := ELet exlv_x tT (EVal (VVar exlv_y)) exlv_b2.

Definition exlv_r2 : Expr := osub (footprint [] exlv_Θ exlv_S exlv_M CHole exlv_e2) {[exlv_x := VVar exlv_y]} exlv_b2.

Lemma exlv_r2_eq : exlv_r2 = ELet (MkVar 52) tT (EVal (VLoc (lr Lb))) (EVal (VVar exlv_y)).
Proof. reflexivity. Qed.

Notation exlv_yf := (MkVar 52).

Ltac exlv_cc_tac := repeat lazymatch goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split; [intros ? Hn; discriminate Hn|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end.

Definition exlv_G2b : TyCtx := MkTyCtx (<[exlv_x := tT]> exlv_Γ2) (exlv_Σ ∪ {[lr Lb]}) ∅.

Definition exlv_t2b : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω1) (JExp (MkEJ exlv_Θ exlv_G2b exlv_Ω1 exlv_b2 tT exlv_Ω1)))
    [leaf RConcLoc (MkEJ exlv_Θ exlv_G2b exlv_Ω1 (EVal (VLoc (lr Lb))) tT exlv_Ω1);
     leaf RVar (MkEJ exlv_Θ (MkTyCtx (<[exlv_y := tT]> (<[exlv_x := tT]> exlv_Γ2)) (exlv_Σ ∪ {[lr Lb]} ∪ {[lr Lb]}) ∅)
       exlv_Ω1 (EVal (VVar exlv_x)) tT exlv_Ω1)].

Definition exlv_t2 : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω1) (JExp (MkEJ exlv_Θ exlv_G2 exlv_Ω1 exlv_e2 tT exlv_Ω1)))
    [leaf RVar (MkEJ exlv_Θ exlv_G2 exlv_Ω1 (EVal (VVar exlv_y)) tT exlv_Ω1); exlv_t2b].

Lemma exlv_valid_t2 : TValid DD [] exlv_t2.
Proof.
  unfold exlv_t2, exlv_G2, exlv_e2. apply adequacy_Let. eexists _, _. split_and!; [done|exlv_var| |eprem|eprem].
  unfold exlv_t2b, exlv_G2b, exlv_b2. apply adequacy_Let. eexists _, _. split_and!; [done|exlv_loc|exlv_var|eprem|eprem].
Qed.

Lemma exlv_cc_t2 : ClauseComplete exlv_t2.
Proof. unfold exlv_t2, exlv_t2b, leaf. exlv_cc_tac. Qed.

Lemma exlv_step2 : BasicStep DD [] exlv_Θ exlv_S exlv_M CHole exlv_e2 exlv_Θ exlv_S exlv_M exlv_r2.
Proof. apply D_LetVal. by_decide. Qed.

Lemma exlv_root_j2 : ∃ j, tconcl exlv_t2 = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [set_solver|].
  intros l Hl. cbn in Hl. unfold exlv_U in Hl. by apply elem_of_singleton in Hl as ->.
Qed.

(** Every field of the source contract, at [D_step = D_root] (Γ = {y ↦ Tree@L_b^{R_b}}). *)
Theorem exlv_hyps2 :
  PresHyps DD [] bN exlv_Θ exlv_S exlv_M CHole exlv_t2 exlv_t2 exlv_t2 ∅ [] exlv_G2 exlv_Ω1 exlv_e2 tT exlv_Ω1 ∅ exlv_U.
Proof.
  constructor.
  - reflexivity.
  - exact exlv_valid_t2.
  - apply exlv_wfinv; [apply exlv_ΓOk_one|exact exlv_AOk_empty|]. cbn.
    split_and!; [exact exlv_adq_tT|done|exact exlv_adq_tT|exact exlv_adq_lb|done].
  - split; [set_solver|]. intros l Hl. unfold exlv_U in Hl. by apply elem_of_singleton in Hl as ->.
  - apply exlv_grounded; [apply exlv_ΓOk_one|exact exlv_AOk_empty|intros [? H]; by rewrite lookup_empty in H].
  - intros z s Hz. cbn in Hz. unfold exlv_Γ2 in Hz. apply lookup_singleton_Some in Hz as [_ <-]. unfold exlv_Σ. set_solver.
  - sb_ok.
  - split_and!; [done|reflexivity| |exact exlv_root_j2]. apply restriction_empty; [exact exlv_valid_t2|by eexists].
  - exact exlv_valid_t2.
  - eexists _, _, _, _. split; [reflexivity|apply exlv_aofsort, exlv_AOk_empty].
  - exact exlv_cc_t2.
  - exact exlv_mwf.
Qed.

(** The step, the exact reduct (the inner binder [y] renamed to [y_f], the
    substituted [y] free and bound by Γ), and the package. *)
Theorem exlv_var_subst :
  exlv_r2 = ELet exlv_yf tT (EVal (VLoc (lr Lb))) (EVal (VVar exlv_y)) ∧ exlv_yf ≠ exlv_y ∧
  exlv_Γ2 !! exlv_y = Some tT ∧
  BasicStep DD [] exlv_Θ exlv_S exlv_M CHole exlv_e2 exlv_Θ exlv_S exlv_M exlv_r2 ∧
  LetValStepOf [] exlv_Θ exlv_S exlv_M CHole exlv_e2 exlv_r2 lv_sd ∧
  ∃ D'', ReductPackageAt DD [] bN exlv_t2 (MkEJ exlv_Θ exlv_G2 exlv_Ω1 exlv_e2 tT exlv_Ω1) ∅ exlv_U exlv_S exlv_M
    exlv_Θ exlv_S exlv_M exlv_r2 CHole CHole lv_sd exlv_Σ ∅ ∅ ∅ exlv_U ∅ ∅ D''.
Proof.
  destruct (lem_preservation_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlv_hyps2 exlv_step2)
    as (_ & _ & _ & _ & _ & Hsd & _ & _ & _ & D'' & Hpkg).
  split_and!; [exact exlv_r2_eq|done|reflexivity|exact exlv_step2|exact Hsd|]. by exists D''.
Qed.

(** Predicate-only: plain [vsub] captures the substituted [y] under the
    inner binder; the exact reduct does not. *)
Example exlv_capture :
  vsub {[exlv_x := VVar exlv_y]} exlv_b2 = ELet exlv_y tT (EVal (VLoc (lr Lb))) (EVal (VVar exlv_y)) ∧
  exlv_r2 ≠ vsub {[exlv_x := VVar exlv_y]} exlv_b2.
Proof. split; [reflexivity|]. rewrite exlv_r2_eq. discriminate. Qed.

(** ** 3. A rooted step: [Q = {R₉}], under [let z = □ in …], an unused
    substitution, against the root's own outputs *)

Notation exlv_l2 := (MkLoc exlv_L2 (MkPos exlv_R2 [])).

Definition exlv_Γ3 : TEnv := <[exlv_w := tT]> ∅.
Definition exlv_G3 : TyCtx := MkTyCtx exlv_Γ3 exlv_Σ ∅.
Definition exlv_Ω3 : AlCtx := MkAlCtx exlv_A2 ∅ exlv_U.
Definition exlv_e3 : Expr := ELet exlv_x tT (EVal (VLoc (lr Lb))) (EVal (VVar exlv_w)).
Definition exlv_k3 : Expr :=
  ELetLoc exlv_l2 (LStart exlv_R2 P) (ELet exlv_q (MkLTy P exlv_l2) (EData MkP exlv_l2 []) (EVal (VVar exlv_z))).
Definition exlv_E3 : Ctx := CLet exlv_z tT CHole exlv_k3.

Lemma exlv_fill3 : fill exlv_E3 exlv_e3 = ELet exlv_z tT exlv_e3 exlv_k3.
Proof. reflexivity. Qed.

(** The allocation environments after the [start] and after the [MkP]. *)
Definition exlv_As : AEnv := <[exlv_R2 := Started (fam_const DD P exlv_L2)]> exlv_A2.
Definition exlv_Ad : AEnv := <[exlv_R2 := Started (fam_desc DD P [] exlv_L2 (fam_const DD P exlv_L2))]> exlv_As.
Definition exlv_Ωs : AlCtx := MkAlCtx exlv_As {[exlv_l2]} exlv_U.
Definition exlv_Ωd : AlCtx := MkAlCtx exlv_Ad ∅ (exlv_U ∪ {[exlv_l2]}).

Definition exlv_Gc : TyCtx := MkTyCtx (<[exlv_z := tT]> exlv_Γ3) (exlv_Σ ∪ {[lr Lb]}) ∅.
Definition exlv_Gc' : TyCtx := MkTyCtx (<[exlv_z := tT]> exlv_Γ3) (exlv_Σ ∪ {[lr Lb]}) (<[exlv_l2 := LStart exlv_R2 P]> ∅).

Definition exlv_tstep3 : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω3) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3 exlv_e3 tT exlv_Ω3)))
    [leaf RConcLoc (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (EVal (VLoc (lr Lb))) tT exlv_Ω3);
     leaf RVar (MkEJ exlv_Θ (MkTyCtx (<[exlv_x := tT]> exlv_Γ3) (exlv_Σ ∪ {[lr Lb]}) ∅) exlv_Ω3 (EVal (VVar exlv_w)) tT exlv_Ω3)].

Definition exlv_tdata : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exlv_Θ exlv_Gc' exlv_Ωs (EData MkP exlv_l2 []) (MkLTy P exlv_l2) exlv_Ωd).
Definition exlv_tk : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ exlv_Θ exlv_Gc exlv_Ω3 exlv_k3 tT exlv_Ωd)))
    [RNode (MkTLabel (RLet exlv_Ωd) (JExp (MkEJ exlv_Θ exlv_Gc' exlv_Ωs
        (ELet exlv_q (MkLTy P exlv_l2) (EData MkP exlv_l2 []) (EVal (VVar exlv_z))) tT exlv_Ωd)))
      [exlv_tdata;
       leaf RVar (MkEJ exlv_Θ (MkTyCtx (<[exlv_q := MkLTy P exlv_l2]> (<[exlv_z := tT]> exlv_Γ3))
         (exlv_Σ ∪ {[lr Lb]} ∪ {[exlv_l2]}) (<[exlv_l2 := LStart exlv_R2 P]> ∅)) exlv_Ωd (EVal (VVar exlv_z)) tT exlv_Ωd)]].
Definition exlv_troot3 : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω3) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (fill exlv_E3 exlv_e3) tT exlv_Ωd)))
    [exlv_tstep3; exlv_tk].

Lemma exlv_valid_tstep3 : TValid DD [] exlv_tstep3.
Proof.
  unfold exlv_tstep3, exlv_G3, exlv_e3. apply adequacy_Let. eexists _, _. split_and!; [done|exlv_loc|exlv_var|eprem|eprem].
Qed.

Lemma exlv_paths_P π : PathsReg DD exlv_Θ exlv_R2 π ↔ π = [].
Proof.
  split.
  - intros (τR & HR & Hp). injection HR as <-. by apply paths_P.
  - intros ->. exists P. split; [reflexivity|constructor].
Qed.

Lemma exlv_desc : a_desc DD exlv_Θ exlv_As exlv_R2 [] exlv_L2 = Some exlv_Ad.
Proof.
  unfold a_desc. change (exlv_Θ !! exlv_R2) with (Some P). cbn [mbind option_bind].
  destruct (decide _) as [_|Hn]; [|exfalso; apply Hn; constructor]. unfold exlv_As. by rewrite lookup_insert.
Qed.

Lemma exlv_valid_tdata : TValid DD [] exlv_tdata.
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
  - set_solver.
  - apply (notin_fieldlinks_other _ _ (LStart exlv_R2 P)); [by rewrite lookup_insert|done].
  - intros jj a H1 H2. simpl in *. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. simpl in *. lia.
  - intros _. exists exlv_L2. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. simpl in *. lia.
  - intros tt a Ha. done.
  - rewrite exlv_desc. reflexivity.
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). apply elem_of_singleton in Hx. done.
  - intros x. unfold exlv_U. set_solver.
Qed.

Lemma exlv_AFresh_A2 : AFresh (NAtom exlv_L2) exlv_A2.
Proof. intros (R & s & HR & [H|H]); [discriminate H|]. unfold exlv_A2 in HR. by apply lookup_singleton_Some in HR as [_ <-]. Qed.

Lemma exlv_valid_tk : TValid DD [] exlv_tk.
Proof.
  unfold exlv_tk, exlv_Gc, exlv_Ω3. apply adequacy_Start. split.
  - simpl. split_and!.
    + reflexivity.
    + obs.
    + reflexivity.
    + split_and!; [fresh_lists|fresh_lists|fresh_lists|exact exlv_AFresh_A2|fresh_lists|fresh_lists].
    + set_solver.
    + discriminate.
  - eexists. split_and!; [done| |].
    + unfold exlv_Gc'. apply adequacy_Let. eexists _, _. split_and!; [done|exact exlv_valid_tdata|exlv_var|eprem|eprem].
    + simpl. split_and!; try done; try reflexivity.
      intros x. split.
      * intros Hx. apply elem_of_singleton in Hx as ->. right. exists []. split; [|reflexivity].
        exists P. split; [reflexivity|constructor].
      * intros [Hx|(π & (τR & HR & Hp) & ->)]; [set_solver|]. injection HR as <-. apply paths_P in Hp as ->. set_solver.
Qed.

Lemma exlv_valid_troot3 : TValid DD [] exlv_troot3.
Proof.
  unfold exlv_troot3, exlv_G3. rewrite exlv_fill3. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exlv_valid_tstep3|exact exlv_valid_tk|eprem|eprem].
Qed.

Definition exlv_Q : gset Region := {[exlv_R9]}.
Definition exlv_Droot3 : rtree TLabel := rq_tree exlv_Q exlv_troot3.
Definition exlv_D03 : rtree TLabel := rq_tree exlv_Q exlv_tstep3.

Lemma exlv_drop_A2 : a_drop exlv_Q exlv_A2 = exlv_A2.
Proof.
  apply map_eq. intros R. rewrite a_drop_lookup. destruct (decide (R ∈ exlv_Q)) as [HR|]; [|done].
  unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. symmetry. by apply lookup_singleton_ne.
Qed.

(** [D_step] is the restriction of [D₀]: removing [R₉] after adding it. *)
Lemma exlv_rs_tstep3 : rs_tree exlv_Q exlv_tstep3 = exlv_tstep3.
Proof.
  unfold exlv_tstep3, leaf. rewrite !rs_tree_node. cbn [fmap list_fmap]. rewrite !rs_tree_node. cbn [fmap list_fmap].
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al, exlv_Ω3. cbn [ac_A ac_N ac_U].
  by rewrite exlv_drop_A2.
Qed.

Lemma exlv_regions_e3 : NRegion exlv_R9 ∉ expr_names exlv_e3.
Proof. by_decide. Qed.

Lemma exlv_regions_root : NRegion exlv_R9 ∉ expr_names (fill exlv_E3 exlv_e3).
Proof. by_decide. Qed.

Lemma exlv_subj_e3 : SubjAvoid exlv_Q (tconcl exlv_tstep3).
Proof. intros R HR Hin. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. exact (exlv_regions_e3 Hin). Qed.

Lemma exlv_subj_root : SubjAvoid exlv_Q (tconcl exlv_troot3).
Proof. intros R HR Hin. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. exact (exlv_regions_root Hin). Qed.

Lemma exlv_valid_D03 : TValid DD [] exlv_D03.
Proof. apply TValid_rq; [exact exlv_valid_tstep3|exact exlv_subj_e3]. Qed.

Lemma exlv_valid_Droot3 : TValid DD [] exlv_Droot3.
Proof. apply TValid_rq; [exact exlv_valid_troot3|exact exlv_subj_root]. Qed.

Lemma exlv_unresolved Θ : Unresolved DD Θ exlv_M exlv_R9.
Proof.
  intros L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply exlv_keys in HM. discriminate HM.
Qed.

Lemma exlv_inert : InertJ exlv_R9 (tconcl exlv_D03).
Proof.
  cbn [exlv_D03 tconcl rq_tree tmap rlabel rq_lab lconcl exlv_tstep3 rq_judg InertJ]. unfold AlInert, CtxInert, rq_al.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region exlv_G3 exlv_Ω3 tT]. split_and!.
  - apply a_restore_new; [by apply lookup_singleton_ne|set_solver].
  - intros l Hl. set_solver.
  - intros l Hl. unfold exlv_U in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - exact exlv_regions_e3.
  - intros x s Hx. unfold exlv_Γ3 in Hx. apply lookup_singleton_Some in Hx as [_ <-]. discriminate.
  - intros l Hl. unfold exlv_Σ in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - intros k le Hk. by rewrite lookup_empty in Hk.
  - discriminate.
Qed.

Lemma exlv_restriction : InertRestriction DD [] exlv_Q exlv_M exlv_tstep3 exlv_D03.
Proof.
  split_and!.
  - exact exlv_valid_D03.
  - by eexists.
  - intros R HR. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. split; [exact exlv_inert|apply exlv_unresolved].
  - unfold exlv_D03. rewrite rs_rq_tree, exlv_rs_tstep3. apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exlv_root_j3 :
  ∃ j, tconcl exlv_Droot3 = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. unfold exlv_U in Hl. set_unfold in Hl. by destruct Hl as [->| ->].
Qed.

Lemma exlv_rooted3 : RootedAt DD [] bN exlv_M exlv_tstep3 exlv_Droot3 exlv_D03 exlv_Q [0].
Proof.
  split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold exlv_Droot3, exlv_D03. rewrite subtree_at_rq. reflexivity.
  - exact exlv_restriction.
  - exact exlv_root_j3.
Qed.

Lemma exlv_cc_troot3 : ClauseComplete exlv_troot3.
Proof. unfold exlv_troot3, exlv_tstep3, exlv_tk, exlv_tdata, leaf. exlv_cc_tac. Qed.

Lemma exlv_cc_tstep3 : ClauseComplete exlv_tstep3.
Proof. unfold exlv_tstep3, leaf. exlv_cc_tac. Qed.

Lemma exlv_sort_restore Q A : AOfSort DD exlv_Θ A → AOfSort DD exlv_Θ (a_restore Q A).
Proof. intros H R f Hf. apply a_restore_cases in Hf as [Hf|(_ & _ & [=])]. by apply H. Qed.

(** The target pair: the root's own outputs [(∅, {L_b^{R_b}, L₂^{R₂}})]. *)
Definition exlv_Utgt : LocSet := exlv_U ∪ {[exlv_l2]}.

Theorem exlv_hyps3 :
  PresHyps DD [] bN exlv_Θ exlv_S exlv_M exlv_E3 exlv_tstep3 exlv_Droot3 exlv_D03 exlv_Q [0]
    exlv_G3 exlv_Ω3 exlv_e3 tT exlv_Ω3 ∅ exlv_Utgt.
Proof.
  constructor.
  - reflexivity.
  - exact exlv_valid_tstep3.
  - apply exlv_wfinv; [apply exlv_ΓOk_one|exact exlv_AOk_A2|]. cbn. split_and!; [exact exlv_adq_tT|exact exlv_adq_lb|done].
  - split; [set_solver|]. intros l Hl. unfold exlv_Utgt, exlv_U in Hl. set_unfold in Hl. by destruct Hl as [->| ->].
  - apply exlv_grounded; [apply exlv_ΓOk_one|exact exlv_AOk_A2|intros _; by_decide].
  - intros z s Hz. cbn in Hz. unfold exlv_Γ3 in Hz. apply lookup_singleton_Some in Hz as [_ <-]. unfold exlv_Σ. set_solver.
  - sb_ok.
  - exact exlv_rooted3.
  - exact exlv_valid_Droot3.
  - eexists _, _, _, _. split; [reflexivity|]. apply exlv_sort_restore, exlv_aofsort, exlv_AOk_A2.
  - apply ClauseComplete_rq, exlv_cc_troot3.
  - exact exlv_mwf.
Qed.

Definition exlv_r3 : Expr :=
  osub (footprint [] exlv_Θ exlv_S exlv_M exlv_E3 exlv_e3) {[exlv_x := VLoc (lr Lb)]} (EVal (VVar exlv_w)).

Lemma exlv_r3_eq : exlv_r3 = EVal (VVar exlv_w).
Proof. reflexivity. Qed.

Lemma exlv_step3 : BasicStep DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlv_e3 exlv_Θ exlv_S exlv_M exlv_r3.
Proof. apply D_LetVal. by_decide. Qed.

(** The rooted step and its package: [Q = {R₉}] nonempty, [R₉] restored at
    the root input, [E_out = let z = □ in …] nonempty; the target pair is
    the root's own outputs, whose [U] holds [L₂^{R₂}], not in [D_step]'s
    own output [U]; the substitution is unused, so the reduct [w] names
    neither [L_b] nor [R_b] (the annotation's and the value's names), which
    the package's containment clause finds in [M]. *)
Theorem exlv_rooted_unused :
  exlv_Q ≠ ∅ ∧ exlv_E3 ≠ CHole ∧ exlv_A2 !! exlv_R9 = None ∧ ac_A (rq_al exlv_Q exlv_Ω3) !! exlv_R9 = Some Unstarted ∧
  tconcl exlv_Droot3 = JExp (MkEJ exlv_Θ exlv_G3 (rq_al exlv_Q exlv_Ω3) (fill exlv_E3 exlv_e3) tT (rq_al exlv_Q exlv_Ωd)) ∧
  ac_N exlv_Ωd = ∅ ∧ ac_U exlv_Ωd = exlv_Utgt ∧ exlv_l2 ∈ exlv_Utgt ∧ exlv_l2 ∉ ac_U exlv_Ω3 ∧
  exlv_r3 = EVal (VVar exlv_w) ∧ NAtom Lb ∉ expr_names exlv_r3 ∧ NRegion Rb ∉ expr_names exlv_r3 ∧
  NAtom Lb ∈ menv_names exlv_M ∧ NRegion Rb ∈ menv_names exlv_M ∧
  PresHyps DD [] bN exlv_Θ exlv_S exlv_M exlv_E3 exlv_tstep3 exlv_Droot3 exlv_D03 exlv_Q [0]
    exlv_G3 exlv_Ω3 exlv_e3 tT exlv_Ω3 ∅ exlv_Utgt ∧
  BasicStep DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlv_e3 exlv_Θ exlv_S exlv_M exlv_r3 ∧
  LetValStepOf [] exlv_Θ exlv_S exlv_M exlv_E3 exlv_e3 exlv_r3 lv_sd ∧
  ∃ D'', ReductPackageAt DD [] bN exlv_tstep3 (MkEJ exlv_Θ exlv_G3 exlv_Ω3 exlv_e3 tT exlv_Ω3) ∅ exlv_Utgt
      exlv_S exlv_M exlv_Θ exlv_S exlv_M exlv_r3 exlv_E3 CHole lv_sd exlv_Σ ∅ exlv_A2 ∅ exlv_U exlv_A2 ∅ D'' ∧
    Grounded exlv_G3 exlv_Ω3 exlv_M (fill exlv_E3 exlv_r3) [].
Proof.
  destruct (lem_preservation_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlv_hyps3 exlv_step3)
    as (_ & _ & _ & _ & _ & Hsd & _ & _ & _ & D'' & Hpkg).
  assert (Hgr := Hpkg). destruct Hgr as (_ & _ & _ & _ & _ & _ & _ & Hgr & _).
  split_and!.
  - unfold exlv_Q. apply non_empty_singleton_L.
  - discriminate.
  - by apply lookup_singleton_ne.
  - apply a_restore_new; [by apply lookup_singleton_ne|set_solver].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold exlv_Utgt. set_solver.
  - unfold exlv_Ω3, exlv_U. cbn. rewrite elem_of_singleton. discriminate.
  - exact exlv_r3_eq.
  - rewrite exlv_r3_eq. by_decide.
  - rewrite exlv_r3_eq. by_decide.
  - rewrite exlv_menv_names. by left.
  - rewrite exlv_menv_names. right. by left.
  - exact exlv_hyps3.
  - exact exlv_step3.
  - exact Hsd.
  - exists D''. split; [exact Hpkg|exact Hgr].
Qed.
