(** * lem:preservation-le, the removal stage and the inner contract: examples

    Labels. "complete application": a theorem of [Results.LERemoval]
    ([le_inner_hyps], [le_restriction], [le_removal_absent],
    [lem_preservation_le_removal], [le_linked_step]) applied to a [PresHyps] whose every
    field is discharged at an actual valid, clause-complete T-Let
    derivation with full [StoreWF] (no field assumed), the existential
    witnesses pinned by the T-Let's own tree; "component": a lemma the
    examples use, applied at the same data; "predicate-only": a computed
    fact, no theorem applied.

    Witnesses. Every contract is at the T-Let itself ([E_out = □], [p = ε]).
    - [tBz] ([Examples.ClaimDescends]; [exdr_cfg] of [Examples.DCRoot]):
      [let z = Leaf Lc3^ρB in eBw], [A = {R_o ↦ started}], [Q = ∅].
      [exle_hole_hyps] (component): a configuration gives [PresHyps] at its
      own root with [Q = ∅] ([cfg_dc_hyps]'s construction at [E = □], for
      any subject); [exle_hz] is it at [exdr_cfg].
    - [exls_troot] ([Examples.PreservationLS]): [let z : tT = exls_e in k3],
      [exls_e = letloc L_T^{R_T} = start R_T Tree in let y = Leaf L_T^{R_T}
      in let q = MkP L_P^{R_P} in L_b^{R_b}], [k3 = letloc L₂^{R₂} = start R₂
      P in let q = MkP L₂^{R₂} in z]; [A = {R₂ ↦ φ, R_T ↦ φ, R_P ↦ L_P}];
      [Q = {R₉}], [D_root = D₀ = rq_tree {R₉} exls_troot] ([exle_hyps_ls]).
    - [exle_tM] (new, 11 nodes, at [exls]'s pre-state and [exls_swf]):
      [let x : tT = L_b^{R_b} in letloc L_T^{R_T} = start R_T Tree in
      let y = Leaf L_T^{R_T} in letloc L₂^{R₂} = start R₂ P in
      let q₂ = MkP L₂^{R₂} in let q = MkP L_P^{R_P} in x], [Q = ∅]
      ([exle_hyps_M]).

    1. [exle_ls_inner] (complete application of [le_restriction] and
       [le_inner_hyps], [exls_troot]): the first premise [exls_tstep]
       changes [A] ([R_T]: [φ] to [L_T]) and writes [Leaf], [MkP];
       [Q' = {R₂}]; [A₀(R₂) = φ], [O₀(R₂) = φ] and both removed in [D₁⁻];
       [D₁⁻ = rs_tree {R₂} exls_tstep] valid, clause-complete, an inert
       restriction of the actual first premise; [RootedAt] at
       [{R₉} ∪ {R₂}], [p = [0]], [D₀]'s first child [exls_D0]; [PresHyps] at
       [D₁⁻] under [E₃ = □ ∘ (let z = □ in k3)], same target pair.
       [exle_ls_absent] (complete applications of [le_removal_absent],
       [lem_preservation_le_removal]): [R₂]'s absences, including [C]'s [start R_P]
       entry, [Unresolved], and containment with [R₂]'s key dropped.
       [exle_tBz_inner] (complete application of [le_inner_hyps], [tBz]):
       the first premise writes the [Leaf] ([Lc3^ρB] leaves [N], enters
       [U]; [A] unchanged); [Q' = ∅].
    2. [exle_Q_tBz] ([elem_of_le_Q] read concretely): [Q' = ∅] at [tBz].
    3. [exle_Q_ls]: [Q' = {R₂}] at [exls_troot] ([R_T] retained: named by
       the first subject; [R_P] started). [exle_Q_M], [exle_RP_excluded],
       [exle_M_inner] (complete applications of [le_restriction],
       [le_removal_absent], [le_inner_hyps], [exle_tM]): two removed keys
       [Q' = {R_T, R₂}], each started later in the continuation; [R_P],
       named only by the continuation, excluded as started; the first
       premise is a T-Concrete-Loc; [D₁⁻] rooted at [∅ ∪ {R_T, R₂}].
       [exle_shared_retained] (predicate-only): an unstarted [R_T] named by
       both subjects is retained — read on the subjects of two different
       derivations, not of one T-Let.
    4. [exle_ls_inner]: outer [Q = {R₉}] with [Q' = {R₂}], composed
       [{R₉, R₂}] ([Q ## Q']).
    5. [exle_linked] (complete application of [le_linked_step],
       [le_ctx_footprint], at the actual D-LetLoc-Start [exls_step] under
       [let z = □ in k3]): the linkage moves to [D₁⁻]'s judgment with the
       same step; the continuation names [L₂]; at the step's context [L₂]
       is not fresh and no step of the redex picks it, while at a context
       recreated as [□] it would be fresh and a step picking it exists
       ([exle_step_hole], step relation), its reduct naming [L₂].
    6. [exle_observe] (predicate-only, at the inner contract's
       environments): at [R₂], the original input and [D₁]'s output
       observe [φ] exactly at [ε] (all of [paths(P)]); the restricted ones
       observe nothing at any path; [a_restore {R₂}] gives [φ] back; [R_P]
       observes [L_P^{R_P}] in both.

    Gaps.
    - No T-Let derivation has an unstarted region named by both subjects;
      that case is the predicate-only [exle_shared_retained]. (At the
      T-Let's input no location of such a region is in scope: [M] resolves
      none, so it is in no [Σ], [C], [N], [U]; whether a typable first
      subject can name it beside a continuation that also names it is not
      examined here.)
    - [Q' ≠ ∅] is never combined with [E_out ≠ □]: every contract here is
      at a root T-Let ([p = ε]); the inner contracts are at [p = [0]] under
      one let layer. No let nested two links deep is used.
    - [exle_tBz_inner] and [exle_M_inner] have [Q = ∅]; only
      [exle_ls_inner] has [Q ≠ ∅] ([{R₉}], a region outside [dom Θ], so
      its restored key observes nothing at either side).
    - [exle_step_hole] is a step of the redex alone, read only to contrast
      freshness; it is not linked to any contract.
    - [FD = []] throughout; no T-LetRegion or T-App node. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Subst Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc Admission Results.Admission
  Rename Dynamic Results.Dynamic StoreWF Results.StoreWF Package Prepare Results.Prepare Flow Results.Adequacy
  Results.CfgClause Results.Descent Results.Restriction Results.Rooted Results.PreservationLV Results.PackageFocus
  Results.InertRestore Results.InertWeaken Results.LERemoval
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot
  Examples.PreservationLV Examples.PreservationLS.

(** ** A contract at the T-Let itself: a configuration at the empty context *)

(** Component: a configuration witness gives [PresHyps] at its own root,
    [D_step = D_root = D₀ = t], [Q = ∅], [p = ε], [E_out = □], against the
    root's own output pending and consumable sets ([cfg_dc_hyps]'s
    construction at [E = □], for any subject). *)
Lemma exle_hole_hyps DD FD b Θ S M e τ t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' →
  PresHyps DD FD b Θ S M CHole t t t ∅ [] G Ω e (MkLTy τ l) Ω' (ac_N Ω') (ac_U Ω').
Proof.
  intros Hw.
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := e) (τ := τ) t G Ω l Ω' Hw) as Hcc.
  pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & Hinv & Hboot & (HMk & Hu & Hsort & _)).
  constructor.
  - exact Hc.
  - exact Hv.
  - exact Hinv.
  - exact Hdis.
  - exact Hgr.
  - intros z s Hz. rewrite HG0 in Hz. by rewrite lookup_empty in Hz.
  - exact Hsb.
  - split_and!; [done|done|apply restriction_empty; [exact Hv|by eexists]|].
    eexists. split; [exact Hc|]. split; [exact Hdis|exact Hsb].
  - exact Hv.
  - exists G, Ω, (MkLTy τ l), Ω'. split; [exact Hc|exact Hsort].
  - exact Hcc.
  - by split.
Qed.

(** ** 1–2. [tBz]: [let z = Leaf Lc3^ρB in eBw], [Q = ∅], [Q' = ∅] *)

Notation exle_eL := (EData Leaf lc3 []).
Notation exle_tL := (MkLTy Tree lc3).

(** The contract at [tBz] itself, from [exdr_cfg] (complete application of
    the component above): [E_out = □], [Q = ∅], [p = ε]. *)
Theorem exle_hz :
  PresHyps DD [] exdr_bO Θh St4 M4 CHole tBz tBz tBz ∅ [] GB0 ΩB0 (ELet vzB exle_tL exle_eL eBw)
    tBx ΩBe ∅ {[lo0]}.
Proof. exact (exle_hole_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ exdr_cfg). Qed.

(** [Q' = ∅] at [tBz]: [A = {R_o ↦ started}] holds no unstarted key. *)
Lemma exle_Q_tBz : le_Q (ac_A ΩB0) exle_eL eBw = ∅.
Proof.
  apply set_eq. intros R. rewrite elem_of_le_Q. split; [|set_solver].
  intros (_ & HA & _). cbn in HA. unfold AB0 in HA. apply lookup_singleton_Some in HA as [_ [=]].
Qed.

Lemma exle_tBz_sub0 : subtree_at tBz [0] = Some tBleaf.
Proof. reflexivity. Qed.

Lemma exle_drop_empty A : a_drop ∅ A = A.
Proof. apply map_eq. intros R. rewrite a_drop_lookup. by rewrite decide_False by set_solver. Qed.

(** [le_inner_hyps] at [tBz] (complete application): the first premise is
    [tBleaf] (it writes the [Leaf]: [Lc3^ρB] leaves [N] and enters [U]);
    [Q' = ∅], so [D₁⁻ = rs_tree ∅ tBleaf], whose allocation environments
    are [D₁]'s ([a_drop ∅]); the rooted composition is [∅ ∪ ∅] at [p = [0]]
    one link below [D_root = tBz]; [PresHyps] holds at the enlarged context
    [□ ∘ (let z = □ in eBw) = exdr_E], against the same target pair
    [(∅, {L_o^{R_o}})], the whole expression unchanged. *)
Example exle_tBz_inner :
  le_Q (ac_A ΩB0) exle_eL eBw = ∅ ∧
  lc3 ∈ ac_N ΩB0 ∧ lc3 ∉ ac_N ΩBz ∧ lc3 ∈ ac_U ΩBz ∧
  ac_A (rs_al ∅ ΩB0) = AB0 ∧ ac_A (rs_al ∅ ΩBz) = AB0 ∧
  ctx_comp CHole (CLet vzB exle_tL CHole eBw) = exdr_E ∧
  fill exdr_E exle_eL = ELet vzB exle_tL exle_eL eBw ∧
  InertRestriction DD [] ∅ M4 (rs_tree ∅ tBleaf) tBleaf ∧
  RootedAt DD [] exdr_bO M4 (rs_tree ∅ tBleaf) tBz tBleaf (∅ ∪ ∅) [0] ∧
  PresHyps DD [] exdr_bO Θh St4 M4 exdr_E (rs_tree ∅ tBleaf) tBz tBleaf (∅ ∪ ∅) [0]
    GB0 (rs_al ∅ ΩB0) exle_eL exle_tL (rs_al ∅ ΩBz) ∅ {[lo0]}.
Proof.
  destruct (le_inner_hyps exle_hz) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & HA0 & Hmid & Hr & Hsub & Hdisj &
    Hrt & Hph).
  rewrite exle_Q_tBz in Hr, Hrt, Hph.
  unfold tBz in HD. injection HD; intros; subst k0 k1 mid.
  rewrite exle_tBz_sub0 in Hsub. injection Hsub as <-.
  cbn in Hc0. injection Hc0; intros; subst A0 O0.
  split_and!; [exact exle_Q_tBz|cbn; unfold NB0; set_solver|cbn; unfold NBz; set_solver|cbn; unfold UBz; set_solver
    |apply exle_drop_empty|apply exle_drop_empty|reflexivity|reflexivity|exact Hr|exact Hrt|exact Hph].
Qed.

(** ** 1, 3, 4, 6. [exls_troot]: [let z : tT = (letloc L_T^{R_T} = start R_T Tree in …) in
    letloc L₂^{R₂} = start R₂ P in let q = MkP L₂^{R₂} in z], outer [Q = {R₉}], [Q' = {R₂}] *)

Notation exle_e := (ELet exlv_z tT exls_e exlv_k3).

Lemma exle_rs_troot : rs_tree exlv_Q exls_troot = exls_troot.
Proof.
  unfold exls_troot, exls_tstep, exls_tlet1, exls_tlet2, exls_tleaf, exls_tmkp, exls_tval, exls_tk, exls_tlk,
    exls_tdata, leaf.
  repeat (rewrite !rs_tree_node; cbn [fmap list_fmap]).
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg].
  unfold rs_al, exls_Ω, exls_ΩS, exls_Ω1, exls_Ω2, exls_Ωs, exls_Ωd. cbn [ac_A ac_N ac_U].
  repeat (rewrite exls_drop9 by reflexivity). reflexivity.
Qed.

(** [R₉] is inert at the root judgment (restored, [Unstarted]) and unresolved. *)
Lemma exle_inert_root : InertJ exlv_R9 (tconcl exls_Droot).
Proof.
  cbn [exls_Droot tconcl rq_tree tmap rlabel rq_lab lconcl exls_troot rq_judg InertJ]. unfold AlInert, CtxInert, rq_al.
  unfold exls_Ω, exls_G. cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region tT]. split_and!.
  - apply a_restore_new; [reflexivity|set_solver].
  - intros l Hl. unfold exls_N in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - intros l Hl. unfold exlv_U in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - by_decide.
  - intros x s Hx. by rewrite lookup_empty in Hx.
  - intros l Hl. unfold exlv_Σ in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - intros k le Hk. unfold exls_C in Hk. map_cases Hk. split; discriminate.
  - discriminate.
Qed.

Lemma exle_restriction_root : InertRestriction DD [] exlv_Q exls_M exls_troot exls_Droot.
Proof.
  split_and!.
  - exact exls_valid_Droot.
  - by eexists.
  - intros R HR. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->.
    split; [exact exle_inert_root|apply exls_unresolved].
  - unfold exls_Droot. rewrite rs_rq_tree, exle_rs_troot. apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exle_rooted_root : RootedAt DD [] bN exls_M exls_troot exls_Droot exls_Droot exlv_Q [].
Proof. split_and!; [done|reflexivity|exact exle_restriction_root|exact exls_root_j]. Qed.

Lemma exle_adq_e : ExprAdq DD exls_Θ exle_e.
Proof.
  assert (HP : ∀ l, exls_Θ !! pos_region (loc_pos l) = Some P → LocAdq DD exls_Θ l)
    by (intros l H; exists P; split; [done|exact exlv_declared_P]).
  assert (HT : ∀ l, exls_Θ !! pos_region (loc_pos l) = Some Tree → LocAdq DD exls_Θ l)
    by (intros l H; exists Tree; split; [done|exact exlv_declared_Tree]).
  cbn. split_and!; try (apply HT; reflexivity); try (apply HP; reflexivity); try apply Forall_nil_2;
    try reflexivity; try exact exlv_declared_Tree; try exact exlv_declared_P.
  all: try (split; [apply HT; reflexivity|]; exists Tree; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]).
  all: try (split; [apply HP; reflexivity|]; exists P; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]).
Qed.

(** The contract at the T-Let [exls_troot] itself: [E_out = □],
    [D_step = exls_troot], [D_root = D₀ = rq_tree {R₉} exls_troot],
    [Q = {R₉}], [p = ε]; target pair the root's own outputs
    [(∅, U₂ ∪ {L₂^{R₂}})]. Every field discharged. *)
Theorem exle_hyps_ls :
  PresHyps DD [] bN exls_Θ exlv_S exls_M CHole exls_troot exls_Droot exls_Droot exlv_Q []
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
  - exact exle_rooted_root.
  - exact exls_valid_Droot.
  - eexists _, _, _, _. split; [reflexivity|]. apply exls_sort_restore, exls_sort_A.
  - apply ClauseComplete_rq, exls_cc_troot.
  - exact exls_mwf.
Qed.

(** [Q' = {R₂}] at [exls_troot] ([elem_of_le_Q], concretely): [R₂]
    unstarted, named by the continuation's [start R₂] and its [MkP L₂^{R₂}],
    not by the first subject; [R_T] unstarted but named by the first
    subject (retained); [R_P] started (excluded); [R_b] and [R₉] hold no
    key of [A]. *)
Lemma exle_Q_ls : le_Q (ac_A exls_Ω) exls_e exlv_k3 = {[exlv_R2]}.
Proof.
  apply set_eq. intros R. rewrite elem_of_le_Q, elem_of_singleton. split.
  - intros (_ & HA & He1). cbn in HA. unfold exls_A, exls_A0, exlv_A2 in HA.
    apply lookup_insert_Some in HA as [[_ [=]]|[HP HA]].
    apply lookup_insert_Some in HA as [[<- _]|[_ HA]]; [exfalso; apply He1; by_decide|].
    apply lookup_insert_Some in HA as [[<- _]|[_ HA]]; [done|].
    by apply lookup_singleton_Some in HA as [<- _].
  - intros ->. split_and!; [by_decide|reflexivity|by_decide].
Qed.

Lemma exle_sub_Droot0 : subtree_at exls_Droot [0] = Some exls_D0.
Proof. unfold exls_Droot, exls_D0. rewrite subtree_at_rq. reflexivity. Qed.

Lemma exle_R2_Q : exlv_R2 ∈ le_Q (ac_A exls_Ω) exls_e exlv_k3.
Proof. rewrite exle_Q_ls. set_solver. Qed.

(** [le_removal_absent] and [lem_preservation_le_removal] at [R₂] (complete
    applications): [A(R₂) = φ]; named by the continuation, not the first
    subject; absent from [Γ = ∅], [Σ = {L_b^{R_b}}],
    [C = {L_P^{R_P} ↦ start R_P P}] (its key and its [start]'s region),
    [N = {L_P^{R_P}}], [U = {L_b^{R_b}}] and the annotation's region [R_b];
    unresolved by [M]. Containment holds at the whole expression with
    [R₂]'s key removed. *)
Example exle_ls_absent :
  exls_A !! exlv_R2 = Some Unstarted ∧ NRegion exlv_R2 ∉ expr_names exls_e ∧ NRegion exlv_R2 ∈ expr_names exlv_k3 ∧
  LocsAvoid exlv_R2 exlv_Σ ∧ (∀ k le, exls_C !! k = Some le → CEntryAvoids exlv_R2 k le) ∧
  LocsAvoid exlv_R2 exls_N ∧ LocsAvoid exlv_R2 exlv_U ∧ pos_region (loc_pos (lty_loc tT)) ≠ exlv_R2 ∧
  Unresolved DD exls_Θ exls_M exlv_R2 ∧
  exls_C !! lP = Some (LStart RP P) ∧ CEntryAvoids exlv_R2 lP (LStart RP P) ∧
  Grounded exls_G (MkAlCtx (a_drop {[exlv_R2]} exls_A) exls_N exlv_U) exls_M exle_e [].
Proof.
  destruct (le_removal_absent exle_hyps_ls exlv_R2 exle_R2_Q) as (HA & He1 & He2 & _ & HΣ & HC & HN & HU & Ht & Hres).
  destruct (lem_preservation_le_removal exle_hyps_ls) as [_ Hgr]. rewrite exle_Q_ls in Hgr.
  assert (HlP : exls_C !! lP = Some (LStart RP P)) by reflexivity.
  split_and!; try assumption; [exact (HC _ _ HlP)].
Qed.

(** [le_restriction] and [le_inner_hyps] at [exls_troot] (complete
    applications). The first premise is [exls_tstep] (its [start R_T] turns
    [A(R_T) = φ] into a family, and it writes the [Leaf] and [MkP]); its
    own input and output environments [exls_A], [exls_AS] are pinned by the
    T-Let. [Q' = {R₂}], [Q ## Q'], the removed input and output equations
    [A₀(R₂) = φ], [O₀(R₂) = φ] and their removal, [D₁⁻ = rs_tree {R₂} D₁]
    an inert restriction of the actual first premise, rooted one link
    below [D_root] at [Q ∪ Q' = {R₉, R₂}], [D₀]'s first child [exls_D0]
    (which holds [R₉] restored and [R₂] present); and [PresHyps] at [D₁⁻],
    at the enlarged context [□ ∘ (let z = □ in k3) = E₃], against the same
    target pair. *)
Example exle_ls_inner :
  le_Q (ac_A exls_Ω) exls_e exlv_k3 = {[exlv_R2]} ∧ exlv_Q ## {[exlv_R2]} ∧
  exls_A !! RT = Some Unstarted ∧ ac_A exls_Ω2 !! RT = Some (Started (fam_const DD Tree LT)) ∧
  exls_A !! exlv_R2 = Some Unstarted ∧ ac_A (rs_al {[exlv_R2]} exls_Ω) !! exlv_R2 = None ∧
  ac_A exls_Ω2 !! exlv_R2 = Some Unstarted ∧ ac_A (rs_al {[exlv_R2]} exls_Ω2) !! exlv_R2 = None ∧
  tconcl (rs_tree {[exlv_R2]} exls_tstep) =
    JExp (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)) ∧
  TValid DD [] (rs_tree {[exlv_R2]} exls_tstep) ∧ ClauseComplete (rs_tree {[exlv_R2]} exls_tstep) ∧
  subtree_at exls_Droot [0] = Some exls_D0 ∧
  InertRestriction DD [] {[exlv_R2]} exls_M (rs_tree {[exlv_R2]} exls_tstep) exls_tstep ∧
  RootedAt DD [] bN exls_M (rs_tree {[exlv_R2]} exls_tstep) exls_Droot exls_D0 (exlv_Q ∪ {[exlv_R2]}) [0] ∧
  ctx_comp CHole (CLet exlv_z tT CHole exlv_k3) = exlv_E3 ∧ fill exlv_E3 exls_e = exle_e ∧
  PresHyps DD [] bN exls_Θ exlv_S exls_M exlv_E3 (rs_tree {[exlv_R2]} exls_tstep) exls_Droot exls_D0
    (exlv_Q ∪ {[exlv_R2]}) [0] exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2) ∅ exls_Utgt.
Proof.
  destruct (le_restriction exle_hyps_ls) as (mid' & k0' & k1' & A0' & O0' & HD' & Hc0' & _ & _ & _ & Hvm & Hccm & Hcm & Heqs).
  destruct (le_inner_hyps exle_hyps_ls) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & HA0 & Hmid & Hr & Hsub & Hdisj &
    Hrt & Hph).
  rewrite exle_Q_ls in Hr, Hrt, Hph, Hdisj, Hvm, Hccm, Hcm, Heqs.
  unfold exls_troot in HD, HD'. injection HD; intros; subst k0 k1 mid. injection HD'; intros; subst k0' k1' mid'.
  rewrite exle_sub_Droot0 in Hsub. injection Hsub as <-.
  cbn in Hc0. injection Hc0; intros; subst A0 O0.
  cbn in Hc0'. injection Hc0'; intros; subst A0' O0'.
  destruct (Heqs exlv_R2 ltac:(set_solver)) as (HO & HOr & HI & HIr).
  split_and!; first [exact exle_Q_ls|exact exle_sub_Droot0|assumption|reflexivity].
Qed.

(** ** 5. The transition footprint: the actual D-LetLoc-Start step under [let z = □ in k3] *)

Notation exle_J := (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd).
Notation exle_J1 := (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)).
Notation exle_r2 := (atom_rename LT exlv_L2 exls_k).

(** At the empty context, [L₂] would be fresh: the redex, [S] and [M] do
    not name it. *)
Lemma exle_fresh_L2_hole : FreshForTransition exls_Θ exlv_S exls_M CHole exls_e [] (NAtom exlv_L2).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|by apply exls_fresh_M in H as [_ ?]|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exle_step_hole :
  BasicStep DD [] exls_Θ exlv_S exls_M CHole exls_e exls_Θ exlv_S
    (<[MkLoc exlv_L2 (MkPos RT []) := cTree 0 0]> exls_M) exle_r2.
Proof. apply D_Start; [reflexivity|exact zero_Tree|exact exle_fresh_L2_hole]. Qed.

(** [le_linked_step] at the actual step [exls_step] (complete
    application): the step's context [□ ∘ (let z = □ in k3)] is the inner
    focus's [(□ ∘ (let z = □ in k3)) ∘ □] ([le_ctx_footprint]); the linkage
    moves to [D₁⁻]'s judgment with the same step, reduct and data. The
    continuation [k3] names [L₂] ([letloc L₂^{R₂} = start R₂]): read at the
    step's actual context, [L₂] is not fresh, and no step of the redex picks
    it; at a context recreated as [□] (dropping [let z = □ in k3]), [L₂]
    would be fresh and a D-LetLoc-Start step picking it exists, its reduct
    naming [L₂] beside the continuation's [L₂]. *)
Example exle_linked :
  LinkedStep DD [] exls_Θ exlv_S exls_M exle_J1 exls_r (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) CHole exls_e
    exls_r exls_Θ exlv_S exls_M' ∧
  ej_e exle_J = ELet exlv_z tT exls_e exlv_k3 ∧
  ctx_comp CHole (CLet exlv_z tT CHole exlv_k3) = ctx_comp (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) CHole ∧
  ctx_comp (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) CHole = exlv_E3 ∧
  NAtom exlv_L2 ∈ expr_names exlv_k3 ∧ NAtom exlv_L2 ∉ expr_names exls_e ∧
  ¬ FreshForTransition exls_Θ exlv_S exls_M (ctx_comp (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) CHole) exls_e []
      (NAtom exlv_L2) ∧
  FreshForTransition exls_Θ exlv_S exls_M (ctx_comp (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) CHole) exls_e []
      (NAtom LF) ∧
  (∀ Θ' S' M' r', BasicStep DD [] exls_Θ exlv_S exls_M (ctx_comp (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) CHole)
       exls_e Θ' S' M' r' → ∀ c, M' ≠ <[MkLoc exlv_L2 (MkPos RT []) := c]> exls_M) ∧
  FreshForTransition exls_Θ exlv_S exls_M CHole exls_e [] (NAtom exlv_L2) ∧
  BasicStep DD [] exls_Θ exlv_S exls_M CHole exls_e exls_Θ exlv_S
    (<[MkLoc exlv_L2 (MkPos RT []) := cTree 0 0]> exls_M) exle_r2 ∧
  NAtom exlv_L2 ∈ expr_names exle_r2.
Proof.
  assert (Hl : LinkedStep DD [] exls_Θ exlv_S exls_M exle_J (ELet exlv_z tT exls_r exlv_k3) CHole
      (CLet exlv_z tT CHole exlv_k3) exls_e exls_r exls_Θ exlv_S exls_M')
    by (split; [exact exls_step|split; reflexivity]).
  destruct (le_linked_step DD [] exls_Θ exlv_S exls_M exle_J exle_J1 _ CHole exlv_z tT CHole exlv_k3 exls_e exls_r
    exls_Θ exlv_S exls_M' Hl eq_refl) as (Hl1 & HJ & _).
  pose proof (le_ctx_footprint CHole exlv_z tT CHole exlv_k3) as Hfp.
  destruct exls_context_fresh as (He & _ & _ & He3 & Hnf & Hno & HfF).
  split_and!; [exact Hl1|exact HJ|exact Hfp|reflexivity|by_decide|exact He|exact Hnf|exact HfF|exact Hno
    |exact exle_fresh_L2_hole|exact exle_step_hole|by_decide].
Qed.

(** ** 6. Why [Q'] is restored: two different observations at [R₂] *)

(** At the removed [R₂] (type [P], one path [ε]): the original input and
    [D₁]'s original output hold [Unstarted] and observe [φ] at every path
    of [R₂] (only [ε]); the restricted ones ([D₁⁻]'s, the inner contract's)
    hold no key and observe nothing at any path. Restoring [{R₂}]
    ([a_restore]) gives [φ] back. At [R_P ∉ Q'] both observe [L_P^{R_P}]. *)
Example exle_observe :
  exls_Θ !! exlv_R2 = Some P ∧
  (∀ π o, Observe DD exls_Θ (ac_A exls_Ω) exlv_R2 π o ↔ π = [] ∧ o = OPhi) ∧
  (∀ π o, Observe DD exls_Θ (ac_A exls_Ω2) exlv_R2 π o ↔ π = [] ∧ o = OPhi) ∧
  (∀ π o, ¬ Observe DD exls_Θ (ac_A (rs_al {[exlv_R2]} exls_Ω)) exlv_R2 π o) ∧
  (∀ π o, ¬ Observe DD exls_Θ (ac_A (rs_al {[exlv_R2]} exls_Ω2)) exlv_R2 π o) ∧
  Observe DD exls_Θ (a_restore {[exlv_R2]} (ac_A (rs_al {[exlv_R2]} exls_Ω2))) exlv_R2 [] OPhi ∧
  Observe DD exls_Θ (ac_A exls_Ω) RP [] (OLoc lP) ∧ Observe DD exls_Θ (ac_A (rs_al {[exlv_R2]} exls_Ω)) RP [] (OLoc lP).
Proof.
  assert (Hpos : ∀ A, A !! exlv_R2 = Some Unstarted →
    ∀ π o, Observe DD exls_Θ A exlv_R2 π o ↔ π = [] ∧ o = OPhi).
  { intros A HA π o. split.
    - intros (τR & HΘ & Hp & [[_ ->]|(f & L & Hf & _)]); [|by rewrite HA in Hf].
      cbn in HΘ. injection HΘ as <-. split; [by apply paths_P|done].
    - intros [-> ->]. exists P. split_and!; [reflexivity|constructor|left; by split]. }
  assert (Hneg : ∀ A, A !! exlv_R2 = None → ∀ π o, ¬ Observe DD exls_Θ A exlv_R2 π o).
  { intros A HA π o (τR & _ & _ & [[Hf _]|(f & L & Hf & _)]); by rewrite HA in Hf. }
  split_and!.
  - reflexivity.
  - apply Hpos. reflexivity.
  - apply Hpos. reflexivity.
  - apply Hneg. apply a_drop_in. set_solver.
  - apply Hneg. apply a_drop_in. set_solver.
  - apply Hpos; [|done]. apply a_restore_new; [apply a_drop_in; set_solver|set_solver].
  - exists P. split_and!; [reflexivity|constructor|right]. exists (fam_const DD P LP), LP.
    split_and!; [reflexivity|apply fam_const_Some; split; [done|constructor]|reflexivity].
  - exists P. split_and!; [reflexivity|constructor|right]. exists (fam_const DD P LP), LP.
    split_and!; [|apply fam_const_Some; split; [done|constructor]|reflexivity].
    cbn [rs_al ac_A]. rewrite a_drop_lookup, decide_False by set_solver. reflexivity.
Qed.

(** ** 3. Two removed keys, both started later, beside a started region the continuation names

    A new T-Let at [exls]'s pre-state ([Θ], [S], [M], [Σ], [C], [A], [N],
    [U] and [exls_swf] reused): [let x : tT = L_b^{R_b} in
    letloc L_T^{R_T} = start R_T Tree in let y = Leaf L_T^{R_T} in
    letloc L₂^{R₂} = start R₂ P in let q₂ = MkP L₂^{R₂} in
    let q = MkP L_P^{R_P} in x]. *)

Notation exle_x := (MkVar 650).
Notation exle_q2 := (MkVar 651).

Definition exle_k4 : Expr := ELet qP (MkLTy P lP) (EData MkP lP []) (EVal (VVar exle_x)).
Definition exle_k3 : Expr := ELet exle_q2 (MkLTy P exlv_l2) (EData MkP exlv_l2 []) exle_k4.
Definition exle_k2 : Expr := ELetLoc exlv_l2 (LStart exlv_R2 P) exle_k3.
Definition exle_k1 : Expr := ELet yT (MkLTy Tree lT) (EData Leaf lT []) exle_k2.
Definition exle_kM : Expr := ELetLoc lT (LStart RT Tree) exle_k1.
Notation exle_v := (EVal (VLoc (lr Lb))).
Notation exle_eM := (ELet exle_x tT exle_v exle_kM).

Definition exle_Γx : TEnv := <[exle_x := tT]> ∅.
Definition exle_Σx : LocSet := exlv_Σ ∪ {[lr Lb]}.
Definition exle_Gx : TyCtx := MkTyCtx exle_Γx exle_Σx exls_C.
Definition exle_Gx1 : TyCtx := MkTyCtx exle_Γx exle_Σx exls_CT.
Definition exle_Γy : TEnv := <[yT := MkLTy Tree lT]> exle_Γx.
Definition exle_Σy : LocSet := exle_Σx ∪ {[lT]}.
Definition exle_Gy : TyCtx := MkTyCtx exle_Γy exle_Σy exls_CT.
Definition exle_C2 : CEnv := <[exlv_l2 := LStart exlv_R2 P]> exls_CT.
Definition exle_Gy2 : TyCtx := MkTyCtx exle_Γy exle_Σy exle_C2.
Definition exle_Gq : TyCtx := MkTyCtx (<[exle_q2 := MkLTy P exlv_l2]> exle_Γy) (exle_Σy ∪ {[exlv_l2]}) exle_C2.
Definition exle_Gv : TyCtx :=
  MkTyCtx (<[qP := MkLTy P lP]> (<[exle_q2 := MkLTy P exlv_l2]> exle_Γy)) (exle_Σy ∪ {[exlv_l2]} ∪ {[lP]}) exle_C2.

Definition exle_Ωs2 : AlCtx := MkAlCtx exls_A3 {[lP; exlv_l2]} exls_U1.
Definition exle_Ωa : AlCtx := MkAlCtx exls_A3 {[lP]} (exls_U1 ∪ {[exlv_l2]}).
Definition exle_Ωb : AlCtx := MkAlCtx exls_A3 ∅ (exls_U1 ∪ {[exlv_l2]} ∪ {[lP]}).

Definition exle_tloc : rtree TLabel := leaf RConcLoc (MkEJ exls_Θ exls_G exls_Ω exle_v tT exls_Ω).
Definition exle_tval : rtree TLabel := leaf RVar (MkEJ exls_Θ exle_Gv exle_Ωb (EVal (VVar exle_x)) tT exle_Ωb).
Definition exle_tmkpP : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exls_Θ exle_Gq exle_Ωa (EData MkP lP []) (MkLTy P lP) exle_Ωb).
Definition exle_tl3 : rtree TLabel :=
  RNode (MkTLabel (RLet exle_Ωb) (JExp (MkEJ exls_Θ exle_Gq exle_Ωa exle_k4 tT exle_Ωb))) [exle_tmkpP; exle_tval].
Definition exle_tmkp2 : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exls_Θ exle_Gy2 exle_Ωs2 (EData MkP exlv_l2 []) (MkLTy P exlv_l2) exle_Ωa).
Definition exle_tl2 : rtree TLabel :=
  RNode (MkTLabel (RLet exle_Ωa) (JExp (MkEJ exls_Θ exle_Gy2 exle_Ωs2 exle_k3 tT exle_Ωb))) [exle_tmkp2; exle_tl3].
Definition exle_ts2 : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ exls_Θ exle_Gy exls_Ω1 exle_k2 tT exle_Ωb))) [exle_tl2].
Definition exle_tleaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exls_Θ exle_Gx1 exls_ΩS (EData Leaf lT []) (MkLTy Tree lT) exls_Ω1).
Definition exle_tl1 : rtree TLabel :=
  RNode (MkTLabel (RLet exls_Ω1) (JExp (MkEJ exls_Θ exle_Gx1 exls_ΩS exle_k1 tT exle_Ωb))) [exle_tleaf; exle_ts2].
Definition exle_ts1 : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ exls_Θ exle_Gx exls_Ω exle_kM tT exle_Ωb))) [exle_tl1].
Definition exle_tM : rtree TLabel :=
  RNode (MkTLabel (RLet exls_Ω) (JExp (MkEJ exls_Θ exls_G exls_Ω exle_eM tT exle_Ωb))) [exle_tloc; exle_ts1].

Lemma exle_A3_RP : exls_A3 !! RP = Some (Started (fam_const DD P LP)).
Proof. reflexivity. Qed.

Lemma exle_valid_tmkpP : TValid DD [] exle_tmkpP.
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
  - eapply notin_fieldlinks_other; [unfold exle_C2, exls_CT, exls_C; rewrite lookup_insert_ne by done;
      rewrite lookup_insert_ne by done; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists LP. split_and!; [done| |set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P LP), LP.
    split_and!; [exact exle_A3_RP|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exls_desc_keep exls_Θ exls_A3 RP P LP); [reflexivity|exact exle_A3_RP].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split.
    + intros [Hx| ->%elem_of_singleton]%elem_of_union; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exle_valid_tmkp2 : TValid DD [] exle_tmkp2.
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
  - eapply notin_fieldlinks_other; [unfold exle_C2; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists exlv_L2. split_and!; [done| |set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P exlv_L2), exlv_L2.
    split_and!; [exact exls_A3_R2|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exls_desc_keep exls_Θ exls_A3 exlv_R2 P exlv_L2); [reflexivity|exact exls_A3_R2].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split.
    + intros [Hx| ->%elem_of_singleton]%elem_of_union; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exle_valid_tleaf : TValid DD [] exle_tleaf.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - eexists. split; [reflexivity|constructor].
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold exls_NS. set_solver.
  - eapply notin_fieldlinks_other; [unfold exls_CT; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. unfold exls_NS in Hin. set_unfold in Hin.
    assert (Lx = LT) as -> by (destruct Hin as [[H|H]|H]; inversion H; done).
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists LT. split_and!; [done| |unfold exls_NS; set_solver].
    exists Tree. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD Tree LT), LT.
    split_and!; [exact exls_AS_RT|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exls_desc_keep exls_Θ exls_AS RT Tree LT); [reflexivity|exact exls_AS_RT].
  - intros x. unfold exls_N, exls_NS. split.
    + intros ->%elem_of_singleton. split; [set_solver|]. split; [intros [=]; done|]. split; [intros a Ha; set_solver|].
      intros (K' & j' & π' & _ & _ & He). injection He as HL _. done.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold exls_U1. split.
    + intros [Hx| ->%elem_of_singleton]%elem_of_union; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exle_valid_tl3 : TValid DD [] exle_tl3.
Proof.
  unfold exle_tl3, exle_Gq, exle_k4. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exle_valid_tmkpP| |eprem|eprem].
  unfold exle_tval, exle_Gv, exle_Γy, exle_Γx. exlv_var.
Qed.

Lemma exle_valid_tl2 : TValid DD [] exle_tl2.
Proof.
  unfold exle_tl2, exle_Gy2, exle_k3. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exle_valid_tmkp2|exact exle_valid_tl3|eprem|eprem].
Qed.

Lemma exle_valid_ts2 : TValid DD [] exle_ts2.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + exists P. split_and!; [reflexivity|constructor|]. left. split; [reflexivity|done].
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exle_Gy exls_Ω1].
      split_and!; [apply Fresh_tenv_iff; intros x t Hx; unfold exle_Γy, exle_Γx in Hx; map_cases Hx; split; by_decide|
        unfold exle_Σy, exle_Σx; exls_fresh_set|
        apply Fresh_cenv_iff; intros l le Hx; unfold exls_CT, exls_C in Hx; map_cases Hx; split; by_decide|
        exact exls_AFresh_L2|exls_fresh_set|exls_fresh_set].
    + set_solver.
    + intros [=].
  - exists exle_tl2. split_and!; [done|exact exle_valid_tl2|].
    simpl. split_and!; try done.
    intros x. split.
    * intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left; unfold exls_N; set_solver|].
      right. exists []. split; [by apply exls_paths_P|done].
    * intros [Hx|(π & Hp & ->)]; [unfold exls_N in Hx; set_solver|]. apply exls_paths_P in Hp as ->; [set_solver|reflexivity].
Qed.

Lemma exle_valid_tl1 : TValid DD [] exle_tl1.
Proof.
  unfold exle_tl1, exle_Gx1, exle_k1. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exle_valid_tleaf|exact exle_valid_ts2|eprem|eprem].
Qed.

Lemma exle_valid_ts1 : TValid DD [] exle_ts1.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + exists Tree. split_and!; [reflexivity|constructor|]. left. split; [reflexivity|done].
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exle_Gx exls_Ω].
      split_and!; [apply Fresh_tenv_iff; intros x t Hx; unfold exle_Γx in Hx; map_cases Hx; split; by_decide|
        unfold exle_Σx; exls_fresh_set|
        apply Fresh_cenv_iff; intros l le Hx; unfold exls_C in Hx; map_cases Hx; split; by_decide|
        exact exls_AFresh_LT|exls_fresh_set|exls_fresh_set].
    + set_solver.
    + intros [=].
  - exists exle_tl1. split_and!; [done|exact exle_valid_tl1|]. simpl. split_and!; try done.
    + intros x. unfold exls_NS, exls_N. split.
      * intros Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [by left|right; exists []|right; exists [κN1]];
          (split; [apply exls_paths_T; by (left + right)|done]).
      * intros [Hx|(π & Hp%exls_paths_T & ->)]; [set_solver|]. destruct Hp as [->| ->]; set_solver.
Qed.

Lemma exle_valid_tM : TValid DD [] exle_tM.
Proof.
  unfold exle_tM, exls_G. apply adequacy_Let. eexists _, _.
  split_and!; [done|unfold exle_tloc; exlv_loc|exact exle_valid_ts1|eprem|eprem].
Qed.

Lemma exle_cc_tM : ClauseComplete exle_tM.
Proof.
  unfold exle_tM, exle_tloc, exle_ts1, exle_tl1, exle_tleaf, exle_ts2, exle_tl2, exle_tmkp2, exle_tl3, exle_tmkpP,
    exle_tval, leaf. exlv_cc_tac.
Qed.

Lemma exle_adq_eM : ExprAdq DD exls_Θ exle_eM.
Proof.
  assert (HP : ∀ l, exls_Θ !! pos_region (loc_pos l) = Some P → LocAdq DD exls_Θ l)
    by (intros l H; exists P; split; [done|exact exlv_declared_P]).
  assert (HT : ∀ l, exls_Θ !! pos_region (loc_pos l) = Some Tree → LocAdq DD exls_Θ l)
    by (intros l H; exists Tree; split; [done|exact exlv_declared_Tree]).
  unfold exle_kM, exle_k1, exle_k2, exle_k3, exle_k4.
  cbn. split_and!; try (apply HT; reflexivity); try (apply HP; reflexivity); try apply Forall_nil_2;
    try reflexivity; try exact exlv_declared_Tree; try exact exlv_declared_P.
  all: try (split; [apply HT; reflexivity|]; exists Tree; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]).
  all: try (split; [apply HP; reflexivity|]; exists P; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]).
Qed.

Definition exle_UM : LocSet := exls_U1 ∪ {[exlv_l2]} ∪ {[lP]}.

Lemma exle_dis_M : DischargedOutright (MkEJ exls_Θ exls_G exls_Ω exle_eM tT exle_Ωb).
Proof.
  split; [cbn; set_solver|]. intros l Hl. cbn in Hl. unfold exls_U1, exlv_U in Hl. set_unfold in Hl.
  by destruct Hl as [[[->| ->]| ->]| ->].
Qed.

(** The contract at the new T-Let itself: [E_out = □], [D_step = D_root =
    D₀ = exle_tM], [Q = ∅], [p = ε], against the root's own outputs. *)
Theorem exle_hyps_M :
  PresHyps DD [] bN exls_Θ exlv_S exls_M CHole exle_tM exle_tM exle_tM ∅ []
    exls_G exls_Ω exle_eM tT exle_Ωb ∅ exle_UM.
Proof.
  constructor.
  - reflexivity.
  - exact exle_valid_tM.
  - split_and!; [exact exls_wlog|exact DD_wf|exact exls_swf|apply exls_adequate, exle_adq_eM].
  - exact exle_dis_M.
  - apply exls_grounded; by_decide.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - split_and!; [done|reflexivity|apply restriction_empty; [exact exle_valid_tM|by eexists]|].
    eexists. split; [reflexivity|]. split; [exact exle_dis_M|sb_ok].
  - exact exle_valid_tM.
  - eexists _, _, _, _. split; [reflexivity|]. exact exls_sort_A.
  - exact exle_cc_tM.
  - exact exls_mwf.
Qed.

(** [Q' = {R_T, R₂}] ([elem_of_le_Q], concretely): both unstarted, both
    named by the continuation (each by its [start] and a write), neither by
    the first subject [L_b^{R_b}]. [R_P] is named by the continuation
    ([MkP L_P^{R_P}]) and not by the first subject, but started: excluded. *)
Lemma exle_Q_M : le_Q (ac_A exls_Ω) exle_v exle_kM = {[RT; exlv_R2]}.
Proof.
  apply set_eq. intros R. rewrite elem_of_le_Q. split.
  - intros (_ & HA & _). cbn in HA. unfold exls_A, exls_A0, exlv_A2 in HA.
    apply lookup_insert_Some in HA as [[_ [=]]|[HP HA]].
    apply lookup_insert_Some in HA as [[<- _]|[_ HA]]; [set_solver|].
    apply lookup_insert_Some in HA as [[<- _]|[_ HA]]; [done|].
    apply lookup_singleton_Some in HA as [<- _]. set_solver.
  - intros HR. apply elem_of_union in HR as [HR|HR]; apply elem_of_singleton in HR as ->;
      (split_and!; [by_decide|reflexivity|by_decide]).
Qed.

Example exle_RP_excluded :
  NRegion RP ∈ expr_names exle_kM ∧ NRegion RP ∉ expr_names exle_v ∧
  ac_A exls_Ω !! RP = Some (Started (fam_const DD P LP)) ∧ RP ∉ le_Q (ac_A exls_Ω) exle_v exle_kM ∧
  NRegion RT ∈ expr_names exle_kM ∧ NRegion exlv_R2 ∈ expr_names exle_kM ∧
  NRegion RT ∉ expr_names exle_v ∧ NRegion exlv_R2 ∉ expr_names exle_v.
Proof.
  split_and!; [by_decide|by_decide|reflexivity| |by_decide|by_decide|by_decide|by_decide].
  rewrite elem_of_le_Q. intros (_ & HA & _). cbn in HA. discriminate HA.
Qed.

Lemma exle_tM_sub0 : subtree_at exle_tM [0] = Some exle_tloc.
Proof. reflexivity. Qed.

(** [le_restriction], [le_removal_absent] and [le_inner_hyps] at the new
    T-Let (complete applications): two removed keys [R_T], [R₂]; the first
    premise is the T-Concrete-Loc [exle_tloc] (its input and output are
    the T-Let's [exls_Ω]); the removed input and output equations at both
    keys; both absent from [Γ, Σ, C, N, U] and the annotation and
    unresolved; [D₁⁻ = rs_tree {R_T, R₂} exle_tloc], rooted at [∅ ∪ {R_T, R₂}]
    one link below [D_root = exle_tM]; [PresHyps] at [D₁⁻] at the enlarged
    context [let x : tT = □ in exle_kM], against the same target pair. *)
Example exle_M_inner :
  le_Q (ac_A exls_Ω) exle_v exle_kM = {[RT; exlv_R2]} ∧
  (∀ R, R ∈ ({[RT; exlv_R2]} : gset Region) →
     exls_A !! R = Some Unstarted ∧ ac_A (rs_al {[RT; exlv_R2]} exls_Ω) !! R = None ∧
     ac_A exls_Ω !! R = Some Unstarted ∧ Unresolved DD exls_Θ exls_M R ∧
     LocsAvoid R exlv_Σ ∧ (∀ k le, exls_C !! k = Some le → CEntryAvoids R k le) ∧
     LocsAvoid R exls_N ∧ LocsAvoid R exlv_U ∧ pos_region (loc_pos (lty_loc tT)) ≠ R) ∧
  TValid DD [] (rs_tree {[RT; exlv_R2]} exle_tloc) ∧
  tconcl (rs_tree {[RT; exlv_R2]} exle_tloc) =
    JExp (MkEJ exls_Θ exls_G (rs_al {[RT; exlv_R2]} exls_Ω) exle_v tT (rs_al {[RT; exlv_R2]} exls_Ω)) ∧
  InertRestriction DD [] {[RT; exlv_R2]} exls_M (rs_tree {[RT; exlv_R2]} exle_tloc) exle_tloc ∧
  RootedAt DD [] bN exls_M (rs_tree {[RT; exlv_R2]} exle_tloc) exle_tM exle_tloc (∅ ∪ {[RT; exlv_R2]}) [0] ∧
  PresHyps DD [] bN exls_Θ exlv_S exls_M (CLet exle_x tT CHole exle_kM) (rs_tree {[RT; exlv_R2]} exle_tloc) exle_tM
    exle_tloc (∅ ∪ {[RT; exlv_R2]}) [0] exls_G (rs_al {[RT; exlv_R2]} exls_Ω) exle_v tT (rs_al {[RT; exlv_R2]} exls_Ω)
    ∅ exle_UM.
Proof.
  destruct (le_restriction exle_hyps_M) as (mid' & k0' & k1' & A0' & O0' & HD' & Hc0' & _ & _ & _ & Hvm & _ & Hcm & Heqs).
  destruct (le_inner_hyps exle_hyps_M) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & HA0 & Hmid & Hr & Hsub & Hdisj &
    Hrt & Hph).
  rewrite exle_Q_M in Hr, Hrt, Hph, Hvm, Hcm, Heqs.
  unfold exle_tM in HD, HD'. injection HD; intros; subst k0 k1 mid. injection HD'; intros; subst k0' k1' mid'.
  rewrite exle_tM_sub0 in Hsub. injection Hsub as <-.
  cbn in Hc0. injection Hc0; intros; subst A0 O0.
  cbn in Hc0'. injection Hc0'; intros; subst A0' O0'.
  split_and!; [exact exle_Q_M| |exact Hvm|exact Hcm|exact Hr|exact Hrt|exact Hph].
  intros R HR. assert (HR' : R ∈ le_Q (ac_A exls_Ω) exle_v exle_kM) by (rewrite exle_Q_M; exact HR).
  destruct (le_removal_absent exle_hyps_M R HR') as (HA & _ & _ & _ & HΣ & HC & HN & HU & Ht & Hres).
  destruct (Heqs R HR) as (_ & _ & HI & HIr).
  split_and!; assumption.
Qed.

(** Predicate-only (no derivation): [le_Q] at [exls]'s input [A] for the
    pair (first subject [exls_e], continuation [exle_kM]) — the subjects of
    two actual derivations above, not of one T-Let. [R_T] is unstarted and
    named by both: retained. [R₂] (continuation only) is removed; [R_P]
    (started) is excluded. *)
Example exle_shared_retained :
  NRegion RT ∈ expr_names exls_e ∧ NRegion RT ∈ expr_names exle_kM ∧ exls_A !! RT = Some Unstarted ∧
  le_Q (ac_A exls_Ω) exls_e exle_kM = {[exlv_R2]}.
Proof.
  split_and!; [by_decide|by_decide|reflexivity|].
  apply set_eq. intros R. rewrite elem_of_le_Q, elem_of_singleton. split.
  - intros (_ & HA & He1). cbn in HA. unfold exls_A, exls_A0, exlv_A2 in HA.
    apply lookup_insert_Some in HA as [[_ [=]]|[HP HA]].
    apply lookup_insert_Some in HA as [[<- _]|[_ HA]]; [exfalso; apply He1; by_decide|].
    apply lookup_insert_Some in HA as [[<- _]|[_ HA]]; [done|].
    by apply lookup_singleton_Some in HA as [<- _].
  - intros ->. split_and!; [by_decide|reflexivity|by_decide].
Qed.
