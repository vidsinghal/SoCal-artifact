(** * lem:unstarted-empty: examples

    Labels. "complete application": a theorem of
    [Results.UnstartedEmpty] applied with every hypothesis discharged at an
    actual store, location map and environments, the conclusion read off;
    "predicate-level": a computed fact about [M], [A] or [Θ], no theorem
    applied.

    The state (not rebuilt) is [Examples.PreservationLS]'s pre-state, which
    carries all fourteen [StoreWF] clauses ([exls_swf]), the write log and
    [MWF]: [Θ = {R_b ↦ Tree, R₂ ↦ P, R_P ↦ P, R_T ↦ Tree}],
    [M = {L_b^{R_b} ↦ ⟨0⟩(⟨0⟩), L_P^{R_P} ↦ ⟨0⟩}],
    [A = {R₂ ↦ φ, R_P ↦ L_P const, R_T ↦ φ}], [N = {L_P^{R_P}}] (pending),
    [U = {L_b^{R_b}}] (consumable), both nonempty.

    - [exue_unstarted] (complete application of
      [lem_unstarted_empty_unstarted], [R = R_T]): [M] resolves nothing at
      [R_T.ε] and [R_T.(Node,1)]; [A] observes [φ] at both, and no
      location; the pending [L_P^{R_P}] and the consumable [L_b^{R_b}]
      stand outside [R_T]'s family.
    - [exue_no_key] (complete application of [lem_unstarted_empty] at the
      clauses it reads, through [no_key_no_resolution]): the same
      exclusions at [R_T], the hypothesis on [M] derived from the absence of
      every key of [M] in [R_T] rather than from [A].
    - [exue_projected] (predicate-level, with [lem_unstarted_empty]'s
      conclusion shown false): at [R_b], [M] has no key [L_b^{R_b.(Node,1)}]
      but resolves it, by projection from [L_b^{R_b}]; so [R_b] is not
      unresolved, and indeed the consumable [L_b^{R_b}] stands in [R_b]'s
      family.
    - [exue_missing_key] (complete application of [missing_alloc_key]):
      [A(R_b)] is undefined, so [A] observes nothing at [R_b], [φ]
      included, while [M] resolves [L_b^{R_b}] there.
    - [exue_outside] (complete application of [outside_theta]): a region
      outside [Θ] has an empty family; [M] resolves nothing and [A]
      observes nothing there. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Deriv Typing Results.Typing
  Alloc Results.Alloc StoreWF Results.StoreWF Dynamic Results.Dynamic Results.UnstartedEmpty
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission
  Examples.PreservationLV Examples.PreservationLS.

Lemma exue_A_RT : exls_A !! RT = Some Unstarted.
Proof. reflexivity. Qed.

Lemma exue_N : exls_N = {[lP]}.
Proof. reflexivity. Qed.

Example exue_unstarted :
  NoResolutionAt DD exls_Θ exls_M RT ∧
  Observe DD exls_Θ exls_A RT [] OPhi ∧ Observe DD exls_Θ exls_A RT [κN1] OPhi ∧
  (∀ l, ¬ Observe DD exls_Θ exls_A RT [] (OLoc l)) ∧ (∀ l, ¬ Observe DD exls_Θ exls_A RT [κN1] (OLoc l)) ∧
  lP ∈ exls_N ∧ ¬ InFamily DD exls_Θ RT lP ∧ lr Lb ∈ exlv_U ∧ ¬ InFamily DD exls_Θ RT (lr Lb).
Proof.
  destruct (lem_unstarted_empty_unstarted (DD := DD) (Θ := exls_Θ) _ _ _ _ _ _ _ RT DD_wf exls_swf exue_A_RT)
    as (Hres & Hphi & Hloc & HN & HU).
  assert (HlP : lP ∈ exls_N) by (unfold exls_N; set_solver).
  assert (HLb : lr Lb ∈ exlv_U) by (unfold exlv_U; set_solver).
  split_and!; [done| | |done|done|done|by apply HN|done|by apply HU].
  - apply Hphi. apply exls_paths_T. by left.
  - apply Hphi. apply exls_paths_T. by right.
Qed.

Example exue_no_key :
  (∀ l, l ∈ exls_N → ¬ InFamily DD exls_Θ RT l) ∧ (∀ l, l ∈ exlv_U → ¬ InFamily DD exls_Θ RT l).
Proof.
  destruct exls_swf as (_ & _ & _ & Hn & Hw & _).
  apply (lem_unstarted_empty _ _ _ _ RT exls_wlog Hn Hw). apply no_key_no_resolution.
  intros l c Hl. unfold exls_M, exlv_M in Hl.
  apply lookup_insert_Some in Hl as [[<- _]|[_ Hl]]; [by intros [=]|].
  apply lookup_singleton_Some in Hl as [<- _]. by intros [=].
Qed.

Lemma exue_res_lf : MRes DD exls_Θ exls_M lf (cP 0).
Proof.
  exists [], [κN1], Tree, Tree, (cTree 0 0). simpl.
  split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact PathOf_Tree_N1|reflexivity].
Qed.

Example exue_projected :
  exls_M !! lf = None ∧ MDef DD exls_Θ exls_M lf ∧ ¬ NoResolutionAt DD exls_Θ exls_M Rb ∧
  lr Lb ∈ exlv_U ∧ InFamily DD exls_Θ Rb (lr Lb).
Proof.
  split_and!.
  - reflexivity.
  - by exists (cP 0); exact exue_res_lf.
  - intros HR. apply (HR Lb [κN1]); [|by exists (cP 0); exact exue_res_lf]. exists Tree. split; [reflexivity|exact PathOf_Tree_N1].
  - unfold exlv_U. set_solver.
  - split; [reflexivity|]. exists Tree. split; [reflexivity|constructor].
Qed.

Example exue_missing_key :
  exls_A !! Rb = None ∧ (∀ π o, ¬ Observe DD exls_Θ exls_A Rb π o) ∧ MDef DD exls_Θ exls_M (lr Lb).
Proof.
  assert (HA : exls_A !! Rb = None) by reflexivity.
  split_and!; [done|exact (missing_alloc_key (DD := DD) (Θ := exls_Θ) _ _ HA)|].
  exists (cTree 0 0). apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
Qed.

Example exue_outside :
  let R := MkRegion 999 in
  exls_Θ !! R = None ∧ NoResolutionAt DD exls_Θ exls_M R ∧ (∀ l, ¬ InFamily DD exls_Θ R l) ∧
  (∀ π o, ¬ Observe DD exls_Θ exls_A R π o).
Proof.
  intros R. assert (HΘ : exls_Θ !! R = None) by reflexivity.
  destruct (outside_theta (DD := DD) exls_A exls_M R HΘ) as (_ & H1 & H2 & H3). by split_and!.
Qed.
