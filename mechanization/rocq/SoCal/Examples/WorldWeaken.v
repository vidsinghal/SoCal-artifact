(** * Region-environment weakening (lem:world-weaken): examples

    **Valid derivations, transported** (each a checked typing tree at [Θ],
    and its [ww_tree] at an extension [Θ'] checked valid through
    [TValid_ww], [fun_ww] or [prog_ww]):
    - [ex_harmless]: [Examples.TypingMore.tlr], [letregion R₅ : P in
      letloc L₅^{R₅} = start R₅ in …], at [Θ_g] and at [Θ_g[R₁₄₉ ↦ Tree]],
      a region the subject does not bind. The [start] premise is read at
      [Θ'[R₅ ↦ P]]; the judgment is derivable at [Θ']. [ex_harmless_thm]
      instantiates [lem_world_weaken] itself there.
    - [ex_nested]: [letregion R₁₄₁ : P in letregion R₁₄₂ : Tree in w],
      a derivation built here, at [Θ_g] and at [Θ_g[R₁₄₉ ↦ Tree]]: the
      root is at [Θ'], the node at [[0]] at [Θ'[R₁₄₁ ↦ P]], the leaf at
      [[0;0]] at [Θ'[R₁₄₁ ↦ P][R₁₄₂ ↦ Tree]] -- not every node at [Θ'].
    - [ex_fun_prog]: [Examples.TypingMore.tfun] (T-FunctionDef) and
      [tprog_f] (T-Program) at [Θ_f[R₁₄₉ ↦ P]].
    - [ex_pending_paths]: [Examples.Typing.t1leaf] ([MkP L_b^{R_b.(Node,1)}],
      input pending [{L_b^{R_b}, L_b^{R_b.(Node,1)}}], output pending
      [{L_b^{R_b}}], nonempty), transported to [Θ_b[R₁₄₉ ↦ P]] and fed to
      [lem_pending_paths] (valid by [TValid_ww], clause-complete by
      [ClauseComplete_ww]): the output member [L_b^{R_b}] is at a path.

    **Collision (negative, full derivations ruled out)**:
    - [ex_collision]: [Θ_g[R₅ ↦ P]] adds the region [tlr] binds.
      [WWAvoid] fails, the transformed tree is not valid, and no
      derivation of the judgment at [Θ_g[R₅ ↦ P]] exists at all (by
      inversion of [Typing]: T-LetRegion is the only rule for the subject
      and asks [Θ(R₅)] undefined). At [Θ_g[R₁₄₂ ↦ Tree]] the nested tree's
      root is fine but its inner [letregion] node fails.

    **Runtime** (concrete environments; the state of [ex_storewf] is a
    full fourteen-clause state, the others are predicate-level):
    - [ex_runtime_cov]: [Examples.ClaimDescends.M4] at [Θ_h] and
      [Θ_h[R₁₄₉ ↦ P]]: [MCov] proved, [MRes]/[AllocPos] equivalent, a
      concrete resolution and allocated position read at [Θ'].
      Predicate-only contrast: [M_u = {L₁₄₉^{R₁₄₉} ↦ ⟨0⟩}] is not covered,
      and its position is allocated at [Θ'] but not at [Θ].
    - [ex_obs_nocov] (predicate-only): [A₆ = {R₁₄₉ ↦ φ}], [R₁₄₉ ∉ dom Θ_h]:
      [A₆(R₁₄₉.ε) = φ] undefined at [Θ_h], defined at [Θ'], [¬ ACov];
      the monotone direction ([Observe_mono]) holds, the converse fails.
    - [ex_allocwf_nocov] (predicate-only): with [M_u] and [A₆],
      awf:unstarted holds at [Θ_h] (vacuously: [paths(R₁₄₉)] is empty
      there) and fails at [Θ'] (the key [L₁₄₉^{R₁₄₉}] resolves) -- why
      [StoreWF_cov] needs coverage.
    - [ex_storewf]: [Examples.ClaimBelowWrapper.storewf4] (nonempty store,
      four observed entries, member-front non-vacuous) transported to
      [Θ_h[R₁₄₉ ↦ P]] by [StoreWF_cov], with [MCov] and [ACov] proved;
      the write log too ([WLog_cov]); member-front, an observed entry and
      a frontier read at [Θ'].

    Not exercised: [WfInv_ww] / [lem_world_weaken_runtime] (they need a
    full [WfInv], i.e. adequacy, which no existing example state
    provides with a store); the [Adequate_ww] path. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope Results.Dynamic
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimBelow
  Results.UnkeyedPending Results.PendingPaths Results.WorldWeaken
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper.

Notation Rw1 := (MkRegion 141).
Notation Rw2 := (MkRegion 142).
Notation Rw9 := (MkRegion 149).
Notation Lw9 := (MkAtom 149).

(** ** Extensions by a fresh region *)

Lemma ext_fresh Θ R τ : Θ !! R = None → ThetaExt Θ (<[R := τ]> Θ).
Proof. intros H R0 τ0 H0. rewrite lookup_insert_ne; [done|]. intros ->. congruence. Qed.

Lemma avoid_fresh Θ R τ ns : Θ !! R = None → NRegion R ∉ ns → NewAvoid Θ (<[R := τ]> Θ) ns.
Proof.
  intros H Hn R0 H1 H2. destruct (decide (R0 = R)) as [->|Hne]; [done|].
  rewrite lookup_insert_ne in H2 by done. rewrite H1 in H2. by destruct H2.
Qed.

Ltac wcc := repeat match goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split
  | |- ∀ n, case_clauses _ = Some n → 1 ≤ n => let n := fresh in let H := fresh in intros n H; discriminate H
  | |- Forall _ _ => constructor
  end.

(** ** 1. A harmless extension (valid) *)

Definition Θ1' : Theta := <[Rw9 := Tree]> Θg.

Lemma valid_tlr_c : TValid DD [] (tlr F5c).
Proof. apply valid_tlr. done. Qed.

Lemma avoid_tlr : WWAvoid (judg_theta (tconcl (tlr F5c))) Θ1' (tconcl (tlr F5c)).
Proof. split; [apply ext_fresh; reflexivity|apply avoid_fresh; [reflexivity|by_decide]]. Qed.

Example ex_harmless :
  TValid DD [] (ww_tree Θ1' (tlr F5c)) ∧
  tconcl (ww_tree Θ1' (tlr F5c)) = JExp (MkEJ Θ1' (MkTyCtx Γd Σd ∅) Ωc elr tw Ωc) ∧
  (∃ lab, label_at (ww_tree Θ1' (tlr F5c)) [0] = Some lab ∧ lrule lab = RStart ∧
     judg_theta (lconcl lab) = <[R5 := P]> Θ1') ∧
  Typing DD [] (JExp (MkEJ Θ1' (MkTyCtx Γd Σd ∅) Ωc elr tw Ωc)).
Proof.
  pose proof (TValid_ww DD [] (tlr F5c) Θ1' valid_tlr_c avoid_tlr) as Hv.
  split_and!; [exact Hv|reflexivity|eexists; split_and!; reflexivity|].
  change (Typing DD [] (tconcl (ww_tree Θ1' (tlr F5c)))). by apply tree_Typing.
Qed.

(** The theorem itself at the same instance: the correspondence at every
    address, and each node of [t] at [Θ_g] followed by the extensions. *)
Example ex_harmless_thm :
  TValid DD [] (ww_tree Θ1' (tlr F5c)) ∧ (ClauseComplete (ww_tree Θ1' (tlr F5c)) ↔ ClauseComplete (tlr F5c)) ∧
  (∀ p s', subtree_at (ww_tree Θ1' (tlr F5c)) p = Some s' →
     judg_theta (tconcl s') = ins_all (lr_exts (tlr F5c) p) Θ1').
Proof.
  destruct (lem_world_weaken DD [] (tlr F5c) Θg Θ1' _ _ _ _ _ valid_tlr_c eq_refl
    ltac:(apply ext_fresh; reflexivity) ltac:(apply avoid_fresh; [reflexivity|by_decide]))
    as (Hv & _ & _ & _ & _ & Ht & Hc).
  split_and!; [exact Hv|exact Hc|exact Ht].
Qed.

(** ** 2. Nested local regions (valid): each node at its own environment

    [letregion R₁₄₁ : P in letregion R₁₄₂ : Tree in w] at [Θ_g], [w : P@L_w^{R₂}]. *)

Definition wnG : TyCtx := MkTyCtx Γd Σd ∅.
Definition wnA1 : AEnv := {[Rw1 := Unstarted]}.
Definition wnA12 : AEnv := <[Rw2 := Unstarted]> wnA1.
Definition wnΘ1 : Theta := <[Rw1 := P]> Θg.
Definition wnΘ12 : Theta := <[Rw2 := Tree]> wnΘ1.
Definition wn_in : Expr := ELetRegion Rw2 Tree (EVal (VVar vw)).
Definition wn_out : Expr := ELetRegion Rw1 P wn_in.

Definition wn_leaf : rtree TLabel :=
  leaf RVar (MkEJ wnΘ12 wnG (MkAlCtx wnA12 ∅ ∅) (EVal (VVar vw)) tw (MkAlCtx wnA12 ∅ ∅)).
Definition wn_mid : rtree TLabel :=
  RNode (MkTLabel (RLetRegion wnA12 ∅) (JExp (MkEJ wnΘ1 wnG (MkAlCtx wnA1 ∅ ∅) wn_in tw (MkAlCtx wnA1 ∅ ∅))))
    [wn_leaf].
Definition wn_t : rtree TLabel :=
  RNode (MkTLabel (RLetRegion wnA1 ∅) (JExp (MkEJ Θg wnG Ωc wn_out tw Ωc))) [wn_mid].

Lemma fresh_wnG R : R ≠ R2 → Fresh (NRegion R) (tenv_names Γd) ∧ Fresh (NRegion R) (locset_names Σd).
Proof.
  intros HR. split.
  - apply Fresh_tenv_iff. intros x t Hx. unfold Γd in Hx. map_cases Hx. split; [intros [=]|].
    unfold Fresh. simpl. set_solver.
  - apply Fresh_locset_iff. intros x Hx. unfold Σd in Hx. apply elem_of_singleton in Hx as ->.
    unfold Fresh. simpl. set_solver.
Qed.

Lemma valid_wn_leaf : TValid DD [] wn_leaf.
Proof. apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σd; set_solver|tyat|reflexivity]. Qed.

Lemma valid_wn_mid : TValid DD [] wn_mid.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. destruct (fresh_wnG Rw2 ltac:(done)) as [H1 H2].
      split_and!; [exact H1|exact H2|unfold Fresh; by_decide| |unfold Fresh; by_decide|unfold Fresh; by_decide].
      unfold AFresh. rewrite AEnvOcc_region. unfold wnA1. rewrite lookup_singleton_ne by done. by intros [].
    + done.
    + set_solver.
    + set_solver.
    + unfold a_remove, wnA12. rewrite delete_insert; [done|reflexivity].
    + apply set_eq. intros x. rewrite elem_of_filter. set_solver.
  - exists wn_leaf. split_and!; [done|apply valid_wn_leaf|]. simpl. split_and!; try done.
Qed.

Lemma valid_wn_t : TValid DD [] wn_t.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. destruct (fresh_wnG Rw1 ltac:(done)) as [H1 H2].
      split_and!; [exact H1|exact H2|unfold Fresh; by_decide|apply AFresh_region_empty|unfold Fresh; by_decide
        |unfold Fresh; by_decide].
    + done.
    + set_solver.
    + set_solver.
    + unfold a_remove, wnA1. by rewrite delete_singleton.
    + apply set_eq. intros x. rewrite elem_of_filter. set_solver.
  - exists wn_mid. split_and!; [done|apply valid_wn_mid|]. simpl. split_and!; try done.
Qed.

Lemma cc_wn_t : ClauseComplete wn_t.
Proof. unfold wn_t, wn_mid, wn_leaf, leaf. wcc. Qed.

Definition wnΘ' : Theta := <[Rw9 := Tree]> Θg.

Lemma avoid_wn : WWAvoid (judg_theta (tconcl wn_t)) wnΘ' (tconcl wn_t).
Proof. split; [apply ext_fresh; reflexivity|apply avoid_fresh; [reflexivity|by_decide]]. Qed.

Example ex_nested :
  TValid DD [] wn_t ∧ TValid DD [] (ww_tree wnΘ' wn_t) ∧ ClauseComplete (ww_tree wnΘ' wn_t) ∧
  lr_exts wn_t [0] = [(Rw1, P)] ∧ lr_exts wn_t [0; 0] = [(Rw1, P); (Rw2, Tree)] ∧
  (∃ lab, label_at (ww_tree wnΘ' wn_t) [] = Some lab ∧ judg_theta (lconcl lab) = wnΘ') ∧
  (∃ lab, label_at (ww_tree wnΘ' wn_t) [0] = Some lab ∧ lrule lab = RLetRegion wnA12 ∅ ∧
     judg_theta (lconcl lab) = <[Rw1 := P]> wnΘ') ∧
  (∃ lab, label_at (ww_tree wnΘ' wn_t) [0; 0] = Some lab ∧ lrule lab = RVar ∧
     judg_theta (lconcl lab) = <[Rw2 := Tree]> (<[Rw1 := P]> wnΘ')) ∧
  (* not every node at Θ': the node at [0] is defined at R₁₄₁, the root's Θ' is not *)
  wnΘ' !! Rw1 = None ∧ (<[Rw1 := P]> wnΘ' : Theta) !! Rw1 = Some P ∧
  (* the original tree's nodes are at Θ_g followed by the same extensions *)
  (∀ s, subtree_at wn_t [0; 0] = Some s → judg_theta (tconcl s) = <[Rw2 := Tree]> (<[Rw1 := P]> Θg)).
Proof.
  pose proof (TValid_ww DD [] wn_t wnΘ' valid_wn_t avoid_wn) as Hv.
  split_and!; [exact valid_wn_t|exact Hv|by apply ClauseComplete_ww, cc_wn_t|reflexivity|reflexivity
    |eexists; split; reflexivity
    |destruct (ww_corr wnΘ' wn_t [0] (rlabel wn_mid) eq_refl) as (lab' & H1 & H2 & _ & H4);
       exists lab'; split_and!; [exact H1|exact H2|exact H4]
    |destruct (ww_corr wnΘ' wn_t [0; 0] (rlabel wn_leaf) eq_refl) as (lab' & H1 & H2 & _ & H4);
       exists lab'; split_and!; [exact H1|exact H2|exact H4]
    |reflexivity|reflexivity|].
  intros s Hs. rewrite (theta_at_valid wn_t [0; 0] s valid_wn_t Hs). reflexivity.
Qed.

(** ** 3. Collision: a new region the subject binds *)

Lemma typing_letregion_inv Θ G Ω R τa e t Ω' :
  Typing DD [] (JExp (MkEJ Θ G Ω (ELetRegion R τa e) t Ω')) → Θ !! R = None.
Proof.
  inversion 1; subst; try (destruct G; simpl in *; done).
  match goal with Hr : Rule_LetRegion _ _ _ |- _ => destruct Hr as [HR _]; exact HR end.
Qed.

Example ex_collision :
  ¬ WWAvoid Θg Θd' (tconcl (tlr F5c)) ∧
  ¬ TValid DD [] (ww_tree Θd' (tlr F5c)) ∧
  ¬ Typing DD [] (ww_judg Θd' (tconcl (tlr F5c))) ∧
  (* nested: the root's binder is not new, the inner one is *)
  ¬ WWAvoid Θg (<[Rw2 := Tree]> Θg) (tconcl wn_t) ∧
  ¬ TValid DD [] (ww_tree (<[Rw2 := Tree]> Θg) wn_t).
Proof.
  split_and!.
  - intros [_ HN]. apply (HN R5); [reflexivity|by eexists|by_decide].
  - intros [[Hr _] _]. destruct Hr as [HR _]. discriminate HR.
  - intros H. apply typing_letregion_inv in H. discriminate H.
  - intros [_ HN]. apply (HN Rw2); [reflexivity|by eexists|by_decide].
  - intros [_ [[[Hr _] _] _]]. destruct Hr as [HR _]. discriminate HR.
Qed.

(** ** 4. A function and a program judgment (valid) *)

Definition Θ4' : Theta := <[Rw9 := P]> Θf.

Example ex_fun_prog :
  (TValid DD FDf (ww_tree Θ4' tfun) ∧ tconcl (ww_tree Θ4' tfun) = JFun (MkFJ Θ4' fd_f)) ∧
  (TValid DD FDf (ww_tree Θ4' tprog_f) ∧ tconcl (ww_tree Θ4' tprog_f) = JProg (MkPrJ Θ4' prog_f tT Ωm)) ∧
  label_at (ww_tree Θ4' tprog_f) [0] = Some (MkTLabel (RFunDef ∅) (JFun (MkFJ Θ4' fd_f))).
Proof.
  assert (Hext : ThetaExt Θf Θ4') by (apply ext_fresh; reflexivity).
  assert (Hb : NewAvoid Θf Θ4' (expr_binders body_f)) by (apply avoid_fresh; [reflexivity|by_decide]).
  split_and!.
  - apply (fun_ww DD FDf tfun Θf Θ4' fd_f valid_tfun eq_refl Hext Hb).
  - apply (fun_ww DD FDf tfun Θf Θ4' fd_f valid_tfun eq_refl Hext Hb).
  - apply (prog_ww DD FDf tprog_f Θf Θ4' prog_f tT Ωm valid_tprog_f eq_refl Hext);
      [apply avoid_fresh; [reflexivity|by_decide]|].
    intros fd Hfd. apply elem_of_list_singleton in Hfd as ->. exact Hb.
  - apply (prog_ww DD FDf tprog_f Θf Θ4' prog_f tT Ωm valid_tprog_f eq_refl Hext);
      [apply avoid_fresh; [reflexivity|by_decide]|].
    intros fd Hfd. apply elem_of_list_singleton in Hfd as ->. exact Hb.
  - reflexivity.
Qed.

(** ** 5. Runtime readings under coverage *)

Definition Θ5' : Theta := <[Rw9 := P]> Θh.

Lemma ext5 : ThetaExt Θh Θ5'.
Proof. apply ext_fresh. reflexivity. Qed.

(** [M4]'s keys all stand in [R_o ∈ dom Θ_h]. *)
Lemma mcov_M4 : MCov Θh M4.
Proof.
  intros l c Hl. unfold M4 in Hl.
  repeat (apply lookup_insert_Some in Hl as [[<- _]|[_ Hl]]; [by eexists|]).
  apply lookup_singleton_Some in Hl as [<- _]. by eexists.
Qed.

(** An uncovered map: one key at [R₁₄₉ ∉ dom Θ_h]. *)
Definition lu9 : Loc := MkLoc Lw9 (MkPos Rw9 []).
Definition Mu : MEnv := {[lu9 := cP 0]}.

Lemma Mu_res5 : MRes DD Θ5' Mu lu9 (cP 0).
Proof.
  exists [], [], P, P, (cP 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor|by apply paths_P|reflexivity].
Qed.

Example ex_runtime_cov :
  (∀ l c, MRes DD Θ5' M4 l c ↔ MRes DD Θh M4 l c) ∧ (∀ ρ, AllocPos DD Θ5' M4 ρ ↔ AllocPos DD Θh M4 ρ) ∧
  MRes DD Θ5' M4 lpB (cP 0) ∧ AllocPos DD Θ5' M4 (MkPos Ro [κB2]) ∧
  (* the contrast, without coverage (predicate-only) *)
  ¬ MCov Θh Mu ∧ AllocPos DD Θ5' Mu (MkPos Rw9 []) ∧ ¬ AllocPos DD Θh Mu (MkPos Rw9 []).
Proof.
  split_and!.
  - intros l c. apply (MRes_cov DD Θh Θ5' ext5 M4 mcov_M4).
  - intros ρ. apply (AllocPos_cov DD Θh Θ5' ext5 M4 mcov_M4).
  - apply (MRes_cov DD Θh Θ5' ext5 M4 mcov_M4). exact M4_res_lpB.
  - apply (AllocPos_cov DD Θh Θ5' ext5 M4 mcov_M4). exists Lo, (cP 0). exact M4_res_lpB.
  - intros H. destruct (H lu9 (cP 0) ltac:(reflexivity)) as [τ Hτ]. discriminate Hτ.
  - exists Lw9, (cP 0). exact Mu_res5.
  - intros (Lx & c & π0 & π1 & τR & τ0 & c0 & _ & _ & HΘ & _). discriminate HΘ.
Qed.

(** ** 6. An observation outside [dom Θ] (predicate-only) *)

Definition A6 : AEnv := {[Rw9 := Unstarted]}.

Lemma obs6' : Observe DD Θ5' A6 Rw9 [] OPhi.
Proof. exists P. split_and!; [reflexivity|by apply paths_P|left; split; reflexivity]. Qed.

Example ex_obs_nocov :
  ¬ Observe DD Θh A6 Rw9 [] OPhi ∧ Observe DD Θ5' A6 Rw9 [] OPhi ∧ ¬ ACov Θh A6 ∧ ACov Θ5' A6 ∧
  (∀ R π o, Observe DD Θh A6 R π o → Observe DD Θ5' A6 R π o) ∧
  ¬ (∀ R π o, Observe DD Θ5' A6 R π o ↔ Observe DD Θh A6 R π o).
Proof.
  assert (Hn : ¬ Observe DD Θh A6 Rw9 [] OPhi) by (intros (τR & HΘ & _); discriminate HΘ).
  split_and!.
  - exact Hn.
  - exact obs6'.
  - intros H. destruct (H Rw9 Unstarted ltac:(reflexivity)) as [τ Hτ]. discriminate Hτ.
  - intros R s H. unfold A6 in H. apply lookup_singleton_Some in H as [<- _]. by eexists.
  - intros R π o. apply (Observe_mono DD Θh Θ5' ext5).
  - intros H. apply Hn, H, obs6'.
Qed.

(** awf:unstarted holds at [Θ_h] and fails at [Θ']: the key [L₁₄₉^{R₁₄₉}]
    of the uncovered [M_u] resolves only at [Θ']. *)
Example ex_allocwf_nocov S N : AllocWF DD Θh S Mu A6 N ∧ ¬ AllocWF DD Θ5' S Mu A6 N.
Proof.
  split.
  - split.
    + intros R HR (Lx & π & c & (τR & HΘ & _) & _). unfold A6 in HR. apply lookup_singleton_Some in HR as [<- _]. discriminate HΘ.
    + intros R π E (τR & HΘ & _ & [[_ [=]]|(f & L & HA & _)]). unfold A6 in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - intros [Hu _]. apply (Hu Rw9); [reflexivity|].
    exists Lw9, [], (cP 0). split; [exists P; split; [reflexivity|by apply paths_P]|exact Mu_res5].
Qed.

(** ** 7. Store well-formedness on a nonempty store, transported *)

Lemma acov_AB0 : ACov Θh AB0.
Proof. intros R s H. unfold AB0 in H. apply lookup_singleton_Some in H as [<- _]. by eexists. Qed.

Example ex_storewf :
  MCov Θh M4 ∧ ACov Θh AB0 ∧
  StoreWF DD Θ5' ΣB0 CBr AB0 NB0 UB0 M4 St4 ∧ WLog (AllocPos DD Θ5' M4) St4 ∧
  MemberFront DD Θ5' St4 AB0 M4 NB0 UB0 ∧
  Observe DD Θ5' AB0 Ro [κB1] (OLoc lc3) ∧ Front DD Θ5' St4 M4 NB0 lo0 (cBox 0 0 0 0).
Proof.
  split_and!.
  - exact mcov_M4.
  - exact acov_AB0.
  - apply (StoreWF_cov DD Θh Θ5' ext5 M4 mcov_M4 AB0 acov_AB0). exact storewf4.
  - apply (WLog_cov DD Θh Θ5' ext5 M4 mcov_M4). exact wlog4.
  - apply (MemberFront_cov DD Θh Θ5' ext5 M4 mcov_M4 AB0 acov_AB0). exact memberfront4.
  - apply (Observe_cov DD Θh Θ5' ext5 AB0 acov_AB0). apply observe_spec. reflexivity.
  - apply (Front_cov DD Θh Θ5' ext5 M4 mcov_M4).
    exists (cBox 0 0 0 0). split; [exact M4_res_lo0|]. right. split; [left; unfold NB0; set_solver|done].
Qed.

(** ** 8. Pending locations at paths, on a transported derivation *)

Definition Θ8' : Theta := <[Rw9 := P]> Θb.

Lemma ext8 : ThetaExt Θb Θ8'.
Proof. apply ext_fresh. reflexivity. Qed.

Lemma valid_t1leaf_ww : TValid DD [] (ww_tree Θ8' t1leaf).
Proof.
  apply TValid_ww; [exact valid_t1leaf|]. split; [exact ext8|apply avoid_fresh; [reflexivity|by_decide]].
Qed.

Lemma cc_t1leaf_ww : ClauseComplete (ww_tree Θ8' t1leaf).
Proof. apply ClauseComplete_ww. unfold t1leaf, leaf. wcc. Qed.

Example ex_pending_paths :
  jinN (tconcl (ww_tree Θ8' t1leaf)) = Some N0 ∧ joutN (tconcl (ww_tree Θ8' t1leaf)) = Some N1 ∧
  lr Lb ∈ N1 ∧ AtPath (DD := DD) Θ8' (lr Lb).
Proof.
  split_and!; [reflexivity|reflexivity|unfold N1; set_solver|].
  refine (lem_pending_paths (DD := DD) (FD := []) (ww_tree Θ8' t1leaf) valid_t1leaf_ww cc_t1leaf_ww N0 N1
    eq_refl eq_refl _ (lr Lb) ltac:(unfold N1; set_solver)).
  intros x Hx. simpl. unfold AtPath. unfold N0 in Hx. set_unfold in Hx.
  destruct Hx as [->| ->]; simpl.
  - rewrite (PathsReg_cov DD Θb Θ8' ext8 Rb); [|by eexists].
    exists Tree. split; [reflexivity|apply paths_Tree; by left].
  - rewrite (PathsReg_cov DD Θb Θ8' ext8 Rb); [|by eexists].
    exists Tree. split; [reflexivity|apply paths_Tree; by right].
Qed.
