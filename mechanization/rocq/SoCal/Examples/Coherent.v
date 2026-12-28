(** * Coherence, adequacy and initialization examples

    Valid derivations where a derivation is the point, and predicate
    examples elsewhere, kept apart in the comments. Negative facts are
    proved, not inferred from failed automation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs FinEnvs Traversal Deriv Results.Deriv Chains Typing Results.Typing
  Rename Admission Results.Admission Coherent Results.Coherent Results.Adequacy Results.InitPrereq
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.FinEnvs Examples.Admission.

Notation Ud := (MkTy 99).
Notation R3 := (MkRegion 30).
Notation R6 := (MkRegion 31).
Notation R7 := (MkRegion 32).
Notation R9 := (MkRegion 33).
Notation L3a := (MkAtom 30).
Notation L9 := (MkAtom 33).
Notation Lk := (MkAtom 77).

Lemma not_declared_Ud : ¬ Declared DD Ud.
Proof. by_decide. Qed.

Lemma no_ctors_Ud K τs : ¬ InCtors DD Ud K τs.
Proof. intros (d & Hd & Hn & _). cbv delta [DD] in Hd. list_mem Hd; subst; discriminate. Qed.

(** ** A valid zero-clause case, outside the declaredness hypotheses

    [case L3a^{R3} of] (no clause) at [Θ = {R3 ↦ Ud}], [Ud] undeclared. The
    scrutinee's type has no constructor, so T-Case's coverage premise holds
    with no clause. The derivation is valid but not clause-complete, the
    lemma's hypothesis fails at [R3], and its result (at a region outside
    [Θ]) does not agree with its position: lem:located-coherent needs
    clause-completeness. *)
Definition l3 : Loc := MkLoc L3a (MkPos R3 []).
Definition Θz : Theta := {[R3 := Ud]}.
Definition Gz : TyCtx := MkTyCtx ∅ {[l3]} ∅.
Definition Ωz : AlCtx := MkAlCtx ∅ ∅ ∅.
Definition sz : LTy := MkLTy Ud l3.
Definition tres : LTy := MkLTy Tree (MkLoc L9 (MkPos R9 [])).
Definition tz : rtree TLabel :=
  RNode (MkTLabel (RCase sz) (JExp (MkEJ Θz Gz Ωz (ECase (VLoc l3) []) tres Ωz)))
    [leaf RConcLoc (MkEJ Θz Gz Ωz (EVal (VLoc l3)) sz Ωz)].

Example ex_zero_clause :
  TValid DD [] tz ∧ ¬ ClauseComplete tz ∧ ¬ CCHyp DD (tconcl tz) ∧ ¬ ResultAgrees DD (tconcl tz).
Proof.
  split_and!.
  - apply adequacy_Case. split_and!.
    + split; [constructor|]. intros K τs Hc. by apply no_ctors_Ud in Hc.
    + done.
    + eexists. split_and!; [done| |eprem]. apply adequacy_ConcLoc. split; [|done]. simpl.
      split_and!; [done|unfold Gz; set_solver|exists Ud; split; [done|constructor]|reflexivity].
    + by intros i p k Hp.
  - intros Hcc. specialize (Hcc [] _ 0 eq_refl eq_refl). lia.
  - intros [Hd _]. apply not_declared_Ud. apply (Hd R3); [|done]. left. simpl. unfold loc_names. set_solver.
  - intros (τR & HL & _). done.
Qed.

(** ** An undeclared [letregion] annotation (predicate example)

    [letregion R3 : Ud in case L3a^{R3} of], at [Θ = Θb] whose every entry
    is declared. The first hypothesis holds at [Θb], and the [letregion]
    hypothesis fails; a node of the body would read [Θb[R3 ↦ Ud]], where
    the proof's invariant fails at a region the body names. This shows
    only that the first hypothesis does not cover the body's environment;
    no valid non-clause-complete derivation of this term is built, so it
    is not a proof that the second hypothesis is necessary. *)
Definition e_lr : Expr := ELetRegion R3 Ud (ECase (VLoc l3) []).

Example ex_undeclared_letregion :
  AllDecl DD Θb ∧
  DeclaredAt DD Θb (λ R, NRegion R ∈ expr_names e_lr ∨ NRegion R ∈ tenv_names ∅) ∧
  ¬ Forall (Declared DD) (lr_binders e_lr).*2 ∧
  ¬ DeclaredAt DD (<[R3 := Ud]> Θb) (λ R, NRegion R ∈ expr_names (ECase (VLoc l3) [])).
Proof.
  split_and!.
  - intros R τ HL. unfold Θb in HL. apply lookup_singleton_Some in HL as [_ <-]. by_decide.
  - intros R τ _ HL. unfold Θb in HL. apply lookup_singleton_Some in HL as [_ <-]. by_decide.
  - simpl. intros H. apply Forall_cons in H as [H _]. by apply not_declared_Ud.
  - intros Hd. apply not_declared_Ud. apply (Hd R3); [simpl; unfold loc_names; set_solver|by rewrite lookup_insert].
Qed.

(** ** An unused undeclared entry of [Θ]

    [Θ = {Rb ↦ Tree, R9 ↦ Ud}]: not every entry is declared, but [R9] occurs
    neither in the subject nor in [Γ], so the lemma's restricted hypothesis
    holds; a valid derivation there is clause-complete by the lemma. *)
Definition Θu : Theta := {[Rb := Tree; R9 := Ud]}.
Definition tu : rtree TLabel := leaf RConcLoc (MkEJ Θu (MkTyCtx ∅ {[lr Lb]} ∅) Ωz (EVal (VLoc (lr Lb))) tT Ωz).

Example ex_unused_undeclared :
  ¬ AllDecl DD Θu ∧ TValid DD [] tu ∧ CCHyp DD (tconcl tu) ∧ ClauseComplete tu.
Proof.
  assert (Hv : TValid DD [] tu).
  { apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|set_solver|tyat|reflexivity]. }
  assert (Hh : CCHyp DD (tconcl tu)).
  { split; [|constructor]. intros R τ [HR|HR] HL.
    - simpl in HR. unfold loc_names, pos_names in HR. simpl in HR.
      apply elem_of_cons in HR as [HR|HR]; [done|]. apply elem_of_list_singleton in HR. injection HR as ->.
      unfold Θu in HL. rewrite lookup_insert in HL. injection HL as <-. by_decide.
    - simpl in HR. unfold tenv_names in HR. rewrite map_to_list_empty in HR; by apply not_elem_of_nil in HR. }
  split_and!; [|done|done|].
  - intros H. apply not_declared_Ud, (H R9). reflexivity.
  - apply (lem_clause_complete_declared (FD := []) DD_wf); done.
Qed.

(** ** Nested [letregion] nodes, each read at its own [Θ]

    [letregion R6 : P in letregion R7 : P in w] at [Θn = {R2 ↦ P}]: the outer
    node at [Θn], the inner at [Θn[R6 ↦ P]], the variable at
    [Θn[R6 ↦ P][R7 ↦ P]]. *)
Definition Θn : Theta := {[R2 := P]}.
Definition Gn : TyCtx := MkTyCtx {[vw := tw]} {[lw]} ∅.
Definition Θn1 : Theta := <[R6 := P]> Θn.
Definition Θn2 : Theta := <[R7 := P]> Θn1.
Definition An1 : AEnv := <[R6 := Unstarted]> ∅.
Definition An2 : AEnv := <[R7 := Unstarted]> An1.

Definition tn2 : rtree TLabel := leaf RVar (MkEJ Θn2 Gn (MkAlCtx An2 ∅ ∅) (EVal (VVar vw)) tw (MkAlCtx An2 ∅ ∅)).
Definition tn1 : rtree TLabel :=
  RNode (MkTLabel (RLetRegion An2 ∅) (JExp (MkEJ Θn1 Gn (MkAlCtx An1 ∅ ∅) (ELetRegion R7 P (EVal (VVar vw))) tw
    (MkAlCtx (a_remove An2 R7) ∅ ∅)))) [tn2].
Definition tn0 : rtree TLabel :=
  RNode (MkTLabel (RLetRegion (a_remove An2 R7) ∅) (JExp (MkEJ Θn Gn (MkAlCtx ∅ ∅ ∅)
    (ELetRegion R6 P (ELetRegion R7 P (EVal (VVar vw)))) tw (MkAlCtx (a_remove (a_remove An2 R7) R6) ∅ ∅)))) [tn1].

Lemma Fresh_region_Gn R : R ≠ R2 → Fresh (NRegion R) (tenv_names {[vw := tw]}) ∧ Fresh (NRegion R) (locset_names {[lw]}).
Proof.
  intros Hne. split.
  - apply Fresh_tenv_iff. intros x t Hx. apply lookup_singleton_Some in Hx as [<- <-]. split; [done|].
    unfold lty_names, loc_names, pos_names. simpl. intros H. apply elem_of_cons in H as [H|H]; [done|].
    apply elem_of_list_singleton in H. by injection H.
  - apply Fresh_locset_iff. intros x Hx. apply elem_of_singleton in Hx as ->.
    unfold loc_names, pos_names. simpl. intros H. apply elem_of_cons in H as [H|H]; [done|].
    apply elem_of_list_singleton in H. by injection H.
Qed.

Lemma valid_tn0 : TValid DD [] tn0.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. destruct (Fresh_region_Gn R6) as [H1 H2]; [done|].
      split_and!; [done|done|unfold Fresh; by_decide|apply AFresh_region_empty|unfold Fresh; by_decide|unfold Fresh; by_decide].
    + done.
    + set_solver.
    + set_solver.
    + reflexivity.
    + reflexivity.
  - exists tn1. split_and!; [done| |].
    + apply adequacy_LetRegion. split.
      * unfold Rule_LetRegion. simpl. split_and!.
        -- reflexivity.
        -- unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. destruct (Fresh_region_Gn R7) as [H1 H2]; [done|].
           split_and!; [done|done|unfold Fresh; by_decide| |unfold Fresh; by_decide|unfold Fresh; by_decide].
           unfold AFresh. rewrite AEnvOcc_region. unfold An1. rewrite lookup_insert_ne by done. rewrite lookup_empty.
           by intros [].
        -- done.
        -- set_solver.
        -- set_solver.
        -- reflexivity.
        -- reflexivity.
      * exists tn2. split_and!; [done| |].
        -- apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|set_solver|tyat|reflexivity].
        -- simpl. split_and!; try done; reflexivity.
    + simpl. split_and!; try done; reflexivity.
Qed.

Example ex_nested_letregion :
  TValid DD [] tn0 ∧
  judg_theta (tconcl tn0) = Θn ∧ label_at tn0 [0] = Some (rlabel tn1) ∧ judg_theta (tconcl tn1) = Θn1 ∧
  label_at tn0 [0; 0] = Some (rlabel tn2) ∧ judg_theta (tconcl tn2) = Θn2 ∧
  Θn !! R6 = None ∧ Θn1 !! R6 = Some P ∧ Θn1 !! R7 = None ∧ Θn2 !! R7 = Some P ∧
  AllNodes (NodeCoherent DD) tn0.
Proof.
  assert (Hcc : ClauseComplete tn0).
  { apply (lem_clause_complete_declared (FD := []) DD_wf); [apply valid_tn0|]. split.
    - intros R τ _ HL. unfold Θn in HL. apply lookup_singleton_Some in HL as [_ <-]. by_decide.
    - simpl. repeat constructor; by_decide. }
  pose proof (lem_annotations_coherent DD_wf tn0 valid_tn0 Hcc) as Han. simpl in Han.
  split_and!; try reflexivity; [apply valid_tn0|]. apply Han. split_and!; simpl.
  - intros x u Hx. apply lookup_singleton_Some in Hx as [_ <-]. apply LtyCoherent_TyAt. tyat.
  - intros l Hl. apply elem_of_singleton in Hl as ->. exists P. split; [done|constructor].
  - intros l R τ Hl. by rewrite lookup_empty in Hl.
  - intros l le u Hl. by rewrite lookup_empty in Hl.
Qed.

(** ** [Σ]'s coherence is a condition of its own (predicate example)

    A triple whose [Γ] and [C] are coherent but whose [Σ] holds a location
    at a path off [paths(Tree)] (the self-recursive [(Node, 2)]). And at
    Advance-Field's index 1, [FieldChain] holds of any [C], even empty, so
    no [C] entry supplies the annotation's path: [Σ] does. *)
Example ex_sigma_distinct :
  let G := MkTyCtx ∅ {[MkLoc Lb (MkPos Rb [MkKey Node 2])]} ∅ in
  ¬ CoherentCtx DD Θb G ∧
  (∀ x t, tc_G G !! x = Some t → LtyCoherent DD Θb t) ∧
  (∀ l R τ, tc_C G !! l = Some (LStart R τ) → Θb !! R = Some τ) ∧
  (∀ l le t, tc_C G !! l = Some le → t ∈ le_ltys le → LtyCoherent DD Θb t) ∧
  FieldChain DD ∅ (lr Lb) Node 1 (lr Lb).
Proof.
  simpl. split_and!.
  - intros (_ & H2 & _). destruct (H2 (MkLoc Lb (MkPos Rb [MkKey Node 2]))) as (τR & HL & Hp); [set_solver|].
    simpl in *. unfold Θb in HL. rewrite lookup_singleton in HL. injection HL as <-. apply paths_Tree in Hp as [Hp|Hp]; done.
  - intros x t Hx. by rewrite lookup_empty in Hx.
  - intros l R τ Hl. by rewrite lookup_empty in Hl.
  - intros l le t Hl. by rewrite lookup_empty in Hl.
  - split_and!; [lia|done|]. exists [Lb]. split_and!; [done|done|done|intros k ? ?; lia].
Qed.

(** ** Bare-location adequacy is weaker than located-type adequacy *)
Definition l_off : Loc := MkLoc Lb (MkPos Rb [MkKey Node 2]).

Example ex_bare_vs_located :
  LocAdq DD Θb l_off ∧ ¬ LtyAdq DD Θb (MkLTy Tree l_off) ∧
  LocAdq DD Θb (lr Lb) ∧ ¬ LtyAdq DD Θb (MkLTy P (lr Lb)) ∧
  ExprAdq DD Θb (EVal (VLoc l_off)) ∧ ¬ ExprAdq DD Θb (ELet vx (MkLTy Tree l_off) (EVal (VLoc l_off)) (EVal (VVar vx))).
Proof.
  assert (Hloc : ∀ l, pos_region (loc_pos l) = Rb → LocAdq DD Θb l).
  { intros l Hl. exists Tree. rewrite Hl. split; [done|by_decide]. }
  assert (Hoff : ¬ LtyAdq DD Θb (MkLTy Tree l_off)).
  { intros [_ (τR & HL & Hp & _)]. simpl in *. unfold Θb in HL. rewrite lookup_singleton in HL. injection HL as <-.
    apply paths_Tree in Hp as [Hp|Hp]; done. }
  split_and!; [by apply Hloc|done|by apply Hloc| |by apply Hloc|].
  - intros [_ (τR & HL & _ & Ht)]. simpl in *. unfold Θb in HL. rewrite lookup_singleton in HL. injection HL as <-.
    apply TypeAt_nil_inv in Ht. discriminate.
  - intros (H & _). by apply Hoff.
Qed.

(** ** Initialization prerequisites of an admitted program

    Examples.Admission's [prog_node], at [b = (Rb, Lb, Tree)]: every entry
    of [Θb] is declared, its main premise, the witness tree's own child
    [t1], is clause-complete,
    coherent at every node and has an adequate subject, it is discharged
    outright, and its initial components are grounded at [M_0]. *)
Example ex_init_prerequisites_node :
  AllDecl DD Θb ∧ ClauseComplete t1 ∧ AllNodes (NodeCoherent DD) t1 ∧ ExprAdq DD Θb e1 ∧
  ∃ A0 N0 Oc,
    tconcl t1 = JExp (MkEJ Θb (MkTyCtx ∅ ∅ {[lr Lb := LStart Rb Tree]}) (MkAlCtx A0 N0 ∅) e1 tT Oc) ∧
    DischargedOutright (MkEJ Θb (MkTyCtx ∅ ∅ {[lr Lb := LStart Rb Tree]}) (MkAlCtx A0 N0 ∅) e1 tT Oc) ∧
    Grounded (MkTyCtx ∅ ∅ {[lr Lb := LStart Rb Tree]}) (MkAlCtx A0 N0 ∅) (init_menv DD bN) e1 [].
Proof.
  pose proof ex_admitted_node as Ha.
  destruct (init_prerequisites _ _ _ _ _ _ Ha)
    as (ks & k & A0 & N0 & Oc & Ht & Hk & Hv & Hc & Hcc & Hall & _ & Hdis & Hg & Hadq & _).
  unfold tprog in Ht. injection Ht as <-. simpl in Hk. injection Hk as <-.
  split_and!; [apply (init_theta_declared _ _ _ _ _ _ Ha)|done|done| |].
  - destruct Hadq as (_ & _ & Hs & _). simpl in Hs. by apply Forall_cons in Hs as [? _].
  - by exists A0, N0, Oc.
Qed.

(** ** Containment bounds the atoms of an infinite family

    At [DD_cycle], [fam_const TA Lk] answers at infinitely many paths, of
    unbounded length, yet only [Lk] occurs in it: containment at a map
    binding [Lk^{R0}] places every atom of the allocation environment in
    a one-element list. *)
Definition A_inf : AEnv := {[MkRegion 0 := Started (fam_const DD_cycle TA Lk)]}.
Definition M_inf : MEnv := {[MkLoc Lk (MkPos (MkRegion 0) []) := CMk 0 ∅]}.

Example ex_grounded_infinite :
  (∀ n, ∃ π, n ≤ length π ∧ fam_const DD_cycle TA Lk π = Some Lk) ∧
  Grounded (MkTyCtx ∅ ∅ ∅) (MkAlCtx A_inf ∅ ∅) M_inf (EVal (VVar vx)) [] ∧
  ∀ L, AEnvOcc A_inf (NAtom L) → L = Lk.
Proof.
  assert (Hg : Grounded (MkTyCtx ∅ ∅ ∅) (MkAlCtx A_inf ∅ ∅) M_inf (EVal (VVar vx)) []).
  { intros a Hs Ho. apply elem_of_app. left. unfold menv_names, M_inf. rewrite map_to_list_singleton. simpl.
    unfold loc_names, pos_names. simpl.
    unfold StaticOcc in Ho. simpl in Ho. destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]].
    - unfold tenv_names in Ho. rewrite map_to_list_empty in Ho; by apply not_elem_of_nil in Ho.
    - unfold locset_names in Ho. rewrite elements_empty in Ho; by apply not_elem_of_nil in Ho.
    - unfold cenv_names in Ho. rewrite map_to_list_empty in Ho; by apply not_elem_of_nil in Ho.
    - destruct Ho as (R & s & Hl & Ho). unfold A_inf in Hl. apply lookup_singleton_Some in Hl as [<- <-].
      destruct Ho as [->|Ho]; [set_solver|]. apply FamOcc_const in Ho as ->. set_solver.
    - unfold locset_names in Ho. rewrite elements_empty in Ho; by apply not_elem_of_nil in Ho.
    - unfold locset_names in Ho. rewrite elements_empty in Ho; by apply not_elem_of_nil in Ho. }
  split_and!; [|done|].
  - intros n. destruct (TA_unbounded n) as (π & Hp & Hn). exists π. split; [done|]. unfold fam_const.
    by rewrite decide_True.
  - intros L Ho. pose proof (grounded_atoms_finite _ _ _ _ _ Hg L Ho) as H. simpl in H.
    unfold menv_names, M_inf in H. rewrite map_to_list_singleton in H. simpl in H. unfold loc_names, pos_names in H.
    simpl in H. set_solver.
Qed.
