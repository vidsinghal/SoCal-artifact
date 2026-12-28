(** * lem:entry-unwritten, lem:nursery-write-geometry, lem:step-appends and lem:allocpos-step: examples

    Prefix [exaps_]. Every theorem is applied to an actual state, typing
    derivation or step.
    - [exaps_entry]: lem:entry-unwritten at the configuration [prog_node]'s
      run reaches ([Examples.TypeSafety]). The pending [L_n^{R_b.(Node,1)}],
      at a nonempty path, resolves to [⟨1⟩] with root index [1]. [R_b.(Node,1)[1]]
      is unwritten, while [R_b.(Node,1)[0]] is written by the run's
      constructor step.
    - [exaps_tlet]: T-LetLoc-After ([t5] of the document's derivation) adds
      [L₃^{R.(Node,1)}] to its continuation's input. The rule-local part
      places it in [OwnWrite], on the bound atom. The T-Let [t6] that receives
      it adds nothing. Its first premise reads the material, and its
      continuation reads the first premise's output.
    - [exaps_branch] (branching, not clause-complete): a two-clause
      T-Case whose clauses end in zero-clause cases, its output holding a
      location at a position its input leaves empty. Part 2's per-trace
      form holds ([W_all]); the source's form fails ([¬ W], no trace).
    - [exaps_branch_cc] (branching, clause-complete): at [tasym]
      ([Examples.TraceCase]), whose subject binds distinct atoms, the
      output pending set lies within the input one ([nwg_out_sub_in]). So
      part 2's hypothesis fails at every output member.
    - [exaps_dc_append]: the run's D-DataConstructor step under
      [let p = □ in …]. The theorem's context is not the hole, and the one
      appended event is [(R_b.(Node,1)[0], MkP)], read off the step.
    - [exaps_no_write]: the run's D-Let-Val step keeps the store.
    - [exaps_start]: D-LetLoc-Start at a fresh region [R₅₀] beside the
      allocated region [0]. [R₅₀.(Node,1)] is newly allocated, the old
      allocations are kept, and disjointness is at [A = {R₅₀ ↦ φ}].
    - [exaps_after]: D-LetLoc-After traversing at [P] at a position of
      type [Tree] (a raw state). [TyAt ρ0 P] fails, and no traversal of
      [⟨0⟩] exists at the type at [ρ0], so [lem_allocpos_step_after]'s
      item does not apply; the general item gives the equality.
    - [exaps_field]: the whole lemma ([lem_allocpos_step]) at the run's
      D-LetLoc-Advance-Field step. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Typing Results.Typing Alloc Prepare Dynamic Results.Dynamic Traces Results.Traces Flow
  Results.OutputAtoms Results.Nursery Results.AllocDomain Results.PendingOut Results.ConeBlock Results.AllocPosStep
  Results.NurseryWriteGeometry Results.SubstBridge Results.SubstVal Admission Results.Admission StoreWF
  Results.StoreWF Results.InitCfg
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.Traversal
  Examples.Dynamic Examples.Admission Examples.TypeSafety Examples.Nursery Examples.TypingMore Examples.TraceCase.

(** ** lem:entry-unwritten *)

Definition exaps_N : LocSet := {[MkLoc (MkAtom 900) pRN]}.
Definition exaps_A : AEnv := {[Rb := Started (fam_const DD Tree (MkAtom 900))]}.

Lemma exaps_res : MRes DD Θb exts_M3 (MkLoc (MkAtom 900) pRN) (cP 1).
Proof.
  exists [], [κN1], Tree, Tree, (cTree 0 1).
  split_and!; [reflexivity|reflexivity|reflexivity|constructor|apply PathOf_Tree_N1|reflexivity].
Qed.

Lemma exaps_nursery : Nursery DD Θb exts_S1 exts_M3 exaps_N.
Proof.
  intros l Hl. apply elem_of_singleton in Hl as ->. exists (cP 1). split; [apply exaps_res|].
  rewrite written_at_spec. by_decide.
Qed.

Example exaps_entry :
  Steps DD [] (init_cfg prog_node bN Θb) (MkCfg Θb exts_S1 exts_M3 exts_e3') ∧
  Nursery DD Θb exts_S1 exts_M3 exaps_N ∧
  ObsAt DD Θb exaps_A pRN (OLoc (MkLoc (MkAtom 900) pRN)) ∧ pos_path pRN ≠ [] ∧
  MRes DD Θb exts_M3 (MkLoc (MkAtom 900) pRN) (cP 1) ∧ root_at (cP 1) [] = Some 1 ∧
  MkAddr pRN 1 ∉ addrs exts_S1 ∧ MkAddr pRN 0 ∈ addrs exts_S1 ∧
  ∃ c i, MRes DD Θb exts_M3 (MkLoc (MkAtom 900) pRN) c ∧ root_at c [] = Some i ∧ MkAddr pRN i ∉ addrs exts_S1.
Proof.
  assert (Ho : ObsAt DD Θb exaps_A pRN (OLoc (MkLoc (MkAtom 900) pRN))).
  { exists Tree. split_and!; [reflexivity|apply PathOf_Tree_N1|]. right. eexists _, _. split_and!; [reflexivity| |done].
    unfold fam_const. by rewrite decide_True by apply PathOf_Tree_N1. }
  split_and!; [apply exts_node_steps|apply exaps_nursery|exact Ho|done|apply exaps_res|reflexivity|by_decide|by_decide|].
  exact (lem_entry_unwritten exts_S1 exts_M3 exaps_A exaps_N Rb [κN1] (MkAtom 900) exaps_nursery Ho
    ltac:(by apply elem_of_singleton)).
Qed.

(** ** lem:nursery-write-geometry: T-LetLoc-After's material through a T-Let *)

Lemma exaps_v5 : TValid DD [] t5.
Proof. apply (TValid_subtree (DD := DD) (FD := []) t1 [1; 0; 0; 1]); [apply valid_t1|reflexivity]. Qed.

Lemma exaps_v6 : TValid DD [] t6.
Proof. apply (TValid_subtree (DD := DD) (FD := []) t1 [1; 0; 0; 1; 0]); [apply valid_t1|reflexivity]. Qed.

Lemma exaps_add5 : LocalAdd t5 0 (MkLoc L3 pRN).
Proof.
  exists t6, Θb, (MkTyCtx Γ4 Σ4 C3), Ω5, tT, Ωf. split_and!; [done|done|unfold Ω5, N5; simpl; set_solver|].
  unfold ThreadN. simpl. intros (Θ' & G' & Ω'' & τ' & Ω''' & Hs' & Hx). injection Hs' as <- <- <- <- <-.
  unfold Ω4, N4 in Hx. simpl in Hx. set_solver.
Qed.

Example exaps_tlet :
  RuleAddsN t5 (MkLoc L3 pRN) ∧ letloc_bind (rlabel t5) = Some (L3, pR) ∧ OwnWrite DD (rlabel t5) pRN ∧
  MkLoc L3 pRN ∉ N4 ∧ MkLoc L3 pRN ∈ N5 ∧
  nin (tconcl t6) = Some N5 ∧ nin (tconcl t6leaf) = Some N5 ∧ nout (tconcl t6leaf) = Some N4 ∧
  nin (tconcl t7) = Some N4 ∧ (∀ x, ¬ RuleAddsN t6 x).
Proof.
  assert (Hr : RuleAddsN t5 (MkLoc L3 pRN)) by (left; exists 0; apply exaps_add5).
  destruct (lem_nursery_write_geometry_own (DD := DD) (FD := []) t5 _ exaps_v5 ltac:(exact I) Hr) as (_ & _ & Hw).
  split_and!; [done|reflexivity|exact Hw|unfold N4; set_solver|unfold N5; set_solver|reflexivity|reflexivity|reflexivity
    |reflexivity|].
  intros x Hx. destruct (lem_nursery_write_geometry_own (DD := DD) (FD := []) t6 x exaps_v6 ltac:(exact I) Hx) as [Hp _].
  unfold prefix_rule in Hp. simpl in Hp. naive_solver.
Qed.

(** ** lem:nursery-write-geometry: branching *)

Definition exaps_x : Loc := MkLoc (MkAtom 77) (MkPos R3 []).
Definition exaps_Ωx : AlCtx := MkAlCtx ∅ {[exaps_x]} ∅.

Definition exaps_tz (G : TyCtx) : rtree TLabel :=
  RNode (MkTLabel (RCase (MkLTy T7 zlu)) (JExp (MkEJ Θo G Ωe ezero tstar exaps_Ωx)))
    [Examples.TypingLib.leaf RVar (MkEJ Θo G Ωe (EVal (VVar zu)) (MkLTy T7 zlu) Ωe)].
Definition exaps_cl (p : Pat) (bs : list (Var * LTy)) : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θo so Go Ωe p tstar exaps_Ωx)))
    [exaps_tz (MkTyCtx (bind_vars Γo bs) (bind_locs Σo bs) ∅)].
Definition exaps_br : rtree TLabel :=
  RNode (MkTLabel (RCase so) (JExp (MkEJ Θo Go Ωe (ECase (VVar zy) patsO) tstar exaps_Ωx)))
    [Examples.TypingLib.leaf RVar (MkEJ Θo Go Ωe (EVal (VVar zy)) so Ωe); exaps_cl (PClause Leaf [] ezero) [];
     exaps_cl (PClause Node bsO ezero) bsO].

Lemma exaps_valid_tz bs : (∀ b, b ∈ bs → b.1 ≠ zu) →
  TValid DD [] (exaps_tz (MkTyCtx (bind_vars Γo bs) (bind_locs Σo bs) ∅)).
Proof.
  intros Hbs. apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [constructor|]. intros K' τs' H. exfalso. ctors_inv H.
  - done.
  - eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl. split_and!; [| | |reflexivity].
    + rewrite lookup_bind_vars_notin; [reflexivity|]. intros (b & Hb1 & Hb)%elem_of_list_fmap. exact (Hbs b Hb (eq_sym Hb1)).
    + apply bind_locs_elem. left. unfold Σo. set_solver.
    + apply tyat_T7.
  - intros i p k Hp. done.
Qed.

Lemma exaps_valid_br : TValid DD [] exaps_br.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl.
    split_and!; [reflexivity|unfold Σo; set_solver|apply tyat_Tree_o|reflexivity].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!; try done.
        -- apply InCtors_Tree_Leaf.
        -- constructor.
        -- constructor.
      * eexists. split_and!; [done|apply exaps_valid_tz; set_solver|eprem].
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
        -- apply InCtors_Tree_Node.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; apply fresh_o; auto.
        -- by_decide.
        -- by_decide.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; discriminate.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; done.
      * eexists. split_and!; [done|apply exaps_valid_tz|eprem]. unfold bsO. set_solver.
Qed.

(** A T-Case node with only its scrutinee child has no trace; a T-Pattern
    node's traces are its body's. *)
Lemma exaps_case_one_no_trace lab k tr : rule_name (lrule lab) = NCaseR → ¬ IsTrace DD (RNode lab [k]) tr.
Proof.
  intros Hn Ht. inversion Ht; subst; try (unfold leaf_rule, prefix_rule in *; rewrite Hn in *; naive_solver).
  match goal with H : [k] !! ?i = Some _, Hi : 1 ≤ ?i |- _ => destruct i as [|[|i]]; simpl in H; [lia|done|done] end.
Qed.

Lemma exaps_pat_trace lab k tr : rule_name (lrule lab) = NPatternR → IsTrace DD (RNode lab [k]) tr → IsTrace DD k tr.
Proof. intros Hn Ht. inversion Ht; subst; try (unfold leaf_rule, prefix_rule in *; rewrite Hn in *; naive_solver). Qed.

Lemma exaps_no_trace tr : ¬ IsTrace DD exaps_br tr.
Proof.
  intros Ht. inversion Ht; subst; try (unfold leaf_rule, prefix_rule in *; simpl in *; naive_solver).
  match goal with H : _ !! _ = Some _ |- _ => rename H into Hl end.
  match goal with H : 1 ≤ _ |- _ => rename H into Hi end.
  match goal with H : IsTrace _ _ _ |- _ => rename H into Hk end.
  destruct i as [|[|[|i]]]; simpl in Hl; [lia| | |done]; injection Hl as <-;
    apply exaps_pat_trace in Hk; try done; (eapply exaps_case_one_no_trace; [|exact Hk]); reflexivity.
Qed.

Example exaps_branch :
  TValid DD [] exaps_br ∧ ¬ ClauseComplete exaps_br ∧
  nin (tconcl exaps_br) = Some ∅ ∧ nout (tconcl exaps_br) = Some {[exaps_x]} ∧
  W_all DD exaps_br (loc_pos exaps_x) ∧ ¬ W DD exaps_br (loc_pos exaps_x).
Proof.
  split_and!; [apply exaps_valid_br| |reflexivity|reflexivity| |].
  - intros Hcc. specialize (Hcc [1; 0] _ 0 eq_refl eq_refl). lia.
  - apply (lem_nursery_write_geometry_all (DD := DD) (FD := []) exaps_br ∅ {[exaps_x]} exaps_x exaps_valid_br eq_refl
      eq_refl); [set_solver|]. intros l' Hl'. by apply elem_of_empty in Hl'.
  - intros (tr & Ht & _). exact (exaps_no_trace tr Ht).
Qed.

Example exaps_branch_cc :
  TValid DD FDf tasym ∧ ClauseComplete tasym ∧
  ∀ x, x ∈ ac_N Ωm → x ∈ N0 ∧ ¬ ∀ l', l' ∈ N0 → loc_pos l' ≠ loc_pos x.
Proof.
  assert (Hnd : NoDup (ab (ECase (VVar vy) [PClause Leaf [] (EData Leaf (lr Lb) []); PClause Node bsN main_f]))) by by_decide.
  split_and!; [apply valid_tasym|apply tasym_cc|]. intros x Hx. split.
  - exact (nwg_out_sub_in (DD := DD) (FD := FDf) tasym _ _ _ _ _ _ valid_tasym tasym_cc eq_refl Hnd x Hx).
  - exact (nwg_hyp_fails (DD := DD) (FD := FDf) tasym _ _ _ _ _ _ x valid_tasym tasym_cc eq_refl Hnd Hx).
Qed.

(** ** lem:step-appends *)

Example exaps_dc_append :
  exts_E1 ≠ CHole ∧ e1 = fill exts_E1 (EData MkP lf []) ∧
  (∃ T, exts_S1 = [] ++ T ∧ length T ≤ 1 ∧ T = [(MkAddr pRN 0, MkP)]) ∧
  ∃ E K l vs i CF, E ≠ CHole ∧ e1 = fill E (EData K l vs) ∧ K = MkP ∧ loc_pos l = pRN ∧ i = 0 ∧
    MRes DD Θb exts_M0 l (CMk i CF) ∧ BasicStep DD [] Θb [] exts_M0 E (EData K l vs) Θb exts_S1 exts_M0 (EVal (VLoc l)).
Proof.
  split_and!; [discriminate|reflexivity| |].
  - destruct (lem_step_appends (DD := DD) (FD := []) _ _ _ _ _ _ _ _ exts_node_s1) as (T & HT & Hl).
    exists T. split_and!; [done|done|]. simpl in HT. by rewrite <-HT.
  - destruct (step_store_cases (DD := DD) (FD := []) _ _ _ _ _ _ _ _ exts_node_s1)
      as [Hs|(E & K & l & vs & i & CF & He & _ & _ & _ & Hc & Hs & Hb)]; [discriminate Hs|].
    unfold exts_S1, snoc in Hs. simpl in Hs. injection Hs as Hp Hi HK.
    exists E, K, l, vs, i, CF. split_and!; [|done|done|done|done|done|done].
    intros ->. simpl in He. discriminate He.
Qed.

Example exaps_no_write :
  Step DD [] (MkCfg Θb exts_S1 exts_M0 (fill exts_E1 (EVal (VLoc lf)))) (MkCfg Θb exts_S1 exts_M0 exts_e2) ∧
  ∀ T, exts_S1 = exts_S1 ++ T → T = [].
Proof.
  split; [apply exts_node_s2|]. intros T HT. apply (f_equal length) in HT. rewrite length_app in HT.
  destruct T; [done|simpl in HT; lia].
Qed.

(** ** lem:allocpos-step *)

Notation R50 := (MkRegion 50).
Definition exaps_Θs : Theta := {[MkRegion 0 := Tree; R50 := Tree]}.
Definition exaps_rs : Expr := ELetLoc (MkLoc (MkAtom 50) (MkPos R50 [])) (LStart R50 Tree) e_q.
Definition exaps_Ms : MEnv := <[MkLoc (MkAtom 70) (MkPos R50 []) := cTree 0 0]> M_n.

Lemma exaps_start_step :
  BasicStep DD [] exaps_Θs St_node M_n CHole exaps_rs exaps_Θs St_node exaps_Ms (atom_rename (MkAtom 50) (MkAtom 70) e_q).
Proof.
  apply (D_Start DD [] exaps_Θs St_node M_n CHole (MkAtom 50) R50 Tree e_q (MkAtom 70) (cTree 0 0)).
  - reflexivity.
  - apply zero_Tree.
  - fresh_ok.
Qed.

Example exaps_start :
  AllocPos DD exaps_Θs exaps_Ms (MkPos R50 [MkKey Node 1]) ∧ ¬ AllocPos DD exaps_Θs M_n (MkPos R50 [MkKey Node 1]) ∧
  AllocPos DD exaps_Θs M_n ρ0 ∧ AllocPos DD exaps_Θs exaps_Ms ρ0 ∧
  (∀ ρ, AllocPos DD exaps_Θs exaps_Ms ρ ↔ AllocPos DD exaps_Θs M_n ρ ∨ (pos_region ρ = R50 ∧ PathOf DD Tree (pos_path ρ))).
Proof.
  destruct (allocpos_step_start _ _ _ _ _ _ _ _ _ _ _ _ exaps_start_step)
    as (Lf & c & _ & _ & _ & _ & HM' & _ & _ & Hu & Hd).
  assert (Ha : AllocPos DD exaps_Θs M_n ρ0).
  { exists Ls0, (cTree 0 0). apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. }
  assert (HA : ObsAt DD exaps_Θs {[R50 := Unstarted]} (MkPos R50 []) OPhi).
  { exists Tree. split_and!; [reflexivity|apply paths_Tree; by left|]. left. done. }
  assert (Hun : AwfUnstarted DD exaps_Θs {[R50 := Unstarted]} M_n).
  { intros R HR (Lx & π & c' & _ & π0 & π1 & τR & τ0 & c0 & Hk & _). apply lookup_singleton_Some in HR as [<- _].
    unfold M_n in Hk. apply lookup_singleton_Some in Hk as [Hk _]. injection Hk as _ Hr. discriminate Hr. }
  split_and!.
  - apply Hu. right. split; [done|apply paths_Tree; by right].
  - intros Hn. apply (Hd _ HA Hun _ Hn). split; [done|apply paths_Tree; by right].
  - exact Ha.
  - apply Hu. by left.
  - exact Hu.
Qed.

Definition exaps_Sx : Store := [(MkAddr ρ0 0, MkP)].
Definition exaps_Mx : MEnv := {[MkLoc Ls0 ρ0 := cP 0]}.
Definition exaps_rx : Expr := ELetLoc (MkLoc Lq ρ0) (LAfter (MkLTy P ls0)) e_q.

Lemma exaps_after_step :
  BasicStep DD [] Θ_n exaps_Sx exaps_Mx CHole exaps_rx Θ_n exaps_Sx (<[MkLoc Lf0 ρ0 := cP 1]> exaps_Mx)
    (atom_rename Lq Lf0 e_q).
Proof.
  apply (D_After DD [] Θ_n exaps_Sx exaps_Mx CHole Lq ρ0 P Ls0 e_q Lf0 (cP 0) (cP 1)).
  - apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
  - apply (VWF_of (mkp ρ0 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
  - fresh_ok.
Qed.

Example exaps_after :
  TyAt DD Θ_n ρ0 Tree ∧ ¬ TyAt DD Θ_n ρ0 P ∧ VWF DD exaps_Sx ρ0 (cP 0) P (cP 1) ∧
  (∀ τp c'', TyAt DD Θ_n ρ0 τp → ¬ VWF DD exaps_Sx ρ0 (cP 0) τp c'') ∧
  (∀ ρ', AllocPos DD Θ_n (<[MkLoc Lf0 ρ0 := cP 1]> exaps_Mx) ρ' ↔ AllocPos DD Θ_n exaps_Mx ρ') ∧
  AllocPos DD Θ_n (<[MkLoc Lf0 ρ0 := cP 1]> exaps_Mx) ρ0 ∧
  ¬ AllocPos DD Θ_n (<[MkLoc Lf0 ρ0 := cP 1]> exaps_Mx) (MkPos (MkRegion 0) [MkKey Node 1]).
Proof.
  destruct (allocpos_step_after _ _ _ _ _ _ _ _ _ _ _ exaps_after_step) as (Lf & c & c' & _ & _ & Hv & _ & HM' & _ & _ & Heq).
  simpl in Hv.
  assert (Hold : ¬ AllocPos DD Θ_n exaps_Mx (MkPos (MkRegion 0) [MkKey Node 1])).
  { intros (Lx & c0 & π0 & π1 & τR & τ0 & d & Hk & Hp & _ & _ & _ & Hc). simpl in *.
    unfold exaps_Mx in Hk. apply lookup_singleton_Some in Hk as [Hk <-]. injection Hk as _ <-. simpl in Hp. subst π1.
    simpl in Hc. rewrite lookup_empty in Hc. discriminate Hc. }
  split_and!.
  - exists Tree. split; [reflexivity|constructor].
  - intros (τR & HR & Ht). simpl in HR. injection HR as <-. apply TypeAt_nil_inv in Ht. discriminate Ht.
  - apply (VWF_of (mkp ρ0 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
  - intros τp c'' (τR & HR & Ht) Hv'. simpl in HR. injection HR as <-. apply TypeAt_nil_inv in Ht as ->.
    destruct (VWF_sorts _ _ _ _ _ Hv') as [Hcur _].
    destruct (proj2 (proj_defined_iff _ _ [MkKey Node 1] Hcur) PathOf_Tree_N1) as [d Hd].
    simpl in Hd. rewrite lookup_empty in Hd. discriminate Hd.
  - exact Heq.
  - apply Heq. exists Ls0, (cP 0). apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
  - rewrite Heq. exact Hold.
Qed.

Lemma exaps_field_step :
  BasicStep DD [] Θb exts_S1 exts_M0 CHole exts_e2 Θb exts_S1 exts_M3 exts_e3'.
Proof.
  apply (D_Field DD [] Θb exts_S1 exts_M0 CHole L1 pR Lb Node 1 P Lb exts_e3 (MkAtom 900) (cTree 0 0) (cP 0) (cP 1)).
  - exact exts_res_root.
  - reflexivity.
  - apply (exts_vwf (mkp pRN 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
  - exts_fresh.
Qed.

Example exaps_field : AllocPosMoves (DD := DD) Θb exts_M0 exts_e2 Θb exts_M3 ∧
  ∀ ρ, AllocPos DD Θb exts_M3 ρ ↔ AllocPos DD Θb exts_M0 ρ.
Proof.
  pose proof (lem_allocpos_step _ _ _ _ _ _ _ _ _ exaps_field_step) as Hm. split; [done|].
  destruct Hm as (_ & Hl & _). destruct (Hl _ _ _ eq_refl ltac:(discriminate)) as [_ H]. exact H.
Qed.
