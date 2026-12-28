(** * Region substitution: examples

    **Valid derivations** (each a checked typing tree, renamed by
    [subst_reg_tree] and checked valid through [lem_subst_reg]):
    - [ex_root_region]: a concrete-location leaf at [Θ_g = {R_b ↦ Tree,
      R₂ ↦ P}], renamed at [R₂ ↦ R₉], a region of the root's [Θ]: the root
      is read at [Θ_g[R₉ ↦ P]], and the old entry at [R₂] is kept.
    - [ex_local_region]: [Examples.TypingMore.tlr], [letregion R₅ in
      letloc L₅^{R₅} = start R₅ …], renamed at [R₅ ↦ R₉], a region absent
      at the root and bound by the [letregion]. The root's [Θ] is
      unchanged, the renamed binder is [R₉], the body is read at
      [Θ_g[R₉ ↦ P]], and the [start] annotation is renamed. Copying
      [Θ]'s entry at [R₅] into the body's own environment would give
      [Θ_g[R₅ ↦ P][R₉ ↦ P]], not the body's environment
      ([ex_naive_theta_wrong]).
    - [ex_local_erasure]: the same derivation's traces. The body writes
      [R₅.ε], the [letregion] erases it, and the renamed derivation writes
      nothing at [R₉.ε] either; [W] and [MustAgree] are the images.
    - [ex_shared_call]: [Examples.RenameAtom.tsr], a call at a scheme
      with two argument locations in one region, renamed at the call
      site's region [R₂ ↦ R₉]. T-App's datum (the declaration) is
      unchanged, and so is the declaration list.
    - [ex_case_traces]: [Examples.TraceCase.tasym], a case whose clauses
      write differently, renamed at [R_b ↦ R₉]: [W ∋ R₉.ε], [W_all ∌ R₉.ε],
      [MustAgree ∋ R₉.ε].

    **Raw transformation examples** (no derivation claimed):
    - [ex_nested_theta]: two nested [letregion] nodes, binding [R₆] then
      [R₅], renamed at [R₅ ↦ R₉]. Each node's target environment is its
      parent's extended at its renamed binder: [Θ'], [Θ'[R₆ ↦ τ₆]],
      [Θ'[R₆ ↦ τ₆][R₉ ↦ τ₅]].
    - [ex_region_collision]: an allocation environment with keys [R₂] and [R₉],
      renamed at [R₂ ↦ R₉]: the keys collide and the image has no entry at
      [R₉]. A [Θ] with an entry at [R₉] has it overwritten by
      [theta_ext], which is why the source requires [R_f ∉ dom Θ].
    - [ex_lexical_textual]: at [letregion R₅ in (… R₅ …)], the lexical
      renaming of D-LetRegion leaves the binder and its body, and the
      whole-derivation replacement renames both. Without such a binder
      they agree ([ex_lexical_agree]).
    - [ex_off_path]: a family with an entry off its region's paths. The
      raw occurrence ([AEnvOcc]) counts it, the source reading does not,
      and the environment is not [AShape]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Results.AllocDomain Flow Traces Results.Traces Coherent
  Results.Coherent Prepare KeyImage Results.KeyImage RegionMap Results.RegionMap Results.RegionEquiv
  Results.SubstReg Results.TraceRegion Results.SourceOcc Results.OutputAtoms
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.TraceCase
  Examples.RenameAtom.

Notation R9 := (MkRegion 9).
Notation R6 := (MkRegion 6).

(** ** Freshness of a concrete derivation, node by node *)

Ltac occ_contra H :=
  match type of H with
  | AEnvOcc _ _ => rewrite AEnvOcc_region in H; revert H; by_decide
  | _ ∈ tenv_names _ =>
      apply elem_of_tenv_names in H as (?x & ?t & ?Hx & ?Hn); unfold bind_vars in Hx; simpl in Hx; map_cases Hx;
      destruct Hn as [?Hn|?Hn]; [discriminate|revert Hn; by_decide]
  | _ ∈ locset_names _ =>
      apply elem_of_locset_names in H as (?l & ?Hl & ?Hn); unfold bind_locs in Hl; simpl in Hl; set_unfold in Hl;
      repeat match type of Hl with _ ∨ _ => destruct Hl as [Hl|Hl] end; try contradiction; subst; revert Hn; by_decide
  | _ ∈ cenv_names _ => apply elem_of_cenv_names in H as (?l & ?le & ?Hl & ?Hn); map_cases Hl; revert Hn; by_decide
  | False => done
  | _ => revert H; by_decide
  end.

Ltac lab_fresh :=
  unfold LabNOcc, JNOcc, RuleNOcc, StaticOcc, OutOcc;
  cbn [lconcl lrule ej_e ej_ty ej_in ej_t ej_out tc_G tc_S tc_C ac_A ac_N ac_U pj_pat pj_ty pj_in pj_scrut pj_t pj_out];
  let H := fresh "Hocc" in intros H; repeat match type of H with _ ∨ _ => destruct H as [H|H] end; occ_contra H.

Ltac tree_fresh :=
  repeat match goal with
  | |- DerivFresh _ _ =>
      apply DerivFresh_node; split; [split; [lab_fresh|intros ? [= <-]; reflexivity]|]
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => constructor
  end.

Ltac cc := match goal with
  | |- ClauseComplete _ =>
      apply ClauseComplete_node; split;
        [let n := fresh "n" in let Hn := fresh "Hn" in intros n Hn; simpl in Hn;
           first [discriminate Hn|injection Hn as <-; lia]|cc]
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => constructor; [cc|cc]
  end.

(** ** A region of the root's environment (valid) *)

Definition tcl0 : rtree TLabel := leaf RConcLoc (MkEJ Θg Gc Ωc (EVal (VLoc lw)) tw Ωc).

Lemma fresh_tcl0 : DerivFresh (NRegion R9) tcl0.
Proof. unfold tcl0, leaf, Gc, Γc, Σc, Ωc. tree_fresh. Qed.

Example ex_root_region :
  TValid DD [] (subst_reg_tree R2 R9 tcl0) ∧
  judg_theta (tconcl (subst_reg_tree R2 R9 tcl0)) = <[R9 := P]> Θg ∧
  theta_ext R2 R9 Θg !! R2 = Some P ∧ theta_ext R2 R9 Θg !! R9 = Some P ∧
  tconcl (subst_reg_tree R2 R9 tcl0) =
    JExp (MkEJ (theta_ext R2 R9 Θg) (rg_tyctx (rrepl R2 R9) Gc) (rg_alctx (rrepl R2 R9) Ωc)
            (EVal (VLoc (MkLoc Lw (MkPos R9 [])))) (MkLTy P (MkLoc Lw (MkPos R9 []))) (rg_alctx (rrepl R2 R9) Ωc)).
Proof.
  destruct (lem_subst_reg DD [] R2 R9 tcl0 _ _ _ _ _ _ ex_concrete_loc eq_refl fresh_tcl0 ltac:(by_decide)
    ltac:(reflexivity)) as [Hv Hc].
  split_and!; [done| |reflexivity|reflexivity|]; rewrite Hc; reflexivity.
Qed.

(** ** Lexical and whole-derivation replacement (raw) *)

Definition e_shadow : Expr := ELetRegion R5 P (EVal (VLoc l5)).

Example ex_lexical_textual :
  region_rename R5 R9 e_shadow = e_shadow ∧
  rg_expr (rrepl R5 R9) e_shadow = ELetRegion R9 P (EVal (VLoc (MkLoc L5 (MkPos R9 [])))).
Proof. split; reflexivity. Qed.

Example ex_lexical_agree :
  NRegion R5 ∉ expr_binders (estart) ∧
  region_rename R5 R9 (estart) = rg_expr (rrepl R5 R9) (estart) ∧
  rg_expr (rrepl R5 R9) (estart) =
    ELetLoc (MkLoc L5 (MkPos R9 [])) (LStart R9 P)
      (ELet vq (MkLTy P (MkLoc L5 (MkPos R9 []))) (EData MkP (MkLoc L5 (MkPos R9 [])) []) (EVal (VVar vw))).
Proof.
  assert (Hb : NRegion R5 ∉ expr_binders (estart)) by by_decide.
  split_and!; [done|by apply region_rename_textual|reflexivity].
Qed.

(** ** Collisions outside the freshness domain (raw) *)

Definition A_col : AEnv := {[R2 := Unstarted; R9 := Unstarted]}.
Definition Θ_col : Theta := {[R2 := P; R9 := Tree]}.

Example ex_region_collision :
  kcollides (rrepl R2 R9) A_col R2 = true ∧ kcollides (rrepl R2 R9) A_col R9 = true ∧
  rg_aenv (rrepl R2 R9) A_col !! R9 = None ∧
  Θ_col !! R9 = Some Tree ∧ theta_ext R2 R9 Θ_col !! R9 = Some P.
Proof.
  assert (H2 : kcollides (rrepl R2 R9) A_col R2 = true).
  { apply kcollides_spec. exists R9, Unstarted. split_and!; [reflexivity|intros [=]|reflexivity]. }
  assert (H9 : kcollides (rrepl R2 R9) A_col R9 = true).
  { apply kcollides_spec. exists R2, Unstarted. split_and!; [reflexivity|intros [=]|reflexivity]. }
  split_and!; [done|done| |reflexivity|reflexivity].
  apply lookup_kimg_None. intros k v Hk Hc. unfold A_col in Hk.
  apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [congruence|].
  apply lookup_singleton_Some in Hk as [<- _]. congruence.
Qed.

(** ** Nested local regions: each node's target environment (raw) *)

Definition jlr (Θ : Theta) (e : Expr) : EJ := MkEJ Θ (MkTyCtx ∅ ∅ ∅) Ωc e tw Ωc.
Definition e_in : Expr := ELetRegion R5 P (EVal (VVar vw)).
Definition e_out : Expr := ELetRegion R6 Tree e_in.
Definition tnest : rtree TLabel :=
  RNode (MkTLabel (RLetRegion ∅ ∅) (JExp (jlr Θg e_out)))
    [RNode (MkTLabel (RLetRegion ∅ ∅) (JExp (jlr (<[R6 := Tree]> Θg) e_in)))
       [leaf RVar (jlr (<[R5 := P]> (<[R6 := Tree]> Θg)) (EVal (VVar vw)))]].

Example ex_nested_theta :
  (∃ lab, label_at (rg_tree (rrepl R5 R9) Θg tnest) [0] = Some lab ∧ judg_theta (lconcl lab) = <[R6 := Tree]> Θg) ∧
  (∃ lab, label_at (rg_tree (rrepl R5 R9) Θg tnest) [0; 0] = Some lab ∧
          judg_theta (lconcl lab) = <[R9 := P]> (<[R6 := Tree]> Θg)) ∧
  theta_ext R5 R9 (<[R5 := P]> (<[R6 := Tree]> Θg)) !! R5 = Some P ∧
  (<[R9 := P]> (<[R6 := Tree]> Θg) : Theta) !! R5 = None.
Proof. split_and!; try (eexists; split; reflexivity); reflexivity. Qed.

(** ** A local region (valid): binder, body environment, [start] *)

Notation F5 := (fam_const DD P L5).

Lemma valid_tlr0 : TValid DD [] (tlr F5).
Proof. by apply valid_tlr. Qed.

Lemma fresh_tlr : DerivFresh (NRegion R9) (tlr F5).
Proof.
  unfold tlr, tst, tlet5, tmkp, tw2, leaf, elr, estart, elet, Θd', Γd, Σd, C5, U5, Ωc, Θg. tree_fresh.
Qed.

Lemma cc_tlr : ClauseComplete (tlr F5).
Proof. cc. Qed.

Example ex_local_region :
  TValid DD [] (subst_reg_tree R5 R9 (tlr F5)) ∧
  judg_theta (tconcl (subst_reg_tree R5 R9 (tlr F5))) = Θg ∧
  (∃ lab, label_at (subst_reg_tree R5 R9 (tlr F5)) [0] = Some lab ∧ judg_theta (lconcl lab) = <[R9 := P]> Θg) ∧
  rg_expr (rrepl R5 R9) elr =
    ELetRegion R9 P (ELetLoc (MkLoc L5 (MkPos R9 [])) (LStart R9 P) (rg_expr (rrepl R5 R9) elet)).
Proof.
  destruct (lem_subst_reg DD [] R5 R9 (tlr F5) _ _ _ _ _ _ valid_tlr0 eq_refl fresh_tlr ltac:(by_decide)
    ltac:(reflexivity)) as [Hv Hc].
  split_and!; [done|by rewrite Hc| |reflexivity]. eexists. split; reflexivity.
Qed.

(** Copying [Θ]'s entry at [R₅] into the body's own environment is not
    the body's environment: they differ at [R₅]. *)
Example ex_naive_theta_wrong :
  theta_ext R5 R9 (<[R5 := P]> Θg) ≠ <[R9 := P]> (theta_ext R5 R9 Θg).
Proof.
  intros H. assert (H1 : theta_ext R5 R9 (<[R5 := P]> Θg) !! R5 = Some P) by reflexivity.
  assert (H2 : (<[R9 := P]> (theta_ext R5 R9 Θg) : Theta) !! R5 = None) by reflexivity. congruence.
Qed.

(** ** Erasure under the renamed binder (valid) *)

Lemma writes_erase R q tr : writes q (erase R tr) → pos_region q ≠ R.
Proof.
  induction tr as [|b tr IH]; [by intros []%elem_of_nil|]. unfold writes. rewrite erase_cons_rg.
  destruct b as [q0|w]; simpl.
  - destruct (decide (pos_region q0 = R)); [done|]. rewrite kproj_cons. simpl. destruct (decide (q0 = q)); simpl.
    + intros [[=]|Hin]%elem_of_cons. by apply IH.
    + apply IH.
  - rewrite kproj_cons. simpl. destruct (w q && bool_decide (pos_region q ≠ R)) eqn:E; simpl.
    + intros _. apply andb_true_iff in E as [_ E]. by apply bool_decide_eq_true in E.
    + apply IH.
Qed.

Lemma W_letregion lab ks R0 q :
  rule_name (lrule lab) = NLetRegionR → letregion_of lab = Some R0 → W DD (RNode lab ks) q → pos_region q ≠ R0.
Proof.
  intros Hn HR (tr & Ht & Hw). inversion Ht as [lab' ks' Hl|lab' k tr' Hp|lab' k tr' Hp|lab' k tr' R1 Hp HR1 Hk
    |lab' k0 k1 tr0 tr1 Hp|lab' ks' i k tr' Hp]; subst; try (rewrite Hn in *; unfold leaf_rule, prefix_rule in *;
    repeat match goal with H : _ ∨ _ |- _ => destruct H end; discriminate).
  rewrite HR in HR1. injection HR1 as <-. by apply (writes_erase R0 q tr').
Qed.

Lemma W_tst : W DD (tst F5) (MkPos R5 []).
Proof.
  eexists. split.
  - apply IT_prefix; [by left|]. apply IT_let; [done| |].
    + apply IT_leaf. by right; right; right.
    + apply IT_leaf. by left.
  - unfold writes. by_decide.
Qed.

Example ex_local_erasure :
  W DD (tst F5) (MkPos R5 []) ∧ ¬ W DD (tlr F5) (MkPos R5 []) ∧
  ¬ W DD (subst_reg_tree R5 R9 (tlr F5)) (MkPos R9 []) ∧
  (∀ q', W DD (subst_reg_tree R5 R9 (tlr F5)) q' ↔ ∃ q, q' = rg_pos (rrepl R5 R9) q ∧ W DD (tlr F5) q) ∧
  (∀ q', MustAgree DD (subst_reg_tree R5 R9 (tlr F5)) q' ↔
          ∃ q, q' = rg_pos (rrepl R5 R9) q ∧ MustAgree DD (tlr F5) q).
Proof.
  destruct (lem_mustagree_rename_region DD [] R5 R9 (tlr F5) _ _ _ _ _ _ valid_tlr0 cc_tlr eq_refl fresh_tlr
    ltac:(by_decide) ltac:(reflexivity)) as (_ & _ & HW & _ & _ & HM).
  split_and!; [apply W_tst| | |done|done].
  - intros H. unfold tlr in H. eapply W_letregion in H; [exact (H eq_refl)|reflexivity|reflexivity].
  - intros H. unfold subst_reg_tree, tlr in H. cbn [rg_tree] in H.
    eapply W_letregion in H; [exact (H eq_refl)|reflexivity|reflexivity].
Qed.

(** ** A call at a scheme sharing a region (valid) *)

Lemma fresh_tsr : DerivFresh (NRegion R9) tsr.
Proof. unfold tsr, jsr, jw, leaf, Γg, Σg, C0, Ωg, N0. tree_fresh. Qed.

Lemma cc_tsr : ClauseComplete tsr.
Proof. cc. Qed.

Example ex_shared_call :
  TValid DD FDsr (subst_reg_tree R2 R9 tsr) ∧
  label_at (subst_reg_tree R2 R9 tsr) [] =
    Some (MkTLabel (RApp ts_sr [MkVar 12; MkVar 13] body_g) (JExp (rg_ej (rrepl R2 R9) (theta_ext R2 R9 Θg) jsr))) ∧
  ej_e (rg_ej (rrepl R2 R9) (theta_ext R2 R9 Θg) jsr) =
    EApp vg [MkLoc Lw (MkPos R9 []); MkLoc Lw (MkPos R9 []); lr Lb] [VVar vw; VVar vw] ∧
  theta_ext R2 R9 Θg !! R2 = Some P ∧ theta_ext R2 R9 Θg !! R9 = Some P.
Proof.
  destruct (lem_subst_reg DD FDsr R2 R9 tsr _ _ _ _ _ _ valid_tsr eq_refl fresh_tsr ltac:(by_decide)
    ltac:(reflexivity)) as [Hv _].
  split_and!; [done|reflexivity|reflexivity|reflexivity|reflexivity].
Qed.

(** ** A case with clauses writing differently (valid) *)

Lemma fresh_tasym_reg : DerivFresh (NRegion R9) tasym.
Proof.
  unfold tasym, mkcase, cleaf, cnode, tscrf, bleaf, bleaf_in, bcall, leaf, Gk, Gs, Ωi, Ωm, Γc, Σc, C0, N0, bsN,
    main_f, tT, sc. tree_fresh.
Qed.

Example ex_case_traces :
  W DD (subst_reg_tree Rb R9 tasym) (MkPos R9 []) ∧ ¬ W_all DD (subst_reg_tree Rb R9 tasym) (MkPos R9 []) ∧
  MustAgree DD (subst_reg_tree Rb R9 tasym) (MkPos R9 []) ∧
  ¬ W DD (subst_reg_tree Rb R9 tasym) pR ∧ ¬ MustAgree DD (subst_reg_tree Rb R9 tasym) pR ∧
  Asym DD (rkids tasym) pR.
Proof.
  destruct ex_asym_W as (Hv & Hcc & HW & HWa & HA & HM & _).
  destruct (lem_mustagree_rename_region DD FDf Rb R9 tasym _ _ _ _ _ _ Hv Hcc eq_refl fresh_tasym_reg ltac:(by_decide)
    ltac:(reflexivity)) as (_ & _ & EW & _ & _ & EM).
  split_and!.
  - apply EW. exists pR. split; [reflexivity|done].
  - intros H. apply HWa.
    apply (W_all_subst_reg_pointwise DD FDf Rb R9 tasym Hv fresh_tasym_reg ltac:(reflexivity) (MkPos R9 [])) in H.
    exact H.
  - apply EM. exists pR. split; [reflexivity|done].
  - intros H. apply EW in H as (q & Hq & _). apply (image_not_R Rb R9 q); [discriminate|]. by rewrite <-Hq.
  - intros H. apply EM in H as (q & Hq & _). apply (image_not_R Rb R9 q); [discriminate|]. by rewrite <-Hq.
  - done.
Qed.

(** ** An entry off the region's paths (predicate) *)

Definition F_off : Family := λ π, if decide (π = [MkKey Node 5]) then Some L60 else fam_const DD Tree Lb π.
Definition A_off : AEnv := {[Rb := Started F_off]}.

Example ex_off_path :
  AEnvOcc A_off (NAtom L60) ∧ ¬ SrcAEnvOcc DD Θb A_off (NAtom L60) ∧ ¬ AShape DD Θb A_off.
Proof.
  split_and!.
  - exists Rb, (Started F_off). split; [reflexivity|]. right. exists [MkKey Node 5], L60. split; [reflexivity|done].
  - intros (R & s & HR & [[=]|Hs]). unfold A_off in HR. apply lookup_singleton_Some in HR as [<- <-].
    destruct Hs as (π & L & Hπ & HF & [= <-]). apply PathsReg_Tree in Hπ as [-> | ->]; unfold F_off in HF;
      simpl in HF; [unfold fam_const in HF|]; revert HF; by_decide.
  - intros Hs. destruct (Hs Rb F_off eq_refl) as (τR & [= <-] & Hp).
    assert (Hn : ¬ PathOf DD Tree [MkKey Node 5]) by (rewrite paths_Tree; intros [[=]|[=]]).
    apply Hn, (Hp _ L60). reflexivity.
Qed.
