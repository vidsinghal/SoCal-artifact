(** * lem:subst-val and lem:rename-var on typing trees

    [lem_subst_val] and [lem_rename_var] ([Results.SubstVal]) conclude
    [Typing] of the substituted judgment, by induction on the inductive
    judgment ([typed_ts]). A [Typing] proof is a proposition: reifying it
    ([tree_of_Typing] and its kind) returns some valid tree, with no stated
    relation to the tree the substitution was applied to, so it carries no
    clause-completeness of its own. lem:clause-complete-stable is about the
    derivation the proof builds from the given one. This file builds it.

    [tst x v y_f act yb Γ' t] is [typed_ts] run on a typing tree, node by
    node ([tslab], [tschild]):
    - every node's subject becomes [ts x v y_f act yb eₙ] (its clause:
      [ts_pat]), and its variable environment the target [Γₙ'];
    - [act] and [yb] and [Γₙ'] change exactly at the binders, as [ts]
      does: a [let] body reads [act ∧ z ≠ x], [yb ∨ z ∈ v],
      [Γₙ'[tb z ↦ τ̂₁]]; a clause body the same over its binders, at
      [Γₙ'] bound at the renamed binders;
    - the T-Var leaf at the substituted [x] becomes the value's own leaf:
      T-Var at [v = y], T-Concrete-Loc at [v = l^ρ]; every other rule tag
      is kept;
    - nothing else changes: [Θ], [Σ], [C], the inputs, the located type
      and the outputs of every node are the original's.

    [TValid_tst]: the transformed tree is valid under [typed_ts]'s own
    invariant [TsInv] at the root. [ClauseComplete_tst]: it is
    clause-complete exactly when the original is (every T-Case node keeps
    its clause vector; the only replaced node is a leaf).

    Source statements on trees, exactly the hypotheses of the [Typing]
    forms:
    - [lem_subst_val_tree]: the tree [tst x v (tsub_fresh x v e) true false Γ t]
      derives [Γ ⊢ tsubst x v e] at the same [Θ], contexts, located type
      and outputs; it is clause-complete when [t] is.
    - [lem_rename_var_tree]: at [v = x'], [x'] fresh for [e], the same
      tree derives [Γ[x' ↦ τ̂₁] ⊢ var_rename x x' e]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs Results.Envs Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Rename Results.Rename Subst CASubst Results.CASubst
  ValSubst Results.ValSubst Results.SubstVal Results.AllocDomain Results.FreshenVar Traversal.

(** ** The transform *)

Section tst.
  Context (x : Var) (v : Val) (yf : Var).

  Definition tsrule (act : bool) (lab : TLabel) : TRule :=
    match lrule lab, lconcl lab with
    | RVar, JExp (MkEJ _ _ _ (EVal (VVar z)) _ _) =>
        if act && bool_decide (z = x) then match v with VVar _ => RVar | VLoc _ => RConcLoc end else RVar
    | r, _ => r
    end.

  Definition tsjudg (act yb : bool) (Γ' : TEnv) (J : Judg) : Judg :=
    match J with
    | JExp (MkEJ Θ G Ω e t Ω') => JExp (MkEJ Θ (MkTyCtx Γ' (tc_S G) (tc_C G)) Ω (ts x v yf act yb e) t Ω')
    | JPat (MkPJ Θ s G Ω p t Ω') => JPat (MkPJ Θ s (MkTyCtx Γ' (tc_S G) (tc_C G)) Ω (ts_pat x v yf act yb p) t Ω')
    | _ => J
    end.

  Definition tslab (act yb : bool) (Γ' : TEnv) (lab : TLabel) : TLabel :=
    MkTLabel (tsrule act lab) (tsjudg act yb Γ' (lconcl lab)).

  Definition rnb (bs : list (Var * LTy)) : list (Var * LTy) := (λ b : Var * LTy, (tb v yf b.1, b.2)) <$> bs.

  (** The child's state. *)
  Definition tschild (act yb : bool) (Γ' : TEnv) (lab : TLabel) (i : nat) : bool * bool * TEnv :=
    match lconcl lab with
    | JExp (MkEJ _ _ _ (ELet z t1 _ _) _ _) =>
        if decide (i = 1) then (act && bool_decide (z ≠ x), yb || is_y v z, <[tb v yf z := t1]> Γ') else (act, yb, Γ')
    | JPat (MkPJ _ _ _ _ (PClause _ bs _) _ _) =>
        (act && bool_decide (x ∉ bs.*1), yb || existsb (is_y v) bs.*1, bind_vars Γ' (rnb bs))
    | _ => (act, yb, Γ')
    end.

  Fixpoint tst (act yb : bool) (Γ' : TEnv) (t : rtree TLabel) : rtree TLabel :=
    match t with
    | RNode lab ks => RNode (tslab act yb Γ' lab)
        (gomap (λ i k, tst (tschild act yb Γ' lab i).1.1 (tschild act yb Γ' lab i).1.2 (tschild act yb Γ' lab i).2 k)
          0 ks)
    end.

  Lemma tst_node act yb Γ' lab ks :
    tst act yb Γ' (RNode lab ks) = RNode (tslab act yb Γ' lab)
      (imap (λ i k, tst (tschild act yb Γ' lab i).1.1 (tschild act yb Γ' lab i).1.2 (tschild act yb Γ' lab i).2 k) ks).
  Proof. simpl. by rewrite gomap_imap. Qed.

  Lemma tconcl_tst act yb Γ' t : tconcl (tst act yb Γ' t) = tsjudg act yb Γ' (tconcl t).
  Proof. by destruct t. Qed.

  (** A T-Var leaf keeps its tag but at the substituted [x] sent to a location. *)
  Lemma tsrule_var act yb lab Θ G Ω z t Ω' :
    lrule lab = RVar → lconcl lab = JExp (MkEJ Θ G Ω (EVal (VVar z)) t Ω') →
    tsrule act lab = match tval x v yf act yb (VVar z) with VVar _ => RVar | VLoc _ => RConcLoc end.
  Proof.
    intros H1 H2. unfold tsrule, tval. rewrite H1, H2. destruct (act && bool_decide (z = x)); [by destruct v|].
    by destruct (yb && is_y v z).
  Qed.

  Lemma tsrule_other act lab : lrule lab ≠ RVar → tsrule act lab = lrule lab.
  Proof. intros H. unfold tsrule. destruct (lrule lab); done. Qed.

  (** ** Structure *)

  Lemma subtree_at_tst t act yb Γ' p :
    (subtree_at t p = None ↔ subtree_at (tst act yb Γ' t) p = None) ∧
    ∀ u, subtree_at t p = Some u → ∃ a b g, subtree_at (tst act yb Γ' t) p = Some (tst a b g u).
  Proof.
    revert t act yb Γ'. induction p as [|i p IH]; intros [lab ks] act yb Γ'.
    - split; [done|]. intros u [= <-]. by exists act, yb, Γ'.
    - rewrite tst_node. simpl. rewrite list_lookup_imap. destruct (ks !! i) as [k|]; simpl; [apply IH|].
      split; [done|]. by intros u.
  Qed.

  Lemma label_at_tst t act yb Γ' p lab :
    label_at t p = Some lab → ∃ a b g, label_at (tst act yb Γ' t) p = Some (tslab a b g lab).
  Proof.
    unfold label_at. intros Hl. destruct (subtree_at t p) as [[lab' ks]|] eqn:E; simpl in Hl; [|done].
    injection Hl as <-. destruct (proj2 (subtree_at_tst t act yb Γ' p) _ E) as (a & b & g & ->). exists a, b, g.
    by rewrite tst_node.
  Qed.

  Lemma label_at_tst_inv t act yb Γ' p lab' :
    label_at (tst act yb Γ' t) p = Some lab' → ∃ a b g lab, label_at t p = Some lab ∧ lab' = tslab a b g lab.
  Proof.
    unfold label_at. intros Hl. destruct (subtree_at t p) as [u|] eqn:E.
    - destruct (proj2 (subtree_at_tst t act yb Γ' p) _ E) as (a & b & g & Hs). rewrite Hs in Hl. destruct u as [lab ks].
      rewrite tst_node in Hl. simpl in Hl. injection Hl as <-. exists a, b, g, lab. by split.
    - apply (subtree_at_tst t act yb Γ' p) in E. by rewrite E in Hl.
  Qed.

  Lemma IsNode_tst t act yb Γ' p : IsNode (tst act yb Γ' t) p ↔ IsNode t p.
  Proof.
    unfold IsNode. destruct (subtree_at t p) as [u|] eqn:E.
    - destruct (proj2 (subtree_at_tst t act yb Γ' p) _ E) as (a & b & g & ->). split; by eexists.
    - apply (subtree_at_tst t act yb Γ' p) in E. rewrite E. split; by intros [].
  Qed.

  Lemma case_clauses_tslab act yb Γ' lab : case_clauses (tslab act yb Γ' lab) = case_clauses lab.
  Proof.
    destruct lab as [r J]. unfold case_clauses, tslab, tsrule. simpl.
    destruct r; simpl; try (destruct J as [[Θ G Ω e t Ω']|[]| |]; simpl; try done; destruct e; simpl; done).
    - destruct J as [[Θ G Ω e t Ω']|[]| |]; simpl; try done. destruct e as [[z|l]| | | | | |]; simpl; try done.
      destruct (act && bool_decide (z = x)); [by destruct v|done].
    - destruct J as [[Θ G Ω e t Ω']|[]| |]; simpl; try done. destruct e; simpl; try done. by rewrite length_map.
  Qed.

  Theorem ClauseComplete_tst t act yb Γ' : ClauseComplete (tst act yb Γ' t) ↔ ClauseComplete t.
  Proof.
    split.
    - intros Hcc p lab n Hl Hn. destruct (label_at_tst t act yb Γ' p lab Hl) as (a & b & g & Hl').
      apply (Hcc p _ n Hl'). by rewrite case_clauses_tslab.
    - intros Hcc p lab' n Hl Hn. destruct (label_at_tst_inv t act yb Γ' p lab' Hl) as (a & b & g & lab & Hl0 & ->).
      rewrite case_clauses_tslab in Hn. by apply (Hcc p lab).
  Qed.

  (** Every node keeps its [Θ]. *)
  Lemma judg_theta_tsjudg act yb Γ' J : judg_theta (tsjudg act yb Γ' J) = judg_theta J.
  Proof. by destruct J as [[]|[]| |]. Qed.
End tst.

(** ** Validity *)

Section valid.
  Context (DD : Decls) (FD : list FunDecl) (x : Var) (v : Val) (yf : Var) (t1 : LTy).
  Context (Hyf_x : yf ≠ x) (Hyf_v : is_y v yf = false).

  (** [typed_ts]'s invariant, at a judgment. *)
  Definition TI (act yb : bool) (Γ' : TEnv) (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ _ (MkTyCtx Γ Σ _) _ e _ _) => TsInv x v yf t1 act yb (expr_names e) Γ Γ' Σ
    | JPat (MkPJ _ _ (MkTyCtx Γ Σ _) _ p _ _) => TsInv x v yf t1 act yb (pat_names p) Γ Γ' Σ
    | _ => False
    end.

  Lemma ExpPrem_ts Θ Γ Σ C PA PN PU e t PO c act yb Γ' :
    ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c →
    ExpPrem Θ (eq (MkTyCtx Γ' Σ C)) PA PN PU (ts x v yf act yb e) t PO (tsjudg x v yf act yb Γ' c).
  Proof.
    destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
    intros (-> & <- & HA & HN & HU & -> & -> & HO). simpl. by split_and!.
  Qed.

  Lemma PatPrem_ts Θ s Γ Σ C PA PN PU p t PO c act yb Γ' :
    PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c →
    PatPrem Θ s (eq (MkTyCtx Γ' Σ C)) PA PN PU (ts_pat x v yf act yb p) t PO (tsjudg x v yf act yb Γ' c).
  Proof.
    destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
    intros (-> & -> & <- & HA & HN & HU & -> & -> & HO). simpl. by split_and!.
  Qed.

  Lemma TI_ExpPrem Θ Γ Σ C PA PN PU e t PO c act yb Γ' :
    ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c → TsInv x v yf t1 act yb (expr_names e) Γ Γ' Σ → TI act yb Γ' c.
  Proof.
    destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
    intros (-> & <- & _ & _ & _ & -> & -> & _) H. exact H.
  Qed.

  Lemma TI_PatPrem Θ s Γ Σ C PA PN PU p t PO c act yb Γ' :
    PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c → TsInv x v yf t1 act yb (pat_names p) Γ Γ' Σ → TI act yb Γ' c.
  Proof.
    destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
    intros (-> & -> & <- & _ & _ & _ & -> & -> & _) H. exact H.
  Qed.

  (** The invariant at a [let] body ([typed_ts]'s T-Let case). *)
  Lemma TsInv_let act yb z t0 e1 e2 Γ Γn' Σ :
    TsInv x v yf t1 act yb (expr_names (ELet z t0 e1 e2)) Γ Γn' Σ →
    TsInv x v yf t1 (act && bool_decide (z ≠ x)) (yb || is_y v z) (expr_names e2) (<[z := t0]> Γ)
      (<[tb v yf z := t0]> Γn') (Σ ∪ {[lty_loc t0]}).
  Proof.
    intros HI. destruct HI as (HA & HB & HC & HD & HE). unfold TsInv. conjs.
    - intros w s Hw Hs Hn. destruct (decide (w = z)) as [->|Hne].
      + rewrite lookup_insert in Hs. injection Hs as <-. unfold idx, tb.
        destruct (is_y v z) eqn:Ey; rewrite ?orb_true_r, ?andb_true_r, ?orb_false_r; simpl;
          rewrite ?Ey, ?andb_true_r, ?andb_false_r; [apply lookup_insert|].
        destruct yb; simpl; apply lookup_insert.
      + rewrite lookup_insert_ne in Hs by done.
        assert (Hidx : idx v yf (yb || is_y v z) w = idx v yf yb w).
        { unfold idx. destruct (is_y v w) eqn:Ew; rewrite ?andb_false_r, ?andb_true_r; [|done].
          destruct yb; [done|]. simpl. destruct (is_y v z) eqn:Ez; [|done]. exfalso. apply Hne.
          unfold is_y in Ew, Ez. destruct v; [|done]. apply bool_decide_eq_true in Ew, Ez. congruence. }
        rewrite Hidx. rewrite lookup_insert_ne.
        * apply HA; [simpl; set_solver|done|]. intros [-> ->]. apply Hn. split; [|done].
          simpl. rewrite bool_decide_eq_true_2; [done|congruence].
        * unfold idx, tb. intros Heq. destruct (yb && is_y v w) eqn:E1, (is_y v z) eqn:E2.
          -- apply Hne. unfold is_y in E1, E2. destruct v; [|done]. apply andb_true_iff in E1 as [_ E1].
             apply bool_decide_eq_true in E1, E2. congruence.
          -- apply HE. first [rewrite Heq|rewrite <-Heq]; simpl; set_solver.
          -- apply HE. first [rewrite <-Heq|rewrite Heq]; simpl; set_solver.
          -- by apply Hne.
    - intros w s Hw. destruct (decide (w = tb v yf z)) as [->|Hne].
      + rewrite lookup_insert in Hw. injection Hw as <-. set_solver.
      + rewrite lookup_insert_ne in Hw by done. apply elem_of_union_l. by apply (HB w).
    - intros Hact. apply andb_true_iff in Hact as [Ha Hz]. apply bool_decide_eq_true in Hz.
      rewrite lookup_insert_ne by done. by apply HC.
    - intros Hact. apply andb_true_iff in Hact as [Ha Hz]. specialize (HD Ha). pose proof (tb_not_y v yf Hyf_v z) as Hn.
      unfold ValAt in *. destruct v as [y|l]; [|done]. rewrite lookup_insert_ne; [done|]. done.
    - intros Hin. apply HE. simpl. set_solver.
  Qed.

  Lemma rnb_binders bs : (rnb v yf bs).*1 = tb v yf <$> bs.*1.
  Proof. unfold rnb. rewrite <-!list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma bind_locs_rnb Σ bs : bind_locs Σ (rnb v yf bs) = bind_locs Σ bs.
  Proof. unfold bind_locs, rnb. by rewrite <-list_fmap_compose. Qed.

  Lemma rnb_not_yf act yb K bs e Γ Γn' Σ :
    TsInv x v yf t1 act yb (pat_names (PClause K bs e)) Γ Γn' Σ → ∀ b, b ∈ bs.*1 → b ≠ yf.
  Proof.
    intros (_ & _ & _ & _ & HE) b Hb0 ->. apply HE. simpl. apply elem_of_app. left. apply elem_of_list_join.
    apply elem_of_list_fmap in Hb0 as ([b' t'] & -> & Hb1). exists (NVar b' :: lty_names t'). split; [by left|].
    apply elem_of_list_fmap. by exists (b', t').
  Qed.

  (** The invariant at a clause body ([typed_ts]'s T-Pattern case). *)
  Lemma TsInv_pat act yb K bs e Γ Γn' Σ :
    TsInv x v yf t1 act yb (pat_names (PClause K bs e)) Γ Γn' Σ →
    TsInv x v yf t1 (act && bool_decide (x ∉ bs.*1)) (yb || existsb (is_y v) bs.*1) (expr_names e) (bind_vars Γ bs)
      (bind_vars Γn' (rnb v yf bs)) (bind_locs Σ bs).
  Proof.
    intros HI. pose proof (rnb_not_yf act yb K bs e Γ Γn' Σ HI) as Hyb. destruct HI as (HA & HB & HC & HD & HE).
    unfold TsInv, rnb. conjs.
    - intros w s0 Hw Hs Hn. destruct (decide (w ∈ bs.*1)) as [Hin|Hout].
      + assert (Hi : idx v yf (yb || existsb (is_y v) bs.*1) w = tb v yf w).
        { unfold idx, tb. destruct (is_y v w) eqn:Ew; [|by rewrite andb_false_r].
          assert (Hex : existsb (is_y v) bs.*1 = true)
            by (apply existsb_exists; exists w; split; [by apply elem_of_list_In|done]).
          by rewrite Hex, orb_true_r. }
        rewrite Hi, (lookup_bind_vars_map (tb v yf) Γ Γn'); [done| |done].
        intros a b Ha0 Hb0. apply (tb_inj v yf).
        * apply elem_of_cons in Ha0 as [->|Ha0]; [|by apply Hyb]. intros ->. apply HE. simpl. set_solver.
        * apply elem_of_cons in Hb0 as [->|Hb0]; [|by apply Hyb]. intros ->. apply HE. simpl. set_solver.
      + rewrite lookup_bind_vars_notin in Hs by done.
        assert (Hi : idx v yf (yb || existsb (is_y v) bs.*1) w = idx v yf yb w).
        { unfold idx. destruct (is_y v w) eqn:Ew; rewrite ?andb_false_r, ?andb_true_r; [|done].
          destruct yb; [done|]. simpl. destruct (existsb (is_y v) bs.*1) eqn:Eb; [|done]. exfalso.
          apply existsb_exists in Eb as (b & Hbm & Eb). apply elem_of_list_In in Hbm. apply Hout.
          unfold is_y in Ew, Eb. destruct v; [|done]. apply bool_decide_eq_true in Ew, Eb. by subst. }
        rewrite Hi, lookup_bind_vars_map_notin.
        * apply HA; [simpl; set_solver|done|]. intros [-> ->]. apply Hn. split; [|done].
          simpl. by rewrite bool_decide_eq_true_2.
        * intros b Hbm Heq. unfold idx, tb in Heq. destruct (is_y v b) eqn:Eb, (yb && is_y v w) eqn:Ew.
          -- apply Hout. unfold is_y in Eb, Ew. destruct v; [|done]. apply andb_true_iff in Ew as [_ Ew].
             apply bool_decide_eq_true in Eb, Ew. by subst.
          -- apply HE. first [rewrite Heq|rewrite <-Heq]; simpl; set_solver.
          -- apply (Hyb b Hbm). congruence.
          -- apply Hout. by subst.
    - intros w s0 Hw. apply bind_vars_entries in Hw as [Hw|(b & Hbm & <-)].
      + unfold bind_locs. apply elem_of_union_l. by apply (HB w).
      + unfold bind_locs. apply elem_of_union_r. apply elem_of_list_to_set.
        apply elem_of_list_fmap in Hbm as (b0 & -> & Hb0). apply elem_of_list_fmap. by exists b0.
    - intros Hact. apply andb_true_iff in Hact as [Ha Hx]. apply bool_decide_eq_true in Hx.
      rewrite lookup_bind_vars_notin by done. by apply HC.
    - intros Hact. apply andb_true_iff in Hact as [Ha Hx]. specialize (HD Ha).
      assert (Hn : ∀ b, match v with VVar y => tb v yf b ≠ y | VLoc _ => True end) by (intros b; apply (tb_not_y v yf Hyf_v)).
      unfold ValAt in *. destruct v as [y|l]; [|done]. rewrite lookup_bind_vars_map_notin; [done|].
      intros b _. apply Hn.
    - intros Hin. apply HE. simpl. set_solver.
  Qed.

  (** T-Pattern's own premises at the renamed binders ([typed_ts]). *)
  Lemma Rule_Pattern_ts act yb Θ s Γ Γn' Σ C Ω K bs e t Ω' :
    TsInv x v yf t1 act yb (pat_names (PClause K bs e)) Γ Γn' Σ →
    Rule_Pattern DD (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω') →
    Rule_Pattern DD (MkPJ Θ s (MkTyCtx Γn' Σ C) Ω (PClause K (rnb v yf bs) (ts x v yf (act && bool_decide (x ∉ bs.*1))
      (yb || existsb (is_y v) bs.*1) e)) t Ω').
  Proof.
    intros HI Hr. pose proof (rnb_not_yf act yb K bs e Γ Γn' Σ HI) as Hyb. destruct HI as (HA & HB & HC & HD & HE).
    destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). simpl. unfold rnb.
    assert (Hτ : (λ b : Var * LTy, lty_ty b.2) <$> ((λ b : Var * LTy, (tb v yf b.1, b.2)) <$> bs)
                 = (λ b : Var * LTy, lty_ty b.2) <$> bs) by (rewrite <-list_fmap_compose; by apply list_fmap_ext).
    rewrite Hτ. conjs.
    - done.
    - intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hbi & ->).
      eapply FreshCtx_tenv; [intros ? [=]|done|exact (H2 i b0 Hbi)].
    - by rewrite <-list_fmap_compose.
    - assert (Hf : fst <$> ((λ b : Var * LTy, (tb v yf b.1, b.2)) <$> bs) = tb v yf <$> (fst <$> bs))
        by (rewrite <-!list_fmap_compose; by apply list_fmap_ext).
      rewrite Hf. apply NoDup_fmap_2_strong; [|done].
      intros a b Ha0 Hb0. apply (tb_inj v yf); [by apply Hyb|by apply Hyb].
    - intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hbi & ->). exact (H5 i b0 Hbi).
    - intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hbi & ->). exact (H6 i b0 Hbi).
  Qed.

  Lemma val_names_sub (args : list Val) i w n :
    args !! i = Some w → n ∈ val_names w → n ∈ mjoin (val_names <$> args).
  Proof.
    intros Hw Hn. apply elem_of_list_join. exists (val_names w). split; [done|].
    apply elem_of_list_fmap. exists w. split; [done|]. by eapply elem_of_list_lookup_2.
  Qed.

  Theorem TValid_tst t act yb Γ' : TValid DD FD t → TI act yb Γ' (tconcl t) → TValid DD FD (tst x v yf act yb Γ' t).
  Proof.
    revert act yb Γ'. induction t as [lab ks IH] using rtree_ind'. intros act yb Γ' Hv HI.
    assert (IHk : ∀ k a b g, k ∈ ks → TValid DD FD k → TI a b g (tconcl k) → TValid DD FD (tst x v yf a b g k))
      by (rewrite Forall_forall in IH; intros; by apply IH).
    rewrite tst_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_Var in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. simpl in HI.
      assert (HT : Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (EVal (tval x v yf act yb (VVar z))) t Ω')))
        by (eapply ts_val; eauto).
      destruct (Typing_val_inv' DD FD _ _ _ _ _ _ HT) as [Hr'|Hr'].
      all: unfold tslab; rewrite (tsrule_var x v yf act yb (MkTLabel RVar (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal (VVar z)) t Ω'))) Θ (MkTyCtx Γ Σ C) Ω z t Ω' eq_refl eq_refl);
        cbn [lconcl tsjudg tc_S tc_C ts imap].
      all: destruct (tval x v yf act yb (VVar z)) as [y|l]; simpl in Hr'; try done.
      all: first [apply adequacy_Var; by split|apply adequacy_ConcLoc; by split].
    - (* T-Concrete-Loc *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done.
      all: unfold tslab; rewrite tsrule_other by done; cbn [lrule lconcl tsjudg tc_S tc_C ts tval imap];
        apply adequacy_ConcLoc; by split.
    - (* T-App *)
      destruct Hs as (ts0 & xs & ef & Θ & [Γ Σ C] & Ω & fn & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts].
      apply adequacy_App. split_and!.
      + apply (Rule_App_env DD FD ts0 xs ef Θ Γ _ Σ C Ω fn locs args); [by rewrite length_fmap|exact Hr].
      + by rewrite length_imap, length_fmap.
      + intros i w k Hwi Hk. rewrite list_lookup_fmap in Hwi. apply fmap_Some in Hwi as (w0 & Hwi & ->).
        rewrite list_lookup_imap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done]. injection Hk as <-.
        destruct (Hks i w0 k0 Hwi Hk0) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply TI_ExpPrem; [exact Hp|].
          eapply TsInv_sub; [exact HI|]. intros n Hn. simpl. apply elem_of_list_further, elem_of_app. right.
          by apply (val_names_sub args i w0).
        * exists a, l'. split_and!; [done|done|]. rewrite tconcl_tst. by eapply (ExpPrem_ts _ _ _ _ _ _ _ (EVal w0)).
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts].
      apply adequacy_Data. split_and!.
      + apply (Rule_Data_env DD τs Ls Ls' Θ Γ _ Σ C Ω K l args); [by rewrite length_fmap|exact Hr].
      + by rewrite length_imap, length_fmap.
      + intros i w k Hwi Hk. rewrite list_lookup_fmap in Hwi. apply fmap_Some in Hwi as (w0 & Hwi & ->).
        rewrite list_lookup_imap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done]. injection Hk as <-.
        destruct (Hks i w0 k0 Hwi Hk0) as (Hv0 & H1 & H2).
        assert (HIk : TsInv x v yf t1 act yb (expr_names (EVal w0)) Γ Γ' Σ).
        { eapply TsInv_sub; [exact HI|]. intros n Hn. simpl. do 2 apply elem_of_list_further.
          by apply (val_names_sub args i w0). }
        split_and!.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|].
          destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). by eapply TI_ExpPrem.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply TI_ExpPrem.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. rewrite tconcl_tst.
          by eapply (ExpPrem_ts _ _ _ _ _ _ _ (EVal w0)).
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. rewrite tconcl_tst.
          by eapply (ExpPrem_ts _ _ _ _ _ _ _ (EVal w0)).
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & z & t0 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts imap].
      change (tschild x v yf act yb Γ' _ 0) with (act, yb, Γ').
      change (tschild x v yf act yb Γ' _ 1)
        with (act && bool_decide (z ≠ x), yb || is_y v z, <[tb v yf z := t0]> Γ').
      cbn [fst snd]. apply adequacy_Let.
      exists (tst x v yf act yb Γ' k0), (tst x v yf (act && bool_decide (z ≠ x)) (yb || is_y v z) (<[tb v yf z := t0]> Γ') k1).
      split_and!.
      + done.
      + apply IHk; [by left|done|]. eapply TI_ExpPrem; [exact H0|]. eapply TsInv_sub; [exact HI|].
        intros n Hn. simpl. set_solver.
      + apply IHk; [by right; left|done|]. eapply TI_ExpPrem; [exact H1|]. by apply (TsInv_let act yb z t0 e1 e2).
      + rewrite tconcl_tst. by eapply ExpPrem_ts.
      + rewrite tconcl_tst. by eapply ExpPrem_ts.
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts_pat imap].
      change (tschild x v yf act yb Γ' _ 0)
        with (act && bool_decide (x ∉ bs.*1), yb || existsb (is_y v) bs.*1, bind_vars Γ' (rnb v yf bs)).
      cbn [fst snd]. apply adequacy_Pattern. split.
      + exact (Rule_Pattern_ts act yb Θ s0 Γ Γ' Σ C Ω K bs e t Ω' HI Hr).
      + exists (tst x v yf (act && bool_decide (x ∉ bs.*1)) (yb || existsb (is_y v) bs.*1) (bind_vars Γ' (rnb v yf bs)) k).
        split_and!; [done| |].
        * apply IHk; [by left|done|]. eapply TI_ExpPrem; [exact Hp|]. by apply (TsInv_pat act yb K bs e).
        * rewrite tconcl_tst. pose proof (bind_locs_rnb Σ bs) as Hbl. unfold rnb in Hbl. rewrite Hbl. by eapply ExpPrem_ts.
    - (* T-Case *)
      destruct Hs as (s0 & Θ & [Γ Σ C] & Ω & w & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hks). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C].
      change (ts x v yf act yb (ECase w pats)) with (ECase (tval x v yf act yb w) (List.map (ts_pat x v yf act yb) pats)).
      apply adequacy_Case. split_and!.
      + unfold Rule_Case in *. cbn [ej_e] in *. rewrite pat_con_ts. exact Hr.
      + by rewrite length_imap, length_map.
      + exists (tst x v yf act yb Γ' k0). split_and!.
        * by rewrite list_lookup_imap, Hk0.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply TI_ExpPrem; [exact Hp0|].
          eapply TsInv_sub; [exact HI|]. intros n Hn. simpl. apply elem_of_app. by left.
        * rewrite tconcl_tst. by eapply (ExpPrem_ts _ _ _ _ _ _ _ (EVal w)).
      + intros i p k Hpi Hk.
        assert (Hm : ∀ l : list Pat, List.map (ts_pat x v yf act yb) l = ts_pat x v yf act yb <$> l)
          by (induction l as [|a l IHl]; [done|]; cbn [List.map]; rewrite IHl; done).
        rewrite Hm, list_lookup_fmap in Hpi. apply fmap_Some in Hpi as (p0 & Hpi & ->).
        rewrite list_lookup_imap in Hk. destruct (ks !! S i) as [k1|] eqn:Hk1; [|done]. injection Hk as <-.
        destruct (Hks i p0 k1 Hpi Hk1) as (Hv1 & Hp1). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply TI_PatPrem; [exact Hp1|].
          eapply TsInv_sub; [exact HI|]. intros n Hn. simpl. apply elem_of_app. right. apply elem_of_list_join.
          exists (pat_names p0). split; [done|]. apply elem_of_list_In, in_map_iff. exists p0. split; [done|].
          apply elem_of_list_In. by eapply elem_of_list_lookup_2.
        * rewrite tconcl_tst. by eapply PatPrem_ts.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts imap].
      apply adequacy_Start. split; [exact (Rule_Start_env DD Θ Γ Γ' Σ C _ l R τ e _ t Ω' (proj1 (proj2 HI)) Hr)|].
      exists (tst x v yf act yb Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply TI_ExpPrem; [exact Hp|]. eapply TsInv_sub; [exact HI|].
        intros n Hn. simpl. set_solver.
      + rewrite tconcl_tst. by eapply ExpPrem_ts.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts imap].
      apply adequacy_Tags. split; [exact (Rule_Tags_env DD τs L0 Θ Γ Γ' Σ C _ l l' K e _ t Ω' (proj1 (proj2 HI)) Hr)|].
      exists (tst x v yf act yb Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply TI_ExpPrem; [exact Hp|]. eapply TsInv_sub; [exact HI|].
        intros n Hn. simpl. set_solver.
      + rewrite tconcl_tst. by eapply ExpPrem_ts.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts imap].
      apply adequacy_Field. split; [exact (Rule_Field_env DD Θ Γ Γ' Σ C _ l l' K jj t0 e _ t Ω' (proj1 (proj2 HI)) Hr)|].
      exists (tst x v yf act yb Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply TI_ExpPrem; [exact Hp|]. eapply TsInv_sub; [exact HI|].
        intros n Hn. simpl. set_solver.
      + rewrite tconcl_tst. by eapply ExpPrem_ts.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts imap].
      apply adequacy_After. split; [exact (Rule_After_env DD Θ Γ Γ' Σ C _ l t' e _ t Ω' (proj1 (proj2 HI)) Hr)|].
      exists (tst x v yf act yb Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply TI_ExpPrem; [exact Hp|]. eapply TsInv_sub; [exact HI|].
        intros n Hn. simpl. set_solver.
      + rewrite tconcl_tst. by eapply ExpPrem_ts.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & [Γ Σ C] & A & N & U & R & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI.
      unfold tslab. rewrite tsrule_other by done. cbn [lrule lconcl tsjudg tc_S tc_C ts imap].
      apply adequacy_LetRegion.
      split; [exact (Rule_LetRegion_env A2 U2 Θ Γ Γ' Σ C _ R τa e _ t Ω' (proj1 (proj2 HI)) Hr)|].
      exists (tst x v yf act yb Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply TI_ExpPrem; [exact Hp|]. eapply TsInv_sub; [exact HI|].
        intros n Hn. simpl. set_solver.
      + rewrite tconcl_tst. by eapply ExpPrem_ts.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End valid.

(** ** The source statements on trees *)

Section source.
  Context (DD : Decls) (FD : list FunDecl).

  (** lem:subst-val, on the tree built from the given one. *)
  Theorem lem_subst_val_tree t Θ Γ Σ C Ω x t1 e τ Ω' v :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e τ Ω') →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal v) t1 Ω)) →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    let t' := tst x v (tsub_fresh x v e) true false Γ t in
    TValid DD FD t' ∧ tconcl t' = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (tsubst x v e) τ Ω') ∧
    (ClauseComplete t' ↔ ClauseComplete t).
  Proof.
    intros Hv Hc Hval HΓ t'. set (yf := tsub_fresh x v e).
    split_and!.
    - apply (TValid_tst DD FD x v yf t1 (tsub_fresh_x x v e) (tsub_fresh_v x v e)); [done|].
      rewrite Hc. simpl. unfold TsInv. split_and!.
      + intros z s Hz Hs Hn. unfold idx. simpl. rewrite lookup_insert_ne in Hs; [done|]. intros ->. by apply Hn.
      + done.
      + intros _. apply lookup_insert.
      + intros _. destruct (Typing_val_inv' DD FD _ _ _ _ _ _ Hval) as [Hr|Hr]; destruct v as [y|l]; simpl in Hr;
          try done.
        * by destruct Hr as (Hy & _).
        * by destruct Hr as (Hl & _).
      + apply tsub_fresh_e.
    - unfold t'. by rewrite tconcl_tst, Hc.
    - apply ClauseComplete_tst.
  Qed.

  (** lem:rename-var, on the tree built from the given one. *)
  Theorem lem_rename_var_tree t Θ Γ Σ C Ω x x' t1 e τ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e τ Ω') →
    Γ !! x' = None → NVar x' ∉ expr_names e →
    lty_loc t1 ∈ Σ → (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    let t' := tst x (VVar x') (tsub_fresh x (VVar x') e) true false (<[x' := t1]> Γ) t in
    TValid DD FD t' ∧ tconcl t' = JExp (MkEJ Θ (MkTyCtx (<[x' := t1]> Γ) Σ C) Ω (var_rename x x' e) τ Ω') ∧
    (ClauseComplete t' ↔ ClauseComplete t).
  Proof.
    intros Hv Hc _ Hx' Ht1 HΓ t'. set (yf := tsub_fresh x (VVar x') e).
    assert (Heq : var_rename x x' e = ts x (VVar x') yf true false e)
      by (unfold var_rename; symmetry; exact (proj1 (ts_var_rename x x' yf) e true Hx')).
    split_and!.
    - apply (TValid_tst DD FD x (VVar x') yf t1 (tsub_fresh_x x _ e) (tsub_fresh_v x _ e)); [done|].
      rewrite Hc. simpl. unfold TsInv. split_and!.
      + intros z s Hz Hs Hn. unfold idx. simpl. rewrite lookup_insert_ne in Hs; [|intros ->; by apply Hn].
        rewrite lookup_insert_ne; [done|]. intros ->. by apply Hx'.
      + intros z s Hz. destruct (decide (z = x')) as [->|Hne].
        * rewrite lookup_insert in Hz. by injection Hz as <-.
        * rewrite lookup_insert_ne in Hz by done. by apply (HΓ z).
      + intros _. apply lookup_insert.
      + intros _. unfold ValAt. apply lookup_insert.
      + apply tsub_fresh_e.
    - unfold t'. rewrite tconcl_tst, Hc. simpl. by rewrite Heq.
    - apply ClauseComplete_tst.
  Qed.

  (** Node for node: the same addresses, each node's label [tslab] of the
      original's at that node's own state, at the original's [Θ]. *)
  Theorem subst_val_tree_nodes x v yf act yb Γ' t p :
    (IsNode (tst x v yf act yb Γ' t) p ↔ IsNode t p) ∧
    (∀ lab, label_at t p = Some lab → ∃ a b g, label_at (tst x v yf act yb Γ' t) p = Some (tslab x v yf a b g lab) ∧
       judg_theta (lconcl (tslab x v yf a b g lab)) = judg_theta (lconcl lab) ∧
       case_clauses (tslab x v yf a b g lab) = case_clauses lab).
  Proof.
    split; [apply IsNode_tst|]. intros lab Hl. destruct (label_at_tst x v yf t act yb Γ' p lab Hl) as (a & b & g & H).
    exists a, b, g. split_and!; [done| |apply case_clauses_tslab]. apply judg_theta_tsjudg.
  Qed.
End source.
