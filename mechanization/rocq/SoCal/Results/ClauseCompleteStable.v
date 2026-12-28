(** * lem:clause-complete-stable: the derivations the transformations build are clause-complete

    Lean: [Results/ClauseCompleteStable.lean] ([cc_stable_*], and
    [KeepsKeys.cc] of the [*_keeps] forms).

    One theorem for each of the twelve transformations the source names.
    Each takes the transformation's own source hypotheses, a valid
    clause-complete tree [t] of the hypothesis judgment, and concludes about
    the tree the transformation builds from [t]: an explicit function of
    [t] (or, for lem:transport, a tree related to [t] node for node by
    [TrLab]). It is valid, derives the transformed judgment, and is
    clause-complete. Clause-completeness of the result is concluded, never
    assumed.

    | transformation | built tree | clause-completeness from |
    |---|---|---|
    | lem:rename-var | [tst x (VVar x') y_f true false Γ[x' ↦ τ̂₁] t] | [ClauseComplete_tst] |
    | lem:rename-atom | [am_tree (repl L L_f) t] | [ClauseComplete_am] |
    | lem:subst-reg | [subst_reg_tree R R_f t] | [ClauseComplete_rg] |
    | lem:subst-loc | [sl_tree L R L' R' π' t] | [ClauseComplete_sl] |
    | lem:subst-val | [tst x v y_f true false Γ t] | [ClauseComplete_tst] |
    | lem:subst-fresh | [subst_fresh_tree sup Γ e Θ t] | its own theorem |
    | lem:weaken-gs, -c, -u | [wk_tree w t] | [ClauseComplete_wk] |
    | lem:strengthen-a | [rs_tree {[R]} t] | [ClauseComplete_rs] |
    | lem:transport | [t'] with [rtree_rel (TrLab Δ_N) t t'] | [TrLab_cc] |
    | lem:world-weaken | [ww_tree Θ' t] | [ClauseComplete_ww] |

    lem:rename-var and lem:subst-val: their source-facing results
    ([Results.SubstVal]) conclude [Typing], and a [Typing] proof read back
    as a tree is not the tree built from [t]; the tree-level transform
    [tst] ([Results.SubstValTree]) is that tree.

    Each transformation keeps its own side conditions: world weakening its
    binder avoidance ([NewAvoid]); Freshen its scope and output conditions
    ([SFScope], [SFOutputs], [SFRegs], [SFLocs]) and its supply's
    freshness; location substitution its region, atom, target, binder,
    start, after-root, type and family guards; transport its agreement,
    the avoidance of the changed entries and added regions, and the five
    restrictions on [Δ_N].

    Not claimed: the clause-completeness of a derivation brought in beside
    the given one. The declaration body's derivation D-App's contractum is
    typed from is a separate derivation; its clause-completeness is
    lem:clause-complete-declared's ([lem_clause_complete_declared]) or a
    premise, never a consequence of these theorems. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing
  Results.Typing Coherent Results.Coherent Rename Results.Rename Subst ValSubst Results.ValSubst Results.SubstVal
  Results.SubstValTree AtomMap Results.AtomMap Results.RenameAtom RegionMap Results.RegionMap Results.SubstReg
  Results.SubstLoc Prepare Results.Prepare Admission Results.Admission Results.SubstFresh Results.Weaken
  Results.Restriction Results.TransportDefs Results.Transport Results.WorldWeaken Traces Results.Traces Effects Results.Effects LocAction Results.LocAction.

Section stable.
  Context (DD : Decls) (FD : list FunDecl).

  (** 1. lem:rename-var. *)
  Theorem cc_stable_rename_var t Θ Γ Σ C Ω x x' t1 e τ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e τ Ω') →
    Γ !! x' = None → NVar x' ∉ expr_names e → lty_loc t1 ∈ Σ → (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    let t' := tst x (VVar x') (tsub_fresh x (VVar x') e) true false (<[x' := t1]> Γ) t in
    TValid DD FD t' ∧ ClauseComplete t' ∧
    tconcl t' = JExp (MkEJ Θ (MkTyCtx (<[x' := t1]> Γ) Σ C) Ω (var_rename x x' e) τ Ω').
  Proof.
    intros Hv Hcc Hc H1 H2 H3 H4 t'.
    destruct (lem_rename_var_tree DD FD t Θ Γ Σ C Ω x x' t1 e τ Ω' Hv Hc H1 H2 H3 H4) as (Hv' & Hc' & Hcc').
    split_and!; [done|by apply Hcc'|done].
  Qed.

  (** 2. lem:rename-atom (its source hypotheses; the lexical subject). *)
  Theorem cc_stable_rename_atom L Lf t Θ G Ω e τ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    NAtom Lf ∉ expr_names e → ¬ StaticOcc G Ω (NAtom Lf) → NAtom L ∉ expr_binders e →
    TValid DD FD (am_tree (repl L Lf) t) ∧ ClauseComplete (am_tree (repl L Lf) t) ∧
    tconcl (am_tree (repl L Lf) t) =
      JExp (MkEJ Θ (am_tyctx (repl L Lf) G) (am_alctx (repl L Lf) Ω) (atom_rename L Lf e)
              (am_lty (repl L Lf) τ) (am_alctx (repl L Lf) Ω')).
  Proof.
    intros Hv Hcc Hc He HS Hb.
    destruct (lem_rename_atom DD FD L Lf t Θ G Ω e τ Ω' Hv Hcc Hc He HS Hb) as (H1 & H2 & H3 & _).
    by split_and!.
  Qed.

  (** 3. lem:subst-reg. *)
  Theorem cc_stable_subst_reg R Rf t Θ G Ω e τ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    DerivFresh (NRegion Rf) t → NRegion Rf ∉ fundecls_names FD → Θ !! Rf = None →
    TValid DD FD (subst_reg_tree R Rf t) ∧ ClauseComplete (subst_reg_tree R Rf t) ∧
    tconcl (subst_reg_tree R Rf t) =
      JExp (MkEJ (theta_ext R Rf Θ) (rg_tyctx (rrepl R Rf) G) (rg_alctx (rrepl R Rf) Ω) (rg_expr (rrepl R Rf) e)
              (rg_lty (rrepl R Rf) τ) (rg_alctx (rrepl R Rf) Ω')).
  Proof.
    intros Hv Hcc Hc Hf HF HΘ. destruct (lem_subst_reg DD FD R Rf t Θ G Ω e τ Ω' Hv Hc Hf HF HΘ) as [H1 H3].
    destruct (rename_reg_tree DD FD R Rf t Hv) as (_ & H2 & _); [by rewrite Hc|done|by rewrite Hc|].
    split_and!; [done|by apply H2|done].
  Qed.

  (** 4. lem:subst-loc (its seven guards). *)
  Theorem cc_stable_subst_loc t Θ Γ Σ C A N U e τ Ω' L R L' R' π' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ Ω') →
    ¬ (NRegion R' ∈ expr_names e ∨ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion R')) →
    (L' = L ∨ ¬ (NAtom L' ∈ expr_names e ∨ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom L'))) →
    TargetAvoids (MkLoc L' (MkPos R' π')) e →
    NRegion R ∉ expr_binders e → R ∉ start_regions e →
    AllNodes (AfterOK R) t →
    (∃ τR τR', Θ !! R = Some τR ∧ Θ !! R' = Some τR' ∧ TypeAt DD τR' π' τR) →
    (∃ f, A !! R = Some (Started f)) →
    TValid DD FD (sl_tree L R L' R' π' t) ∧ ClauseComplete (sl_tree L R L' R' π' t) ∧
    tconcl (sl_tree L R L' R' π' t) = JExp (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ Ω')).
  Proof. intros. by apply lem_subst_loc. Qed.

  (** 5. lem:subst-val. *)
  Theorem cc_stable_subst_val t Θ Γ Σ C Ω x t1 e τ Ω' v :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e τ Ω') →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal v) t1 Ω)) →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    let t' := tst x v (tsub_fresh x v e) true false Γ t in
    TValid DD FD t' ∧ ClauseComplete t' ∧ tconcl t' = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (tsubst x v e) τ Ω').
  Proof.
    intros Hv Hcc Hc Hval HΓ t'.
    destruct (lem_subst_val_tree DD FD t Θ Γ Σ C Ω x t1 e τ Ω' v Hv Hc Hval HΓ) as (Hv' & Hc' & Hcc').
    split_and!; [done|by apply Hcc'|done].
  Qed.

  (** 6. lem:subst-fresh (sf:scope, sf:outputs, sf:regs, sf:locs, the
      supply's freshness, [dom Θ ⊆ dom Θ_c]). *)
  Theorem cc_stable_subst_fresh t Θ Γ Σ C Ω e τ̂ Ω' Θc S M E r fd sup e' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ̂ Ω') →
    fd ∈ FD → fd_body fd = e →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill E r) FD →
    FreshPicks Θc S M E r FD sup →
    (∀ R, is_Some (Θ !! R) → is_Some (Θc !! R)) →
    SFScope e → SFOutputs (MkTyCtx Γ Σ C) Ω e τ̂ Ω' → SFRegs (MkTyCtx Γ Σ C) Ω e τ̂ Ω' → SFLocs Γ Σ →
    freshen sup e = Some e' →
    TValid DD FD (subst_fresh_tree sup Γ e Θ t) ∧ ClauseComplete (subst_fresh_tree sup Γ e Θ t) ∧
    JudgEq (tconcl (subst_fresh_tree sup Γ e Θ t)) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e' τ̂ Ω')).
  Proof. intros. by eapply lem_subst_fresh. Qed.

  (** 7. lem:weaken-gs (its avoidance conditions; the unused one kept). *)
  Theorem cc_stable_weaken_gs t Θ Γ Σ C Ω e τ Ω' Γ1 Σ1 :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
    Γ ⊆ Γ1 → Σ ⊆ Σ1 →
    (∀ y s, Γ1 !! y = Some s → Γ !! y = None → Avd (lty_loc s) (expr_binders e)) →
    (∀ l, l ∈ Σ1 → l ∉ Σ → Avd l (expr_binders e)) →
    (∀ l, l ∈ Σ1 → l ∉ Σ → l ∉ ac_N Ω) →
    TValid DD FD (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t) ∧ ClauseComplete (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t) ∧
    tconcl (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t) = JExp (MkEJ Θ (MkTyCtx Γ1 Σ1 C) Ω e τ Ω').
  Proof.
    intros Hv Hcc Hc H1 H2 H3 H4 H5. destruct (lem_weaken_gs DD FD t Θ Γ Σ C Ω e τ Ω' Γ1 Σ1 Hv Hc H1 H2 H3 H4 H5) as [A1 B1].
    split_and!; [done|by apply ClauseComplete_wk|done].
  Qed.

  (** 8. lem:weaken-c (restrictions 1–3 as the source prints them). *)
  Theorem cc_stable_weaken_c t Θ Γ Σ C Ω e τ Ω' C1 :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
    C ⊆ C1 →
    (∀ k le, C1 !! k = Some le → C !! k = None → AvdE k le (expr_binders e)) →
    (∀ p lab, label_at t p = Some lab → NodeCOK_root DD C1 C lab) →
    TValid DD FD (wk_tree (MkWk ∅ ∅ C1 ∅) t) ∧ ClauseComplete (wk_tree (MkWk ∅ ∅ C1 ∅) t) ∧
    tconcl (wk_tree (MkWk ∅ ∅ C1 ∅) t) = JExp (MkEJ Θ (MkTyCtx Γ Σ C1) Ω e τ Ω').
  Proof.
    intros Hv Hcc Hc H1 H2 H3. destruct (lem_weaken_c_src DD FD t Θ Γ Σ C Ω e τ Ω' C1 Hv Hc H1 H2 H3) as [A1 B1].
    split_and!; [done|by apply ClauseComplete_wk|done].
  Qed.

  (** 9. lem:weaken-u. *)
  Theorem cc_stable_weaken_u t Θ G A N U e τ A' N' U' (V : LocSet) :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
    (∀ l, l ∈ V → Avd l (expr_binders e)) → (∀ l, l ∈ V → l ∉ consumed t) →
    TValid DD FD (wk_tree (MkWk ∅ ∅ ∅ V) t) ∧ ClauseComplete (wk_tree (MkWk ∅ ∅ ∅ V) t) ∧
    tconcl (wk_tree (MkWk ∅ ∅ ∅ V) t) = JExp (MkEJ Θ G (MkAlCtx A N (U ∪ V)) e τ (MkAlCtx A' N' (U' ∪ V))).
  Proof.
    intros Hv Hcc Hc H1 H2. destruct (lem_weaken_u DD FD t Θ G A N U e τ A' N' U' V Hv Hc H1 H2) as (A1 & B1 & C1 & _).
    split_and!; [done|by apply C1|done].
  Qed.

  (** 10. lem:strengthen-a ([R] inert at the judgment). *)
  Theorem cc_stable_strengthen_a t Θ G A N U e τ A' N' U' R :
    Derives DD FD t (JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U'))) → ClauseComplete t →
    InertJ R (JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U'))) →
    Derives DD FD (rs_tree {[R]} t) (JExp (MkEJ Θ G (MkAlCtx (a_remove A R) N U) e τ (MkAlCtx (a_remove A' R) N' U'))) ∧
    ClauseComplete (rs_tree {[R]} t).
  Proof. intros HD Hcc HI. split; [by apply lem_strengthen_a|by apply ClauseComplete_rs]. Qed.

  (** 11. lem:transport (as the source states it), with the built tree's
      node-for-node relation to the given one. *)
  Theorem cc_stable_transport ΔN t Θ G A N U e τ A' N' U' A1 :
    WfDecl DD →
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
    AOfSort DD Θ A1 →
    (∀ q, MustAgree DD t q → ∃ o, obs_at DD Θ A q = Some o ∧ obs_at DD Θ A1 q = Some o) →
    (∀ q o, obs_at DD Θ A1 q = Some o → obs_at DD Θ A q ≠ Some o → ∀ n, n ∈ obs_names q o → n ∉ expr_binders e) →
    (∀ R, is_Some (A1 !! R) → A !! R = None → NRegion R ∉ expr_binders e) →
    (∀ x, x ∈ ΔN → ¬ Subtracted DD t x) →
    (∀ x, x ∈ ΔN → ¬ Required t x) →
    (∀ x, x ∈ ΔN → ¬ Occupied DD t (loc_pos x)) →
    (∀ x, x ∈ ΔN → Avd x (expr_binders e)) →
    (∀ x, x ∈ ΔN → ¬ Absent t x) →
    ∃ t' A1', TValid DD FD t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab ΔN) t t' ∧
      tconcl t' = JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) e τ (MkAlCtx A1' (N' ∪ ΔN) U')).
  Proof.
    intros _ Hv Hcc Hc Hs Hag He Hk H1 _ H3 H4 H5.
    assert (Hag' : Agree DD Θ (MustAgree DD t) A A1).
    { intros q Hq. destruct (Hag q Hq) as (o & Ho & Ho1). rewrite Ho, Ho1. split; [done|by eexists]. }
    destruct (transport_core (DD := DD) (FD := FD) ΔN t Θ G A N U e τ A' N' U' A1 Hv Hcc Hc Hs Hag' (conj He Hk)
      H1 H3 H4 H5) as (t' & A1' & Hv' & Hcc' & Hrel & Hc' & _).
    exists t', A1'. by split_and!.
  Qed.

  (** 12. lem:world-weaken, under its side condition that no region the
      larger environment adds is bound by a [letregion] of the subject. *)
  Theorem cc_stable_world_weaken t Θ Θ' G Ω e τ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    ThetaExt Θ Θ' → NewAvoid Θ Θ' (expr_binders e) →
    TValid DD FD (ww_tree Θ' t) ∧ ClauseComplete (ww_tree Θ' t) ∧ tconcl (ww_tree Θ' t) = JExp (MkEJ Θ' G Ω e τ Ω') ∧
    (∀ p lab, label_at t p = Some lab → ∃ lab', label_at (ww_tree Θ' t) p = Some lab' ∧ lrule lab' = lrule lab ∧
       lconcl lab' = ww_judg (ins_all (lr_exts t p) Θ') (lconcl lab)).
  Proof.
    intros Hv Hcc Hc Hext Hn.
    destruct (lem_world_weaken DD FD t Θ Θ' G Ω e τ Ω' Hv Hc Hext Hn) as (H1 & H2 & _ & H4 & _ & _ & H7).
    split_and!; [done|by apply H7|done|done].
  Qed.
End stable.
