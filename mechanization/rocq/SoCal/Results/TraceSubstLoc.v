(** * D-App trace transport, stage 2: the Freshen output to its σ_out image

    [σ_out] is the one-root substitution [L^R ↦ L'^{R'.π'}] of lem:subst-loc
    ([sl_tree], every node at its own [Θ]). On positions it acts by
    [sp = sl_pos R R' π']: a position [R.π] goes to [R'.(π' ++ π)], every
    other position is fixed. [sp] is not injective: it fixes [R'] and moves
    [R] into it ([ex_sp_collision] in the examples).

    The trees correspond under [sp] ([kc_sl]): rule names are kept; each
    own block is the original's under [sp], block for block — a read of
    [ρ] becomes a read of [sp ρ], a descendant write set at [ρ] becomes the
    descendant write set at [sp ρ], which is exactly the [sp]-image of the
    original ([DescAt_sl], at type agreement [typeAt(τ_{R'}, π') = τ_R]);
    a [start]'s region set is fixed, its region not being [R] (the result
    region is started at every node, a [start] region unstarted); T-LetRegion
    binders are kept and are neither [R] nor [R'] (each is outside its
    node's [Θ], which holds both), so erasure commutes.

    The support restriction: no own key stands at [R'] ([TKey_avoid]: [R']
    is in the root's [Θ] and not in its input allocation domain), and [sp]
    is injective off [R'] ([sp_inj]). So [sp] is injective on the support,
    and [SoCal.Results.TraceMap] gives, at the root ([trace_subst_loc]), and at
    every address except for [W_all] ([trace_subst_loc_at]):
    traces in both directions block for block, [W] (no injectivity),
    [FirstRead] and [MustAgree] (injectivity on the support), and [W_all]
    (injectivity on the support and a trace, clause-completeness giving
    the trace) as [sp]-images. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Deriv Results.Deriv Typing Results.Typing Chains Subst Results.Subst KeyImage Results.KeyImage Decide
  Coherent Results.Coherent Results.OutputAtoms LocAction Results.LocAction Results.SubstLoc Results.AllocDomain
  Flow Results.Flow Traces Results.Traces Results.TraceMap Results.TraceDom Results.ClaimFlow.

Section sl.
  Context (DD : Decls) (FD : list FunDecl) (Lsrc : Atom) (Rs : Region) (Ltgt : Atom) (Rt : Region) (π' : Path).
  Context (τRs τRt : Ty) (HRR : Rs ≠ Rt) (HTA : TypeAt DD τRt π' τRs).

  Local Notation sp := (sl_pos Rs Rt π').
  Local Notation σ := (sl_sigma Lsrc Rs Ltgt Rt π').
  Local Notation slab := (sl_lab Lsrc Rs Ltgt Rt π').

  (** What a node must satisfy: [Θ] holds [Rs] and [Rt] at their types, and
      the input allocation environment has [Rs] started. *)
  Definition SlNode (lab : TLabel) : Prop :=
    judg_theta (lconcl lab) !! Rs = Some τRs ∧ judg_theta (lconcl lab) !! Rt = Some τRt ∧
    ∀ A, jin (lconcl lab) = Some A → ∃ f, A !! Rs = Some (Started f).

  Lemma desc_set_sl Θ ρ : Θ !! Rs = Some τRs → Θ !! Rt = Some τRt →
    ∀ q', desc_set DD Θ (sp ρ) q' = true ↔ ∃ q, desc_set DD Θ ρ q = true ∧ sp q = q'.
  Proof.
    intros HΘRs HΘRt [Rq πq]. unfold desc_set. rewrite bool_decide_eq_true. simpl. split.
    - intros [Hr Hd]. apply (DescAt_sl Rs Rt π' DD Θ τRs τRt HΘRs HΘRt HTA) in Hd as (q0 & Hq & Hd).
      exists (MkPos (pos_region ρ) q0). split; [apply bool_decide_eq_true; by split|]. rewrite <-Hq. simpl. by rewrite Hr.
    - intros ([Rq0 q0] & (Hr & Hd)%bool_decide_eq_true & Heq). simpl in *. subst Rq0.
      assert (Hrq : Rq = pos_region (sp ρ))
        by (change Rq with (pos_region (MkPos Rq πq)); rewrite <-Heq, !sp_region; simpl; done).
      split; [done|]. apply (DescAt_sl Rs Rt π' DD Θ τRs τRt HΘRs HΘRt HTA). exists q0. split; [|done].
      rewrite Heq. by rewrite Hrq.
  Qed.

  Lemma region_set_sl Θ R0 : R0 ≠ Rs → ∀ q', region_set DD Θ R0 q' = true ↔ ∃ q, region_set DD Θ R0 q = true ∧ sp q = q'.
  Proof.
    intros HR0 q'. split.
    - intros H. exists q'. split; [done|]. apply sp_other. by rewrite (region_set_region _ _ _ _ H).
    - intros (q & H & <-). rewrite sp_other; [done|]. by rewrite (region_set_region _ _ _ _ H).
  Qed.

  Lemma rule_name_sl_lab lab : rule_name (lrule (slab lab)) = rule_name (lrule lab).
  Proof. destruct lab as [r J]. by destruct r. Qed.

  Lemma letregion_of_sl lab : letregion_of (slab lab) = letregion_of lab.
  Proof.
    destruct lab as [r [[Θ G Ω e t Ω']|j|j|j]]; unfold letregion_of; simpl; try done. by destruct e.
  Qed.

  (** A [start] reads its region unstarted. *)
  Lemma start_region_ne Θ A R0 : ObsAt DD Θ A (MkPos R0 []) OPhi → (∃ f, A !! Rs = Some (Started f)) → R0 ≠ Rs.
  Proof.
    intros Hphi (f & Hf) ->. apply Observe_phi_iff in Hphi as [HRu _]. simpl in HRu. congruence.
  Qed.

  Lemma own_block_sl lab ks : TValid DD FD (RNode lab ks) → SlNode lab →
    TraceMap sp (own_block DD lab) (own_block DD (slab lab)).
  Proof.
    intros Hv (HΘRs & HΘRt & HA). pose proof Hv as Hvs. shapes Hvs; unfold own_block; simpl; try (by constructor).
    - (* T-App *) constructor; [simpl; by rewrite lsl_pos|constructor].
    - (* T-DataConstructor *)
      constructor; [simpl; by rewrite lsl_pos|constructor; [simpl; rewrite lsl_pos; by apply desc_set_sl|constructor]].
    - (* T-LetLoc-Start *)
      assert (HR0 : R ≠ Rs).
      { apply adequacy_Start in Hv as (Hr & _). simpl in Hr. destruct Hr as (_ & Hobs & _).
        apply (start_region_ne Θ0 A); [done|by apply HA]. }
      constructor; [simpl; symmetry; by apply sp_other|constructor; [simpl; by apply region_set_sl|constructor]].
    - (* T-LetLoc-Advance-Tags *)
      constructor; [simpl; by rewrite lsl_pos|constructor; [simpl; rewrite lsl_pos; by apply desc_set_sl|constructor]].
    - (* T-LetLoc-Advance-Field *)
      constructor; [simpl; by rewrite lsl_pos|constructor; [|constructor]]. simpl. intros q'.
      rewrite lsl_pos, bool_decide_eq_true. split.
      + intros ->. exists (loc_pos l). split; [by apply bool_decide_eq_true|done].
      + intros (q & Hq%bool_decide_eq_true & <-). by subst q.
    - (* T-LetLoc-After *)
      constructor; [simpl; by rewrite lsl_pos|constructor; [simpl; rewrite lsl_pos; by apply desc_set_sl|constructor]].
  Qed.

  Lemma erasure_sl lab ks K : TValid DD FD (RNode lab ks) → SlNode lab → ErasureCompat sp lab (slab lab) K.
  Proof.
    intros Hv (HΘRs & HΘRt & _) R0 R1 H0 H1 q _. rewrite letregion_of_sl, H0 in H1. injection H1 as <-.
    destruct (letregion_valid lab ks R0 Hv H0) as [_ HΘ0].
    assert (R0 ≠ Rs) by (intros ->; congruence). assert (R0 ≠ Rt) by (intros ->; congruence).
    rewrite sp_region. case_decide; [split; intros; congruence|done].
  Qed.

  (** *** The tree *)

  Section tree.
    Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (A : AEnv) (N U : LocSet) (e : Expr) (τ : LTy) (Ω' : AlCtx).
    Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t)
      (Hc : tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) e τ Ω'))
      (HΘRs : Θ !! Rs = Some τRs) (HΘRt : Θ !! Rt = Some τRt)
      (HA : ∃ f, A !! Rs = Some (Started f)) (HA' : A !! Rt = None).

    Lemma sl_nodes p s : subtree_at t p = Some s → SlNode (rlabel s).
    Proof.
      intros Hs. assert (HE : IsExpOrPat (tconcl t)) by (by rewrite Hc).
      assert (Hl : label_at t p = Some (rlabel s)) by (unfold label_at; by rewrite Hs).
      pose proof (theta_grows (DD := DD) (FD := FD) t p (rlabel s) Hv HE Hl) as Hsub.
      rewrite Hc in Hsub. simpl in Hsub. split_and!.
      - by apply (lookup_weaken _ _ _ _ HΘRs Hsub).
      - by apply (lookup_weaken _ _ _ _ HΘRt Hsub).
      - intros As Has. destruct p as [|i p].
        + simpl in Hs. injection Hs as <-. unfold tconcl in Hc. rewrite Hc in Has. simpl in Has.
          by injection Has as <-.
        + destruct (phi_monotone_in (DD := DD) (FD := FD) t (i :: p) s A Hv Hcc Hs ltac:(done) ltac:(by rewrite Hc))
            as (As' & Has' & _ & Hst).
          unfold tconcl in Has'. rewrite Has in Has'. injection Has' as <-.
          destruct HA as [f Hf]. destruct (Hst Rs f Hf) as [g Hg]. by exists g.
    Qed.

    Theorem kc_sl : KCorr DD sp t (sl_tree Lsrc Rs Ltgt Rt π' t).
    Proof.
      apply KCorr_tmap. intros p lab ks Hs.
      assert (Hvs : TValid DD FD (RNode lab ks)) by (eapply TValid_subtree; eauto).
      pose proof (sl_nodes p _ Hs) as HN. simpl in HN. split; [|by apply (erasure_sl lab ks)].
      unfold LabMap. split_and!; [apply rule_name_sl_lab|by apply (own_block_sl lab ks)|by rewrite letregion_of_sl].
    Qed.

    (** The support restriction: no own key at [Rt]. *)
    Lemma TKey_off q : TKey DD t q → pos_region q ≠ Rt.
    Proof.
      intros Hq HR. assert (HX : ∀ R0, R0 = Rt → is_Some (judg_theta (tconcl t) !! R0) ∧ A !! R0 = None).
      { intros R0 ->. rewrite Hc. simpl. split; [by eexists|done]. }
      exact (TKey_avoid (DD := DD) (FD := FD) t (λ R0, R0 = Rt) A Hv Hcc ltac:(by rewrite Hc) HX q Hq HR).
    Qed.

    Lemma inj_sl : InjOn sp (TKey DD t).
    Proof. intros q1 q2 H1 H2. apply sp_inj; [done|by apply TKey_off|by apply TKey_off]. Qed.

    Lemma traces_exist : ∃ tr, IsTrace DD t tr.
    Proof. apply (traces_nonempty (FD := FD)); [done|done|by rewrite Hc]. Qed.

    Theorem trace_subst_loc :
      (∀ tr, IsTrace DD t tr → ∃ tr', IsTrace DD (sl_tree Lsrc Rs Ltgt Rt π' t) tr' ∧ TraceMap sp tr tr') ∧
      (∀ tr', IsTrace DD (sl_tree Lsrc Rs Ltgt Rt π' t) tr' → ∃ tr, IsTrace DD t tr ∧ TraceMap sp tr tr') ∧
      InjOn sp (TKey DD t) ∧
      ∀ q', (W DD (sl_tree Lsrc Rs Ltgt Rt π' t) q' ↔ ∃ q, sp q = q' ∧ W DD t q) ∧
            (W_all DD (sl_tree Lsrc Rs Ltgt Rt π' t) q' ↔ ∃ q, sp q = q' ∧ W_all DD t q) ∧
            (FirstRead DD (sl_tree Lsrc Rs Ltgt Rt π' t) q' ↔ ∃ q, sp q = q' ∧ FirstRead DD t q) ∧
            (MustAgree DD (sl_tree Lsrc Rs Ltgt Rt π' t) q' ↔ ∃ q, sp q = q' ∧ MustAgree DD t q).
    Proof.
      pose proof kc_sl as Hk. pose proof inj_sl as Hi. split_and!.
      - intros tr Ht. by apply (IsTrace_kc_1 DD sp t tr Ht).
      - intros tr' Ht'. by apply (IsTrace_kc_2 DD sp _ tr' Ht').
      - done.
      - intros q'. split_and!.
        + by apply W_kc.
        + apply W_all_kc; [done|done|apply traces_exist].
        + by apply FirstRead_kc.
        + by apply MustAgree_kc.
    Qed.

    (** At every address: the subtree of the substituted tree is the
        substituted subtree, and its traces, [W], [FirstRead] and
        [MustAgree] are the [sp]-images of the original subtree's. *)
    Theorem trace_subst_loc_at p s : subtree_at t p = Some s →
      subtree_at (sl_tree Lsrc Rs Ltgt Rt π' t) p = Some (sl_tree Lsrc Rs Ltgt Rt π' s) ∧ KCorr DD sp s (sl_tree Lsrc Rs Ltgt Rt π' s) ∧
      InjOn sp (TKey DD s) ∧
      (∀ tr, IsTrace DD s tr → ∃ tr', IsTrace DD (sl_tree Lsrc Rs Ltgt Rt π' s) tr' ∧ TraceMap sp tr tr') ∧
      (∀ tr', IsTrace DD (sl_tree Lsrc Rs Ltgt Rt π' s) tr' → ∃ tr, IsTrace DD s tr ∧ TraceMap sp tr tr') ∧
      ∀ q', (W DD (sl_tree Lsrc Rs Ltgt Rt π' s) q' ↔ ∃ q, sp q = q' ∧ W DD s q) ∧
            (FirstRead DD (sl_tree Lsrc Rs Ltgt Rt π' s) q' ↔ ∃ q, sp q = q' ∧ FirstRead DD s q) ∧
            (MustAgree DD (sl_tree Lsrc Rs Ltgt Rt π' s) q' ↔ ∃ q, sp q = q' ∧ MustAgree DD s q).
    Proof.
      intros Hs. assert (Hs' : subtree_at (sl_tree Lsrc Rs Ltgt Rt π' t) p = Some (sl_tree Lsrc Rs Ltgt Rt π' s))
        by (unfold sl_tree; by rewrite subtree_at_tmap, Hs).
      destruct (KCorr_subtree DD sp _ _ p s kc_sl Hs) as (s' & Hs2 & Hk). rewrite Hs' in Hs2. injection Hs2 as <-.
      pose proof (InjOn_subtree DD sp t p s inj_sl Hs) as Hi. split_and!; try done.
      - intros tr Ht. by apply (IsTrace_kc_1 DD sp s tr Ht).
      - intros tr' Ht'. by apply (IsTrace_kc_2 DD sp _ tr' Ht').
      - intros q'. split_and!; [by apply W_kc|by apply FirstRead_kc|by apply MustAgree_kc].
    Qed.
  End tree.
End sl.
