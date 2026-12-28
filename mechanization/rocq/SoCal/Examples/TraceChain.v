(** * D-App trace transport on actual derivations

    - [ex_g_freshen] ([Examples.PendingOut]'s [g], the supply
      [R₅', L₅', y', q'], nonempty): the subtree under the T-LetRegion
      starts its traces with a read of the local region's root [R₅.ε]; in
      the exact Freshen output the same subtree reads [R₅'.ε] — Freshen
      moves the local region. At the root no trace names either: the
      T-LetRegion erased them, and the root's traces and four sets are the
      original's.
    - [ex_case_branches] ([Examples.TraceCase]'s [tasym]: the clauses build
      [Leaf L^R] and call [f [L^R] ()], so one writes [R.ε] and one only
      reads it): under σ_out [L^R ↦ L_f^{R_f}], [W] holds [R_f.ε], [W_all]
      does not, and [MustAgree] holds it through the clauses' asymmetry; at
      the Leaf clause's own address the substituted clause writes [R_f.ε].
    - [ex_h_write_read] ([Examples.ResultRoot]'s [h], called
      at the nonempty output prefix [R_o.(MkBox,1)]): σ_out sends [R.π] to
      [R_o.((MkBox,1) ++ π)]; on every trace of [D₅] the block at index 3
      writes [R_o.(MkBox,1)] and the block at index 4 reads it (the
      original's T-LetLoc-Advance-Field write, then T-LetLoc-Advance-Tags'
      read), as on the body's traces at [R.ε].
    - [ex_k_chain], [ex_k_var_concloc] ([Examples.ArgStage]'s [k], both
      parameters at the one actual location [L_a^{R_a}], the second argument
      the location itself): σ_par sends both parameter roots, [R_x.ε] and
      [R_y.ε], to [R_a.ε], which it fixes — three positions, one image.
      Still [D₅]'s traces are σ_out's images of the body's, and nothing
      writes, first-reads or must agree at the shared position [R_a.ε].
      Argument substitution turns the T-Var leaf of the second parameter
      (address [[1; 0]]) into a T-Concrete-Loc leaf and keeps the first
      ([[0]]) a T-Var leaf: the relation is [SubstLeaf], not equal rule
      labels. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage Traces Results.Traces Results.SimSubst Results.ArgStage
  Results.Weaken Results.Reconstruct RegionMap Results.RegionMap Results.TraceRegion
  Results.TraceMap Results.TraceDom Results.TraceFreshen Results.TraceSubstLoc Results.TraceRelocate Results.TraceChain
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.TraceCase.
From SoCal Require Examples.PendingOut Examples.ResultRoot Examples.ArgStage Examples.Weaken.

Lemma TrKey_TE tr tr' q : TraceEq tr tr' → TrKey tr q ↔ TrKey tr' q.
Proof.
  intros H. apply TraceMap_id_iff in H. rewrite (TrKey_map id tr tr' q H). unfold id. naive_solver.
Qed.

Lemma TE_lookup_read tr tr' i q : TraceEq tr' tr → tr !! i = Some (BRead q) → tr' !! i = Some (BRead q).
Proof.
  intros H Hi. destruct (Forall2_lookup_r _ _ _ _ _ H Hi) as (b & Hb & Heq).
  destruct b as [q'|w]; simpl in Heq; [by subst|done].
Qed.

(** Children of a valid T-Let node, and the rule of a valid value leaf. *)
Lemma let_children DD FD t Θ G Ω x t1 e1 e2 τ Ω' : TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (ELet x t1 e1 e2) τ Ω') →
  ∃ k0 k1, subtree_at t [0] = Some k0 ∧ subtree_at t [1] = Some k1 ∧ TValid DD FD k0 ∧ TValid DD FD k1 ∧
    (∃ G0 Ω0 O0, tconcl k0 = JExp (MkEJ Θ G0 Ω0 e1 t1 O0)) ∧ (∃ G1 Ω1 O1, tconcl k1 = JExp (MkEJ Θ G1 Ω1 e2 τ O1)).
Proof.
  destruct t as [[r J] ks]. intros Hv Hc. unfold tconcl in Hc. simpl in Hc. subst J. destruct G as [Γ Σ C].
  destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; destruct Ω, Ω'; simpl in Hr;
    contradiction).
  apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
  apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & H0 & _). apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & H1 & _).
  exists k0, k1. split_and!; try done; [by do 3 eexists|by do 3 eexists].
Qed.

Lemma val_rule DD FD k Θ G Ω v τ Ω' : TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal v) τ Ω') →
  lrule (rlabel k) = match v with VVar _ => RVar | VLoc _ => RConcLoc end.
Proof.
  destruct k as [[r J] ks]. intros Hv Hc. unfold tconcl in Hc. simpl in Hc. subst J. destruct G as [Γ Σ C].
  destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; destruct Ω, Ω'; simpl in Hr;
    destruct v; contradiction); destruct v; try done; apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr;
    simpl in Hr; destruct Ω, Ω'; simpl in Hr; contradiction.
Qed.

(** ** Freshen at a local region, nonempty supply *)

Module g.
  Import Examples.PendingOut.

  Notation D := (t_body R5 L5 vy vq).
  Notation D1 := (subst_fresh_tree sup_g (tc_G (fun_ctx fd_g)) (body_g R5 L5 vy vq) Θg (t_body R5 L5 vy vq)).

  Notation psg := (zip (regions_of (expr_binders (body_g R5 L5 vy vq))) (regions_of sup_g)).

  Lemma fR_R5 : rfwd psg R5 = R5'.
  Proof. reflexivity. Qed.

  Example ex_g_freshen :
    sup_g ≠ [] ∧ NRegion R5' ∈ sup_g ∧
    (∃ s, subtree_at D [0] = Some s ∧ ∀ tr, IsTrace DD s tr → tr !! 0 = Some (BRead (MkPos R5 []))) ∧
    (∃ s', subtree_at D1 [0] = Some s' ∧ ∀ tr', IsTrace DD s' tr' → tr' !! 0 = Some (BRead (MkPos R5' []))) ∧
    (∀ tr, IsTrace DD D tr → ¬ TrKey tr (MkPos R5 []) ∧ ¬ TrKey tr (MkPos R5' [])) ∧
    (∀ tr', IsTrace DD D1 tr' → ¬ TrKey tr' (MkPos R5 []) ∧ ¬ TrKey tr' (MkPos R5' [])) ∧
    ∀ q, (W DD D1 q ↔ W DD D q) ∧ (W_all DD D1 q ↔ W_all DD D q) ∧ (FirstRead DD D1 q ↔ FirstRead DD D q) ∧
         (MustAgree DD D1 q ↔ MustAgree DD D q).
  Proof.
    destruct (call_fresh_hyps_at DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) (MkAtom 89) (MkRegion 89)
      sup_g fd_g ∅ [t_body R5 L5 vy vq] sb_main_g lookup_g ltac:(by left) eq_refl valid_tfun_g cc_tfun_g picks_g)
      as (_ & k & A0 & N0' & Oc & Hk & Hts & _ & Hbody & Hvk & Hcck & Hck & HA0 & _ & _ & _ & _ & Hgr & Hsc & Hout & Hreg & Hlocs).
    injection Hk as <-.
    pose proof (freshen_moves DD FDg _ Θg _ _ ∅ _ Oc _ _ Θg [] ∅ CHole main_g fd_g sup_g _ Hvk Hcck Hck
      ltac:(by left) Hbody Hgr picks_g (λ _ H, H) Hsc Hout Hreg Hlocs freshen_g) as Hmv.
    destruct (freshen_root DD FDg _ Θg _ _ ∅ _ Oc _ _ Θg [] ∅ CHole main_g fd_g sup_g _ Hvk Hcck Hck
      ltac:(by left) Hbody Hgr picks_g (λ _ H, H) Hsc Hout Hreg Hlocs freshen_g) as (F1 & F2 & F3).
    assert (Hin : jin (tconcl (t_body R5 L5 vy vq)) = Some A0) by (by rewrite Hck).
    assert (Hdom : ∀ tr q, IsTrace DD D tr → TrKey tr q → pos_region q = Rh).
    { intros tr q Ht Hq. destruct (trace_keys_dom _ tr Ht Hvk Hcck A0 Hin q Hq) as [st Hst].
      destruct HA0 as (τR & _ & HA). apply elem_of_dom_2 in Hst.
      rewrite (AEnvEq_dom_eq _ _ HA), dom_singleton_L, elem_of_singleton in Hst. exact Hst. }
    assert (Hs0 : subtree_at D [0] = Some (t_start R5 L5 vy vq)) by reflexivity.
    assert (Hst : ∀ tr, IsTrace DD (t_start R5 L5 vy vq) tr → tr !! 0 = Some (BRead (MkPos R5 []))).
    { intros tr Ht. unfold t_start in Ht. apply IsTrace_prefix_inv in Ht as (tr0 & _ & ->); [done|by left]. }
    split_and!.
    - done.
    - by left.
    - by exists (t_start R5 L5 vy vq).
    - destruct (Hmv [0] _ Hs0) as (s' & Hs' & _ & H2 & _). exists s'. split; [done|].
      intros tr' Ht'. destruct (H2 tr' Ht') as (tr & Ht & He).
      apply (TE_lookup_read (rg_trace (rfwd psg) (rbwd psg) tr)); [done|]. unfold rg_trace. rewrite list_lookup_fmap, (Hst tr Ht). simpl.
      unfold rg_pos. simpl. do 3 f_equal.
    - intros tr Ht. split; intros Hq; apply (Hdom _ _ Ht) in Hq; done.
    - intros tr' Ht'. destruct (F2 tr' Ht') as (tr & Ht & He). split; intros Hq; apply (TrKey_TE _ _ _ He) in Hq;
        apply (Hdom _ _ Ht) in Hq; done.
    - done.
  Qed.
End g.

(** ** Differing case branches under σ_out *)

Section case.
  Local Notation u := (sl_tree Lb Rb Lf Rf [] tasym).

  Lemma tasym_concl : tconcl tasym = JExp (MkEJ Θf Gk (MkAlCtx (Ac Lb) N0 ∅)
    (ECase (VVar vy) [PClause Leaf [] (EData Leaf (lr Lb) []); PClause Node bsN main_f]) tT Ωm).
  Proof. reflexivity. Qed.

  Lemma tasym_sl_hyps : Rb ≠ Rf ∧ TypeAt DD Tree [] Tree ∧ Θf !! Rb = Some Tree ∧ Θf !! Rf = Some Tree ∧
    (∃ f, Ac Lb !! Rb = Some (Started f)) ∧ Ac Lb !! Rf = None.
  Proof. split_and!; [done|constructor|reflexivity|reflexivity|by eexists|reflexivity]. Qed.

  Example ex_case_branches :
    W DD u (MkPos Rf []) ∧ ¬ W_all DD u (MkPos Rf []) ∧ MustAgree DD u (MkPos Rf []) ∧
    W DD (sl_tree Lb Rb Lf Rf [] (cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) []))) (MkPos Rf []) ∧
    subtree_at u [1] = Some (sl_tree Lb Rb Lf Rf [] (cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) []))).
  Proof.
    destruct tasym_sl_hyps as (HRR & HTA & HΘR & HΘR' & HA & HA').
    destruct ex_asym_W as (Hv & Hcc & HW & HWa & _ & HM & _).
    destruct (trace_subst_loc_at DD FDf Lb Rb Lf Rf [] Tree Tree HRR HTA tasym Θf Gk (Ac Lb) N0 ∅ _ tT Ωm Hv Hcc
      tasym_concl HΘR HΘR' HA HA' [] tasym eq_refl) as (_ & Hk & Hi & _).
    assert (Hne : ∃ tr, IsTrace DD tasym tr) by (apply (traces_nonempty (FD := FDf)); [done|done|by rewrite tasym_concl]).
    destruct (kc_at DD (sl_pos Rb Rf []) tasym u pR Hk Hi (W_TKey DD _ _ HW) Hne) as (E1 & E2 & _ & E4).
    assert (Hp : sl_pos Rb Rf [] pR = MkPos Rf []) by (by rewrite sp_R).
    rewrite Hp in E1, E2, E4.
    assert (Hs1 : subtree_at tasym [1] = Some (cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) []))) by reflexivity.
    destruct (trace_subst_loc_at DD FDf Lb Rb Lf Rf [] Tree Tree HRR HTA tasym Θf Gk (Ac Lb) N0 ∅ _ tT Ωm Hv Hcc
      tasym_concl HΘR HΘR' HA HA' [1] _ Hs1) as (Hs1' & _ & _ & _ & _ & HS1).
    split_and!; [by apply E1|by rewrite E2|by apply E4| |done].
    apply (proj2 (proj1 (HS1 (MkPos Rf [])))). exists pR. split; [done|].
    exists trw. split; [|apply writes_trw]. apply IT_pattern; [done|].
    apply (IT_leaf DD (rlabel (bleaf Γc Σc)) []). by right; right; right.
  Qed.
End case.

(** ** A nonempty output prefix, a write followed by a read *)

Module h.
  Import Examples.ResultRoot.

  Notation sph := (sl_pos Rb Ro [κB1]).

  Lemma h1_trace_blocks tr : IsTrace DD h1 tr →
    tr !! 3 = Some (BWrite (λ q, bool_decide (q = pR))) ∧ tr !! 4 = Some (BRead pR).
  Proof.
    intros Ht. unfold h1 in Ht. apply IsTrace_let_inv in Ht as (tr0 & tr1 & H0 & H1 & ->); [|done].
    unfold h1leaf in H0. apply IsTrace_leaf_inv in H0; [|by right; right; right]. subst tr0.
    unfold h2 in H1. apply IsTrace_prefix_inv in H1 as (tr2 & H2 & ->); [|by right; right; left].
    unfold h3 in H2. apply IsTrace_prefix_inv in H2 as (tr3 & _ & ->); [|by right; left].
    done.
  Qed.

  Example ex_h_write_read : ∀ w θ Γ',
    let D3 := rl_tree (par_loc (dapp_sigma ts_h [la; lout]) Rb Ro)
      (sl_tree Lb Rb Lo Ro [κB1] (subst_fresh_tree sup_h (tc_G (fun_ctx fd_h)) e1 Θh h1)) in
    let D5 := stree θ Γ' (wk_tree w D3) in
    sph pR = MkPos Ro [κB1] ∧ sph pRN = MkPos Ro [κB1; κN1] ∧
    (∀ tr5, IsTrace DD D5 tr5 →
      (∃ w', tr5 !! 3 = Some (BWrite w') ∧ w' (MkPos Ro [κB1]) = true) ∧ tr5 !! 4 = Some (BRead (MkPos Ro [κB1]))) ∧
    W DD D5 (MkPos Ro [κB1; κN1]) ∧ FirstRead DD D5 (MkPos Ro [κB1]).
  Proof.
    intros w θ Γ'. cbv zeta.
    destruct (dapp_trace_chain DD FDh Θh [] ∅ CHole vh [la; lout] [VVar va] ts_h [vx] e1 sup_h e1' (MkAtom 120)
      (MkRegion 120) ts_h [vx] e1 Γc Σc ∅ Acall Ncall ∅ (MkLTy Tree lout) (MkAlCtx Acall ∅ (∅ ∪ {[lout]})) _ fd_h ∅ [h1]
      lookup_h form_h eq_refl cons_h picks_h freshen_h valid_tapp_h sb_main_h ok_h agree_h ltac:(by left) eq_refl
      valid_tfun_h cc_tfun_h) as (k & Hk & H).
    injection Hk as <-. cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H5).
    destruct (H5 w θ Γ') as (F5 & B5 & S5).
    assert (Hp : sph pR = MkPos Ro [κB1]) by (by rewrite sp_R).
    assert (HpN : sph pRN = MkPos Ro [κB1; κN1]) by (by rewrite sp_R).
    split_and!; [done|done| | |].
    - intros tr5 Ht5. destruct (B5 tr5 Ht5) as (tr & Ht & Hm). destruct (h1_trace_blocks tr Ht) as [H3 H4]. split.
      + destruct (Forall2_lookup_l _ _ _ _ _ Hm H3) as ([q|w'] & Hb & Hbm); [done|]. exists w'. split; [done|].
        simpl in Hbm. apply Hbm. exists pR. split; [by apply bool_decide_eq_true|done].
      + destruct (Forall2_lookup_l _ _ _ _ _ Hm H4) as ([q|w'] & Hb & Hbm); [|done]. simpl in Hbm. by rewrite Hb, Hbm.
    - destruct (S5 (MkPos Ro [κB1; κN1])) as (HW & _). apply HW. exists pRN. split; [done|].
      destruct (traces_nonempty (DD := DD) (FD := FDh) h1 valid_h1 cc_h1 I) as (tr & Ht).
      exists tr. split; [done|]. apply writes_iff.
      unfold h1 in Ht. apply IsTrace_let_inv in Ht as (tr0 & tr1 & H0 & H1 & ->); [|done].
      unfold h1leaf in H0. apply IsTrace_leaf_inv in H0; [|by right; right; right]. subst tr0.
      unfold h2 in H1. apply IsTrace_prefix_inv in H1 as (tr2 & H2 & ->); [|by right; right; left].
      unfold h3 in H2. apply IsTrace_prefix_inv in H2 as (tr3 & _ & ->); [|by right; left].
      eexists. split; [apply elem_of_app; right; apply elem_of_app; right; apply elem_of_app; left; right; left|].
      simpl. unfold desc_set. apply bool_decide_eq_true. split; [done|]. by apply DescAt_root_Tree_h; right.
    - destruct (S5 (MkPos Ro [κB1])) as (_ & _ & HF & _). apply HF. exists pR. split; [done|].
      destruct (traces_nonempty (DD := DD) (FD := FDh) h1 valid_h1 cc_h1 I) as (tr & Ht).
      exists tr. split; [done|].
      unfold h1 in Ht. apply IsTrace_let_inv in Ht as (tr0 & tr1 & H0 & H1 & ->); [|done].
      unfold h1leaf in H0. apply IsTrace_leaf_inv in H0; [|by right; right; right]. subst tr0.
      unfold h2 in H1. apply IsTrace_prefix_inv in H1 as (tr2 & H2 & ->); [|by right; right; left].
      unfold first_read. rewrite !kproj_app. unfold kproj. simpl.
      assert (Hd : desc_set DD Θh pRN pR = false).
      { unfold desc_set. apply bool_decide_eq_false. intros [_ (τR & Hτ & τ & πc & Hta & _ & Hq)].
        simpl in Hq. discriminate. }
      rewrite ?Hd. simpl. rewrite ?decide_True; done.
  Qed.
End h.

(** ** Shared actual regions, a non-injective σ_par, and Var to Concrete-Loc *)

Module k.
  Import Examples.ArgStage Examples.Weaken.

  Notation σk := (dapp_sigma ts_k [la2; la2; lo2]).
  Notation spk := (sl_pos Rf2 Ro2 []).

  Lemma kbody_traces tr : IsTrace DD kbody tr ↔ tr = own_block DD (rlabel kleaf).
  Proof.
    split.
    - intros Ht. unfold kbody in Ht. apply IsTrace_let_inv in Ht as (tr0 & tr1 & H0 & H1 & ->); [|done].
      apply IsTrace_leaf_inv in H0; [|by left]. subst tr0.
      unfold klet2 in H1. apply IsTrace_let_inv in H1 as (tr2 & tr3 & H2 & H3 & ->); [|done].
      apply IsTrace_leaf_inv in H2; [|by left]. unfold kleaf in H3. apply IsTrace_leaf_inv in H3; [|by right; right; right].
      by subst.
    - intros ->. change (own_block DD (rlabel kleaf)) with ([] ++ ([] ++ own_block DD (rlabel kleaf))).
      apply IT_let; [done|apply IT_leaf; by left|]. apply IT_let; [done|apply IT_leaf; by left|].
      apply IT_leaf. by right; right; right.
  Qed.

  Lemma desc_Rf2 q : desc_set DD Θk (MkPos Rf2 []) q = true ↔ q = MkPos Rf2 [] ∨ q = MkPos Rf2 [κN1].
  Proof.
    destruct q as [Rq π]. unfold desc_set. rewrite bool_decide_eq_true. simpl. split.
    - intros (-> & τR & HτR & τ & πc & Hta & Hp & ->). simpl in HτR. injection HτR as <-.
      inversion Hta; subst. apply paths_Tree in Hp as [->| ->]; [by left|by right].
    - intros Hq. split; [by destruct Hq as [[= ->]|[= ->]]|]. exists Tree. split; [done|].
      exists Tree, π. split_and!; [apply TypeAt_nil| |done]. apply paths_Tree.
      destruct Hq as [[= _ ->]|[= _ ->]]; [by left|by right].
  Qed.

  Example ex_k_chain : ∀ w θ Γ',
    let D3 := rl_tree (par_loc σk Rf2 Ro2)
      (sl_tree Lf2 Rf2 Lo2 Ro2 [] (subst_fresh_tree sup_k (tc_G (fun_ctx fd_k)) (body_k z1 z2) Θk kbody)) in
    let D5 := stree θ Γ' (wk_tree w D3) in
    (* σ_par sends both parameter roots to the shared actual position, which it fixes *)
    par_pos σk Rf2 (MkPos Rx2 []) = MkPos Ra2 [] ∧ par_pos σk Rf2 (MkPos Ry2 []) = MkPos Ra2 [] ∧
    par_pos σk Rf2 (MkPos Ra2 []) = MkPos Ra2 [] ∧
    (* every trace of D₅ is the σ_out image of the body's one trace *)
    (∀ tr5, IsTrace DD D5 tr5 → TraceMap spk (own_block DD (rlabel kleaf)) tr5) ∧
    W DD D5 (MkPos Ro2 []) ∧ W DD D5 (MkPos Ro2 [κN1]) ∧ W_all DD D5 (MkPos Ro2 []) ∧
    FirstRead DD D5 (MkPos Ro2 []) ∧ MustAgree DD D5 (MkPos Ro2 []) ∧
    (* nothing at the shared position *)
    ¬ W DD D5 (MkPos Ra2 []) ∧ ¬ FirstRead DD D5 (MkPos Ra2 []) ∧ ¬ MustAgree DD D5 (MkPos Ra2 []).
  Proof.
    intros w θ Γ'. cbv zeta.
    destruct (dapp_trace_chain DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VVar va2; VLoc la2] ts_k [x1; x2] (body_k z1 z2)
      sup_k (body_k z1' z2') (MkAtom 130) (MkRegion 130) ts_k [x1; x2] (body_k z1 z2) Γck Σck ∅ Ack Nck ∅
      (MkLTy Tree lo2) (MkAlCtx Ack ∅ (∅ ∪ {[lo2]})) _ fd_k ∅ [kbody]
      lookup_k form_k eq_refl cons_k picks_k freshen_k valid_tapp_k sb_main_k ok_k agree_k ltac:(by left) eq_refl
      valid_tfun_k cc_tfun_k) as (k & Hk & H).
    injection Hk as <-. cbv zeta in H. destruct H as (_ & _ & _ & _ & Kk & Mk & _ & _ & _ & _ & H5).
    destruct (H5 w θ Γ') as (F5 & B5 & S5).
    assert (Hw : ∀ q, writes q (own_block DD (rlabel kleaf)) ↔ q = MkPos Rf2 [] ∨ q = MkPos Rf2 [κN1]).
    { intros q. rewrite writes_iff. split.
      - intros (w' & [Hw|[Hw|Hw]]%elem_of_list_In & Hq); try done. injection Hw as <-. by apply desc_Rf2.
      - intros Hq. eexists. split; [apply elem_of_list_In; right; left; reflexivity|]. by apply desc_Rf2. }
    assert (HWk : ∀ q, W DD kbody q ↔ q = MkPos Rf2 [] ∨ q = MkPos Rf2 [κN1]).
    { intros q. split.
      - intros (tr & Ht & Hq). apply kbody_traces in Ht as ->. by apply Hw.
      - intros Hq. exists (own_block DD (rlabel kleaf)). split; [by apply kbody_traces|by apply Hw]. }
    assert (Hoff : ∀ q, pos_region q = Rf2 → spk q ≠ MkPos Ra2 []).
    { intros [Rq π] Hr. simpl in Hr. subst Rq. by rewrite sp_R. }
    split_and!; try reflexivity.
    - intros tr5 Ht5. destruct (B5 tr5 Ht5) as (tr & Ht & Hm). by apply kbody_traces in Ht as <-.
    - apply (proj1 (S5 _)). exists (MkPos Rf2 []). split; [by rewrite sp_R|]. apply HWk. by left.
    - apply (proj1 (S5 _)). exists (MkPos Rf2 [κN1]). split; [by rewrite sp_R|]. apply HWk. by right.
    - apply (proj1 (proj2 (S5 _))). exists (MkPos Rf2 []). split; [by rewrite sp_R|].
      intros tr Ht. apply kbody_traces in Ht as ->. apply Hw. by left.
    - apply (proj1 (proj2 (proj2 (S5 _)))). exists (MkPos Rf2 []). split; [by rewrite sp_R|].
      exists (own_block DD (rlabel kleaf)). split; [by apply kbody_traces|]. unfold first_read, kproj. simpl.
      rewrite ?decide_True; done.
    - apply (proj2 (proj2 (proj2 (S5 _)))). exists (MkPos Rf2 []). split; [by rewrite sp_R|].
      assert (Hnw : ∀ j, ¬ W DD (leaf RVar j) (MkPos Rf2 [])).
      { intros j (tr & Ht & Hq). apply IsTrace_leaf_inv in Ht as ->; [|by left].
        by apply writes_iff in Hq as (? & ?%elem_of_nil & _). }
      unfold kbody. cbn [MustAgree]. simpl. right. split.
      + eexists. split; [reflexivity|]. unfold klet2. cbn [MustAgree]. simpl. right. split.
        * eexists. split; [reflexivity|]. unfold kleaf. simpl. unfold OwnRead. simpl. by left.
        * eexists. split; [reflexivity|]. apply Hnw.
      + eexists. split; [reflexivity|]. apply Hnw.
    - intros Hq. apply (proj1 (S5 _)) in Hq as (q & Hq & Hwq). apply (Hoff q); [|done].
      apply (Kk (own_block DD (rlabel kleaf))); [by apply kbody_traces|]. apply writes_key. destruct Hwq as (tr & Ht & Hw').
      by apply kbody_traces in Ht as <-.
    - intros Hq. apply (proj1 (proj2 (proj2 (S5 _)))) in Hq as (q & Hq & (tr & Ht & Hf)). apply (Hoff q); [|done].
      apply (Kk tr); [done|]. by apply first_read_key.
    - intros Hq. apply (proj2 (proj2 (proj2 (S5 _)))) in Hq as (q & Hq & Hm). apply (Hoff q); [|done]. by apply Mk.
  Qed.
  Notation D3k := (rl_tree (par_loc σk Rf2 Ro2)
      (sl_tree Lf2 Rf2 Lo2 Ro2 [] (subst_fresh_tree sup_k (tc_G (fun_ctx fd_k)) (body_k z1 z2) Θk kbody))).
  Notation wk' := (MkWk ∅ Σk' Ck' Uk').

  Example ex_k_var_concloc :
    rtree_rel (SubstLeaf DD) (wk_tree wk' D3k) (stree θk Γk' (wk_tree wk' D3k)) ∧
    (∃ a3 a4 a5, label_at D3k [1; 0] = Some a3 ∧ label_at (wk_tree wk' D3k) [1; 0] = Some a4 ∧
       label_at (stree θk Γk' (wk_tree wk' D3k)) [1; 0] = Some a5 ∧
       lrule a3 = RVar ∧ lrule a4 = RVar ∧ lrule a5 = RConcLoc ∧ own_block DD a4 = [] ∧ own_block DD a5 = []) ∧
    (∃ a4 a5, label_at (wk_tree wk' D3k) [0] = Some a4 ∧ label_at (stree θk Γk' (wk_tree wk' D3k)) [0] = Some a5 ∧
       lrule a4 = RVar ∧ lrule a5 = RVar).
  Proof.
    (* D₃: valid, at the location-substituted body *)
    destruct (call_stage_dapp DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VVar va2; VLoc la2] ts_k [x1; x2] (body_k z1 z2)
      sup_k (body_k z1' z2') (MkAtom 130) (MkRegion 130) ts_k [x1; x2] (body_k z1 z2) Γck Σck ∅ Ack Nck ∅
      (MkLTy Tree lo2) (MkAlCtx Ack ∅ (∅ ∪ {[lo2]})) _ fd_k ∅ [kbody]
      lookup_k form_k eq_refl cons_k picks_k freshen_k valid_tapp_k sb_main_k ok_k agree_k ltac:(by left) eq_refl
      valid_tfun_k cc_tfun_k) as (_ & _ & _ & k & A2 & N0 & Ω2 & _ & Hk & _ & _ & _ & H).
    injection Hk as <-. cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HD3v & _ & HD3c).
    (* D₅: valid, at the step's reduct *)
    pose proof (reconstruct_dapp DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VVar va2; VLoc la2] ts_k [x1; x2] (body_k z1 z2)
      sup_k (body_k z1' z2') θk (MkAtom 130) (MkRegion 130) ts_k [x1; x2] (body_k z1 z2) Γk' Σk' Ck' Ack Nck Uk'
      (MkLTy Tree lo2) (MkAlCtx Ack ∅ (Uk' ∪ {[lo2]})) _ fd_k ∅ [kbody]
      lookup_k form_k eq_refl cons_k picks_k freshen_k vec_subst_k valid_tapp_k' sb_main_k ok_k agree_k
      ltac:(by left) eq_refl valid_tfun_k cc_tfun_k) as H.
    destruct H as (k & A2' & N0' & Ω2' & Hk & _ & _ & H).
    - intros z s Hz. unfold Γk' in Hz. apply lookup_singleton_Some in Hz as [_ <-]. unfold Σk'. simpl. set_solver.
    - intros n Hn. assert (Hb : expr_binders (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2')) = [NVar z1'; NVar z2'])
        by reflexivity. rewrite Hb in Hn.
      assert (Hv : ∃ z, n = NVar z).
      { apply elem_of_cons in Hn as [->|Hn]; [by eexists|]. apply elem_of_list_singleton in Hn as ->. by eexists. }
      destruct Hv as [z ->]. split_and!.
      + intros Hin. apply elem_of_locset_names in Hin as (l & _ & Hl). by apply loc_names_no_var in Hl.
      + intros Hin. apply elem_of_cenv_names in Hin as (l & le & _ & [Hl|Hl]);
          [by apply loc_names_no_var in Hl|by apply locexpr_names_no_var in Hl].
      + intros Hin. apply elem_of_locset_names in Hin as (l & _ & Hl). by apply loc_names_no_var in Hl.
    - injection Hk as <-. cbv zeta in H. destruct H as (HD5v & _ & HD5c).
      + intros l Hl Hc. unfold Uk' in Hl. apply elem_of_singleton in Hl as ->. revert Hc. by_decide.
      + apply CRootOK_inert, Ck'_inert.
      + (* the subjects *)
        assert (HS3 : dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2') =
          ELet z1' (ls_lty σk (MkLTy P lx2)) (EVal (VVar x1)) (ELet z2' (ls_lty σk (MkLTy P ly2)) (EVal (VVar x2))
            (EData Leaf (ls_loc σk lf2) []))) by reflexivity.
        assert (HS5 : vsub θk (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2')) =
          ELet z1' (ls_lty σk (MkLTy P lx2)) (EVal (VVar va2)) (ELet z2' (ls_lty σk (MkLTy P ly2)) (EVal (VLoc la2))
            (EData Leaf (ls_loc σk lf2) []))) by reflexivity.
        rewrite HS3 in HD3c. rewrite HS5 in HD5c.
        destruct (let_children _ _ _ _ _ _ _ _ _ _ _ _ HD3v HD3c) as (a0 & a1 & Ha0 & Ha1 & Hva0 & Hva1 & (? & ? & ? & Hc0) & (? & ? & ? & Hc1)).
        destruct (let_children _ _ _ _ _ _ _ _ _ _ _ _ Hva1 Hc1) as (b0 & _ & Hb0 & _ & Hvb0 & _ & (? & ? & ? & Hcb0) & _).
        destruct (let_children _ _ _ _ _ _ _ _ _ _ _ _ HD5v HD5c) as (c0 & c1 & Hc0' & Hc1' & Hvc0 & Hvc1 & (? & ? & ? & Hcc0) & (? & ? & ? & Hcc1)).
        destruct (let_children _ _ _ _ _ _ _ _ _ _ _ _ Hvc1 Hcc1) as (d0 & _ & Hd0 & _ & Hvd0 & _ & (? & ? & ? & Hcd0) & _).
        pose proof (val_rule _ _ _ _ _ _ _ _ _ Hva0 Hc0) as Ra0. pose proof (val_rule _ _ _ _ _ _ _ _ _ Hvb0 Hcb0) as Rb0.
        pose proof (val_rule _ _ _ _ _ _ _ _ _ Hvc0 Hcc0) as Rc0. pose proof (val_rule _ _ _ _ _ _ _ _ _ Hvd0 Hcd0) as Rd0.
        simpl in Ra0, Rb0, Rc0, Rd0.
        assert (Ha1' : subtree_at D3k [1] = Some a1) by exact Ha1.
        assert (Ha0' : subtree_at D3k [0] = Some a0) by exact Ha0.
        assert (Hc1'' : subtree_at (stree θk Γk' (wk_tree wk' D3k)) [1] = Some c1) by exact Hc1'.
        assert (Hc0'' : subtree_at (stree θk Γk' (wk_tree wk' D3k)) [0] = Some c0) by exact Hc0'.
        assert (Hs10 : subtree_at D3k [1; 0] = Some b0)
          by (change [1; 0] with ([1] ++ [0]); rewrite subtree_at_app, Ha1'; exact Hb0).
        assert (Hs10' : subtree_at (stree θk Γk' (wk_tree wk' D3k)) [1; 0] = Some d0)
          by (change [1; 0] with ([1] ++ [0]); rewrite subtree_at_app, Hc1''; exact Hd0).
        split_and!.
        * apply stree_rel.
        * destruct b0 as [[rb jb] kb], d0 as [[rd jd] kd]. cbn [rlabel lrule] in Rb0, Rd0. subst rb rd.
          exists (MkTLabel RVar jb), (wk_lab wk' (MkTLabel RVar jb)), (MkTLabel RConcLoc jd). unfold label_at.
          rewrite Hs10'. unfold wk_tree. rewrite subtree_at_tmap, Hs10. cbn [fmap option_fmap option_map tmap rlabel].
          split_and!; reflexivity.
        * destruct a0 as [[ra ja] ka], c0 as [[rc jc] kc]. cbn [rlabel lrule] in Ra0, Rc0. subst ra rc.
          exists (wk_lab wk' (MkTLabel RVar ja)), (MkTLabel RVar jc). unfold label_at. rewrite Hc0''. unfold wk_tree.
          rewrite subtree_at_tmap, Ha0'. cbn [fmap option_fmap option_map tmap rlabel].
          split_and!; reflexivity.
  Qed.
End k.
