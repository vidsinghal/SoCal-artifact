(** * Region support of every judgment, without the declarations

    [tree_regions_j]: the regions every node's own judgment names (its
    subject, inputs, result, outputs, and a clause's scrutinee type) are
    names of the root's subject or inputs ([RIn []]: the declarations'
    disjunct is empty). [SoCal.Results.RegionSupport.tree_regions] also
    covers rule data, and T-App's datum (the declaration) brings in the
    declarations' names; the judgments never do. The proof is that of
    [tree_regions] with the rule-data cases removed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Admission Coherent
  Results.Coherent Results.AllocDomain Results.Inversion Results.OutputAtoms RegionMap Results.RegionMap
  Results.Rename Results.RegionSupport.

Section regions.
  Context {DD : Decls} {FD : list FunDecl}.

  Definition RegsAtJ (t : rtree TLabel) : Prop :=
    ∀ p lab R, label_at t p = Some lab → JNOcc (lconcl lab) (NRegion R) → RIn [] (tconcl t) R.

  Lemma regsj_node lab ks :
    (∀ R, JNOcc (lconcl lab) (NRegion R) → RIn [] (lconcl lab) R) →
    (∀ i k R, ks !! i = Some k → RIn [] (tconcl k) R → RIn [] (lconcl lab) R) →
    Forall RegsAtJ ks → RegsAtJ (RNode lab ks).
  Proof.
    intros Hown Hch Hks [|i p] lab' R Hl Ho.
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. by apply Hown.
    - unfold label_at in Hl. rewrite subtree_at_cons in Hl. simpl in Hl.
      destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hl.
      apply (Hch i k R Hk). rewrite Forall_forall in Hks. apply (Hks k ltac:(by eapply elem_of_list_lookup_2) p lab');
        [|done]. unfold label_at. by destruct (subtree_at k p).
  Qed.

  Lemma regsj_root k R : RegsAtJ k → JNOcc (tconcl k) (NRegion R) → RIn [] (tconcl k) R.
  Proof. intros H Ho. apply (H [] (rlabel k)); [by destruct k|]. by rewrite tconcl_rlabel'. Qed.

  Lemma outj_root k Θ G Ω e t Ω' R : RegsAtJ k → tconcl k = JExp (MkEJ Θ G Ω e t Ω') →
    OutOcc Ω' (NRegion R) ∨ NRegion R ∈ lty_names t → RIn [] (tconcl k) R.
  Proof.
    intros H Hc Ho. apply regsj_root; [done|]. rewrite Hc. simpl. destruct Ho; [by do 3 right|by right; right; left].
  Qed.

  Lemma outj_root_pat k Θ s G Ω p t Ω' R : RegsAtJ k → tconcl k = JPat (MkPJ Θ s G Ω p t Ω') →
    OutOcc Ω' (NRegion R) ∨ NRegion R ∈ lty_names t → RIn [] (tconcl k) R.
  Proof.
    intros H Hc Ho. apply regsj_root; [done|]. rewrite Hc. simpl. destruct Ho; [by do 4 right|by do 3 right; left].
  Qed.

  Theorem tree_regions_j t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → RegsAtJ t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    pose proof Hv as Hv'. apply TValid_node in Hv' as [_ Hks].
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → RegsAtJ k).
    { intros i k Hk He. rewrite Forall_forall in IH, Hks.
      apply IH; [by eapply elem_of_list_lookup_2|by apply Hks; eapply elem_of_list_lookup_2|
        by eapply ClauseComplete_child|done]. }
    pose proof (TValid_shape _ _ Hv) as Hs.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      apply adequacy_Var in Hv as [Hr ->]. destruct j as [Θ [Γ Σ C] Ω e t Ω']. simpl in *.
      destruct e as [[x|]| | | | | |]; try done. destruct Hr as (Hx & _ & _ & HΩ).
      apply regsj_node; [|intros i k R Hk; done|constructor].
      intros R [Hn|[Hn|[Hn|Hn]]]; simpl in *; try done.
      + by left.
      + by right; left.
      + right; left. left. simpl. apply elem_of_tenv_names. exists x, t. by split; [|right].
      + right; left. apply static_cases. do 3 right. by eapply OutOcc_proper.
    - (* T-Concrete-Loc *)
      apply adequacy_ConcLoc in Hv as [Hr ->]. destruct j as [Θ [Γ Σ C] Ω e t Ω']. simpl in *.
      destruct e as [[|l]| | | | | |]; try done. destruct Hr as (Hl & _ & _ & HΩ).
      apply regsj_node; [|intros i k R Hk; done|constructor].
      intros R [Hn|[Hn|[Hn|Hn]]]; simpl in *; try done.
      + by left.
      + by right; left.
      + left. unfold lty_names in Hn. by rewrite Hl in Hn.
      + right; left. apply static_cases. do 3 right. by eapply OutOcc_proper.
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & G & Ω & f & locs & args & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_App in Hv2 as (Hr & Hlen & Hk).
      destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
      destruct Hr as (HFL & _ & _ & _ & _ & _ & Hloc & _ & _ & _ & _ & _ & HA & HN & HU).
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U'))).
      assert (Hlocs : ∀ R, NRegion R ∈ lty_names t → RIn [] J R).
      { intros R H. left. simpl. apply elem_of_cons. right. apply elem_of_app. left. apply elem_of_list_join.
        exists (loc_names (lty_loc t)). split; [done|]. apply elem_of_list_fmap_1. by eapply elem_of_list_lookup_2. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * by apply Hlocs.
        * destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
          -- right; left. apply static_cases. do 3 right. left. simpl. by apply (AEnvOcc_proper _ _ _ HA).
          -- apply region_locset in Hn as (y & Hy & <-). apply HN in Hy as [Hy _].
             right; left. apply static_cases. do 3 right. right; left. simpl. apply region_locset. by exists y.
          -- apply region_locset in Hn as (y & Hy & <-). rewrite HU in Hy.
             apply elem_of_union in Hy as [Hy|Hy%elem_of_singleton].
             ++ right; left. apply static_cases. do 3 right. right; right. simpl. apply region_locset. by exists y.
             ++ subst y. apply Hlocs. unfold lty_names. by apply region_loc_names.
      + intros i k R Hki Hin. destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hv0 Hki) as (_ & a & l' & _ & _ & Hp).
        apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & _).
        rewrite Hc0 in Hin. destruct Hin as [Hn|[Hn|Hn]].
        -- left. simpl. apply elem_of_cons. right. apply elem_of_app. right.
           by apply (val_names_args_reg v); [eapply elem_of_list_lookup_2|].
        -- right; left. eapply StaticOcc_same; [|exact Hn]. split_and!; simpl; [by symmetry|done|done].
        -- by right; right.
      + rewrite Forall_forall. intros k Hkin. destruct (elem_of_list_lookup_1 _ _ Hkin) as [i Hi].
        destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hv0 Hi) as (_ & a & l' & _ & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc & _).
        apply (IHk i k Hi). by rewrite Hc.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Data in Hv2 as (Hr & Hlen & Hk).
      destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
      destruct Hr as (Hl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & HN & HU).
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U'))).
      assert (Hsub : ∀ R, R = pos_region (loc_pos l) → RIn [] J R).
      { intros R ->. left. simpl. apply elem_of_cons. right. by left. }
      assert (Hval : ∀ i k, ks !! i = Some k → ∃ v Ac Oc t', args !! i = Some v ∧
                tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ac (EVal v) t' Oc) ∧ AlCtxEq Ac (MkAlCtx A N U)).
      { intros i k Hki. destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hv0 Hki) as (_ & H1 & H2). destruct (decide (i < num_factored τs (lty_ty t))) as [Hm|Hm].
        - destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & O & Hc & <- & HA0 & <- & <- & _).
          exists v, (MkAlCtx A0 N U), O. eexists. split_and!; [done|exact Hc|]. split_and!; simpl; [by symmetry|done|done].
        - destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & O & Hc & <- & HA0 & <- & <- & _).
          exists v, (MkAlCtx A0 N U), O. eexists. split_and!; [done|exact Hc|]. split_and!; simpl; [by symmetry|done|done]. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * unfold lty_names in Hn. rewrite Hl in Hn. apply region_loc_names in Hn. by apply Hsub.
        * destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
          -- destruct (optrel_desc_occ_g (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA Hn) as [Heq|Hn']; [discriminate|].
             right; left. apply static_cases. do 3 right. by left.
          -- apply region_locset in Hn as (y & Hy & <-). apply HN in Hy as (Hy & _).
             right; left. apply static_cases. do 3 right. right; left. simpl. apply region_locset. by exists y.
          -- apply region_locset in Hn as (y & Hy & <-). apply HU in Hy as [(Hy & _)| ->]; [|by apply Hsub].
             right; left. apply static_cases. do 3 right. right; right. simpl. apply region_locset. by exists y.
      + intros i k R Hki Hin. destruct (Hval i k Hki) as (v & Ac & Oc & t' & Hvi & Hc & HΩ). rewrite Hc in Hin.
        destruct Hin as [Hn|[Hn|Hn]].
        * left. simpl. do 2 apply elem_of_list_further.
          by apply (val_names_args_reg v); [eapply elem_of_list_lookup_2|].
        * right; left. by eapply StaticOcc_same.
        * by right; right.
      + rewrite Forall_forall. intros k Hkin. destruct (elem_of_list_lookup_1 _ _ Hkin) as [i Hi].
        destruct (Hval i k Hi) as (v & Ac & Oc & t' & _ & Hc & _). apply (IHk i k Hi). by rewrite Hc.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Let in Hv2 as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & <- & HA0 & <- & <- & HO0).
      apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & E1 & <- & HA1 & HN1 & HU1 & HO1).
      pose proof (IHk 0 k0 eq_refl ltac:(by rewrite E0)) as R0.
      pose proof (IHk 1 k1 eq_refl ltac:(by rewrite E1)) as R1.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) t Ω')).
      assert (Ci0 : ∀ R, RIn [] (tconcl k0) R → RIn [] J R).
      { intros R Hin. rewrite E0 in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - right; left. apply (StaticOcc_same _ _ (MkAlCtx A0 (ac_N Ω) (ac_U Ω))); [|done]. destruct Ω.
          split_and!; simpl in *; [by symmetry|done|done].
        - by right; right. }
      assert (Mid : ∀ R, OutOcc mid (NRegion R) → RIn [] J R).
      { intros R H. apply Ci0. apply (outj_root k0 _ _ _ _ _ _ _ R0 E0). left. eapply OutOcc_proper; [|exact H]. by symmetry. }
      assert (Ci1 : ∀ R, RIn [] (tconcl k1) R → RIn [] J R).
      { intros R Hin. rewrite E1 in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - apply static_cases in Hn as [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
          + apply tenv_names_insert in Hn as [Hn|[Hn|Hn]]; [discriminate|left; simpl; set_solver|].
            right; left. apply static_cases. by left.
          + apply region_locset in Hn as (y & Hy & <-). apply elem_of_union in Hy as [Hy|Hy%elem_of_singleton].
            * right; left. apply static_cases. right; left. simpl. apply region_locset. by exists y.
            * subst y. left. simpl. set_solver.
          + right; left. apply static_cases. by right; right; left.
          + apply Mid. destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
            * left. by apply (AEnvOcc_proper _ _ _ (symmetry HA1)).
            * right; left. by rewrite HN1.
            * right; right. by rewrite HU1.
        - by right; right. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci1. apply (outj_root k1 _ _ _ _ _ _ _ R1 E1). by right.
        * apply Ci1. apply (outj_root k1 _ _ _ _ _ _ _ R1 E1). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
      + intros [|[|i]] k R Hki Hin; simpl in Hki; try done; injection Hki as <-; [by apply Ci0|by apply Ci1].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Pattern in Hv2 as (Hrp & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω')).
      assert (Ci : ∀ R, RIn [] (tconcl k) R → RIn [] J R).
      { intros R Hin. rewrite Ek in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. apply elem_of_app. by right.
        - apply static_cases in Hn as [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
          + apply tenv_names_bind_vars in Hn as [Hn|(b & Hb & [Hn|Hn])]; [right; left; apply static_cases; by left|discriminate|].
            left. by eapply elem_of_pat_names_binder.
          + unfold bind_locs in Hn. apply region_locset in Hn as (y & Hy & <-).
            apply elem_of_union in Hy as [Hy|(b & -> & Hb)%elem_of_list_to_set%elem_of_list_fmap].
            * right; left. apply static_cases. right; left. simpl. apply region_locset. by exists y.
            * left. eapply elem_of_pat_names_binder; [done|]. unfold lty_names. by apply region_loc_names.
          + right; left. apply static_cases. by right; right; left.
          + right; left. apply static_cases. do 3 right. eapply (OutOcc_proper (MkAlCtx Ak (ac_N Ω) (ac_U Ω))); [|exact Hn].
            destruct Ω. split_and!; simpl; [by symmetry|done|done].
        - by do 3 right. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|[Hn|Hn]]]]; simpl in Hn.
        * by left.
        * by right; left.
        * by right; right; left.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-Case *)
      destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Case in Hv2 as (Hrc & Hlen & (k0 & Hk0 & Hv0 & H0) & Hcl).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & <- & HA0 & <- & <- & HO0).
      pose proof (IHk 0 k0 Hk0 ltac:(by rewrite E0)) as R0.
      set (J := JExp (MkEJ Θ G Ω (ECase v pats) t Ω')).
      assert (Ci0 : ∀ R, RIn [] (tconcl k0) R → RIn [] J R).
      { intros R Hin. rewrite E0 in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - right; left. apply (StaticOcc_same _ _ (MkAlCtx A0 (ac_N Ω) (ac_U Ω))); [|done]. destruct Ω.
          split_and!; simpl in *; [by symmetry|done|done].
        - by right; right. }
      assert (Sin : ∀ R, NRegion R ∈ lty_names s → RIn [] J R).
      { intros R H. apply Ci0. apply (outj_root k0 _ _ _ _ _ _ _ R0 E0). by right. }
      assert (Ccl : ∀ i p k, pats !! i = Some p → ks !! S i = Some k →
                ∃ Ac Oc, tconcl k = JPat (MkPJ Θ s G Ac p t Oc) ∧ AlCtxEq Oc Ω' ∧
                  ∀ R, RIn [] (tconcl k) R → RIn [] J R).
      { intros i p k Hp Hk. destruct (Hcl i p k Hp Hk) as [Hvk Hpp].
        apply PatPrem_inv in Hpp as (G1 & A1 & N1 & U1 & O1 & E1 & <- & HA1 & <- & <- & HO1).
        exists (MkAlCtx A1 (ac_N Ω) (ac_U Ω)), O1. split_and!; [done|by symmetry|].
        intros R Hin. rewrite E1 in Hin. destruct Hin as [Hn|[Hn|[Hn|Hn]]].
        - left. by eapply elem_of_case_names.
        - right; left. apply (StaticOcc_same _ _ (MkAlCtx A1 (ac_N Ω) (ac_U Ω))); [|done]. destruct Ω.
          split_and!; simpl in *; [by symmetry|done|done].
        - by apply Sin.
        - by right; right. }
      pose proof (proj1 (ClauseComplete_node _ _) Hcc) as [Hn1 _]. specialize (Hn1 (length pats) eq_refl).
      destruct (lookup_lt_is_Some_2 pats 0) as [p0 Hp0]; [lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [lia|].
      destruct (Ccl 0 p0 k1 Hp0 Hk1) as (Ac & Oc & E1 & HOc & Ci1).
      pose proof (IHk 1 k1 Hk1 ltac:(by rewrite E1)) as R1.
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci1. apply (outj_root_pat k1 _ _ _ _ _ _ _ R R1 E1). by right.
        * apply Ci1. apply (outj_root_pat k1 _ _ _ _ _ _ _ R R1 E1). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
      + intros [|i] k R Hki Hin; [rewrite Hk0 in Hki; injection Hki as <-; by apply Ci0|].
        destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hki; lia|].
        destruct (Ccl i p k Hp Hki) as (? & ? & _ & _ & Ci). by apply Ci.
      + rewrite Forall_forall. intros k Hkin. destruct (elem_of_list_lookup_1 _ _ Hkin) as [[|i] Hi].
        * rewrite Hk0 in Hi. injection Hi as <-. exact R0.
        * destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hi; lia|].
          destruct (Ccl i p k Hp Hi) as (? & ? & Ec & _ & _). apply (IHk (S i) k Hi). by rewrite Ec.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R0 & τ & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Start in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & HNk & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R0 τ) e) t Ω')).
      assert (Ci : ∀ R, RIn [] (tconcl k) R → RIn [] J R).
      { intros R Hin. rewrite Ek in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - apply static_cases in Hn as [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
          + right; left. apply static_cases. by left.
          + right; left. apply static_cases. by right; left.
          + apply cenv_names_insert in Hn as [Hn|[Hn|Hn]]; [left; simpl; set_solver|left; simpl; set_solver|].
            right; left. apply static_cases. by right; right; left.
          + destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
              destruct (a_start DD Θ A R0 (loc_atom l)) as [A0|] eqn:Es; [|done]. simpl in HAk.
              apply (AEnvOcc_proper _ _ _ (symmetry HAk)) in Hn.
              apply (a_start_occ (DD := DD) (Θ := Θ) A R0 (loc_atom l) A0 _ Es) in Hn as [[= ->]|[Hn|Hn]];
                [left; simpl; set_solver|discriminate|].
              right; left. apply static_cases. do 3 right. left. simpl. by eapply AEnvOcc_delete_sub.
            * apply region_locset in Hn as (y & Hy & <-). apply HNk in Hy as [Hy|(π & _ & ->)].
              -- right; left. apply static_cases. do 3 right. right; left. simpl. apply region_locset. by exists y.
              -- left. simpl. set_solver.
            * right; left. apply static_cases. do 3 right. by right; right.
        - by right; right. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Tags in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & HNk & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω')).
      assert (Ci : ∀ R, RIn [] (tconcl k) R → RIn [] J R).
      { intros R Hin. rewrite Ek in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - apply static_cases in Hn as [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
          + right; left. apply static_cases. by left.
          + right; left. apply static_cases. by right; left.
          + apply cenv_names_insert in Hn as [Hn|[Hn|Hn]]; [left; simpl; set_solver|left; simpl; set_solver|].
            right; left. apply static_cases. by right; right; left.
          + destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
            * destruct (optrel_desc_occ_g (DD := DD) (Θ := Θ) _ _ _ _ _ _ HAk Hn) as [Heq|Hn']; [discriminate|].
              right; left. apply static_cases. do 3 right. by left.
            * apply region_locset in Hn as (y & Hy & <-). apply HNk in Hy as [[Hy|(q & _ & ->)] _].
              -- right; left. apply static_cases. do 3 right. right; left. simpl. apply region_locset. by exists y.
              -- left. simpl. set_solver.
            * right; left. apply static_cases. do 3 right. by right; right.
        - by right; right. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Field in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω')).
      assert (Ci : ∀ R, RIn [] (tconcl k) R → RIn [] J R).
      { intros R Hin. rewrite Ek in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - apply static_cases in Hn as [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
          + right; left. apply static_cases. by left.
          + right; left. apply static_cases. by right; left.
          + apply cenv_names_insert in Hn as [Hn|[Hn|Hn]]; [left; simpl; set_solver|left; simpl; set_solver|].
            right; left. apply static_cases. by right; right; left.
          + destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
            * destruct (optrel_point_occ_g (DD := DD) (Θ := Θ) _ _ _ _ _ _ HAk Hn) as [Heq|Hn']; [discriminate|].
              right; left. apply static_cases. do 3 right. by left.
            * apply region_locset in Hn as (y & Hy & <-). apply elem_of_union in Hy as [Hy|Hy%elem_of_singleton].
              -- right; left. apply static_cases. do 3 right. right; left. simpl. apply region_locset. by exists y.
              -- subst y. left. simpl. set_solver.
            * right; left. apply static_cases. do 3 right. by right; right.
        - by right; right. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_After in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & HNk & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω')).
      assert (Ci : ∀ R, RIn [] (tconcl k) R → RIn [] J R).
      { intros R Hin. rewrite Ek in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - apply static_cases in Hn as [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
          + right; left. apply static_cases. by left.
          + right; left. apply static_cases. by right; left.
          + apply cenv_names_insert in Hn as [Hn|[Hn|Hn]]; [left; simpl; set_solver|left; simpl; set_solver|].
            right; left. apply static_cases. by right; right; left.
          + destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
            * destruct (optrel_desc_occ_g (DD := DD) (Θ := Θ) _ _ _ _ _ _ HAk Hn) as [Heq|Hn']; [discriminate|].
              right; left. apply static_cases. do 3 right. by left.
            * apply region_locset in Hn as (y & Hy & <-). apply HNk in Hy as [Hy|(q & _ & ->)].
              -- right; left. apply static_cases. do 3 right. right; left. simpl. apply region_locset. by exists y.
              -- left. simpl. set_solver.
            * right; left. apply static_cases. do 3 right. by right; right.
        - by right; right. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_LetRegion in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & (HO1 & HO2 & HO3)).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      destruct Ω' as [A' N' U']. destruct Hr as (_ & _ & _ & _ & _ & HA' & HU').
      set (J := JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R0 τa e) t (MkAlCtx A' N' U'))).
      assert (Ci : ∀ R, RIn [] (tconcl k) R → RIn [] J R).
      { intros R Hin. rewrite Ek in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - apply static_cases in Hn as [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
          + right; left. apply static_cases. by left.
          + right; left. apply static_cases. by right; left.
          + right; left. apply static_cases. by right; right; left.
          + destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
            * destruct (a_insert A R0) as [A0|] eqn:Ei; [|done]. simpl in HAk.
              apply (AEnvOcc_proper _ _ _ (symmetry HAk)) in Hn.
              apply (a_insert_occ A R0 A0 _ Ei) in Hn as [[= ->]|Hn]; [left; simpl; set_solver|].
              right; left. apply static_cases. do 3 right. by left.
            * right; left. apply static_cases. do 3 right. by right; left.
            * right; left. apply static_cases. do 3 right. by right; right.
        - by right; right. }
      assert (Out : ∀ R, OutOcc Ok (NRegion R) → RIn [] J R).
      { intros R Ho. apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). by left. }
      apply regsj_node.
      + intros R [Hn|[Hn|[Hn|Hn]]]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (outj_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Out. destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
          -- left. apply (AEnvOcc_proper _ _ _ (symmetry HO1)). apply (AEnvOcc_proper _ _ _ HA') in Hn.
             by eapply AEnvOcc_delete_sub.
          -- right; left. by rewrite HO2.
          -- right; right. rewrite HO3. rewrite HU' in Hn. apply region_locset in Hn as (y & Hy & <-).
             apply elem_of_filter in Hy as [_ Hy]. apply region_locset. by exists y.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End regions.
