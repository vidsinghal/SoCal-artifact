(** * The regions a derivation names, and region scope

    - [tree_regions]: in a valid, clause-complete derivation of an
      expression or clause judgment, every region named at any node is
      named by the root's subject, by the root's six inputs (at a clause
      root, also its scrutinee's type), or by the declarations. "Named at a
      node" includes the outputs, the result type and the rule data
      ([LabNOcc]). It is the region counterpart of [tree_atoms]
      ([SoCal.Results.OutputAtoms]). A T-App node's rule data, the called
      declaration's scheme and body, are declaration names. Allocation
      environments name regions only as keys, so no finiteness of any
      family's support is read.
    - [region_scope]: in a valid derivation, every region free in a node's
      subject, outside the [letregion]s binding it, is in that node's own
      region typing environment. Every location a rule reads is typed
      there, and so is every [start R]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Admission
  Coherent Results.Coherent Results.AllocDomain Results.Inversion Results.OutputAtoms RegionMap Results.RegionMap
  Results.Rename.

Definition RIn (FD : list FunDecl) (J : Judg) (R : Region) : Prop :=
  match J with
  | JExp j => NRegion R ∈ expr_names (ej_e j) ∨ StaticOcc (ej_ty j) (ej_in j) (NRegion R) ∨
              NRegion R ∈ fundecls_names FD
  | JPat j => NRegion R ∈ pat_names (pj_pat j) ∨ StaticOcc (pj_ty j) (pj_in j) (NRegion R) ∨
              NRegion R ∈ lty_names (pj_scrut j) ∨ NRegion R ∈ fundecls_names FD
  | _ => False
  end.

Lemma region_locset X R : NRegion R ∈ locset_names X ↔ ∃ l, l ∈ X ∧ pos_region (loc_pos l) = R.
Proof.
  rewrite elem_of_locset_names. split.
  - intros (l & Hl & Hn). exists l. split; [done|]. unfold loc_names, pos_names in Hn.
    apply elem_of_cons in Hn as [Hn|Hn]; [discriminate|]. apply elem_of_list_singleton in Hn. congruence.
  - intros (l & Hl & <-). exists l. split; [done|]. by right; left.
Qed.

Lemma region_loc_names l R : NRegion R ∈ loc_names l ↔ R = pos_region (loc_pos l).
Proof.
  unfold loc_names, pos_names. rewrite elem_of_cons, elem_of_list_singleton. split.
  - intros [H|H]; congruence.
  - intros ->. by right.
Qed.

Lemma FunctionLookup_names FD f ts xs ef n :
  FunctionLookup FD f ts xs ef → n ∈ scheme_names ts ∨ n ∈ expr_names ef → n ∈ fundecls_names FD.
Proof.
  intros (fd & Hfd & _ & <- & _ & <- & _) Hn. unfold fundecls_names. apply elem_of_mjoin_fmap. exists fd.
  split; [done|]. unfold fundecl_names. apply elem_of_cons. right. destruct Hn; set_solver.
Qed.

Lemma val_names_args_reg v args R : v ∈ args → NRegion R ∈ val_names v → NRegion R ∈ mjoin (val_names <$> args).
Proof. intros Hv Hn. apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1. Qed.

Section ops.
  Context {DD : Decls} {Θ : Theta}.

  Lemma optrel_desc_occ_g A R π L A1 a :
    opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → AEnvOcc A1 a → a = NAtom L ∨ AEnvOcc A a.
  Proof.
    destruct (a_desc DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl. intros Heq Ho.
    apply (AEnvOcc_proper _ _ _ (symmetry Heq)) in Ho. exact (a_desc_occ_elim (DD := DD) (Θ := Θ) A R π L A0 _ E Ho).
  Qed.

  Lemma optrel_point_occ_g A R π L A1 a :
    opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → AEnvOcc A1 a → a = NAtom L ∨ AEnvOcc A a.
  Proof.
    destruct (a_point DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl. intros Heq Ho.
    apply (AEnvOcc_proper _ _ _ (symmetry Heq)) in Ho. exact (a_point_occ_elim (DD := DD) (Θ := Θ) A R π L A0 _ E Ho).
  Qed.
End ops.

Lemma tconcl_rlabel' k : lconcl (rlabel k) = tconcl k.
Proof. by destruct k. Qed.

Section regions.
  Context {DD : Decls} {FD : list FunDecl}.

  Definition RegsAt (t : rtree TLabel) : Prop :=
    ∀ p lab R, label_at t p = Some lab → LabNOcc lab (NRegion R) → RIn FD (tconcl t) R.

  Lemma regs_node lab ks :
    (∀ R, LabNOcc lab (NRegion R) → RIn FD (lconcl lab) R) →
    (∀ i k R, ks !! i = Some k → RIn FD (tconcl k) R → RIn FD (lconcl lab) R) →
    Forall RegsAt ks → RegsAt (RNode lab ks).
  Proof.
    intros Hown Hch Hks [|i p] lab' R Hl Ho.
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. by apply Hown.
    - unfold label_at in Hl. rewrite subtree_at_cons in Hl. simpl in Hl.
      destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hl.
      apply (Hch i k R Hk). rewrite Forall_forall in Hks. apply (Hks k ltac:(by eapply elem_of_list_lookup_2) p lab');
        [|done]. unfold label_at. by destruct (subtree_at k p).
  Qed.

  (** A child's own outputs and result, read through its root. *)
  Lemma regs_root k R : RegsAt k → LabNOcc (rlabel k) (NRegion R) → RIn FD (tconcl k) R.
  Proof. intros H Ho. apply (H [] (rlabel k)); [by destruct k|done]. Qed.

  Lemma out_root k Θ G Ω e t Ω' R : RegsAt k → tconcl k = JExp (MkEJ Θ G Ω e t Ω') →
    OutOcc Ω' (NRegion R) ∨ NRegion R ∈ lty_names t → RIn FD (tconcl k) R.
  Proof.
    intros H Hc Ho. apply regs_root; [done|]. left. rewrite tconcl_rlabel', Hc. simpl. destruct Ho; [by do 3 right|by right; right; left].
  Qed.

  Lemma out_root_pat k Θ s G Ω p t Ω' R : RegsAt k → tconcl k = JPat (MkPJ Θ s G Ω p t Ω') →
    OutOcc Ω' (NRegion R) ∨ NRegion R ∈ lty_names t → RIn FD (tconcl k) R.
  Proof.
    intros H Hc Ho. apply regs_root; [done|]. left. rewrite tconcl_rlabel', Hc. simpl. destruct Ho; [by do 4 right|by do 3 right; left].
  Qed.

  Lemma static_mid G Ω Ω' R : AlCtxEq Ω' Ω → StaticOcc G Ω' (NRegion R) → StaticOcc G Ω (NRegion R).
  Proof. apply StaticOcc_same. Qed.

  (** A static occurrence through the six components, against an allocation
      context's own occurrence relation. *)
  Lemma static_cases G Ω a :
    StaticOcc G Ω a ↔ a ∈ tenv_names (tc_G G) ∨ a ∈ locset_names (tc_S G) ∨ a ∈ cenv_names (tc_C G) ∨ OutOcc Ω a.
  Proof. unfold StaticOcc, OutOcc. tauto. Qed.

  Theorem tree_regions t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → RegsAt t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    pose proof Hv as Hv'. apply TValid_node in Hv' as [_ Hks].
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → RegsAt k).
    { intros i k Hk He. rewrite Forall_forall in IH, Hks.
      apply IH; [by eapply elem_of_list_lookup_2|by apply Hks; eapply elem_of_list_lookup_2|
        by eapply ClauseComplete_child|done]. }
    pose proof (TValid_shape _ _ Hv) as Hs.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      apply adequacy_Var in Hv as [Hr ->]. destruct j as [Θ [Γ Σ C] Ω e t Ω']. simpl in *.
      destruct e as [[x|]| | | | | |]; try done. destruct Hr as (Hx & _ & _ & HΩ).
      apply regs_node; [|intros i k R Hk; done|constructor].
      intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in *; try done.
      + by left.
      + by right; left.
      + right; left. left. simpl. apply elem_of_tenv_names. exists x, t. by split; [|right].
      + right; left. apply static_cases. do 3 right. by eapply OutOcc_proper.
    - (* T-Concrete-Loc *)
      apply adequacy_ConcLoc in Hv as [Hr ->]. destruct j as [Θ [Γ Σ C] Ω e t Ω']. simpl in *.
      destruct e as [[|l]| | | | | |]; try done. destruct Hr as (Hl & _ & _ & HΩ).
      apply regs_node; [|intros i k R Hk; done|constructor].
      intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in *; try done.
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
      assert (Hlocs : ∀ R, NRegion R ∈ lty_names t → RIn FD J R).
      { intros R H. left. simpl. apply elem_of_cons. right. apply elem_of_app. left. apply elem_of_list_join.
        exists (loc_names (lty_loc t)). split; [done|]. apply elem_of_list_fmap_1. by eapply elem_of_list_lookup_2. }
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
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
        * destruct Hn as [Hn|[Hn|Hn]].
          -- right; right. eapply FunctionLookup_names; [exact HFL|by left].
          -- apply elem_of_list_fmap in Hn as (? & ? & _). discriminate.
          -- right; right. eapply FunctionLookup_names; [exact HFL|by right].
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
      assert (Hsub : ∀ R, R = pos_region (loc_pos l) → RIn FD J R).
      { intros R ->. left. simpl. apply elem_of_cons. right. by left. }
      assert (Hval : ∀ i k, ks !! i = Some k → ∃ v Ac Oc t', args !! i = Some v ∧
                tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ac (EVal v) t' Oc) ∧ AlCtxEq Ac (MkAlCtx A N U)).
      { intros i k Hki. destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hv0 Hki) as (_ & H1 & H2). destruct (decide (i < num_factored τs (lty_ty t))) as [Hm|Hm].
        - destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & O & Hc & <- & HA0 & <- & <- & _).
          exists v, (MkAlCtx A0 N U), O. eexists. split_and!; [done|exact Hc|]. split_and!; simpl; [by symmetry|done|done].
        - destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & O & Hc & <- & HA0 & <- & <- & _).
          exists v, (MkAlCtx A0 N U), O. eexists. split_and!; [done|exact Hc|]. split_and!; simpl; [by symmetry|done|done]. }
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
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
        * simpl in Hn. apply elem_of_list_fmap in Hn as (? & ? & _). discriminate.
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
      assert (Ci0 : ∀ R, RIn FD (tconcl k0) R → RIn FD J R).
      { intros R Hin. rewrite E0 in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - right; left. apply (StaticOcc_same _ _ (MkAlCtx A0 (ac_N Ω) (ac_U Ω))); [|done]. destruct Ω.
          split_and!; simpl in *; [by symmetry|done|done].
        - by right; right. }
      assert (Mid : ∀ R, OutOcc mid (NRegion R) → RIn FD J R).
      { intros R H. apply Ci0. apply (out_root k0 _ _ _ _ _ _ _ R0 E0). left. eapply OutOcc_proper; [|exact H]. by symmetry. }
      assert (Ci1 : ∀ R, RIn FD (tconcl k1) R → RIn FD J R).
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
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci1. apply (out_root k1 _ _ _ _ _ _ _ R1 E1). by right.
        * apply Ci1. apply (out_root k1 _ _ _ _ _ _ _ R1 E1). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
        * by apply Mid.
      + intros [|[|i]] k R Hki Hin; simpl in Hki; try done; injection Hki as <-; [by apply Ci0|by apply Ci1].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Pattern in Hv2 as (Hrp & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω')).
      assert (Ci : ∀ R, RIn FD (tconcl k) R → RIn FD J R).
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
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|[Hn|Hn]]]]|Hn]; simpl in Hn.
        * by left.
        * by right; left.
        * by right; right; left.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
        * done.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-Case *)
      destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Case in Hv2 as (Hrc & Hlen & (k0 & Hk0 & Hv0 & H0) & Hcl).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & <- & HA0 & <- & <- & HO0).
      pose proof (IHk 0 k0 Hk0 ltac:(by rewrite E0)) as R0.
      set (J := JExp (MkEJ Θ G Ω (ECase v pats) t Ω')).
      assert (Ci0 : ∀ R, RIn FD (tconcl k0) R → RIn FD J R).
      { intros R Hin. rewrite E0 in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. simpl. set_solver.
        - right; left. apply (StaticOcc_same _ _ (MkAlCtx A0 (ac_N Ω) (ac_U Ω))); [|done]. destruct Ω.
          split_and!; simpl in *; [by symmetry|done|done].
        - by right; right. }
      assert (Sin : ∀ R, NRegion R ∈ lty_names s → RIn FD J R).
      { intros R H. apply Ci0. apply (out_root k0 _ _ _ _ _ _ _ R0 E0). by right. }
      assert (Ccl : ∀ i p k, pats !! i = Some p → ks !! S i = Some k →
                ∃ Ac Oc, tconcl k = JPat (MkPJ Θ s G Ac p t Oc) ∧ AlCtxEq Oc Ω' ∧
                  ∀ R, RIn FD (tconcl k) R → RIn FD J R).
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
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci1. apply (out_root_pat k1 _ _ _ _ _ _ _ R R1 E1). by right.
        * apply Ci1. apply (out_root_pat k1 _ _ _ _ _ _ _ R R1 E1). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
        * by apply Sin.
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
      assert (Ci : ∀ R, RIn FD (tconcl k) R → RIn FD J R).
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
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
        * done.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Tags in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & HNk & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω')).
      assert (Ci : ∀ R, RIn FD (tconcl k) R → RIn FD J R).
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
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
        * discriminate.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Field in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω')).
      assert (Ci : ∀ R, RIn FD (tconcl k) R → RIn FD J R).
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
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
        * done.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_After in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & HNk & <- & HOk).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω')).
      assert (Ci : ∀ R, RIn FD (tconcl k) R → RIn FD J R).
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
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). left. eapply OutOcc_proper; [|exact Hn]. by symmetry.
        * done.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_LetRegion in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & (HO1 & HO2 & HO3)).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Ek)) as Rk.
      destruct Ω' as [A' N' U']. destruct Hr as (_ & _ & _ & _ & _ & HA' & HU').
      set (J := JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R0 τa e) t (MkAlCtx A' N' U'))).
      assert (Ci : ∀ R, RIn FD (tconcl k) R → RIn FD J R).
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
      assert (Out : ∀ R, OutOcc Ok (NRegion R) → RIn FD J R).
      { intros R Ho. apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). by left. }
      apply regs_node.
      + intros R [[Hn|[Hn|[Hn|Hn]]]|Hn]; simpl in Hn.
        * by left.
        * by right; left.
        * apply Ci. apply (out_root k _ _ _ _ _ _ _ Rk Ek). by right.
        * apply Out. destruct Hn as [Hn|[Hn|Hn]]; simpl in Hn.
          -- left. apply (AEnvOcc_proper _ _ _ (symmetry HO1)). apply (AEnvOcc_proper _ _ _ HA') in Hn.
             by eapply AEnvOcc_delete_sub.
          -- right; left. by rewrite HO2.
          -- right; right. rewrite HO3. rewrite HU' in Hn. apply region_locset in Hn as (y & Hy & <-).
             apply elem_of_filter in Hy as [_ Hy]. apply region_locset. by exists y.
        * apply Out. destruct Hn as [Hn|Hn].
          -- left. by apply (AEnvOcc_proper _ _ _ (symmetry HO1)).
          -- right; right. by rewrite HO3.
      + intros [|i] k' R Hki Hin; simpl in Hki; [injection Hki as <-; by apply Ci|done].
      + repeat (apply Forall_cons_2; [assumption|]). apply Forall_nil_2.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End regions.

Lemma FreeIn_case_inv n v pats :
  FreeIn n (ECase v pats) → n ∈ val_names v ∨ ∃ i p, pats !! i = Some p ∧ FreeInPat n p.
Proof.
  simpl. intros [Hn|Hn]; [by left|right]. induction pats as [|p ps IHps]; [done|].
  destruct Hn as [Hn|Hn]; [by exists 0, p|]. destruct (IHps Hn) as (i & q & Hq & Hn'). by exists (S i), q.
Qed.

(** ** Region scope *)

Lemma TyAt_dom DD Θ ρ τ : TyAt DD Θ ρ τ → is_Some (Θ !! pos_region ρ).
Proof. intros (τR & H & _). by eexists. Qed.

Lemma ObsAt_dom DD Θ A ρ o : ObsAt DD Θ A ρ o → is_Some (Θ !! pos_region ρ).
Proof. intros (τR & H & _). by eexists. Qed.

Section scope.
  Context {DD : Decls} {FD : list FunDecl}.

  (** What a node of the clause-complete tree guarantees about its own
      [Θ]: every region free in its subject is in it, and so is its
      result's region (at a clause, given the scrutinee's). *)
  Definition Scoped (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ Θ _ _ e τ _) =>
        (∀ R, FreeIn (NRegion R) e → is_Some (Θ !! R)) ∧ is_Some (Θ !! pos_region (loc_pos (lty_loc τ)))
    | JPat (MkPJ Θ s _ _ p τ _) =>
        is_Some (Θ !! pos_region (loc_pos (lty_loc s))) →
        (∀ R, FreeInPat (NRegion R) p → is_Some (Θ !! R)) ∧ is_Some (Θ !! pos_region (loc_pos (lty_loc τ)))
    | _ => True
    end.

  Lemma val_scope (Θ : Theta) v R : (∀ l, v = VLoc l → is_Some (Θ !! pos_region (loc_pos l))) → NRegion R ∈ val_names v →
    is_Some (Θ !! R).
  Proof.
    intros H Hn. destruct v as [x|l]; simpl in Hn; [apply elem_of_list_singleton in Hn; discriminate|].
    apply region_loc_names in Hn as ->. by apply H.
  Qed.

  Theorem region_scope t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → Scoped (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → Scoped (tconcl k)).
    { intros i k Hk He. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|
        by eapply ClauseComplete_child|done]. }
    destruct lab as [r J]. unfold tconcl in Hep |- *. simpl in Hep |- *.
    destruct J as [j|j| |]; try contradiction.
    - destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']].
      assert (Hc : tconcl (RNode (MkTLabel r (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U')))) ks) =
                   JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U'))) by reflexivity.
      (* a value child: its location is typed *)
      assert (Hval : ∀ i k v τk Ωk Ok, ks !! i = Some k →
                tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωk (EVal v) τk Ok) →
                (∀ l, v = VLoc l → is_Some (Θ !! pos_region (loc_pos l))) ∧
                is_Some (Θ !! pos_region (loc_pos (lty_loc τk)))).
      { intros i k v τk Ωk Ok Hk Hck. pose proof (IHk i k Hk ltac:(by rewrite Hck)) as Hs. rewrite Hck in Hs.
        destruct Hs as [H1 H2]. split; [|done]. intros l ->. apply H1. simpl. by right; left. }
      unfold Scoped.
      destruct e as [[x|l]|f locs args|K l args|x t1 e1 e2|l le e0|R τa e0|v pats].
      + destruct (tinv_var _ _ _ _ _ _ _ Hv Hc) as (_ & Hr). simpl in Hr. destruct Hr as (_ & _ & HT & _).
        split; [|by eapply TyAt_dom]. intros R Hn. simpl in Hn. apply elem_of_list_singleton in Hn. discriminate.
      + destruct (tinv_concloc _ _ _ _ _ _ _ Hv Hc) as (_ & Hr). simpl in Hr. destruct Hr as (Hl & _ & HT & _).
        split; [|rewrite Hl; by eapply TyAt_dom]. intros R Hn. simpl in Hn. apply region_loc_names in Hn as ->.
        by eapply TyAt_dom.
      + destruct (tinv_app _ _ _ _ _ _ _ _ _ Hv Hc) as (ts & xs & ef & ks' & Ht & Hr & Hlen & Hk).
        injection Ht as -> ->. simpl in Hr.
        destruct Hr as (_ & _ & Hla & Hll & _ & _ & Hloc & HT & _).
        assert (Harg : ∀ i v, args !! i = Some v → ∃ l', locs !! i = Some l' ∧
                  (∀ l, v = VLoc l → is_Some (Θ !! pos_region (loc_pos l))) ∧ is_Some (Θ !! pos_region (loc_pos l'))).
        { intros i v Hv0. destruct (lookup_lt_is_Some_2 ks' i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
          destruct (Hk i v k Hv0 Hki) as (_ & a & l' & _ & Hl' & Hp).
          apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & <- & <- & _).
          exists l'. split; [done|]. exact (Hval i k v _ _ _ Hki Hc0). }
        split; [|by eapply TyAt_dom]. intros R [Hn|Hn].
        * apply elem_of_list_join in Hn as (ns & Hn & (l & -> & Hl)%elem_of_list_fmap).
          apply region_loc_names in Hn as ->. apply elem_of_list_lookup in Hl as (i & Hi).
          destruct (decide (i < length args)) as [Hlt|Hge].
          -- destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [done|]. destruct (Harg i v Hv0) as (l' & Hl' & _ & H).
             rewrite Hi in Hl'. injection Hl' as ->. done.
          -- assert (i = length args) as -> by (apply lookup_lt_Some in Hi; lia). rewrite Hloc in Hi.
             injection Hi as <-. by eapply TyAt_dom.
        * apply elem_of_list_join in Hn as (ns & Hn & (v & -> & Hvv)%elem_of_list_fmap).
          apply elem_of_list_lookup in Hvv as (i & Hi). destruct (Harg i v Hi) as (_ & _ & H & _).
          by eapply val_scope.
      + destruct (tinv_data _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & Ls & Ls' & ks' & Ht & Hr & Hlen & Hk).
        injection Ht as -> ->. simpl in Hr. destruct Hr as (Hl & _ & HT & _).
        assert (Harg : ∀ i v, args !! i = Some v → ∀ l, v = VLoc l → is_Some (Θ !! pos_region (loc_pos l))).
        { intros i v Hv0. destruct (lookup_lt_is_Some_2 ks' i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
          destruct (Hk i v k Hv0 Hki) as (_ & H1 & H2). destruct (decide (i < num_factored τs (lty_ty τ))) as [Hm|Hm].
          - destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & <- & <- & _).
            exact (proj1 (Hval i k v _ _ _ Hki Hc0)).
          - destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & <- & <- & _).
            exact (proj1 (Hval i k v _ _ _ Hki Hc0)). }
        split; [|rewrite Hl; by eapply TyAt_dom]. intros R [Hn|Hn].
        * apply region_loc_names in Hn as ->. by eapply TyAt_dom.
        * apply elem_of_list_join in Hn as (ns & Hn & (v & -> & Hvv)%elem_of_list_fmap).
          apply elem_of_list_lookup in Hvv as (i & Hi). eapply val_scope; [|exact Hn]. by apply (Harg i v Hi).
      + destruct (tinv_let _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (mid & k0 & k1 & Ht & _ & _ & H0 & H1).
        injection Ht as -> ->.
        apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & <- & <- & _).
        apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _ & _ & _ & _).
        pose proof (IHk 0 k0 eq_refl ltac:(by rewrite Hc0)) as Hs0. rewrite Hc0 in Hs0. destruct Hs0 as [S0 T0].
        pose proof (IHk 1 k1 eq_refl ltac:(by rewrite Hc1)) as Hs1. rewrite Hc1 in Hs1. destruct Hs1 as [S1 T1].
        split; [|done]. intros R [Hn|[Hn|[Hn _]]].
        * unfold lty_names in Hn. apply region_loc_names in Hn as ->. done.
        * by apply S0.
        * by apply S1.
      + (* the four letloc rules: the bound location and the location expression are typed *)
        assert (Hcont : ∀ k C' A1 N1 Ok, ks = [k] → tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C') (MkAlCtx A1 N1 U) e0 τ Ok) →
                  (∀ R, NRegion R = NRegion (pos_region (loc_pos l)) ∨ NRegion R ∈ locexpr_names le → is_Some (Θ !! R)) →
                  (∀ R, FreeIn (NRegion R) (ELetLoc l le e0) → is_Some (Θ !! R)) ∧
                  is_Some (Θ !! pos_region (loc_pos (lty_loc τ)))).
        { intros k C' A1 N1 Ok -> Hck Hown. pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as Hs. rewrite Hck in Hs.
          destruct Hs as [S1 T1]. split; [|done]. intros R [Hn|[Hn|[Hn _]]]; [apply Hown; by left|apply Hown; by right|].
          by apply S1. }
        destruct le as [R0 τ0|l' K|t'|l' K jj t0].
        * destruct (tinv_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hpos & _ & HR0 & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _ & _ & <- & _).
          apply (Hcont k _ _ _ _ eq_refl Hc1). intros R [[= ->]|Hn].
          -- rewrite Hpos. simpl. by eexists.
          -- simpl in Hn. apply elem_of_list_singleton in Hn as [= ->]. by eexists.
        * destruct (tinv_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & L0 & k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hl' & Hobs & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _ & _ & <- & _).
          apply (Hcont k _ _ _ _ eq_refl Hc1). intros R [[= ->]|Hn]; [by eapply ObsAt_dom|].
          simpl in Hn. apply region_loc_names in Hn as ->. rewrite Hl'. by eapply ObsAt_dom.
        * destruct (tinv_after _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hl' & Hobs & _ & HT' & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _ & _ & <- & _).
          apply (Hcont k _ _ _ _ eq_refl Hc1). intros R [[= ->]|Hn]; [by eapply ObsAt_dom|].
          simpl in Hn. unfold lty_names in Hn. apply region_loc_names in Hn as ->. rewrite Hl'. by eapply ObsAt_dom.
        * destruct (tinv_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hl' & Ht0 & Hobs & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _ & <- & <- & _).
          apply (Hcont k _ _ _ _ eq_refl Hc1). intros R [[= ->]|Hn]; [by eapply ObsAt_dom|].
          cbn [locexpr_names] in Hn. apply elem_of_app in Hn as [Hn|Hn].
          -- apply region_loc_names in Hn as ->. rewrite Hl'. by eapply ObsAt_dom.
          -- unfold lty_names in Hn. apply region_loc_names in Hn as ->. rewrite Ht0. simpl. by eapply ObsAt_dom.
      + destruct (tinv_letregion _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (A2 & U2 & k & Ht & Hr & _ & Hp). injection Ht as -> ->.
        simpl in Hr. destruct Hr as (_ & _ & Hres & _).
        apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _ & <- & <- & _).
        pose proof (IHk 0 k eq_refl ltac:(by rewrite Hc1)) as Hs. rewrite Hc1 in Hs. destruct Hs as [S1 T1].
        split.
        * intros R' [Hn Hne]. destruct (S1 R' Hn) as [τ' Hτ']. rewrite lookup_insert_ne in Hτ'; [by eexists|congruence].
        * destruct T1 as [τ' Hτ']. rewrite lookup_insert_ne in Hτ'; [by eexists|done].
      + destruct (tinv_case _ _ _ _ _ _ _ _ Hv Hc) as (s & ks' & Ht & _ & Hlen & (k0 & Hk0 & _ & Hp0) & Hcl).
        injection Ht as -> ->.
        apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & <- & <- & _).
        destruct (Hval 0 k0 v s _ _ Hk0 Hc0) as [Hv0 Hs0].
        assert (Hcls : ∀ i p k, pats !! i = Some p → ks' !! S i = Some k →
                  (∀ R, FreeInPat (NRegion R) p → is_Some (Θ !! R)) ∧ is_Some (Θ !! pos_region (loc_pos (lty_loc τ)))).
        { intros i p k Hp Hk. destruct (Hcl i p k Hp Hk) as (_ & Hpp).
          apply PatPrem_inv in Hpp as (Gc & Ac & Nc & Uc & Oc & Hcc' & <- & _ & <- & <- & _).
          pose proof (IHk (S i) k Hk ltac:(by rewrite Hcc')) as Hs. rewrite Hcc' in Hs. by apply Hs. }
        split.
        * intros R Hn. apply FreeIn_case_inv in Hn as [Hn|(i & p & Hp & Hn)]; [by eapply val_scope|].
          destruct (lookup_lt_is_Some_2 ks' (S i)) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
          exact (proj1 (Hcls i p k Hp Hk) R Hn).
        * pose proof (proj1 (ClauseComplete_node _ _) Hcc) as [Hn1 _]. specialize (Hn1 (length pats) eq_refl).
          destruct (lookup_lt_is_Some_2 pats 0) as [p0 Hp0]; [lia|].
          destruct (lookup_lt_is_Some_2 ks' 1) as [k1 Hk1]; [lia|].
          exact (proj2 (Hcls 0 p0 k1 Hp0 Hk1)).
    - destruct j as [Θ s [Γ Σ C] Ω [K bs e] τ Ω'].
      assert (Hc : tconcl (RNode (MkTLabel r (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω'))) ks) =
                   JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω')) by reflexivity.
      destruct (tinv_pattern _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
      apply ExpPrem_inv in Hp as (Gb & Ab & Nb & Ub & Ob & Hcb & <- & _ & <- & <- & _).
      simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & Hpos).
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Hcb)) as Hs. rewrite Hcb in Hs. destruct Hs as [S1 T1].
      unfold Scoped. intros Hsc. split; [|done].
      intros R [(b & Hb & Heq)|[Hn _]]; [injection Heq as ->|by apply S1].
      apply elem_of_list_lookup in Hb as (i & Hi). rewrite (Hpos i b Hi). by destruct (decide _).
  Qed.
End scope.
