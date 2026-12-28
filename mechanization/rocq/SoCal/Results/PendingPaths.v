(** * Pending locations stand at paths of their regions' types

    Lean [HasType.pending_paths] ([Results/PreservationLV.lean]). In a valid
    clause-complete derivation, if every input pending location [L^{R.π}]
    has [π ∈ paths(τ_R)] at the judgment's [Θ], so does every output one
    ([lem_pending_paths]). The rules that add pending locations add them at
    such paths: T-LetLoc-Start's seed set, the descendants T-LetLoc-Advance-
    Tags and T-LetLoc-After add, the position T-LetLoc-Advance-Field
    observes. T-LetRegion's body is read at [Θ[R ↦ τ_ann]]; its fresh
    region holds no input pending location, and its output pending set is
    off it.

    This is what makes the observation at an output pending position
    defined (rp:aenv's agreement), together with keyedness
    (cor:rooted-nursery-keyed) and the output environment's sort. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Envs Results.Envs
  FinEnvs Names Results.Names Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Results.AllocDomain Results.OutputAtoms Coherent StoreWF Results.CfgClause Results.UnkeyedPending.

Section paths.
  Context {DD : Decls} {FD : list FunDecl}.

  Definition AtPath (Θ : Theta) (x : Loc) : Prop := PathsReg DD Θ (pos_region (loc_pos x)) (pos_path (loc_pos x)).

  Lemma AtPath_insert Θ R τ x : pos_region (loc_pos x) ≠ R → AtPath Θ x ↔ AtPath (<[R := τ]> Θ) x.
  Proof. intros Hne. unfold AtPath, PathsReg. by rewrite lookup_insert_ne by done. Qed.

  Lemma AtPath_obs Θ A x o : Observe DD Θ A (pos_region (loc_pos x)) (pos_path (loc_pos x)) o → AtPath Θ x.
  Proof. intros (τR & HR & Hp & _). by exists τR. Qed.

  Lemma AtPath_desc Θ ρ q L : DescAt DD Θ ρ q → AtPath Θ (MkLoc L (MkPos (pos_region ρ) q)).
  Proof. intros (τR & HR & Hd). exists τR. split; [done|]. by eapply Desc_PathOf. Qed.

  Theorem lem_pending_paths t :
    TValid DD FD t → ClauseComplete t →
    ∀ N N', jinN (tconcl t) = Some N → joutN (tconcl t) = Some N' →
    (∀ x, x ∈ N → AtPath (judg_theta (tconcl t)) x) → ∀ x, x ∈ N' → AtPath (judg_theta (tconcl t)) x.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc N N' HiN HoN HK.
    assert (IHk : ∀ k, k ∈ ks → ∀ N N', jinN (tconcl k) = Some N → joutN (tconcl k) = Some N' →
              (∀ x, x ∈ N → AtPath (judg_theta (tconcl k)) x) → ∀ x, x ∈ N' → AtPath (judg_theta (tconcl k)) x).
    { pose proof Hv as Hv'. rewrite TValid_node in Hv'. pose proof Hcc as Hcc'. apply ClauseComplete_node in Hcc' as [_ Hcck].
      intros k Hk. rewrite Forall_forall in IH, Hcck. apply IH; [done| |by apply Hcck].
      destruct Hv' as [_ Hall]. rewrite Forall_forall in Hall. by apply Hall. }
    assert (Hccr : ∀ n, case_clauses lab = Some n → 1 ≤ n) by (apply ClauseComplete_node in Hcc; apply Hcc).
    destruct lab as [r J]. unfold tconcl in HiN, HoN, HK |- *. simpl in HiN, HoN, HK |- *.
    destruct J as [[Θ [Γ Σ C] [A0 N0 U] e τ [A0' N0' U']]|[Θ s [Γ Σ C] [A0 N0 U] p τ [A0' N0' U']]|j|j];
      simpl in HiN, HoN, HK |- *; try discriminate; injection HiN as <-; injection HoN as <-.
    - destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R L];
        try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      + apply adequacy_Var in Hv as [Hr _]. simpl in Hr. destruct e as [[z|l0]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & (_ & HN & _)). simpl in HN. subst N0'. done.
      + apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr. destruct e as [[z|l0]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & (_ & HN & _)). simpl in HN. subst N0'. done.
      + destruct e as [|f locs args| | | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_App in Hv as (Hr & _). simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _).
        intros x Hx. apply HN' in Hx as [Hx _]. by apply HK.
      + destruct e as [| |K l args| | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Data in Hv as (Hr & _). unfold Rule_Data in Hr. simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _).
        intros x Hx. apply HN' in Hx as [Hx _]. by apply HK.
      + destruct e as [| | |x0 t1 e1 e2| | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
        apply ExpPrem_inv in H0 as (G0 & Ac0 & Nc0 & Uc0 & Oc0 & Hc0 & _ & HA0 & HN0 & _ & HO0).
        apply ExpPrem_inv in H1 as (G1 & Ac1 & Nc1 & Uc1 & Oc1 & Hc1 & _ & HA1 & HN1 & _ & HO1).
        simpl in *. subst Nc0 Nc1.
        destruct HO0 as (HM0 & HMN0 & _), HO1 as (HM1 & HMN1 & _). simpl in *.
        assert (H0' : ∀ x, x ∈ ac_N Oc0 → AtPath Θ x).
        { pose proof (IHk k0 ltac:(left) N0 (ac_N Oc0)) as IH0. rewrite Hc0 in IH0. simpl in IH0. by apply IH0. }
        intros x Hx. rewrite HMN1 in Hx.
        pose proof (IHk k1 ltac:(right; left) (ac_N mid) (ac_N Oc1)) as IH1. rewrite Hc1 in IH1. simpl in IH1.
        apply IH1; [done|done| |done]. intros y Hy. rewrite HMN0 in Hy. by apply H0'.
      + destruct e as [| | | | | |v pats];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        specialize (Hccr (length pats) eq_refl).
        apply adequacy_Case in Hv as (Hr & Hlen & _ & Hl).
        destruct pats as [|p0 pats]; [simpl in Hccr; lia|].
        destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [rewrite Hlen; simpl; lia|].
        destruct (Hl 0 p0 k eq_refl Hk) as [_ Hc]. apply PatPrem_inv in Hc as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO).
        simpl in *. subst Nc. destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx.
        pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) N0 (ac_N Oc)) as IHc. rewrite Hc in IHc. simpl in IHc.
        by apply IHc.
      + destruct e as [| | | |l [R τ0| | |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Start in Hv as (Hr & k & -> & _ & H0).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx.
        pose proof (IHk k ltac:(left) Nc (ac_N Oc)) as IHc. rewrite Hc in IHc. simpl in IHc.
        apply IHc; [done|done| |done]. intros y Hy. apply HN in Hy as [Hy|(π & Hπ & ->)]; [by apply HK|done].
      + destruct e as [| | | |l [|l' K| |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Tags in Hv as (Hr & k & -> & _ & H0).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx.
        pose proof (IHk k ltac:(left) Nc (ac_N Oc)) as IHc. rewrite Hc in IHc. simpl in IHc.
        apply IHc; [done|done| |done]. intros y Hy. apply HN in Hy as [[Hy|(q & Hq & ->)] _]; [by apply HK|].
        by apply AtPath_desc.
      + destruct e as [| | | |l [| | |l' K jj t0] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Field in Hv as (Hr & k & -> & _ & H0). unfold Rule_Field in Hr. simpl in Hr.
        destruct Hr as (_ & _ & Hobs & _).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
        destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx.
        pose proof (IHk k ltac:(left) (N0 ∪ {[l]}) (ac_N Oc)) as IHc. rewrite Hc in IHc. simpl in IHc.
        apply IHc; [done|done| |done]. intros y [Hy| ->%elem_of_singleton]%elem_of_union; [by apply HK|].
        by eapply AtPath_obs.
      + destruct e as [| | | |l [| |t'|] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_After in Hv as (Hr & k & -> & _ & H0).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx.
        pose proof (IHk k ltac:(left) Nc (ac_N Oc)) as IHc. rewrite Hc in IHc. simpl in IHc.
        apply IHc; [done|done| |done]. intros y Hy. apply HN in Hy as [Hy|(q & Hq & ->)]; [by apply HK|].
        by apply AtPath_desc.
      + destruct e as [| | | | |R τa e0|];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & H0). unfold Rule_LetRegion in Hr. simpl in Hr.
        destruct Hr as (_ & (_ & _ & _ & _ & HfN & _) & _ & HNR & _).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
        destruct HO as (HMA & HMN & _).
        intros x Hx. apply (AtPath_insert Θ R τa); [by apply HNR|].
        pose proof (IHk k ltac:(left) N0 (ac_N Oc)) as IHc. rewrite Hc in IHc. simpl in IHc.
        apply IHc; [done|done| |by rewrite HMN].
        intros y Hy. apply AtPath_insert; [|by apply HK]. intros Heq. apply HfN. rewrite <-Heq.
        by apply loc_in_names_region.
    - destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      destruct p as [K bs e0]. apply adequacy_Pattern in Hv as (_ & k & -> & _ & H0).
      apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
      destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
      intros x Hx. rewrite HMN in Hx.
      pose proof (IHk k ltac:(left) N0 (ac_N Oc)) as IHc. rewrite Hc in IHc. simpl in IHc.
      by apply IHc.
  Qed.
End paths.
