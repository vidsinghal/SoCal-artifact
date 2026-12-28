(** * lem:unkeyed-pending (items up:stuck and up:keyed) and cor:unkeyed-not-settled

    - [unkeyed_stuck]: in a clause-complete derivation of an expression or
      clause judgment, a pending input location at a region its input
      allocation environment does not key is pending at the output
      (lem:unkeyed-pending, item up:stuck; the region stays unkeyed by
      lem:aenv-domain-grows, [lem_aenv_domain_grows]). Every rule that removes
      a pending location removes it at a region its own premise observes
      [A] at, which keys that region; T-LetRegion's freshness keeps its
      region off [N].
    - [cor_unkeyed_not_settled]: so a derivation discharged outright keys every
      region its input pending set names (cor:unkeyed-not-settled).
    - [cfg_pending_keyed]: at a configuration witness, the root's input
      pending locations stand at keyed regions (the first inclusion of
      cor:rooted-nursery-keyed, at the root itself, [Q = ∅]).

    - [unkeyed_keyed]: item up:keyed, the inclusion
      [Regions(N) ⊆ Regions(A)] carried to the outputs. Every rule's output
      pending set is its premise's, or its input's less some members, or
      grows at a region its own premise keys (T-LetLoc-Start's started
      region, the other [letloc] rules' observed position); T-LetRegion's
      output pending set is off its bound region, the one key it removes. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Names Results.Names Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Results.AllocDomain Results.OutputAtoms Coherent StoreWF Results.CfgClause.

Definition jinN (J : Judg) : option LocSet :=
  match J with JExp j => Some (ac_N (ej_in j)) | JPat j => Some (ac_N (pj_in j)) | _ => None end.
Definition joutN (J : Judg) : option LocSet :=
  match J with JExp j => Some (ac_N (ej_out j)) | JPat j => Some (ac_N (pj_out j)) | _ => None end.

Lemma unkeyed_eq (A A' : AEnv) (R : Region) : AEnvEq A A' → A !! R = None → A' !! R = None.
Proof. intros H HR. specialize (H R). rewrite HR in H. by destruct (A' !! R). Qed.

Lemma unkeyed_dom (A A' : AEnv) (R : Region) : dom A' = dom A → A !! R = None → A' !! R = None.
Proof. intros H HR. apply not_elem_of_dom. rewrite H. by apply not_elem_of_dom. Qed.

Lemma Observe_keyed DD Θ A R π o : Observe DD Θ A R π o → is_Some (A !! R).
Proof. intros (τR & _ & _ & [[H _]|(f & L & H & _)]); by eexists. Qed.

Lemma loc_in_names_region (X : LocSet) x : x ∈ X → NRegion (pos_region (loc_pos x)) ∈ locset_names X.
Proof. intros Hx. apply elem_of_locset_names. exists x. split; [done|]. unfold loc_names, pos_names. by right; left. Qed.

Section unkeyed.
  Context {DD : Decls} {FD : list FunDecl}.

  Theorem unkeyed_stuck t :
    TValid DD FD t → ClauseComplete t →
    ∀ A N N', jin (tconcl t) = Some A → jinN (tconcl t) = Some N → joutN (tconcl t) = Some N' →
    ∀ x, x ∈ N → A !! pos_region (loc_pos x) = None → x ∈ N'.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc A N N' Hin HiN HoN x Hx Hu.
    assert (IHk : ∀ k, k ∈ ks → ∀ A N N', jin (tconcl k) = Some A → jinN (tconcl k) = Some N →
              joutN (tconcl k) = Some N' → ∀ x, x ∈ N → A !! pos_region (loc_pos x) = None → x ∈ N').
    { pose proof Hv as Hv'. rewrite TValid_node in Hv'. pose proof Hcc as Hcc'. apply ClauseComplete_node in Hcc' as [_ Hcck].
      intros k Hk. rewrite Forall_forall in IH, Hcck. apply IH; [done| |by apply Hcck].
      destruct Hv' as [_ Hall]. rewrite Forall_forall in Hall. by apply Hall. }
    assert (Hio : ∀ k, k ∈ ks → ∀ A A', jin (tconcl k) = Some A → jout (tconcl k) = Some A' → dom A' = dom A).
    { pose proof Hv as Hv'. rewrite TValid_node in Hv'. pose proof Hcc as Hcc'. apply ClauseComplete_node in Hcc' as [_ Hcck].
      intros k Hk A1 A1' H1 H2. rewrite Forall_forall in Hcck. destruct Hv' as [_ Hall]. rewrite Forall_forall in Hall.
      exact (proj1 (alloc_io k (Hall k Hk) (Hcck k Hk) A1 A1' H1 H2)). }
    assert (Hccr : ∀ n, case_clauses lab = Some n → 1 ≤ n) by (apply ClauseComplete_node in Hcc; apply Hcc).
    destruct lab as [r J]. unfold tconcl in Hin, HiN, HoN. simpl in Hin, HiN, HoN.
    destruct J as [[Θ [Γ Σ C] [A0 N0 U] e τ [A0' N0' U']]|[Θ s [Γ Σ C] [A0 N0 U] p τ [A0' N0' U']]|j|j];
      simpl in Hin, HiN, HoN; try discriminate; injection Hin as <-; injection HiN as <-; injection HoN as <-.
    - destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R L];
        try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      + apply adequacy_Var in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & (_ & HN & _)). simpl in HN. by rewrite HN.
      + apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & (_ & HN & _)). simpl in HN. by rewrite HN.
      + destruct e as [|f locs args| | | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_App in Hv as (Hr & _). simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hobs & _ & _ & HN' & _).
        apply HN'. split; [done|]. intros (π'' & _ & ->). simpl in Hu.
        destruct (Observe_keyed _ _ _ _ _ _ Hobs) as [s Hs]. by rewrite Hu in Hs.
      + destruct e as [| |K l args| | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Data in Hv as (Hr & _). unfold Rule_Data in Hr. simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp & Hp0 & _ & _ & _ & HN' & _).
        assert (Hkey : is_Some (A0 !! pos_region (loc_pos l))).
        { destruct (decide (0 < length args - num_factored τs (lty_ty τ))) as [Hgt|Hle].
          - destruct (Hp Hgt) as (a & _ & Ho). exact (Observe_keyed _ _ _ _ _ _ Ho).
          - destruct (Hp0 ltac:(lia)) as (a & _ & Ho & _). exact (Observe_keyed _ _ _ _ _ _ Ho). }
        assert (Hne : pos_region (loc_pos x) ≠ pos_region (loc_pos l)) by (intros Heq; rewrite Heq in Hu; by destruct Hkey; congruence).
        apply HN'. split_and!; [done| | |].
        * intros ->. done.
        * intros a _ ->. done.
        * intros (K' & j' & π' & _ & _ & ->). done.
      + destruct e as [| | |x0 t1 e1 e2| | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
        apply ExpPrem_inv in H0 as (G0 & Ac0 & Nc0 & Uc0 & Oc0 & Hc0 & _ & HA0 & HN0 & _ & HO0).
        apply ExpPrem_inv in H1 as (G1 & Ac1 & Nc1 & Uc1 & Oc1 & Hc1 & _ & HA1 & HN1 & _ & HO1).
        simpl in *. subst Nc0 Nc1.
        assert (Hu0 : Ac0 !! pos_region (loc_pos x) = None) by (by eapply unkeyed_eq).
        pose proof (IHk k0 ltac:(left) Ac0 N0 (ac_N Oc0) ltac:(by rewrite Hc0) ltac:(by rewrite Hc0) ltac:(by rewrite Hc0)
          x Hx Hu0) as Hx0.
        pose proof (Hio k0 ltac:(left) Ac0 (ac_A Oc0) ltac:(by rewrite Hc0) ltac:(by rewrite Hc0)) as Hd0.
        destruct HO0 as (HM0 & HMN0 & _), HO1 as (HM1 & HMN1 & _). simpl in *.
        assert (Hu1 : Ac1 !! pos_region (loc_pos x) = None).
        { apply (unkeyed_eq (ac_A mid)); [done|]. apply (unkeyed_eq (ac_A Oc0)); [by symmetry|].
          by eapply unkeyed_dom. }
        rewrite HMN1. apply (IHk k1 ltac:(right; left) Ac1 (ac_N mid) (ac_N Oc1) ltac:(by rewrite Hc1)
          ltac:(by rewrite Hc1) ltac:(by rewrite Hc1) x); [|done]. by rewrite HMN0.
      + destruct e as [| | | | | |v pats];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        specialize (Hccr (length pats) eq_refl).
        apply adequacy_Case in Hv as (Hr & Hlen & _ & Hl).
        destruct pats as [|p0 pats]; [simpl in Hccr; lia|].
        destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [rewrite Hlen; simpl; lia|].
        destruct (Hl 0 p0 k eq_refl Hk) as [_ Hc]. apply PatPrem_inv in Hc as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO).
        simpl in *. subst Nc. destruct HO as (_ & HMN & _). simpl in HMN. rewrite HMN.
        apply (IHk k ltac:(by eapply elem_of_list_lookup_2) Ac N0 (ac_N Oc) ltac:(by rewrite Hc) ltac:(by rewrite Hc)
          ltac:(by rewrite Hc) x Hx). by eapply unkeyed_eq.
      + destruct e as [| | | |l [R τ0| | |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Start in Hv as (Hr & k & -> & _ & H0). unfold Rule_Start in Hr. simpl in Hr.
        destruct Hr as (_ & Hphi & _). pose proof (Observe_keyed _ _ _ _ _ _ Hphi) as HkR.
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (_ & HMN & _). simpl in HMN. rewrite HMN.
        apply (IHk k ltac:(left) Ac Nc (ac_N Oc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) x).
        * apply HN. by left.
        * apply (unkeyed_dom A0); [|done]. by eapply dom_start.
      + destruct e as [| | | |l [|l' K| |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Tags in Hv as (Hr & k & -> & _ & H0). unfold Rule_Tags in Hr. simpl in Hr.
        destruct Hr as (Hpl & Hobs & _). pose proof (Observe_keyed _ _ _ _ _ _ Hobs) as Hk.
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (_ & HMN & _). simpl in HMN. rewrite HMN.
        apply (IHk k ltac:(left) Ac Nc (ac_N Oc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) x).
        * apply HN. split; [by left|]. intros (κ & π' & _ & _ & ->). simpl in Hu. destruct Hk as [s' Hs']. congruence.
        * apply (unkeyed_dom A0); [|done]. by eapply dom_desc.
      + destruct e as [| | | |l [| | |l' K jj t0] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Field in Hv as (_ & k & -> & _ & H0).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
        destruct HO as (_ & HMN & _). simpl in HMN. rewrite HMN.
        apply (IHk k ltac:(left) Ac (N0 ∪ {[l]}) (ac_N Oc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) x).
        * set_solver.
        * apply (unkeyed_dom A0); [|done]. by eapply dom_point.
      + destruct e as [| | | |l [| |t'|] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_After in Hv as (_ & k & -> & _ & H0).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (_ & HMN & _). simpl in HMN. rewrite HMN.
        apply (IHk k ltac:(left) Ac Nc (ac_N Oc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) x).
        * apply HN. by left.
        * apply (unkeyed_dom A0); [|done]. by eapply dom_desc.
      + destruct e as [| | | | |R τa e0|];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & H0). unfold Rule_LetRegion in Hr. simpl in Hr.
        destruct Hr as (_ & (_ & _ & _ & _ & HfN & _) & _).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
        destruct HO as (_ & HMN & _). rewrite <-HMN.
        apply insert_cases in HA as [HRn HAc].
        assert (HxR : pos_region (loc_pos x) ≠ R).
        { intros Heq. apply HfN. rewrite <-Heq. by apply loc_in_names_region. }
        apply (IHk k ltac:(left) Ac N0 (ac_N Oc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) x Hx).
        apply (unkeyed_eq (<[R := Unstarted]> A0)); [by symmetry|]. by rewrite lookup_insert_ne.
    - destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      destruct p as [K bs e0]. apply adequacy_Pattern in Hv as (_ & k & -> & _ & H0).
      apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
      destruct HO as (_ & HMN & _). simpl in HMN. rewrite HMN.
      apply (IHk k ltac:(left) Ac N0 (ac_N Oc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) ltac:(by rewrite Hc) x Hx).
      by eapply unkeyed_eq.
  Qed.

  (** cor:unkeyed-not-settled: discharged outright, every input pending
      location stands at a keyed region. *)
  Corollary cor_unkeyed_not_settled t Θ G Ω e τ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    DischargedOutright (MkEJ Θ G Ω e τ Ω') → ∀ x, x ∈ ac_N Ω → is_Some (ac_A Ω !! pos_region (loc_pos x)).
  Proof.
    intros Hv Hcc Hc [Hdis _] x Hx. destruct (ac_A Ω !! pos_region (loc_pos x)) eqn:E; [by eexists|]. exfalso.
    assert (Hx' : x ∈ ac_N Ω') by (apply (unkeyed_stuck t Hv Hcc (ac_A Ω) (ac_N Ω) (ac_N Ω')); by rewrite ?Hc).
    simpl in Hdis. assert (x ∈ ac_N Ω ∩ ac_N Ω') by set_solver. by rewrite Hdis in H.
  Qed.

  Lemma keyed_eq (A A' : AEnv) R : AEnvEq A A' → is_Some (A !! R) → is_Some (A' !! R).
  Proof. intros H. by apply AEnvEq_dom. Qed.

  Lemma keyed_dom (A A' : AEnv) R : dom A' = dom A → is_Some (A !! R) → is_Some (A' !! R).
  Proof. intros H. rewrite <-!elem_of_dom, H. done. Qed.

  (** lem:unkeyed-pending, item up:keyed: in a clause-complete derivation,
      if every input pending location stands at a region the input
      allocation environment keys, every output one stands at a region the
      output keys. *)
  Theorem unkeyed_keyed t :
    TValid DD FD t → ClauseComplete t →
    ∀ A N A' N', jin (tconcl t) = Some A → jinN (tconcl t) = Some N → jout (tconcl t) = Some A' →
      joutN (tconcl t) = Some N' →
      (∀ x, x ∈ N → is_Some (A !! pos_region (loc_pos x))) → ∀ x, x ∈ N' → is_Some (A' !! pos_region (loc_pos x)).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc A N A' N' Hin HiN Hout HoN HK.
    assert (IHk : ∀ k, k ∈ ks → ∀ A N A' N', jin (tconcl k) = Some A → jinN (tconcl k) = Some N →
              jout (tconcl k) = Some A' → joutN (tconcl k) = Some N' →
              (∀ x, x ∈ N → is_Some (A !! pos_region (loc_pos x))) → ∀ x, x ∈ N' → is_Some (A' !! pos_region (loc_pos x))).
    { pose proof Hv as Hv'. rewrite TValid_node in Hv'. pose proof Hcc as Hcc'. apply ClauseComplete_node in Hcc' as [_ Hcck].
      intros k Hk. rewrite Forall_forall in IH, Hcck. apply IH; [done| |by apply Hcck].
      destruct Hv' as [_ Hall]. rewrite Forall_forall in Hall. by apply Hall. }
    assert (Hccr : ∀ n, case_clauses lab = Some n → 1 ≤ n) by (apply ClauseComplete_node in Hcc; apply Hcc).
    destruct lab as [r J]. unfold tconcl in Hin, HiN, Hout, HoN. simpl in Hin, HiN, Hout, HoN.
    destruct J as [[Θ [Γ Σ C] [A0 N0 U] e τ [A0' N0' U']]|[Θ s [Γ Σ C] [A0 N0 U] p τ [A0' N0' U']]|j|j];
      simpl in Hin, HiN, Hout, HoN; try discriminate; injection Hin as <-; injection HiN as <-;
      injection Hout as <-; injection HoN as <-.
    - destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R L];
        try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      + apply adequacy_Var in Hv as [Hr _]. simpl in Hr. destruct e as [[z|l0]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & (HA & HN & _)). simpl in HA, HN. subst N0'. intros x Hx.
        eapply keyed_eq; [symmetry; exact HA|by apply HK].
      + apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr. destruct e as [[z|l0]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & (HA & HN & _)). simpl in HA, HN. subst N0'. intros x Hx.
        eapply keyed_eq; [symmetry; exact HA|by apply HK].
      + destruct e as [|f locs args| | | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_App in Hv as (Hr & _). simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA' & HN' & _).
        intros x Hx. apply HN' in Hx as [Hx _]. eapply keyed_eq; [symmetry; exact HA'|by apply HK].
      + destruct e as [| |K l args| | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Data in Hv as (Hr & _). unfold Rule_Data in Hr. simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA' & HN' & _).
        intros x Hx. apply HN' in Hx as [Hx _]. eapply keyed_dom; [by eapply dom_desc|by apply HK].
      + destruct e as [| | |x0 t1 e1 e2| | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
        apply ExpPrem_inv in H0 as (G0 & Ac0 & Nc0 & Uc0 & Oc0 & Hc0 & _ & HA0 & HN0 & _ & HO0).
        apply ExpPrem_inv in H1 as (G1 & Ac1 & Nc1 & Uc1 & Oc1 & Hc1 & _ & HA1 & HN1 & _ & HO1).
        simpl in *. subst Nc0 Nc1.
        destruct HO0 as (HM0 & HMN0 & _), HO1 as (HM1 & HMN1 & _). simpl in *.
        assert (H0' : ∀ x, x ∈ ac_N Oc0 → is_Some (ac_A Oc0 !! pos_region (loc_pos x))).
        { apply (IHk k0 ltac:(left) Ac0 N0); try (by rewrite ?Hc0). intros x Hx. eapply keyed_eq; [exact HA0|by apply HK]. }
        intros x Hx. rewrite HMN1 in Hx. eapply keyed_eq; [symmetry; exact HM1|].
        apply (IHk k1 ltac:(right; left) Ac1 (ac_N mid) (ac_A Oc1) (ac_N Oc1)); try (by rewrite ?Hc1).
        intros y Hy. eapply keyed_eq; [exact HA1|]. rewrite HMN0 in Hy. eapply keyed_eq; [symmetry; exact HM0|].
        by apply H0'.
      + destruct e as [| | | | | |v pats];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        specialize (Hccr (length pats) eq_refl).
        apply adequacy_Case in Hv as (Hr & Hlen & _ & Hl).
        destruct pats as [|p0 pats]; [simpl in Hccr; lia|].
        destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [rewrite Hlen; simpl; lia|].
        destruct (Hl 0 p0 k eq_refl Hk) as [_ Hc]. apply PatPrem_inv in Hc as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO).
        simpl in *. subst Nc. destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx. eapply keyed_eq; [symmetry; exact HMA|].
        apply (IHk k ltac:(by eapply elem_of_list_lookup_2) Ac N0 (ac_A Oc) (ac_N Oc)); try (by rewrite ?Hc).
        intros y Hy. eapply keyed_eq; [exact HA|by apply HK].
      + destruct e as [| | | |l [R τ0| | |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Start in Hv as (Hr & k & -> & _ & H0).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        destruct (a_start DD Θ A0 R (loc_atom l)) as [A1|] eqn:E; [|done]. simpl in HA.
        apply a_start_Some in E as (τR & _ & ->).
        intros x Hx. rewrite HMN in Hx. eapply keyed_eq; [symmetry; exact HMA|].
        apply (IHk k ltac:(left) Ac Nc (ac_A Oc) (ac_N Oc)); try (by rewrite ?Hc).
        intros y Hy. eapply keyed_eq; [exact HA|]. apply HN in Hy as [Hy|(π & _ & ->)].
        * destruct (decide (pos_region (loc_pos y) = R)) as [->|Hne]; [rewrite lookup_insert; by eexists|].
          rewrite lookup_insert_ne by done. by apply HK.
        * simpl. rewrite lookup_insert. by eexists.
      + destruct e as [| | | |l [|l' K| |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Tags in Hv as (Hr & k & -> & _ & H0). unfold Rule_Tags in Hr. simpl in Hr.
        destruct Hr as (Hpl & Hobs & _). pose proof (Observe_keyed _ _ _ _ _ _ Hobs) as Hkρ.
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx. eapply keyed_eq; [symmetry; exact HMA|].
        apply (IHk k ltac:(left) Ac Nc (ac_A Oc) (ac_N Oc)); try (by rewrite ?Hc).
        intros y Hy. eapply keyed_dom; [by eapply dom_desc|]. apply HN in Hy as [[Hy|(q & _ & ->)] _]; [by apply HK|done].
      + destruct e as [| | | |l [| | |l' K jj t0] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Field in Hv as (Hr & k & -> & _ & H0). unfold Rule_Field in Hr. simpl in Hr.
        destruct Hr as (_ & _ & Hobs & _). pose proof (Observe_keyed _ _ _ _ _ _ Hobs) as Hkρ.
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
        destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx. eapply keyed_eq; [symmetry; exact HMA|].
        apply (IHk k ltac:(left) Ac (N0 ∪ {[l]}) (ac_A Oc) (ac_N Oc)); try (by rewrite ?Hc).
        intros y Hy. eapply keyed_dom; [by eapply dom_point|].
        apply elem_of_union in Hy as [Hy| ->%elem_of_singleton]; [by apply HK|done].
      + destruct e as [| | | |l [| |t'|] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_After in Hv as (Hr & k & -> & _ & H0). unfold Rule_After in Hr. simpl in Hr.
        destruct Hr as (_ & Hobs & _). pose proof (Observe_keyed _ _ _ _ _ _ Hobs) as Hkρ.
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *.
        destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
        intros x Hx. rewrite HMN in Hx. eapply keyed_eq; [symmetry; exact HMA|].
        apply (IHk k ltac:(left) Ac Nc (ac_A Oc) (ac_N Oc)); try (by rewrite ?Hc).
        intros y Hy. eapply keyed_dom; [by eapply dom_desc|]. apply HN in Hy as [Hy|(q & _ & ->)]; [by apply HK|done].
      + destruct e as [| | | | |R τa e0|];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & H0). unfold Rule_LetRegion in Hr. simpl in Hr.
        destruct Hr as (_ & _ & _ & HNR & _ & HA' & _).
        apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
        destruct HO as (HMA & HMN & _).
        apply insert_cases in HA as [HRn HAc].
        intros x Hx. eapply keyed_eq; [symmetry; exact HA'|]. unfold a_remove.
        rewrite lookup_delete_ne by (intros Heq; apply (HNR x Hx); by rewrite Heq). eapply keyed_eq; [exact HMA|].
        apply (IHk k ltac:(left) Ac N0 (ac_A Oc) (ac_N Oc)); try (by rewrite ?Hc).
        * intros y Hy. eapply keyed_eq; [symmetry; exact HAc|].
          destruct (decide (pos_region (loc_pos y) = R)) as [->|Hne]; [rewrite lookup_insert; by eexists|].
          rewrite lookup_insert_ne by done. by apply HK.
        * by rewrite HMN.
    - destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      destruct p as [K bs e0]. apply adequacy_Pattern in Hv as (_ & k & -> & _ & H0).
      apply ExpPrem_inv in H0 as (Gc & Ac & Nc & Uc & Oc & Hc & _ & HA & HN & _ & HO). simpl in *. subst Nc.
      destruct HO as (HMA & HMN & _). simpl in HMA, HMN.
      intros x Hx. rewrite HMN in Hx. eapply keyed_eq; [symmetry; exact HMA|].
      apply (IHk k ltac:(left) Ac N0 (ac_A Oc) (ac_N Oc)); try (by rewrite ?Hc).
      intros y Hy. eapply keyed_eq; [exact HA|by apply HK].
  Qed.
End unkeyed.

(** At a configuration witness: the root's input pending locations stand at
    keyed regions. *)
Corollary cfg_pending_keyed DD FD b Θ S M e τ t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → ∀ x, x ∈ ac_N Ω → is_Some (ac_A Ω !! pos_region (loc_pos x)).
Proof.
  intros Hw. pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := e) (τ := τ) t G Ω l Ω' Hw) as Hcc.
  destruct Hw as (_ & Hv & Hc & Hdis & _). by apply (cor_unkeyed_not_settled (DD := DD) (FD := FD) t Θ G Ω e (MkLTy τ l) Ω').
Qed.
