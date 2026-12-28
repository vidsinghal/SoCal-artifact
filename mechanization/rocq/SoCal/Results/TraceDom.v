(** * Where trace keys stand: the allocation domain

    Every key of a node's own block (the position a rule reads, and every
    position of the set it writes) stands at a region the node's input
    allocation environment has a key for: each rule reads its position
    through an observation of that environment ([own_key_dom]), and the
    write sets (a descendant set, a region's paths, one position) stay in
    the read position's region.

    Going down the tree the domain is kept, except at T-LetRegion, which
    adds its own region, outside the node's region typing environment
    ([inward_dom]). Hence:
    - [jin_avoid], [TKey_avoid]: a set of regions inside the root's region
      typing environment and off its input domain is off every node's
      input domain, so no node's own block names a position there. This is
      what σ_out's support restriction (keys off the target region) and
      σ_par's key preservation (no key at a parameter region) read;
    - [trace_keys_dom], [MustAgree_dom]: every key of a trace, and every
      member of [MustAgree], stands at a region of the root's input
      domain. A T-LetRegion's own region is erased from its traces and
      dropped from its [MustAgree], so local regions never reach the root.
      This is the erasure Freshen's region moves are accounted against.
    Nothing is assumed of the families' support or of write-set
    finiteness. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Names Results.Names Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Results.AllocDomain Results.OutputAtoms Flow Results.Flow Traces Results.Traces
  Results.TraceMap Results.ClaimFlow.

Lemma TrKey_one b q : TrKey [b] q → BKey b q.
Proof. intros [Hq|Hq]%TrKey_cons; [done|by apply TrKey_nil in Hq]. Qed.

Lemma TrKey_two b1 b2 q : TrKey [b1; b2] q → BKey b1 q ∨ BKey b2 q.
Proof. intros [Hq|[Hq|Hq]%TrKey_cons]%TrKey_cons; [by left|by right|by apply TrKey_nil in Hq]. Qed.

Lemma desc_set_region DD Θ ρ q : desc_set DD Θ ρ q = true → pos_region q = pos_region ρ.
Proof. unfold desc_set. by intros [? _]%bool_decide_eq_true. Qed.

Lemma region_set_region DD Θ R q : region_set DD Θ R q = true → pos_region q = R.
Proof. unfold region_set. by intros [? _]%bool_decide_eq_true. Qed.

Lemma obs_dom DD Θ A ρ o : ObsAt DD Θ A ρ o → is_Some (A !! pos_region ρ).
Proof. intros (τR & _ & _ & [[H _]|(f & L & H & _)]); by eexists. Qed.

Lemma eq_dom A1 A2 R : AEnvEq A1 A2 → is_Some (A2 !! R) → is_Some (A1 !! R).
Proof. intros H. rewrite <-!elem_of_dom. by rewrite (AEnvEq_dom_eq _ _ H). Qed.

Section dom.
  Context {DD : Decls} {FD : list FunDecl}.

  Ltac bad Hv := apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.

  (** *** A node's own keys *)

  Lemma own_key_dom lab ks q : TValid DD FD (RNode lab ks) → OwnKey DD lab q →
    ∃ A, jin (lconcl lab) = Some A ∧ is_Some (A !! pos_region q).
  Proof.
    intros Hv Hq. pose proof Hv as Hvs. shapes Hvs; unfold OwnKey, own_block in Hq; simpl in Hq;
      try (by apply TrKey_nil in Hq).
    - (* T-App *)
      exists (ac_A Ω0). split; [done|]. apply TrKey_one in Hq. simpl in Hq. subst q.
      destruct G0, Ω0, Ω1. apply adequacy_App in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hobs & _). exact (obs_dom _ _ _ _ _ Hobs).
    - (* T-DataConstructor *)
      exists (ac_A Ω0). split; [done|]. apply TrKey_two in Hq.
      assert (Hr0 : pos_region q = pos_region (loc_pos l)) by (destruct Hq as [Hq|Hq]; simpl in Hq;
        [by subst q|by apply desc_set_region in Hq]).
      rewrite Hr0. destruct G0, Ω0, Ω1. apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H14 & H15 & _).
      destruct (decide (length args - num_factored τs (lty_ty t0) = 0)) as [Hp|Hp].
      + destruct (H15 Hp) as (a & _ & Hobs & _). exact (obs_dom _ _ _ _ _ Hobs).
      + destruct (H14 ltac:(lia)) as (a & _ & Hobs). exact (obs_dom _ _ _ _ _ Hobs).
    - (* T-LetLoc-Start *)
      exists A. split; [done|]. apply TrKey_two in Hq.
      assert (Hr0 : pos_region q = R) by (destruct Hq as [Hq|Hq]; simpl in Hq;
        [by subst q|by apply region_set_region in Hq]).
      rewrite Hr0. apply adequacy_Start in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & Hobs & _). exact (obs_dom _ _ _ _ _ Hobs).
    - (* T-LetLoc-Advance-Tags *)
      exists A. split; [done|]. apply TrKey_two in Hq.
      assert (Hr0 : pos_region q = pos_region (loc_pos l)) by (destruct Hq as [Hq|Hq]; simpl in Hq;
        [by subst q|by apply desc_set_region in Hq]).
      rewrite Hr0. apply adequacy_Tags in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & Hobs & _). exact (obs_dom _ _ _ _ _ Hobs).
    - (* T-LetLoc-Advance-Field *)
      exists A. split; [done|]. apply TrKey_two in Hq.
      assert (Hr0 : q = loc_pos l) by (destruct Hq as [Hq|Hq]; simpl in Hq;
        [by subst q|by apply bool_decide_eq_true in Hq]).
      subst q. apply adequacy_Field in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & Hobs & _). exact (obs_dom _ _ _ _ _ Hobs).
    - (* T-LetLoc-After *)
      exists A. split; [done|]. apply TrKey_two in Hq.
      assert (Hr0 : pos_region q = pos_region (loc_pos l)) by (destruct Hq as [Hq|Hq]; simpl in Hq;
        [by subst q|by apply desc_set_region in Hq]).
      rewrite Hr0. apply adequacy_After in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & Hobs & _). exact (obs_dom _ _ _ _ _ Hobs).
  Qed.

  (** A valid node binds a region only at T-LetRegion, outside its own
      region typing environment. *)
  Lemma letregion_valid lab ks Rb : TValid DD FD (RNode lab ks) → letregion_of lab = Some Rb →
    rule_name (lrule lab) = NLetRegionR ∧ judg_theta (lconcl lab) !! Rb = None.
  Proof.
    intros Hv HR. pose proof Hv as Hvs. shapes Hvs; unfold letregion_of in HR; simpl in HR; try done.
    - destruct j as [Θj [Γj Σj Cj] Ωj ej tj Ωj']. simpl in HR. destruct ej; try done.
      apply adequacy_Var in Hv as [Hr _]. simpl in Hr. done.
    - destruct j as [Θj [Γj Σj Cj] Ωj ej tj Ωj']. simpl in HR. destruct ej; try done.
      apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr. done.
    - injection HR as <-. destruct Ω1. apply adequacy_LetRegion in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (H1 & _). by split.
  Qed.

  (** *** One step down *)

  Lemma inward_dom lab ks i k A :
    TValid DD FD (RNode lab ks) → ClauseComplete (RNode lab ks) → ks !! i = Some k →
    jin (lconcl lab) = Some A → ∃ Ak, jin (tconcl k) = Some Ak ∧
      ∀ R, is_Some (Ak !! R) → is_Some (A !! R) ∨ (letregion_of lab = Some R ∧ judg_theta (lconcl lab) !! R = None).
  Proof.
    intros Hv Hcc Hk Hin.
    assert (Hvk : ∀ i k, ks !! i = Some k → TValid DD FD k) by (intros; by eapply TValid_child).
    assert (Hck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros; by eapply ClauseComplete_child).
    destruct lab as [r J]. simpl in Hin.
    destruct J as [[Θ [Γ Σ C] [A0 N U] e t [A0' N' U']]|[Θ s [Γ Σ C] [A0 N U] p t [A0' N' U']]|j|j];
      simpl in Hin; try discriminate; injection Hin as <-.
    - destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R L]; try (bad Hv).
      + apply adequacy_Var in Hv as [_ ->]. done.
      + apply adequacy_ConcLoc in Hv as [_ ->]. done.
      + destruct e as [|f locs args| | | | |]; try (bad Hv).
        apply adequacy_App in Hv as (_ & Hlen & Hl).
        destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hl i v k Hvi Hk) as [_ (a & l' & _ & _ & H)]. apply ExpPrem_io in H as (Ac & Oc & Hi & HA & _).
        exists Ac. split; [done|]. intros R HR. left. by apply (eq_dom _ Ac).
      + destruct e as [| |K l args| | | |]; try (bad Hv).
        apply adequacy_Data in Hv as (_ & Hlen & Hl).
        destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hl i v k Hvi Hk) as (_ & Hlo & Hhi).
        destruct (decide (i < num_factored τs (lty_ty t))) as [Hm|Hm].
        * destruct (Hlo Hm) as (τj & _ & H). apply ExpPrem_io in H as (Ac & Oc & Hi & HA & _).
          exists Ac. split; [done|]. intros R HR. left. by apply (eq_dom _ Ac).
        * destruct (Hhi ltac:(lia)) as (a & _ & H). apply ExpPrem_io in H as (Ac & Oc & Hi & HA & _).
          exists Ac. split; [done|]. intros R HR. left. by apply (eq_dom _ Ac).
      + destruct e as [| | |x t1 e1 e2| | |]; try (bad Hv).
        apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
        apply ExpPrem_io in H0 as (Ac0 & Oc0 & Hi0 & HA0 & Ho0 & HO0).
        destruct i as [|[|i]]; simpl in Hk; simplify_eq.
        * exists Ac0. split; [done|]. intros R HR. left. by apply (eq_dom _ Ac0).
        * apply ExpPrem_io in H1 as (Ac1 & Oc1 & Hi1 & HA1 & _).
          exists Ac1. split; [done|]. destruct HO0 as (HM0 & _).
          pose proof (alloc_io k0 Hv0 (Hck 0 k0 eq_refl) _ _ Hi0 Ho0) as [I0 _].
          intros R HR. left. apply (eq_dom _ Ac0); [done|]. rewrite <-elem_of_dom, <-I0, elem_of_dom.
          apply (eq_dom _ (ac_A mid)); [by symmetry|]. by apply (eq_dom _ Ac1).
      + destruct e as [| | | | | |v pats]; try (bad Hv).
        apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & _ & H0) & Hl).
        destruct i as [|i].
        * rewrite Hk0 in Hk. injection Hk as <-. apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _).
          exists Ac. split; [done|]. intros R HR. left. by apply (eq_dom _ Ac).
        * destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
          destruct (Hl i p k Hp Hk) as [_ H]. apply PatPrem_io in H as (Ac & Oc & Hi & HA & _).
          exists Ac. split; [done|]. intros R HR. left. by apply (eq_dom _ Ac).
      + destruct e as [| | | |l [R τ| | |] e0| |]; try (bad Hv).
        apply adequacy_Start in Hv as (Hr & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        unfold Rule_Start in Hr. simpl in Hr. destruct Hr as (_ & Hphi & _). apply Observe_phi_iff in Hphi as [HRu _].
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        intros R' HR'. left. rewrite <-elem_of_dom. erewrite <-(dom_start _ _ _ Ac); [by apply elem_of_dom| |done].
        by eexists.
      + destruct e as [| | | |l [|l' K| |] e0| |]; try (bad Hv).
        apply adequacy_Tags in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        intros R' HR'. left. rewrite <-elem_of_dom. erewrite <-(dom_desc _ _ _ _ Ac); [by apply elem_of_dom|done].
      + destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try (bad Hv).
        apply adequacy_Field in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        intros R' HR'. left. rewrite <-elem_of_dom. erewrite <-(dom_point _ _ _ _ Ac); [by apply elem_of_dom|done].
      + destruct e as [| | | |l [| |t'|] e0| |]; try (bad Hv).
        apply adequacy_After in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        intros R' HR'. left. rewrite <-elem_of_dom. erewrite <-(dom_desc _ _ _ _ Ac); [by apply elem_of_dom|done].
      + destruct e as [| | | | |R τa e0|]; try (bad Hv).
        apply adequacy_LetRegion in Hv as (Hr & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        simpl in Hr. destruct Hr as (HΘR & _).
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        apply insert_cases in HA as [HRn HAc]. intros R' HR'.
        assert (H : is_Some ((<[R := Unstarted]> A0) !! R')) by (apply (eq_dom _ Ac); [by symmetry|done]).
        destruct (decide (R' = R)) as [->|Hne].
        * right. by split.
        * left. by rewrite lookup_insert_ne in H.
    - destruct r; try (bad Hv). destruct p as [K bs e0].
      apply adequacy_Pattern in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
      apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
      intros R HR. left. by apply (eq_dom _ Ac).
  Qed.

  (** *** Avoided regions *)

  (** Regions inside the root's region typing environment and off its input
      domain are off every node's input domain. *)
  Theorem jin_avoid t (X : Region → Prop) A0 :
    TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A0 →
    (∀ R, X R → is_Some (judg_theta (tconcl t) !! R) ∧ A0 !! R = None) →
    ∀ p s As, subtree_at t p = Some s → jin (tconcl s) = Some As → ∀ R, X R → As !! R = None.
  Proof.
    intros Hv Hcc Hin HX p. revert t A0 Hv Hcc Hin HX. induction p as [|i p IH]; intros [lab ks] A0 Hv Hcc Hin HX s As Hs Hs'.
    - simpl in Hs. injection Hs as <-. rewrite Hin in Hs'. injection Hs' as <-. intros R HR. by apply HX.
    - rewrite subtree_at_cons in Hs. destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs.
      destruct (inward_dom lab ks i k A0 Hv Hcc Hk Hin) as (Ak & Hik & Hd).
      assert (HE : IsExpOrPat (lconcl lab)) by (unfold tconcl in Hin; simpl in Hin; destruct (lconcl lab); done).
      pose proof (child_theta_sub (DD := DD) (FD := FD) lab ks i k Hv HE Hk) as Hsub.
      refine (IH k Ak (TValid_child _ _ _ _ Hv Hk) (ClauseComplete_child _ _ _ _ Hcc Hk) Hik _ s As Hs Hs').
      intros R HR. destruct (HX R HR) as [[τ Hτ] HA]. unfold tconcl in Hτ. simpl in Hτ. split.
      + exists τ. by apply (lookup_weaken _ _ _ _ Hτ Hsub).
      + destruct (Ak !! R) eqn:E; [|done]. destruct (Hd R ltac:(by eexists)) as [[? H]|[_ H]]; congruence.
  Qed.

  (** No node's own block names a position at an avoided region. *)
  Corollary TKey_avoid t (X : Region → Prop) A0 :
    TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A0 →
    (∀ R, X R → is_Some (judg_theta (tconcl t) !! R) ∧ A0 !! R = None) →
    ∀ q, TKey DD t q → ¬ X (pos_region q).
  Proof.
    intros Hv Hcc Hin HX q (p & lab & Hl & Hq) HXq. unfold label_at in Hl.
    destruct (subtree_at t p) as [[lab' ks]|] eqn:Hs; [|done]. simpl in Hl. injection Hl as ->.
    assert (Hvs : TValid DD FD (RNode lab ks)) by (eapply TValid_subtree; eauto).
    destruct (own_key_dom lab ks q Hvs Hq) as (As & Has & [st Hst]).
    rewrite (jin_avoid t X A0 Hv Hcc Hin HX p _ As Hs Has (pos_region q) HXq) in Hst. done.
  Qed.

  (** *** The root's traces and [MustAgree] *)

  Theorem trace_keys_dom t tr : IsTrace DD t tr → TValid DD FD t → ClauseComplete t →
    ∀ A, jin (tconcl t) = Some A → ∀ q, TrKey tr q → is_Some (A !! pos_region q).
  Proof.
    induction 1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH|lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1
      |lab ks i k tr Hp Hi Hk _ IH]; intros Hv Hcc A Hin q Hq.
    all: assert (Hown : OwnKey DD lab q → is_Some (A !! pos_region q))
      by (intros Ho; destruct (own_key_dom _ _ q Hv Ho) as (A' & Hin' & HA'); unfold tconcl in Hin; simpl in Hin;
          rewrite Hin in Hin'; by injection Hin' as <-).
    - by apply Hown.
    - apply TrKey_app in Hq as [Hq|Hq]; [by apply Hown|].
      destruct (inward_dom lab [k] 0 k A Hv Hcc eq_refl Hin) as (Ak & Hik & Hd).
      destruct (Hd _ (IH (TValid_child _ _ _ _ Hv (eq_refl : [k] !! 0 = Some k))
        (ClauseComplete_child _ _ _ _ Hcc (eq_refl : [k] !! 0 = Some k)) Ak Hik q Hq)) as [H|[HR' _]]; [done|].
      apply (letregion_valid lab [k]) in HR' as [Hn _]; [|done]. rewrite Hn in Hp.
      destruct Hp as [?|[?|[?|?]]]; discriminate.
    - destruct (inward_dom lab [k] 0 k A Hv Hcc eq_refl Hin) as (Ak & Hik & Hd).
      destruct (Hd _ (IH (TValid_child _ _ _ _ Hv (eq_refl : [k] !! 0 = Some k))
        (ClauseComplete_child _ _ _ _ Hcc (eq_refl : [k] !! 0 = Some k)) Ak Hik q Hq)) as [H|[HR' _]]; [done|].
      apply (letregion_valid lab [k]) in HR' as [Hn _]; [|done]. congruence.
    - apply TrKey_erase in Hq as [Hq Hne].
      destruct (inward_dom lab [k] 0 k A Hv Hcc eq_refl Hin) as (Ak & Hik & Hd).
      destruct (Hd _ (IH (TValid_child _ _ _ _ Hv (eq_refl : [k] !! 0 = Some k))
        (ClauseComplete_child _ _ _ _ Hcc (eq_refl : [k] !! 0 = Some k)) Ak Hik q Hq)) as [H|[HR' _]]; [done|].
      rewrite HR in HR'. injection HR' as ->. done.
    - apply TrKey_app in Hq as [Hq|Hq].
      + destruct (inward_dom lab [k0; k1] 0 k0 A Hv Hcc eq_refl Hin) as (Ak & Hik & Hd).
        destruct (Hd _ (IH0 (TValid_child _ _ _ _ Hv (eq_refl : [k0; k1] !! 0 = Some k0))
          (ClauseComplete_child _ _ _ _ Hcc (eq_refl : [k0; k1] !! 0 = Some k0)) Ak Hik q Hq)) as [H|[HR' _]]; [done|].
        apply (letregion_valid lab [k0; k1]) in HR' as [Hn _]; [|done]. congruence.
      + destruct (inward_dom lab [k0; k1] 1 k1 A Hv Hcc eq_refl Hin) as (Ak & Hik & Hd).
        destruct (Hd _ (IH1 (TValid_child _ _ _ _ Hv (eq_refl : [k0; k1] !! 1 = Some k1))
          (ClauseComplete_child _ _ _ _ Hcc (eq_refl : [k0; k1] !! 1 = Some k1)) Ak Hik q Hq)) as [H|[HR' _]]; [done|].
        apply (letregion_valid lab [k0; k1]) in HR' as [Hn _]; [|done]. congruence.
    - destruct (inward_dom lab ks i k A Hv Hcc Hk Hin) as (Ak & Hik & Hd).
      destruct (Hd _ (IH (TValid_child _ _ _ _ Hv Hk) (ClauseComplete_child _ _ _ _ Hcc Hk) Ak Hik q Hq))
        as [H|[HR' _]]; [done|].
      apply (letregion_valid lab ks) in HR' as [Hn _]; [|done]. congruence.
  Qed.

  Corollary W_dom t A q : TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A → W DD t q →
    is_Some (A !! pos_region q).
  Proof. intros Hv Hcc Hin (tr & Ht & Hw). apply (trace_keys_dom t tr Ht Hv Hcc A Hin). by apply writes_key. Qed.

  Corollary FirstRead_dom t A q : TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A → FirstRead DD t q →
    is_Some (A !! pos_region q).
  Proof. intros Hv Hcc Hin (tr & Ht & Hf). apply (trace_keys_dom t tr Ht Hv Hcc A Hin). by apply first_read_key. Qed.

  Theorem MustAgree_dom t : TValid DD FD t → ClauseComplete t →
    ∀ A, jin (tconcl t) = Some A → ∀ q, MustAgree DD t q → is_Some (A !! pos_region q).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc A Hin q. rewrite Forall_forall in IH.
    assert (Hown : OwnRead DD lab q → is_Some (A !! pos_region q)).
    { intros Ho. destruct (own_key_dom lab ks q Hv ltac:(by exists (BRead q))) as (A' & Hin' & HA').
      unfold tconcl in Hin. simpl in Hin. rewrite Hin in Hin'. by injection Hin' as <-. }
    (* a child's member, at a non-binding node *)
    assert (Hm : ∀ i, letregion_of lab = None ∨ (∃ R, letregion_of lab = Some R ∧ pos_region q ≠ R) →
               (∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M q) → is_Some (A !! pos_region q)).
    { intros i Hnb (k & Hk & Hmk)%mas_lookup.
      destruct (inward_dom lab ks i k A Hv Hcc Hk Hin) as (Ak & Hik & Hd).
      destruct (Hd _ (IH k (elem_of_list_lookup_2 _ _ _ Hk) (TValid_child _ _ _ _ Hv Hk)
        (ClauseComplete_child _ _ _ _ Hcc Hk) Ak Hik q Hmk)) as [H|[HR' _]]; [done|].
      destruct Hnb as [Hn|(R & HR & Hne)]; congruence. }
    assert (Hw : ∀ i k, letregion_of lab = None → ks !! i = Some k → W DD k q → is_Some (A !! pos_region q)).
    { intros i k Hn Hk (tr & Ht & Hwr).
      destruct (inward_dom lab ks i k A Hv Hcc Hk Hin) as (Ak & Hik & Hd).
      destruct (Hd _ (trace_keys_dom k tr Ht (TValid_child _ _ _ _ Hv Hk) (ClauseComplete_child _ _ _ _ Hcc Hk)
        Ak Hik q (writes_key q tr Hwr))) as [H|[HR' _]]; [done|congruence]. }
    assert (Hnb : ∀ R, letregion_of lab = Some R → rule_name (lrule lab) = NLetRegionR)
      by (intros R HR; by apply (letregion_valid lab ks R Hv HR)).
    assert (Hno : rule_name (lrule lab) ≠ NLetRegionR → letregion_of lab = None).
    { intros Hn. destruct (letregion_of lab) as [R|] eqn:E; [|done]. exfalso. apply Hn.
      by apply (letregion_valid lab ks R Hv E). }
    cbn [MustAgree]. destruct (rule_name (lrule lab)) eqn:Er; try done; intros H.
    - destruct H as [H|[H _]]; [apply (Hm 0)|apply (Hm 1)]; try done; left; by apply Hno.
    - apply (Hm 0); [left; by apply Hno|done].
    - destruct H as [(i & M & _ & HM & Hq)|((i & k & _ & Hk & Hwk) & _)].
      + apply (Hm i); [left; by apply Hno|by exists M].
      + apply (Hw i k); [by apply Hno|done|done].
    - destruct H as [H|[H _]]; [by apply Hown|apply (Hm 0); [left; by apply Hno|done]].
    - destruct H as [H|[H _]]; [by apply Hown|apply (Hm 0); [left; by apply Hno|done]].
    - destruct H as [H|[H _]]; [by apply Hown|apply (Hm 0); [left; by apply Hno|done]].
    - destruct H as [H|[H _]]; [by apply Hown|apply (Hm 0); [left; by apply Hno|done]].
    - destruct H as [H Hne]. apply (Hm 0); [|done].
      destruct (letregion_of lab) as [R|] eqn:E; [right; exists R; split; [done|]|by left].
      intros <-. by apply Hne.
  Qed.
End dom.
