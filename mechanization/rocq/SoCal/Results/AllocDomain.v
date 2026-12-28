(** * Allocation-domain invariants: lem:aenv-domain-grows, lem:phi-monotone

    On valid typing trees, compared extensionally:
    - [lem_aenv_domain_grows]: a clause-complete derivation of an expression or
      clause judgment has input and output allocation environments with
      equal region domains (lem:aenv-domain-grows);
    - [phi_monotone_out]: under the same hypothesis, a region started in the
      input is started in the output (lem:phi-monotone, outward part);
    - [phi_monotone_in]: at a clause-complete derivation, from a node to any
      strict descendant occurrence, the domain can only grow and a started
      region stays started (lem:phi-monotone, inward part).

    The source states lem:phi-monotone under [⊢data]. The proofs here do not
    use it; [lem_phi_monotone] restates the lemma with that hypothesis.
    No result assumes total families, finite support or configuration
    well-formedness. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Names Results.Names Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing.

(** ** The allocation environments a judgment is read at and writes *)

Definition jin (J : Judg) : option AEnv :=
  match J with JExp j => Some (ac_A (ej_in j)) | JPat j => Some (ac_A (pj_in j)) | _ => None end.
Definition jout (J : Judg) : option AEnv :=
  match J with JExp j => Some (ac_A (ej_out j)) | JPat j => Some (ac_A (pj_out j)) | _ => None end.

(** Every region started in [A] is started in [A']. *)
Definition StartedIncl (A A' : AEnv) : Prop :=
  ∀ R f, A !! R = Some (Started f) → ∃ g, A' !! R = Some (Started g).

Lemma StartedIncl_refl A : StartedIncl A A.
Proof. intros R f H. by exists f. Qed.

Lemma StartedIncl_trans A1 A2 A3 : StartedIncl A1 A2 → StartedIncl A2 A3 → StartedIncl A1 A3.
Proof. intros H1 H2 R f H. destruct (H1 R f H) as [g Hg]. by apply (H2 R g). Qed.

Lemma StartedIncl_eq A1 A2 : AEnvEq A1 A2 → StartedIncl A1 A2.
Proof. intros H R f Hf. destruct (AEnvEq_started A1 A2 R f H Hf) as (g & Hg & _). by exists g. Qed.

(** ** The operations: their domains and startedness *)

Section ops.
  Context {DD : Decls} {Θ : Theta}.

  Lemma dom_desc A R π L A' : opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A') → dom A' = dom A.
  Proof.
    destruct (a_desc DD Θ A R π L) eqn:E; [|done]. simpl. intros H.
    apply a_desc_Some in E as (τR & f & _ & _ & Ha & ->). rewrite <-(AEnvEq_dom_eq _ _ H), dom_insert_L.
    apply elem_of_dom_2 in Ha. set_solver.
  Qed.

  Lemma started_desc A R π L A' : opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A') → StartedIncl A A'.
  Proof.
    destruct (a_desc DD Θ A R π L) eqn:E; [|done]. simpl. intros H.
    apply a_desc_Some in E as (τR & f & _ & _ & Ha & ->). eapply StartedIncl_trans; [|by apply StartedIncl_eq].
    intros R' f' Hf'. destruct (decide (R' = R)) as [->|]; [rewrite lookup_insert; by eexists|].
    rewrite lookup_insert_ne by done. by exists f'.
  Qed.

  Lemma dom_point A R π L A' : opt_rel AEnvEq (a_point DD Θ A R π L) (Some A') → dom A' = dom A.
  Proof.
    destruct (a_point DD Θ A R π L) eqn:E; [|done]. simpl. intros H.
    apply a_point_Some in E as (τR & f & _ & _ & Ha & ->). rewrite <-(AEnvEq_dom_eq _ _ H), dom_insert_L.
    apply elem_of_dom_2 in Ha. set_solver.
  Qed.

  Lemma started_point A R π L A' : opt_rel AEnvEq (a_point DD Θ A R π L) (Some A') → StartedIncl A A'.
  Proof.
    destruct (a_point DD Θ A R π L) eqn:E; [|done]. simpl. intros H.
    apply a_point_Some in E as (τR & f & _ & _ & Ha & ->). eapply StartedIncl_trans; [|by apply StartedIncl_eq].
    intros R' f' Hf'. destruct (decide (R' = R)) as [->|]; [rewrite lookup_insert; by eexists|].
    rewrite lookup_insert_ne by done. by exists f'.
  Qed.

  (** A start at a region the environment already keys. *)
  Lemma dom_start A R L A' : is_Some (A !! R) → opt_rel AEnvEq (a_start DD Θ A R L) (Some A') → dom A' = dom A.
  Proof.
    intros HR. destruct (a_start DD Θ A R L) eqn:E; [|done]. simpl. intros H.
    apply a_start_Some in E as (τR & _ & ->). rewrite <-(AEnvEq_dom_eq _ _ H), dom_insert_L.
    apply elem_of_dom in HR. set_solver.
  Qed.

  Lemma started_start A R L A' : opt_rel AEnvEq (a_start DD Θ A R L) (Some A') → StartedIncl A A'.
  Proof.
    destruct (a_start DD Θ A R L) eqn:E; [|done]. simpl. intros H.
    apply a_start_Some in E as (τR & _ & ->). eapply StartedIncl_trans; [|by apply StartedIncl_eq].
    intros R' f' Hf'. destruct (decide (R' = R)) as [->|]; [rewrite lookup_insert; by eexists|].
    rewrite lookup_insert_ne by done. by exists f'.
  Qed.

  Lemma insert_cases A R A' :
    opt_rel AEnvEq (a_insert A R) (Some A') → A !! R = None ∧ AEnvEq A' (<[R := Unstarted]> A).
  Proof.
    destruct (a_insert A R) eqn:E; [|done]. simpl. intros H.
    apply a_insert_Some in E as [HR ->]. split; [done|by symmetry].
  Qed.
End ops.

(** ** lem:aenv-domain-grows and lem:phi-monotone, outward *)

Section domain.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma ExpPrem_io Θ PG PA PN PU e t PO c :
    ExpPrem Θ PG PA PN PU e t PO c →
    ∃ Ac Oc, jin c = Some Ac ∧ PA Ac ∧ jout c = Some (ac_A Oc) ∧ PO Oc.
  Proof. intros (G & Ac & Nc & Uc & Oc & -> & _ & HA & _ & _ & HO)%ExpPrem_inv. by exists Ac, Oc. Qed.

  Lemma PatPrem_io Θ s PG PA PN PU p t PO c :
    PatPrem Θ s PG PA PN PU p t PO c →
    ∃ Ac Oc, jin c = Some Ac ∧ PA Ac ∧ jout c = Some (ac_A Oc) ∧ PO Oc.
  Proof. intros (G & Ac & Nc & Uc & Oc & -> & _ & HA & _ & _ & HO)%PatPrem_inv. by exists Ac, Oc. Qed.

  (** The two outward invariants together, one induction. *)
  Definition IOInv (A A' : AEnv) : Prop := dom A' = dom A ∧ StartedIncl A A'.

  Lemma IOInv_eq A A' : AEnvEq A A' → IOInv A A'.
  Proof. intros H. split; [symmetry; by apply AEnvEq_dom_eq|by apply StartedIncl_eq]. Qed.

  Lemma IOInv_trans A1 A2 A3 : IOInv A1 A2 → IOInv A2 A3 → IOInv A1 A3.
  Proof. intros [H1 S1] [H2 S2]. split; [congruence|by eapply StartedIncl_trans]. Qed.

  Ltac child_io IH k Hk H :=
    let Ac := fresh "Ac" in let Oc := fresh "Oc" in let Hin := fresh "Hin" in let HA := fresh "HA" in
    let Hout := fresh "Hout" in let HO := fresh "HO" in
    destruct H as (Ac & Oc & Hin & HA & Hout & HO);
    pose proof (IH k Hk _ _ Hin Hout).

  Theorem alloc_io t :
    TValid DD FD t → ClauseComplete t →
    ∀ A A', jin (tconcl t) = Some A → jout (tconcl t) = Some A' → IOInv A A'.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc A A' Hin Hout.
    assert (IHk : ∀ k, k ∈ ks → ∀ A A', jin (tconcl k) = Some A → jout (tconcl k) = Some A' → IOInv A A').
    { pose proof Hv as Hv'. rewrite TValid_node in Hv'. apply ClauseComplete_node in Hcc as [_ Hcck].
      intros k Hk. rewrite Forall_forall in IH, Hcck. apply IH; [done| |by apply Hcck].
      destruct Hv' as [_ Hall]. rewrite Forall_forall in Hall. by apply Hall. }
    assert (Hccr : ∀ n, case_clauses lab = Some n → 1 ≤ n) by (apply ClauseComplete_node in Hcc; apply Hcc).
    destruct lab as [r J]. unfold tconcl in Hin, Hout. simpl in Hin, Hout.
    destruct J as [[Θ [Γ Σ C] [A0 N U] e t [A0' N' U']]|[Θ s [Γ Σ C] [A0 N U] p t [A0' N' U']]|j|j];
      simpl in Hin, Hout; try discriminate; injection Hin as <-; injection Hout as <-.
    - destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R L];
        try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      + apply adequacy_Var in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & HO & _). by apply IOInv_eq; symmetry.
      + apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & HO & _). by apply IOInv_eq; symmetry.
      + destruct e as [|f locs args| | | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_App in Hv as (Hr & _). simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _). apply IOInv_eq. by symmetry.
      + destruct e as [| |K l args| | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Data in Hv as (Hr & _). unfold Rule_Data in Hr. simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _).
        split; [by eapply dom_desc|by eapply started_desc].
      + destruct e as [| | |x t1 e1 e2| | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
        apply ExpPrem_io in H0 as (Ac0 & Oc0 & Hi0 & HA0 & Ho0 & HO0).
        apply ExpPrem_io in H1 as (Ac1 & Oc1 & Hi1 & HA1 & Ho1 & HO1).
        pose proof (IHk k0 ltac:(left) _ _ Hi0 Ho0) as I0. pose proof (IHk k1 ltac:(right; left) _ _ Hi1 Ho1) as I1.
        destruct HO0 as (HM0 & _), HO1 as (HM1 & _). simpl in *.
        eapply IOInv_trans; [apply IOInv_eq, HA0|]. eapply IOInv_trans; [exact I0|].
        eapply IOInv_trans; [apply IOInv_eq; symmetry; exact HM0|]. eapply IOInv_trans; [apply IOInv_eq, HA1|].
        eapply IOInv_trans; [exact I1|]. apply IOInv_eq. by symmetry.
      + destruct e as [| | | | | |v pats];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        specialize (Hccr (length pats) eq_refl).
        apply adequacy_Case in Hv as (Hr & Hlen & _ & Hl).
        destruct pats as [|p0 pats]; [simpl in Hccr; lia|].
        destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [rewrite Hlen; simpl; lia|].
        destruct (Hl 0 p0 k eq_refl Hk) as [_ Hc]. apply PatPrem_io in Hc as (Ac & Oc & Hi & HA & Ho & HO).
        pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) _ _ Hi Ho) as I.
        destruct HO as (HM & _). simpl in *.
        eapply IOInv_trans; [apply IOInv_eq, HA|]. eapply IOInv_trans; [exact I|]. apply IOInv_eq. by symmetry.
      + destruct e as [| | | |l [R τ| | |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Start in Hv as (Hr & k & -> & _ & H0). unfold Rule_Start in Hr. simpl in Hr.
        destruct Hr as (_ & Hphi & _). apply Observe_phi_iff in Hphi as [HRu _].
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. destruct HO as (HM & _). simpl in *.
        eapply IOInv_trans; [split; [by eapply dom_start|by eapply started_start]|].
        eapply IOInv_trans; [exact I|]. apply IOInv_eq. by symmetry.
      + destruct e as [| | | |l [|l' K| |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Tags in Hv as (_ & k & -> & _ & H0).
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. destruct HO as (HM & _). simpl in *.
        eapply IOInv_trans; [split; [by eapply dom_desc|by eapply started_desc]|].
        eapply IOInv_trans; [exact I|]. apply IOInv_eq. by symmetry.
      + destruct e as [| | | |l [| | |l' K jj t0] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Field in Hv as (_ & k & -> & _ & H0).
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. destruct HO as (HM & _). simpl in *.
        eapply IOInv_trans; [split; [by eapply dom_point|by eapply started_point]|].
        eapply IOInv_trans; [exact I|]. apply IOInv_eq. by symmetry.
      + destruct e as [| | | |l [| |t'|] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_After in Hv as (_ & k & -> & _ & H0).
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. destruct HO as (HM & _). simpl in *.
        eapply IOInv_trans; [split; [by eapply dom_desc|by eapply started_desc]|].
        eapply IOInv_trans; [exact I|]. apply IOInv_eq. by symmetry.
      + destruct e as [| | | | |R τa e0|];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & H0). unfold Rule_LetRegion in Hr. simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & HAout & _).
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as [Id Is]. destruct HO as (HM & _ & _).
        apply insert_cases in HA as [HRn HAc].
        (* the body's input is [A[R ↦ φ]], its output [A''], ours [A'' ∖ R] *)
        assert (Hd2 : dom A2 = {[R]} ∪ dom A0).
        { rewrite <-(AEnvEq_dom_eq _ _ HM), Id, (AEnvEq_dom_eq _ _ HAc), dom_insert_L. done. }
        split.
        * rewrite (AEnvEq_dom_eq _ _ HAout). unfold a_remove. rewrite dom_delete_L, Hd2.
          apply not_elem_of_dom in HRn. set_solver.
        * intros R' f Hf. assert (Hne : R' ≠ R) by (intros ->; congruence).
          destruct (AEnvEq_started (<[R := Unstarted]> A0) Ac R' f (symmetry HAc)
            ltac:(by rewrite lookup_insert_ne)) as (g & Hg & _).
          destruct (Is R' g Hg) as [g' Hg'].
          destruct (AEnvEq_started _ _ R' g' HM Hg') as (g'' & Hg'' & _).
          apply (StartedIncl_eq _ _ (symmetry HAout) R' g''). unfold a_remove. by rewrite lookup_delete_ne.
    - destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      destruct p as [K bs e0]. apply adequacy_Pattern in Hv as (_ & k & -> & _ & H0).
      apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & Ho & HO).
      pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. destruct HO as (HM & _). simpl in *.
      eapply IOInv_trans; [apply IOInv_eq, HA|]. eapply IOInv_trans; [exact I|]. apply IOInv_eq. by symmetry.
  Qed.
End domain.

(** ** Subderivations of valid, clause-complete trees *)

Section sub.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma TValid_child lab ks i k : TValid DD FD (RNode lab ks) → ks !! i = Some k → TValid DD FD k.
  Proof. rewrite TValid_node. intros [_ Hv] Hk. by eapply Forall_lookup_1. Qed.

  Lemma ClauseComplete_child lab ks i k : ClauseComplete (RNode lab ks) → ks !! i = Some k → ClauseComplete k.
  Proof. intros [_ Hc]%ClauseComplete_node Hk. by eapply Forall_lookup_1. Qed.

  Lemma TValid_subtree t p s : TValid DD FD t → subtree_at t p = Some s → TValid DD FD s.
  Proof.
    revert t. induction p as [|i p IH]; intros [lab ks] Hv Hs; simpl in Hs; [by injection Hs as <-|].
    destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs. eapply IH; [|exact Hs]. by eapply TValid_child.
  Qed.

  Lemma ClauseComplete_subtree t p s : ClauseComplete t → subtree_at t p = Some s → ClauseComplete s.
  Proof.
    revert t. induction p as [|i p IH]; intros [lab ks] Hc Hs; simpl in Hs; [by injection Hs as <-|].
    destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs. eapply IH; [|exact Hs]. by eapply ClauseComplete_child.
  Qed.

  (** *** lem:aenv-domain-grows *)

  Theorem lem_aenv_domain_grows t A A' :
    TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A → jout (tconcl t) = Some A' → dom A' = dom A.
  Proof. intros Hv Hc Hi Ho. by destruct (alloc_io t Hv Hc A A' Hi Ho). Qed.

  (** Its stated consequence. *)
  Corollary aenv_domain_incl t A A' :
    TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A → jout (tconcl t) = Some A' → dom A ⊆ dom A'.
  Proof. intros Hv Hc Hi Ho. by rewrite (lem_aenv_domain_grows t A A' Hv Hc Hi Ho). Qed.

  (** *** lem:phi-monotone, outward *)

  Theorem phi_monotone_out t A A' :
    TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A → jout (tconcl t) = Some A' → StartedIncl A A'.
  Proof. intros Hv Hc Hi Ho. by destruct (alloc_io t Hv Hc A A' Hi Ho). Qed.

  (** *** lem:phi-monotone, inward *)

  Definition InInv (A A' : AEnv) : Prop := dom A ⊆ dom A' ∧ StartedIncl A A'.

  Lemma InInv_refl A : InInv A A.
  Proof. split; [done|apply StartedIncl_refl]. Qed.

  Lemma InInv_trans A1 A2 A3 : InInv A1 A2 → InInv A2 A3 → InInv A1 A3.
  Proof. intros [H1 S1] [H2 S2]. split; [set_solver|by eapply StartedIncl_trans]. Qed.

  Lemma InInv_eq A A' : AEnvEq A A' → InInv A A'.
  Proof. intros H. split; [by rewrite (AEnvEq_dom_eq _ _ H)|by apply StartedIncl_eq]. Qed.

  Lemma InInv_io A A' : IOInv A A' → InInv A A'.
  Proof. intros [H S]. split; [by rewrite H|done]. Qed.

  Ltac bad Hv := apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.

  (** One step, from a node's input to its [i]-th child's. At T-Let's
      second premise the bridge is the first premise's outward result
      ([alloc_io]), proved by its own induction. *)
  Lemma inward_step lab ks i k A :
    TValid DD FD (RNode lab ks) → ClauseComplete (RNode lab ks) → ks !! i = Some k →
    jin (lconcl lab) = Some A → ∃ Ak, jin (tconcl k) = Some Ak ∧ InInv A Ak.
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
        exists Ac. split; [done|by apply InInv_eq].
      + destruct e as [| |K l args| | | |]; try (bad Hv).
        apply adequacy_Data in Hv as (_ & Hlen & Hl).
        destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hl i v k Hvi Hk) as (_ & Hlo & Hhi).
        destruct (decide (i < num_factored τs (lty_ty t))) as [Hm|Hm].
        * destruct (Hlo Hm) as (τj & _ & H). apply ExpPrem_io in H as (Ac & Oc & Hi & HA & _).
          exists Ac. split; [done|by apply InInv_eq].
        * destruct (Hhi ltac:(lia)) as (a & _ & H). apply ExpPrem_io in H as (Ac & Oc & Hi & HA & _).
          exists Ac. split; [done|by apply InInv_eq].
      + destruct e as [| | |x t1 e1 e2| | |]; try (bad Hv).
        apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
        apply ExpPrem_io in H0 as (Ac0 & Oc0 & Hi0 & HA0 & Ho0 & HO0).
        destruct i as [|[|i]]; simpl in Hk; simplify_eq.
        * exists Ac0. split; [done|by apply InInv_eq].
        * apply ExpPrem_io in H1 as (Ac1 & Oc1 & Hi1 & HA1 & _).
          exists Ac1. split; [done|]. destruct HO0 as (HM0 & _).
          pose proof (alloc_io k0 Hv0 (Hck 0 k0 eq_refl) _ _ Hi0 Ho0) as I0.
          eapply InInv_trans; [apply InInv_eq, HA0|]. eapply InInv_trans; [apply InInv_io, I0|].
          eapply InInv_trans; [apply InInv_eq; symmetry; exact HM0|]. by apply InInv_eq.
      + destruct e as [| | | | | |v pats]; try (bad Hv).
        apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & _ & H0) & Hl).
        destruct i as [|i].
        * rewrite Hk0 in Hk. injection Hk as <-. apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _).
          exists Ac. split; [done|by apply InInv_eq].
        * destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
          destruct (Hl i p k Hp Hk) as [_ H]. apply PatPrem_io in H as (Ac & Oc & Hi & HA & _).
          exists Ac. split; [done|by apply InInv_eq].
      + destruct e as [| | | |l [R τ| | |] e0| |]; try (bad Hv).
        apply adequacy_Start in Hv as (Hr & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        unfold Rule_Start in Hr. simpl in Hr. destruct Hr as (_ & Hphi & _). apply Observe_phi_iff in Hphi as [HRu _].
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        apply InInv_io. split; [by eapply dom_start|by eapply started_start].
      + destruct e as [| | | |l [|l' K| |] e0| |]; try (bad Hv).
        apply adequacy_Tags in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        apply InInv_io. split; [by eapply dom_desc|by eapply started_desc].
      + destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try (bad Hv).
        apply adequacy_Field in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        apply InInv_io. split; [by eapply dom_point|by eapply started_point].
      + destruct e as [| | | |l [| |t'|] e0| |]; try (bad Hv).
        apply adequacy_After in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        apply InInv_io. split; [by eapply dom_desc|by eapply started_desc].
      + destruct e as [| | | | |R τa e0|]; try (bad Hv).
        apply adequacy_LetRegion in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
        apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|].
        apply insert_cases in HA as [HRn HAc]. eapply InInv_trans; [|apply InInv_eq; symmetry; exact HAc].
        split; [rewrite dom_insert_L; set_solver|].
        intros R' f Hf. exists f. rewrite lookup_insert_ne; [done|]. intros ->. congruence.
    - destruct r; try (bad Hv). destruct p as [K bs e0].
      apply adequacy_Pattern in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; simplify_eq.
      apply ExpPrem_io in H0 as (Ac & Oc & Hi & HA & _). exists Ac. split; [done|by apply InInv_eq].
  Qed.

  (** Inward, from the root of a clause-complete derivation to the input of
      any occurrence strictly below it, by address. *)
  Theorem phi_monotone_in t p s A :
    TValid DD FD t → ClauseComplete t → subtree_at t p = Some s → p ≠ [] →
    jin (tconcl t) = Some A → ∃ As, jin (tconcl s) = Some As ∧ InInv A As.
  Proof.
    revert t A. induction p as [|i p IH]; intros [lab ks] A Hv Hc Hs Hne Hin; [done|].
    simpl in Hs. destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs.
    destruct (inward_step lab ks i k A Hv Hc Hk Hin) as (Ak & Hik & Iak).
    destruct p as [|j p].
    - simpl in Hs. injection Hs as <-. by exists Ak.
    - destruct (IH k Ak (TValid_child _ _ _ _ Hv Hk) (ClauseComplete_child _ _ _ _ Hc Hk) Hs ltac:(done) Hik)
        as (As & His & Ias).
      exists As. split; [done|]. by eapply InInv_trans.
  Qed.

  (** The same between any node and a strict descendant: [J] at address [q],
      [J'] at [q ++ p] with [p ≠ []]. *)
  Corollary phi_monotone_in_nodes t q p sJ sJ' A :
    TValid DD FD t → ClauseComplete t → subtree_at t q = Some sJ → subtree_at t (q ++ p) = Some sJ' → p ≠ [] →
    jin (tconcl sJ) = Some A → ∃ A', jin (tconcl sJ') = Some A' ∧ InInv A A'.
  Proof.
    intros Hv Hc HJ HJ' Hne Hin. rewrite subtree_at_app, HJ in HJ'. simpl in HJ'.
    eapply phi_monotone_in; [by eapply TValid_subtree|by eapply ClauseComplete_subtree|exact HJ'|done|done].
  Qed.

  (** lem:phi-monotone as the source states it, with its [⊢data] hypothesis
      (unused by the proofs). *)
  Corollary lem_phi_monotone t q p sJ sJ' A A0 A0' :
    WfDecl DD → TValid DD FD t → ClauseComplete t →
    (subtree_at t q = Some sJ → subtree_at t (q ++ p) = Some sJ' → p ≠ [] →
     jin (tconcl sJ) = Some A → ∃ A', jin (tconcl sJ') = Some A' ∧ InInv A A') ∧
    (jin (tconcl t) = Some A0 → jout (tconcl t) = Some A0' → StartedIncl A0 A0').
  Proof.
    intros _ Hv Hc. split.
    - intros H1 H2 H3 H4. eapply phi_monotone_in_nodes; [exact Hv|exact Hc|exact H1|exact H2|exact H3|exact H4].
    - intros H1 H2. eapply phi_monotone_out; [exact Hv|exact Hc|exact H1|exact H2].
  Qed.
End sub.
