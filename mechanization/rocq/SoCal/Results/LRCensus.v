(** * Where a derivation's output families and consumable members come from

    Lean [Results/PreservationLR.lean] ([HasType.famCensus], [HasType.uCensus]).
    The two censuses lem:preservation-lr reads at T-LetRegion's body, for
    valid, clause-complete trees:

    - [fam_census]: at a region [R], every atom an output family holds is
      one the input family there holds, or a name of the subject. A family
      changes only at a [letloc] (its bound atom) or a T-DataConstructor (its
      destination's atom). Region insertion and removal carry no atom. Each
      node is read at its own [Θ], and the region [R] is fixed.
    - [u_census]: every output consumable member is an input member or a
      location the subject names, both its atom and its region. This is
      lem:claim-removal's provenance consequence
      ([SoCal.Results.ClaimRemoval.lem_claim_removal]), with the
      introducing node's own location read off its rule and its subject
      a subterm of the root's ([SoCal.Results.BinderScope.desc_subject]).

    No finiteness of any family's support is read. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing
  Results.AllocDomain Results.OutputAtoms Flow Results.Flow Results.Nursery Results.ClaimFlow Results.BinderScope
  Results.ClaimRemoval.

(** The subject's names. *)
Definition jnames (J : Judg) : list Name :=
  match J with JExp j => expr_names (ej_e j) | JPat j => pat_names (pj_pat j) | _ => [] end.

(** Every atom a family of [A] holds at [R] satisfies [X]. *)
Definition FamIn (A : AEnv) (R : Region) (X : Atom → Prop) : Prop :=
  ∀ f π a, A !! R = Some (Started f) → f π = Some a → X a.

(** From [A] to [A'], a family at [R] gains only atoms in [Y]. *)
Definition FamStep (R : Region) (Y : Atom → Prop) (A A' : AEnv) : Prop :=
  ∀ X, FamIn A R X → FamIn A' R (λ a, X a ∨ Y a).

Lemma FamIn_eq A A' R X : AEnvEq A A' → FamIn A R X → FamIn A' R X.
Proof.
  intros H HX f π a Hf Ha. specialize (H R). rewrite Hf in H.
  destruct (A !! R) as [[|g]|] eqn:E; simpl in H; try done. apply (HX g π a E). by rewrite H.
Qed.

Lemma FamStep_eq R Y A A' : AEnvEq A A' → FamStep R Y A A'.
Proof. intros H X HX. eapply FamIn_eq; [exact H|]. intros f π a Hf Ha. left. by apply (HX f π a). Qed.

Lemma FamStep_trans R Y A1 A2 A3 : FamStep R Y A1 A2 → FamStep R Y A2 A3 → FamStep R Y A1 A3.
Proof. intros H1 H2 X HX f π a Hf Ha. destruct (H2 _ (H1 X HX) f π a Hf Ha) as [[?|?]|?]; tauto. Qed.

Lemma FamStep_names R (l1 l2 : list Name) A A' :
  FamStep R (λ a, NAtom a ∈ l1) A A' → l1 ⊆ l2 → FamStep R (λ a, NAtom a ∈ l2) A A'.
Proof. intros H Hs X HX f π a Hf Ha. destruct (H X HX f π a Hf Ha); [by left|right; by apply Hs]. Qed.

Section ops.
  Context {DD : Decls} {Θ : Theta}.

  Lemma FamStep_desc R Y A R' π L A' :
    Y L → opt_rel AEnvEq (a_desc DD Θ A R' π L) (Some A') → FamStep R Y A A'.
  Proof.
    intros HL. destruct (a_desc DD Θ A R' π L) as [A0|] eqn:E; [|done]. simpl. intros H.
    apply a_desc_Some in E as (τR & f0 & _ & _ & Hf0 & ->). eapply FamStep_trans; [|by apply FamStep_eq].
    intros X HX f π' a Hf Ha. destruct (decide (R = R')) as [->|Hne].
    - rewrite lookup_insert in Hf. injection Hf as <-. unfold fam_desc in Ha.
      case_decide; [injection Ha as <-; by right|left; by apply (HX f0 π')].
    - rewrite lookup_insert_ne in Hf by done. left. by apply (HX f π').
  Qed.

  Lemma FamStep_point R Y A R' π L A' :
    Y L → opt_rel AEnvEq (a_point DD Θ A R' π L) (Some A') → FamStep R Y A A'.
  Proof.
    intros HL. destruct (a_point DD Θ A R' π L) as [A0|] eqn:E; [|done]. simpl. intros H.
    apply a_point_Some in E as (τR & f0 & _ & _ & Hf0 & ->). eapply FamStep_trans; [|by apply FamStep_eq].
    intros X HX f π' a Hf Ha. destruct (decide (R = R')) as [->|Hne].
    - rewrite lookup_insert in Hf. injection Hf as <-. unfold fam_point in Ha.
      case_decide; [injection Ha as <-; by right|left; by apply (HX f0 π')].
    - rewrite lookup_insert_ne in Hf by done. left. by apply (HX f π').
  Qed.

  Lemma FamStep_start R Y A R' L A' :
    Y L → opt_rel AEnvEq (a_start DD Θ A R' L) (Some A') → FamStep R Y A A'.
  Proof.
    intros HL. destruct (a_start DD Θ A R' L) as [A0|] eqn:E; [|done]. simpl. intros H.
    apply a_start_Some in E as (τR & _ & ->). eapply FamStep_trans; [|by apply FamStep_eq].
    intros X HX f π' a Hf Ha. destruct (decide (R = R')) as [->|Hne].
    - rewrite lookup_insert in Hf. injection Hf as <-. unfold fam_const in Ha.
      case_decide; [injection Ha as <-; by right|done].
    - rewrite lookup_insert_ne in Hf by done. left. by apply (HX f π').
  Qed.

  Lemma FamStep_insert R Y A R' A' : opt_rel AEnvEq (a_insert A R') (Some A') → FamStep R Y A A'.
  Proof.
    intros H. apply insert_cases in H as [_ H]. intros X HX.
    apply (FamIn_eq (<[R' := Unstarted]> A)); [by symmetry|]. intros f π a Hf Ha.
    destruct (decide (R = R')) as [->|Hne]; [by rewrite lookup_insert in Hf|].
    rewrite lookup_insert_ne in Hf by done. left. by apply (HX f π).
  Qed.

  Lemma FamStep_remove R Y A R' : FamStep R Y A (a_remove A R').
  Proof.
    intros X HX f π a Hf Ha. unfold a_remove in Hf. destruct (decide (R = R')) as [->|Hne];
      [by rewrite lookup_delete in Hf|]. rewrite lookup_delete_ne in Hf by done. left. by apply (HX f π).
  Qed.
End ops.

Section census.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma ExpPrem_ion Θ PG PA PN PU e t PO c :
    ExpPrem Θ PG PA PN PU e t PO c →
    ∃ Ac Oc, jin c = Some Ac ∧ PA Ac ∧ jout c = Some (ac_A Oc) ∧ PO Oc ∧ jnames c = expr_names e.
  Proof. intros (G & Ac & Nc & Uc & Oc & -> & _ & HA & _ & _ & HO)%ExpPrem_inv. by exists Ac, Oc. Qed.

  Lemma PatPrem_ion Θ s PG PA PN PU p t PO c :
    PatPrem Θ s PG PA PN PU p t PO c →
    ∃ Ac Oc, jin c = Some Ac ∧ PA Ac ∧ jout c = Some (ac_A Oc) ∧ PO Oc ∧ jnames c = pat_names p.
  Proof. intros (G & Ac & Nc & Uc & Oc & -> & _ & HA & _ & _ & HO)%PatPrem_inv. by exists Ac, Oc. Qed.

  Local Ltac nm := intros ? ?; cbn [expr_names pat_names loc_names pos_names lty_names] in *; set_solver.

  Theorem fam_census t :
    TValid DD FD t → ClauseComplete t →
    ∀ A A', jin (tconcl t) = Some A → jout (tconcl t) = Some A' →
    ∀ R, FamStep R (λ a, NAtom a ∈ jnames (tconcl t)) A A'.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc A A' Hin Hout R.
    assert (IHk : ∀ k, k ∈ ks → ∀ A A', jin (tconcl k) = Some A → jout (tconcl k) = Some A' →
      FamStep R (λ a, NAtom a ∈ jnames (tconcl k)) A A').
    { pose proof Hv as Hv'. rewrite TValid_node in Hv'. apply ClauseComplete_node in Hcc as [_ Hcck].
      intros k Hk. rewrite Forall_forall in IH, Hcck. intros A1 A1' H1 H2. apply IH; [done| |by apply Hcck|done|done].
      destruct Hv' as [_ Hall]. rewrite Forall_forall in Hall. by apply Hall. }
    assert (Hccr : ∀ n, case_clauses lab = Some n → 1 ≤ n) by (apply ClauseComplete_node in Hcc; apply Hcc).
    destruct lab as [r J]. unfold tconcl in Hin, Hout |- *. simpl in Hin, Hout |- *.
    destruct J as [[Θ [Γ Σ C] [A0 N U] e t [A0' N' U']]|[Θ s [Γ Σ C] [A0 N U] p t [A0' N' U']]|j|j];
      simpl in Hin, Hout |- *; try discriminate; injection Hin as <-; injection Hout as <-.
    - destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R' L'];
        try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      + apply adequacy_Var in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & HO & _). by apply FamStep_eq; symmetry.
      + apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
        destruct Hr as (_ & _ & _ & HO & _). by apply FamStep_eq; symmetry.
      + destruct e as [|f locs args| | | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_App in Hv as (Hr & _). simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _). apply FamStep_eq. by symmetry.
      + destruct e as [| |K l args| | | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Data in Hv as (Hr & _). unfold Rule_Data in Hr. simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _).
        eapply FamStep_desc; [|exact HA]. cbn [expr_names loc_names]. set_solver.
      + destruct e as [| | |x t1 e1 e2| | |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
        apply ExpPrem_ion in H0 as (Ac0 & Oc0 & Hi0 & HA0 & Ho0 & HO0 & Hn0).
        apply ExpPrem_ion in H1 as (Ac1 & Oc1 & Hi1 & HA1 & Ho1 & HO1 & Hn1).
        pose proof (IHk k0 ltac:(left) _ _ Hi0 Ho0) as I0. pose proof (IHk k1 ltac:(right; left) _ _ Hi1 Ho1) as I1.
        rewrite Hn0 in I0. rewrite Hn1 in I1.
        apply (FamStep_names _ _ (expr_names (ELet x t1 e1 e2))) in I0; [|nm].
        apply (FamStep_names _ _ (expr_names (ELet x t1 e1 e2))) in I1; [|nm].
        destruct HO0 as (HM0 & _), HO1 as (HM1 & _). simpl in *.
        eapply FamStep_trans; [apply FamStep_eq, HA0|]. eapply FamStep_trans; [exact I0|].
        eapply FamStep_trans; [apply FamStep_eq; symmetry; exact HM0|]. eapply FamStep_trans; [apply FamStep_eq, HA1|].
        eapply FamStep_trans; [exact I1|]. apply FamStep_eq. by symmetry.
      + destruct e as [| | | | | |v pats];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        specialize (Hccr (length pats) eq_refl).
        apply adequacy_Case in Hv as (Hr & Hlen & _ & Hl).
        destruct pats as [|p0 pats]; [simpl in Hccr; lia|].
        destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [rewrite Hlen; simpl; lia|].
        destruct (Hl 0 p0 k eq_refl Hk) as [_ Hc]. apply PatPrem_ion in Hc as (Ac & Oc & Hi & HA & Ho & HO & Hn).
        pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) _ _ Hi Ho) as I. rewrite Hn in I.
        apply (FamStep_names _ _ (expr_names (ECase v (p0 :: pats)))) in I; [|nm].
        destruct HO as (HM & _). simpl in *.
        eapply FamStep_trans; [apply FamStep_eq, HA|]. eapply FamStep_trans; [exact I|]. apply FamStep_eq. by symmetry.
      + destruct e as [| | | |l [R0 τ| | |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Start in Hv as (Hr & k & -> & _ & H0).
        apply ExpPrem_ion in H0 as (Ac & Oc & Hi & HA & Ho & HO & Hn).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. rewrite Hn in I.
        apply (FamStep_names _ _ (expr_names (ELetLoc l (LStart R0 τ) e0))) in I; [|nm].
        destruct HO as (HM & _). simpl in *.
        eapply FamStep_trans; [eapply FamStep_start; [|exact HA]; cbn [expr_names loc_names]; set_solver|].
        eapply FamStep_trans; [exact I|]. apply FamStep_eq. by symmetry.
      + destruct e as [| | | |l [|l' K| |] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Tags in Hv as (_ & k & -> & _ & H0).
        apply ExpPrem_ion in H0 as (Ac & Oc & Hi & HA & Ho & HO & Hn).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. rewrite Hn in I.
        apply (FamStep_names _ _ (expr_names (ELetLoc l (LAdvTags l' K) e0))) in I; [|nm].
        destruct HO as (HM & _). simpl in *.
        eapply FamStep_trans; [eapply FamStep_desc; [|exact HA]; cbn [expr_names loc_names]; set_solver|].
        eapply FamStep_trans; [exact I|]. apply FamStep_eq. by symmetry.
      + destruct e as [| | | |l [| | |l' K jj t0] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_Field in Hv as (_ & k & -> & _ & H0).
        apply ExpPrem_ion in H0 as (Ac & Oc & Hi & HA & Ho & HO & Hn).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. rewrite Hn in I.
        apply (FamStep_names _ _ (expr_names (ELetLoc l (LAdvField l' K jj t0) e0))) in I; [|nm].
        destruct HO as (HM & _). simpl in *.
        eapply FamStep_trans; [eapply FamStep_point; [|exact HA]; cbn [expr_names loc_names]; set_solver|].
        eapply FamStep_trans; [exact I|]. apply FamStep_eq. by symmetry.
      + destruct e as [| | | |l [| |t'|] e0| |];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_After in Hv as (_ & k & -> & _ & H0).
        apply ExpPrem_ion in H0 as (Ac & Oc & Hi & HA & Ho & HO & Hn).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. rewrite Hn in I.
        apply (FamStep_names _ _ (expr_names (ELetLoc l (LAfter t') e0))) in I; [|nm].
        destruct HO as (HM & _). simpl in *.
        eapply FamStep_trans; [eapply FamStep_desc; [|exact HA]; cbn [expr_names loc_names]; set_solver|].
        eapply FamStep_trans; [exact I|]. apply FamStep_eq. by symmetry.
      + destruct e as [| | | | |R0 τa e0|];
          try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
        apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & H0). unfold Rule_LetRegion in Hr. simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & HAout & _).
        apply ExpPrem_ion in H0 as (Ac & Oc & Hi & HA & Ho & HO & Hn).
        pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. rewrite Hn in I.
        apply (FamStep_names _ _ (expr_names (ELetRegion R0 τa e0))) in I; [|nm].
        destruct HO as (HM & _ & _).
        eapply FamStep_trans; [eapply FamStep_insert, HA|]. eapply FamStep_trans; [exact I|].
        eapply FamStep_trans; [apply FamStep_eq, HM|]. eapply FamStep_trans; [apply FamStep_remove|].
        apply FamStep_eq. by symmetry.
    - destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
      destruct p as [K bs e0]. apply adequacy_Pattern in Hv as (_ & k & -> & _ & H0).
      apply ExpPrem_ion in H0 as (Ac & Oc & Hi & HA & Ho & HO & Hn).
      pose proof (IHk k ltac:(left) _ _ Hi Ho) as I. rewrite Hn in I.
      apply (FamStep_names _ _ (pat_names (PClause K bs e0))) in I; [|nm].
      destruct HO as (HM & _). simpl in *.
      eapply FamStep_trans; [apply FamStep_eq, HA|]. eapply FamStep_trans; [exact I|]. apply FamStep_eq. by symmetry.
  Qed.

  (** At an expression root, the families of the output at [R] hold only
      the input's atoms at [R] and names of the subject. *)
  Corollary fam_census_exp t Θ G Ω e τ Ω' R :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    ∀ X, FamIn (ac_A Ω) R X → FamIn (ac_A Ω') R (λ a, X a ∨ NAtom a ∈ expr_names e).
  Proof.
    intros Hv Hcc Hc. pose proof (fam_census t Hv Hcc (ac_A Ω) (ac_A Ω')) as H. rewrite Hc in H. by apply H.
  Qed.

  (** An introduced location is a location of the introducing node's own
      subject: a constructor's destination or a call's output location. *)
  Lemma intro_names t p x :
    TValid DD FD t → IntroAt t p x →
    ∃ lab j, label_at t p = Some lab ∧ lconcl lab = JExp j ∧
      NAtom (loc_atom x) ∈ expr_names (ej_e j) ∧ NRegion (pos_region (loc_pos x)) ∈ expr_names (ej_e j).
  Proof.
    intros Hv (lab & j & Hl & Hj & Hx & Hr). exists lab, j. split_and!; [done|done| |];
    unfold label_at in Hl; destruct (subtree_at t p) as [s|] eqn:Hs; try done; injection Hl as Hl;
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs; destruct s as [lab' ks]; simpl in Hl; subst lab';
    destruct lab as [r J]; simpl in Hj, Hr; subst J; destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']];
    simpl in Hx |- *; subst x;
    (destruct Hr as [(τs & Ls & Ls' & ->)|(ts & xs & ef & ->)];
     [destruct e as [| |K l args| | | |];
        try (apply TValid_adequacy in Hvs as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction);
      apply adequacy_Data in Hvs as (Hr & _); unfold Rule_Data in Hr; simpl in Hr; destruct Hr as (Hl & _);
      rewrite Hl; cbn [expr_names loc_names pos_names]; set_solver
     |destruct e as [|f locs args| | | | |];
        try (apply TValid_adequacy in Hvs as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction);
      apply adequacy_App in Hvs as (Hr & _); simpl in Hr;
      destruct Hr as (_ & _ & _ & _ & _ & _ & Hlk & _); cbn [expr_names];
      apply elem_of_cons; right; apply elem_of_app; left; apply elem_of_list_join;
      exists (loc_names (lty_loc τ)); split; [cbn [loc_names pos_names]; set_solver|];
      apply elem_of_list_fmap; exists (lty_loc τ); split; [done|]; by eapply elem_of_list_lookup_2]).
  Qed.

  (** The consumable census: an output member is an input member, or both
      its atom and its region are names of the subject. *)
  Theorem u_census t Θ G Ω e τ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    ∀ x, x ∈ ac_U Ω' → x ∈ ac_U Ω ∨
      (NAtom (loc_atom x) ∈ expr_names e ∧ NRegion (pos_region (loc_pos x)) ∈ expr_names e).
  Proof.
    intros Hv Hcc Hc x Hx.
    assert (HJ : JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω')) by (by rewrite Hc).
    destruct (lem_claim_removal t Hv Hcc ltac:(by rewrite Hc)) as [_ Hprov].
    destruct (Hprov x) as [Hin|(p & Hp)].
    - by rewrite (BU_root t Θ G Ω τ Ω' HJ SOut).
    - by left; rewrite (BU_root t Θ G Ω τ Ω' HJ SIn) in Hin.
    - right. destruct (intro_names t p x Hv Hp) as (lab & j & Hl & Hj & Ha & Hr).
      destruct (desc_subject (DD := DD) (FD := FD) p t lab (SExp e) (SExp (ej_e j)) Hv) as (Hsub & _ & _);
        [by rewrite Hc|by rewrite Hc|done|by rewrite Hj|].
      split; by apply Hsub.
  Qed.
End census.
