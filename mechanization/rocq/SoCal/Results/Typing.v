(** * Static typing: equivalence, transport, adequacy, correspondence

    - Equivalence laws for contexts, judgments, rule data and labels.
    - Every rule's conditions and premise specifications respect those
      equivalences; so validity transports along [rtree_rel LabelEq], and
      derivability is invariant under [JudgEq].
    - Adequacy: a node is valid exactly when its rule's conditions hold and
      its children, in number and order, conclude the rule's premises and
      are valid; one statement per rule, with its premise count.
    - Derivability correspondence: [Typing J] iff some valid tree derives
      [J]. This is about which judgments hold; it identifies no proofs, and
      claims no unique derivation.
    - Rule identity, child order, addresses, roles and clause-completeness
      are invariant under tree equivalence. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Names Results.Names Traversal Deriv Chains Results.Chains Typing.

(** ** Equivalence laws *)

#[global] Instance AlCtxEq_equiv : Equivalence AlCtxEq.
Proof.
  split.
  - intros [A N U]. split_and!; [reflexivity|done|done].
  - intros [A1 N1 U1] [A2 N2 U2] (HA & HN & HU). simpl in *. split_and!; [by symmetry|done|done].
  - intros [A1 N1 U1] [A2 N2 U2] [A3 N3 U3] (HA & HN & HU) (HA' & HN' & HU'). simpl in *.
    split_and!; simpl; [by etrans|congruence|congruence].
Qed.

#[global] Instance EJEq_equiv : Equivalence EJEq.
Proof.
  split.
  - intros j. split_and!; done || reflexivity.
  - intros j1 j2 (H1 & H2 & H3 & H4 & H5 & H6). split_and!; done || by symmetry.
  - intros j1 j2 j3 (H1 & H2 & H3 & H4 & H5 & H6) (H1' & H2' & H3' & H4' & H5' & H6').
    split_and!; try congruence; by etrans.
Qed.

#[global] Instance PJEq_equiv : Equivalence PJEq.
Proof.
  split.
  - intros j. split_and!; done || reflexivity.
  - intros j1 j2 (H1 & H2 & H3 & H4 & H5 & H6 & H7). split_and!; done || by symmetry.
  - intros j1 j2 j3 (H1 & H2 & H3 & H4 & H5 & H6 & H7) (H1' & H2' & H3' & H4' & H5' & H6' & H7').
    split_and!; try congruence; by etrans.
Qed.

#[global] Instance PrJEq_equiv : Equivalence PrJEq.
Proof.
  split.
  - intros j. split_and!; done || reflexivity.
  - intros j1 j2 (H1 & H2 & H3 & H4). split_and!; done || by symmetry.
  - intros j1 j2 j3 (H1 & H2 & H3 & H4) (H1' & H2' & H3' & H4'). split_and!; try congruence; by etrans.
Qed.

#[global] Instance JudgEq_equiv : Equivalence JudgEq.
Proof.
  split.
  - intros [j|j|j|j]; simpl; reflexivity.
  - intros [j1|j1|j1|j1] [j2|j2|j2|j2]; simpl; try done; intros H; by symmetry.
  - intros [j1|j1|j1|j1] [j2|j2|j2|j2] [j3|j3|j3|j3]; simpl; try done; intros H1 H2; by etrans.
Qed.

#[global] Instance RuleEq_equiv : Equivalence RuleEq.
Proof.
  split.
  - intros []; simpl; first [done|reflexivity|split; [reflexivity|done]].
  - intros [] []; simpl; try done; try (intros H; by symmetry).
    intros [H1 H2]. split; [by symmetry|done].
  - intros [] [] []; simpl; try done; try congruence; try (intros H1 H2; by etrans).
    intros [H1 H2] [H1' H2']. split; [by etrans|congruence].
Qed.

#[global] Instance LabelEq_equiv : Equivalence LabelEq.
Proof.
  split.
  - intros l. split; reflexivity.
  - intros l1 l2 [H1 H2]. split; by symmetry.
  - intros l1 l2 l3 [H1 H2] [H1' H2']. split; by etrans.
Qed.

(** Judgment equivalence keeps the judgment form and [Θ]. *)
Lemma JudgEq_theta J1 J2 : JudgEq J1 J2 → judg_theta J1 = judg_theta J2.
Proof. destruct J1, J2; simpl; try done; [intros [? _]..|intros ->|intros [? _]]; done. Qed.

(** Leibniz-equal judgments are equivalent; the converse is not claimed. *)
Lemma JudgEq_of_eq J1 J2 : J1 = J2 → JudgEq J1 J2.
Proof. intros ->. reflexivity. Qed.

(** ** Morphisms *)

#[global] Instance MkAlCtx_proper : Proper (AEnvEq ==> eq ==> eq ==> AlCtxEq) MkAlCtx.
Proof. intros A1 A2 HA N ? <- U ? <-. split_and!; done. Qed.

#[global] Instance Some_AEnvEq_proper : Proper (AEnvEq ==> opt_rel AEnvEq) Some.
Proof. intros A1 A2 H. exact H. Qed.

#[global] Instance opt_rel_AEnvEq_equiv : Equivalence (opt_rel AEnvEq).
Proof. apply opt_rel_equiv, _. Qed.

#[global] Instance Observe_Proper DD Θ : Proper (AEnvEq ==> eq ==> eq ==> eq ==> iff) (Observe DD Θ).
Proof. intros A1 A2 H R ? <- π ? <- o ? <-. by apply Observe_proper. Qed.

#[global] Instance ObsAt_Proper DD Θ : Proper (AEnvEq ==> eq ==> eq ==> iff) (ObsAt DD Θ).
Proof. intros A1 A2 H ρ ? <- o ? <-. unfold ObsAt. by rewrite H. Qed.

#[global] Instance AFresh_Proper : Proper (eq ==> AEnvEq ==> iff) AFresh.
Proof. intros a ? <- A1 A2 H. by apply AFresh_proper. Qed.

#[global] Instance FreshCtx_Proper : Proper (eq ==> eq ==> AlCtxEq ==> iff) FreshCtx.
Proof.
  intros a ? <- G ? <- [A1 N1 U1] [A2 N2 U2] (HA & HN & HU). simpl in *. subst. unfold FreshCtx. simpl.
  by rewrite HA.
Qed.

#[global] Instance a_insert_Proper : Proper (AEnvEq ==> eq ==> opt_rel AEnvEq) a_insert.
Proof. intros A1 A2 H R ? <-. by apply a_insert_proper. Qed.

#[global] Instance a_remove_Proper : Proper (AEnvEq ==> eq ==> AEnvEq) a_remove.
Proof. intros A1 A2 H R ? <-. by apply a_remove_proper. Qed.

#[global] Instance a_start_Proper DD Θ : Proper (AEnvEq ==> eq ==> eq ==> opt_rel AEnvEq) (a_start DD Θ).
Proof. intros A1 A2 H R ? <- L ? <-. by apply a_start_proper. Qed.

#[global] Instance a_point_Proper DD Θ :
  Proper (AEnvEq ==> eq ==> eq ==> eq ==> opt_rel AEnvEq) (a_point DD Θ).
Proof. intros A1 A2 H R ? <- π ? <- L ? <-. by apply a_point_proper. Qed.

#[global] Instance a_desc_Proper DD Θ :
  Proper (AEnvEq ==> eq ==> eq ==> eq ==> opt_rel AEnvEq) (a_desc DD Θ).
Proof. intros A1 A2 H R ? <- π ? <- L ? <-. by apply a_desc_proper. Qed.

#[global] Instance StartedOnly_Proper DD Θ R L : Proper (AEnvEq ==> iff) (StartedOnly DD Θ R L).
Proof.
  intros A1 A2 H. unfold StartedOnly. split; intros (τR & HΘ & HA); exists τR; split; try done.
  - by rewrite <-H.
  - by rewrite H.
Qed.

(** ** Premise specifications: extensionality and closure *)

Lemma ExpPrem_ext Θ PG PG' PA PA' PN PN' PU PU' e t PO PO' c :
  (∀ x, PG x ↔ PG' x) → (∀ x, PA x ↔ PA' x) → (∀ x, PN x ↔ PN' x) → (∀ x, PU x ↔ PU' x) →
  (∀ x, PO x ↔ PO' x) →
  ExpPrem Θ PG PA PN PU e t PO c ↔ ExpPrem Θ PG' PA' PN' PU' e t PO' c.
Proof.
  intros HG HA HN HU HO. destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  by rewrite HG, HA, HN, HU, HO.
Qed.

Lemma PatPrem_ext Θ s PG PG' PA PA' PN PN' PU PU' p t PO PO' c :
  (∀ x, PG x ↔ PG' x) → (∀ x, PA x ↔ PA' x) → (∀ x, PN x ↔ PN' x) → (∀ x, PU x ↔ PU' x) →
  (∀ x, PO x ↔ PO' x) →
  PatPrem Θ s PG PA PN PU p t PO c ↔ PatPrem Θ s PG' PA' PN' PU' p t PO' c.
Proof.
  intros HG HA HN HU HO. destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  by rewrite HG, HA, HN, HU, HO.
Qed.

(** A specification whose environment predicates are closed under
    pointwise equality accepts every judgment equivalent to one it
    accepts. *)
Lemma ExpPrem_closed Θ PG PA PN PU e t PO c1 c2 :
  (∀ A1 A2, PA A1 → AEnvEq A1 A2 → PA A2) → (∀ O1 O2, PO O1 → AlCtxEq O1 O2 → PO O2) →
  ExpPrem Θ PG PA PN PU e t PO c1 → JudgEq c1 c2 → ExpPrem Θ PG PA PN PU e t PO c2.
Proof.
  intros HA HO. destruct c1 as [[Θ1 G1 [A1 N1 U1] e1 t1 O1]| | |], c2 as [[Θ2 G2 [A2 N2 U2] e2 t2 O2]| | |];
    simpl; try done.
  intros (-> & HG & HA1 & HN & HU & -> & -> & HO1) (HΘ & HGG & (HAA & HNN & HUU) & He & Ht & HOO).
  simpl in *. subst. split_and!; try done; [by eapply HA|by eapply HO].
Qed.

Lemma PatPrem_closed Θ s PG PA PN PU p t PO c1 c2 :
  (∀ A1 A2, PA A1 → AEnvEq A1 A2 → PA A2) → (∀ O1 O2, PO O1 → AlCtxEq O1 O2 → PO O2) →
  PatPrem Θ s PG PA PN PU p t PO c1 → JudgEq c1 c2 → PatPrem Θ s PG PA PN PU p t PO c2.
Proof.
  intros HA HO. destruct c1 as [|[Θ1 s1 G1 [A1 N1 U1] p1 t1 O1]| |], c2 as [|[Θ2 s2 G2 [A2 N2 U2] p2 t2 O2]| |];
    simpl; try done.
  intros (-> & -> & HG & HA1 & HN & HU & -> & -> & HO1) (HΘ & Hs & HGG & (HAA & HNN & HUU) & Hp & Ht & HOO).
  simpl in *. subst. split_and!; try done; [by eapply HA|by eapply HO].
Qed.

Lemma FunPrem_closed Θ fd c1 c2 : FunPrem Θ fd c1 → JudgEq c1 c2 → FunPrem Θ fd c2.
Proof. unfold FunPrem. intros ->. destruct c2; simpl; try done. by intros ->. Qed.

(** The closure side conditions, for the predicates the rules use. *)
Lemma AEnvEq_closed A : ∀ A1 A2, AEnvEq A A1 → AEnvEq A1 A2 → AEnvEq A A2.
Proof. intros A1 A2 H1 H2. by etrans. Qed.

Lemma opt_rel_closed (o : option AEnv) : ∀ A1 A2, opt_rel AEnvEq o (Some A1) → AEnvEq A1 A2 → opt_rel AEnvEq o (Some A2).
Proof. intros A1 A2 H1 H2. etrans; [exact H1|exact H2]. Qed.

Lemma AlCtxEq_closed Ω : ∀ O1 O2, AlCtxEq Ω O1 → AlCtxEq O1 O2 → AlCtxEq Ω O2.
Proof. intros O1 O2 H1 H2. by etrans. Qed.

Lemma StartedOnly_closed DD Θ R L : ∀ A1 A2, StartedOnly DD Θ R L A1 → AEnvEq A1 A2 → StartedOnly DD Θ R L A2.
Proof. intros A1 A2 H1 H2. by rewrite <-H2. Qed.

(** Lists of premise specifications compared pointwise. *)
Definition PremsIff (Ps Qs : list (Judg → Prop)) : Prop := Forall2 (λ P Q, ∀ c, P c ↔ Q c) Ps Qs.

Lemma PremsIff_refl Ps : PremsIff Ps Ps.
Proof. induction Ps; constructor; [done|done]. Qed.

Lemma PremsIff_imap {X} (f g : nat → X → Judg → Prop) (l : list X) :
  (∀ i x c, l !! i = Some x → f i x c ↔ g i x c) → PremsIff (imap f l) (imap g l).
Proof.
  revert f g. induction l as [|x l IH]; intros f g H; simpl; constructor.
  - intros c. apply (H 0). done.
  - apply (IH (λ i, f (S i)) (λ i, g (S i))). intros i y c Hy. apply (H (S i)). done.
Qed.

Lemma PremsIff_fmap {X} (f g : X → Judg → Prop) (l : list X) :
  (∀ x c, x ∈ l → f x c ↔ g x c) → PremsIff (f <$> l) (g <$> l).
Proof.
  induction l as [|x l IH]; intros H; simpl; constructor.
  - intros c. apply H. left.
  - apply IH. intros y c Hy. apply H. by right.
Qed.

Lemma PremsIff_app Ps1 Ps2 Qs1 Qs2 : PremsIff Ps1 Qs1 → PremsIff Ps2 Qs2 → PremsIff (Ps1 ++ Ps2) (Qs1 ++ Qs2).
Proof. apply Forall2_app. Qed.

(** Matching children against equivalent premise lists, with children
    replaced by equivalent ones, keeps matching, given that every
    specification is closed under child equivalence. *)
Lemma Forall2_prems_transport (Ps Qs : list (Judg → Prop)) cs1 cs2 :
  PremsIff Ps Qs → Forall (λ P, ∀ c1 c2, P c1 → JudgEq c1 c2 → P c2) Ps →
  Forall2 (λ P c, P c) Ps cs1 → Forall2 JudgEq cs1 cs2 → Forall2 (λ P c, P c) Qs cs2.
Proof.
  intros HPQ. revert cs1 cs2. induction HPQ as [|P Q Ps Qs HPQ1 HPQ IH]; intros cs1 cs2 Hcl H1 H2.
  - inversion H1; subst. inversion H2; subst. constructor.
  - inversion H1 as [|? c1 ? cs1' HP Hrest]; subst. inversion H2 as [|? c2 ? cs2' Hc Hrest2]; subst.
    inversion Hcl as [|? ? HclP Hcl']; subst.
    constructor; [apply HPQ1; by eapply HclP|by eapply IH].
Qed.

(** ** The rules' conditions respect equivalence *)

Section transport.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Expression rules: two judgments that differ only in their
      environments, pointwise equal. *)
  Lemma Rule_exp_proper r1 r2 Θ G A N U e t A' N' U' A2 A2' :
    RuleEq r1 r2 → AEnvEq A A2 → AEnvEq A' A2' →
    RuleConcl DD FD (MkTLabel r1 (JExp (MkEJ Θ G (MkAlCtx A N U) e t (MkAlCtx A' N' U')))) →
    RuleConcl DD FD (MkTLabel r2 (JExp (MkEJ Θ G (MkAlCtx A2 N U) e t (MkAlCtx A2' N' U')))).
  Proof.
    intros Hr HA HA'. destruct G as [Γ Σ C].
    destruct r1, r2; simpl in Hr; try discriminate; try contradiction; unfold RuleConcl; simpl.
    - (* T-Var *)
      destruct e as [[x|l]| | | | | |]; try done. simpl. by setoid_rewrite <-HA; setoid_rewrite <-HA'.
    - (* T-Concrete-Loc *)
      destruct e as [[x|l]| | | | | |]; try done. simpl. by setoid_rewrite <-HA; setoid_rewrite <-HA'.
    - (* T-App *)
      injection Hr as <- <- <-. destruct e; try done. simpl. by setoid_rewrite <-HA; setoid_rewrite <-HA'.
    - (* T-DataConstructor *)
      injection Hr as <- <- <-. destruct e; try done. simpl. by setoid_rewrite <-HA; setoid_rewrite <-HA'.
    - (* T-Let *)
      done.
    - (* T-Case *)
      injection Hr as <-. done.
    - (* T-LetLoc-Start *)
      destruct e as [| | | |l [R τ| | |] e0| |]; try done. simpl. by setoid_rewrite <-HA.
    - (* T-LetLoc-Advance-Tags *)
      injection Hr as <- <-. destruct e as [| | | |l [|l' K| |] e0| |]; try done. simpl. by setoid_rewrite <-HA.
    - (* T-LetLoc-Advance-Field *)
      destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try done. simpl. by setoid_rewrite <-HA.
    - (* T-LetLoc-After *)
      destruct e as [| | | |l [| |t'|] e0| |]; try done. simpl. by setoid_rewrite <-HA.
    - (* T-LetRegion *)
      destruct Hr as [HA2 <-]. destruct e as [| | | | |R τa e0|]; try done. simpl.
      by setoid_rewrite <-HA; setoid_rewrite <-HA'; setoid_rewrite <-HA2.
  Qed.

  Lemma Rule_pat_proper Θ s G A N U p t A' N' U' A2 A2' :
    AEnvEq A A2 → AEnvEq A' A2' →
    RuleConcl DD FD (MkTLabel RPattern (JPat (MkPJ Θ s G (MkAlCtx A N U) p t (MkAlCtx A' N' U')))) →
    RuleConcl DD FD (MkTLabel RPattern (JPat (MkPJ Θ s G (MkAlCtx A2 N U) p t (MkAlCtx A2' N' U')))).
  Proof. intros HA HA'. unfold RuleConcl. simpl. destruct p. simpl. by setoid_rewrite <-HA. Qed.

  Theorem RuleConcl_proper l1 l2 : LabelEq l1 l2 → RuleConcl DD FD l1 → RuleConcl DD FD l2.
  Proof.
    destruct l1 as [r1 J1], l2 as [r2 J2]. intros [Hr HJ]. simpl in Hr, HJ.
    destruct J1 as [j1|j1|j1|j1], J2 as [j2|j2|j2|j2]; simpl in HJ; try contradiction.
    - destruct j1 as [Θ G [A N U] e t [A' N' U']], j2 as [Θ2 G2 [A2 N2 U2] e2 t2 [A2' N2' U2']].
      destruct HJ as (HΘ & HG & (HA & HN & HU) & He & Ht & (HA' & HN' & HU')). simpl in *. subst.
      by apply Rule_exp_proper.
    - destruct j1 as [Θ s G [A N U] p t [A' N' U']], j2 as [Θ2 s2 G2 [A2 N2 U2] p2 t2 [A2' N2' U2']].
      destruct HJ as (HΘ & Hs & HG & (HA & HN & HU) & Hp & Ht & (HA' & HN' & HU')). simpl in *. subst.
      destruct r1, r2; simpl in Hr; try discriminate; try contradiction; unfold RuleConcl; simpl; try done.
      intros H. by eapply (Rule_pat_proper Θ2 s2 G2 A N2 U2 p2 t2 A' N2' U2' A2 A2') in H.
    - subst j2. destruct r1, r2; simpl in Hr; try discriminate; try contradiction; unfold RuleConcl; simpl;
        try done. by injection Hr as ->.
    - destruct j1 as [Θ P t [A' N' U']], j2 as [Θ2 P2 t2 [A2' N2' U2']].
      destruct HJ as (HΘ & HP & Ht & (HA' & HN' & HU')). simpl in *. subst.
      destruct r1, r2; simpl in Hr; try discriminate; try contradiction; unfold RuleConcl; simpl; try done.
      by injection Hr as -> ->.
  Qed.
End transport.

(** ** The rules' premise lists respect equivalence *)

Ltac prem_iff :=
  intros ?; repeat match goal with H : AEnvEq _ _ |- _ => progress rewrite H end;
  repeat match goal with H : AlCtxEq _ _ |- _ => progress rewrite H end; reflexivity.

Lemma Forall_imap_intro {X} (Q : (Judg → Prop) → Prop) (f : nat → X → Judg → Prop) (l : list X) :
  (∀ i x, l !! i = Some x → Q (f i x)) → Forall Q (imap f l).
Proof.
  revert f. induction l as [|x l IH]; intros f H; simpl; constructor.
  - by apply (H 0).
  - apply (IH (λ i, f (S i))). intros i y Hy. by apply (H (S i)).
Qed.

Section prems.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma Prems_exp_iff r1 r2 Θ G A N U e t A' N' U' A2 A2' :
    RuleEq r1 r2 → AEnvEq A A2 → AEnvEq A' A2' →
    PremsIff (RulePrems DD (MkTLabel r1 (JExp (MkEJ Θ G (MkAlCtx A N U) e t (MkAlCtx A' N' U')))))
             (RulePrems DD (MkTLabel r2 (JExp (MkEJ Θ G (MkAlCtx A2 N U) e t (MkAlCtx A2' N' U'))))).
  Proof.
    intros Hr HA HA'. destruct G as [Γ Σ C].
    destruct r1, r2; simpl in Hr; try discriminate; try contradiction; unfold RulePrems; simpl;
      try apply PremsIff_refl.
    - (* T-App *)
      injection Hr as <- <- <-. destruct e; try apply PremsIff_refl. simpl.
      apply PremsIff_imap. intros i v c _. split; intros (a & l' & Ha & Hl & H); exists a, l';
        (split_and!; [done|done|]); revert H; apply ExpPrem_ext; prem_iff.
    - (* T-DataConstructor *)
      injection Hr as <- <- <-. destruct e; try apply PremsIff_refl. simpl.
      apply PremsIff_imap. intros i v c _. destruct (decide _).
      + split; intros (τj & Hτ & H); exists τj; (split; [done|]); revert H; apply ExpPrem_ext; prem_iff.
      + split; intros (a & Ha & H); exists a; (split; [done|]); revert H; apply ExpPrem_ext; prem_iff.
    - (* T-Let *)
      destruct e; try apply PremsIff_refl. simpl.
      destruct mid as [Am Nm Um], mid0 as [Am' Nm' Um']. destruct Hr as (HAm & HNm & HUm). simpl in *. subst.
      constructor; [|constructor; [|constructor]]; intros c; apply ExpPrem_ext; prem_iff.
    - (* T-Case *)
      injection Hr as <-. destruct e; try apply PremsIff_refl. simpl. constructor.
      + intros c. apply ExpPrem_ext; prem_iff.
      + apply PremsIff_fmap. intros p c _. apply PatPrem_ext; prem_iff.
    - (* T-LetLoc-Start *)
      destruct e as [| | | |l [R τ| | |] e0| |]; try apply PremsIff_refl. simpl.
      constructor; [|constructor]. intros c. apply ExpPrem_ext; prem_iff.
    - (* T-LetLoc-Advance-Tags *)
      injection Hr as <- <-. destruct e as [| | | |l [|l' K| |] e0| |]; try apply PremsIff_refl. simpl.
      constructor; [|constructor]. intros c. apply ExpPrem_ext; prem_iff.
    - (* T-LetLoc-Advance-Field *)
      destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try apply PremsIff_refl. simpl.
      constructor; [|constructor]. intros c. apply ExpPrem_ext; prem_iff.
    - (* T-LetLoc-After *)
      destruct e as [| | | |l [| |t'|] e0| |]; try apply PremsIff_refl. simpl.
      constructor; [|constructor]. intros c. apply ExpPrem_ext; prem_iff.
    - (* T-LetRegion *)
      destruct Hr as [HA2 <-]. destruct e as [| | | | |R τa e0|]; try apply PremsIff_refl. simpl.
      constructor; [|constructor]. intros c. apply ExpPrem_ext; prem_iff.
  Qed.

  Theorem RulePrems_iff l1 l2 : LabelEq l1 l2 → PremsIff (RulePrems DD l1) (RulePrems DD l2).
  Proof.
    destruct l1 as [r1 J1], l2 as [r2 J2]. intros [Hr HJ]. simpl in Hr, HJ.
    destruct J1 as [j1|j1|j1|j1], J2 as [j2|j2|j2|j2]; simpl in HJ; try contradiction.
    - destruct j1 as [Θ G [A N U] e t [A' N' U']], j2 as [Θ2 G2 [A2 N2 U2] e2 t2 [A2' N2' U2']].
      destruct HJ as (HΘ & HG & (HA & HN & HU) & He & Ht & (HA' & HN' & HU')). simpl in *. subst.
      by apply Prems_exp_iff.
    - destruct j1 as [Θ s [Γ Σ C] [A N U] p t [A' N' U']], j2 as [Θ2 s2 G2 [A2 N2 U2] p2 t2 [A2' N2' U2']].
      destruct HJ as (HΘ & Hs & HG & (HA & HN & HU) & Hp & Ht & (HA' & HN' & HU')). simpl in *. subst.
      destruct r1, r2; simpl in Hr; try discriminate; try contradiction; unfold RulePrems; simpl;
        try apply PremsIff_refl.
      destruct p2. simpl. constructor; [|constructor]. intros c. apply ExpPrem_ext; prem_iff.
    - subst j2. destruct r1, r2; simpl in Hr; try discriminate; try contradiction; unfold RulePrems; simpl;
        try apply PremsIff_refl. injection Hr as ->. apply PremsIff_refl.
    - destruct j1 as [Θ P t [A' N' U']], j2 as [Θ2 P2 t2 [A2' N2' U2']].
      destruct HJ as (HΘ & HP & Ht & (HA' & HN' & HU')). simpl in *. subst.
      destruct r1, r2; simpl in Hr; try discriminate; try contradiction; unfold RulePrems; simpl;
        try apply PremsIff_refl.
      injection Hr as -> ->. apply PremsIff_app; [apply PremsIff_refl|].
      constructor; [|constructor]. intros c. apply ExpPrem_ext; prem_iff.
  Qed.

  (** Every premise specification accepts the judgments equivalent to one
      it accepts. *)
  Theorem RulePrems_closed l : Forall (λ P, ∀ c1 c2, P c1 → JudgEq c1 c2 → P c2) (RulePrems DD l).
  Proof.
    destruct l as [r J]. unfold RulePrems. simpl.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R L], J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]|[Θ s [Γ Σ C] [A N U] p t [A' N' U']]|[Θ fd]|[Θ P t [A' N' U']]];
      simpl; try apply Forall_nil_2.
    - (* T-App *)
      destruct e; simpl; try constructor. apply Forall_imap_intro. intros i v _ c1 c2 (a & l' & Ha & Hl & H) Hc.
      exists a, l'. split_and!; [done|done|]. revert H Hc. apply ExpPrem_closed; [apply AEnvEq_closed|apply AlCtxEq_closed].
    - (* T-DataConstructor *)
      destruct e; simpl; try constructor. apply Forall_imap_intro. intros i v _ c1 c2 H Hc.
      destruct (decide _).
      + destruct H as (τj & Hτ & H). exists τj. split; [done|]. revert H Hc.
        apply ExpPrem_closed; [apply AEnvEq_closed|apply AlCtxEq_closed].
      + destruct H as (a & Ha & H). exists a. split; [done|]. revert H Hc.
        apply ExpPrem_closed; [apply AEnvEq_closed|apply AlCtxEq_closed].
    - (* T-Let *)
      destruct e as [| | |x t1 e1 e2| | |]; simpl; try apply Forall_nil_2.
      apply Forall_cons_2; [|apply Forall_cons_2; [|apply Forall_nil_2]]; intros c1 c2;
        apply ExpPrem_closed; first [apply AEnvEq_closed|apply AlCtxEq_closed].
    - (* T-Pattern *)
      destruct p. simpl. apply Forall_cons_2; [|apply Forall_nil_2]. intros c1 c2.
      apply ExpPrem_closed; [apply AEnvEq_closed|apply AlCtxEq_closed].
    - (* T-Case *)
      destruct e; simpl; try constructor.
      + intros c1 c2. apply ExpPrem_closed; [apply AEnvEq_closed|apply AlCtxEq_closed].
      + apply Forall_fmap, Forall_forall. intros p _ c1 c2.
        apply PatPrem_closed; [apply AEnvEq_closed|apply AlCtxEq_closed].
    - (* T-LetLoc-Start *)
      destruct e as [| | | |l [R τ| | |] e0| |]; simpl; try apply Forall_nil_2. apply Forall_cons_2; [|apply Forall_nil_2]. intros c1 c2.
      apply ExpPrem_closed; [apply opt_rel_closed|apply AlCtxEq_closed].
    - (* T-LetLoc-Advance-Tags *)
      destruct e as [| | | |l [|l' K| |] e0| |]; simpl; try apply Forall_nil_2. apply Forall_cons_2; [|apply Forall_nil_2]. intros c1 c2.
      apply ExpPrem_closed; [apply opt_rel_closed|apply AlCtxEq_closed].
    - (* T-LetLoc-Advance-Field *)
      destruct e as [| | | |l [| | |l' K jj t0] e0| |]; simpl; try apply Forall_nil_2. apply Forall_cons_2; [|apply Forall_nil_2]. intros c1 c2.
      apply ExpPrem_closed; [apply opt_rel_closed|apply AlCtxEq_closed].
    - (* T-LetLoc-After *)
      destruct e as [| | | |l [| |t'|] e0| |]; simpl; try apply Forall_nil_2. apply Forall_cons_2; [|apply Forall_nil_2]. intros c1 c2.
      apply ExpPrem_closed; [apply opt_rel_closed|apply AlCtxEq_closed].
    - (* T-LetRegion *)
      destruct e as [| | | | |R τa e0|]; simpl; try apply Forall_nil_2. apply Forall_cons_2; [|apply Forall_nil_2]. intros c1 c2.
      apply ExpPrem_closed; [apply opt_rel_closed|].
      intros [Ao No Uo] [Ao' No' Uo'] (H1 & H2 & H3) (H1' & H2' & H3'). simpl in *. subst.
      split_and!; [by rewrite <-H1'|done|done].
    - (* T-FunctionDef *)
      apply Forall_cons_2; [|apply Forall_nil_2].
      intros c1 c2. apply ExpPrem_closed; [apply StartedOnly_closed|].
      intros [Ao No Uo] [Ao' No' Uo'] (H1 & H2 & H3) (H1' & H2' & H3'). simpl in *. subst.
      split_and!; [by rewrite <-H1'|done|done].
    - (* T-Program *)
      apply Forall_app_2.
      + apply Forall_fmap, Forall_forall. intros fd _ c1 c2. apply FunPrem_closed.
      + apply Forall_cons_2; [|apply Forall_nil_2]. intros c1 c2. apply ExpPrem_closed; [apply StartedOnly_closed|apply AlCtxEq_closed].
  Qed.

  (** A node's instance status is invariant under equivalence of its label
      and of its children's conclusions. *)
  Theorem NodeOK_proper l1 l2 cs1 cs2 :
    LabelEq l1 l2 → Forall2 JudgEq cs1 cs2 → NodeOK DD FD l1 cs1 → NodeOK DD FD l2 cs2.
  Proof.
    intros Hl Hc [Hr Hp]. split; [by eapply RuleConcl_proper|].
    eapply Forall2_prems_transport; [by apply RulePrems_iff|apply RulePrems_closed|done|done].
  Qed.

  (** ** Validity *)

  Lemma TValid_node lab ks : TValid DD FD (RNode lab ks) ↔ NodeOK DD FD lab (tconcl <$> ks) ∧ Forall (TValid DD FD) ks.
  Proof.
    simpl. apply and_iff_compat_l. induction ks as [|k ks IH]; simpl.
    - split; [constructor|done].
    - rewrite Forall_cons. by rewrite IH.
  Qed.

  (** Validity transports along tree equivalence: rule identity and every
      ordinary datum equal, environments pointwise equal, at every node. *)
  Theorem TValid_proper t u : rtree_rel LabelEq t u → TValid DD FD t → TValid DD FD u.
  Proof.
    revert u. induction t as [l1 ks1 IH] using rtree_ind'. intros [l2 ks2] Hrel.
    apply rtree_rel_node in Hrel as [Hl Hks]. rewrite !TValid_node. intros [Hok Hv]. split.
    - eapply NodeOK_proper; [done| |done].
      clear Hok Hv IH. induction Hks as [|k1 k2 ks1 ks2 Hk Hks IHks]; simpl; constructor; [|done].
      apply rtree_rel_label in Hk as [_ ?]. done.
    - clear Hok. induction Hks as [|k1 k2 ks1 ks2 Hk Hks IHks]; constructor.
      + inversion IH; inversion Hv; subst. eauto.
      + apply IHks; [by inversion IH|by inversion Hv].
  Qed.
End prems.

(** ** Adequacy: a node is an instance of its rule *)

Section adequacy.
  Context {DD : Decls} {FD : list FunDecl}.

  (** In general: the rule's conditions; as many children as premises; the
      [i]-th child concludes the [i]-th premise; every child valid. *)
  Theorem TValid_adequacy lab ks :
    TValid DD FD (RNode lab ks) ↔
    RuleConcl DD FD lab ∧ length ks = length (RulePrems DD lab) ∧
    (∀ i P k, RulePrems DD lab !! i = Some P → ks !! i = Some k → P (tconcl k)) ∧
    Forall (TValid DD FD) ks.
  Proof.
    rewrite TValid_node. unfold NodeOK. rewrite Forall2_same_length_lookup, length_fmap.
    split.
    - intros [[Hr [Hlen Hl]] Hv]. split_and!; [done|done| |done].
      intros i P k HP Hk. apply (Hl i P (tconcl k) HP). by rewrite list_lookup_fmap, Hk.
    - intros (Hr & Hlen & Hl & Hv). split_and!; [done|done| |done].
      intros i P c HP Hc. rewrite list_lookup_fmap in Hc. destruct (ks !! i) as [k|] eqn:Hk; [|done].
      injection Hc as <-. by apply (Hl i P k).
  Qed.

  Lemma adequacy_0 lab ks : RulePrems DD lab = [] →
    TValid DD FD (RNode lab ks) ↔ RuleConcl DD FD lab ∧ ks = [].
  Proof.
    intros HP. rewrite TValid_adequacy, HP. simpl. split.
    - intros (Hr & Hlen & _). destruct ks; [done|discriminate].
    - intros [Hr ->]. split_and!; [done|done| |constructor]. intros i P k H. done.
  Qed.

  Lemma adequacy_1 lab ks P : RulePrems DD lab = [P] →
    TValid DD FD (RNode lab ks) ↔ RuleConcl DD FD lab ∧ ∃ k, ks = [k] ∧ TValid DD FD k ∧ P (tconcl k).
  Proof.
    intros HP. rewrite TValid_adequacy, HP. simpl. split.
    - intros (Hr & Hlen & Hl & Hv). split; [done|]. destruct ks as [|k [|]]; try discriminate.
      exists k. split_and!; [done|by inversion Hv|by apply (Hl 0)].
    - intros [Hr (k & -> & Hv & Hk)]. split_and!; [done|done| |by constructor].
      intros [|[]] P' k'; simpl; try done. by intros [= <-] [= <-].
  Qed.

  Lemma adequacy_2 lab ks P0 P1 : RulePrems DD lab = [P0; P1] →
    TValid DD FD (RNode lab ks) ↔
    RuleConcl DD FD lab ∧ ∃ k0 k1, ks = [k0; k1] ∧ TValid DD FD k0 ∧ TValid DD FD k1 ∧
      P0 (tconcl k0) ∧ P1 (tconcl k1).
  Proof.
    intros HP. rewrite TValid_adequacy, HP. simpl. split.
    - intros (Hr & Hlen & Hl & Hv). split; [done|]. destruct ks as [|k0 [|k1 [|]]]; try discriminate.
      inversion Hv as [|? ? Hv0 Hv']; inversion Hv'; subst.
      exists k0, k1. split_and!; [done|done|done|by apply (Hl 0)|by apply (Hl 1)].
    - intros [Hr (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1)]. split_and!; [done|done| |by repeat constructor].
      intros [|[|[]]] P' k'; simpl; try done; by intros [= <-] [= <-].
  Qed.

  (** *** One statement per rule. [Θ] and the subject are the node's; the
      premises are read off the rule. *)

  Theorem adequacy_Var j ks :
    TValid DD FD (RNode (MkTLabel RVar (JExp j)) ks) ↔ Rule_Var DD j ∧ ks = [].
  Proof. by apply adequacy_0. Qed.

  Theorem adequacy_ConcLoc j ks :
    TValid DD FD (RNode (MkTLabel RConcLoc (JExp j)) ks) ↔ Rule_ConcLoc DD j ∧ ks = [].
  Proof. by apply adequacy_0. Qed.

  Theorem adequacy_App ts xs ef Θ G Ω f locs args t Ω' ks :
    TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω (EApp f locs args) t Ω'))) ks) ↔
    Rule_App DD FD ts xs ef (MkEJ Θ G Ω (EApp f locs args) t Ω') ∧
    length ks = length args ∧
    (∀ i v k, args !! i = Some v → ks !! i = Some k →
       TValid DD FD k ∧
       ∃ a l', sch_args ts !! i = Some a ∧ locs !! i = Some l' ∧
         ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v) (MkLTy (lty_ty a) l')
           (AlCtxEq Ω) (tconcl k)).
  Proof.
    rewrite TValid_adequacy. unfold RuleConcl, RulePrems. simpl. rewrite length_imap. split.
    - intros (Hr & Hlen & Hl & Hv). split_and!; [done|done|]. intros i v k Hvi Hk. split.
      + by eapply Forall_lookup_1.
      + apply (Hl i); [by rewrite list_lookup_imap, Hvi|done].
    - intros (Hr & Hlen & Hl). split_and!; [done|done| |].
      + intros i P k HP Hk. rewrite list_lookup_imap in HP.
        destruct (args !! i) as [v|] eqn:Hvi; [|done]. injection HP as <-. by apply (Hl i v k).
      + apply Forall_lookup_2. intros i k Hk.
        destruct (lookup_lt_is_Some_2 args i) as [v Hv]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        by apply (Hl i v k).
  Qed.

  Theorem adequacy_Data τs Ls Ls' Θ G Ω K l args t Ω' ks :
    TValid DD FD (RNode (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω (EData K l args) t Ω'))) ks) ↔
    Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω (EData K l args) t Ω') ∧
    length ks = length args ∧
    (∀ i v k, args !! i = Some v → ks !! i = Some k →
       TValid DD FD k ∧
       (i < num_factored τs (lty_ty t) →
          ∃ τj, τs !! i = Some τj ∧
            ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v)
              (MkLTy τj (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K (S i)]))) (AlCtxEq Ω) (tconcl k)) ∧
       (num_factored τs (lty_ty t) ≤ i →
          ∃ a, Ls' !! (i - num_factored τs (lty_ty t)) = Some a ∧
            ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v)
              (MkLTy (lty_ty t) (MkLoc a (loc_pos l))) (AlCtxEq Ω) (tconcl k))).
  Proof.
    rewrite TValid_adequacy. unfold RuleConcl, RulePrems. simpl. rewrite length_imap. split.
    - intros (Hr & Hlen & Hl & Hv). split_and!; [done|done|]. intros i v k Hvi Hk.
      pose proof (Hl i _ k ltac:(by rewrite list_lookup_imap, Hvi) Hk) as Hi. simpl in Hi.
      split_and!; [by eapply Forall_lookup_1| |]; intros Hm; destruct (decide _); try done; lia.
    - intros (Hr & Hlen & Hl). split_and!; [done|done| |].
      + intros i P k HP Hk. rewrite list_lookup_imap in HP.
        destruct (args !! i) as [v|] eqn:Hvi; [|done]. injection HP as <-. simpl.
        destruct (Hl i v k Hvi Hk) as (_ & H1 & H2). destruct (decide _); [by apply H1|apply H2; lia].
      + apply Forall_lookup_2. intros i k Hk.
        destruct (lookup_lt_is_Some_2 args i) as [v Hv]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        by apply (Hl i v k).
  Qed.

  Theorem adequacy_Let mid Θ Γ Σ C Ω x t1 e1 e2 t Ω' ks :
    TValid DD FD (RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) t Ω'))) ks) ↔
    ∃ k0 k1, ks = [k0; k1] ∧ TValid DD FD k0 ∧ TValid DD FD k1 ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ C)) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) e1 t1 (AlCtxEq mid)
        (tconcl k0) ∧
      ExpPrem Θ (eq (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C))
        (AEnvEq (ac_A mid)) (eq (ac_N mid)) (eq (ac_U mid)) e2 t (AlCtxEq Ω') (tconcl k1).
  Proof.
    rewrite adequacy_2; [|reflexivity]. unfold RuleConcl. simpl. split; [by intros [_ H]|by intros H].
  Qed.

  Theorem adequacy_Pattern Θ s Γ Σ C Ω K bs e t Ω' ks :
    TValid DD FD (RNode (MkTLabel RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω'))) ks) ↔
    Rule_Pattern DD (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω') ∧
    ∃ k, ks = [k] ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C))
        (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) e t (AlCtxEq Ω') (tconcl k).
  Proof. by apply adequacy_1. Qed.

  (** T-Case: the scrutinee is child 0, the clauses children [1 .. n] in
      order; [n] may be 0. *)
  Theorem adequacy_Case s Θ G Ω v pats t Ω' ks :
    TValid DD FD (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G Ω (ECase v pats) t Ω'))) ks) ↔
    Rule_Case DD s (MkEJ Θ G Ω (ECase v pats) t Ω') ∧
    length ks = S (length pats) ∧
    (∃ k0, ks !! 0 = Some k0 ∧ TValid DD FD k0 ∧
       ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v) s (AlCtxEq Ω) (tconcl k0)) ∧
    (∀ i p k, pats !! i = Some p → ks !! S i = Some k →
       TValid DD FD k ∧
       PatPrem Θ s (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) p t (AlCtxEq Ω') (tconcl k)).
  Proof.
    rewrite TValid_adequacy. unfold RuleConcl, RulePrems. simpl. rewrite length_fmap. split.
    - intros (Hr & Hlen & Hl & Hv). split_and!; [done|done| |].
      + destruct ks as [|k0 ks]; [discriminate|]. exists k0. split_and!; [done|by inversion Hv|].
        by apply (Hl 0).
      + intros i p k Hp Hk. split; [by eapply Forall_lookup_1|].
        apply (Hl (S i)); [simpl; by rewrite list_lookup_fmap, Hp|done].
    - intros (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hl). split_and!; [done|done| |].
      + intros [|i] P k HP Hk; simpl in HP.
        * injection HP as <-. rewrite Hk0 in Hk. by injection Hk as <-.
        * rewrite list_lookup_fmap in HP. destruct (pats !! i) as [p|] eqn:Hp; [|done].
          injection HP as <-. by apply (Hl i p k).
      + apply Forall_lookup_2. intros [|i] k Hk.
        * rewrite Hk0 in Hk. by injection Hk as <-.
        * destruct (lookup_lt_is_Some_2 pats i) as [p Hp].
          { apply lookup_lt_Some in Hk. lia. }
          by apply (Hl i p k).
  Qed.

  Theorem adequacy_Start Θ Γ Σ C A N U l R τ e t Ω' ks :
    TValid DD FD (RNode (MkTLabel RStart
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t Ω'))) ks) ↔
    Rule_Start DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t Ω') ∧
    ∃ k, ks = [k] ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LStart R τ]> C)))
        (λ Ac, opt_rel AEnvEq (a_start DD Θ A R (loc_atom l)) (Some Ac))
        (λ Nc, ∀ x, x ∈ Nc ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc (loc_atom l) (MkPos R π))
        (eq U) e t (AlCtxEq Ω') (tconcl k).
  Proof. by apply adequacy_1. Qed.

  Theorem adequacy_Tags τs L0 Θ Γ Σ C A N U l l' K e t Ω' ks :
    TValid DD FD (RNode (MkTLabel (RTags τs L0)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω'))) ks) ↔
    Rule_Tags DD τs L0 (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω') ∧
    ∃ k, ks = [k] ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAdvTags l' K]> C)))
        (λ Ac, opt_rel AEnvEq (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some Ac))
        (λ Nc, ∀ x, x ∈ Nc ↔
           (x ∈ N ∨ ∃ q, DescAt DD Θ (loc_pos l) q ∧ x = MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) q)) ∧
           ¬ ∃ κ π', PathsAt DD Θ (loc_pos l) (κ :: π') ∧ kcon κ ≠ K ∧
             x = MkLoc L0 (pos_extend (loc_pos l) (κ :: π')))
        (eq U) e t (AlCtxEq Ω') (tconcl k).
  Proof. by apply adequacy_1. Qed.

  Theorem adequacy_Field Θ Γ Σ C A N U l l' K jj t0 e t Ω' ks :
    TValid DD FD (RNode (MkTLabel RField
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω'))) ks) ↔
    Rule_Field DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω') ∧
    ∃ k, ks = [k] ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAdvField l' K jj t0]> C)))
        (λ Ac, opt_rel AEnvEq (a_point DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some Ac))
        (eq (N ∪ {[l]})) (eq U) e t (AlCtxEq Ω') (tconcl k).
  Proof. by apply adequacy_1. Qed.

  Theorem adequacy_After Θ Γ Σ C A N U l t' e t Ω' ks :
    TValid DD FD (RNode (MkTLabel RAfter
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω'))) ks) ↔
    Rule_After DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω') ∧
    ∃ k, ks = [k] ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAfter t']> C)))
        (λ Ac, opt_rel AEnvEq (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some Ac))
        (λ Nc, ∀ x, x ∈ Nc ↔ x ∈ N ∨
           ∃ q, DescAt DD Θ (loc_pos l) q ∧ x = MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) q))
        (eq U) e t (AlCtxEq Ω') (tconcl k).
  Proof. by apply adequacy_1. Qed.

  (** T-LetRegion: the one child is read at [Θ[R ↦ τ_ann]]. *)
  Theorem adequacy_LetRegion A2 U2 Θ G A N U R τa e t Ω' ks :
    TValid DD FD (RNode (MkTLabel (RLetRegion A2 U2)
      (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t Ω'))) ks) ↔
    Rule_LetRegion A2 U2 (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t Ω') ∧
    ∃ k, ks = [k] ∧ TValid DD FD k ∧
      ExpPrem (<[R := τa]> Θ) (eq G) (λ Ac, opt_rel AEnvEq (a_insert A R) (Some Ac)) (eq N) (eq U) e t
        (λ Oc, AEnvEq (ac_A Oc) A2 ∧ ac_N Oc = ac_N Ω' ∧ ac_U Oc = U2) (tconcl k).
  Proof. by apply adequacy_1. Qed.

  (** T-FunctionDef: a root of its own, with its body as its one child. *)
  Theorem adequacy_FunDef Nb Θ fd ks :
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ↔
    Rule_FunDef DD Nb (MkFJ Θ fd) ∧
    ∃ k, ks = [k] ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (fun_ctx fd))
        (StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))
           (loc_atom (lty_loc (sch_res (fd_scheme fd)))))
        (SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))
           (loc_atom (lty_loc (sch_res (fd_scheme fd)))))
        (eq ∅) (fd_body fd) (sch_res (fd_scheme fd))
        (λ Oc, StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))
                 (loc_atom (lty_loc (sch_res (fd_scheme fd)))) (ac_A Oc) ∧
               ac_N Oc = Nb ∧ ac_U Oc = {[lty_loc (sch_res (fd_scheme fd))]}) (tconcl k).
  Proof. by apply adequacy_1. Qed.

  (** T-Program: a root of its own; the [n] function judgments in
      declaration order, then the main expression. *)
  Theorem adequacy_Program R L Θ P t Ω' ks :
    TValid DD FD (RNode (MkTLabel (RProgram R L) (JProg (MkPrJ Θ P t Ω'))) ks) ↔
    Rule_Program DD FD R L (MkPrJ Θ P t Ω') ∧
    length ks = length (top_funs P) + 1 ∧
    (∀ i fd k, top_funs P !! i = Some fd → ks !! i = Some k →
       TValid DD FD k ∧ tconcl k = JFun (MkFJ Θ fd)) ∧
    (∃ k, ks !! length (top_funs P) = Some k ∧ TValid DD FD k ∧
       ExpPrem Θ (ProgCtx Θ R L) (StartedOnly DD Θ R L) (SeedSet DD Θ R L) (eq ∅) (top_main P) t
         (AlCtxEq Ω') (tconcl k)).
  Proof.
    rewrite TValid_adequacy. unfold RuleConcl, RulePrems. simpl. rewrite length_app, length_fmap. simpl.
    split.
    - intros (Hr & Hlen & Hl & Hv). split_and!; [done|done| |].
      + intros i fd k Hfd Hk. split; [by eapply Forall_lookup_1|].
        apply (Hl i (FunPrem Θ fd)); [|done].
        rewrite lookup_app_l by (rewrite length_fmap; by eapply lookup_lt_Some).
        by rewrite list_lookup_fmap, Hfd.
      + destruct (lookup_lt_is_Some_2 ks (length (top_funs P))) as [k Hk]; [lia|].
        exists k. split_and!; [done|by eapply Forall_lookup_1|].
        apply (Hl (length (top_funs P))); [|done].
        rewrite lookup_app_r by (rewrite length_fmap; lia). by rewrite length_fmap, Nat.sub_diag.
    - intros (Hr & Hlen & Hl & (k & Hk & Hv & Hm)). split_and!; [done|done| |].
      + intros i Q k' HQ Hk'. destruct (decide (i < length (top_funs P))) as [Hi|Hi].
        * rewrite lookup_app_l in HQ by (by rewrite length_fmap). rewrite list_lookup_fmap in HQ.
          destruct (top_funs P !! i) as [fd|] eqn:Hfd; [|done]. injection HQ as <-.
          by apply (Hl i fd k').
        * rewrite lookup_app_r in HQ by (rewrite length_fmap; lia). rewrite length_fmap in HQ.
          destruct (i - length (top_funs P)) as [|] eqn:Hd; [|by destruct n].
          injection HQ as <-. assert (i = length (top_funs P)) as -> by lia.
          rewrite Hk in Hk'. by injection Hk' as <-.
      + apply Forall_lookup_2. intros i k' Hk'.
        destruct (decide (i < length (top_funs P))) as [Hi|Hi].
        * destruct (lookup_lt_is_Some_2 (top_funs P) i Hi) as [fd Hfd]. by apply (Hl i fd k').
        * pose proof (lookup_lt_Some _ _ _ Hk') as Hlt. assert (i = length (top_funs P)) as -> by lia.
          rewrite Hk in Hk'. by injection Hk' as <-.
  Qed.

  (** Number of children: exactly the rule's number of premises. *)
  Corollary TValid_child_count lab ks : TValid DD FD (RNode lab ks) → length ks = length (RulePrems DD lab).
  Proof. rewrite TValid_adequacy. by intros (_ & ? & _). Qed.
End adequacy.

(** ** The inductive judgment is invariant under judgment equivalence *)

Section invariance.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma Rule_tr r J J' : JudgEq J J' → RuleConcl DD FD (MkTLabel r J) → RuleConcl DD FD (MkTLabel r J').
  Proof. intros HJ. apply RuleConcl_proper. split; [reflexivity|done]. Qed.

  Ltac jeq := simpl; split_and!; first [done|reflexivity|by symmetry|by etrans].

  Theorem Typing_proper J : Typing DD FD J → ∀ J', JudgEq J J' → Typing DD FD J'.
  Proof.
    induction 1 as [j Hr|j Hr
      |Θ G Ω f locs args t Ω' ts xs ef Hr Hp IH
      |Θ G Ω K l args t Ω' τs Ls Ls' Hr Hf IHf Hs IHs
      |Θ Γ Σ C Ω x t1 e1 e2 t Ω1 Ω2 H1 IH1 H2 IH2
      |Θ s Γ Σ C Ω K bs e t Ω' Hr H IH
      |Θ G Ω v pats t Ω' s Hr H0 IH0 Hc IHc
      |Θ Γ Σ C A N U l R τ e t Ω' A1 N1 Hr HA HN H IH
      |Θ Γ Σ C A N U l l' K e t Ω' τs L0 A1 N1 Hr HA HN H IH
      |Θ Γ Σ C A N U l l' K jj t0 e t Ω' A1 Hr HA H IH
      |Θ Γ Σ C A N U l t' e t Ω' A1 N1 Hr HA HN H IH
      |Θ G A N U R τa e t A' N' U' A1 A2 U2 Hr HA H IH
      |Θ fd Nb A0 N0 Hr HA HN H IH
      |Θ P t Ω' R L τR A0 N0 Hr HΘ HA HN Hf IHf H IH];
      intros [[Θ2 G2 Ωi Ex2 t2 Ωo]|[Θ2 s2 G2 Ωi p2 t2 Ωo]|j2|[Θ2 P2 t2 Ωo]] HJ;
      unfold JudgEq, EJEq, PJEq, PrJEq in HJ; simpl in HJ; try contradiction.
    - apply T_Var. exact (Rule_tr RVar (JExp j) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr).
    - apply T_ConcLoc. exact (Rule_tr RConcLoc (JExp j) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr).
    - pose proof (Rule_tr (RApp ts xs ef) (JExp (MkEJ Θ G Ω (EApp f locs args) t Ω')) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). eapply T_App; [exact Hr'|].
      intros i v a l' Hv Ha Hl. apply (IH i v a l' Hv Ha Hl). jeq.
    - pose proof (Rule_tr (RData τs Ls Ls') (JExp (MkEJ Θ G Ω (EData K l args) t Ω')) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). eapply T_Data; [exact Hr'| |].
      + intros jj v τj H1 H2 Hv Hτ. apply (IHf jj v τj H1 H2 Hv Hτ). jeq.
      + intros tt v a Hv Ha. apply (IHs tt v a Hv Ha). jeq.
    - destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). apply T_Let with (Ω1 := Ω1).
      + apply IH1. jeq.
      + apply IH2. jeq.
    - destruct HJ as (<- & <- & <- & HΩi & <- & <- & HΩo).
      pose proof (Rule_tr RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω'))
                    (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ωi (PClause K bs e) t Ωo)) ltac:(jeq) Hr) as Hr'.
      apply T_Pattern; [exact Hr'|]. apply IH. jeq.
    - pose proof (Rule_tr (RCase s) (JExp (MkEJ Θ G Ω (ECase v pats) t Ω')) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). apply T_Case with (s := s); [exact Hr'| |].
      + apply IH0. jeq.
      + intros i p Hp. apply (IHc i p Hp). jeq.
    - pose proof (Rule_tr RStart (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t Ω')) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). destruct Ωi as [A' N' U'].
      destruct HΩi as (HAA & HNN & HUU). simpl in *. subst.
      eapply T_Start; [exact Hr'| |exact HN|].
      + by rewrite <-HAA.
      + apply IH. jeq.
    - pose proof (Rule_tr (RTags τs L0) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω')) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). destruct Ωi as [A' N' U'].
      destruct HΩi as (HAA & HNN & HUU). simpl in *. subst.
      eapply T_Tags; [exact Hr'| |exact HN|].
      + by rewrite <-HAA.
      + apply IH. jeq.
    - pose proof (Rule_tr RField (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω')) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). destruct Ωi as [A' N' U'].
      destruct HΩi as (HAA & HNN & HUU). simpl in *. subst.
      eapply T_Field; [exact Hr'| |].
      + by rewrite <-HAA.
      + apply IH. jeq.
    - pose proof (Rule_tr RAfter (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω')) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). destruct Ωi as [A' N' U'].
      destruct HΩi as (HAA & HNN & HUU). simpl in *. subst.
      eapply T_After; [exact Hr'| |exact HN|].
      + by rewrite <-HAA.
      + apply IH. jeq.
    - pose proof (Rule_tr (RLetRegion A2 U2) (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U'))) (JExp (MkEJ Θ2 G2 Ωi Ex2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & HΩi & <- & <- & HΩo). destruct Ωi as [Ai Ni Ui], Ωo as [Ao No Uo].
      destruct HΩi as (HAA & HNN & HUU), HΩo as (HAo & HNo & HUo). simpl in *. subst.
      eapply T_LetRegion; [exact Hr'| |exact H].
      by rewrite <-HAA.
    - subst j2. by eapply T_FunDef.
    - pose proof (Rule_tr (RProgram R L) (JProg (MkPrJ Θ P t Ω')) (JProg (MkPrJ Θ2 P2 t2 Ωo)) HJ Hr) as Hr'.
      destruct HJ as (<- & <- & <- & HΩo). eapply T_Program; [exact Hr'|exact HΘ|exact HA|exact HN|exact Hf|].
      apply IH. jeq.
  Qed.
End invariance.

(** ** Derivability correspondence *)

Lemma ExpPrem_inv Θ PG PA PN PU e t PO c :
  ExpPrem Θ PG PA PN PU e t PO c →
  ∃ G Ac Nc Uc Oc, c = JExp (MkEJ Θ G (MkAlCtx Ac Nc Uc) e t Oc) ∧ PG G ∧ PA Ac ∧ PN Nc ∧ PU Uc ∧ PO Oc.
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & HG & HA & HN & HU & -> & -> & HO). by exists Gc, Ac, Nc, Uc, Oc.
Qed.

Lemma PatPrem_inv Θ s PG PA PN PU p t PO c :
  PatPrem Θ s PG PA PN PU p t PO c →
  ∃ G Ac Nc Uc Oc, c = JPat (MkPJ Θ s G (MkAlCtx Ac Nc Uc) p t Oc) ∧ PG G ∧ PA Ac ∧ PN Nc ∧ PU Uc ∧ PO Oc.
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & HG & HA & HN & HU & -> & -> & HO). by exists Gc, Ac, Nc, Uc, Oc.
Qed.

Lemma ExpPrem_intro Θ PG PA PN PU e t PO G A N U O :
  PG G → PA A → PN N → PU U → PO O → ExpPrem Θ PG PA PN PU e t PO (JExp (MkEJ Θ G (MkAlCtx A N U) e t O)).
Proof. intros. simpl. split_and!; done. Qed.

Lemma PatPrem_intro Θ s PG PA PN PU p t PO G A N U O :
  PG G → PA A → PN N → PU U → PO O → PatPrem Θ s PG PA PN PU p t PO (JPat (MkPJ Θ s G (MkAlCtx A N U) p t O)).
Proof. intros. simpl. split_and!; done. Qed.

(** Finitely many existence claims, one per list position, give one list
    of witnesses; no choice principle is involved. *)
Lemma list_witnesses {X Y} (Q : nat → X → Y → Prop) (l : list X) :
  (∀ i x, l !! i = Some x → ∃ y, Q i x y) →
  ∃ ys, length ys = length l ∧ ∀ i x y, l !! i = Some x → ys !! i = Some y → Q i x y.
Proof.
  revert Q. induction l as [|x l IH]; intros Q H.
  - exists []. split; [done|]. intros i x y Hx. done.
  - destruct (H 0 x eq_refl) as [y Hy].
    destruct (IH (λ i, Q (S i))) as (ys & Hlen & Hys); [intros i z Hz; by apply (H (S i))|].
    exists (y :: ys). simpl. split; [lia|]. intros [|i] z w Hz Hw; simpl in *.
    + by injection Hz as <-; injection Hw as <-.
    + by apply Hys.
Qed.

Section correspondence.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma StartedOnly_unique Θ R L A1 A2 :
    StartedOnly DD Θ R L A1 → StartedOnly DD Θ R L A2 → AEnvEq A1 A2.
  Proof.
    intros (τ1 & H1 & HA1) (τ2 & H2 & HA2). rewrite H1 in H2. injection H2 as <-. by rewrite HA1, HA2.
  Qed.

  Ltac jeq := unfold JudgEq, EJEq, PJEq; simpl; split_and!; first [done|reflexivity|by symmetry|by etrans].

  (** Every derivation by the rules has a valid tree concluding it. *)
  Theorem Typing_tree J : Typing DD FD J → ∃ t, Derives DD FD t J.
  Proof.
    induction 1 as [j Hr|j Hr
      |Θ G Ω f locs args t Ω' ts xs ef Hr Hp IH
      |Θ G Ω K l args t Ω' τs Ls Ls' Hr Hf IHf Hs IHs
      |Θ Γ Σ C Ω x t1 e1 e2 t Ω1 Ω2 H1 IH1 H2 IH2
      |Θ s Γ Σ C Ω K bs e t Ω' Hr H IH
      |Θ G Ω v pats t Ω' s Hr H0 IH0 Hc IHc
      |Θ Γ Σ C A N U l R τ e t Ω' A1 N1 Hr HA HN H IH
      |Θ Γ Σ C A N U l l' K e t Ω' τs L0 A1 N1 Hr HA HN H IH
      |Θ Γ Σ C A N U l l' K jj t0 e t Ω' A1 Hr HA H IH
      |Θ Γ Σ C A N U l t' e t Ω' A1 N1 Hr HA HN H IH
      |Θ G A N U R τa e t A' N' U' A1 A2 U2 Hr HA H IH
      |Θ fd Nb A0 N0 Hr HA HN H IH
      |Θ P t Ω' R L τR A0 N0 Hr HΘ HA HN Hf IHf H IH].
    - exists (RNode (MkTLabel RVar (JExp j)) []). split; [|done]. by apply adequacy_Var.
    - exists (RNode (MkTLabel RConcLoc (JExp j)) []). split; [|done]. by apply adequacy_ConcLoc.
    - (* T-App *)
      destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
      pose proof Hr as (_ & _ & Hlen1 & Hlen2 & _). simpl in Hlen1, Hlen2.
      destruct (list_witnesses (λ i v k, ∃ a l', sch_args ts !! i = Some a ∧ locs !! i = Some l' ∧
          Derives DD FD k (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EVal v) (MkLTy (lty_ty a) l') (MkAlCtx A N U)))) args)
        as (ks & Hks & Hk).
      { intros i v Hv. assert (i < length args) by (by eapply lookup_lt_Some).
        destruct (lookup_lt_is_Some_2 (sch_args ts) i) as [a Ha]; [lia|].
        destruct (lookup_lt_is_Some_2 locs i) as [l' Hl]; [lia|].
        destruct (IH i v a l' Hv Ha Hl) as [k Hd]. exists k, a, l'. done. }
      exists (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U')))) ks).
      split; [|done]. apply adequacy_App. split_and!; [done|done|]. intros i v k Hv Hki.
      destruct (Hk i v k Hv Hki) as (a & l' & Ha & Hl & [Hvk Hck]). split; [done|].
      exists a, l'. split_and!; [done|done|]. rewrite Hck. by apply ExpPrem_intro.
    - (* T-DataConstructor *)
      destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
      pose proof Hr as Hr'. simpl in Hr'. destruct Hr' as (_ & _ & _ & Hlen & _ & HLs' & _).
      set (m := num_factored τs (lty_ty t)) in *.
      destruct (list_witnesses (λ i v k,
          (i < m → ∃ τj, τs !! i = Some τj ∧ Derives DD FD k (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EVal v)
             (MkLTy τj (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K (S i)]))) (MkAlCtx A N U)))) ∧
          (m ≤ i → ∃ a, Ls' !! (i - m) = Some a ∧ Derives DD FD k (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EVal v)
             (MkLTy (lty_ty t) (MkLoc a (loc_pos l))) (MkAlCtx A N U))))) args)
        as (ks & Hks & Hk).
      { intros i v Hv. assert (i < length args) by (by eapply lookup_lt_Some).
        destruct (decide (i < m)) as [Hi|Hi].
        - destruct (lookup_lt_is_Some_2 τs i) as [τj Hτ]; [lia|].
          destruct (IHf (S i) v τj ltac:(lia) ltac:(lia) ltac:(by rewrite Nat.sub_1_r) ltac:(by rewrite Nat.sub_1_r))
            as [k Hd].
          exists k. split; [intros _; by exists τj|lia].
        - destruct (lookup_lt_is_Some_2 Ls' (i - m)) as [a Ha]; [lia|].
          destruct (IHs (i - m) v a ltac:(by replace (m + (i - m)) with i by lia) Ha) as [k Hd].
          exists k. split; [lia|intros _; by exists a]. }
      exists (RNode (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')))) ks).
      split; [|done]. apply adequacy_Data. split_and!; [done|done|]. intros i v k Hv Hki.
      destruct (Hk i v k Hv Hki) as [Hlo Hhi]. split_and!.
      + destruct (decide (i < m)); [by destruct (Hlo ltac:(done)) as (? & ? & ? & ?)|].
        by destruct (Hhi ltac:(lia)) as (? & ? & ? & ?).
      + intros Hi. destruct (Hlo Hi) as (τj & Hτ & Hvk & Hck). exists τj. split; [done|].
        rewrite Hck. by apply ExpPrem_intro.
      + intros Hi. destruct (Hhi Hi) as (a & Ha & Hvk & Hck). exists a. split; [done|].
        rewrite Hck. by apply ExpPrem_intro.
    - (* T-Let *)
      destruct IH1 as [k0 [Hv0 Hc0]], IH2 as [k1 [Hv1 Hc1]]. destruct Ω as [A N U], Ω1 as [A1 N1 U1].
      exists (RNode (MkTLabel (RLet (MkAlCtx A1 N1 U1)) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 e1 e2) t Ω2))) [k0; k1]).
      split; [|done]. apply adequacy_Let. exists k0, k1. split_and!; try done; [rewrite Hc0|rewrite Hc1];
        apply ExpPrem_intro; done || reflexivity.
    - (* T-Pattern *)
      destruct IH as [k [Hv Hck]]. destruct Ω as [A N U].
      exists (RNode (MkTLabel RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) (PClause K bs e) t Ω'))) [k]).
      split; [|done]. apply adequacy_Pattern. split; [done|]. exists k. split_and!; try done.
      rewrite Hck. apply ExpPrem_intro; done || reflexivity.
    - (* T-Case *)
      destruct IH0 as [k0 [Hv0 Hc0]]. destruct G as [Γ Σ C], Ω as [A N U].
      destruct (list_witnesses (λ i p k, Derives DD FD k (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) p t Ω'))) pats)
        as (ks & Hks & Hk); [intros i p Hp; by apply (IHc i p Hp)|].
      exists (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ECase v pats) t Ω'))) (k0 :: ks)).
      split; [|done]. apply adequacy_Case. split_and!; [done|simpl; lia| |].
      + exists k0. split_and!; [done|done|]. rewrite Hc0. apply ExpPrem_intro; done || reflexivity.
      + intros i p k Hp Hki. simpl in Hki. destruct (Hk i p k Hp Hki) as [Hvk Hck]. split; [done|].
        rewrite Hck. apply PatPrem_intro; done || reflexivity.
    - (* T-LetLoc-Start *)
      destruct IH as [k [Hv Hck]].
      exists (RNode (MkTLabel RStart (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t Ω'))) [k]).
      split; [|done]. apply adequacy_Start. split; [done|]. exists k. split_and!; try done.
      rewrite Hck. apply ExpPrem_intro; done || reflexivity.
    - (* T-LetLoc-Advance-Tags *)
      destruct IH as [k [Hv Hck]].
      exists (RNode (MkTLabel (RTags τs L0) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω'))) [k]).
      split; [|done]. apply adequacy_Tags. split; [done|]. exists k. split_and!; try done.
      rewrite Hck. apply ExpPrem_intro; done || reflexivity.
    - (* T-LetLoc-Advance-Field *)
      destruct IH as [k [Hv Hck]].
      exists (RNode (MkTLabel RField (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω'))) [k]).
      split; [|done]. apply adequacy_Field. split; [done|]. exists k. split_and!; try done.
      rewrite Hck. apply ExpPrem_intro; done || reflexivity.
    - (* T-LetLoc-After *)
      destruct IH as [k [Hv Hck]].
      exists (RNode (MkTLabel RAfter (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω'))) [k]).
      split; [|done]. apply adequacy_After. split; [done|]. exists k. split_and!; try done.
      rewrite Hck. apply ExpPrem_intro; done || reflexivity.
    - (* T-LetRegion *)
      destruct IH as [k [Hv Hck]].
      exists (RNode (MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U')))) [k]).
      split; [|done]. apply adequacy_LetRegion. split; [done|]. exists k. split_and!; try done.
      rewrite Hck. apply ExpPrem_intro; try done; split_and!; done || reflexivity.
    - (* T-FunctionDef *)
      destruct IH as [k [Hv Hck]].
      exists (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [k]).
      split; [|done]. apply adequacy_FunDef. split; [done|]. exists k. split_and!; try done.
      rewrite Hck. by apply ExpPrem_intro.
    - (* T-Program *)
      destruct IH as [km [Hvm Hcm]].
      destruct (list_witnesses (λ i fd k, Derives DD FD k (JFun (MkFJ Θ fd))) (top_funs P)) as (ks & Hks & Hk);
        [intros i fd Hfd; by apply (IHf i fd Hfd)|].
      exists (RNode (MkTLabel (RProgram R L) (JProg (MkPrJ Θ P t Ω'))) (ks ++ [km])).
      split; [|done]. apply adequacy_Program. rewrite length_app. simpl. split_and!; [done|lia| |].
      + intros i fd k Hfd Hki. rewrite lookup_app_l in Hki by (rewrite Hks; by eapply lookup_lt_Some).
        by destruct (Hk i fd k Hfd Hki).
      + exists km. split_and!; [rewrite lookup_app_r by lia; by rewrite Hks, Nat.sub_diag|done|].
        rewrite Hcm. apply ExpPrem_intro; try done; first [by exists τR|reflexivity].
  Qed.
End correspondence.

Section correspondence2.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma ExpPrem_to_Typing Θ G A N U e t O c :
    ExpPrem Θ (eq G) (AEnvEq A) (eq N) (eq U) e t (AlCtxEq O) c → Typing DD FD c →
    Typing DD FD (JExp (MkEJ Θ G (MkAlCtx A N U) e t O)).
  Proof.
    intros (G' & Ac & Nc & Uc & Oc & -> & <- & HA & <- & <- & HO)%ExpPrem_inv HT.
    eapply Typing_proper; [exact HT|]. unfold JudgEq, EJEq. simpl. split_and!; try done; by symmetry.
  Qed.

  Lemma ExpPrem_to_Typing_gen Θ G PA PN U e t O c :
    ExpPrem Θ (eq G) PA PN (eq U) e t (AlCtxEq O) c → Typing DD FD c →
    ∃ Ac Nc, PA Ac ∧ PN Nc ∧ Typing DD FD (JExp (MkEJ Θ G (MkAlCtx Ac Nc U) e t O)).
  Proof.
    intros (G' & Ac & Nc & Uc & Oc & -> & <- & HA & HN & <- & HO)%ExpPrem_inv HT.
    exists Ac, Nc. split_and!; try done. eapply Typing_proper; [exact HT|].
    unfold JudgEq, EJEq. simpl. split_and!; try done; first [reflexivity|by symmetry].
  Qed.

  Lemma PatPrem_to_Typing Θ s G A N U p t O c :
    PatPrem Θ s (eq G) (AEnvEq A) (eq N) (eq U) p t (AlCtxEq O) c → Typing DD FD c →
    Typing DD FD (JPat (MkPJ Θ s G (MkAlCtx A N U) p t O)).
  Proof.
    intros (G' & Ac & Nc & Uc & Oc & -> & <- & HA & <- & <- & HO)%PatPrem_inv HT.
    eapply Typing_proper; [exact HT|]. unfold JudgEq, PJEq. simpl. split_and!; try done; by symmetry.
  Qed.

  Ltac bad Hv := apply TValid_adequacy in Hv; destruct Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.

  (** Every valid tree's conclusion is derivable by the rules. *)
  Theorem tree_Typing t : TValid DD FD t → Typing DD FD (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv.
    assert (Hks : ∀ k, k ∈ ks → Typing DD FD (tconcl k)).
    { pose proof Hv as Hv'. rewrite TValid_node in Hv'. destruct Hv' as [_ Hall]. intros k Hk.
      rewrite Forall_forall in IH, Hall. by apply IH, Hall. }
    assert (Hksi : ∀ i k, ks !! i = Some k → Typing DD FD (tconcl k)).
    { intros i k Hk. apply Hks. by eapply elem_of_list_lookup_2. }
    destruct lab as [r J]. unfold tconcl. simpl.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |s| |τs L0| | |A2 U2|Nb|R L],
      J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]|[Θ s' [Γ Σ C] [A N U] p t [A' N' U']]|[Θ fd]|[Θ P t [A' N' U']]];
      try (bad Hv).
    - apply adequacy_Var in Hv as [Hr ->]. by apply T_Var.
    - apply adequacy_ConcLoc in Hv as [Hr ->]. by apply T_ConcLoc.
    - (* T-App *)
      destruct e as [|f locs args| | | | |]; try (bad Hv).
      apply adequacy_App in Hv as (Hr & Hlen & Hl). apply T_App with ts xs ef; [done|].
      intros i v a l' Hvi Ha Hli. destruct (lookup_lt_is_Some_2 ks i) as [k Hk].
      { rewrite Hlen. by eapply lookup_lt_Some. }
      destruct (Hl i v k Hvi Hk) as [_ (a' & l'' & Ha' & Hl'' & Hp)]. rewrite Ha in Ha'. rewrite Hli in Hl''.
      injection Ha' as <-. injection Hl'' as <-. eapply ExpPrem_to_Typing; [exact Hp|]. by eapply Hksi.
    - (* T-DataConstructor *)
      destruct e as [| |K l args| | | |]; try (bad Hv).
      apply adequacy_Data in Hv as (Hr & Hlen & Hl). apply T_Data with τs Ls Ls'; [done| |].
      + intros jj v τj H1 H2 Hvj Hτ. destruct (lookup_lt_is_Some_2 ks (jj - 1)) as [k Hk].
        { rewrite Hlen. by eapply lookup_lt_Some. }
        destruct (Hl (jj - 1) v k Hvj Hk) as (_ & Hlo & _). destruct (Hlo ltac:(lia)) as (τj' & Hτ' & Hp).
        rewrite Hτ in Hτ'. injection Hτ' as <-. replace (S (jj - 1)) with jj in Hp by lia.
        eapply ExpPrem_to_Typing; [exact Hp|]. by eapply Hksi.
      + intros tt v a Hvt Ha. destruct (lookup_lt_is_Some_2 ks (num_factored τs (lty_ty t) + tt)) as [k Hk].
        { rewrite Hlen. by eapply lookup_lt_Some. }
        destruct (Hl _ v k Hvt Hk) as (_ & _ & Hhi). destruct (Hhi ltac:(lia)) as (a' & Ha' & Hp).
        replace (num_factored τs (lty_ty t) + tt - num_factored τs (lty_ty t)) with tt in Ha' by lia.
        rewrite Ha in Ha'. injection Ha' as <-. eapply ExpPrem_to_Typing; [exact Hp|]. by eapply Hksi.
    - (* T-Let *)
      destruct e as [| | |x t1 e1 e2| | |]; try (bad Hv).
      apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1). destruct mid as [Am Nm Um].
      apply T_Let with (Ω1 := MkAlCtx Am Nm Um).
      + eapply ExpPrem_to_Typing; [exact H0|]. apply Hks. left.
      + eapply ExpPrem_to_Typing; [exact H1|]. apply Hks. right. left.
    - (* T-Pattern *)
      destruct p as [K bs e]. apply adequacy_Pattern in Hv as (Hr & k & -> & _ & H0).
      apply T_Pattern; [done|]. eapply ExpPrem_to_Typing; [exact H0|]. apply Hks. left.
    - (* T-Case *)
      destruct e as [| | | | | |v pats]; try (bad Hv).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & _ & H0) & Hl). apply T_Case with (s := s); [done| |].
      + eapply ExpPrem_to_Typing; [exact H0|]. by eapply Hksi.
      + intros i p Hp. destruct (lookup_lt_is_Some_2 ks (S i)) as [k Hk].
        { rewrite Hlen. apply lookup_lt_Some in Hp. lia. }
        destruct (Hl i p k Hp Hk) as [_ Hc]. eapply PatPrem_to_Typing; [exact Hc|]. by eapply Hksi.
    - (* T-LetLoc-Start *)
      destruct e as [| | | |l [R τ| | |] e0| |]; try (bad Hv).
      apply adequacy_Start in Hv as (Hr & k & -> & _ & H0).
      destruct (ExpPrem_to_Typing_gen _ _ _ _ _ _ _ _ _ H0 ltac:(apply Hks; left)) as (A1 & N1 & HA1 & HN1 & HT).
      by eapply T_Start.
    - (* T-LetLoc-Advance-Tags *)
      destruct e as [| | | |l [|l' K| |] e0| |]; try (bad Hv).
      apply adequacy_Tags in Hv as (Hr & k & -> & _ & H0).
      destruct (ExpPrem_to_Typing_gen _ _ _ _ _ _ _ _ _ H0 ltac:(apply Hks; left)) as (A1 & N1 & HA1 & HN1 & HT).
      by eapply T_Tags.
    - (* T-LetLoc-Advance-Field *)
      destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try (bad Hv).
      apply adequacy_Field in Hv as (Hr & k & -> & _ & H0).
      destruct (ExpPrem_to_Typing_gen _ _ _ _ _ _ _ _ _ H0 ltac:(apply Hks; left)) as (A1 & N1 & HA1 & <- & HT).
      by eapply T_Field.
    - (* T-LetLoc-After *)
      destruct e as [| | | |l [| |t'|] e0| |]; try (bad Hv).
      apply adequacy_After in Hv as (Hr & k & -> & _ & H0).
      destruct (ExpPrem_to_Typing_gen _ _ _ _ _ _ _ _ _ H0 ltac:(apply Hks; left)) as (A1 & N1 & HA1 & HN1 & HT).
      by eapply T_After.
    - (* T-LetRegion *)
      destruct e as [| | | | |R τa e0|]; try (bad Hv).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & H0).
      apply ExpPrem_inv in H0 as (G' & A1 & Nc & Uc & Oc & Hck & <- & HA1 & <- & <- & (HO1 & HO2 & HO3)).
      eapply T_LetRegion; [exact Hr|exact HA1|].
      eapply Typing_proper; [apply Hks; left|]. rewrite Hck. destruct Oc as [Ao No Uo]. simpl in *. subst.
      unfold JudgEq, EJEq. simpl. split_and!; try done; reflexivity.
    - (* T-FunctionDef *)
      apply adequacy_FunDef in Hv as (Hr & k & -> & _ & H0).
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & Hck & <- & HA0 & HN0 & <- & (HO1 & HO2 & HO3)).
      eapply T_FunDef; [exact Hr|exact HA0|exact HN0|].
      eapply Typing_proper; [apply Hks; left|]. rewrite Hck. destruct Oc as [Ao No Uo]. simpl in *. subst.
      unfold JudgEq, EJEq. simpl. split_and!; try done. split_and!; [|done|done]. simpl. by eapply StartedOnly_unique.
    - (* T-Program *)
      apply adequacy_Program in Hv as (Hr & Hlen & Hf & (km & Hkm & _ & Hm)).
      apply ExpPrem_inv in Hm as (G' & A0 & N0 & U0 & Oc & Hck & (τR & HΘ & ->) & HA0 & HN0 & <- & HO).
      eapply T_Program; [exact Hr|exact HΘ|exact HA0|exact HN0| |].
      + intros i fd Hfd. destruct (lookup_lt_is_Some_2 ks i) as [k Hk].
        { rewrite Hlen. apply lookup_lt_Some in Hfd. lia. }
        destruct (Hf i fd k Hfd Hk) as [_ Hc]. rewrite <-Hc. by eapply Hksi.
      + eapply Typing_proper; [by eapply Hksi|]. rewrite Hck.
        unfold JudgEq, EJEq. simpl. split_and!; try done; try reflexivity; by symmetry.
  Qed.

  (** Derivability correspondence: a judgment is derivable by the rules
      exactly when some valid tree derives it. This concerns which
      judgments hold. It neither identifies proofs of [Typing] with trees
      nor claims that a judgment has one derivation. *)
  Theorem Typing_iff_tree J : Typing DD FD J ↔ ∃ t, Derives DD FD t J.
  Proof.
    split; [apply Typing_tree|]. intros (t & Hv & <-). by apply tree_Typing.
  Qed.

  (** Derivability by trees is invariant under judgment equivalence: the
      root's conclusion may be replaced by an equivalent one, the children
      unchanged. *)
  Theorem Derives_proper t J J' : Derives DD FD t J → JudgEq J J' →
    Derives DD FD (RNode (MkTLabel (lrule (rlabel t)) J') (rkids t)) J'.
  Proof.
    destruct t as [[r J0] ks]. intros [Hv HJ] HJJ. unfold tconcl in HJ. simpl in HJ. subst J0.
    split; [|reflexivity]. simpl rkids. simpl rlabel. simpl lrule.
    apply TValid_node. apply TValid_node in Hv as [Hok Hks]. split; [|done].
    apply (NodeOK_proper (MkTLabel r J) (MkTLabel r J') (tconcl <$> ks)); [split; [reflexivity|exact HJJ]| |exact Hok].
    induction (tconcl <$> ks); constructor; [reflexivity|done].
  Qed.

  Corollary Derivable_proper J J' : (∃ t, Derives DD FD t J) → JudgEq J J' → ∃ t, Derives DD FD t J'.
  Proof. intros [t Ht] HJ. eexists. by eapply Derives_proper. Qed.
End correspondence2.

(** ** Rule identity, roles, clause-completeness and [Θ] under equivalence *)

(** The rule a node applies, without its data. *)
Inductive RuleName :=
  NVarR | NConcLocR | NAppR | NDataR | NLetR | NPatternR | NCaseR | NStartR | NTagsR | NFieldR | NAfterR
  | NLetRegionR | NFunDefR | NProgramR.

Definition rule_name (r : TRule) : RuleName :=
  match r with
  | RVar => NVarR | RConcLoc => NConcLocR | RApp _ _ _ => NAppR | RData _ _ _ => NDataR | RLet _ => NLetR
  | RPattern => NPatternR | RCase _ => NCaseR | RStart => NStartR | RTags _ _ => NTagsR | RField => NFieldR
  | RAfter => NAfterR | RLetRegion _ _ => NLetRegionR | RFunDef _ => NFunDefR | RProgram _ _ => NProgramR
  end.

Lemma RuleEq_name r1 r2 : RuleEq r1 r2 → rule_name r1 = rule_name r2.
Proof. destruct r1, r2; simpl; intros H; try done; by subst. Qed.

(** Equivalent trees apply the same rule at every address. *)
Theorem rtree_rel_rule_name t u p l1 :
  rtree_rel LabelEq t u → label_at t p = Some l1 →
  ∃ l2, label_at u p = Some l2 ∧ rule_name (lrule l1) = rule_name (lrule l2) ∧ LabelEq l1 l2.
Proof.
  intros Hr Hl. destruct (rtree_rel_label_at _ _ _ p l1 Hr Hl) as (l2 & Hl2 & HL).
  exists l2. split_and!; [done| |done]. apply RuleEq_name, HL.
Qed.

(** Child roles depend only on the rule and, for T-Program, the number of
    function declarations, both kept by equivalence. *)
Lemma child_role_proper l1 l2 i : LabelEq l1 l2 → child_role l1 i = child_role l2 i.
Proof.
  destruct l1 as [r1 J1], l2 as [r2 J2]. intros [Hr HJ]. unfold child_role. simpl in *.
  destruct r1, r2; simpl in Hr; try done; try discriminate; try (by subst).
  destruct J1, J2; simpl in HJ; try done. destruct HJ as (_ & -> & _). done.
Qed.

Lemma label_at_None_rel t u p : rtree_rel LabelEq t u → label_at t p = None → label_at u p = None.
Proof. intros Hr. by apply (rtree_rel_label_at_None LabelEq t u p Hr). Qed.

(** The role at every address is kept by equivalence. *)
Theorem role_at_proper t u p : rtree_rel LabelEq t u → role_at t p = role_at u p.
Proof.
  intros Hr. unfold role_at. destruct p as [|i p]; [done|].
  destruct (last (i :: p)) as [j|]; [|done].
  destruct (label_at t (take (length (i :: p) - 1) (i :: p))) as [l1|] eqn:H1.
  - destruct (rtree_rel_label_at _ _ _ _ l1 Hr H1) as (l2 & H2 & HL). rewrite H2. simpl.
    f_equal. by apply child_role_proper.
  - by rewrite (label_at_None_rel t u _ Hr H1).
Qed.

Lemma case_clauses_proper l1 l2 : LabelEq l1 l2 → case_clauses l1 = case_clauses l2.
Proof.
  destruct l1 as [r1 J1], l2 as [r2 J2]. intros [Hr HJ]. unfold case_clauses. simpl in *.
  destruct r1, r2; simpl in Hr; try done; try discriminate.
  destruct J1, J2; simpl in HJ; try done. destruct HJ as (_ & _ & _ & -> & _). done.
Qed.

(** Clause-completeness is kept by equivalence. *)
Theorem ClauseComplete_proper t u : rtree_rel LabelEq t u → ClauseComplete t → ClauseComplete u.
Proof.
  intros Hr Hc p l2 n Hl2 Hn.
  destruct (label_at t p) as [l1|] eqn:Hl1.
  - destruct (rtree_rel_label_at _ _ _ _ l1 Hr Hl1) as (l2' & Hl2' & HL). rewrite Hl2 in Hl2'.
    injection Hl2' as <-. apply (Hc p l1 n Hl1). by rewrite (case_clauses_proper _ _ HL).
  - rewrite (rtree_rel_label_at_None LabelEq t u p Hr) in Hl1. congruence.
Qed.

(** Node addresses and child order are kept: the same addresses, and the
    [i]-th child corresponds to the [i]-th child. *)
Corollary rtree_rel_addresses t u p : rtree_rel LabelEq t u → IsNode t p ↔ IsNode u p.
Proof. apply rtree_rel_IsNode. Qed.

Section theta.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Each node carries its own [Θ]: every premise is read at its
      conclusion's [Θ], except T-LetRegion's body, read at [Θ[R ↦ τ_ann]]. *)
  Theorem TValid_child_theta lab ks i k :
    TValid DD FD (RNode lab ks) → ks !! i = Some k →
    judg_theta (tconcl k) = judg_theta (lconcl lab) ∨
    ∃ A2 U2 Θ G Ω R τa e t Ω', lab = MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G Ω (ELetRegion R τa e) t Ω')) ∧
      judg_theta (tconcl k) = <[R := τa]> Θ.
  Proof.
    intros Hv Hk. apply TValid_adequacy in Hv as (Hr & Hlen & Hl & _).
    destruct (lookup_lt_is_Some_2 (RulePrems DD lab) i) as [P HP]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
    pose proof (Hl i P k HP Hk) as HPk. clear Hl Hlen.
    destruct lab as [r J]. unfold RulePrems, RuleConcl in *. simpl in *.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |s| |τs L0| | |A2 U2|Nb|R L],
      J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]|[Θ s' [Γ Σ C] [A N U] p t [A' N' U']]|[Θ fd]|[Θ P' t [A' N' U']]];
      simpl in *; try done.
    - destruct e as [|f locs args| | | | |]; try done. rewrite list_lookup_imap in HP.
      destruct (args !! i); simpl in HP; [|discriminate]. injection HP as <-. simpl in HPk.
      destruct HPk as (? & ? & _ & _ & (? & ? & ? & ? & ? & -> & _)%ExpPrem_inv). by left.
    - destruct e as [| |K l args| | | |]; try done. rewrite list_lookup_imap in HP.
      destruct (args !! i); simpl in HP; [|discriminate]. injection HP as <-. simpl in HPk.
      destruct (decide _).
      + destruct HPk as (? & _ & (? & ? & ? & ? & ? & -> & _)%ExpPrem_inv). by left.
      + destruct HPk as (? & _ & (? & ? & ? & ? & ? & -> & _)%ExpPrem_inv). by left.
    - destruct e; try done. destruct i as [|[|i]]; simpl in HP; simplify_eq;
        apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _); by left.
    - destruct p. destruct i; simpl in HP; simplify_eq. apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
    - destruct e as [| | | | | |v pats]; try done. destruct i as [|i]; simpl in HP.
      + simplify_eq. apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
      + rewrite list_lookup_fmap in HP. destruct (pats !! i); simpl in HP; [|discriminate].
        injection HP as <-. apply PatPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
    - destruct e as [| | | |l []| |]; try done. destruct i; simpl in HP; simplify_eq.
      apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
    - destruct e as [| | | |l []| |]; try done. destruct i; simpl in HP; simplify_eq.
      apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
    - destruct e as [| | | |l []| |]; try done. destruct i; simpl in HP; simplify_eq.
      apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
    - destruct e as [| | | |l []| |]; try done. destruct i; simpl in HP; simplify_eq.
      apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
    - destruct e as [| | | | |R τa e0|]; try done. destruct i; simpl in HP; simplify_eq.
      apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). right.
      by eexists A2, U2, Θ, (MkTyCtx Γ Σ C), (MkAlCtx A N U), R, τa, e0, t, (MkAlCtx A' N' U').
    - destruct i; simpl in HP; simplify_eq. apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
    - destruct (decide (i < length (top_funs P'))) as [Hi|Hi].
      + rewrite lookup_app_l in HP by (by rewrite length_fmap). rewrite list_lookup_fmap in HP.
        destruct (top_funs P' !! i); simpl in HP; [|discriminate]. injection HP as <-.
        unfold FunPrem in HPk. rewrite HPk. by left.
      + rewrite lookup_app_r in HP by (rewrite length_fmap; lia). rewrite length_fmap in HP.
        destruct (i - length (top_funs P')); simpl in HP; [|by destruct n].
        injection HP as <-. apply ExpPrem_inv in HPk as (? & ? & ? & ? & ? & -> & _). by left.
  Qed.

  (** A value-premise child concludes a value's judgment, read at the
      parent's contexts and returning them unchanged. *)
  Theorem TValid_value_premise lab ks i k :
    TValid DD FD (RNode lab ks) → ks !! i = Some k → child_role lab i = RoleValuePrem →
    ∃ Θ G Ω v t' Ω', tconcl k = JExp (MkEJ Θ G Ω (EVal v) t' Ω') ∧ AlCtxEq Ω' Ω.
  Proof.
    intros Hv Hk Hrole. apply TValid_adequacy in Hv as (Hr & Hlen & Hl & _).
    destruct (lookup_lt_is_Some_2 (RulePrems DD lab) i) as [P HP]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
    pose proof (Hl i P k HP Hk) as HPk. clear Hl Hlen.
    destruct lab as [r J]. unfold RulePrems, RuleConcl, child_role in *. simpl in *.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |s| |τs L0| | |A2 U2|Nb|R L],
      J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]|[Θ s' [Γ Σ C] [A N U] p t [A' N' U']]|[Θ fd]|[Θ P' t [A' N' U']]];
      simpl in *; try done.
    - destruct e as [|f locs args| | | | |]; try done. rewrite list_lookup_imap in HP.
      destruct (args !! i); simpl in HP; [|discriminate]. injection HP as <-. simpl in HPk.
      destruct HPk as (? & ? & _ & _ & (? & ? & ? & ? & Oc & -> & _ & HA & <- & <- & HO)%ExpPrem_inv).
      do 6 eexists. split; [done|]. destruct Oc as [Ao No Uo]. destruct HO as (H1 & H2 & H3). simpl in *.
      split_and!; simpl; [by rewrite <-H1, HA|done|done].
    - destruct e as [| |K l args| | | |]; try done. rewrite list_lookup_imap in HP.
      destruct (args !! i); simpl in HP; [|discriminate]. injection HP as <-. simpl in HPk.
      destruct (decide _).
      + destruct HPk as (? & _ & (? & ? & ? & ? & Oc & -> & _ & HA & <- & <- & HO)%ExpPrem_inv).
        do 6 eexists. split; [done|]. destruct Oc as [Ao No Uo]. destruct HO as (H1 & H2 & H3). simpl in *.
        split_and!; simpl; [by rewrite <-H1, HA|done|done].
      + destruct HPk as (? & _ & (? & ? & ? & ? & Oc & -> & _ & HA & <- & <- & HO)%ExpPrem_inv).
        do 6 eexists. split; [done|]. destruct Oc as [Ao No Uo]. destruct HO as (H1 & H2 & H3). simpl in *.
        split_and!; simpl; [by rewrite <-H1, HA|done|done].
    - destruct e as [| | | | | |v pats]; try done. destruct i as [|i]; simpl in HP; [|discriminate]. simplify_eq.
      apply ExpPrem_inv in HPk as (? & ? & ? & ? & Oc & -> & _ & HA & <- & <- & HO).
      do 6 eexists. split; [done|]. destruct Oc as [Ao No Uo]. destruct HO as (H1 & H2 & H3). simpl in *.
      split_and!; simpl; [by rewrite <-H1, HA|done|done].
    - destruct (decide _); discriminate.
  Qed.
End theta.

(** Clause-completeness, node by node: the node's own clause count, and
    every child clause-complete. *)
Lemma ClauseComplete_node lab ks :
  ClauseComplete (RNode lab ks) ↔ (∀ n, case_clauses lab = Some n → 1 ≤ n) ∧ Forall ClauseComplete ks.
Proof.
  split.
  - intros H. split; [intros n Hn; by apply (H [] lab n)|].
    apply Forall_lookup_2. intros i k Hk p lab' n Hl Hn. apply (H (i :: p) lab' n); [|done].
    unfold label_at in *. simpl. rewrite Hk. simpl. done.
  - intros [Hr Hks] [|i p] lab' n Hl Hn.
    + unfold label_at in Hl. simpl in Hl. injection Hl as <-. by apply Hr.
    + unfold label_at in Hl. simpl in Hl. destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hl.
      eapply (Forall_lookup_1 _ _ _ _ Hks Hk); [|done]. done.
Qed.
