(** * Adding unused unstarted keys to a derivation

    The converse of lem:strengthen-a's construction, at the derivation
    level: [rq_tree Q t] adds [Q]'s keys, each as [φ], to every allocation
    environment of [t] that lacks them ([a_restore], lem:inert-restore's
    extension), changing nothing else. The transformed tree is valid when no
    member of [Q] occurs in the root's subject ([TValid_rq]): every rule
    reads and writes [A] at keys its own subject names, the operations
    commute with the extension there, and freshness is asked of atoms and of
    the subject's own [letregion] regions, never of a member of [Q].
    Removing [Q] after adding it is removing it ([rs_rq_tree]).

    No source result is stated here: this is the derivation-level reading of
    restoration, used to build rooted examples with [Q ≠ ∅]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Store Resolve Alloc Results.Restriction Results.InertRestore.

(** ** Restoration and the environment operations *)

Lemma a_restore_insert Q A R s : a_restore Q (<[R := s]> A) = <[R := s]> (a_restore Q A).
Proof. unfold a_restore. by rewrite insert_union_l. Qed.

Lemma a_restore_delete Q A R : R ∉ Q → a_restore Q (delete R A) = delete R (a_restore Q A).
Proof.
  intros HR. unfold a_restore. rewrite delete_union. f_equal. symmetry. apply delete_notin.
  by apply lookup_gset_to_gmap_None.
Qed.

Lemma a_drop_restore Q A : a_drop Q (a_restore Q A) = a_drop Q A.
Proof.
  apply map_eq. intros R. rewrite !a_drop_lookup. destruct (decide (R ∈ Q)); [done|]. by apply a_restore_out.
Qed.

Lemma AEnvEq_restore Q A B : AEnvEq A B → AEnvEq (a_restore Q A) (a_restore Q B).
Proof.
  intros H R. destruct (decide (R ∈ Q)) as [HR|HR]; [|rewrite !a_restore_out by done; apply H].
  specialize (H R). destruct (A !! R) as [s|] eqn:EA, (B !! R) as [s'|] eqn:EB; simpl in H; try done.
  - by rewrite (a_restore_old Q A R s EA), (a_restore_old Q B R s' EB).
  - by rewrite (a_restore_new Q A R EA HR), (a_restore_new Q B R EB HR).
Qed.

Lemma opt_rel_restore Q (o : option AEnv) A1 :
  opt_rel AEnvEq o (Some A1) → opt_rel AEnvEq (a_restore Q <$> o) (Some (a_restore Q A1)).
Proof. destruct o; simpl; [apply AEnvEq_restore|done]. Qed.

(** Restoring adds only the region names of [Q]. *)
Lemma AFresh_restore Q a A : AFresh a A → (∀ R, R ∈ Q → a ≠ NRegion R) → AFresh a (a_restore Q A).
Proof.
  intros H HQ (R & s & Hs & Ho). apply a_restore_cases in Hs as [Hs|(_ & HRQ & ->)].
  - apply H. by exists R, s.
  - destruct Ho as [->|Ho]; [by apply (HQ R HRQ)|done].
Qed.

Section ops.
  Context (DD : Decls) (Θ : Theta).

  Lemma Observe_restore Q A R π o : R ∉ Q → Observe DD Θ (a_restore Q A) R π o ↔ Observe DD Θ A R π o.
  Proof. intros HR. unfold Observe. by rewrite a_restore_out. Qed.

  Lemma a_start_restore Q A R L : R ∉ Q → a_start DD Θ (a_restore Q A) R L = a_restore Q <$> a_start DD Θ A R L.
  Proof. intros HR. unfold a_start. destruct (Θ !! R); simpl; [by rewrite a_restore_insert|done]. Qed.

  Lemma a_point_restore Q A R π L : R ∉ Q → a_point DD Θ (a_restore Q A) R π L = a_restore Q <$> a_point DD Θ A R π L.
  Proof.
    intros HR. unfold a_point. destruct (Θ !! R) as [τR|]; simpl; [|done].
    destruct (decide (PathOf DD τR π)); [|done]. rewrite a_restore_out by done.
    destruct (A !! R) as [[|f]|]; simpl; try done. by rewrite a_restore_insert.
  Qed.

  Lemma a_desc_restore Q A R π L : R ∉ Q → a_desc DD Θ (a_restore Q A) R π L = a_restore Q <$> a_desc DD Θ A R π L.
  Proof.
    intros HR. unfold a_desc. destruct (Θ !! R) as [τR|]; simpl; [|done].
    destruct (decide (PathOf DD τR π)); [|done]. rewrite a_restore_out by done.
    destruct (A !! R) as [[|f]|]; simpl; try done. by rewrite a_restore_insert.
  Qed.

  Lemma a_insert_restore Q A R : R ∉ Q → a_insert (a_restore Q A) R = a_restore Q <$> a_insert A R.
  Proof.
    intros HR. unfold a_insert. rewrite a_restore_out by done.
    destruct (A !! R); simpl; [done|]. by rewrite a_restore_insert.
  Qed.
End ops.

(** ** The transform *)

Definition rq_al (Q : gset Region) (Ω : AlCtx) : AlCtx := MkAlCtx (a_restore Q (ac_A Ω)) (ac_N Ω) (ac_U Ω).

Definition rq_judg (Q : gset Region) (J : Judg) : Judg :=
  match J with
  | JExp (MkEJ Θ G Ω e t Ω') => JExp (MkEJ Θ G (rq_al Q Ω) e t (rq_al Q Ω'))
  | JPat (MkPJ Θ s G Ω p t Ω') => JPat (MkPJ Θ s G (rq_al Q Ω) p t (rq_al Q Ω'))
  | _ => J
  end.

Definition rq_rule (Q : gset Region) (r : TRule) : TRule :=
  match r with
  | RLet mid => RLet (rq_al Q mid)
  | RLetRegion A2 U2 => RLetRegion (a_restore Q A2) U2
  | r => r
  end.

Definition rq_lab (Q : gset Region) (lab : TLabel) : TLabel := MkTLabel (rq_rule Q (lrule lab)) (rq_judg Q (lconcl lab)).

Definition rq_tree (Q : gset Region) (t : rtree TLabel) : rtree TLabel := tmap (rq_lab Q) t.

Lemma rq_tree_node Q lab ks : rq_tree Q (RNode lab ks) = RNode (rq_lab Q lab) (rq_tree Q <$> ks).
Proof. done. Qed.

Lemma tconcl_rq Q t : tconcl (rq_tree Q t) = rq_judg Q (tconcl t).
Proof. by destruct t. Qed.

Lemma ExpPrem_rq Q Θ PG PA PN PU e t PO c (PA' : AEnv → Prop) (PO' : AlCtx → Prop) :
  ExpPrem Θ PG PA PN PU e t PO c → (∀ A, PA A → PA' (a_restore Q A)) → (∀ O, PO O → PO' (rq_al Q O)) →
  ExpPrem Θ PG PA' PN PU e t PO' (rq_judg Q c).
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & HG & HA & HN & HU & -> & -> & HO) H1 H2. split_and!; try done; [by apply H1|by apply H2].
Qed.

Lemma PatPrem_rq Q Θ s PG PA PN PU p t PO c (PA' : AEnv → Prop) (PO' : AlCtx → Prop) :
  PatPrem Θ s PG PA PN PU p t PO c → (∀ A, PA A → PA' (a_restore Q A)) → (∀ O, PO O → PO' (rq_al Q O)) →
  PatPrem Θ s PG PA' PN PU p t PO' (rq_judg Q c).
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & HG & HA & HN & HU & -> & -> & HO) H1 H2. split_and!; try done; [by apply H1|by apply H2].
Qed.

Lemma FreshCtx_rq Q a G Ω : (∀ R, R ∈ Q → a ≠ NRegion R) → FreshCtx a G Ω → FreshCtx a G (rq_al Q Ω).
Proof.
  destruct Ω as [A N U]. intros HQ (H1 & H2 & H3 & H4 & H5 & H6). unfold FreshCtx, rq_al. simpl.
  split_and!; try done. by apply AFresh_restore.
Qed.

Lemma rq_eqA Q A : ∀ A0, AEnvEq A A0 → AEnvEq (a_restore Q A) (a_restore Q A0).
Proof. intros A0. apply AEnvEq_restore. Qed.

Lemma rq_eqO Q Ω : ∀ O, AlCtxEq Ω O → AlCtxEq (rq_al Q Ω) (rq_al Q O).
Proof. intros O (HA & HN & HU). split_and!; [by apply AEnvEq_restore|done|done]. Qed.

(** ** Validity *)

Section valid_rq.
  Context (DD : Decls) (FD : list FunDecl) (Q : gset Region).

  Theorem TValid_rq t : TValid DD FD t → SubjAvoid Q (tconcl t) → TValid DD FD (rq_tree Q t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv HJ.
    assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → SubjAvoid Q (tconcl k) → TValid DD FD (rq_tree Q k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH. by eapply elem_of_list_lookup_2. }
    rewrite rq_tree_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ G Ω e t Ω']. apply adequacy_Var in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct G as [Γ Σ C]. destruct Hr as (Hz & HS & HT & HΩ).
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl]. apply adequacy_Var. split; [|done]. simpl.
      split_and!; [done|done|done|by apply rq_eqO].
    - (* T-Concrete-Loc *)
      destruct j as [Θ G Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct G as [Γ Σ C]. destruct Hr as (Hl & HS & HT & HΩ).
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl]. apply adequacy_ConcLoc. split; [|done]. simpl.
      split_and!; [done|done|done|by apply rq_eqO].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl rq_al ac_A ac_N ac_U].
      apply adequacy_App. split_and!.
      + simpl in Hr |- *. destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
        assert (HR : pos_region (loc_pos (lty_loc t)) ∉ Q).
        { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. apply elem_of_cons. right. apply elem_of_app. left.
          eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|done]. }
        split_and!; try done.
        * unfold ObsAt. by apply Observe_restore.
        * by apply AEnvEq_restore.
      + by rewrite length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk as <-. destruct (Hks i v k0 Hvi Hk0) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply (IHk i k0 Hk0 Hv0). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. apply elem_of_cons. right. apply elem_of_app. right.
          eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|done].
        * exists a, l'. split_and!; [done|done|]. rewrite tconcl_rq.
          eapply ExpPrem_rq; [exact Hp|apply rq_eqA|apply rq_eqO].
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : pos_region (loc_pos l) ∉ Q).
      { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names]. set_solver. }
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl rq_al ac_A ac_N ac_U].
      apply adequacy_Data. split_and!.
      + simpl in Hr |- *.
        destruct Hr as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17 & D18 & D19 & D20).
        split_and!; try done.
        * intros Hp. destruct (D14 Hp) as (a & ? & Ho). exists a. split; [done|]. unfold ObsAt. by apply Observe_restore.
        * intros Hp. destruct (D15 Hp) as (a & ? & Ho & ?). exists a. split_and!; [done| |done].
          unfold ObsAt. by apply Observe_restore.
        * rewrite a_desc_restore by done. by apply opt_rel_restore.
      + by rewrite length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk as <-. destruct (Hks i v k0 Hvi Hk0) as (Hv0 & H1 & H2).
        assert (Hsub : QAvoids Q (expr_names (EVal v))).
        { eapply QAvoids_sub; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. apply elem_of_app. right.
          eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|done]. }
        split_and!.
        * apply (IHk i k0 Hk0 Hv0). destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). by eapply SubjAvoid_ExpPrem.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply SubjAvoid_ExpPrem.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. rewrite tconcl_rq.
          eapply ExpPrem_rq; [exact Hp|apply rq_eqA|apply rq_eqO].
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. rewrite tconcl_rq.
          eapply ExpPrem_rq; [exact Hp|apply rq_eqA|apply rq_eqO].
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl].
      apply adequacy_Let. exists (rq_tree Q k0), (rq_tree Q k1). split_and!.
      + done.
      + apply (IHk 0 k0 eq_refl Hv0). eapply SubjAvoid_ExpPrem; [exact H0|]. eapply QAvoids_sub; [exact HJ|].
        intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
      + apply (IHk 1 k1 eq_refl Hv1). eapply SubjAvoid_ExpPrem; [exact H1|]. eapply QAvoids_sub; [exact HJ|].
        intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
      + rewrite tconcl_rq. eapply ExpPrem_rq; [exact H0|apply rq_eqA|apply rq_eqO].
      + rewrite tconcl_rq. eapply ExpPrem_rq; [exact H1|apply rq_eqA|apply rq_eqO].
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl].
      apply adequacy_Pattern. split.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
        intros i b Hb. apply FreshCtx_rq; [intros ? ? [=]|by apply (H2 i b)].
      + exists (rq_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rq. eapply ExpPrem_rq; [exact Hp|apply rq_eqA|apply rq_eqO].
    - (* T-Case *)
      destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hks). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl].
      apply adequacy_Case. split_and!.
      + exact Hr.
      + by rewrite length_fmap.
      + exists (rq_tree Q k0). split_and!.
        * by rewrite list_lookup_fmap, Hk0.
        * apply (IHk 0 k0 Hk0 Hv0). eapply SubjAvoid_ExpPrem; [exact Hp0|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rq. eapply ExpPrem_rq; [exact Hp0|apply rq_eqA|apply rq_eqO].
      + intros i p k Hpi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! S i) as [k1|] eqn:Hk1; [|done].
        injection Hk as <-. destruct (Hks i p k1 Hpi Hk1) as (Hv1 & Hp1). split.
        * apply (IHk _ k1 Hk1 Hv1). eapply SubjAvoid_PatPrem; [exact Hp1|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p).
          split; [done|]. apply elem_of_list_In, in_map_iff. exists p. split; [done|].
          apply elem_of_list_In. by eapply elem_of_list_lookup_2.
        * rewrite tconcl_rq. eapply PatPrem_rq; [exact Hp1|apply rq_eqA|apply rq_eqO].
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : R ∉ Q).
      { intros HRQ. apply (HJ R HRQ). cbn [expr_names locexpr_names]. set_solver. }
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl rq_al ac_A ac_N ac_U].
      apply adequacy_Start. split.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
        * unfold ObsAt in *. simpl in *. by apply Observe_restore.
        * change (MkAlCtx (a_restore Q A) N U) with (rq_al Q (MkAlCtx A N U)). apply FreshCtx_rq; [intros ? ? [=]|done].
      + exists (rq_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rq. eapply ExpPrem_rq; [exact Hp| |apply rq_eqO].
          intros A0 HA0. rewrite a_start_restore by done. by apply opt_rel_restore.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : pos_region (loc_pos l) ∉ Q).
      { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver. }
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl rq_al ac_A ac_N ac_U].
      apply adequacy_Tags. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). split_and!; try done.
        * unfold ObsAt in *. by apply Observe_restore.
        * change (MkAlCtx (a_restore Q A) N U) with (rq_al Q (MkAlCtx A N U)). apply FreshCtx_rq; [intros ? ? [=]|done].
      + exists (rq_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rq. eapply ExpPrem_rq; [exact Hp| |apply rq_eqO].
          intros A0 HA0. rewrite a_desc_restore by done. by apply opt_rel_restore.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : pos_region (loc_pos l) ∉ Q).
      { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver. }
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl rq_al ac_A ac_N ac_U].
      apply adequacy_Field. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!; try done.
        * unfold ObsAt in *. by apply Observe_restore.
        * change (MkAlCtx (a_restore Q A) N U) with (rq_al Q (MkAlCtx A N U)). apply FreshCtx_rq; [intros ? ? [=]|done].
      + exists (rq_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rq. eapply ExpPrem_rq; [exact Hp| |apply rq_eqO].
          intros A0 HA0. rewrite a_point_restore by done. by apply opt_rel_restore.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : pos_region (loc_pos l) ∉ Q).
      { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver. }
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl rq_al ac_A ac_N ac_U].
      apply adequacy_After. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!; try done.
        * unfold ObsAt in *. by apply Observe_restore.
        * change (MkAlCtx (a_restore Q A) N U) with (rq_al Q (MkAlCtx A N U)). apply FreshCtx_rq; [intros ? ? [=]|done].
      + exists (rq_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rq. eapply ExpPrem_rq; [exact Hp| |apply rq_eqO].
          intros A0 HA0. rewrite a_desc_restore by done. by apply opt_rel_restore.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : R ∉ Q).
      { intros HRQ. apply (HJ R HRQ). cbn [expr_names]. by left. }
      unfold rq_lab. cbn [rq_rule rq_judg lrule lconcl rq_al ac_A ac_N ac_U].
      apply adequacy_LetRegion. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7). split_and!; try done.
        * change (MkAlCtx (a_restore Q A) N U) with (rq_al Q (MkAlCtx A N U)).
          apply FreshCtx_rq; [intros R0 HR0 Heq; injection Heq as ->; contradiction|done].
        * unfold a_remove in *. rewrite <-a_restore_delete by done. by apply AEnvEq_restore.
      + exists (rq_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. by right.
        * rewrite tconcl_rq. eapply ExpPrem_rq; [exact Hp| |].
          -- intros A0 HA0. rewrite a_insert_restore by done. by apply opt_rel_restore.
          -- intros O (HO1 & HO2 & HO3). unfold rq_al. simpl. split_and!; [by apply AEnvEq_restore|done|done].
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End valid_rq.

(** Removing [Q] after adding it is removing it. *)
Lemma rs_rq_tree Q t : rs_tree Q (rq_tree Q t) = rs_tree Q t.
Proof.
  induction t as [[r J] ks IH] using rtree_ind'. rewrite rq_tree_node, !rs_tree_node. f_equal.
  - unfold rs_lab, rq_lab. simpl. f_equal.
    + destruct r; simpl; try done; unfold rs_al, rq_al; simpl; by rewrite a_drop_restore.
    + destruct J as [[Θ G Ω e t Ω']|[Θ s G Ω p t Ω']| |]; simpl; try done; unfold rs_al, rq_al; simpl;
        by rewrite !a_drop_restore.
  - rewrite <-list_fmap_compose. by apply Forall_fmap_ext_1.
Qed.

Lemma label_at_rq Q t p : label_at (rq_tree Q t) p = rq_lab Q <$> label_at t p.
Proof. apply label_at_tmap. Qed.

Lemma subtree_at_rq Q t p : subtree_at (rq_tree Q t) p = rq_tree Q <$> subtree_at t p.
Proof. apply subtree_at_tmap. Qed.

Lemma case_clauses_rq Q lab : case_clauses (rq_lab Q lab) = case_clauses lab.
Proof. destruct lab as [r J]. unfold case_clauses, rq_lab. simpl. destruct r; try done; by destruct J as [[]|[]|[]|[]]. Qed.

Theorem ClauseComplete_rq Q t : ClauseComplete t → ClauseComplete (rq_tree Q t).
Proof.
  intros H p lab n Hl Hn. rewrite label_at_rq in Hl. destruct (label_at t p) as [l0|] eqn:E; [|done].
  injection Hl as <-. rewrite case_clauses_rq in Hn. by apply (H p l0).
Qed.
