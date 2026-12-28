(** * Regions a subject starts are its own [letregion]s

    Lean: [HasType.unstarted_out], [HasType.bare_bound],
    [HasType.bare_sub_bound] (Results/BodyCensus.lean).
    - [unstarted_out]: an unstarted key of an output allocation
      environment is unstarted in the input. No rule makes a key unstarted
      except T-LetRegion, whose own key its conclusion removes.
    - [start_bound]: a region a [start] form of the subject names
      ([start_regions]) is unstarted in the input or bound by
      a [letregion] of the subject: T-LetLoc-Start reads [φ] at its
      region's root, which only an unstarted key answers.
    - [start_sub_bound]: with no unstarted input key, every started region
      is bound by the subject. A function body's input allocation
      environment [{R ↦ started(F_L)}] has none ([started_only_no_unstarted]).
    Nothing asks the body to bind no region. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain
  LocAction Results.LocAction Results.PendingOut.

Lemma unst_eq (A B : AEnv) R : AEnvEq A B → A !! R = Some Unstarted → B !! R = Some Unstarted.
Proof. intros H HA. specialize (H R). rewrite HA in H. destruct (B !! R) as [[]|]; simpl in H; done. Qed.

Lemma unst_insert_started (A : AEnv) R R' s : (<[R := Started s]> A) !! R' = Some Unstarted → R' ≠ R ∧ A !! R' = Some Unstarted.
Proof. intros H. apply lookup_insert_Some in H as [[_ [=]]|[Hne H]]. by split. Qed.

Lemma unst_start DD Θ A R L A1 R' : opt_rel AEnvEq (a_start DD Θ A R L) (Some A1) → A1 !! R' = Some Unstarted →
  R' ≠ R ∧ A !! R' = Some Unstarted.
Proof.
  intros Hs H. destruct (a_start DD Θ A R L) as [A0|] eqn:E; [|done]. simpl in Hs.
  apply a_start_Some in E as (τR & _ & ->). apply (unst_eq _ _ _ (symmetry Hs)) in H. by apply unst_insert_started in H.
Qed.

Lemma unst_desc DD Θ A R π L A1 R' : opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → A1 !! R' = Some Unstarted →
  R' ≠ R ∧ A !! R' = Some Unstarted.
Proof.
  intros Hs H. destruct (a_desc DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl in Hs.
  apply a_desc_Some in E as (τR & h0 & _ & _ & _ & ->). apply (unst_eq _ _ _ (symmetry Hs)) in H.
  by apply unst_insert_started in H.
Qed.

Lemma unst_point DD Θ A R π L A1 R' : opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → A1 !! R' = Some Unstarted →
  R' ≠ R ∧ A !! R' = Some Unstarted.
Proof.
  intros Hs H. destruct (a_point DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl in Hs.
  apply a_point_Some in E as (τR & h0 & _ & _ & _ & ->). apply (unst_eq _ _ _ (symmetry Hs)) in H.
  by apply unst_insert_started in H.
Qed.

Lemma unst_insert (A : AEnv) R A1 R' : opt_rel AEnvEq (a_insert A R) (Some A1) → A1 !! R' = Some Unstarted →
  R' = R ∨ A !! R' = Some Unstarted.
Proof.
  intros Hs H. destruct (a_insert A R) as [A0|] eqn:E; [|done]. simpl in Hs.
  apply a_insert_Some in E as [_ ->]. apply (unst_eq _ _ _ (symmetry Hs)) in H.
  apply lookup_insert_Some in H as [[-> _]|[_ H]]; [by left|by right].
Qed.

(** ** Unstarted keys of the outputs *)

Definition US (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ _ Ω _ _ Ω') | JPat (MkPJ _ _ _ Ω _ _ Ω') =>
      ∀ R, ac_A Ω' !! R = Some Unstarted → ac_A Ω !! R = Some Unstarted
  | _ => True
  end.

Section us.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma prem_us Θ G PA PN PU e t PO c :
    ExpPrem Θ G PA PN PU e t PO c → US c →
    ∃ A0 O0, PA A0 ∧ PO O0 ∧ ∀ R, ac_A O0 !! R = Some Unstarted → A0 !! R = Some Unstarted.
  Proof. intros (G0 & A0 & N0 & U0 & O0 & -> & _ & HA & _ & _ & HO)%ExpPrem_inv H. by exists A0, O0. Qed.

  Lemma prem_us_pat Θ s G PA PN PU p t PO c :
    PatPrem Θ s G PA PN PU p t PO c → US c →
    ∃ A0 O0, PA A0 ∧ PO O0 ∧ ∀ R, ac_A O0 !! R = Some Unstarted → A0 !! R = Some Unstarted.
  Proof. intros (G0 & A0 & N0 & U0 & O0 & -> & _ & HA & _ & _ & HO)%PatPrem_inv H. by exists A0, O0. Qed.

  Theorem unstarted_out t : TValid DD FD t → ClauseComplete t → US (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    assert (IHk : ∀ i k, ks !! i = Some k → US (tconcl k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|
        by eapply ClauseComplete_child]. }
    unfold tconcl. simpl.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_Var in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & (HA & _)). intros R. by apply unst_eq.
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l']| | | | | |]; try done. destruct Hr as (_ & _ & _ & (HA & _)). intros R. by apply unst_eq.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _). intros R. by apply unst_eq.
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l0 & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hd & _).
      intros R H. by destruct (unst_desc _ _ _ _ _ _ _ _ Hd H).
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
      destruct (prem_us _ _ _ _ _ _ _ _ _ H0 (IHk 0 k0 eq_refl)) as (A0 & O0 & HA0 & (HOm & _) & HU0).
      destruct (prem_us _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 eq_refl)) as (A1 & O1 & HA1 & (HO1 & _) & HU1).
      intros R H. apply (unst_eq _ _ _ (symmetry HA0)), HU0, (unst_eq _ _ _ HOm), (unst_eq _ _ _ (symmetry HA1)), HU1.
      by apply (unst_eq _ _ _ HO1).
    - destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_us _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & O0 & HA0 & (HO & _) & HU0).
      intros R H. apply (unst_eq _ _ _ (symmetry HA0)), HU0. by apply (unst_eq _ _ _ HO).
    - destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & _ & Hks).
      apply ClauseComplete_node in Hcc as [Hn _]. specialize (Hn (length pats) eq_refl).
      destruct (lookup_lt_is_Some_2 pats 0) as [p0 Hp0]; [lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [lia|].
      destruct (Hks 0 p0 k1 Hp0 Hk1) as (_ & H1).
      destruct (prem_us_pat _ _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 Hk1)) as (A0 & O0 & HA0 & (HO & _) & HU0).
      intros R H. apply (unst_eq _ _ _ (symmetry HA0)), HU0. by apply (unst_eq _ _ _ HO).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & R0 & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_us _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & O0 & HA0 & (HO & _) & HU0).
      intros R H. apply (unst_eq _ _ _ HO), HU0 in H. by destruct (unst_start _ _ _ _ _ _ _ HA0 H).
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l0 & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_us _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & O0 & HA0 & (HO & _) & HU0).
      intros R H. apply (unst_eq _ _ _ HO), HU0 in H. by destruct (unst_desc _ _ _ _ _ _ _ _ HA0 H).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_us _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & O0 & HA0 & (HO & _) & HU0).
      intros R H. apply (unst_eq _ _ _ HO), HU0 in H. by destruct (unst_point _ _ _ _ _ _ _ _ HA0 H).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_us _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & O0 & HA0 & (HO & _) & HU0).
      intros R H. apply (unst_eq _ _ _ HO), HU0 in H. by destruct (unst_desc _ _ _ _ _ _ _ _ HA0 H).
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & Hp). destruct Hr as (_ & _ & _ & _ & _ & HA' & _).
      destruct (prem_us _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & O0 & HA0 & (HO & _ & _) & HU0).
      intros R H. simpl in H |- *. apply (unst_eq _ _ _ HA') in H. unfold a_remove in H.
      apply lookup_delete_Some in H as [Hne H]. apply (unst_eq _ _ _ (symmetry HO)), HU0 in H.
      by destruct (unst_insert _ _ _ _ HA0 H).
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End us.

(** ** Started regions *)

Definition SB (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ _ Ω e _ _) => ∀ R, R ∈ start_regions e → ac_A Ω !! R = Some Unstarted ∨ NRegion R ∈ expr_binders e
  | JPat (MkPJ _ _ _ Ω p _ _) =>
      ∀ R, R ∈ start_regions_pat p → ac_A Ω !! R = Some Unstarted ∨ NRegion R ∈ pat_binders_names p
  | _ => True
  end.

Section sb.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma prem_sb Θ G PA PN PU e t PO c :
    ExpPrem Θ G PA PN PU e t PO c → SB c →
    ∃ A0, PA A0 ∧ ∀ R, R ∈ start_regions e → A0 !! R = Some Unstarted ∨ NRegion R ∈ expr_binders e.
  Proof. intros (G0 & A0 & N0 & U0 & O0 & -> & _ & HA & _ & _ & _)%ExpPrem_inv H. by exists A0. Qed.

  Lemma prem_sb_pat Θ s G PA PN PU p t PO c :
    PatPrem Θ s G PA PN PU p t PO c → SB c →
    ∃ A0, PA A0 ∧ ∀ R, R ∈ start_regions_pat p → A0 !! R = Some Unstarted ∨ NRegion R ∈ pat_binders_names p.
  Proof. intros (G0 & A0 & N0 & U0 & O0 & -> & _ & HA & _ & _ & _)%PatPrem_inv H. by exists A0. Qed.

  Lemma us_exp t Θ G Ω e τ Ω' : TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    ∀ R, ac_A Ω' !! R = Some Unstarted → ac_A Ω !! R = Some Unstarted.
  Proof. intros Hv Hcc Hc. pose proof (unstarted_out (FD := FD) t Hv Hcc) as H. rewrite Hc in H. exact H. Qed.

  Theorem start_bound t : TValid DD FD t → ClauseComplete t → SB (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    assert (IHk : ∀ i k, ks !! i = Some k → SB (tconcl k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|
        by eapply ClauseComplete_child]. }
    assert (Hcck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros i k Hk; by eapply ClauseComplete_child).
    unfold tconcl. simpl.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_Var in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l]| | | | | |]; try done. intros R HR. simpl in HR. set_solver.
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l']| | | | | |]; try done. intros R HR. simpl in HR. set_solver.
    - destruct Hs as (ts & xs & ef & Θ & G & Ω & fn & locs & args & t & Ω' & ->). intros R HR. simpl in HR. set_solver.
    - destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l0 & args & t & Ω' & ->). intros R HR. simpl in HR. set_solver.
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & _ & H0 & H1).
      destruct (prem_sb _ _ _ _ _ _ _ _ _ H0 (IHk 0 k0 eq_refl)) as (A0 & HA0 & HS0).
      destruct (prem_sb _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 eq_refl)) as (A1 & HA1 & HS1).
      intros R HR. cbn [start_regions] in HR. apply elem_of_app in HR as [HR|HR].
      + destruct (HS0 R HR) as [H|H]; [left; by apply (unst_eq _ _ _ (symmetry HA0))|right; simpl; set_solver].
      + destruct (HS1 R HR) as [H|H]; [left|right; simpl; set_solver].
        pose proof H0 as (G0 & A0' & N0 & U0 & O0 & Hc0 & <- & HA0' & _ & _ & (HOm & _))%ExpPrem_inv.
        apply (unst_eq _ _ _ (symmetry HA0')). apply (us_exp k0 _ _ _ _ _ _ Hv0 (Hcck 0 k0 eq_refl) Hc0).
        apply (unst_eq _ _ _ HOm). by apply (unst_eq _ _ _ (symmetry HA1)).
    - destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_sb _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & HA0 & HS).
      intros R HR. cbn [start_regions_pat] in HR. destruct (HS R HR) as [H|H];
        [left; by apply (unst_eq _ _ _ (symmetry HA0))|right; simpl; set_solver].
    - destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & _ & Hks).
      intros R HR. cbn [start_regions] in HR.
      apply elem_of_list_join in HR as (sr & HR & Hin). apply elem_of_list_In, in_map_iff in Hin as (p & <- & Hp).
      apply elem_of_list_In, elem_of_list_lookup_1 in Hp as (j & Hp).
      destruct (lookup_lt_is_Some_2 ks (S j)) as [k Hk]; [apply lookup_lt_Some in Hp; lia|].
      destruct (Hks j p k Hp Hk) as (_ & H1).
      destruct (prem_sb_pat _ _ _ _ _ _ _ _ _ _ H1 (IHk (S j) k Hk)) as (A0 & HA0 & HS).
      destruct (HS R HR) as [H|H]; [left; by apply (unst_eq _ _ _ (symmetry HA0))|right].
      cbn [expr_binders]. apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
      apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & R0 & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & _ & Hp). destruct Hr as (_ & Hobs & _).
      destruct (prem_sb _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & HA0 & HS).
      intros R HR. cbn [start_regions] in HR. apply elem_of_app in HR as [HR|HR].
      + apply elem_of_list_singleton in HR as ->. left.
        destruct Hobs as (τR & _ & _ & [[H _]|(f & L & _ & _ & [=])]). done.
      + destruct (HS R HR) as [H|H]; [left|right; simpl; set_solver]. by destruct (unst_start _ _ _ _ _ _ _ HA0 H).
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l0 & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_sb _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & HA0 & HS).
      intros R HR. cbn [start_regions] in HR. simpl in HR.
      destruct (HS R HR) as [H|H]; [left|right; simpl; set_solver]. by destruct (unst_desc _ _ _ _ _ _ _ _ HA0 H).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_sb _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & HA0 & HS).
      intros R HR. cbn [start_regions] in HR. simpl in HR.
      destruct (HS R HR) as [H|H]; [left|right; simpl; set_solver]. by destruct (unst_point _ _ _ _ _ _ _ _ HA0 H).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_sb _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & HA0 & HS).
      intros R HR. cbn [start_regions] in HR. simpl in HR.
      destruct (HS R HR) as [H|H]; [left|right; simpl; set_solver]. by destruct (unst_desc _ _ _ _ _ _ _ _ HA0 H).
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_sb _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & HA0 & HS).
      intros R HR. cbn [start_regions] in HR. destruct (HS R HR) as [H|H]; [|right; simpl; set_solver].
      destruct (unst_insert _ _ _ _ HA0 H) as [->|H']; [right; simpl; set_solver|by left].
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End sb.

(** With no unstarted input key, every region the subject starts is one it
    binds (Lean [HasType.bare_sub_bound]). *)
Corollary start_sub_bound DD FD t Θ G Ω e τ Ω' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  (∀ R, ac_A Ω !! R ≠ Some Unstarted) → ∀ R, R ∈ start_regions e → NRegion R ∈ expr_binders e.
Proof.
  intros Hv Hcc Hc HA R HR. pose proof (start_bound (FD := FD) t Hv Hcc) as H. rewrite Hc in H.
  destruct (H R HR) as [H'|H']; [by destruct (HA R)|done].
Qed.

Lemma started_only_no_unstarted DD Θ R L A : StartedOnly DD Θ R L A → ∀ R', A !! R' ≠ Some Unstarted.
Proof.
  intros (τR & _ & HA) R' H. specialize (HA R'). rewrite H in HA.
  destruct (decide (R' = R)) as [->|Hne]; [rewrite lookup_singleton in HA; done|by rewrite lookup_singleton_ne in HA].
Qed.
