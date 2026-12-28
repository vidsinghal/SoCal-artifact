(** * Pending occupancy at a function result root (lem:function-result-root-pending)

    Lean: [Results/ResultRootPending.lean], one invariant. At the position
    [p₀] of a region root, with [L] an atom the subject does not bind,
    "some location stands pending at [p₀], or some consumable location at
    [p₀] is not on [L]" ([RootWit]) is kept by every rule while [L^{p₀}] is
    not pending ([root_wit]):
    - T-DataConstructor at [p₀] makes its destination consumable, on an
      atom other than [L] since the destination was pending and [L^{p₀}] is
      not; elsewhere it removes nothing at [p₀];
    - T-App removes its output's family; a removed witness at [p₀] is the
      output itself, which it makes consumable;
    - the [letloc] rules add only, on their own atoms; T-LetLoc-Advance-Tags
      subtracts beneath its position;
    - T-LetRegion masks only its bound region, which the input's witness
      does not stand at (the region's freshness);
    - T-Let threads it through both premises, T-Case through the first
      clause.
    A T-LetLoc-After node at [R.ε] whose own input holds nothing pending
    there creates a witness, its bound location; T-LetRegion's masking
    then needs [R] not bound by the subject ([wit_of_violation]). A
    derivation ending with nothing pending at [R.ε] and only locations on
    [L] consumable there therefore has no such node ([after_root_of_out]).
    At a T-FunctionDef body child, the outputs are [∅]
    ([fun_body_pending_empty]) and [{L^R}] ([function_result_root_pending]);
    the source-facing wrapper is
    [Results.CallStage.lem_function_result_root_pending]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Traversal Decide Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain
  Results.OutputAtoms LocAction Results.LocAction Results.SubstLoc Results.PendingOut.

(** Some location stands pending at [p₀], or consumable at [p₀] on an atom
    other than [L]. *)
Definition RootWit (p0 : Pos) (L : Atom) (N U : LocSet) : Prop :=
  ∃ l, loc_pos l = p0 ∧ (l ∈ N ∨ (l ∈ U ∧ loc_atom l ≠ L)).

Lemma loc_eta l : l = MkLoc (loc_atom l) (loc_pos l).
Proof. by destruct l. Qed.

Section wit.
  Context {DD : Decls} {FD : list FunDecl} (p0 : Pos) (L : Atom) (Hp0 : pos_path p0 = []).

  (** A position strictly beneath another is not [p₀]. *)
  Lemma ext_ne ρ κ π : pos_extend ρ (κ :: π) ≠ p0.
  Proof. intros He. pose proof (f_equal pos_path He) as Hp. rewrite Hp0 in Hp. simpl in Hp. by destruct (pos_path ρ). Qed.

  Definition RW (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ _ _ Ω e _ Ω') => L ∉ ab e → MkLoc L p0 ∉ ac_N Ω → RootWit p0 L (ac_N Ω) (ac_U Ω) →
        RootWit p0 L (ac_N Ω') (ac_U Ω')
    | JPat (MkPJ _ _ _ Ω p _ Ω') => L ∉ abp p → MkLoc L p0 ∉ ac_N Ω → RootWit p0 L (ac_N Ω) (ac_U Ω) →
        RootWit p0 L (ac_N Ω') (ac_U Ω')
    | _ => True
    end.

  (** [L^{p₀}] is not re-added where the subject does not bind [L]. *)
  Lemma not_pending_out t Θ G Ω e τ Ω' : TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    L ∉ ab e → MkLoc L p0 ∉ ac_N Ω → MkLoc L p0 ∉ ac_N Ω'.
  Proof.
    intros Hv Hcc Hc HL HN Hin. destruct (census_at (FD := FD) t _ _ _ _ _ _ Hv Hcc Hc _ Hin) as [H|H]; [done|by apply HL].
  Qed.

  Lemma prem_rw Θ G PA PN PU e t Ω' c :
    ExpPrem Θ (eq G) PA PN PU e t (AlCtxEq Ω') c → RW c →
    ∃ A0 N0 U0, PA A0 ∧ PN N0 ∧ PU U0 ∧
      (L ∉ ab e → MkLoc L p0 ∉ N0 → RootWit p0 L N0 U0 → RootWit p0 L (ac_N Ω') (ac_U Ω')).
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & <- & HA & HN & HU & (_ & HO1 & HO2))%ExpPrem_inv HR. simpl in HR.
    exists A0, N0, U0. split_and!; [done..|]. intros H1 H2 H3. rewrite HO1, HO2. by apply HR.
  Qed.

  Lemma prem_rw_pat Θ s G PA PN PU p t Ω' c :
    PatPrem Θ s (eq G) PA PN PU p t (AlCtxEq Ω') c → RW c →
    ∃ A0 N0 U0, PA A0 ∧ PN N0 ∧ PU U0 ∧
      (L ∉ abp p → MkLoc L p0 ∉ N0 → RootWit p0 L N0 U0 → RootWit p0 L (ac_N Ω') (ac_U Ω')).
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & <- & HA & HN & HU & (_ & HO1 & HO2))%PatPrem_inv HR. simpl in HR.
    exists A0, N0, U0. split_and!; [done..|]. intros H1 H2 H3. rewrite HO1, HO2. by apply HR.
  Qed.

  Lemma rw_mono N U N' U' : (∀ x, x ∈ N → x ∈ N') → (∀ x, x ∈ U → x ∈ U') → RootWit p0 L N U → RootWit p0 L N' U'.
  Proof. intros HN HU (l & Hl & [H|[H Ha]]); exists l; split; [done|left; by apply HN|done|right; split; [by apply HU|done]]. Qed.

  Theorem root_wit t : TValid DD FD t → ClauseComplete t → RW (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    assert (IHk : ∀ i k, ks !! i = Some k → RW (tconcl k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|
        by eapply ClauseComplete_child]. }
    assert (Hvk : ∀ i k, ks !! i = Some k → TValid DD FD k) by (intros i k Hk; by eapply TValid_child).
    assert (Hcck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros i k Hk; by eapply ClauseComplete_child).
    unfold tconcl. simpl.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_Var in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & (_ & HN & HU)).
      intros _ _. by rewrite HN, HU.
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l']| | | | | |]; try done. destruct Hr as (_ & _ & _ & (_ & HN & HU)).
      intros _ _. by rewrite HN, HU.
    - (* T-App: a removed witness is the output, now consumable *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HtN & _ & _ & _ & _ & HN' & ->).
      intros _ HNL (l & Hl & Hw). simpl. destruct Hw as [HlN|[HlU Ha]].
      + destruct (decide (l = lty_loc t)) as [->|Hne].
        * exists (lty_loc t). split; [done|]. right. split; [set_solver|].
          intros Ha. apply HNL. rewrite <-Ha, <-Hl. by rewrite <-loc_eta.
        * exists l. split; [done|]. left. apply HN'. split; [done|]. intros (π'' & _ & He). apply Hne. rewrite He.
          assert (π'' = []) as ->.
          { pose proof (f_equal pos_path Hl) as Hp. rewrite He, Hp0 in Hp. simpl in Hp. by apply app_eq_nil in Hp as [_ ->]. }
          unfold pos_extend. rewrite app_nil_r. by destruct (lty_loc t) as [a [r p]].
      + exists l. split; [done|]. right. split; [set_solver|done].
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l0 & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hl0N & _ & _ & _ & _ & _ & _ & _ & _ & HN' & HU').
      intros _ HNL (l & Hl & Hw). simpl.
      destruct (decide (loc_pos l0 = p0)) as [Hρ|Hρ].
      + exists l0. split; [done|]. right. split; [apply HU'; by right|].
        intros Ha. apply HNL. rewrite <-Ha, <-Hρ. by rewrite <-loc_eta.
      + exists l. split; [done|]. destruct Hw as [HlN|[HlU Ha]].
        * left. apply HN'. split_and!; [done|intros ->; by apply Hρ|intros a _ ->; by apply Hρ|].
          intros (K' & j' & π' & _ & _ & ->). by apply (ext_ne (loc_pos l0) (MkKey K' j') π').
        * right. split; [|done]. apply HU'. left. split_and!; [done| |].
          -- intros jj _ _ ->. by apply (ext_ne (loc_pos l0) (MkKey K jj) []).
          -- intros a _ ->. by apply Hρ.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      intros HL HNL HW. rewrite ab_let in HL.
      destruct (prem_rw _ _ _ _ _ _ _ _ _ H0 (IHk 0 k0 eq_refl)) as (A0 & N0 & U0 & _ & <- & <- & HR0).
      destruct (prem_rw _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 eq_refl)) as (A1 & N1 & U1 & _ & <- & <- & HR1).
      apply HR1; [set_solver| |by apply HR0; [set_solver|done|done]].
      pose proof H0 as (G0 & A0' & N0' & U0' & O0 & Hc0 & <- & _ & <- & _ & (_ & HO & _))%ExpPrem_inv.
      rewrite HO. apply (not_pending_out k0 _ _ _ _ _ _ Hv0 (Hcck 0 k0 eq_refl) Hc0); [set_solver|done].
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & _ & Hp). intros HL HNL HW. rewrite abp_clause in HL.
      destruct (prem_rw _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & N0 & U0 & _ & <- & <- & HR).
      apply HR; [set_solver|done|done].
    - (* T-Case: the first clause *)
      destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & _ & Hks).
      apply ClauseComplete_node in Hcc as [Hn _]. specialize (Hn (length pats) eq_refl).
      destruct (lookup_lt_is_Some_2 pats 0) as [p0' Hpz]; [lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [lia|].
      destruct (Hks 0 p0' k1 Hpz Hk1) as (_ & H1). intros HL HNL HW.
      destruct (prem_rw_pat _ _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 Hk1)) as (A0 & N0 & U0 & _ & <- & <- & HR).
      apply HR; [intros Ha; apply HL; by eapply abp_case_sub|done|done].
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & R0 & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (_ & k & -> & _ & Hp). intros HL HNL HW. rewrite ab_letloc in HL.
      destruct (prem_rw _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & N0 & U0 & _ & HN0 & <- & HR).
      apply HR; [set_solver| |].
      + intros [Hn|(π & _ & He)]%HN0; [done|]. injection He as Ha _. apply HL. rewrite Ha. apply elem_of_list_here.
      + apply (rw_mono N U); [|done|done]. intros x Hx. apply HN0. by left.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l0 & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & _ & Hp). intros HL HNL HW. rewrite ab_letloc in HL.
      destruct (prem_rw _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & N0 & U0 & _ & HN0 & <- & HR).
      apply HR; [set_solver| |].
      + intros [[Hn|(q & _ & He)] _]%HN0; [done|]. injection He as Ha _. apply HL. rewrite Ha. apply elem_of_list_here.
      + destruct HW as (l & Hl & Hw). exists l. split; [done|]. destruct Hw as [HlN|HlU]; [left|by right].
        apply HN0. split; [by left|]. intros (κ & π' & _ & _ & ->). by apply (ext_ne (loc_pos l0) κ π').
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & _ & Hp). intros HL HNL HW. rewrite ab_letloc in HL.
      destruct (prem_rw _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & N0 & U0 & _ & <- & <- & HR).
      apply HR; [set_solver| |].
      + intros [Hn|He%elem_of_singleton]%elem_of_union; [done|]. apply HL. rewrite <-He. apply elem_of_list_here.
      + apply (rw_mono N U); [set_solver|done|done].
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & _ & Hp). intros HL HNL HW. rewrite ab_letloc in HL.
      destruct (prem_rw _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (A0 & N0 & U0 & _ & HN0 & <- & HR).
      apply HR; [set_solver| |].
      + intros [Hn|(q & _ & He)]%HN0; [done|]. injection He as Ha _. apply HL. rewrite Ha. apply elem_of_list_here.
      + apply (rw_mono N U); [|done|done]. intros x Hx. apply HN0. by left.
    - (* T-LetRegion: the witness is off the fresh region *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & Hp). destruct Hr as (_ & Hfr & _ & _ & _ & _ & HU').
      intros HL HNL HW. rewrite ab_letregion in HL.
      apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & _ & <- & <- & (_ & HO1 & HO2)).
      pose proof (IHk 0 k eq_refl) as HR. rewrite Hc in HR. simpl in HR, HO1, HO2 |- *. subst N'.
      destruct (HR HL HNL HW) as (l & Hl & Hw).
      assert (Hp0R : pos_region p0 ≠ R0).
      { destruct HW as (l1 & Hl1 & Hw1). destruct Hfr as (_ & _ & _ & _ & HfN & HfU). intros He.
        destruct Hw1 as [H|[H _]]; [apply HfN|apply HfU]; apply elem_of_locset_names; exists l1; split; try done;
          unfold loc_names, pos_names; rewrite Hl1, He; set_solver. }
      exists l. split; [done|]. destruct Hw as [H|[H Ha]]; [by left|right]. split; [|done].
      rewrite HU'. apply elem_of_filter. split; [by rewrite Hl|by rewrite <-HO2].
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End wit.

(** ** A violating T-LetLoc-After node leaves a witness at the output *)

(** An actual T-LetLoc-After occurrence at [R.ε] whose own input pending
    set holds nothing at [R.ε]. *)
Definition AfterViol (R : Region) (lab : TLabel) : Prop :=
  lrule lab = RAfter ∧ ∃ Θ G A N U l t' e0 τ Ω',
    lconcl lab = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetLoc l (LAfter t') e0) τ Ω') ∧
    loc_pos l = MkPos R [] ∧ ¬ ∃ Lx, MkLoc Lx (MkPos R []) ∈ N.

Section viol.
  Context {DD : Decls} {FD : list FunDecl} (R : Region) (L : Atom).
  Notation p0 := (MkPos R []).

  Definition OUT (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ _ _ _ e _ Ω') => L ∉ ab e → NRegion R ∉ expr_binders e →
        MkLoc L p0 ∉ ac_N Ω' ∧ RootWit p0 L (ac_N Ω') (ac_U Ω')
    | JPat (MkPJ _ _ _ _ p _ Ω') => L ∉ abp p → NRegion R ∉ pat_binders_names p →
        MkLoc L p0 ∉ ac_N Ω' ∧ RootWit p0 L (ac_N Ω') (ac_U Ω')
    | _ => True
    end.

  (** A value premise is a leaf of T-Var or T-Concrete-Loc. *)
  Lemma val_leaf k Θ G Ω v τ Ω' : TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal v) τ Ω') →
    ∀ p lab, label_at k p = Some lab → AfterViol R lab → False.
  Proof.
    destruct k as [lab0 ks]. intros Hv Hc p lab Hl [Hr _]. unfold tconcl in Hc. simpl in Hc.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|Hs]].
    - apply adequacy_Var in Hv as [_ ->]. destruct p as [|i p]; unfold label_at in Hl; simpl in Hl.
      + injection Hl as <-. done.
      + by destruct i.
    - apply adequacy_ConcLoc in Hv as [_ ->]. destruct p as [|i p]; unfold label_at in Hl; simpl in Hl.
      + injection Hl as <-. done.
      + by destruct i.
    - exfalso. repeat destruct Hs as [Hs|Hs]; repeat match goal with H : ∃ _, _ |- _ => destruct H as [? H] end;
        subst; simpl in Hc; congruence.
  Qed.

  Lemma label_at_cons (lab : TLabel) ks i p lab' : label_at (RNode lab ks) (i :: p) = Some lab' →
    ∃ k, ks !! i = Some k ∧ label_at k p = Some lab'.
  Proof. unfold label_at. simpl. destruct (ks !! i) as [k|]; simpl; [|done]. intros H. by exists k. Qed.

  Lemma prem_out_rw Θ G PA PN PU e t Ω' c :
    ExpPrem Θ (eq G) PA PN PU e t (AlCtxEq Ω') c → OUT c → L ∉ ab e → NRegion R ∉ expr_binders e →
    MkLoc L p0 ∉ ac_N Ω' ∧ RootWit p0 L (ac_N Ω') (ac_U Ω').
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & <- & _ & _ & _ & (_ & HO1 & HO2))%ExpPrem_inv HO HL HR. simpl in HO.
    rewrite HO1, HO2. by apply HO.
  Qed.

  Lemma prem_out_rw_pat Θ s G PA PN PU p t Ω' c :
    PatPrem Θ s (eq G) PA PN PU p t (AlCtxEq Ω') c → OUT c → L ∉ abp p → NRegion R ∉ pat_binders_names p →
    MkLoc L p0 ∉ ac_N Ω' ∧ RootWit p0 L (ac_N Ω') (ac_U Ω').
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & <- & _ & _ & _ & (_ & HO1 & HO2))%PatPrem_inv HO HL HR. simpl in HO.
    rewrite HO1, HO2. by apply HO.
  Qed.

  Theorem wit_of_violation t : TValid DD FD t → ClauseComplete t →
    ∀ p lab, label_at t p = Some lab → AfterViol R lab → OUT (tconcl t).
  Proof.
    induction t as [lab0 ks IH] using rtree_ind'. intros Hv Hcc p lab Hl Hviol.
    assert (Hvk : ∀ i k, ks !! i = Some k → TValid DD FD k) by (intros i k Hk; by eapply TValid_child).
    assert (Hcck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros i k Hk; by eapply ClauseComplete_child).
    destruct p as [|i p].
    - (* the violating node is the root *)
      unfold label_at in Hl. simpl in Hl. injection Hl as <-.
      destruct Hviol as (Hr & Θ & G & A & N & U & l & t' & e0 & τ & Ω' & Hc & Hpos & Hnone).
      destruct lab0 as [r J]. simpl in Hr, Hc. subst r J. destruct G as [Γ Σ C]. unfold tconcl. cbn [rlabel lconcl OUT].
      apply adequacy_After in Hv as (Hrule & k & -> & Hvk' & Hp).
      destruct Hrule as (_ & _ & _ & HTy & _ & _ & _ & _ & _ & _ & _).
      intros HL HRb. rewrite ab_letloc in HL.
      destruct (letloc_cont _ _ _ _ _ _ _ _ _ Hp) as (A0 & N0 & O0 & Hc0 & _ & HN0 & HO).
      assert (Hl0 : l ∈ N0).
      { apply HN0. right. exists []. destruct HTy as (τR & HΘ & Ht). split.
        - exists τR. split; [done|]. exists τR, []. split_and!; [|constructor|]; rewrite Hpos; simpl; [constructor|done].
        - destruct l as [a ρ]. simpl in *. by subst ρ. }
      assert (HNL0 : MkLoc L p0 ∉ N0).
      { intros [Hn|(q & _ & He)]%HN0; [apply Hnone; by exists L|]. injection He as Ha _. apply HL. rewrite Ha.
        apply elem_of_list_here. }
      assert (HLe : L ∉ ab e0) by (intros Ha; apply HL; by right).
      pose proof (root_wit (DD := DD) (FD := FD) p0 L eq_refl k Hvk' (Hcck 0 k eq_refl)) as HR. rewrite Hc0 in HR.
      simpl in HR. destruct HO as (_ & HO1 & HO2). rewrite HO1, HO2. split.
      + exact (not_pending_out p0 L k _ _ _ _ _ _ Hvk' (Hcck 0 k eq_refl) Hc0 HLe HNL0).
      + apply HR; [done|done|]. exists l. split; [done|by left].
    - (* inside a child *)
      apply label_at_cons in Hl as (k & Hk & Hl).
      assert (IHk : OUT (tconcl k)).
      { rewrite Forall_forall in IH. apply (IH k ltac:(by eapply elem_of_list_lookup_2) (Hvk i k Hk) (Hcck i k Hk) p lab Hl Hviol). }
      unfold tconcl. cbn [rlabel lconcl].
      destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
      + apply adequacy_Var in Hv as [_ ->]. by destruct i.
      + apply adequacy_ConcLoc in Hv as [_ ->]. by destruct i.
      + destruct Hs as (ts & xs & ef & Θ & G & Ω & fn & locs & args & t & Ω' & ->).
        apply adequacy_App in Hv as (Hr & Hlen & Hks). exfalso.
        destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hks i v k Hv0 Hk) as (Hvk0 & a & l' & _ & _ & Hp).
        apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & _).
        exact (val_leaf k _ _ _ _ _ _ Hvk0 Hc p lab Hl Hviol).
      + destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l0 & args & t & Ω' & ->).
        apply adequacy_Data in Hv as (Hr & Hlen & Hks). exfalso.
        destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hks i v k Hv0 Hk) as (Hvk0 & H1 & H2).
        destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
        * destruct (H1 Hi) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & _).
          exact (val_leaf k _ _ _ _ _ _ Hvk0 Hc p lab Hl Hviol).
        * destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & _).
          exact (val_leaf k _ _ _ _ _ _ Hvk0 Hc p lab Hl Hviol).
      + (* T-Let *)
        destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
        apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
        intros HL HRb. rewrite ab_let in HL.
        assert (HRb1 : NRegion R ∉ expr_binders e1) by (intros Hn; apply HRb; simpl; set_solver).
        assert (HRb2 : NRegion R ∉ expr_binders e2) by (intros Hn; apply HRb; simpl; set_solver).
        destruct i as [|[|i]]; simpl in Hk; [injection Hk as ->|injection Hk as ->|done].
        * destruct (prem_out_rw _ _ _ _ _ _ _ _ _ H0 IHk ltac:(set_solver) HRb1) as [HNm HWm].
          pose proof H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _ & <- & <- & (_ & HO1 & HO2))%ExpPrem_inv.
          pose proof (root_wit (DD := DD) (FD := FD) p0 L eq_refl k1 Hv1 (Hcck 1 k1 eq_refl)) as HR. rewrite Hc1 in HR.
          simpl in HR. rewrite HO1, HO2. split.
          -- exact (not_pending_out p0 L k1 _ _ _ _ _ _ Hv1 (Hcck 1 k1 eq_refl) Hc1 ltac:(set_solver) HNm).
          -- apply HR; [set_solver|done|done].
        * exact (prem_out_rw _ _ _ _ _ _ _ _ _ H1 IHk ltac:(set_solver) HRb2).
      + (* T-Pattern *)
        destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
        apply adequacy_Pattern in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [injection Hk as ->|done].
        intros HL HRb. rewrite abp_clause in HL.
        apply (prem_out_rw _ _ _ _ _ _ _ _ _ Hp IHk); [set_solver|]. intros Hn. apply HRb. simpl. set_solver.
      + (* T-Case *)
        destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
        apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks).
        intros HL HRb. destruct i as [|j].
        * rewrite Hk0 in Hk. injection Hk as ->. apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc & _).
          exfalso. exact (val_leaf k _ _ _ _ _ _ Hv0 Hc p lab Hl Hviol).
        * destruct (lookup_lt_is_Some_2 pats j) as [pj Hpj]; [apply lookup_lt_Some in Hk; lia|].
          destruct (Hks j pj k Hpj Hk) as (_ & H1).
          apply (prem_out_rw_pat _ _ _ _ _ _ _ _ _ _ H1 IHk); [intros Ha; apply HL; by eapply abp_case_sub|].
          intros Hn. apply HRb. cbn [expr_binders]. apply elem_of_list_join. exists (pat_binders_names pj).
          split; [done|]. apply elem_of_list_In, in_map_iff. exists pj. split; [done|]. apply elem_of_list_In.
          by eapply elem_of_list_lookup_2.
      + destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & R0 & τ & e & t & Ω' & ->).
        apply adequacy_Start in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [injection Hk as ->|done].
        intros HL HRb. rewrite ab_letloc in HL.
        apply (prem_out_rw _ _ _ _ _ _ _ _ _ Hp IHk); [set_solver|]. intros Hn. apply HRb. simpl. set_solver.
      + destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l0 & l' & K & e & t & Ω' & ->).
        apply adequacy_Tags in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [injection Hk as ->|done].
        intros HL HRb. rewrite ab_letloc in HL.
        apply (prem_out_rw _ _ _ _ _ _ _ _ _ Hp IHk); [set_solver|]. intros Hn. apply HRb. simpl. set_solver.
      + destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & l' & K & jj & t0 & e & t & Ω' & ->).
        apply adequacy_Field in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [injection Hk as ->|done].
        intros HL HRb. rewrite ab_letloc in HL.
        apply (prem_out_rw _ _ _ _ _ _ _ _ _ Hp IHk); [set_solver|]. intros Hn. apply HRb. simpl. set_solver.
      + destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & t' & e & t & Ω' & ->).
        apply adequacy_After in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [injection Hk as ->|done].
        intros HL HRb. rewrite ab_letloc in HL.
        apply (prem_out_rw _ _ _ _ _ _ _ _ _ Hp IHk); [set_solver|]. intros Hn. apply HRb. simpl. set_solver.
      + (* T-LetRegion: [R] is not the bound region, so the witness is not masked *)
        destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
        apply adequacy_LetRegion in Hv as (Hr & k' & -> & _ & Hp). destruct Hr as (_ & _ & _ & _ & _ & _ & HU').
        destruct i as [|i]; simpl in Hk; [injection Hk as ->|done].
        intros HL HRb. rewrite ab_letregion in HL.
        assert (HR0 : R ≠ R0) by (intros ->; apply HRb; simpl; set_solver).
        apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & _ & _ & _ & (_ & HO1 & HO2)).
        rewrite Hc in IHk. simpl in IHk, HO1, HO2 |- *.
        destruct (IHk HL ltac:(intros Hn; apply HRb; simpl; set_solver)) as [HN (l & Hl' & Hw)].
        rewrite HO1 in HN. split; [done|]. exists l. split; [done|].
        destruct Hw as [H|[H Ha]]; [left; by rewrite <-HO1|right]. split; [|done].
        rewrite HU'. apply elem_of_filter. split; [by rewrite Hl'|by rewrite <-HO2].
      + destruct Hs as (Nb & Θ & fd & ->). done.
      + destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End viol.

(** ** Every T-LetLoc-After node at [R.ε] has something pending there *)

Lemma exists_at_root (N : LocSet) R : Decision (∃ Lx, MkLoc Lx (MkPos R []) ∈ N).
Proof.
  destruct (decide (set_Exists (λ x, loc_pos x = MkPos R []) N)) as [H|Hn].
  - left. destruct H as (x & Hx & Hp). exists (loc_atom x). rewrite <-Hp. by rewrite <-loc_eta.
  - right. intros (Lx & HLx). apply Hn. by exists (MkLoc Lx (MkPos R [])).
Qed.

(** A clause-complete derivation not binding [L] nor [R], ending with
    nothing pending at [R.ε] and only locations on [L] consumable there:
    every T-LetLoc-After node of it at [R.ε] has a location at [R.ε] in its
    own input pending set (Lean [HasType.afterRoot_of_out]). *)
Theorem after_root_of_out DD FD t Θ G Ω e τ Ω' R L :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  L ∉ ab e → NRegion R ∉ expr_binders e →
  (∀ l, l ∈ ac_N Ω' → loc_pos l ≠ MkPos R []) → (∀ l, l ∈ ac_U Ω' → loc_pos l = MkPos R [] → loc_atom l = L) →
  AllNodes (AfterOK R) t.
Proof.
  intros Hv Hcc Hc HL HRb HN HU p lab Hl Θ1 G1 A1 N1 U1 l1 t1 e1 τ1 Ω1 Hr Hc1 Hpos.
  destruct (exists_at_root N1 R) as [H|Hnone]; [done|exfalso].
  pose proof (wit_of_violation (DD := DD) (FD := FD) R L t Hv Hcc p lab Hl
    (conj Hr (ex_intro _ Θ1 (ex_intro _ G1 (ex_intro _ A1 (ex_intro _ N1 (ex_intro _ U1 (ex_intro _ l1 (ex_intro _ t1
      (ex_intro _ e1 (ex_intro _ τ1 (ex_intro _ Ω1 (conj Hc1 (conj Hpos Hnone)))))))))))))) as HO.
  rewrite Hc in HO. destruct (HO HL HRb) as [_ (l & Hlp & [Hn|[Hu Ha]])].
  - by apply (HN l Hn).
  - by apply Ha, HU.
Qed.

(** ** lem:function-result-root-pending *)

(** At a valid, clause-complete T-FunctionDef node whose body binds
    neither the result atom nor the result region and has distinct atom
    binders: every T-LetLoc-After node of the node's body child at the
    result root [R.ε] has a location at [R.ε] in its own input pending set. *)
Theorem function_result_root_pending DD FD Θ fd Nb ks :
  TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  NoDup (ab (fd_body fd)) →
  loc_atom (lty_loc (sch_res (fd_scheme fd))) ∉ ab (fd_body fd) →
  NRegion (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) ∉ expr_binders (fd_body fd) →
  ∃ k, ks = [k] ∧ AllNodes (AfterOK (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))) k.
Proof.
  intros Hv Hcc Hnd HL HRb.
  destruct (fun_body_pending_empty Θ fd Nb ks Hv Hcc Hnd) as (_ & k & -> & Hvk & Hcck & A0 & N0 & Oc & Hc & _ & _ & _ & _ & HNo & HUo).
  exists k. split; [done|]. apply (after_root_of_out DD FD k _ _ _ _ _ _ _ _ Hvk Hcck Hc HL HRb).
  - intros l Hl. rewrite HNo in Hl. by apply elem_of_empty in Hl.
  - intros l Hl _. rewrite HUo in Hl. by apply elem_of_singleton in Hl as ->.
Qed.
