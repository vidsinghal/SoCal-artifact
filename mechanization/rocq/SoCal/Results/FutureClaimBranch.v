(** * Factored-field consumption of an after-bound location
    (lem:future-claim-branch, lem:future-claim)

    The Rocq counterpart of Lean's [DNode.after_facts], [FlowEdge.from_after],
    [after_entry_all], [stepB], [stepCD], [free_pending_root],
    [lem_future_claim_branch] and [lem_future_claim]
    ([Results/FutureClaimBranch.lean]), on the boundary sets of
    [Results.ClaimFlow] ([BN], [BU]), the removal forms of
    [Results.NurseryExit] and the confinement of [Results.AfterConfined].
    [Findings/FutureClaimBranch.lean] refutes the earlier statement, with
    [R_f] an arbitrary node; here [R_f] is on the T-Let first-premise
    descent ([LetPath]).

    Contract (lem:future-claim-branch): [⊢data]; [S] a write log at
    [AllocPos(M)]; [t] a valid, clause-complete derivation of an expression
    judgment, its input [A] and [M] of their sorts at its [Θ], store
    well-formedness of its own input components with [M] and [S], its term
    under global binder uniqueness and scope discipline, its output [U]
    wholly at [ε], [A] holding a location at [R.ε]; [R_f] a
    T-LetLoc-After node at an address [a] with [LetPath t a], binding
    [L_f^{R.π}], [π = π₀.(K,j)]; [β] a branch holding [In(R_f)]. Then
    [FactoredFieldConsumer]: a T-DataConstructor of [t] at an actual
    address [c] with [In(c) ∈ β], its destination [L_x^{R.π₀}], consuming
    [L_x^{R.π}] at lem:claim-site's factored-field site as its [j]-th
    field; both locations in [t]'s input [N]; and
    [A(R.π₀) = E] with [L_x^{R.π₀} = ChainRoot(C, E)].

    - [fcb_after_facts]: [R_f]'s own premises. [after_in_branch]
      (step A): the one edge out of [In(R_f)] enters [In(J_c)], so [β]
      holds it.
    - [stepB] (step B): the first removal of [L_f^{R.π}] on [β] after
      [In(J_c)] ([nursery_exit_branch_upto]) introduces it, at a
      T-DataConstructor or a T-App. A field link would key [C] by [L_f^{R.π}]
      with an [advanceField] ([after_entry_only]); a T-DataConstructor's
      [N_r] removal or a T-App's output above [R.π], and a
      T-LetLoc-Advance-Tags whose chain root is its own argument, would put a
      location on [L_f] pending above [R.π] after [In(J_c)]
      ([after_confined_flow]); otherwise that chain root is an
      [advanceField] entry's argument, not a root entry's (lem:pinned
      through [letloc_not_rootC]), so a T-LetLoc-Advance-Field inside
      [J_c] ([scope_own]) has it pending ([after_confined_sub]).
    - [stepCD] (steps C and D): by induction on [Acc (tc (CLink t))]
      (lem:stranded-chain's well-founded links, [link_wf]), the least
      consumer on [β] (cor:claim-removal-first) has lem:claim-site's two
      sites: the factored-field site ends the construction (not at [L_f]
      itself: its destination would be pending above [R.π]); at the
      self-recursive chain site the destination links to the member
      ([data_chain]), is consumed in turn, and its atom is free: from a
      free member by [link_free], from [L_f] because the member's entry is
      [R_f]'s [after], naming [R_f]'s argument, a member of [t]'s input [U]
      ([LetPath], [rootU_free]).
    - Steps E and F: both locations, on a free atom, stand in [t]'s input
      [N] ([free_pending_root]); swf:straddler names the chain root.
    - [lem_future_claim]: a branch through [In(R_f)]
      (lem:uenv-flow-facts (5), [comparable_iff_branch]).
    - [lem_future_claim_rooted]: the After-preservation reading at a
      general rooted D_step ([PresHyps]): lem:future-claim at D_root, at
      the descent's address, [R_f] being [D₀]; store well-formedness is
      read at the root only (carried there by [rooted_node]).

    Each consumer is read at its own [Θ] (lem:claim-site); [R_f]'s at its
    own, which [LetPath] makes the root's. Of store well-formedness,
    swf:constraints ([CReal], for [link_wf]) and swf:straddler are read.

    Deviations from the TeX proof: step D's rank is lem:stranded-chain's
    [CLink] order (the same lexicographic measure, read as [Acc]); step E
    reads lem:root-atom-unbound's item 2 for the free atom [L_x] (as Lean)
    where the TeX applies lem:straddle-back with a vacuous hypothesis; step
    F reads [A(R)] as a started family from the location at [R.ε] and the
    sort of [A], where the TeX cites awf:unstarted's contrapositive; the
    write log's domain is not read. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission Results.Admission Alloc
  Results.Alloc StoreWF Results.AllocDomain Results.OutputAtoms Results.Descent Results.Inversion Results.Rooted
  Results.PreservationLV Flow Results.Flow Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow
  Results.CallDisjoint Results.BinderScope Results.RootAtom Results.StraddleBack Results.StrandedChain
  Results.NurseryExit Results.AfterConfined Results.NurseryExitBranch.

(** ** The conclusion *)

(** A T-DataConstructor of [t] at [c], [In(c) ∈ β], with destination
    [lC = L_x^{R.π₀}], consuming [x = L_x^{R.π₀.(K,j)}] at lem:claim-site's
    factored-field site as its [j]-th field ([x] in its input [U], not in
    its output [U], [x] on its destination's atom at its destination's
    position extended by [(K, j)], [1 ≤ j ≤ m]); [lC] and [x] in [t]'s
    input [N] ([Ω]'s), [lC] in the constructor's own input [N]; and
    [A(R.π₀) = E] with [lC = ChainRoot(C, E)], [A], [C] [t]'s own. *)
Definition FactoredFieldConsumer (DD : Decls) (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx)
    (Br : list Bnd) (R : Region) (π0 : Path) (K : Con) (j : nat) : Prop :=
  ∃ Lx c lC τs Ls Ls' Θc Gc Ωc args τC Ωc',
    lC = MkLoc Lx (MkPos R π0) ∧
    label_at t c = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θc Gc Ωc (EData K lC args) τC Ωc'))) ∧
    MkBnd c SIn ∈ Br ∧
    lC ∈ ac_N Ω ∧ MkLoc Lx (MkPos R (π0 ++ [MkKey K j])) ∈ ac_N Ω ∧
    lC ∈ ac_N Ωc ∧
    MkLoc Lx (MkPos R (π0 ++ [MkKey K j])) ∈ ac_U Ωc ∧ MkLoc Lx (MkPos R (π0 ++ [MkKey K j])) ∉ ac_U Ωc' ∧
    1 ≤ j ∧ j ≤ num_factored τs (lty_ty τC) ∧
    MkLoc Lx (MkPos R (π0 ++ [MkKey K j])) = MkLoc (loc_atom lC) (pos_extend (loc_pos lC) [MkKey K j]) ∧
    ∃ E, ObsAt DD Θ (ac_A Ω) (MkPos R π0) (OLoc E) ∧ ChainRoot (tc_C G) E lC.

(** ** Positions *)

Lemma fcb_loc_eta l : MkLoc (loc_atom l) (loc_pos l) = l.
Proof. by destruct l. Qed.

(** Two locations each at an extension of the other's position are equal. *)
Lemma fcb_ext_cycle l1 l2 π πc :
  l1 = MkLoc (loc_atom l2) (pos_extend (loc_pos l2) π) → l2 = MkLoc (loc_atom l1) (pos_extend (loc_pos l1) πc) →
  l1 = l2.
Proof.
  intros H1 H2.
  assert (Hl : length (pos_path (loc_pos l2)) = length (pos_path (loc_pos l2)) + length π + length πc).
  { rewrite H2 at 1. rewrite H1. unfold pos_extend. simpl. rewrite !length_app. lia. }
  destruct π; [|simpl in Hl; lia]. rewrite H1, pos_extend_nil. apply fcb_loc_eta.
Qed.

Lemma fcb_key_split ρ κ1 R π0 κ2 : pos_extend ρ [κ1] = MkPos R (π0 ++ [κ2]) → ρ = MkPos R π0 ∧ κ1 = κ2.
Proof. destruct ρ as [r p]. unfold pos_extend. simpl. intros [= -> Hp]. apply app_inj_tail in Hp as [-> ->]. done. Qed.

(** A seeded location on [L_f] stands at [R.π] or below, never above. *)
Lemma fcb_seeded_not_above DD Θf lf ρ π :
  Seeded DD Θf lf (MkLoc (loc_atom lf) ρ) → loc_pos lf = pos_extend ρ π → π ≠ [] → False.
Proof.
  intros (πc & _ & Hx) Hp Hπ. apply (f_equal loc_pos) in Hx. simpl in Hx. rewrite Hx in Hp.
  assert (Hl : length (pos_path (loc_pos lf)) = length (pos_path (loc_pos lf)) + length πc + length π).
  { rewrite Hp at 1. unfold pos_extend. simpl. rewrite !length_app. lia. }
  destruct π; [done|simpl in Hl; lia].
Qed.

(** ** Rule facts *)

(** The one edge out of a T-LetLoc-After node's input enters its
    continuation. *)
Lemma fcb_Gen_from_after t q z : Gen t (MkBnd q SIn) z → rname_at t q = Some NAfterR → z = MkBnd (q ++ [0]) SIn.
Proof.
  intros H Hr. inversion H as [p r Hr' Hos Hb|p r Hr' Hbr Hb Hb0|p r Hr' Hbr Hb Hb0|p Hr' Hb Hb0|p Hr' Hb0 Hb1
    |p Hr' Hb Hb1|p i Hr' Hi Hb Hbi|p i Hr' Hi Hb Hbi]; subst; try done; try congruence.
  rewrite Hr in Hr'. injection Hr' as <-. repeat destruct Hos as [Hos|Hos]; discriminate.
Qed.

(** A chain root is the location itself or an [advanceField] entry's
    argument. *)
Lemma fcb_chainroot_arg C l r : ChainRoot C l r → r = l ∨ ∃ k K k' t', C !! k = Some (LAdvField r K k' t').
Proof.
  induction 1 as [l _|l l' K k t' r Hl _ _ IH]; [by left|right].
  destruct IH as [->|H]; [by exists l, K, k, t'|exact H].
Qed.

(** T-LetLoc-After's own premises: the type at the bound position, the
    bound location absent from the output [N], the argument in the input
    [U] and observed at the bound position. *)
Lemma fcb_after_facts DD FD t a Θf Gf Ωf lf tf eb τf Ωf' :
  TValid DD FD t →
  label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) eb) τf Ωf'))) →
  TyAt DD Θf (loc_pos lf) (lty_ty tf) ∧ lf ∉ BN t (MkBnd a SOut) ∧ lty_loc tf ∈ ac_U Ωf ∧
  ObsAt DD Θf (ac_A Ωf) (loc_pos lf) (OLoc (lty_loc tf)).
Proof.
  intros Hv Hl. unfold label_at in Hl. destruct (subtree_at t a) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
  pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks]. simpl in Hl. subst lab.
  rewrite (BN_at t a _ SOut _ _ _ _ _ Hs eq_refl). simpl.
  destruct Gf as [Γ Σ C], Ωf as [A N U].
  apply adequacy_After in Hvs as (Hrule & _). simpl in Hrule.
  destruct Hrule as (_ & Ho & _ & HT & HU & _ & _ & _ & _ & HN & _).
  split_and!; done.
Qed.

(** What T-DataConstructor or T-App introduces stands in its input [N]. *)
Lemma fcb_IntroAt_inN DD FD t p l : TValid DD FD t → IntroAt t p l → l ∈ BN t (MkBnd p SIn).
Proof.
  intros Hv (lab & j & Hl & Hj & Hlj & Hr). unfold label_at in Hl.
  destruct (subtree_at t p) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
  pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab' ks]. simpl in Hl. subst lab'.
  rewrite (BN_at t p _ SIn (ej_theta j) (ej_ty j) (ej_in j) (ej_t j) (ej_out j) Hs);
    [|unfold tconcl; simpl; by rewrite Hj].
  simpl. destruct lab as [r J]. simpl in *. subst J.
  destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. simpl in *. subst l.
  destruct Hr as [(τs & Ls & Ls' & ->)|(ts & xs & ef & ->)].
  - destruct e as [| | K l0 args| | | |]; try (apply TValid_adequacy in Hvs as [Hr _]; unfold RuleConcl in Hr;
      simpl in Hr; contradiction).
    apply adequacy_Data in Hvs as (Hr & _). simpl in Hr.
    destruct Hr as (D1 & _ & _ & _ & _ & _ & _ & _ & _ & D10 & _). by rewrite D1.
  - destruct e as [|fn locs args| | | | |]; try (apply TValid_adequacy in Hvs as [Hr _]; unfold RuleConcl in Hr;
      simpl in Hr; contradiction).
    apply adequacy_App in Hvs as (Hr & _). simpl in Hr.
    by destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HN & _).
Qed.

(** A T-LetLoc-Advance-Field's argument stands in its input [N]. *)
Lemma fcb_field_arg_inN DD FD t a0 lab kk arg Ka ja ta :
  TValid DD FD t → label_at t a0 = Some lab → letloc_entry lab = Some (kk, LAdvField arg Ka ja ta) →
  arg ∈ BN t (MkBnd a0 SIn).
Proof.
  intros Hv Hl He. unfold label_at in Hl. destruct (subtree_at t a0) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
  pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab' ks]. simpl in Hl. subst lab'.
  shapes Hvs; unfold letloc_entry in He; simpl in He; try discriminate.
  injection He as H1 H2 H3 H4 H5. subst.
  rewrite (BN_at t a0 _ SIn _ _ _ _ _ Hs eq_refl). simpl.
  apply adequacy_Field in Hvs as (Hr & _). simpl in Hr. by destruct Hr as (_ & _ & _ & HN & _).
Qed.

(** ** Steps A to D, at a fixed derivation and [R_f] *)

Section future.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (er : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω er τ Ω'))
    (Hsc : ScopeDisc er).
  Context (a : NodeAddr) (Θf : Theta) (Gf : TyCtx) (Ωf : AlCtx) (lf : Loc) (tf : LTy) (eb : Expr) (τf : LTy)
    (Ωf' : AlCtx).
  Context (Hl : label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) eb) τf Ωf')))).

  Lemma fcb_HE : ExpClause (tconcl t).
  Proof. by rewrite Hc. Qed.

  Lemma fcb_H0 : JC (tconcl t) = Some (tc_C G).
  Proof. by rewrite Hc. Qed.

  Lemma fcb_Hs : jsubj (tconcl t) = Some (SExp er).
  Proof. by rewrite Hc. Qed.

  (** A location on [L_f] pending after [In(J_c)] is not above [R.π]. *)
  Lemma not_above b ρ π :
    rtc (Gen t) (MkBnd (a ++ [0]) SIn) b → MkLoc (loc_atom lf) ρ ∈ BN t b →
    loc_pos lf = pos_extend ρ π → π ≠ [] → False.
  Proof.
    intros Hr Hx. apply (fcb_seeded_not_above DD Θf).
    exact (after_confined_flow t Θ G Ω er τ Ω' a Θf Gf Ωf lf tf eb τf Ωf' Hv Hc Hsc Hl b (MkLoc (loc_atom lf) ρ) Hr
      eq_refl Hx).
  Qed.

  (** Likewise at every judgment of [J_c]'s subderivation. *)
  Lemma not_above_sub r sd ρ π :
    MkLoc (loc_atom lf) ρ ∈ BN t (MkBnd (a ++ [0] ++ r) sd) → loc_pos lf = pos_extend ρ π → π ≠ [] → False.
  Proof.
    intros Hx. apply (fcb_seeded_not_above DD Θf).
    exact (after_confined_sub t Θ G Ω er τ Ω' a Θf Gf Ωf lf tf eb τf Ωf' Hv Hcc Hc Hsc Hl r sd (MkLoc (loc_atom lf) ρ)
      eq_refl Hx).
  Qed.

  (** Step A: a branch holding [In(R_f)] holds [In(J_c)]. *)
  Lemma after_in_branch Br : Branch t Br → MkBnd a SIn ∈ Br → MkBnd (a ++ [0]) SIn ∈ Br.
  Proof.
    intros HBr Hin. pose proof HBr as [[HSin HScmp] _].
    destruct (after_cont t a Θf Gf Ωf lf tf eb τf Ωf' Hv Hl) as (Hb0 & _ & _).
    assert (Hrn : rname_at t a = Some NAfterR) by (unfold rname_at; by rewrite Hl).
    assert (Ha : HasBnd t a) by exact (HSin _ Hin).
    assert (Hg : Gen t (MkBnd a SIn) (MkBnd (a ++ [0]) SIn)).
    { apply (G_body_in t a NAfterR Hrn); [by do 4 right; left|done|done]. }
    apply (branch_mem t Br (MkBnd (a ++ [0]) SIn) HBr Hb0). intros w Hw.
    destruct (HScmp w _ Hw Hin) as [Hwa|Haw].
    - right. eapply Flow_trans; [exact Hwa|by apply Flow_of_Gen].
    - pose proof Haw as (_ & Hwb & Hr). apply rtc_inv in Hr as [<-|(z & Hz & Hzw)].
      + right. by apply Flow_of_Gen.
      + rewrite (fcb_Gen_from_after t a z Hz Hrn) in Hzw. left. split_and!; [done|done|done].
  Qed.

  (** Step B: a removal of [L_f^{R.π}] after [In(J_c)] introduces it. *)
  Lemma stepB q lab :
    label_at t q = Some lab → RemovesAs DD lab lf → rtc (Gen t) (MkBnd (a ++ [0]) SIn) (MkBnd q SIn) →
    IntroAt t q lf.
  Proof.
    intros Hlq Hrem Hrt.
    pose proof Hlq as Hlq'. unfold label_at in Hlq'. destruct (subtree_at t q) as [s|] eqn:Hs; [|done].
    injection Hlq' as Hls. pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [labs ks].
    simpl in Hls. subst labs.
    assert (HN : ∀ x, Records lab x → x ∈ BN t (MkBnd q SIn)) by (intros x; exact (Records_inN t q lab x Hv Hlq)).
    shapes Hvs; unfold RemovesAs in Hrem; simpl in Hrem; try contradiction.
    - (* T-App: the output family; the output is pending after [In(J_c)], so not above [R.π] *)
      destruct Hrem as (π & _ & Hlf).
      destruct (after_confined_flow t Θ G Ω er τ Ω' a Θf Gf Ωf lf tf eb τf Ωf' Hv Hc Hsc Hl _ (lty_loc t0) Hrt
        ltac:(by rewrite Hlf) (HN _ eq_refl)) as (πc & _ & Hout).
      eexists _, _. split_and!; [exact Hlq|reflexivity| |right; by eexists _, _, _].
      simpl. symmetry. exact (fcb_ext_cycle lf (lty_loc t0) π πc Hlf Hout).
    - (* T-DataConstructor *)
      destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
      pose proof Hvs as Hvs'. apply adequacy_Data in Hvs' as (Hrd & _). simpl in Hrd.
      destruct Hrd as (D1 & _ & _ & _ & D5 & _ & D7 & _).
      destruct Hrem as [Hlf|[(a1 & Ha1 & Hlf)|(π & Hπ & Hlf)]].
      + (* the destination itself *)
        eexists _, _. split_and!; [exact Hlq|reflexivity| |left; by eexists _, _, _]. simpl. by rewrite D1.
      + (* a field link: [C] would key [L_f^{R.π}] by an [advanceField] *)
        exfalso. apply elem_of_list_lookup_1 in Ha1 as [i Hi]. pose proof (lookup_lt_Some _ _ _ Hi) as Hlt.
        destruct (D7 (Datatypes.S i) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Hj & _ & _ & HC).
        simpl in Hj. rewrite Hi in Hj. injection Hj as <-.
        assert (HnC : nodeC t q = Some C) by (unfold nodeC; by rewrite Hlq).
        destruct (after_entry_only t Θ G Ω er τ Ω' a Θf Gf Ωf lf tf eb τf Ωf' q C _ _ Hv Hc Hsc Hl HnC HC
          ltac:(by rewrite Hlf)) as (_ & Habs).
        discriminate.
      + (* the [N_r] removal: the destination on [L_f] above [R.π] *)
        exfalso. apply (not_above (MkBnd q SIn) (loc_pos l) π Hrt); [|by rewrite Hlf|done].
        rewrite Hlf. simpl. rewrite fcb_loc_eta. apply HN. by left.
    - (* T-LetLoc-Advance-Tags: the [N_r] removal on its chain root's atom *)
      exfalso. destruct Hrem as (π & Hπ & Hlf).
      pose proof Hvs as Hvs'. apply adequacy_Tags in Hvs' as (Hrule & _). simpl in Hrule.
      destruct Hrule as (_ & _ & HN' & _ & Hroot & _).
      assert (HnC : nodeC t q = Some C) by (unfold nodeC; by rewrite Hlq).
      assert (Hat : loc_atom lf = L0) by (by rewrite Hlf).
      destruct (fcb_chainroot_arg _ _ _ Hroot) as [Heq|(k1 & K1 & k1' & t1' & Hk1)].
      + (* the chain root is the argument, pending at the input *)
        apply (not_above (MkBnd q SIn) (loc_pos l) π Hrt); [|by rewrite Hlf|done].
        rewrite Hat, Heq, (BN_at t q _ SIn _ _ _ _ _ Hs eq_refl). exact HN'.
      + (* an [advanceField] entry names it *)
        set (le1 := LAdvField (MkLoc L0 (loc_pos l)) K1 k1' t1') in Hk1.
        assert (Hsrc : ∀ n, n ∈ loc_names (MkLoc L0 (loc_pos l)) → n ∈ locexpr_names le1)
          by exact (le_source_loc_names le1 (MkLoc L0 (loc_pos l)) eq_refl).
        destruct (cenv_decomp q t (tc_C G) C Hv fcb_H0 HnC k1 _ Hk1) as [Hr0|(a0 & r & labB & _ & HlB & HeB)].
        * (* a root entry: [L_f]'s atom would occur in the root [C] *)
          apply (letloc_not_rootC t (tc_C G) a lf (LAfter tf) Hv fcb_H0
            (entry_LetlocAt t a _ lf (LAfter tf) Hl eq_refl)).
          apply elem_of_cenv_names. exists k1, le1. split; [exact Hr0|].
          right. apply Hsrc. by apply atom_loc_names.
        * (* a [letloc]'s entry: an Advance-Field inside [J_c], its argument pending there *)
          pose proof (fcb_field_arg_inN DD FD t a0 labB k1 _ K1 k1' t1' Hv HlB HeB) as HxB.
          assert (Hown : own_names labB (NAtom (loc_atom lf))).
          { destruct (letloc_entry_subj _ _ _ HeB) as [e2 Hs2]. exists (SExp (ELetLoc k1 le1 e2)).
            split; [done|]. simpl. apply elem_of_cons. right. apply Hsrc. by apply atom_loc_names. }
          destruct (scope_own a t (SExp er) _ lf (LAfter tf) a0 labB Hv fcb_HE fcb_Hs Hsc Hl eq_refl HlB Hown)
            as [r' ->].
          apply (not_above_sub r' SIn (loc_pos l) π); [|by rewrite Hlf|done].
          rewrite Hat. exact HxB.
  Qed.

  (** Links into a free key come from free keys. *)
  Lemma tc_link_free k k' : tc (CLink t) k k' → FreeAtom t (loc_atom k') → FreeAtom t (loc_atom k).
  Proof.
    induction 1 as [x y Hxy|x y z Hxy _ IH]; intros Hf.
    - exact (proj2 (link_free t (tc_C G) Hv fcb_H0 x y Hf Hxy)).
    - exact (proj2 (link_free t (tc_C G) Hv fcb_H0 x y (IH Hf) Hxy)).
  Qed.

  (** Steps C and D: from a T-DataConstructor or T-App on [β] after
      [In(J_c)] introducing [l] at [R.π] ([l = L_f^{R.π}] or [l] on a free
      atom), the least consumer of [l] on [β] is a factored-field consumer,
      or the construction continues at its destination, a strict
      [CLink]-predecessor of [l]. *)
  Lemma stepCD Br R π0 K j :
    Branch t Br → loc_pos lf = MkPos R (π0 ++ [MkKey K j]) →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) → FreeAtom t (loc_atom (lty_loc tf)) →
    ∀ l, Acc (tc (CLink t)) l → ∀ p, IntroAt t p l → MkBnd p SIn ∈ Br →
      rtc (Gen t) (MkBnd (a ++ [0]) SIn) (MkBnd p SIn) → loc_pos l = loc_pos lf →
      (l = lf ∨ FreeAtom t (loc_atom l)) →
      ∃ Lx p' c τs Ls Ls' Θc Gc Ωc args τC Ωc',
        FreeAtom t Lx ∧ HasBnd t p' ∧ MkLoc Lx (loc_pos lf) ∈ BN t (MkBnd p' SIn) ∧
        label_at t c =
          Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θc Gc Ωc (EData K (MkLoc Lx (MkPos R π0)) args) τC Ωc'))) ∧
        MkBnd c SIn ∈ Br ∧ MkLoc Lx (loc_pos lf) ∈ ac_U Ωc ∧ MkLoc Lx (loc_pos lf) ∉ ac_U Ωc' ∧
        1 ≤ j ∧ j ≤ num_factored τs (lty_ty τC) ∧ MkLoc Lx (MkPos R π0) ∈ ac_N Ωc.
  Proof.
    intros HBr Hpos Hout Hargf l Hacc. induction Hacc as [l _ IH]. intros p Hi Hin Hrt Hlpos Hlf.
    pose proof HBr as [[HSin _] _].
    assert (Hp : HasBnd t p) by exact (HSin _ Hin).
    assert (Hpath : pos_path (loc_pos l) ≠ []).
    { rewrite Hlpos, Hpos. simpl. intros Hn. by apply app_eq_nil in Hn as [_ ?]. }
    assert (Hxr : l ∉ BU t (MkBnd [] SOut)).
    { rewrite (BU_root_out t Θ G Ω τ Ω' ltac:(by rewrite Hc)). intros Hin'. by apply Hpath, Hout. }
    destruct (cor_claim_removal_first t Br p l Hv Hcc fcb_HE Hi Hxr (or_intror Hpath) HBr Hin)
      as (c & (Hcons & HciS & _) & Hpc & _ & _).
    assert (Hrc : rtc (Gen t) (MkBnd (a ++ [0]) SIn) (MkBnd c SIn)).
    { destruct (sandwich_at t p (MkBnd p SOut) Hv Hcc Hp Hp ltac:(done)) as [(_ & _ & H1) _].
      destruct Hpc as (_ & _ & H2). etrans; [exact Hrt|]. etrans; [exact H1|exact H2]. }
    (* the consumer's own judgment *)
    destruct Hcons as ((sc & τs & Ls & Ls' & Hsc' & Hrc') & Hxin & Hxout).
    pose proof (TValid_subtree _ _ _ Hv Hsc') as Hvc. destruct sc as [labc ksc]. simpl in Hrc'.
    destruct (data_label labc ksc τs Ls Ls' Hvc Hrc') as (Θ0 & [Γc Σc Cc] & [Ac Nc Uc] & Kc & lC & args & τC
      & [Ac' Nc' Uc'] & ->).
    pose proof Hvc as Hvc'. apply adequacy_Data in Hvc' as (Hrd & _).
    rewrite (BU_at t c _ SIn _ _ _ _ _ Hsc' eq_refl) in Hxin.
    rewrite (BU_at t c _ SOut _ _ _ _ _ Hsc' eq_refl) in Hxout.
    simpl in Hxin, Hxout.
    assert (HNc : BN t (MkBnd c SIn) = Nc) by (by rewrite (BN_at t c _ SIn _ _ _ _ _ Hsc' eq_refl)).
    assert (Hlab : label_at t c = Some (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ0 (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EData Kc lC args) τC (MkAlCtx Ac' Nc' Uc')))))
      by (unfold label_at; by rewrite Hsc').
    assert (HnC : nodeC t c = Some Cc) by (unfold nodeC; by rewrite Hlab).
    destruct (lem_claim_site DD τs Ls Ls' Θ0 Γc Σc Cc Ac Nc Uc Kc lC args τC Ac' Nc' Uc' l Hrd Hxin Hxout)
      as (Hsite & _ & HlN).
    destruct Hsite as [((jj & Hj1 & Hj2 & Hxeq) & _)|((tt & a1 & Hta & Hxeq & _) & _)].
    - (* the factored-field site: the destination is at [R.π₀], the key is [(K, j)] *)
      assert (Hk : loc_pos lC = MkPos R π0 ∧ MkKey Kc jj = MkKey K j).
      { apply fcb_key_split. rewrite <-Hpos, <-Hlpos, Hxeq. reflexivity. }
      destruct Hk as [HρC Hkey]. injection Hkey as -> ->.
      destruct Hlf as [Hlf|Hfree].
      + (* at [L_f] itself: its destination would be pending above [R.π] after [In(J_c)] *)
        exfalso. apply (not_above (MkBnd c SIn) (loc_pos lC) [MkKey K j] Hrc); [|by rewrite Hpos, HρC|done].
        rewrite HNc. replace (MkLoc (loc_atom lf) (loc_pos lC)) with lC; [exact HlN|].
        rewrite <-Hlf, Hxeq. simpl. symmetry. apply fcb_loc_eta.
      + assert (HlC : lC = MkLoc (loc_atom lC) (MkPos R π0)) by (rewrite <-HρC; symmetry; apply fcb_loc_eta).
        assert (Hl' : l = MkLoc (loc_atom lC) (loc_pos lf)) by (rewrite Hpos, Hxeq, HρC; reflexivity).
        exists (loc_atom lC), p, c, τs, Ls, Ls', Θ0, (MkTyCtx Γc Σc Cc), (MkAlCtx Ac Nc Uc), args, τC,
          (MkAlCtx Ac' Nc' Uc').
        split_and!.
        * rewrite Hxeq in Hfree. exact Hfree.
        * exact Hp.
        * rewrite <-Hl'. exact (fcb_IntroAt_inN DD FD t p l Hv Hi).
        * rewrite <-HlC. exact Hlab.
        * exact HciS.
        * simpl. rewrite <-Hl'. exact Hxin.
        * simpl. rewrite <-Hl'. exact Hxout.
        * exact Hj1.
        * exact Hj2.
        * simpl. rewrite <-HlC. exact HlN.
    - (* the self-recursive chain site: the destination links to the member *)
      assert (Htc : tc (CLink t) lC l).
      { rewrite Hxeq. exact (tc_Pred_CLink t c Cc _ _ HnC (data_chain τs Ls Ls' Θ0 Γc Σc Cc Ac Nc Uc Kc lC args τC
          Ac' Nc' Uc' tt a1 Hrd Hta)). }
      pose proof Hrd as Hrd'. simpl in Hrd'. destruct Hrd' as (D1 & _ & _ & _ & _ & D6 & _ & D8 & D9 & _).
      (* the destination's atom is free *)
      assert (HlCf : FreeAtom t (loc_atom lC)).
      { destruct Hlf as [Hlf|Hfree]; [|exact (tc_link_free lC l Htc Hfree)].
        (* the member is [L_f]: its entry is [R_f]'s [after], naming [R_f]'s argument *)
        pose proof (lookup_lt_Some _ _ _ Hta) as Htt. rewrite D6 in Htt.
        assert (Hka : loc_atom (MkLoc a1 (loc_pos lC)) = loc_atom lf) by (by rewrite <-Hlf, Hxeq).
        destruct tt as [|k].
        - exfalso. destruct (D8 ltac:(lia)) as (a0 & am & Ha0 & _ & HC). rewrite Hta in Ha0. injection Ha0 as <-.
          destruct (after_entry_only t Θ G Ω er τ Ω' a Θf Gf Ωf lf tf eb τf Ωf' c Cc _ _ Hv Hc Hsc Hl HnC HC Hka)
            as (_ & Habs).
          discriminate.
        - destruct (D9 (Datatypes.S k) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & Hak1 & HC).
          rewrite Hta in Hak. injection Hak as <-. replace (Datatypes.S k - 1) with k in Hak1 by lia.
          destruct (after_entry_only t Θ G Ω er τ Ω' a Θf Gf Ωf lf tf eb τf Ωf' c Cc _ _ Hv Hc Hsc Hl HnC HC Hka)
            as (_ & Heq).
          injection Heq as Htf.
          apply (tc_link_free lC (MkLoc ak1 (loc_pos lC))).
          + exact (tc_Pred_CLink t c Cc _ _ HnC (data_chain τs Ls Ls' Θ0 Γc Σc Cc Ac Nc Uc Kc lC args τC
              Ac' Nc' Uc' k ak1 Hrd Hak1)).
          + rewrite <-Htf in Hargf. exact Hargf. }
      apply (IH lC Htc c).
      + eexists _, _. split_and!; [exact Hlab|reflexivity|exact D1|left; by eexists _, _, _].
      + exact HciS.
      + exact Hrc.
      + rewrite <-Hlpos, Hxeq. reflexivity.
      + by right.
  Qed.

  (** Steps A to E: the factored-field consumer, both locations in [t]'s
      input [N]. *)
  Theorem future_claim_core Br R π0 K j St M :
    WfDecl DD → WriteOnce St → MWF DD Θ M → CReal DD Θ St (tc_C G) M →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) → FreeAtom t (loc_atom (lty_loc tf)) →
    loc_pos lf = MkPos R (π0 ++ [MkKey K j]) → Branch t Br → MkBnd a SIn ∈ Br →
    ∃ Lx c τs Ls Ls' Θc Gc Ωc args τC Ωc',
      label_at t c =
        Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θc Gc Ωc (EData K (MkLoc Lx (MkPos R π0)) args) τC Ωc'))) ∧
      MkBnd c SIn ∈ Br ∧ MkLoc Lx (MkPos R π0) ∈ ac_N Ω ∧ MkLoc Lx (loc_pos lf) ∈ ac_N Ω ∧
      MkLoc Lx (loc_pos lf) ∈ ac_U Ωc ∧ MkLoc Lx (loc_pos lf) ∉ ac_U Ωc' ∧
      1 ≤ j ∧ j ≤ num_factored τs (lty_ty τC) ∧ MkLoc Lx (MkPos R π0) ∈ ac_N Ωc.
  Proof using All.
    intros Hwf Hwo HM Hcr Hout Hargf Hpos HBr Hin. pose proof HBr as [[HSin _] _].
    (* A. [β] passes through [In(J_c)] and [Out(R_f)]; [L_f^{R.π}] pending at the first, not at the second *)
    destruct (fcb_after_facts DD FD t a Θf Gf Ωf lf tf eb τf Ωf' Hv Hl) as (HTf & Hlfo & _ & _).
    destruct (after_cont t a Θf Gf Ωf lf tf eb τf Ωf' Hv Hl) as (Hb0 & _ & Hseed).
    pose proof (after_in_branch Br HBr Hin) as HJin.
    assert (Ha : HasBnd t a) by exact (HSin _ Hin).
    assert (Hoa : MkBnd a SOut ∈ Br) by (eapply branch_out_mem; [exact Hv|exact Hcc|exact HBr|exact Ha|exact Hin|done]).
    assert (Hfl : Flow t (MkBnd (a ++ [0]) SIn) (MkBnd a SOut))
      by exact (proj2 (sandwich_at t a (MkBnd (a ++ [0]) SIn) Hv Hcc Ha Hb0 ltac:(simpl; by exists [0]))).
    assert (Hlfin : lf ∈ BN t (MkBnd (a ++ [0]) SIn)).
    { apply (proj2 (Hseed lf eq_refl)). exists []. split; [exists (lty_ty tf); split; [exact HTf|constructor]|].
      rewrite pos_extend_nil. symmetry. apply fcb_loc_eta. }
    (* B. the first removal on [β] introduces [L_f^{R.π}] *)
    destruct (nursery_exit_branch_upto t Br _ _ lf Hv HBr HJin Hoa Hfl Hlfin Hlfo)
      as (q & lab & Hlq & Hrem & HqIn & Hflq & _).
    pose proof (stepB q lab Hlq Hrem (proj2 (proj2 Hflq))) as Hintro.
    (* C, D. successive consumptions end at a factored-field site *)
    pose proof (Acc_tc _ lf (link_wf t (tc_C G) (SExp er) Hv fcb_HE fcb_H0 fcb_Hs Hsc St M Θ Hwf Hwo HM Hcr lf))
      as Hacc.
    destruct (stepCD Br R π0 K j HBr Hpos Hout Hargf lf Hacc q Hintro HqIn (proj2 (proj2 Hflq)) eq_refl
      (or_introl eq_refl))
      as (Lx & p' & c & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & Hfree & Hp' & HxN & Hlab & HcIn & HU & HU'
        & Hj1 & Hj2 & HN0).
    (* E. both locations, on a free atom, stand in [t]'s input [N] *)
    exists Lx, c, τs, Ls, Ls', Θc, Gc, Ωc, args, τC, Ωc'. split_and!; try done.
    - apply (free_pending_root t Θ G Ω er τ Ω' Hv Hcc Hc (MkLoc Lx (MkPos R π0)) (MkBnd c SIn) Hfree (HSin _ HcIn)).
      unfold BN, nodeJ. simpl. rewrite Hlab. exact HN0.
    - exact (free_pending_root t Θ G Ω er τ Ω' Hv Hcc Hc (MkLoc Lx (loc_pos lf)) (MkBnd p' SIn) Hfree Hp' HxN).
  Qed.
End future.

(** ** lem:future-claim-branch *)

(** lem:future-claim-branch (Factored-field consumption of an after-bound
    location). [⊢data]; [St] a write log at [AllocPos(M)]; [t] a valid,
    clause-complete derivation of [Θ; G; Ω ⊢ e : τ ⊣ Ω'], [Ω]'s [A] and
    [M] of their sorts at [Θ], store well-formedness of [t]'s own input
    components with [M] and [St], [e] under global binder uniqueness and
    scope discipline, [Ω']'s [U] wholly at [ε], [A] holding a location at
    [R.ε]; the node at [a], on [t]'s T-Let first-premise descent, a
    T-LetLoc-After binding [lf = L_f^{R.π}], [π = π₀.(K,j)], read at its
    own [Θ_f]; [Br] a branch holding [In(R_f)]. Then
    [FactoredFieldConsumer]. The write log's domain is not read, only that
    it is a write log. *)
Theorem lem_future_claim_branch DD FD t Θ G Ω e τ Ω' St M Lb Rb a Θf Gf Ωf lf tf eb τf Ωf' R π0 K j Br :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
  (∃ l, ObsAt DD Θ (ac_A Ω) (MkPos R []) (OLoc l)) →
  LetPath t a →
  label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) eb) τf Ωf'))) →
  loc_pos lf = MkPos R (π0 ++ [MkKey K j]) →
  Branch t Br → MkBnd a SIn ∈ Br →
  FactoredFieldConsumer DD t Θ G Ω Br R π0 K j.
Proof.
  intros Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout (l0 & Hobs) Hlp Hl Hpos HBr Hin.
  pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsc.
  (* [R_f] reads the root's [Θ] and typing context, its input triple the root's (lem:descent) *)
  pose proof Hl as Hl'. unfold label_at in Hl'. destruct (subtree_at t a) as [d|] eqn:Hd; [|done]. injection Hl' as Hld.
  destruct (letpath_inputs DD FD a t d Θ G Ω e τ Ω' Hv Hc Hlp Hd) as (_ & Ω0 & e0 & τ0 & Ω0' & Hcd & HΩ0).
  unfold tconcl in Hcd. rewrite Hld in Hcd. simpl in Hcd. injection Hcd as HΘ HG HΩ _ _ _. subst Θf Gf Ωf.
  destruct (fcb_after_facts DD FD t a Θ G Ω0 lf tf eb τf Ωf' Hv Hl) as (HTf & _ & HUf & _).
  (* [R_f]'s argument is in the root's [U], so on a free atom *)
  assert (Hargf : FreeAtom t (loc_atom (lty_loc tf))).
  { apply (rootU_free t Θ G Ω e τ Ω' Hv Hcc Hc Hsc). destruct HΩ0 as (_ & _ & HU). by rewrite <-HU. }
  destruct Hswf as (_ & Hcr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hstr & _).
  (* A to E *)
  destruct (future_claim_core t Θ G Ω e τ Ω' Hv Hcc Hc Hsc a Θ G Ω0 lf tf eb τf Ωf' Hl Br R π0 K j St M Hwf
    (proj2 Hlog) HM Hcr Hout Hargf Hpos HBr Hin)
    as (Lx & c & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & Hlab & HcIn & HN0 & HN1 & HU & HU' & Hj1 & Hj2 & HNc).
  rewrite Hpos in HN1, HU, HU'.
  (* F. [A(R)] is started; [A(R.π₀)] is a location; [L_x] spans [R.π₀]; swf:straddler *)
  destruct HTf as (τR & HR & Hty). rewrite Hpos in HR, Hty. simpl in HR, Hty.
  destruct (TypeAt_app_inv _ _ _ _ Hty) as (τ0' & Hτ0 & Hκ).
  assert (Hpκ : PathOf DD τ0' [MkKey K j]).
  { apply TypeAt_cons_inv in Hκ as (Hf & τj & Htf & _). econstructor; [exact Hf|exact Htf|constructor]. }
  assert (Hpπ0 : PathOf DD τR π0) by (rewrite <-(app_nil_r π0); eapply PathOf_app; [exact Hτ0|constructor]).
  unfold ObsAt in Hobs. simpl in Hobs.
  destruct Hobs as (τR' & _ & _ & [[_ Habs]|(f & L & HAR & _ & _)]); [discriminate|].
  destruct (Hsort _ f HAR) as (τR'' & HR'' & Hdom). rewrite HR in HR''. injection HR'' as <-.
  destruct (proj2 (Hdom π0) Hpπ0) as [L2 HL2].
  assert (Hobs0 : Observe DD Θ (ac_A Ω) R π0 (OLoc (MkLoc L2 (MkPos R π0)))).
  { exists τR. split_and!; [done|done|]. right. by exists f, L2. }
  assert (Hsp : Spans DD Θ (ac_N Ω) Lx (MkPos R π0)).
  { exists [MkKey K j], τ0'. split_and!; [done|exists τR; split; [exact HR|exact Hτ0]|exact Hpκ|exact HN1]. }
  pose proof (Hstr R π0 _ (MkLoc Lx (MkPos R π0)) Hobs0 HN0 eq_refl Hsp) as Hcroot.
  exists Lx, c, (MkLoc Lx (MkPos R π0)), τs, Ls, Ls', Θc, Gc, Ωc, args, τC, Ωc'.
  split_and!; [reflexivity|exact Hlab|exact HcIn|exact HN0|exact HN1|exact HNc|exact HU|exact HU'|exact Hj1|exact Hj2
    |reflexivity|].
  by exists (MkLoc L2 (MkPos R π0)).
Qed.

(** ** lem:future-claim *)

(** lem:future-claim (Existence of a factored-field consumer): in
    lem:future-claim-branch's setting, [R_f] on the T-Let first-premise
    descent, some branch holds [In(R_f)] (lem:uenv-flow-facts (5)), and
    the consumer stands on it. *)
Theorem lem_future_claim DD FD t Θ G Ω e τ Ω' St M Lb Rb a Θf Gf Ωf lf tf eb τf Ωf' R π0 K j :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
  (∃ l, ObsAt DD Θ (ac_A Ω) (MkPos R []) (OLoc l)) →
  LetPath t a →
  label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) eb) τf Ωf'))) →
  loc_pos lf = MkPos R (π0 ++ [MkKey K j]) →
  ∃ Br, Branch t Br ∧ MkBnd a SIn ∈ Br ∧ FactoredFieldConsumer DD t Θ G Ω Br R π0 K j.
Proof.
  intros Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout Hobs Hlp Hl Hpos.
  assert (Ha : HasBnd t a).
  { apply (HasBnd_nonval t a _ (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) eb) τf Ωf') Hv Hl eq_refl). by intros v. }
  destruct (proj1 (comparable_iff_branch t (MkBnd a SIn) (MkBnd a SIn)) (Comparable_refl t (MkBnd a SIn) Ha))
    as (Br & HBr & Hin & _).
  exists Br. split_and!; [done|done|].
  exact (lem_future_claim_branch DD FD t Θ G Ω e τ Ω' St M Lb Rb a Θf Gf Ωf lf tf eb τf Ωf' R π0 K j Br Hwf Hlog Hv
    Hcc Hc Hsort HM Hswf Hsb Hout Hobs Hlp Hl Hpos HBr Hin).
Qed.

(** ** At a general rooted D_step *)

(** A location observed through [A₀] at [ρ], with [A] equal to [A₀] and of
    its sort: [A] observes a location at [ρ]'s region's root. *)
Lemma fcb_obs_root DD Θ A0 A ρ l :
  AEnvEq A0 A → AOfSort DD Θ A → ObsAt DD Θ A0 ρ (OLoc l) → ∃ l0, ObsAt DD Θ A (MkPos (pos_region ρ) []) (OLoc l0).
Proof.
  intros Heq Hs (τR & HR & _ & [[_ Habs]|(f & L & Hf & _ & _)]); [discriminate|].
  pose proof (Heq (pos_region ρ)) as Hr. rewrite Hf in Hr.
  destruct (A !! pos_region ρ) as [[|g]|] eqn:Hg; simpl in Hr; try contradiction.
  destruct (Hs _ g Hg) as (τR' & HR' & Hdom). destruct (proj2 (Hdom []) (PathOf_nil _ _)) as [L0 HL0].
  exists (MkLoc L0 (MkPos (pos_region ρ) [])), τR'. split_and!; [done|constructor|]. right. by exists g, L0.
Qed.

(** The After-preservation reading: at a general rooted D_step deriving
    [letloc L_f^{R.π} = after(τ̂) in e_b] ([PresHyps]; no configuration
    and no After package assumed), [R_f] is D₀, at the descent's address
    [p] of D_root, and lem:future-claim holds there, read at D_root's own
    components; store well-formedness is read at the root only, carried
    from D_step's ([rooted_node]). *)
Corollary lem_future_claim_rooted DD FD b Θ St M Eout Dstep Droot D0 Q p G Ω lf tf eb τ Ωo Ntgt Utgt R π0 K j :
  PresHyps DD FD b Θ St M Eout Dstep Droot D0 Q p G Ω (ELetLoc lf (LAfter tf) eb) τ Ωo Ntgt Utgt →
  loc_pos lf = MkPos R (π0 ++ [MkKey K j]) →
  ∃ Ωr τr Ωr' Ω0 Ω0',
    tconcl Droot = JExp (MkEJ Θ G Ωr (fill Eout (ELetLoc lf (LAfter tf) eb)) τr Ωr') ∧
    LetPath Droot p ∧ subtree_at Droot p = Some D0 ∧
    label_at Droot p = Some (MkTLabel RAfter (JExp (MkEJ Θ G Ω0 (ELetLoc lf (LAfter tf) eb) τ Ω0'))) ∧
    AlCtxEq Ω0 Ωr ∧ StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ωr) (ac_N Ωr) (ac_U Ωr) M St ∧
    ∃ Br, Branch Droot Br ∧ MkBnd p SIn ∈ Br ∧ FactoredFieldConsumer DD Droot Θ G Ωr Br R π0 K j.
Proof.
  intros H Hpos. destruct H as [Hconc Hval Hinv Hdis Hgr Hlocs Hsb Hrt HvR Hroot HccR HMs].
  destruct Hinv as (Hlog & Hwf & Hswf & _).
  destruct Hroot as (Gr & Ωr2 & τr2 & Ωr2' & Hcr2 & Hsort).
  destruct (rooted_node b M Dstep Droot D0 Q p HvR HccR Hrt) as (Θ1 & G1 & Ωr & er & τr & Ωr' & Ω0 & e0 & τ0 & Ω0'
    & Ω1 & Ω1' & Hcr & Hdis1 & Hsb1 & Hlp & Hs0 & Hv0 & _ & Hc0 & HΩ0 & _ & _ & _ & Hcs & _ & _ & _ & _ & _ & _
    & Hto & _).
  rewrite Hconc in Hcs. injection Hcs as <- <- <- <- <- <-.
  rewrite Hcr in Hcr2. injection Hcr2 as <- <- -> <- <-.
  (* D₀ is the T-LetLoc-After node at [p] *)
  destruct (tinv_node D0 _ Hv0 Hc0) as (r & ks & -> & _ & Hrn). destruct r; simpl in Hrn; try discriminate.
  assert (Hl : label_at Droot p = Some (MkTLabel RAfter (JExp (MkEJ Θ G Ω0 (ELetLoc lf (LAfter tf) eb) τ Ω0'))))
    by (unfold label_at; by rewrite Hs0).
  (* the root's [A] holds a location at [R.ε] *)
  destruct (fcb_after_facts DD FD Droot p Θ G Ω0 lf tf eb τ Ω0' HvR Hl) as (_ & _ & _ & Ho).
  destruct (fcb_obs_root DD Θ (ac_A Ω0) (ac_A Ωr) (loc_pos lf) _ (proj1 HΩ0) Hsort Ho) as (l0 & Hl0).
  rewrite Hpos in Hl0. simpl in Hl0.
  pose proof (Hto St Hswf) as Hswfr.
  exists Ωr, τr, Ωr', Ω0, Ω0'. split_and!; try done.
  exact (lem_future_claim DD FD Droot Θ G Ωr _ τr Ωr' St M _ _ p Θ G Ω0 lf tf eb τ Ω0' R π0 K j Hwf Hlog HvR HccR Hcr
    Hsort HMs Hswfr Hsb1 (proj2 Hdis1) (ex_intro _ l0 Hl0) Hlp Hl Hpos).
Qed.
