(** * lem:transport: allocation-environment and pending-location transport

    The general theorem, on actual valid clause-complete trees of an
    expression or clause judgment ([transport_core], [lem_transport]); the
    contract is [SoCal.Results.TransportDefs].

    Given a replacement input [A₁] of its sort at the root's [Θ]
    ([AOfSort]: every family at a region of [dom Θ], defined exactly on
    [paths(τ_R)]; the original [A] need not be), agreement with [A] at
    [MustAgree(D)], avoidance of the subject by the entries and region keys
    [A₁] does not share with [A], and a pending-location extension [Δ_N]
    off restrictions (1), (3), (4) and (5), there is a valid tree [D'] with
    - the same subject, located type, [Θ], typing context and consumable
      sets, input [A₁; N ∪ Δ_N], output [A₁'; N' ∪ Δ_N];
    - [A₁'] observing [A'] at [W(D)] and [A₁] off [W(D)], undefinedness
      included ([TOut]);
    - [dom A₁' = dom A₁], which is lem:transport's [Regions(A₁) ∪
      (Regions(A') ∖ Regions(A))] since [dom A' = dom A]
      (lem:aenv-domain-grows), and [A₁'] of its sort;
    - [D] and [D'] related node for node by [TrLab]: same addresses, child
      order, rule names, roles, trace blocks, [MustAgree], clause
      completeness ([lem_transport_shape]).
    The output is determined up to pointwise equality by these
    ([transport_out_unique]): the observations, the key domain and the sort.

    Restriction (2) is not used. [lem_transport] states the source's five
    restrictions; [transport_core] is the stronger statement without (2).

    The induction is on the tree, one lemma per rule ([tr_var] …
    [tr_letregion]), at each node's own [Θ]:
    - T-Let ([tr_let]): the first premise is transported at [A₁]; the
      second at the first's transported output [B], whose agreement and
      avoidance are derived from [B]'s output relation: at [W(D₁)] the two
      second-premise inputs agree outright, off it they are [A] and [A₁]
      carried through [D₁] unchanged ([let_agree], [let_avoid]). That is
      [MustAgree]'s subtraction by [W(D₁)], not [W_all(D₁)].
    - T-Case ([tr_case]): every clause is transported at [A₁]; the clause
      outputs are pointwise equal ([AEnvEq_of_obs]): the same keys
      ([dom] of each is [dom A₁]), each of its sort ([output_aofsort]),
      and the same observation everywhere ([case_obs]): where one clause
      writes and another does not, the position is in [Asym], so [A₁]
      agrees with [A] there, and lem:silent-clause at the non-writing clause
      gives [A = A'] there. The first clause's output is the node's.
    - T-LetRegion ([tr_letregion]): the body at [Θ[R ↦ τ]] and
      [A₁[R ↦ φ]]: [A₁] does not key [R] (region-key avoidance; [R] need
      show at no position), so the insertion is defined; at [R] both body
      inputs observe [φ] alike where [MustAgree] reads
      ([MustAgree_defined]); the output is the body's with [R] removed,
      which masks the body's [R] entries; [Θ] has no [R], so no position of
      [R] is observed at the node.
    - the [letloc] rules ([prefix_hyps], [prefix_out]): the rule-local
      update at [A₁] is defined because agreement gives it [A]'s
      observation at the read position; it installs the same value at the
      own write set (lem:write-fixed's argument, via [start_own],
      [desc_own], [point_own]); off it, observations are kept.
    - T-App and T-DataConstructor: the own read agrees; T-DataConstructor's
      descendant update at [A₁] installs [A']'s value on [W(D)].
    Traces are symbolic throughout; nothing is flattened. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Traces Results.Traces Effects Results.Effects Results.StoreWF
  Results.OutputAtoms Results.Weaken Results.TraceMap Results.TraceDom Results.TransportDefs.

Section transport.
  Context {DD : Decls} {FD : list FunDecl} (ΔN : LocSet).

  (** Restrictions (1), (3), (5) at a tree. *)
  Definition TDelta (t : rtree TLabel) : Prop :=
    ∀ x, x ∈ ΔN → ¬ Subtracted DD t x ∧ ¬ Occupied DD t (loc_pos x) ∧ ¬ Absent t x.

  Lemma TDelta_child lab ks i k : TDelta (RNode lab ks) → ks !! i = Some k → TDelta k.
  Proof.
    intros H Hk x Hx. destruct (H x Hx) as (H1 & H2 & H3).
    split_and!; intros Hn; [apply H1|apply H2|apply H3]; by apply (AtNode_child _ lab ks i k).
  Qed.

  Lemma TDelta_root lab ks x : TDelta (RNode lab ks) → x ∈ ΔN →
    ¬ NodeSub DD lab x ∧ ¬ NodeOcc DD lab (loc_pos x) ∧ ¬ NodeAbs lab x.
  Proof.
    intros H Hx. destruct (H x Hx) as (H1 & H2 & H3).
    split_and!; intros Hn; [apply H1|apply H2|apply H3]; by apply AtNode_root.
  Qed.

  (** The goal at a tree. *)
  Definition TGoal (t : rtree TLabel) : Prop :=
    ∀ A A' A1, jin (tconcl t) = Some A → jout (tconcl t) = Some A' →
      AOfSort DD (judg_theta (tconcl t)) A1 →
      Agree DD (judg_theta (tconcl t)) (MustAgree DD t) A A1 →
      TAvoid DD (judg_theta (tconcl t)) A A1 (jbinders (tconcl t)) →
      TDelta t → DAvoid ΔN (jbinders (tconcl t)) →
      ∃ t' B, TValid DD FD t' ∧ rtree_rel (TrLab ΔN) t t' ∧ jin (tconcl t') = Some A1 ∧
        jout (tconcl t') = Some B ∧ TOut DD (judg_theta (tconcl t)) (W DD t) A' A1 B.

  (** The transported conclusion, read off the label relation. *)
  Lemma tr_concl_exp j J' A1 B : TrJ ΔN (JExp j) J' → jin J' = Some A1 → jout J' = Some B →
    J' = JExp (MkEJ (ej_theta j) (ej_ty j) (MkAlCtx A1 (ac_N (ej_in j) ∪ ΔN) (ac_U (ej_in j))) (ej_e j) (ej_t j)
      (MkAlCtx B (ac_N (ej_out j) ∪ ΔN) (ac_U (ej_out j)))).
  Proof.
    intros (j' & -> & HΘ & HG & He & Ht & [HN HU] & [HN' HU']) Hi Ho. simpl in Hi, Ho.
    injection Hi as Hi. injection Ho as Ho. destruct j' as [Θ' G' [Ai Ni Ui] e' t' [Ao No Uo]]. simpl in *. by subst.
  Qed.

  Lemma tr_concl_pat j J' A1 B : TrJ ΔN (JPat j) J' → jin J' = Some A1 → jout J' = Some B →
    J' = JPat (MkPJ (pj_theta j) (pj_scrut j) (pj_ty j) (MkAlCtx A1 (ac_N (pj_in j) ∪ ΔN) (ac_U (pj_in j))) (pj_pat j)
      (pj_t j) (MkAlCtx B (ac_N (pj_out j) ∪ ΔN) (ac_U (pj_out j)))).
  Proof.
    intros (j' & -> & HΘ & Hs & HG & Hp & Ht & [HN HU] & [HN' HU']) Hi Ho. simpl in Hi, Ho.
    injection Hi as Hi. injection Ho as Ho. destruct j' as [Θ' s' G' [Ai Ni Ui] p' t' [Ao No Uo]]. simpl in *. by subst.
  Qed.

  Lemma tr_root t t' : rtree_rel (TrLab ΔN) t t' → TrJ ΔN (tconcl t) (tconcl t').
  Proof. intros H. apply (rtree_rel_label _ _ _ H). Qed.

  (** ** Value premises: any allocation environment, the pending set
      extended *)

  Lemma val_transport k A1 Θ G Ac N U v lt Oc :
    TValid DD FD k → tconcl k = JExp (MkEJ Θ G (MkAlCtx Ac N U) (EVal v) lt Oc) → ac_N Oc = N → ac_U Oc = U →
    ∃ k', TValid DD FD k' ∧ rtree_rel (TrLab ΔN) k k' ∧
      tconcl k' = JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) (EVal v) lt (MkAlCtx A1 (N ∪ ΔN) U)).
  Proof.
    intros Hv Hc HN HU. destruct k as [lab ks]. unfold tconcl in Hc. simpl in Hc.
    destruct Oc as [Ao No Uo]. simpl in HN, HU. subst No Uo.
    set (j' := MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) (EVal v) lt (MkAlCtx A1 (N ∪ ΔN) U)).
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|Hs]].
    - simpl in Hc. injection Hc as ->. apply adequacy_Var in Hv as [Hr ->].
      exists (RNode (MkTLabel RVar (JExp j')) []). split_and!; [|..|done].
      + apply adequacy_Var. split; [|done]. destruct G as [Γ Σ C]. destruct v as [x|l]; simpl in Hr |- *; [|done].
        destruct Hr as (H1 & H2 & H3 & _). split_and!; try done; reflexivity.
      + apply rtree_rel_node. split; [|constructor]. split; [done|]. eexists. split; [done|].
        split_and!; done.
    - simpl in Hc. injection Hc as ->. apply adequacy_ConcLoc in Hv as [Hr ->].
      exists (RNode (MkTLabel RConcLoc (JExp j')) []). split_and!; [|..|done].
      + apply adequacy_ConcLoc. split; [|done]. destruct G as [Γ Σ C]. destruct v as [x|l]; simpl in Hr |- *; [done|].
        destruct Hr as (H1 & H2 & H3 & _). split_and!; try done; reflexivity.
      + apply rtree_rel_node. split; [|constructor]. split; [done|]. eexists. split; [done|].
        split_and!; done.
    - exfalso. repeat match goal with H : _ ∨ _ |- _ => destruct H as [H|H] end;
        repeat match goal with H : ∃ _, _ |- _ => destruct H end; subst; simpl in Hc; congruence.
  Qed.

  (** Every value premise of a node, transported. *)
  Lemma vals_transport (ks : list (rtree TLabel)) A1 :
    (∀ i k, ks !! i = Some k → TValid DD FD k ∧
       ∃ Θ G A N U v lt Oc, tconcl k = JExp (MkEJ Θ G (MkAlCtx A N U) (EVal v) lt Oc) ∧ ac_N Oc = N ∧ ac_U Oc = U) →
    ∃ ks', Forall2 (rtree_rel (TrLab ΔN)) ks ks' ∧ Forall (TValid DD FD) ks' ∧
      ∀ i k k' Θ G A N U v lt Oc, ks !! i = Some k → ks' !! i = Some k' →
        tconcl k = JExp (MkEJ Θ G (MkAlCtx A N U) (EVal v) lt Oc) →
        tconcl k' = JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) (EVal v) lt (MkAlCtx A1 (N ∪ ΔN) U)).
  Proof.
    intros H.
    destruct (list_witnesses (λ _ k k', TValid DD FD k' ∧ rtree_rel (TrLab ΔN) k k' ∧
      ∀ Θ G A N U v lt Oc, tconcl k = JExp (MkEJ Θ G (MkAlCtx A N U) (EVal v) lt Oc) →
        tconcl k' = JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) (EVal v) lt (MkAlCtx A1 (N ∪ ΔN) U))) ks)
      as (ks' & Hlen & Hks).
    { intros i k Hk. destruct (H i k Hk) as (Hv & Θ & G & A & N & U & v & lt & Oc & Hc & HN & HU).
      destruct (val_transport k A1 Θ G A N U v lt Oc Hv Hc HN HU) as (k' & Hv' & Hr & Hc').
      exists k'. split_and!; [done|done|]. intros Θ2 G2 A2 N2 U2 v2 lt2 Oc2 Hc2. rewrite Hc in Hc2.
      injection Hc2 as <- <- <- <- <- <- <- <-. done. }
    exists ks'. split_and!.
    - apply Forall2_same_length_lookup_2; [by rewrite Hlen|]. intros i k k' Hk Hk'. by apply (Hks i k k').
    - apply Forall_lookup_2. intros i k' Hk'. destruct (lookup_lt_is_Some_2 ks i) as [k Hk].
      { rewrite <-Hlen. by eapply lookup_lt_Some. }
      by apply (Hks i k k').
    - intros i k k' Θ G A N U v lt Oc Hk Hk' Hc. exact (proj2 (proj2 (Hks i k k' Hk Hk')) Θ G A N U v lt Oc Hc).
  Qed.

  Lemma obsat_tr Θ A A1 ρ o : obs_at DD Θ A1 ρ = obs_at DD Θ A ρ → ObsAt DD Θ A ρ o → ObsAt DD Θ A1 ρ o.
  Proof. intros H Ho. apply obs_at_spec. rewrite H. by apply obs_at_spec. Qed.

  (** ** The rules *)

  (** T-Var, T-Concrete-Loc. *)
  Lemma tr_value lab ks : TValid DD FD (RNode lab ks) → lrule lab = RVar ∨ lrule lab = RConcLoc → TGoal (RNode lab ks).
  Proof.
    intros Hv Hr A A' A1 Hin Hout _ _ _ _ _.
    assert (∃ j v, lconcl lab = JExp j ∧ ej_e j = EVal v ∧ AlCtxEq (ej_out j) (ej_in j)) as (j & v & Hj & He & Heq).
    { destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|Hs]].
      - pose proof Hv as Hv'. apply adequacy_Var in Hv' as [Hr' _].
        destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] t Ω']; try done. destruct Hr' as (_ & _ & _ & HO). by eexists _, _.
      - pose proof Hv as Hv'. apply adequacy_ConcLoc in Hv' as [Hr' _].
        destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] t Ω']; try done. destruct Hr' as (_ & _ & _ & HO). by eexists _, _.
      - exfalso. repeat match goal with H : _ ∨ _ |- _ => destruct H as [H|H] end;
          repeat match goal with H : ∃ _, _ |- _ => destruct H end; subst; simpl in Hr; discriminate. }
    destruct j as [Θ G [A0 N U] e t [A0' N' U']]. simpl in *. subst e. destruct Heq as (_ & HN & HU). simpl in HN, HU.
    destruct (val_transport (RNode lab ks) A1 Θ G A0 N U v t (MkAlCtx A0' N' U') Hv ltac:(unfold tconcl; simpl; by rewrite Hj) HN HU)
      as (k' & Hv' & Hrel & Hc').
    exists k', A1. split_and!; [done|done|by rewrite Hc'|by rewrite Hc'|].
    split; intros q Hq; [exfalso|done]. apply W_leaf in Hq; [|unfold leaf_rule; destruct Hr as [-> | ->]; simpl; tauto].
    unfold OwnWrite, own_block in Hq. destruct Hr as [Hr|Hr]; rewrite Hr in Hq; destruct Hq as (w & Hw & _);
      by apply not_elem_of_nil in Hw.
  Qed.

  (** T-App. *)
  Lemma tr_app ts xs ef Θ Γ Σ C A N U f locs args t A' N' U' ks :
    TValid DD FD (RNode (MkTLabel (RApp ts xs ef)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U')))) ks) →
    TGoal (RNode (MkTLabel (RApp ts xs ef)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U')))) ks).
  Proof.
    set (lab := MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U')))).
    intros Hv A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-. injection Hout as <-.
    simpl in Hs, Hag, Hav, HΔa.
    apply adequacy_App in Hv as (Hr & Hlen & Hks).
    assert (HMr : MustAgree DD (RNode lab ks) (loc_pos (lty_loc t))).
    { simpl. unfold OwnRead, own_block. simpl. by apply elem_of_list_singleton. }
    destruct (Hag _ HMr) as [Hρ _].
    destruct (vals_transport ks A1) as (ks' & Hrel & Hvs & Hc').
    { intros i k Hk. destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (Hvk & a & l' & _ & _ & Hp).
      apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & _ & _ & <- & <- & (_ & HN & HU)). simpl in HN, HU.
      split; [done|]. exists Θ, G0, Ac, N, U, v, (MkLTy (lty_ty a) l'), Oc. by split_and!. }
    pose proof (Forall2_length _ _ _ Hrel) as Hlen'.
    exists (RNode (MkTLabel (RApp ts xs ef)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A1 (N ∪ ΔN) U) (EApp f locs args) t (MkAlCtx A1 (N' ∪ ΔN) U')))) ks'), A1.
    split_and!; [|apply rtree_rel_node; split; [split; [done|]; eexists; split; [done|]; by split_and!|done]|done|done|].
    - apply adequacy_App. split_and!.
      + unfold Rule_App in Hr |- *. simpl in Hr |- *.
        destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        split_and!; try done.
        * set_solver.
        * by apply (obsat_tr Θ A).
        * intros πc Hπ Hne. destruct (H12 πc Hπ Hne) as (Ha & Hb & Hc). split_and!; try done.
          intros Lx [HLx|HLx]%elem_of_union; [by apply Hc|]. exfalso.
          destruct (TDelta_root lab ks _ HΔ HLx) as (_ & Ho & _). apply Ho. simpl. by exists πc.
        * intros x. rewrite !elem_of_union, H14. split.
          -- intros [[Hx Hn]|Hx]; [split; [by left|done]|]. split; [by right|]. intros Hf.
             destruct (TDelta_root lab ks x HΔ Hx) as (Hs' & _). by apply Hs'.
          -- intros [[Hx|Hx] Hn]; [left; by split|by right].
      + by rewrite <-Hlen'.
      + intros i v k' Hvi Hk'. split; [by eapply Forall_lookup_1|].
        destruct (lookup_lt_is_Some_2 ks i) as [k Hk]; [rewrite Hlen; by eapply lookup_lt_Some|].
        destruct (Hks i v k Hvi Hk) as (_ & a & l' & Ha & Hl' & Hp). exists a, l'. split_and!; [done|done|].
        apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & _ & <- & <- & _).
        rewrite (Hc' i k k' _ _ _ _ _ _ _ _ Hk Hk' Hc). apply ExpPrem_intro; try done; reflexivity.
    - split; intros q Hq; [exfalso|done]. apply W_leaf in Hq; [|unfold leaf_rule; simpl; tauto].
      destruct Hq as (w & Hw & _). apply elem_of_list_singleton in Hw. discriminate.
  Qed.

  (** T-DataConstructor. *)
  Lemma tr_data τs Ls Ls' Θ Γ Σ C A N U K l args t A' N' U' ks :
    TValid DD FD (RNode (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')))) ks) →
    TGoal (RNode (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')))) ks).
  Proof.
    set (lab := MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')))).
    intros Hv A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-. injection Hout as <-.
    simpl in Hs, Hag, Hav, HΔa.
    apply adequacy_Data in Hv as (Hr & Hlen & Hks).
    assert (Hown : own_block DD lab = [BRead (loc_pos l); BWrite (desc_set DD Θ (loc_pos l))]) by done.
    assert (HMr : MustAgree DD (RNode lab ks) (loc_pos l)).
    { simpl. unfold OwnRead. rewrite Hown. apply elem_of_cons. by left. }
    destruct (Hag _ HMr) as [Hρ _].
    unfold Rule_Data in Hr. simpl in Hr.
    destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20).
    set (m := num_factored τs (lty_ty t)) in *.
    (* the descendant update at [A₁] is defined: [A₁] observes [A]'s location at the destination *)
    assert (Hobs : ∃ l', ObsAt DD Θ A1 (loc_pos l) (OLoc l')).
    { destruct (Nat.eq_dec (length args - m) 0) as [Hg|Hg].
      - destruct (H15 Hg) as (a & _ & Ho & _). eexists. by apply (obsat_tr Θ A).
      - destruct (H14 ltac:(lia)) as (a & _ & Ho). eexists. by apply (obsat_tr Θ A). }
    destruct Hobs as [l' Hobs]. destruct (desc_defined (Θ := Θ) A1 _ _ (loc_atom l) _ Hobs) as [A1d Hd1].
    destruct (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) as [Ad|] eqn:Hd; [|done].
    simpl in H18.
    destruct (vals_transport ks A1) as (ks' & Hrel & Hvs & Hc').
    { intros i k Hk. destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (Hvk & Hi1 & Hi2). split; [done|].
      destruct (decide (i < m)) as [Hi|Hi].
      - destruct (Hi1 Hi) as (τj & _ & Hp).
        apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & _ & _ & <- & <- & (_ & HN & HU)). simpl in HN, HU.
        by eexists Θ, G0, Ac, N, U, v, _, Oc.
      - destruct (Hi2 ltac:(lia)) as (a & _ & Hp).
        apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & _ & _ & <- & <- & (_ & HN & HU)). simpl in HN, HU.
        by eexists Θ, G0, Ac, N, U, v, _, Oc. }
    pose proof (Forall2_length _ _ _ Hrel) as Hlen'.
    exists (RNode (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A1 (N ∪ ΔN) U) (EData K l args) t (MkAlCtx A1d (N' ∪ ΔN) U')))) ks'), A1d.
    split_and!; [|apply rtree_rel_node; split; [split; [done|]; eexists; split; [done|]; by split_and!|done]|done|done|].
    - apply adequacy_Data. split_and!.
      + unfold Rule_Data. simpl. fold m. split_and!; try done.
        * set_solver.
        * intros jj a Hj1 Hj2 Ha. apply elem_of_union. left. by apply (H12 jj a).
        * intros π' Lx Hπ Hne [HLx|HLx]%elem_of_union; [by apply H13|]. exfalso.
          destruct (TDelta_root lab ks _ HΔ HLx) as (_ & Ho & _). apply Ho. simpl. by exists π'.
        * intros Hp. destruct (H14 Hp) as (a & Ha & Ho). exists a. split; [done|]. by apply (obsat_tr Θ A).
        * intros Hp. destruct (H15 Hp) as (a & Ha & Ho & Hm). exists a. split_and!; [done|by apply (obsat_tr Θ A)|set_solver].
        * by rewrite Hd1.
        * intros x. rewrite !elem_of_union, H19. split.
          -- intros [(Hx & H1' & H2' & H3')|Hx]; [split_and!; [by left|done|done|done]|].
             destruct (TDelta_root lab ks x HΔ Hx) as (Hsub & _). simpl in Hsub.
             split_and!; [by right|intros ->; apply Hsub; by left|intros a Ha ->; apply Hsub; right; left; by exists a|].
             intros Hf. apply Hsub. by right; right.
          -- intros [[Hx|Hx] Hn]; [left; done|by right].
      + by rewrite <-Hlen'.
      + intros i v k' Hvi Hk'.
        destruct (lookup_lt_is_Some_2 ks i) as [k Hk]; [rewrite Hlen; by eapply lookup_lt_Some|].
        destruct (Hks i v k Hvi Hk) as (_ & Hi1 & Hi2). split_and!; [by eapply Forall_lookup_1| |].
        * intros Hi. destruct (Hi1 Hi) as (τj & Hτj & Hp). exists τj. split; [done|].
          apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & _ & <- & <- & _).
          rewrite (Hc' i k k' _ _ _ _ _ _ _ _ Hk Hk' Hc). apply ExpPrem_intro; try done; reflexivity.
        * intros Hi. destruct (Hi2 Hi) as (a & Ha & Hp). exists a. split; [done|].
          apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & _ & <- & <- & _).
          rewrite (Hc' i k k' _ _ _ _ _ _ _ _ Hk Hk' Hc). apply ExpPrem_intro; try done; reflexivity.
    - assert (HW : ∀ q, W DD (RNode lab ks) q ↔ desc_set DD Θ (loc_pos l) q = true).
      { intros q. rewrite W_leaf by (unfold leaf_rule; simpl; tauto). split.
        - by apply (OwnWrite_two_l DD lab (loc_pos l)).
        - by apply (OwnWrite_two_r DD lab (loc_pos l)). }
      change (judg_theta (tconcl (RNode lab ks))) with Θ. split; intros q Hq.
      + apply HW in Hq. rewrite (desc_own A1 (loc_pos l) (loc_atom l) A1d q Hd1 Hq).
        rewrite <-(obs_proper _ _ _ q H18). by rewrite (desc_own A (loc_pos l) (loc_atom l) Ad q Hd Hq).
      + assert (Hq' : desc_set DD Θ (loc_pos l) q = false) by (apply not_true_iff_false; by rewrite <-HW).
        by rewrite (desc_off A1 (loc_pos l) (loc_atom l) A1d q Hd1 Hq').
  Qed.

  (** ** The [letloc] rules: one rule-local update, then the continuation *)

  Lemma prefix_mustagree lab k ρ0 (w : Pos → bool) q :
    prefix_rule (rule_name (lrule lab)) → own_block DD lab = [BRead ρ0; BWrite w] →
    MustAgree DD k q → w q = false → MustAgree DD (RNode lab [k]) q.
  Proof.
    intros Hp Hb HM Hw. assert (Hn : ¬ OwnWrite DD lab q).
    { intros Ho. rewrite (OwnWrite_two_l DD lab ρ0 w q Hb Ho) in Hw. discriminate. }
    simpl. unfold prefix_rule in Hp.
    destruct Hp as [Hr|[Hr|[Hr|Hr]]]; rewrite Hr; right; (split; [by exists (MustAgree DD k)|done]).
  Qed.

  Lemma prefix_ownread lab k ρ0 w : prefix_rule (rule_name (lrule lab)) → own_block DD lab = [BRead ρ0; BWrite w] →
    MustAgree DD (RNode lab [k]) ρ0.
  Proof.
    intros Hp Hb. simpl. unfold prefix_rule in Hp.
    destruct Hp as [Hr|[Hr|[Hr|Hr]]]; rewrite Hr; left; unfold OwnRead; rewrite Hb; apply elem_of_cons; by left.
  Qed.

  Section prefix.
    Context (Θ : Theta) (Rw : Region) (L : Atom) (upd : AEnv → option AEnv) (w : Pos → bool).
    Context (Hown : ∀ X X' q, upd X = Some X' → w q = true → obs_at DD Θ X' q = Some (OLoc (MkLoc L q))).
    Context (Hoff : ∀ X X' q, upd X = Some X' → w q = false → obs_at DD Θ X' q = obs_at DD Θ X q).
    Context (Hkey : ∀ X X' R, upd X = Some X' → is_Some (X' !! R) ↔ R = Rw ∨ is_Some (X !! R)).

    (** The continuation's agreement and avoidance. *)
    Lemma prefix_hyps lab k ρ0 A A1 Ac Ac0 A1c bs bsk :
      prefix_rule (rule_name (lrule lab)) → own_block DD lab = [BRead ρ0; BWrite w] →
      upd A = Some Ac0 → AEnvEq Ac0 Ac → upd A1 = Some A1c → bsk ⊆ bs →
      Agree DD Θ (MustAgree DD (RNode lab [k])) A A1 → TAvoid DD Θ A A1 bs →
      Agree DD Θ (MustAgree DD k) Ac A1c ∧ TAvoid DD Θ Ac A1c bsk.
    Proof.
      intros Hp Hb Hu Heq Hu1 Hbs Hag Hav.
      assert (Hon : ∀ q, w q = true → obs_at DD Θ A1c q = obs_at DD Θ Ac q ∧ is_Some (obs_at DD Θ Ac q)).
      { intros q Hq. rewrite <-(obs_proper _ _ _ q Heq), (Hown _ _ q Hu Hq), (Hown _ _ q Hu1 Hq). split; [done|by eexists]. }
      assert (Hof : ∀ q, w q = false → obs_at DD Θ Ac q = obs_at DD Θ A q ∧ obs_at DD Θ A1c q = obs_at DD Θ A1 q).
      { intros q Hq. rewrite <-(obs_proper _ _ _ q Heq). split; by apply Hoff. }
      split.
      - apply (step_agree DD Θ w _ (MustAgree DD (RNode lab [k])) A A1 Ac A1c Hon Hof); [|done]. intros q HM Hq. by apply (prefix_mustagree lab k ρ0 w).
      - apply (TAvoid_mono DD Θ Ac A1c bs bsk Hbs).
        apply (step_avoid DD Θ w A A1 Ac A1c bs); [intros q Hq; by apply Hon|done| |done].
        intros R HR HN. split.
        + apply (Hkey A1 A1c R Hu1) in HR as [->|HR]; [|done]. exfalso.
          assert (Hs : is_Some (Ac0 !! Rw)) by (apply (Hkey A Ac0 Rw Hu); by left).
          apply (AEnvEq_dom _ _ Rw Heq) in Hs. rewrite HN in Hs. by destruct Hs.
        + apply eq_None_not_Some. intros HA. assert (Hs : is_Some (Ac0 !! R)) by (apply (Hkey A Ac0 R Hu); by right).
          apply (AEnvEq_dom _ _ R Heq) in Hs. rewrite HN in Hs. by destruct Hs.
    Qed.

    (** The output: the update's own write set, then the continuation's
        [W]. *)
    Lemma prefix_out lab k ρ0 A A' A1 Ac Ac0 Ak A1c B :
      prefix_rule (rule_name (lrule lab)) → own_block DD lab = [BRead ρ0; BWrite w] →
      TValid DD FD k → ClauseComplete k → jin (tconcl k) = Some Ac → jout (tconcl k) = Some Ak →
      judg_theta (tconcl k) = Θ → AEnvEq A' Ak →
      upd A = Some Ac0 → AEnvEq Ac0 Ac → upd A1 = Some A1c →
      TOut DD Θ (W DD k) Ak A1c B → TOut DD Θ (W DD (RNode lab [k])) A' A1 B.
    Proof.
      intros Hp Hb Hvk Hcc Hi Ho Hth HA' Hu Heq Hu1 HT.
      destruct (traces_nonempty (FD := FD) k Hvk Hcc (ExpClause_of_jin _ _ Hi)) as [tr Htr].
      apply (step_out DD Θ w (W DD k) _ A' A1 Ac Ak A1c B); [| | | | |done].
      - intros q. rewrite (W_prefix DD lab k q Hp (ex_intro _ tr Htr)).
        split; intros [H|H]; [left; by apply (OwnWrite_two_l DD lab ρ0 w)|by right|left; by apply (OwnWrite_two_r DD lab ρ0 w)|by right].
      - intros q Hq. by rewrite <-(obs_proper _ _ _ q Heq), (Hown _ _ q Hu Hq), (Hown _ _ q Hu1 Hq).
      - intros q Hq. by apply (Hoff _ _ q Hu1).
      - intros q Hq. rewrite <-Hth. by apply (not_W_silent (FD := FD) k).
      - intros q. symmetry. by apply obs_proper.
    Qed.
  End prefix.

  Lemma key_insert (X : AEnv) R s R' : is_Some (<[R := s]> X !! R') ↔ R' = R ∨ is_Some (X !! R').
  Proof. rewrite lookup_insert_is_Some'. naive_solver. Qed.

  Lemma start_key Θ X X' R L R' : a_start DD Θ X R L = Some X' → is_Some (X' !! R') ↔ R' = R ∨ is_Some (X !! R').
  Proof. intros (τR & _ & ->)%a_start_Some. apply key_insert. Qed.

  Lemma desc_key Θ X X' R π L R' : a_desc DD Θ X R π L = Some X' → is_Some (X' !! R') ↔ R' = R ∨ is_Some (X !! R').
  Proof. intros (τR & f & _ & _ & _ & ->)%a_desc_Some. apply key_insert. Qed.

  Lemma point_key Θ X X' R π L R' : a_point DD Θ X R π L = Some X' → is_Some (X' !! R') ↔ R' = R ∨ is_Some (X !! R').
  Proof. intros (τR & f & _ & _ & _ & ->)%a_point_Some. apply key_insert. Qed.

  Lemma point_own' Θ X X' ρ L q : a_point DD Θ X (pos_region ρ) (pos_path ρ) L = Some X' → bool_decide (q = ρ) = true →
    obs_at DD Θ X' q = Some (OLoc (MkLoc L q)).
  Proof. intros H Hq. apply bool_decide_eq_true in Hq as ->. rewrite <-(Pos_eta ρ). by apply (point_own X). Qed.

  Lemma point_off' Θ X X' ρ L q : a_point DD Θ X (pos_region ρ) (pos_path ρ) L = Some X' → bool_decide (q = ρ) = false →
    obs_at DD Θ X' q = obs_at DD Θ X q.
  Proof. intros H Hq. apply bool_decide_eq_false in Hq. apply (point_off X _ _ L X' q H). by rewrite Pos_eta. Qed.

  Lemma TrCtx_out A' N' U' B Oc : AlCtxEq (MkAlCtx A' N' U') Oc →
    AlCtxEq (MkAlCtx B (N' ∪ ΔN) U') (MkAlCtx B (ac_N Oc ∪ ΔN) (ac_U Oc)).
  Proof. intros (_ & HN & HU). simpl in HN, HU. split_and!; simpl; [reflexivity|by rewrite HN|done]. Qed.

  (** T-LetLoc-Start. *)
  Lemma tr_start Θ Γ Σ C A N U l R τ e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel RStart
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t (MkAlCtx A' N' U')))) [k]) →
    ClauseComplete k → TGoal k →
    TGoal (RNode (MkTLabel RStart
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    set (lab := MkTLabel RStart (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t (MkAlCtx A' N' U')))).
    intros Hv Hcc IH A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-. injection Hout as <-.
    simpl in Hs, Hag, Hav, HΔa.
    pose proof Hv as Hv'. apply adequacy_Start in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hpos & Hobs & HΘ & Hfr & HlN' & Hne).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & HNc & <- & HO).
    destruct (a_start DD Θ A R (loc_atom l)) as [Ac0|] eqn:Hu; [|done]. simpl in HAc.
    destruct (start_defined (DD := DD) (Θ := Θ) A1 R (loc_atom l) τ HΘ) as [A1c Hu1].
    assert (Hb : own_block DD lab = [BRead (MkPos R []); BWrite (region_set DD Θ R)]) by done.
    assert (Hpr : prefix_rule (rule_name (lrule lab))) by (unfold prefix_rule; simpl; tauto).
    pose proof (λ X X' q H Hq, start_own (DD := DD) (Θ := Θ) X R (loc_atom l) X' q H Hq) as Hown.
    pose proof (λ X X' q H Hq, start_off (DD := DD) (Θ := Θ) X R (loc_atom l) X' q H Hq) as Hoff.
    pose proof (λ X X' R' H, start_key Θ X X' R (loc_atom l) R' H) as Hkey.
    destruct (prefix_hyps Θ R (loc_atom l) (λ X, a_start DD Θ X R (loc_atom l)) (region_set DD Θ R) Hown Hoff Hkey
      lab k (MkPos R []) A A1 Ac Ac0 A1c (NAtom (loc_atom l) :: expr_binders e) (expr_binders e) Hpr Hb Hu HAc Hu1
      ltac:(set_solver) Hag Hav) as [Hagk Havk].
    assert (Hik : jin (tconcl k) = Some Ac) by (by rewrite Hc).
    assert (Hok : jout (tconcl k) = Some (ac_A Oc)) by (by rewrite Hc).
    assert (Hthk : judg_theta (tconcl k) = Θ) by (by rewrite Hc).
    destruct (IH Ac (ac_A Oc) A1c Hik Hok) as (k' & B & Hvk' & Hrel & Hi' & Ho' & HT).
    { rewrite Hthk. by apply (AOfSort_start A1 R (loc_atom l)). }
    { by rewrite Hthk. }
    { by rewrite Hthk, Hc. }
    { by apply (TDelta_child lab [k] 0 k). }
    { rewrite Hc. simpl. apply (DAvoid_mono ΔN (NAtom (loc_atom l) :: expr_binders e)); [set_solver|done]. }
    rewrite Hthk in HT.
    assert (Hc' := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
    simpl in Hc'.
    exists (RNode (MkTLabel RStart (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A1 (N ∪ ΔN) U) (ELetLoc l (LStart R τ) e) t
      (MkAlCtx B (N' ∪ ΔN) U')))) [k']), B.
    split_and!; [|apply rtree_rel_node; split; [split; [done|]; eexists; split; [done|]; by split_and!|by constructor]|done|done|].
    - apply adequacy_Start. split.
      + split_and!; try done.
        * apply (obsat_tr Θ A); [apply (Hag _ (prefix_ownread lab k _ _ Hpr Hb))|done].
        * apply (FreshCtx_transport DD Θ _ _ A N U A1 ΔN (NAtom (loc_atom l) :: expr_binders e)); try done. set_solver.
        * apply not_elem_of_union. split; [done|]. intros Hl. by apply (DAvoid_atom ΔN _ l l HΔa ltac:(set_solver) Hl).
      + exists k'. split_and!; [done|done|]. rewrite Hc'. apply ExpPrem_intro; [done|by rewrite Hu1| |done|by apply (TrCtx_out A')].
        intros x. rewrite !elem_of_union, HNc. tauto.
    - apply (prefix_out Θ (loc_atom l) (λ X, a_start DD Θ X R (loc_atom l)) (region_set DD Θ R) Hown Hoff
        lab k (MkPos R []) A A' A1 Ac Ac0 (ac_A Oc) A1c B Hpr Hb Hvk Hcc Hik Hok Hthk); [|done|done|done|done].
      by destruct HO as (HA' & _).
  Qed.

  (** T-LetLoc-Advance-Tags. *)
  Lemma tr_tags τs L0 Θ Γ Σ C A N U l l' K e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel (RTags τs L0)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t (MkAlCtx A' N' U')))) [k]) →
    ClauseComplete k → TGoal k →
    TGoal (RNode (MkTLabel (RTags τs L0)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    set (lab := MkTLabel (RTags τs L0)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t (MkAlCtx A' N' U')))).
    intros Hv Hcc IH A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-. injection Hout as <-.
    simpl in Hs, Hag, Hav, HΔa.
    pose proof Hv as Hv'. apply adequacy_Tags in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hpos & Hobs & Hl'N & Hch & HCR & Hπ & Hfr & HlN' & Hne).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & HNc & <- & HO).
    set (ρ := loc_pos l) in *.
    assert (Hb : own_block DD lab = [BRead ρ; BWrite (desc_set DD Θ ρ)]) by done.
    assert (Hpr : prefix_rule (rule_name (lrule lab))) by (unfold prefix_rule; simpl; tauto).
    assert (Hobs1 : ObsAt DD Θ A1 ρ (OLoc l')) by (apply (obsat_tr Θ A); [apply (Hag _ (prefix_ownread lab k _ _ Hpr Hb))|done]).
    destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) as [Ac0|] eqn:Hu; [|done]. simpl in HAc.
    destruct (desc_defined (Θ := Θ) A1 _ _ (loc_atom l) _ Hobs1) as [A1c Hu1].
    pose proof (λ X X' q H Hq, desc_own (DD := DD) (Θ := Θ) X ρ (loc_atom l) X' q H Hq) as Hown.
    pose proof (λ X X' q H Hq, desc_off (DD := DD) (Θ := Θ) X ρ (loc_atom l) X' q H Hq) as Hoff.
    pose proof (λ X X' R' H, desc_key Θ X X' (pos_region ρ) (pos_path ρ) (loc_atom l) R' H) as Hkey.
    destruct (prefix_hyps Θ (pos_region ρ) (loc_atom l) (λ X, a_desc DD Θ X (pos_region ρ) (pos_path ρ) (loc_atom l))
      (desc_set DD Θ ρ) Hown Hoff Hkey lab k ρ A A1 Ac Ac0 A1c (NAtom (loc_atom l) :: expr_binders e) (expr_binders e)
      Hpr Hb Hu HAc Hu1 ltac:(set_solver) Hag Hav) as [Hagk Havk].
    assert (Hik : jin (tconcl k) = Some Ac) by (by rewrite Hc).
    assert (Hok : jout (tconcl k) = Some (ac_A Oc)) by (by rewrite Hc).
    assert (Hthk : judg_theta (tconcl k) = Θ) by (by rewrite Hc).
    destruct (IH Ac (ac_A Oc) A1c Hik Hok) as (k' & B & Hvk' & Hrel & Hi' & Ho' & HT).
    { rewrite Hthk. by apply (AOfSort_desc A1 (pos_region ρ) (pos_path ρ) (loc_atom l)). }
    { by rewrite Hthk. }
    { by rewrite Hthk, Hc. }
    { by apply (TDelta_child lab [k] 0 k). }
    { rewrite Hc. simpl. apply (DAvoid_mono ΔN (NAtom (loc_atom l) :: expr_binders e)); [set_solver|done]. }
    rewrite Hthk in HT.
    assert (Hc' := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
    simpl in Hc'.
    exists (RNode (MkTLabel (RTags τs L0) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A1 (N ∪ ΔN) U) (ELetLoc l (LAdvTags l' K) e) t
      (MkAlCtx B (N' ∪ ΔN) U')))) [k']), B.
    split_and!; [|apply rtree_rel_node; split; [split; [done|]; eexists; split; [done|]; by split_and!|by constructor]|done|done|].
    - apply adequacy_Tags. split.
      + split_and!; try done.
        * set_solver.
        * intros κ π' Lx Hκ [HLx|HLx]%elem_of_union; [by apply (Hπ κ π' Lx)|]. exfalso.
          destruct (TDelta_root lab [k] _ HΔ HLx) as (_ & Ho & _). apply Ho. simpl. by exists κ, π'.
        * apply (FreshCtx_transport DD Θ _ _ A N U A1 ΔN (NAtom (loc_atom l) :: expr_binders e)); try done. set_solver.
        * apply not_elem_of_union. split; [done|]. intros Hl. by apply (DAvoid_atom ΔN _ l l HΔa ltac:(set_solver) Hl).
      + exists k'. split_and!; [done|done|]. rewrite Hc'. apply ExpPrem_intro; [done|by fold ρ; rewrite Hu1| |done|by apply (TrCtx_out A')].
        intros x. rewrite elem_of_union, HNc, elem_of_union. split.
        * intros [[[Hx|Hx] Hn]|Hx]; [split; [by left; left|done]|split; [by right|done]|].
          destruct (TDelta_root lab [k] x HΔ Hx) as (Hsub & _). split; [by left; right|]. intros Hf. by apply Hsub.
        * intros [[[Hx|Hx]|Hx] Hn]; [left; split; [by left|done]|by right|left; split; [by right|done]].
    - apply (prefix_out Θ (loc_atom l) (λ X, a_desc DD Θ X (pos_region ρ) (pos_path ρ) (loc_atom l)) (desc_set DD Θ ρ)
        Hown Hoff lab k ρ A A' A1 Ac Ac0 (ac_A Oc) A1c B Hpr Hb Hvk Hcc Hik Hok Hthk); [|done|done|done|done].
      by destruct HO as (HA' & _).
  Qed.

  (** T-LetLoc-Advance-Field. *)
  Lemma tr_field Θ Γ Σ C A N U l l' K jj t0 e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel RField
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t (MkAlCtx A' N' U')))) [k]) →
    ClauseComplete k → TGoal k →
    TGoal (RNode (MkTLabel RField
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    set (lab := MkTLabel RField
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t (MkAlCtx A' N' U')))).
    intros Hv Hcc IH A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-. injection Hout as <-.
    simpl in Hs, Hag, Hav, HΔa.
    pose proof Hv as Hv'. apply adequacy_Field in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hpos & Hpt0 & Hobs & Hl'N & Ht0S & Ht0U & HTF & Hch & Hfr & HlN' & Hne).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & <- & <- & HO).
    set (ρ := loc_pos l) in *.
    assert (Hb : own_block DD lab = [BRead ρ; BWrite (λ q, bool_decide (q = ρ))]) by done.
    assert (Hpr : prefix_rule (rule_name (lrule lab))) by (unfold prefix_rule; simpl; tauto).
    assert (Hobs1 : ObsAt DD Θ A1 ρ (OLoc l')) by (apply (obsat_tr Θ A); [apply (Hag _ (prefix_ownread lab k _ _ Hpr Hb))|done]).
    destruct (a_point DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) as [Ac0|] eqn:Hu; [|done]. simpl in HAc.
    destruct (point_defined (Θ := Θ) A1 _ _ (loc_atom l) _ Hobs1) as [A1c Hu1].
    pose proof (λ X X' q H Hq, point_own' Θ X X' ρ (loc_atom l) q H Hq) as Hown.
    pose proof (λ X X' q H Hq, point_off' Θ X X' ρ (loc_atom l) q H Hq) as Hoff.
    pose proof (λ X X' R' H, point_key Θ X X' (pos_region ρ) (pos_path ρ) (loc_atom l) R' H) as Hkey.
    destruct (prefix_hyps Θ (pos_region ρ) (loc_atom l) (λ X, a_point DD Θ X (pos_region ρ) (pos_path ρ) (loc_atom l))
      (λ q, bool_decide (q = ρ)) Hown Hoff Hkey lab k ρ A A1 Ac Ac0 A1c (NAtom (loc_atom l) :: expr_binders e) (expr_binders e)
      Hpr Hb Hu HAc Hu1 ltac:(set_solver) Hag Hav) as [Hagk Havk].
    assert (Hik : jin (tconcl k) = Some Ac) by (by rewrite Hc).
    assert (Hok : jout (tconcl k) = Some (ac_A Oc)) by (by rewrite Hc).
    assert (Hthk : judg_theta (tconcl k) = Θ) by (by rewrite Hc).
    destruct (IH Ac (ac_A Oc) A1c Hik Hok) as (k' & B & Hvk' & Hrel & Hi' & Ho' & HT).
    { rewrite Hthk. by apply (AOfSort_point A1 (pos_region ρ) (pos_path ρ) (loc_atom l)). }
    { by rewrite Hthk. }
    { by rewrite Hthk, Hc. }
    { by apply (TDelta_child lab [k] 0 k). }
    { rewrite Hc. simpl. apply (DAvoid_mono ΔN (NAtom (loc_atom l) :: expr_binders e)); [set_solver|done]. }
    rewrite Hthk in HT.
    assert (Hc' := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
    simpl in Hc'.
    exists (RNode (MkTLabel RField (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A1 (N ∪ ΔN) U) (ELetLoc l (LAdvField l' K jj t0) e) t
      (MkAlCtx B (N' ∪ ΔN) U')))) [k']), B.
    split_and!; [|apply rtree_rel_node; split; [split; [done|]; eexists; split; [done|]; by split_and!|by constructor]|done|done|].
    - apply adequacy_Field. split.
      + split_and!; try done.
        * set_solver.
        * apply (FreshCtx_transport DD Θ _ _ A N U A1 ΔN (NAtom (loc_atom l) :: expr_binders e)); try done. set_solver.
        * apply not_elem_of_union. split; [done|]. intros Hl. by apply (DAvoid_atom ΔN _ l l HΔa ltac:(set_solver) Hl).
      + exists k'. split_and!; [done|done|]. rewrite Hc'. apply ExpPrem_intro; [done|by fold ρ; rewrite Hu1| |done|by apply (TrCtx_out A')].
        apply leibniz_equiv. set_solver.
    - apply (prefix_out Θ (loc_atom l) (λ X, a_point DD Θ X (pos_region ρ) (pos_path ρ) (loc_atom l)) (λ q, bool_decide (q = ρ))
        Hown Hoff lab k ρ A A' A1 Ac Ac0 (ac_A Oc) A1c B Hpr Hb Hvk Hcc Hik Hok Hthk); [|done|done|done|done].
      by destruct HO as (HA' & _).
  Qed.

  (** T-LetLoc-After. *)
  Lemma tr_after Θ Γ Σ C A N U l t' e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel RAfter
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t (MkAlCtx A' N' U')))) [k]) →
    ClauseComplete k → TGoal k →
    TGoal (RNode (MkTLabel RAfter
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    set (lab := MkTLabel RAfter
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t (MkAlCtx A' N' U')))).
    intros Hv Hcc IH A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-. injection Hout as <-.
    simpl in Hs, Hag, Hav, HΔa.
    pose proof Hv as Hv'. apply adequacy_After in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hpos & Hobs & HS' & HTy & HU' & HnN & Hroot & Hdesc & Hfr & HlN' & Hne).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & HNc & <- & HO).
    set (ρ := loc_pos l) in *.
    assert (Hb : own_block DD lab = [BRead ρ; BWrite (desc_set DD Θ ρ)]) by done.
    assert (Hpr : prefix_rule (rule_name (lrule lab))) by (unfold prefix_rule; simpl; tauto).
    assert (Hobs1 : ObsAt DD Θ A1 ρ (OLoc (lty_loc t'))).
    { apply (obsat_tr Θ A); [apply (Hag _ (prefix_ownread lab k _ _ Hpr Hb))|done]. }
    destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) as [Ac0|] eqn:Hu; [|done]. simpl in HAc.
    destruct (desc_defined (Θ := Θ) A1 _ _ (loc_atom l) _ Hobs1) as [A1c Hu1].
    pose proof (λ X X' q H Hq, desc_own (DD := DD) (Θ := Θ) X ρ (loc_atom l) X' q H Hq) as Hown.
    pose proof (λ X X' q H Hq, desc_off (DD := DD) (Θ := Θ) X ρ (loc_atom l) X' q H Hq) as Hoff.
    pose proof (λ X X' R' H, desc_key Θ X X' (pos_region ρ) (pos_path ρ) (loc_atom l) R' H) as Hkey.
    destruct (prefix_hyps Θ (pos_region ρ) (loc_atom l) (λ X, a_desc DD Θ X (pos_region ρ) (pos_path ρ) (loc_atom l))
      (desc_set DD Θ ρ) Hown Hoff Hkey lab k ρ A A1 Ac Ac0 A1c (NAtom (loc_atom l) :: expr_binders e) (expr_binders e)
      Hpr Hb Hu HAc Hu1 ltac:(set_solver) Hag Hav) as [Hagk Havk].
    assert (Hik : jin (tconcl k) = Some Ac) by (by rewrite Hc).
    assert (Hok : jout (tconcl k) = Some (ac_A Oc)) by (by rewrite Hc).
    assert (Hthk : judg_theta (tconcl k) = Θ) by (by rewrite Hc).
    destruct (IH Ac (ac_A Oc) A1c Hik Hok) as (k' & B & Hvk' & Hrel & Hi' & Ho' & HT).
    { rewrite Hthk. by apply (AOfSort_desc A1 (pos_region ρ) (pos_path ρ) (loc_atom l)). }
    { by rewrite Hthk. }
    { by rewrite Hthk, Hc. }
    { by apply (TDelta_child lab [k] 0 k). }
    { rewrite Hc. simpl. apply (DAvoid_mono ΔN (NAtom (loc_atom l) :: expr_binders e)); [set_solver|done]. }
    rewrite Hthk in HT.
    assert (Hc' := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
    simpl in Hc'.
    exists (RNode (MkTLabel RAfter (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A1 (N ∪ ΔN) U) (ELetLoc l (LAfter t') e) t
      (MkAlCtx B (N' ∪ ΔN) U')))) [k']), B.
    split_and!; [|apply rtree_rel_node; split; [split; [done|]; eexists; split; [done|]; by split_and!|by constructor]|done|done|].
    - apply adequacy_After. split.
      + split_and!; try done.
        * apply not_elem_of_union. split; [done|]. intros Hx.
          destruct (TDelta_root lab [k] _ HΔ Hx) as (_ & _ & Ha). by apply Ha.
        * intros Hn. destruct (Hroot Hn) as [Lx HLx]. exists Lx. set_solver.
        * intros πc Lx Hπ Hnc [HLx|HLx]%elem_of_union; [by apply (Hdesc πc Lx)|].
          destruct (TDelta_root lab [k] _ HΔ HLx) as (_ & Ho & _). apply Ho. simpl. by exists πc.
        * apply (FreshCtx_transport DD Θ _ _ A N U A1 ΔN (NAtom (loc_atom l) :: expr_binders e)); try done. set_solver.
        * apply not_elem_of_union. split; [done|]. intros Hl. by apply (DAvoid_atom ΔN _ l l HΔa ltac:(set_solver) Hl).
      + exists k'. split_and!; [done|done|]. rewrite Hc'. apply ExpPrem_intro; [done|by fold ρ; rewrite Hu1| |done|by apply (TrCtx_out A')].
        intros x. rewrite !elem_of_union, HNc. tauto.
    - apply (prefix_out Θ (loc_atom l) (λ X, a_desc DD Θ X (pos_region ρ) (pos_path ρ) (loc_atom l)) (desc_set DD Θ ρ)
        Hown Hoff lab k ρ A A' A1 Ac Ac0 (ac_A Oc) A1c B Hpr Hb Hvk Hcc Hik Hok Hthk); [|done|done|done|done].
      by destruct HO as (HA' & _).
  Qed.

  (** T-Pattern. *)
  Lemma tr_pattern Θ s Γ Σ C A N U K bs e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel RPattern
      (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) (PClause K bs e) t (MkAlCtx A' N' U')))) [k]) →
    TGoal k →
    TGoal (RNode (MkTLabel RPattern
      (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) (PClause K bs e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    set (lab := MkTLabel RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) (PClause K bs e) t (MkAlCtx A' N' U')))).
    intros Hv IH A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-. injection Hout as <-.
    simpl in Hs, Hag, Hav, HΔa.
    pose proof Hv as Hv'. apply adequacy_Pattern in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hct & Hfr & Hnd & Hndv & Hne & Hpos).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & <- & <- & HO).
    set (pbs := mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs) ++ expr_binders e) in *.
    assert (Hbs : expr_binders e ⊆ pbs) by (unfold pbs; set_solver).
    assert (Hik : jin (tconcl k) = Some Ac) by (by rewrite Hc).
    assert (Hok : jout (tconcl k) = Some (ac_A Oc)) by (by rewrite Hc).
    assert (Hthk : judg_theta (tconcl k) = Θ) by (by rewrite Hc).
    destruct (IH Ac (ac_A Oc) A1 Hik Hok) as (k' & B & Hvk' & Hrel & Hi' & Ho' & HT).
    { by rewrite Hthk. }
    { rewrite Hthk. apply (Agree_proper DD Θ (MustAgree DD k) A Ac A1 A1 HAc); [reflexivity|].
      apply (Agree_mono DD Θ (MustAgree DD (RNode lab [k]))); [|done]. intros q Hq. simpl. by exists (MustAgree DD k). }
    { rewrite Hthk, Hc. simpl. apply (TAvoid_proper DD Θ A Ac A1 A1); [done|reflexivity|].
      by apply (TAvoid_mono DD Θ A A1 pbs). }
    { by apply (TDelta_child lab [k] 0 k). }
    { rewrite Hc. simpl. by apply (DAvoid_mono ΔN pbs). }
    rewrite Hthk in HT.
    assert (Hc' := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
    simpl in Hc'.
    exists (RNode (MkTLabel RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A1 (N ∪ ΔN) U) (PClause K bs e) t
      (MkAlCtx B (N' ∪ ΔN) U')))) [k']), B.
    split_and!; [|apply rtree_rel_node; split; [split; [done|]; eexists; split; [done|]; by split_and!|by constructor]|done|done|].
    - apply adequacy_Pattern. split.
      + split_and!; try done. intros i b Hb.
        apply (FreshCtx_transport DD Θ _ _ A N U A1 ΔN pbs); try done; [|by apply (Hfr i b)].
        unfold pbs. apply elem_of_app. left. apply elem_of_list_join. exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))].
        split; [set_solver|]. apply elem_of_list_fmap. exists b. split; [done|]. by eapply elem_of_list_lookup_2.
      + exists k'. split_and!; [done|done|]. rewrite Hc'. apply ExpPrem_intro; [done|reflexivity|done|done|by apply (TrCtx_out A')].
    - change (judg_theta (tconcl (RNode lab [k]))) with Θ.
      destruct HT as [T1 T2]. split; intros q Hq; rewrite (W_pattern DD lab k q eq_refl) in Hq.
      + rewrite (T1 q Hq). symmetry. apply obs_proper. by destruct HO as (? & _).
      + by apply T2.
  Qed.

  (** T-Let. *)
  Lemma tr_let mid Θ Γ Σ C A N U x t1 e1 e2 t A' N' U' k0 k1 :
    TValid DD FD (RNode (MkTLabel (RLet mid)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 e1 e2) t (MkAlCtx A' N' U')))) [k0; k1]) →
    ClauseComplete k0 → ClauseComplete k1 → TGoal k0 → TGoal k1 →
    TGoal (RNode (MkTLabel (RLet mid)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 e1 e2) t (MkAlCtx A' N' U')))) [k0; k1]).
  Proof.
    set (lab := MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 e1 e2) t (MkAlCtx A' N' U')))).
    intros Hv Hcc0 Hcc1 IH0 IH1 A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-.
    injection Hout as <-. simpl in Hs, Hag, Hav, HΔa.
    pose proof Hv as Hv'. apply adequacy_Let in Hv' as (k0' & k1' & [= <- <-] & Hv0 & Hv1 & H0 & H1).
    apply ExpPrem_inv in H0 as (G0 & Ac0 & Nc0 & Uc0 & O0 & Hc0 & <- & HA0 & <- & <- & HO0).
    apply ExpPrem_inv in H1 as (G1 & M1 & Nc1 & Uc1 & O1 & Hc1 & <- & HM1 & <- & <- & HO1).
    simpl in HA0.
    set (bs := NVar x :: expr_binders e1 ++ expr_binders e2) in *.
    assert (Hik0 : jin (tconcl k0) = Some Ac0) by (by rewrite Hc0).
    assert (Hok0 : jout (tconcl k0) = Some (ac_A O0)) by (by rewrite Hc0).
    assert (Hth0 : judg_theta (tconcl k0) = Θ) by (by rewrite Hc0).
    assert (Hik1 : jin (tconcl k1) = Some M1) by (by rewrite Hc1).
    assert (Hok1 : jout (tconcl k1) = Some (ac_A O1)) by (by rewrite Hc1).
    assert (Hth1 : judg_theta (tconcl k1) = Θ) by (by rewrite Hc1).
    assert (HM01 : AEnvEq (ac_A O0) M1) by (etrans; [symmetry; apply HO0|done]).
    (* the first premise, at [A₁] *)
    destruct (IH0 Ac0 (ac_A O0) A1 Hik0 Hok0) as (k0n & B & Hv0n & Hrel0 & Hi0n & Ho0n & HT0).
    { by rewrite Hth0. }
    { rewrite Hth0. apply (Agree_proper DD Θ (MustAgree DD k0) A Ac0 A1 A1 HA0); [reflexivity|].
      apply (Agree_mono DD Θ (MustAgree DD (RNode lab [k0; k1]))); [|done]. intros q Hq. simpl. left.
      by exists (MustAgree DD k0). }
    { rewrite Hth0, Hc0. simpl. apply (TAvoid_proper DD Θ A Ac0 A1 A1); [done|reflexivity|].
      apply (TAvoid_mono DD Θ A A1 bs); [unfold bs; set_solver|done]. }
    { by apply (TDelta_child lab [k0; k1] 0 k0). }
    { rewrite Hc0. simpl. apply (DAvoid_mono ΔN bs); [unfold bs; set_solver|done]. }
    rewrite Hth0 in HT0.
    assert (Hc0n := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel0) as Hr'; rewrite Hc0 in Hr'; exact Hr') Hi0n Ho0n).
    simpl in Hc0n.
    assert (Hcc0n : ClauseComplete k0n) by (by apply (TrLab_cc ΔN k0 k0n)).
    assert (HB : AOfSort DD Θ B).
    { pose proof (output_aofsort (DD := DD) (FD := FD) k0n Hv0n Hcc0n) as Ho. rewrite Hc0n in Ho. by apply Ho. }
    assert (HdB : ∀ R, is_Some (B !! R) → is_Some (A1 !! R)).
    { intros R HR. pose proof (lem_aenv_domain_grows (FD := FD) k0n A1 B Hv0n Hcc0n Hi0n Ho0n) as Hd.
      apply elem_of_dom. rewrite <-Hd. by apply elem_of_dom. }
    assert (HdM : ∀ R, M1 !! R = None → A !! R = None).
    { intros R HR. pose proof (lem_aenv_domain_grows (FD := FD) k0 Ac0 (ac_A O0) Hv0 Hcc0 Hik0 Hok0) as Hd.
      apply not_elem_of_dom. rewrite (AEnvEq_dom_eq _ _ HA0), <-Hd, (AEnvEq_dom_eq _ _ HM01). by apply not_elem_of_dom. }
    assert (HsA0 : ∀ q, obs_at DD Θ Ac0 q = obs_at DD Θ A q) by (intros q; symmetry; by apply obs_proper).
    assert (HsM : ∀ q, obs_at DD Θ M1 q = obs_at DD Θ (ac_A O0) q) by (intros q; symmetry; by apply obs_proper).
    assert (Hsil0 : ∀ q, ¬ W DD k0 q → obs_at DD Θ (ac_A O0) q = obs_at DD Θ Ac0 q).
    { intros q Hq. rewrite <-Hth0. symmetry. by apply (not_W_silent (FD := FD) k0). }
    assert (Hdef0 : ∀ q, W DD k0 q → is_Some (obs_at DD Θ (ac_A O0) q)).
    { intros q Hq. rewrite <-Hth0. by apply (W_out_defined (FD := FD) k0). }
    (* the second premise, at the first's transported output *)
    destruct (IH1 M1 (ac_A O1) B Hik1 Hok1) as (k1n & C' & Hv1n & Hrel1 & Hi1n & Ho1n & HT1).
    { by rewrite Hth1. }
    { rewrite Hth1. apply (let_agree DD Θ (W DD k0) (MustAgree DD k1) (MustAgree DD (RNode lab [k0; k1]))
        A A1 Ac0 (ac_A O0) M1 B HsA0 HsM Hsil0 Hdef0); [|done|done].
      intros q HMq HW. simpl. right. split; [by exists (MustAgree DD k1)|]. by exists k0. }
    { rewrite Hth1, Hc1. simpl. apply (TAvoid_mono DD Θ M1 B bs); [unfold bs; set_solver|].
      by apply (let_avoid DD Θ (W DD k0) A A1 Ac0 (ac_A O0) M1 B). }
    { by apply (TDelta_child lab [k0; k1] 1 k1). }
    { rewrite Hc1. simpl. apply (DAvoid_mono ΔN bs); [unfold bs; set_solver|done]. }
    rewrite Hth1 in HT1.
    assert (Hc1n := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel1) as Hr'; rewrite Hc1 in Hr'; exact Hr') Hi1n Ho1n).
    simpl in Hc1n.
    exists (RNode (MkTLabel (RLet (MkAlCtx B (ac_N mid ∪ ΔN) (ac_U mid)))
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A1 (N ∪ ΔN) U) (ELet x t1 e1 e2) t (MkAlCtx C' (N' ∪ ΔN) U')))) [k0n; k1n]), C'.
    split_and!; [| |done|done|].
    - apply adequacy_Let. exists k0n, k1n. split_and!; [done|done|done| |].
      + rewrite Hc0n. apply ExpPrem_intro; [done|reflexivity|done|done|].
        destruct HO0 as (_ & HN & HU). split_and!; simpl; [reflexivity|by rewrite HN|done].
      + rewrite Hc1n. apply ExpPrem_intro; [done|simpl; reflexivity|done|done|by apply (TrCtx_out A')].
    - apply rtree_rel_node. split.
      + split; [by eexists; split|]. eexists. split; [done|]. by split_and!.
      + by repeat constructor.
    - apply (let_out DD Θ (W DD k0) (W DD k1) _ A' A1 (ac_A O0) M1 (ac_A O1) B C'); [| |intros q Hq|intros q|done|done].
      + intros q. apply (W_let DD lab k0 k1 q eq_refl).
        * by apply (traces_nonempty (FD := FD) k0 Hv0 Hcc0 (ExpClause_of_jin _ _ Hik0)).
        * by apply (traces_nonempty (FD := FD) k1 Hv1 Hcc1 (ExpClause_of_jin _ _ Hik1)).
      + done.
      + rewrite <-Hth1. by apply (not_W_silent (FD := FD) k1).
      + symmetry. apply obs_proper. by destruct HO1 as (? & _).
  Qed.

  Lemma binders_clause (pats : list Pat) i p : pats !! i = Some p →
    pat_binders_names p ⊆ mjoin (List.map pat_binders_names pats).
  Proof.
    intros Hp n Hn. apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
    apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
  Qed.

  (** T-Case. *)
  Lemma tr_case s Θ G A N U v pats t A' N' U' ks :
    TValid DD FD (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G (MkAlCtx A N U) (ECase v pats) t (MkAlCtx A' N' U')))) ks) →
    ClauseComplete (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G (MkAlCtx A N U) (ECase v pats) t (MkAlCtx A' N' U')))) ks) →
    (∀ i k, ks !! i = Some k → TGoal k) →
    TGoal (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G (MkAlCtx A N U) (ECase v pats) t (MkAlCtx A' N' U')))) ks).
  Proof.
    set (lab := MkTLabel (RCase s) (JExp (MkEJ Θ G (MkAlCtx A N U) (ECase v pats) t (MkAlCtx A' N' U')))).
    intros Hv Hcc IH A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-.
    injection Hout as <-. simpl in Hs, Hag, Hav, HΔa.
    pose proof Hv as Hv'. apply adequacy_Case in Hv' as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks).
    destruct ks as [|k0' cls]; [discriminate|]. injection Hk0 as ->. simpl in Hlen. injection Hlen as Hlen.
    pose proof Hcc as Hcc'. apply ClauseComplete_node in Hcc' as [Hn Hccs]. specialize (Hn (length pats) eq_refl).
    set (bs := mjoin (List.map pat_binders_names pats)) in *.
    (* the scrutinee *)
    apply ExpPrem_inv in H0 as (G0 & Ac & Nc & Uc & Oc & Hc0 & <- & _ & <- & <- & (_ & HN0 & HU0)). simpl in HN0, HU0.
    destruct (val_transport k0 A1 Θ G Ac N U v s Oc Hv0 Hc0 (eq_sym HN0) (eq_sym HU0)) as (k0n & Hv0n & Hrel0 & Hc0n).
    (* every clause, at [A₁] *)
    assert (Hcl : ∀ i k, cls !! i = Some k → ∃ p, pats !! i = Some p ∧ TValid DD FD k ∧
      PatPrem Θ s (eq G) (AEnvEq A) (eq N) (eq U) p t (AlCtxEq (MkAlCtx A' N' U')) (tconcl k)).
    { intros i k Hk. destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      exists p. split; [done|]. by apply (Hks i p k). }
    assert (Hcck : ∀ i k, cls !! i = Some k → ClauseComplete k).
    { intros i k Hk. by apply (Forall_lookup_1 _ _ (S i) k Hccs). }
    destruct (list_witnesses (λ i k (y : rtree TLabel * AEnv), TValid DD FD y.1 ∧ rtree_rel (TrLab ΔN) k y.1 ∧
      jin (tconcl y.1) = Some A1 ∧ jout (tconcl y.1) = Some y.2 ∧ TOut DD Θ (W DD k) A' A1 y.2) cls) as (ys & Hlys & Hys).
    { intros i k Hk. destruct (Hcl i k Hk) as (p & Hp & Hvk & Hpp).
      apply PatPrem_inv in Hpp as (Gc & Ac' & Nc' & Uc' & Oc' & Hc & <- & HAc & <- & <- & HO).
      assert (Hik : jin (tconcl k) = Some Ac') by (by rewrite Hc).
      assert (Hok : jout (tconcl k) = Some (ac_A Oc')) by (by rewrite Hc).
      assert (Hthk : judg_theta (tconcl k) = Θ) by (by rewrite Hc).
      destruct (IH (S i) k Hk Ac' (ac_A Oc') A1 Hik Hok) as (k' & B & Hvk' & Hrel & Hi' & Ho' & HT).
      { by rewrite Hthk. }
      { rewrite Hthk. apply (Agree_proper DD Θ (MustAgree DD k) A Ac' A1 A1 HAc); [reflexivity|].
        apply (Agree_mono DD Θ (MustAgree DD (RNode lab (k0 :: cls)))); [|done]. intros q Hq. simpl. left.
        destruct (proj2 (mas_lookup DD (k0 :: cls) (S i) q) (ex_intro _ k (conj Hk Hq))) as (M & HM & HMq).
        exists (S i), M. split_and!; [lia|done|done]. }
      { rewrite Hthk, Hc. simpl. apply (TAvoid_proper DD Θ A Ac' A1 A1); [done|reflexivity|].
        apply (TAvoid_mono DD Θ A A1 bs); [by apply (binders_clause pats i p)|done]. }
      { by apply (TDelta_child lab (k0 :: cls) (S i) k). }
      { rewrite Hc. simpl. apply (DAvoid_mono ΔN bs); [by apply (binders_clause pats i p)|done]. }
      exists (k', B). split_and!; [done|done|done|done|]. rewrite Hthk in HT.
      apply (TOut_proper DD Θ _ (ac_A Oc') A' A1 A1 B B); [|done|done|done].
      intros q. symmetry. apply obs_proper. by destruct HO as (? & _). }
    (* each transported clause: its conclusion, its sort, its keys *)
    assert (Hfacts : ∀ i k y, cls !! i = Some k → ys !! i = Some y →
      AOfSort DD Θ y.2 ∧ dom y.2 = dom A1 ∧ ClauseComplete y.1).
    { intros i k y Hk Hy. destruct (Hys i k y Hk Hy) as (Hvy & Hrel & Hi' & Ho' & _).
      destruct (Hcl i k Hk) as (p & Hp & _ & Hpp).
      apply PatPrem_inv in Hpp as (Gc & Ac' & Nc' & Uc' & Oc' & Hc & <- & _ & <- & <- & _).
      assert (Hccy : ClauseComplete y.1) by (apply (TrLab_cc ΔN k); [done|by apply (Hcck i)]).
      assert (Hc' := tr_concl_pat _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
      simpl in Hc'. split_and!; [|by apply (lem_aenv_domain_grows (DD := DD) (FD := FD) y.1)|done].
      pose proof (output_aofsort (DD := DD) (FD := FD) y.1 Hvy Hccy) as Ho. rewrite Hc' in Ho. by apply Ho. }
    destruct (lookup_lt_is_Some_2 ys 0) as [[k1n B1] Hy0]; [rewrite Hlys, Hlen; lia|].
    destruct (lookup_lt_is_Some_2 cls 0) as [k1 Hk1]; [rewrite Hlen; lia|].
    (* where exactly one of two clauses writes, [A₁] already observes [A'] *)
    assert (Hasym : ∀ i j ki kj q, cls !! i = Some ki → cls !! j = Some kj → W DD ki q → ¬ W DD kj q →
      obs_at DD Θ A1 q = obs_at DD Θ A' q).
    { intros i j ki kj q Hki Hkj Hwi Hwj.
      assert (HM : MustAgree DD (RNode lab (k0 :: cls)) q).
      { simpl. right. split; [exists (S i), ki; split_and!; [lia|done|done]|]. intros Hall. apply Hwj.
        by apply (Hall (S j) kj); [lia|]. }
      destruct (Hag q HM) as [-> _].
      pose proof (silent_clause_one (FD := FD) lab (k0 :: cls) (S j) kj q A A' Hv eq_refl ltac:(lia) Hkj
        (Hcck j kj Hkj) Hwj eq_refl eq_refl) as Hsil. simpl in Hsil. done. }
    (* so every clause reaches the first clause's output *)
    assert (Heq : ∀ i k y, cls !! i = Some k → ys !! i = Some y → AEnvEq y.2 B1).
    { intros i k y Hk Hy. destruct (Hfacts i k y Hk Hy) as (Hsy & Hdy & _).
      destruct (Hfacts 0 k1 (k1n, B1) Hk1 Hy0) as (Hs1 & Hd1 & _). simpl in Hs1, Hd1.
      apply (AEnvEq_of_obs DD Θ); [done|done| |].
      - intros R. rewrite <-!elem_of_dom, Hdy, Hd1. done.
      - intros q. apply (case_obs DD Θ (W DD k) (W DD k1) A' A1 y.2 B1).
        + exact (proj2 (proj2 (proj2 (proj2 (Hys i k y Hk Hy))))).
        + exact (proj2 (proj2 (proj2 (proj2 (Hys 0 k1 (k1n, B1) Hk1 Hy0))))).
        + intros q' Hw1 Hw2. by apply (Hasym i 0 k k1).
        + intros q' Hw1 Hw2. by apply (Hasym 0 i k1 k). }
    exists (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) (ECase v pats) t (MkAlCtx B1 (N' ∪ ΔN) U'))))
      (k0n :: ys.*1)), B1.
    split_and!; [| |done|done|].
    - apply adequacy_Case. split_and!; [done|by simpl; rewrite length_fmap, Hlys, Hlen| |].
      + exists k0n. split_and!; [done|done|]. rewrite Hc0n. apply ExpPrem_intro; [done|reflexivity|done|done|reflexivity].
      + intros i p k' Hp Hk'. simpl in Hk'. rewrite list_lookup_fmap in Hk'. apply fmap_Some in Hk' as ([k'' B] & Hy & ->).
        simpl. destruct (lookup_lt_is_Some_2 cls i) as [k Hk]; [rewrite Hlen; by eapply lookup_lt_Some|].
        destruct (Hys i k (k'', B) Hk Hy) as (Hvk' & Hrel & Hi' & Ho' & _). simpl in *. split; [done|].
        destruct (Hks i p k Hp Hk) as (_ & Hpp).
        apply PatPrem_inv in Hpp as (Gc & Ac' & Nc' & Uc' & Oc' & Hc & <- & HAc & <- & <- & HO).
        assert (Hc' := tr_concl_pat _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
        simpl in Hc'. rewrite Hc'. apply PatPrem_intro; [done|reflexivity|done|done|].
        destruct HO as (_ & HN & HU). simpl in HN, HU.
        split_and!; simpl; [symmetry; exact (Heq i k (k'', B) Hk Hy)|by rewrite HN|done].
    - apply rtree_rel_node. split.
      + split; [done|]. eexists. split; [done|]. by split_and!.
      + constructor; [done|]. apply Forall2_same_length_lookup_2; [by rewrite length_fmap|].
        intros i k k' Hk Hk'. rewrite list_lookup_fmap in Hk'. apply fmap_Some in Hk' as (y & Hy & ->).
        by destruct (Hys i k y Hk Hy) as (_ & ? & _).
    - change (judg_theta (tconcl (RNode lab (k0 :: cls)))) with Θ. split.
      + intros q Hq. apply (W_case DD lab (k0 :: cls) q eq_refl) in Hq as (i & k & Hi & Hk & HWk).
        destruct i as [|i]; [lia|]. simpl in Hk.
        destruct (lookup_lt_is_Some_2 ys i) as [y Hy]; [rewrite Hlys; by eapply lookup_lt_Some|].
        destruct (Hys i k y Hk Hy) as (_ & _ & _ & _ & [T1 _]).
        rewrite <-(obs_proper _ _ _ q (Heq i k y Hk Hy)). by apply T1.
      + intros q Hq. destruct (Hys 0 k1 (k1n, B1) Hk1 Hy0) as (_ & _ & _ & _ & [_ T2]). apply T2. intros Hw.
        apply Hq. apply (W_case DD lab (k0 :: cls) q eq_refl). exists 1, k1. split_and!; [lia|done|done].
  Qed.

  (** T-LetRegion. *)
  Lemma tr_letregion A2 U2 Θ G A N U R τa e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel (RLetRegion A2 U2)
      (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U')))) [k]) →
    ClauseComplete k → TGoal k →
    TGoal (RNode (MkTLabel (RLetRegion A2 U2)
      (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    set (lab := MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U')))).
    intros Hv Hcc IH A0 A0' A1 Hin Hout Hs Hag Hav HΔ HΔa. simpl in Hin, Hout. injection Hin as <-.
    injection Hout as <-. simpl in Hs, Hag, Hav, HΔa.
    pose proof Hv as Hv'. apply adequacy_LetRegion in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (HΘ & Hfr & HRt & HN'R & HU2 & HA' & HU').
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & <- & <- & (HO1 & HO2 & HO3)).
    apply insert_cases in HAc as [HAR HAc].
    set (Θ' := <[R := τa]> Θ) in *.
    set (bs := NRegion R :: expr_binders e) in *.
    (* [A₁] does not key the bound region: region-key avoidance *)
    assert (HA1R : A1 !! R = None).
    { apply eq_None_not_Some. intros HS. apply ((proj2 Hav) R HS HAR). unfold bs. set_solver. }
    set (A1c := <[R := Unstarted]> A1).
    assert (Hik : jin (tconcl k) = Some Ac) by (by rewrite Hc).
    assert (Hok : jout (tconcl k) = Some (ac_A Oc)) by (by rewrite Hc).
    assert (Hthk : judg_theta (tconcl k) = Θ') by (by rewrite Hc).
    assert (Hth_ne : ∀ q, pos_region q ≠ R → Θ' !! pos_region q = Θ !! pos_region q) by (intros q Hq; by apply lookup_insert_ne).
    assert (Hobs_ne : ∀ X q, pos_region q ≠ R → obs_at DD Θ' (<[R := Unstarted]> X) q = obs_at DD Θ X q).
    { intros X q Hq. rewrite obs_insert_ne by done. apply obs_theta_agree. by apply Hth_ne. }
    assert (Hobs_eq : ∀ X Y q, pos_region q = R →
      obs_at DD Θ' (<[R := Unstarted]> X) q = obs_at DD Θ' (<[R := Unstarted]> Y) q).
    { intros X Y q <-. unfold obs_at, observe. by rewrite !lookup_insert. }
    destruct (IH Ac (ac_A Oc) A1c Hik Hok) as (k' & B & Hvk' & Hrel & Hi' & Ho' & HT).
    { rewrite Hthk. apply (AOfSort_insert (Θ := Θ') A1 R); [by apply AOfSort_theta_insert|by apply a_insert_Some]. }
    { rewrite Hthk. intros q Hq. unfold A1c. rewrite (obs_proper _ _ _ q HAc). destruct (decide (pos_region q = R)) as [HqR|HqR].
      - rewrite (Hobs_eq A1 A q HqR). split; [done|].
        pose proof (MustAgree_defined (FD := FD) k Hvk Hcc Ac q Hik Hq) as Hd. by rewrite Hthk, (obs_proper _ _ _ q HAc) in Hd.
      - rewrite !Hobs_ne by done. apply Hag. simpl. split; [by exists (MustAgree DD k)|]. intros [= HR]. by apply HqR. }
    { rewrite Hthk, Hc. simpl. split.
      - intros q o Ho Hn. rewrite (obs_proper _ _ _ q HAc) in Hn. destruct (decide (pos_region q = R)) as [HqR|HqR].
        + exfalso. apply Hn. unfold A1c in Ho. by rewrite <-(Hobs_eq A1 A q HqR).
        + unfold A1c in Ho. rewrite Hobs_ne in Ho, Hn by done. intros n Hnn Hb.
          apply ((proj1 Hav) q o Ho Hn n Hnn). unfold bs. by right.
      - intros R' HR' HN Hb.
        assert (HR'R : R' ≠ R).
        { intros ->. assert (Hs' : is_Some ((<[R := Unstarted]> A) !! R)) by (rewrite lookup_insert; by eexists).
          apply (AEnvEq_dom _ _ R HAc) in Hs'. rewrite HN in Hs'. by destruct Hs'. }
        apply ((proj2 Hav) R').
        + unfold A1c in HR'. by rewrite lookup_insert_ne in HR' by done.
        + apply eq_None_not_Some. intros HA. assert (Hs' : is_Some ((<[R := Unstarted]> A) !! R')) by (by rewrite lookup_insert_ne).
          apply (AEnvEq_dom _ _ R' HAc) in Hs'. rewrite HN in Hs'. by destruct Hs'.
        + unfold bs. by right. }
    { by apply (TDelta_child lab [k] 0 k). }
    { rewrite Hc. simpl. apply (DAvoid_mono ΔN bs); [unfold bs; set_solver|done]. }
    rewrite Hthk in HT.
    assert (Hc' := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
    simpl in Hc'.
    exists (RNode (MkTLabel (RLetRegion B U2) (JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) (ELetRegion R τa e) t
      (MkAlCtx (a_remove B R) (N' ∪ ΔN) U')))) [k']), (a_remove B R).
    split_and!; [| |done|done|].
    - apply adequacy_LetRegion. split.
      + split_and!; try done.
        * apply (FreshCtx_transport DD Θ _ _ A N U A1 ΔN bs); try done. unfold bs. set_solver.
        * intros x [Hx|Hx]%elem_of_union; [by apply HN'R|]. apply (DAvoid_region ΔN bs x R HΔa); [unfold bs; set_solver|done].
      + exists k'. split_and!; [done|done|]. rewrite Hc'. apply ExpPrem_intro; [done| |done|done|].
        * rewrite (proj2 (a_insert_Some A1 R A1c) (conj HA1R eq_refl)). reflexivity.
        * simpl. split_and!; [reflexivity|by rewrite HO2|done].
    - apply rtree_rel_node. split.
      + split; [by exists B|]. eexists. split; [done|]. by split_and!.
      + by constructor.
    - change (judg_theta (tconcl (RNode lab [k]))) with Θ. split; intros q Hq.
      + apply (W_letregion_iff DD lab k R q eq_refl eq_refl) in Hq as [Hw HqR]. unfold a_remove. rewrite obs_delete_ne by done.
        rewrite (obs_theta_agree Θ Θ' B q) by (symmetry; by apply Hth_ne). rewrite (proj1 HT q Hw).
        rewrite (obs_proper _ _ _ q HO1), (obs_proper _ _ _ q HA'). unfold a_remove. rewrite obs_delete_ne by done.
        apply obs_theta_agree. by apply Hth_ne.
      + destruct (decide (pos_region q = R)) as [HqR|HqR].
        * rewrite !obs_theta_none; [done|by rewrite HqR|by rewrite HqR].
        * unfold a_remove. rewrite obs_delete_ne by done. rewrite (obs_theta_agree Θ Θ' B q) by (symmetry; by apply Hth_ne).
          rewrite (proj2 HT q); [unfold A1c; by apply Hobs_ne|]. intros Hw. apply Hq.
          by apply (W_letregion_iff DD lab k R q eq_refl eq_refl).
  Qed.

  (** ** The induction *)

  Theorem transport_tree t : TValid DD FD t → ClauseComplete t → TGoal t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc. rewrite Forall_forall in IH.
    assert (Hcck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros i k Hk; by apply (ClauseComplete_child lab ks i k)).
    assert (IHk : ∀ i k, ks !! i = Some k → TGoal k).
    { intros i k Hk. apply IH; [by eapply elem_of_list_lookup_2| |by apply (Hcck i)].
      apply TValid_node in Hv as [_ Hf]. by eapply Forall_lookup_1. }
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - apply tr_value; [done|by left].
    - apply tr_value; [done|by right].
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & f & locs & args & t & [A' N' U'] & ->). by apply tr_app.
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->). by apply tr_data.
    - destruct Hs as (mid & Θ & Γ & Σ & C & [A N U] & x & t1 & e1 & e2 & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Let in Hv' as (k0 & k1 & -> & _).
      apply tr_let; [done|by apply (Hcck 0)|by apply (Hcck 1)|by apply (IHk 0)|by apply (IHk 1)].
    - destruct Hs as (Θ & s & Γ & Σ & C & [A N U] & K & bs & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Pattern in Hv' as (_ & k & -> & _). apply tr_pattern; [done|by apply (IHk 0)].
    - destruct Hs as (s & Θ & G & [A N U] & v & pats & t & [A' N' U'] & ->). by apply tr_case.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Start in Hv' as (_ & k & -> & _).
      apply tr_start; [done|by apply (Hcck 0)|by apply (IHk 0)].
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Tags in Hv' as (_ & k & -> & _).
      apply tr_tags; [done|by apply (Hcck 0)|by apply (IHk 0)].
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Field in Hv' as (_ & k & -> & _).
      apply tr_field; [done|by apply (Hcck 0)|by apply (IHk 0)].
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_After in Hv' as (_ & k & -> & _).
      apply tr_after; [done|by apply (Hcck 0)|by apply (IHk 0)].
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_LetRegion in Hv' as (_ & k & -> & _).
      apply tr_letregion; [done|by apply (Hcck 0)|by apply (IHk 0)].
    - destruct Hs as (Nb & Θ & fd & ->). intros A A' A1 Hin. discriminate.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). intros A A' A1 Hin. discriminate.
  Qed.

  (** ** lem:transport *)

  (** The stronger core: restrictions (1), (3), (4), (5). *)
  Theorem transport_core t Θ G A N U e τ A' N' U' A1 :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
    AOfSort DD Θ A1 → Agree DD Θ (MustAgree DD t) A A1 → TAvoid DD Θ A A1 (expr_binders e) →
    (∀ x, x ∈ ΔN → ¬ Subtracted DD t x) → (∀ x, x ∈ ΔN → ¬ Occupied DD t (loc_pos x)) →
    DAvoid ΔN (expr_binders e) → (∀ x, x ∈ ΔN → ¬ Absent t x) →
    ∃ t' A1', TValid DD FD t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab ΔN) t t' ∧
      tconcl t' = JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) e τ (MkAlCtx A1' (N' ∪ ΔN) U')) ∧
      TOut DD Θ (W DD t) A' A1 A1' ∧ dom A1' = dom A1 ∧ AOfSort DD Θ A1'.
  Proof.
    intros Hv Hcc Hc Hs Hag Hav H1 H3 H4 H5.
    destruct (transport_tree t Hv Hcc A A' A1) as (t' & A1' & Hv' & Hrel & Hi' & Ho' & HT);
      rewrite ?Hc; try done; [intros x Hx; split_and!; [by apply H1|by apply H3|by apply H5]|].
    assert (Hc' := tr_concl_exp _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
    simpl in Hc'. assert (Hcc' : ClauseComplete t') by (by apply (TrLab_cc ΔN t)).
    exists t', A1'. split_and!; [done|done|done|done| |by apply (lem_aenv_domain_grows (DD := DD) (FD := FD) t')|].
    - by rewrite Hc in HT.
    - pose proof (output_aofsort (DD := DD) (FD := FD) t' Hv' Hcc') as Ho. rewrite Hc' in Ho. by apply Ho.
  Qed.

  (** The clause form. *)
  Theorem transport_core_pat t Θ sc G A N U p τ A' N' U' A1 :
    TValid DD FD t → ClauseComplete t → tconcl t = JPat (MkPJ Θ sc G (MkAlCtx A N U) p τ (MkAlCtx A' N' U')) →
    AOfSort DD Θ A1 → Agree DD Θ (MustAgree DD t) A A1 → TAvoid DD Θ A A1 (pat_binders_names p) →
    (∀ x, x ∈ ΔN → ¬ Subtracted DD t x) → (∀ x, x ∈ ΔN → ¬ Occupied DD t (loc_pos x)) →
    DAvoid ΔN (pat_binders_names p) → (∀ x, x ∈ ΔN → ¬ Absent t x) →
    ∃ t' A1', TValid DD FD t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab ΔN) t t' ∧
      tconcl t' = JPat (MkPJ Θ sc G (MkAlCtx A1 (N ∪ ΔN) U) p τ (MkAlCtx A1' (N' ∪ ΔN) U')) ∧
      TOut DD Θ (W DD t) A' A1 A1' ∧ dom A1' = dom A1 ∧ AOfSort DD Θ A1'.
  Proof.
    intros Hv Hcc Hc Hs Hag Hav H1 H3 H4 H5.
    destruct (transport_tree t Hv Hcc A A' A1) as (t' & A1' & Hv' & Hrel & Hi' & Ho' & HT);
      rewrite ?Hc; try done; [intros x Hx; split_and!; [by apply H1|by apply H3|by apply H5]|].
    assert (Hc' := tr_concl_pat _ _ _ _ ltac:(pose proof (tr_root _ _ Hrel) as Hr'; rewrite Hc in Hr'; exact Hr') Hi' Ho').
    simpl in Hc'. assert (Hcc' : ClauseComplete t') by (by apply (TrLab_cc ΔN t)).
    exists t', A1'. split_and!; [done|done|done|done| |by apply (lem_aenv_domain_grows (DD := DD) (FD := FD) t')|].
    - by rewrite Hc in HT.
    - pose proof (output_aofsort (DD := DD) (FD := FD) t' Hv' Hcc') as Ho. rewrite Hc' in Ho. by apply Ho.
  Qed.

  (** As the source states it: [A₁] of its sort at [Θ] ([AOfSort]);
      agreement at [MustAgree]; avoidance of the entries and of the region
      keys; the five restrictions on [Δ_N]; some [A₁'] with a
      clause-complete derivation, observing [A'] on [W] and [A₁] off it;
      the output's region domain
      [Regions(A₁) ∪ (Regions(A') ∖ Regions(A))]. *)
  Theorem lem_transport t Θ G A N U e τ A' N' U' A1 :
    WfDecl DD →
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
    AOfSort DD Θ A1 →
    (∀ q, MustAgree DD t q → ∃ o, obs_at DD Θ A q = Some o ∧ obs_at DD Θ A1 q = Some o) →
    (∀ q o, obs_at DD Θ A1 q = Some o → obs_at DD Θ A q ≠ Some o → ∀ n, n ∈ obs_names q o → n ∉ expr_binders e) →
    (∀ R, is_Some (A1 !! R) → A !! R = None → NRegion R ∉ expr_binders e) →
    (∀ x, x ∈ ΔN → ¬ Subtracted DD t x) →
    (∀ x, x ∈ ΔN → ¬ Required t x) →
    (∀ x, x ∈ ΔN → ¬ Occupied DD t (loc_pos x)) →
    (∀ x, x ∈ ΔN → Avd x (expr_binders e)) →
    (∀ x, x ∈ ΔN → ¬ Absent t x) →
    ∃ t' A1', TValid DD FD t' ∧ ClauseComplete t' ∧
      tconcl t' = JExp (MkEJ Θ G (MkAlCtx A1 (N ∪ ΔN) U) e τ (MkAlCtx A1' (N' ∪ ΔN) U')) ∧
      (∀ q, W DD t q → obs_at DD Θ A1' q = obs_at DD Θ A' q) ∧
      (∀ q, ¬ W DD t q → obs_at DD Θ A1' q = obs_at DD Θ A1 q) ∧
      (∀ R, is_Some (A1' !! R) ↔ is_Some (A1 !! R) ∨ (is_Some (A' !! R) ∧ A !! R = None)).
  Proof.
    intros _ Hv Hcc Hc Hs Hag He Hk H1 _ H3 H4 H5.
    assert (Hag' : Agree DD Θ (MustAgree DD t) A A1).
    { intros q Hq. destruct (Hag q Hq) as (o & Ho & Ho1). rewrite Ho, Ho1. split; [done|by eexists]. }
    destruct (transport_core t Θ G A N U e τ A' N' U' A1 Hv Hcc Hc Hs Hag' (conj He Hk) H1 H3 H4 H5)
      as (t' & A1' & Hv' & Hcc' & _ & Hc' & [T1 T2] & Hd & _).
    exists t', A1'. split_and!; [done|done|done|done|done|].
    intros R. rewrite <-!elem_of_dom, Hd. split; [by left|]. intros [HR|[HR HA]]; [done|].
    assert (HdA : dom A' = dom A).
    { apply (lem_aenv_domain_grows (DD := DD) (FD := FD) t); [done|done| |]; by rewrite Hc. }
    exfalso. rewrite HdA in HR. apply elem_of_dom in HR. rewrite HA in HR. by destruct HR.
  Qed.

  (** The output is determined, up to pointwise equality, by the
      observations [TOut] prescribes, the key domain, and the sort. *)
  Theorem transport_out_unique Θ (Wt : Pos → Prop) A' A1 B1 B2 :
    TOut DD Θ Wt A' A1 B1 → TOut DD Θ Wt A' A1 B2 → dom B1 = dom A1 → dom B2 = dom A1 →
    AOfSort DD Θ B1 → AOfSort DD Θ B2 → AEnvEq B1 B2.
  Proof.
    intros [T1 T2] [U1 U2] Hd1 Hd2 Hs1 Hs2. apply (AEnvEq_of_obs DD Θ); [done|done| |].
    - intros R. by rewrite <-!elem_of_dom, Hd1, Hd2.
    - intros q. apply (dec_by_cases _ (Wt q)); intros Hw; [by rewrite (T1 q Hw), (U1 q Hw)|by rewrite (T2 q Hw), (U2 q Hw)].
  Qed.

  (** The structural correspondence: every address, child order, rule
      name, role, own trace block and bound region; the traces block for
      block; [W], [W_all], [FirstRead], [MustAgree]; clause completeness. *)
  Theorem lem_transport_shape t t' : rtree_rel (TrLab ΔN) t t' → ClauseComplete t →
    (∀ p, IsNode t p ↔ IsNode t' p) ∧
    (∀ p lab, label_at t p = Some lab → ∃ lab', label_at t' p = Some lab' ∧ TrLab ΔN lab lab' ∧
       rule_name (lrule lab') = rule_name (lrule lab) ∧ own_block DD lab' = own_block DD lab ∧
       letregion_of lab' = letregion_of lab ∧ judg_theta (lconcl lab') = judg_theta (lconcl lab)) ∧
    (∀ p, role_at t' p = role_at t p) ∧ ClauseComplete t' ∧
    (∀ tr, IsTrace DD t tr → ∃ tr', IsTrace DD t' tr' ∧ TraceEq tr tr') ∧
    (∀ tr', IsTrace DD t' tr' → ∃ tr, IsTrace DD t tr ∧ TraceEq tr tr') ∧
    ∀ q, (W DD t' q ↔ W DD t q) ∧ (W_all DD t' q ↔ W_all DD t q) ∧ (FirstRead DD t' q ↔ FirstRead DD t q) ∧
         (MustAgree DD t' q ↔ MustAgree DD t q).
  Proof.
    intros Hr Hcc. destruct (TrLab_traces DD ΔN t t' Hr) as (Ht1 & Ht2 & Hq). split_and!; try done.
    - intros p. exact (rtree_rel_IsNode _ t t' p Hr).
    - intros p lab Hl. destruct (TrLab_label_at ΔN t t' p lab Hr Hl) as (lab' & Hl' & HL). exists lab'.
      split; [done|]. split; [done|].
      split_and!; [apply (TrRule_name ΔN), HL|by apply (TrLab_own DD ΔN)|by apply (TrLab_letregion ΔN)|apply (TrJ_theta ΔN), HL].
    - intros p. by apply (TrLab_role ΔN).
    - by apply (TrLab_cc ΔN t).
  Qed.

  (** ** Discharging the hypotheses *)

  (** The restriction sets of a node stand at the region of its own read. *)
  Lemma restr_own_key lab ks x : TValid DD FD (RNode lab ks) →
    NodeSub DD lab x ∨ NodeOcc DD lab (loc_pos x) ∨ NodeAbs lab x →
    ∃ q, OwnKey DD lab q ∧ pos_region q = pos_region (loc_pos x).
  Proof.
    intros Hv H. unfold NodeSub, NodeOcc, NodeAbs in H.
    assert (Hk : ∀ ρ w, own_block DD lab = [BRead ρ; BWrite w] ∨ own_block DD lab = [BRead ρ] → OwnKey DD lab ρ).
    { intros ρ w [Hb|Hb]; unfold OwnKey; rewrite Hb; exists (BRead ρ); (split; [apply elem_of_cons; by left|done]). }
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]];
      [simpl in H; tauto|simpl in H; tauto|..].
    - destruct Hs as (ts & xs & ef & Θ & G & Ω & f & locs & args & t & Ω' & ->). simpl in H.
      exists (loc_pos (lty_loc t)). split; [apply (Hk _ (λ _, false)); by right|].
      destruct H as [(π & _ & ->)|[(π & _ & _ & Hq)|[]]]; [done|by rewrite Hq].
    - destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->). simpl in H.
      exists (loc_pos l). split; [apply (Hk _ (desc_set DD Θ (loc_pos l))); by left|].
      destruct H as [[->|[(a & _ & ->)|(K' & j' & π' & _ & _ & ->)]]|[(π' & _ & _ & Hq)|[]]]; try done. by rewrite Hq.
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & y & t1 & e1 & e2 & t & Ω' & ->). simpl in H. tauto.
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->). simpl in H. tauto.
    - destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->). simpl in H. tauto.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->). simpl in H. tauto.
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->). simpl in H.
      exists (loc_pos l). split; [apply (Hk _ (desc_set DD Θ (loc_pos l))); by left|].
      destruct H as [(κ & π' & _ & _ & ->)|[(κ & π' & _ & Hq)|[]]]; [done|by rewrite Hq].
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->). simpl in H. tauto.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->). simpl in H.
      exists (loc_pos l). split; [apply (Hk _ (desc_set DD Θ (loc_pos l))); by left|].
      destruct H as [H|[H|H]]; [done| |].
      + destruct H as (πc & _ & _ & Hq). by rewrite Hq.
      + subst x. apply adequacy_After in Hv as (Hr & _). destruct Hr as (Hpos & _). by rewrite Hpos.
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & Ω' & ->). simpl in H. tauto.
    - destruct Hs as (Nb & Θ & fd & ->). simpl in H. tauto.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). simpl in H. tauto.
  Qed.

  (** A pending-location extension at regions of [dom Θ] the root's input
      does not key meets no restriction (1), (3) or (5): every node's own
      read stands at a region its input keys. *)
  Theorem restrictions_off_domain t A :
    TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A →
    (∀ x, x ∈ ΔN → is_Some (judg_theta (tconcl t) !! pos_region (loc_pos x)) ∧ A !! pos_region (loc_pos x) = None) →
    TDelta t.
  Proof.
    intros Hv Hcc Hin HX x Hx.
    set (Y := λ R, ∃ y, y ∈ ΔN ∧ pos_region (loc_pos y) = R).
    assert (HY : ∀ R, Y R → is_Some (judg_theta (tconcl t) !! R) ∧ A !! R = None) by (intros R (y & Hy & <-); by apply HX).
    pose proof (TKey_avoid (DD := DD) (FD := FD) t Y A Hv Hcc Hin HY) as Hk.
    assert (Hn : ∀ p lab, label_at t p = Some lab → NodeSub DD lab x ∨ NodeOcc DD lab (loc_pos x) ∨ NodeAbs lab x → False).
    { intros p lab Hl H. unfold label_at in Hl. destruct (subtree_at t p) as [[lab' ks]|] eqn:Hs; [|done].
      simpl in Hl. injection Hl as ->.
      assert (Hvs : TValid DD FD (RNode lab ks)) by (eapply TValid_subtree; eauto).
      destruct (restr_own_key lab ks x Hvs H) as (q & Hq & Hr).
      apply (Hk q); [exists p, lab; split; [unfold label_at; by rewrite Hs|done]|]. exists x. split; [done|by rewrite Hr]. }
    split_and!; intros (p & lab & Hl & HP); apply (Hn p lab Hl); auto.
  Qed.

  (** Agreement when [A₁] holds [A]'s entry at every region [A] keys:
      [MustAgree] stands in [A]'s domain ([MustAgree_dom]) and is observed
      there ([MustAgree_defined]). *)
  Lemma Agree_extend t A A1 : TValid DD FD t → ClauseComplete t → jin (tconcl t) = Some A →
    (∀ R s, A !! R = Some s → A1 !! R = Some s) → Agree DD (judg_theta (tconcl t)) (MustAgree DD t) A A1.
  Proof.
    intros Hv Hcc Hin Hext q Hq. destruct (MustAgree_dom (DD := DD) (FD := FD) t Hv Hcc A Hin q Hq) as [s Hs].
    split; [|by apply (MustAgree_defined (FD := FD) t)].
    unfold obs_at, observe. by rewrite (Hext _ s Hs), Hs.
  Qed.
End transport.

(** Avoidance when [A₁] extends [A]: only the new regions' keys and atoms
    are read. *)
Lemma TAvoid_extend DD Θ A A1 bs : (∀ R s, A !! R = Some s → A1 !! R = Some s) →
  (∀ R s, A !! R = None → A1 !! R = Some s → NRegion R ∉ bs ∧ ∀ f π L, s = Started f → f π = Some L → NAtom L ∉ bs) →
  TAvoid DD Θ A A1 bs.
Proof.
  intros Hext Hnew. split.
  - intros q o Ho Hn. destruct (A !! pos_region q) as [s|] eqn:EA.
    + exfalso. apply Hn. rewrite <-Ho. unfold obs_at, observe. by rewrite (Hext _ s EA), EA.
    + unfold obs_at, observe in Ho. destruct (Θ !! pos_region q) as [τR|]; simpl in Ho; [|done].
      case_decide; [|done]. destruct (A1 !! pos_region q) as [s|] eqn:E1; [|done].
      destruct (Hnew _ s EA E1) as [HR HL]. destruct s as [|f].
      * injection Ho as <-. intros n Hn'%elem_of_list_singleton. by subst n.
      * apply fmap_Some in Ho as (L & HfL & ->). intros n Hn'. apply elem_of_cons in Hn' as [->|Hn'].
        -- by apply (HL f (pos_path q) L).
        -- apply elem_of_list_singleton in Hn' as ->. done.
  - intros R [s Hs] HN. by apply (Hnew R s).
Qed.
