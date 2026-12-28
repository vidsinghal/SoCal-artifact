(** * The pending-extension census

    The Rocq counterpart of Lean's [CensusInv] and [HasType.census]
    ([Results/TransportCensus.lean]), distinct from the consumption census
    of [SoCal.Results.Census]: along a valid, clause-complete tree, a set
    [X] of locations (a predicate: no finiteness is asked) that

    - holds no pending member ([ei_n]),
    - holds no location the allocation environment observes ([ei_a]),
    - has no member strictly beneath a pending member's position
      ([ei_nb]) or an observed position ([ei_ab]),
    - has no member at a region observed unstarted ([ei_phi]),

    keeps these at every node's output, read at the node's own [Θ], and
    meets no restriction (1), (3) or (5) of lem:transport
    ([ext_census], [census_restrictions]): no location a rule subtracts, no
    position whose occupancy a premise constrains, no location a premise
    requires absent. The restrictions are conclusions, not part of the
    invariant. Restriction (2) is not derived (lem:transport does not use
    it).

    The proof is by the rules, as Lean's:
    - a [letloc] update installs the bound atom, which [X] avoids
      (def:avoids, [XAvoid]), at or below the read position, so nothing of
      [X] is observed there, and the new pending members stand at or below
      an observed position ([ExtInv_update]); T-LetLoc-Start reads [φ] at
      its region, which [X] avoids altogether;
    - T-LetLoc-Advance-Tags's subtracted chain-root members and constrained
      positions stand strictly beneath its observed read position;
      T-LetLoc-After's constrained positions likewise, and its absent
      location is the observed one;
    - T-DataConstructor's destination and chain locations are pending, its
      other-constructor members and constrained positions strictly beneath
      the pending destination;
    - T-App's output family is the pending output itself or strictly beneath
      it;
    - T-LetRegion's body reads [Θ[R ↦ τ]] and [R] unstarted, which [X]
      avoids; its output observes nothing at [R].

    Same-position members are not excluded: [X] may hold a location at a
    pending or observed position, with another atom. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Traces Results.Traces Effects Results.Effects Results.StoreWF
  Results.OutputAtoms Results.Weaken Results.TraceMap Results.TraceDom Results.TransportDefs Results.Transport.

(** [p] stands strictly beneath [q]: the same region, [q]'s path a proper
    prefix of [p]'s. *)
Definition StrictBelow (p q : Pos) : Prop := pos_region p = pos_region q ∧ ∃ π, π ≠ [] ∧ pos_path p = pos_path q ++ π.

Lemma StrictBelow_ext p q π : StrictBelow p (MkPos (pos_region q) (pos_path q ++ π)) → StrictBelow p q.
Proof.
  intros [Hr (π' & Hne & Hp)]. split; [done|]. exists (π ++ π'). split; [by destruct π|].
  simpl in Hp. by rewrite Hp, app_assoc.
Qed.

Lemma StrictBelow_extend q π : π ≠ [] → StrictBelow (pos_extend q π) q.
Proof. intros Hne. split; [done|]. by exists π. Qed.

Lemma pos_extend_nil' q : pos_extend q [] = q.
Proof. destruct q. unfold pos_extend. simpl. by rewrite app_nil_r. Qed.

(** The judgment's input and output pending sets. *)
Definition jNin (J : Judg) : option LocSet :=
  match J with JExp j => Some (ac_N (ej_in j)) | JPat j => Some (ac_N (pj_in j)) | _ => None end.
Definition jNout (J : Judg) : option LocSet :=
  match J with JExp j => Some (ac_N (ej_out j)) | JPat j => Some (ac_N (pj_out j)) | _ => None end.

Section inv.
  Context (DD : Decls) (X : Loc → Prop).

  Record ExtInv (Θ : Theta) (A : AEnv) (N : LocSet) : Prop := {
    ei_n : ∀ x, X x → x ∉ N;
    ei_a : ∀ q l, obs_at DD Θ A q = Some (OLoc l) → ¬ X l;
    ei_nb : ∀ l x, l ∈ N → X x → ¬ StrictBelow (loc_pos x) (loc_pos l);
    ei_ab : ∀ q l x, obs_at DD Θ A q = Some (OLoc l) → X x → ¬ StrictBelow (loc_pos x) q;
    ei_phi : ∀ q x, obs_at DD Θ A q = Some OPhi → X x → pos_region (loc_pos x) ≠ pos_region q
  }.

  (** Restriction (4) for [X]. *)
  Definition XAvoid (bs : list Name) : Prop := ∀ x, X x → Avd x bs.

  Lemma XAvoid_mono bs bs' : bs' ⊆ bs → XAvoid bs → XAvoid bs'.
  Proof. intros Hs H x Hx n Hn Hb. by apply (H x Hx n Hn), Hs. Qed.

  Lemma XAvoid_atom bs x L : XAvoid bs → NAtom L ∈ bs → X x → loc_atom x ≠ L.
  Proof. intros H Hb Hx <-. apply (H x Hx (NAtom (loc_atom x))); [by apply elem_of_cons; left|done]. Qed.

  Lemma XAvoid_region bs x R : XAvoid bs → NRegion R ∈ bs → X x → pos_region (loc_pos x) ≠ R.
  Proof.
    intros H Hb Hx <-. apply (H x Hx (NRegion (pos_region (loc_pos x)))); [|done].
    apply elem_of_cons. right. by apply elem_of_list_singleton.
  Qed.

  Lemma ExtInv_obs Θ A A' N N' : (∀ q, obs_at DD Θ A' q = obs_at DD Θ A q) → (∀ y, y ∈ N' → y ∈ N) →
    ExtInv Θ A N → ExtInv Θ A' N'.
  Proof.
    intros HA HN [Hn Ha Hnb Hab Hphi]. split.
    - intros x Hx Hx'. by apply (Hn x Hx), HN.
    - intros q l Ho. rewrite HA in Ho. by apply (Ha q).
    - intros l x Hl. apply Hnb. by apply HN.
    - intros q l x Ho. rewrite HA in Ho. by apply (Hab q l).
    - intros q x Ho. rewrite HA in Ho. by apply Hphi.
  Qed.

  Lemma ExtInv_proper Θ A A' N N' : AEnvEq A A' → (∀ y, y ∈ N' → y ∈ N) → ExtInv Θ A N → ExtInv Θ A' N'.
  Proof. intros HA. apply ExtInv_obs. intros q. symmetry. by apply obs_proper. Qed.

  (** An update at an observed position [ρ]: writes of [L] at or below
      [ρ], none of them a location of [X], the other observations kept; new
      pending members, none in [X], at or below [ρ]. *)
  Lemma ExtInv_update Θ A N Ac N1 ρ l0 L (w : Pos → bool) :
    ExtInv Θ A N → obs_at DD Θ A ρ = Some (OLoc l0) →
    (∀ q x, w q = true → X x → x ≠ MkLoc L q) →
    (∀ q, w q = true → pos_region q = pos_region ρ ∧ ∃ πc, pos_path q = pos_path ρ ++ πc) →
    (∀ q, w q = true → obs_at DD Θ Ac q = Some (OLoc (MkLoc L q))) →
    (∀ q, w q = false → obs_at DD Θ Ac q = obs_at DD Θ A q) →
    (∀ y, y ∈ N1 → y ∈ N ∨
       (¬ X y ∧ pos_region (loc_pos y) = pos_region ρ ∧ ∃ πc, pos_path (loc_pos y) = pos_path ρ ++ πc)) →
    ExtInv Θ Ac N1.
  Proof.
    intros HI Hρ Hnew Hw Hon Hoff HN1.
    assert (Hbelow : ∀ q x, pos_region q = pos_region ρ → (∃ πc, pos_path q = pos_path ρ ++ πc) → X x →
      ¬ StrictBelow (loc_pos x) q).
    { intros q x Hr (πc & Hp) Hx Hs. apply (ei_ab _ _ _ HI ρ l0 x Hρ Hx). apply (StrictBelow_ext _ _ πc).
      destruct q as [Rq πq]. simpl in *. by rewrite <-Hr, <-Hp. }
    split.
    - intros x Hx Hx1. destruct (HN1 x Hx1) as [Hn|(Hn & _)]; [by apply (ei_n _ _ _ HI x)|done].
    - intros q l Ho Hx. destruct (w q) eqn:E.
      + rewrite (Hon q E) in Ho. injection Ho as <-. by apply (Hnew q _ E Hx).
      + rewrite (Hoff q E) in Ho. by apply (ei_a _ _ _ HI q l).
    - intros y x Hy Hx. destruct (HN1 y Hy) as [Hn|(_ & Hr & Hp)]; [by apply (ei_nb _ _ _ HI)|].
      by apply (Hbelow (loc_pos y)).
    - intros q l x Ho Hx. destruct (w q) eqn:E.
      + destruct (Hw q E) as [Hr Hp]. by apply (Hbelow q).
      + rewrite (Hoff q E) in Ho. by apply (ei_ab _ _ _ HI q l).
    - intros q x Ho Hx. destruct (w q) eqn:E.
      + by rewrite (Hon q E) in Ho.
      + rewrite (Hoff q E) in Ho. by apply (ei_phi _ _ _ HI q).
  Qed.

  (** The same for a [letloc]'s bound atom, which [X] avoids. *)
  Lemma ExtInv_bound Θ A N Ac N1 ρ l0 L (w : Pos → bool) :
    ExtInv Θ A N → obs_at DD Θ A ρ = Some (OLoc l0) → (∀ x, X x → loc_atom x ≠ L) →
    (∀ q, w q = true → pos_region q = pos_region ρ ∧ ∃ πc, pos_path q = pos_path ρ ++ πc) →
    (∀ q, w q = true → obs_at DD Θ Ac q = Some (OLoc (MkLoc L q))) →
    (∀ q, w q = false → obs_at DD Θ Ac q = obs_at DD Θ A q) →
    (∀ y, y ∈ N1 → y ∈ N ∨
       (loc_atom y = L ∧ pos_region (loc_pos y) = pos_region ρ ∧ ∃ πc, pos_path (loc_pos y) = pos_path ρ ++ πc)) →
    ExtInv Θ Ac N1.
  Proof.
    intros HI Hρ HL Hw Hon Hoff HN1. apply (ExtInv_update Θ A N Ac N1 ρ l0 L w HI Hρ); try done.
    - intros q x _ Hx ->. by apply (HL _ Hx).
    - intros y Hy. destruct (HN1 y Hy) as [H|(Ha & H)]; [by left|right]. split; [|done]. intros Hx. by apply (HL y Hx).
  Qed.

  (** T-LetLoc-Start: a region read unstarted, wholly avoided by [X]. *)
  Lemma ExtInv_start Θ A N Ac N1 R L :
    ExtInv Θ A N → obs_at DD Θ A (MkPos R []) = Some OPhi → (∀ x, X x → loc_atom x ≠ L) →
    (∀ q, region_set DD Θ R q = true → obs_at DD Θ Ac q = Some (OLoc (MkLoc L q))) →
    (∀ q, region_set DD Θ R q = false → obs_at DD Θ Ac q = obs_at DD Θ A q) →
    (∀ y, y ∈ N1 → y ∈ N ∨ (loc_atom y = L ∧ pos_region (loc_pos y) = R)) →
    ExtInv Θ Ac N1.
  Proof.
    intros HI Hρ HL Hon Hoff HN1.
    assert (HR : ∀ x, X x → pos_region (loc_pos x) ≠ R) by (intros x Hx; apply (ei_phi _ _ _ HI _ x Hρ Hx)).
    split.
    - intros x Hx Hx1. destruct (HN1 x Hx1) as [Hn|(Ha & _)]; [by apply (ei_n _ _ _ HI x)|by apply (HL x)].
    - intros q l Ho Hx. destruct (region_set DD Θ R q) eqn:E.
      + rewrite (Hon q E) in Ho. injection Ho as <-. by apply (HL _ Hx).
      + rewrite (Hoff q E) in Ho. by apply (ei_a _ _ _ HI q l).
    - intros y x Hy Hx Hs. destruct (HN1 y Hy) as [Hn|(_ & Hr)]; [by apply (ei_nb _ _ _ HI y x)|].
      apply (HR x Hx). by rewrite (proj1 Hs).
    - intros q l x Ho Hx Hs. destruct (region_set DD Θ R q) eqn:E.
      + apply (HR x Hx). rewrite (proj1 Hs). by apply (region_set_region DD Θ R q).
      + rewrite (Hoff q E) in Ho. by apply (ei_ab _ _ _ HI q l x).
    - intros q x Ho Hx. destruct (region_set DD Θ R q) eqn:E.
      + by rewrite (Hon q E) in Ho.
      + rewrite (Hoff q E) in Ho. by apply (ei_phi _ _ _ HI q).
  Qed.
End inv.

Lemma loc_mk_eta l : MkLoc (loc_atom l) (loc_pos l) = l.
Proof. by destruct l. Qed.

Section census.
  Context {DD : Decls} {FD : list FunDecl} (X : Loc → Prop).

  (** Restrictions (1), (3), (5) for [X] at a tree. *)
  Definition RNone (t : rtree TLabel) : Prop :=
    ∀ x, X x → ¬ Subtracted DD t x ∧ ¬ Occupied DD t (loc_pos x) ∧ ¬ Absent t x.

  Lemma AtNode_cases (P : TLabel → Prop) lab ks : AtNode P (RNode lab ks) → P lab ∨ ∃ i k, ks !! i = Some k ∧ AtNode P k.
  Proof.
    intros ([|i p] & lab' & Hl & HP).
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. by left.
    - right. unfold label_at in Hl. simpl in Hl. destruct (ks !! i) as [k|] eqn:Hk; simpl in Hl; [|done].
      exists i, k. split; [done|]. by exists p, lab'.
  Qed.

  Lemma RNone_node lab ks : (∀ x, X x → ¬ NodeSub DD lab x ∧ ¬ NodeOcc DD lab (loc_pos x) ∧ ¬ NodeAbs lab x) →
    (∀ i k, ks !! i = Some k → RNone k) → RNone (RNode lab ks).
  Proof.
    intros Hr Hk x Hx. destruct (Hr x Hx) as (H1 & H2 & H3).
    split_and!; intros H; apply AtNode_cases in H as [H|(i & k & Hki & H)];
      [done|pose proof (Hk i k Hki x Hx); tauto|done|pose proof (Hk i k Hki x Hx); tauto|done|pose proof (Hk i k Hki x Hx); tauto].
  Qed.

  (** A value premise has no restriction. *)
  Lemma val_rnone k : TValid DD FD k → (∃ j v, tconcl k = JExp j ∧ ej_e j = EVal v) → RNone k.
  Proof.
    intros Hv (j & v & Hc & He). destruct k as [lab ks]. unfold tconcl in Hc. simpl in Hc.
    destruct (TValid_shape _ _ Hv) as [(j' & ->)|[(j' & ->)|Hs]].
    - apply adequacy_Var in Hv as [_ ->]. apply RNone_node; [|intros i k Hk; by rewrite lookup_nil in Hk].
      intros x _. simpl. tauto.
    - apply adequacy_ConcLoc in Hv as [_ ->]. apply RNone_node; [|intros i k Hk; by rewrite lookup_nil in Hk].
      intros x _. simpl. tauto.
    - exfalso. repeat match goal with H : _ ∨ _ |- _ => destruct H as [H|H] end;
        repeat match goal with H : ∃ _, _ |- _ => destruct H end; subst; simpl in Hc; try discriminate;
        injection Hc as <-; simpl in He; discriminate.
  Qed.

  (** The goal at a tree. *)
  Definition XGoal (t : rtree TLabel) : Prop :=
    ∀ A N A' N', jin (tconcl t) = Some A → jNin (tconcl t) = Some N → jout (tconcl t) = Some A' →
      jNout (tconcl t) = Some N' → XAvoid X (jbinders (tconcl t)) → ExtInv DD X (judg_theta (tconcl t)) A N →
      RNone t ∧ ExtInv DD X (judg_theta (tconcl t)) A' N'.

  (** T-Var, T-Concrete-Loc. *)
  Lemma c_value lab ks : TValid DD FD (RNode lab ks) → lrule lab = RVar ∨ lrule lab = RConcLoc → XGoal (RNode lab ks).
  Proof.
    intros Hv Hr A N A' N' Hin HN Hout HN' _ HI.
    assert (Hval : ∀ j, lab = MkTLabel RVar (JExp j) ∨ lab = MkTLabel RConcLoc (JExp j) →
      AlCtxEq (ej_out j) (ej_in j) → RNone (RNode lab ks) ∧ ExtInv DD X (judg_theta (tconcl (RNode lab ks))) A' N').
    { intros j Hl HO. destruct j as [Θ G [A0 N0 U0] e t [A0' N0' U0']].
      assert (Hl' : lconcl lab = JExp (MkEJ Θ G (MkAlCtx A0 N0 U0) e t (MkAlCtx A0' N0' U0'))) by (by destruct Hl as [-> | ->]).
      unfold tconcl in Hin, HN, Hout, HN', HI |- *. simpl in Hin, HN, Hout, HN', HI |- *. rewrite Hl' in Hin, HN, Hout, HN', HI |- *.
      simpl in Hin, HN, Hout, HN', HI |- *.
      injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
      destruct HO as (HA & HNe & _). simpl in HA, HNe. split.
      - apply RNone_node; [intros x _; destruct Hl as [-> | ->]; simpl; tauto|].
        intros i k Hk. destruct Hl as [-> | ->].
        + apply adequacy_Var in Hv as [_ ->]. by rewrite lookup_nil in Hk.
        + apply adequacy_ConcLoc in Hv as [_ ->]. by rewrite lookup_nil in Hk.
      - apply (ExtInv_proper DD X Θ A0 A0' N0 N0'); [by symmetry|intros y; by rewrite HNe|done]. }
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|Hs]].
    - apply (Hval j); [by left|]. pose proof Hv as Hv'. apply adequacy_Var in Hv' as [Hr' _].
      destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] t Ω']; try done. by destruct Hr' as (_ & _ & _ & HO).
    - apply (Hval j); [by right|]. pose proof Hv as Hv'. apply adequacy_ConcLoc in Hv' as [Hr' _].
      destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] t Ω']; try done. by destruct Hr' as (_ & _ & _ & HO).
    - exfalso. repeat match goal with H : _ ∨ _ |- _ => destruct H as [H|H] end;
        repeat match goal with H : ∃ _, _ |- _ => destruct H end; subst; simpl in Hr; discriminate.
  Qed.

  (** T-App: its output family is its pending output or strictly beneath it. *)
  Lemma c_app ts xs ef Θ Γ Σ C A N U f locs args t A' N' U' ks :
    TValid DD FD (RNode (MkTLabel (RApp ts xs ef)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U')))) ks) →
    XGoal (RNode (MkTLabel (RApp ts xs ef)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U')))) ks).
  Proof.
    intros Hv A0 N0 A0' N0' Hin HN Hout HN' _ HI. simpl in Hin, HN, Hout, HN', HI.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_App in Hv' as (Hr & Hlen & Hks).
    unfold Rule_App in Hr. simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HlN & _ & _ & _ & HA' & HNm & _).
    split.
    - apply RNone_node.
      + intros x Hx. unfold NodeSub, NodeOcc, NodeAbs. simpl. split_and!; [| |tauto].
        * intros (π'' & _ & ->). destruct (decide (π'' = [])) as [->|Hne].
          -- rewrite pos_extend_nil', loc_mk_eta in Hx. by apply (ei_n _ _ _ _ _ HI _ Hx).
          -- apply (ei_nb _ _ _ _ _ HI _ _ HlN Hx). by apply StrictBelow_extend.
        * intros (πc & _ & Hne & Hq). apply (ei_nb _ _ _ _ _ HI _ _ HlN Hx). rewrite Hq. by apply StrictBelow_extend.
      + intros i k Hk. destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hks i v k Hvi Hk) as (Hvk & a & l' & _ & _ & Hp). apply (val_rnone _ Hvk).
        apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & -> & _). by eexists _, v.
    - apply (ExtInv_proper DD X Θ A A' N N'); [by symmetry| |done]. intros y Hy. by apply HNm in Hy as [? _].
  Qed.

  (** T-DataConstructor: its subtracted locations are pending or strictly
      beneath its pending destination; its descendant write installs the
      destination's atom at or below it. *)
  Lemma c_data τs Ls Ls' Θ Γ Σ C A N U K l args t A' N' U' ks :
    TValid DD FD (RNode (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')))) ks) →
    XGoal (RNode (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')))) ks).
  Proof.
    intros Hv A0 N0 A0' N0' Hin HN Hout HN' _ HI. simpl in Hin, HN, Hout, HN', HI.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_Data in Hv' as (Hr & Hlen & Hks).
    unfold Rule_Data in Hr. simpl in Hr.
    destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HlN & H11 & HLs & H13 & Hp1 & Hp0 & H16 & H17 & HA' & HNm & H20).
    set (m := num_factored τs (lty_ty t)) in *.
    assert (Hobs : ∃ l0, obs_at DD Θ A (loc_pos l) = Some (OLoc l0)).
    { destruct (Nat.eq_dec (length args - m) 0) as [Hg|Hg].
      - destruct (Hp0 Hg) as (a & _ & Ho & _). eexists. by apply obs_at_spec.
      - destruct (Hp1 ltac:(lia)) as (a & _ & Ho). eexists. by apply obs_at_spec. }
    destruct Hobs as [l0 Hobs].
    assert (Hbl : ∀ x, X x → ¬ StrictBelow (loc_pos x) (loc_pos l)) by (intros x Hx; by apply (ei_nb _ _ _ _ _ HI l x HlN)).
    split.
    - apply RNone_node.
      + intros x Hx. unfold NodeSub, NodeOcc, NodeAbs. simpl. split_and!; [| |tauto].
        * intros [->|[(a & Ha & ->)|(K' & j' & π' & _ & _ & ->)]].
          -- by apply (ei_n _ _ _ _ _ HI _ Hx).
          -- apply elem_of_list_lookup in Ha as [jj Hjj]. pose proof (lookup_lt_Some _ _ _ Hjj) as Hjl.
             apply (ei_n _ _ _ _ _ HI _ Hx). apply (HLs (S jj) a); [lia|lia|by rewrite Nat.sub_1_r].
          -- apply (Hbl _ Hx). simpl. by apply StrictBelow_extend.
        * intros (π' & _ & Hne & Hq). apply (Hbl _ Hx). rewrite Hq. by apply StrictBelow_extend.
      + intros i k Hk. destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hks i v k Hvi Hk) as (Hvk & Hi1 & Hi2). apply (val_rnone _ Hvk).
        destruct (decide (i < m)) as [Hi|Hi].
        * destruct (Hi1 Hi) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & -> & _). by eexists _, v.
        * destruct (Hi2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & -> & _). by eexists _, v.
    - destruct (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) as [Ad|] eqn:Hd; [|done].
      simpl in HA'.
      apply (ExtInv_proper DD X Θ Ad A' N' N'); [done|intros y Hy; exact Hy|].
      apply (ExtInv_update DD X Θ A N Ad N' (loc_pos l) l0 (loc_atom l) (desc_set DD Θ (loc_pos l)) HI Hobs).
      + intros q x Hq Hx ->. apply desc_set_region in Hq as Hr. unfold desc_set in Hq. apply bool_decide_eq_true in Hq.
        destruct Hq as [_ (τR & _ & (τ & πc & _ & _ & Hp))]. destruct (decide (πc = [])) as [->|Hne].
        -- apply (ei_n _ _ _ _ _ HI _ Hx). rewrite app_nil_r in Hp. replace q with (loc_pos l); [by rewrite loc_mk_eta|].
           destruct q as [Rq πq]. destruct l as [La [Rl πl]]. simpl in *. by subst.
        -- apply (Hbl _ Hx). split; [done|]. by exists πc.
      + intros q Hq. split; [by apply (desc_set_region DD Θ)|]. unfold desc_set in Hq. apply bool_decide_eq_true in Hq.
        destruct Hq as [_ (τR & _ & (τ & πc & _ & _ & Hp))]. by exists πc.
      + intros q Hq. by apply (desc_own A (loc_pos l) (loc_atom l) Ad q Hd).
      + intros q Hq. by apply (desc_off A (loc_pos l) (loc_atom l) Ad q Hd).
      + intros y Hy. left. by apply HNm in Hy as [? _].
  Qed.

  Lemma RNone_root_none lab ks : (∀ x, ¬ NodeSub DD lab x ∧ ¬ NodeOcc DD lab (loc_pos x) ∧ ¬ NodeAbs lab x) →
    (∀ i k, ks !! i = Some k → RNone k) → RNone (RNode lab ks).
  Proof. intros H Hk. apply RNone_node; [intros x _; apply H|done]. Qed.

  Lemma DescAt_split Θ ρ q : DescAt DD Θ ρ q → ∃ πc, q = pos_path ρ ++ πc.
  Proof. intros (τR & _ & (τ & πc & _ & _ & ->)). by exists πc. Qed.

  Lemma desc_set_split Θ ρ q : desc_set DD Θ ρ q = true → pos_region q = pos_region ρ ∧ ∃ πc, pos_path q = pos_path ρ ++ πc.
  Proof.
    intros Hq. split; [by apply (desc_set_region DD Θ)|]. unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [_ Hd].
    by apply (DescAt_split Θ).
  Qed.

  (** T-LetLoc-Start. *)
  Lemma c_start Θ Γ Σ C A N U l R τ e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel RStart
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t (MkAlCtx A' N' U')))) [k]) →
    XGoal k →
    XGoal (RNode (MkTLabel RStart
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    intros Hv IH A0 N0 A0' N0' Hin HN Hout HN' HXa HI. simpl in Hin, HN, Hout, HN', HI, HXa.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_Start in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hpos & Hobs & HΘ & _ & _ & _).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & HNc & <- & HO).
    destruct (a_start DD Θ A R (loc_atom l)) as [Ac0|] eqn:Hu; [|done]. simpl in HAc.
    assert (HL : ∀ x, X x → loc_atom x ≠ loc_atom l) by (intros x Hx; apply (XAvoid_atom X _ x _ HXa); [set_solver|done]).
    assert (HIc : ExtInv DD X Θ Ac Nc).
    { apply (ExtInv_proper DD X Θ Ac0 Ac Nc Nc HAc); [done|].
      apply (ExtInv_start DD X Θ A N Ac0 Nc R (loc_atom l) HI); [by apply obs_at_spec|done| | |].
      - intros q Hq. by apply (start_own A R (loc_atom l) Ac0 q Hu).
      - intros q Hq. by apply (start_off A R (loc_atom l) Ac0 q Hu).
      - intros y Hy. apply HNc in Hy as [Hy|(π & _ & ->)]; [by left|by right]. }
    destruct (IH Ac Nc (ac_A Oc) (ac_N Oc)) as [Hk HOk]; rewrite ?Hc; try done.
    { simpl. apply (XAvoid_mono X (NAtom (loc_atom l) :: expr_binders e)); [set_solver|done]. }
    split.
    - apply RNone_root_none; [intros x; unfold NodeSub, NodeOcc, NodeAbs; simpl; tauto|].
      intros i k' Hk'. destruct i as [|[]]; simpl in Hk'; try discriminate. by injection Hk' as <-.
    - rewrite Hc in HOk. simpl in HOk. destruct HO as (HA & HNe & _). simpl in HA, HNe.
      apply (ExtInv_proper DD X Θ (ac_A Oc) A' (ac_N Oc) N'); [by symmetry|intros y; by rewrite HNe|done].
  Qed.

  (** T-LetLoc-Advance-Tags: its subtracted members and constrained
      positions are strictly beneath its observed read. *)
  Lemma c_tags τs L0 Θ Γ Σ C A N U l l' K e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel (RTags τs L0)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t (MkAlCtx A' N' U')))) [k]) →
    XGoal k →
    XGoal (RNode (MkTLabel (RTags τs L0)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    intros Hv IH A0 N0 A0' N0' Hin HN Hout HN' HXa HI. simpl in Hin, HN, Hout, HN', HI, HXa.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_Tags in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hpos & Hobs & _).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & HNc & <- & HO).
    set (ρ := loc_pos l) in *. apply obs_at_spec in Hobs.
    destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) as [Ac0|] eqn:Hu; [|done]. simpl in HAc.
    assert (HL : ∀ x, X x → loc_atom x ≠ loc_atom l) by (intros x Hx; apply (XAvoid_atom X _ x _ HXa); [set_solver|done]).
    assert (HIc : ExtInv DD X Θ Ac Nc).
    { apply (ExtInv_proper DD X Θ Ac0 Ac Nc Nc HAc); [done|].
      apply (ExtInv_bound DD X Θ A N Ac0 Nc ρ l' (loc_atom l) (desc_set DD Θ ρ) HI Hobs HL).
      - intros q Hq. by apply desc_set_split in Hq.
      - intros q Hq. by apply (desc_own A ρ (loc_atom l) Ac0 q Hu).
      - intros q Hq. by apply (desc_off A ρ (loc_atom l) Ac0 q Hu).
      - intros y Hy. apply HNc in Hy as [[Hy|(q & Hq & ->)] _]; [by left|right].
        split_and!; [done|done|]. by apply (DescAt_split Θ). }
    destruct (IH Ac Nc (ac_A Oc) (ac_N Oc)) as [Hk HOk]; rewrite ?Hc; try done.
    { simpl. apply (XAvoid_mono X (NAtom (loc_atom l) :: expr_binders e)); [set_solver|done]. }
    split.
    - apply RNone_node.
      + intros x Hx. unfold NodeSub, NodeOcc, NodeAbs. simpl. split_and!; [| |tauto].
        * intros (κ & π' & _ & _ & ->). apply (ei_ab _ _ _ _ _ HI ρ l' _ Hobs Hx). simpl. by apply StrictBelow_extend.
        * intros (κ & π' & _ & Hq). apply (ei_ab _ _ _ _ _ HI ρ l' _ Hobs Hx). rewrite Hq. by apply StrictBelow_extend.
      + intros i k' Hk'. destruct i as [|[]]; simpl in Hk'; try discriminate. by injection Hk' as <-.
    - rewrite Hc in HOk. simpl in HOk. destruct HO as (HA & HNe & _). simpl in HA, HNe.
      apply (ExtInv_proper DD X Θ (ac_A Oc) A' (ac_N Oc) N'); [by symmetry|intros y; by rewrite HNe|done].
  Qed.

  (** T-LetLoc-Advance-Field. *)
  Lemma c_field Θ Γ Σ C A N U l l' K jj t0 e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel RField
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t (MkAlCtx A' N' U')))) [k]) →
    XGoal k →
    XGoal (RNode (MkTLabel RField
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    intros Hv IH A0 N0 A0' N0' Hin HN Hout HN' HXa HI. simpl in Hin, HN, Hout, HN', HI, HXa.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_Field in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hpos & _ & Hobs & _).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & <- & <- & HO).
    set (ρ := loc_pos l) in *. apply obs_at_spec in Hobs.
    destruct (a_point DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) as [Ac0|] eqn:Hu; [|done]. simpl in HAc.
    assert (HL : ∀ x, X x → loc_atom x ≠ loc_atom l) by (intros x Hx; apply (XAvoid_atom X _ x _ HXa); [set_solver|done]).
    assert (HIc : ExtInv DD X Θ Ac (N ∪ {[l]})).
    { apply (ExtInv_proper DD X Θ Ac0 Ac (N ∪ {[l]}) (N ∪ {[l]}) HAc); [done|].
      apply (ExtInv_bound DD X Θ A N Ac0 (N ∪ {[l]}) ρ l' (loc_atom l) (λ q, bool_decide (q = ρ)) HI Hobs HL).
      - intros q Hq. apply bool_decide_eq_true in Hq as ->. split; [done|]. exists []. by rewrite app_nil_r.
      - intros q Hq. by apply (point_own' Θ A Ac0 ρ (loc_atom l) q Hu).
      - intros q Hq. by apply (point_off' Θ A Ac0 ρ (loc_atom l) q Hu).
      - intros y [Hy| ->%elem_of_singleton]%elem_of_union; [by left|right]. split_and!; [done|done|].
        exists []. by rewrite app_nil_r. }
    destruct (IH Ac (N ∪ {[l]}) (ac_A Oc) (ac_N Oc)) as [Hk HOk]; rewrite ?Hc; try done.
    { simpl. apply (XAvoid_mono X (NAtom (loc_atom l) :: expr_binders e)); [set_solver|done]. }
    split.
    - apply RNone_root_none; [intros x; unfold NodeSub, NodeOcc, NodeAbs; simpl; tauto|].
      intros i k' Hk'. destruct i as [|[]]; simpl in Hk'; try discriminate. by injection Hk' as <-.
    - rewrite Hc in HOk. simpl in HOk. destruct HO as (HA & HNe & _). simpl in HA, HNe.
      apply (ExtInv_proper DD X Θ (ac_A Oc) A' (ac_N Oc) N'); [by symmetry|intros y; by rewrite HNe|done].
  Qed.

  (** T-LetLoc-After: its constrained positions are strictly beneath its
      observed read; its absent location is the observed one. *)
  Lemma c_after Θ Γ Σ C A N U l t' e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel RAfter
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t (MkAlCtx A' N' U')))) [k]) →
    XGoal k →
    XGoal (RNode (MkTLabel RAfter
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    intros Hv IH A0 N0 A0' N0' Hin HN Hout HN' HXa HI. simpl in Hin, HN, Hout, HN', HI, HXa.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_After in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (Hpos & Hobs & _).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & HNc & <- & HO).
    set (ρ := loc_pos l) in *. apply obs_at_spec in Hobs.
    destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) as [Ac0|] eqn:Hu; [|done]. simpl in HAc.
    assert (HL : ∀ x, X x → loc_atom x ≠ loc_atom l) by (intros x Hx; apply (XAvoid_atom X _ x _ HXa); [set_solver|done]).
    assert (HIc : ExtInv DD X Θ Ac Nc).
    { apply (ExtInv_proper DD X Θ Ac0 Ac Nc Nc HAc); [done|].
      apply (ExtInv_bound DD X Θ A N Ac0 Nc ρ (lty_loc t') (loc_atom l) (desc_set DD Θ ρ) HI Hobs HL).
      - intros q Hq. by apply desc_set_split in Hq.
      - intros q Hq. by apply (desc_own A ρ (loc_atom l) Ac0 q Hu).
      - intros q Hq. by apply (desc_off A ρ (loc_atom l) Ac0 q Hu).
      - intros y Hy. apply HNc in Hy as [Hy|(q & Hq & ->)]; [by left|right].
        split_and!; [done|done|]. by apply (DescAt_split Θ). }
    destruct (IH Ac Nc (ac_A Oc) (ac_N Oc)) as [Hk HOk]; rewrite ?Hc; try done.
    { simpl. apply (XAvoid_mono X (NAtom (loc_atom l) :: expr_binders e)); [set_solver|done]. }
    split.
    - apply RNone_node.
      + intros x Hx. unfold NodeSub, NodeOcc, NodeAbs. simpl. split_and!; [tauto| |].
        * intros (πc & _ & Hne & Hq). apply (ei_ab _ _ _ _ _ HI ρ _ _ Hobs Hx). rewrite Hq. by apply StrictBelow_extend.
        * intros ->. by apply (ei_a _ _ _ _ _ HI ρ _ Hobs).
      + intros i k' Hk'. destruct i as [|[]]; simpl in Hk'; try discriminate. by injection Hk' as <-.
    - rewrite Hc in HOk. simpl in HOk. destruct HO as (HA & HNe & _). simpl in HA, HNe.
      apply (ExtInv_proper DD X Θ (ac_A Oc) A' (ac_N Oc) N'); [by symmetry|intros y; by rewrite HNe|done].
  Qed.

  (** T-Pattern. *)
  Lemma c_pattern Θ s Γ Σ C A N U K bs e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel RPattern
      (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) (PClause K bs e) t (MkAlCtx A' N' U')))) [k]) →
    XGoal k →
    XGoal (RNode (MkTLabel RPattern
      (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) (PClause K bs e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    intros Hv IH A0 N0 A0' N0' Hin HN Hout HN' HXa HI. simpl in Hin, HN, Hout, HN', HI, HXa.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_Pattern in Hv' as (_ & k0 & [= <-] & Hvk & Hp).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & <- & <- & HO).
    destruct (IH Ac N (ac_A Oc) (ac_N Oc)) as [Hk HOk]; rewrite ?Hc; try done.
    { simpl. apply (XAvoid_mono X (pat_binders_names (PClause K bs e))); [simpl; set_solver|done]. }
    { by apply (ExtInv_proper DD X Θ A Ac N N). }
    split.
    - apply RNone_root_none; [intros x; unfold NodeSub, NodeOcc, NodeAbs; simpl; tauto|].
      intros i k' Hk'. destruct i as [|[]]; simpl in Hk'; try discriminate. by injection Hk' as <-.
    - rewrite Hc in HOk. simpl in HOk. destruct HO as (HA & HNe & _). simpl in HA, HNe.
      apply (ExtInv_proper DD X Θ (ac_A Oc) A' (ac_N Oc) N'); [by symmetry|intros y; by rewrite HNe|done].
  Qed.

  (** T-Let: the second premise at the first's output. *)
  Lemma c_let mid Θ Γ Σ C A N U x t1 e1 e2 t A' N' U' k0 k1 :
    TValid DD FD (RNode (MkTLabel (RLet mid)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 e1 e2) t (MkAlCtx A' N' U')))) [k0; k1]) →
    XGoal k0 → XGoal k1 →
    XGoal (RNode (MkTLabel (RLet mid)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 e1 e2) t (MkAlCtx A' N' U')))) [k0; k1]).
  Proof.
    intros Hv IH0 IH1 A0 N0 A0' N0' Hin HN Hout HN' HXa HI. simpl in Hin, HN, Hout, HN', HI, HXa.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_Let in Hv' as (k0' & k1' & [= <- <-] & Hv0 & Hv1 & H0 & H1).
    apply ExpPrem_inv in H0 as (G0 & Ac0 & Nc0 & Uc0 & O0 & Hc0 & <- & HA0 & <- & <- & HO0).
    apply ExpPrem_inv in H1 as (G1 & M1 & Nc1 & Uc1 & O1 & Hc1 & <- & HM1 & <- & <- & HO1).
    simpl in HA0.
    destruct (IH0 Ac0 N (ac_A O0) (ac_N O0)) as [Hk0 HI0]; rewrite ?Hc0; try done.
    { simpl. apply (XAvoid_mono X (NVar x :: expr_binders e1 ++ expr_binders e2)); [set_solver|done]. }
    { by apply (ExtInv_proper DD X Θ A Ac0 N N). }
    rewrite Hc0 in HI0. simpl in HI0. destruct HO0 as (HA0' & HN0' & _).
    destruct (IH1 M1 (ac_N mid) (ac_A O1) (ac_N O1)) as [Hk1 HI1]; rewrite ?Hc1; try done.
    { simpl. apply (XAvoid_mono X (NVar x :: expr_binders e1 ++ expr_binders e2)); [set_solver|done]. }
    { apply (ExtInv_proper DD X Θ (ac_A O0) M1 (ac_N O0) (ac_N mid)); [by etrans|intros y; by rewrite HN0'|done]. }
    split.
    - apply RNone_root_none; [intros y; unfold NodeSub, NodeOcc, NodeAbs; simpl; tauto|].
      intros i k' Hk'. destruct i as [|[|[]]]; simpl in Hk'; try discriminate; injection Hk' as <-; done.
    - rewrite Hc1 in HI1. simpl in HI1. destruct HO1 as (HA & HNe & _). simpl in HA, HNe.
      apply (ExtInv_proper DD X Θ (ac_A O1) A' (ac_N O1) N'); [by symmetry|intros y; by rewrite HNe|done].
  Qed.

  (** T-Case: every clause at the shared input; the first clause's output
      is the shared output. *)
  Lemma c_case s Θ G A N U v pats t A' N' U' ks :
    TValid DD FD (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G (MkAlCtx A N U) (ECase v pats) t (MkAlCtx A' N' U')))) ks) →
    ClauseComplete (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G (MkAlCtx A N U) (ECase v pats) t (MkAlCtx A' N' U')))) ks) →
    (∀ i k, ks !! i = Some k → XGoal k) →
    XGoal (RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G (MkAlCtx A N U) (ECase v pats) t (MkAlCtx A' N' U')))) ks).
  Proof.
    intros Hv Hcc IH A0 N0 A0' N0' Hin HN Hout HN' HXa HI. simpl in Hin, HN, Hout, HN', HI, HXa.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_Case in Hv' as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks).
    apply ClauseComplete_node in Hcc as [Hn _]. specialize (Hn (length pats) eq_refl).
    assert (Hcl : ∀ i p k, pats !! i = Some p → ks !! S i = Some k → RNone k ∧ ExtInv DD X Θ A' N').
    { intros i p k Hp Hk. destruct (Hks i p k Hp Hk) as (Hvk & Hpp).
      apply PatPrem_inv in Hpp as (Gc & Ac & Nc & Uc & Oc & Hc & <- & HAc & <- & <- & HO).
      destruct (IH (S i) k Hk Ac N (ac_A Oc) (ac_N Oc)) as [Hk' HOk]; rewrite ?Hc; try done.
      - simpl. apply (XAvoid_mono X (mjoin (List.map pat_binders_names pats))); [|done].
        by apply (binders_clause pats i p).
      - by apply (ExtInv_proper DD X Θ A Ac N N).
      - split; [done|]. rewrite Hc in HOk. simpl in HOk. destruct HO as (HA & HNe & _). simpl in HA, HNe.
        apply (ExtInv_proper DD X Θ (ac_A Oc) A' (ac_N Oc) N'); [by symmetry|intros y; by rewrite HNe|done]. }
    split.
    - apply RNone_root_none; [intros y; unfold NodeSub, NodeOcc, NodeAbs; simpl; tauto|].
      intros [|i] k Hk.
      + rewrite Hk0 in Hk. injection Hk as <-. apply (val_rnone _ Hv0).
        apply ExpPrem_inv in H0 as (G0 & Ac & Nc & Uc & Oc & -> & _). by eexists _, v.
      + destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
        by apply (Hcl i p k Hp).
    - destruct (lookup_lt_is_Some_2 pats 0) as [p Hp]; [lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [lia|]. by apply (Hcl 0 p k Hp).
  Qed.

  (** T-LetRegion: the body at [Θ[R ↦ τ]] and [R] unstarted, which [X]
      avoids; the output observes nothing at [R]. *)
  Lemma c_letregion A2 U2 Θ G A N U R τa e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel (RLetRegion A2 U2)
      (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U')))) [k]) →
    XGoal k →
    XGoal (RNode (MkTLabel (RLetRegion A2 U2)
      (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U')))) [k]).
  Proof.
    intros Hv IH A0 N0 A0' N0' Hin HN Hout HN' HXa HI. simpl in Hin, HN, Hout, HN', HI, HXa.
    injection Hin as <-. injection HN as <-. injection Hout as <-. injection HN' as <-.
    pose proof Hv as Hv'. apply adequacy_LetRegion in Hv' as (Hr & k0 & [= <-] & Hvk & Hp).
    destruct Hr as (HΘ & _ & _ & _ & _ & HA' & _).
    apply ExpPrem_inv in Hp as (G0 & Ac & Nc & Uc & Oc & Hc & <- & HAc & <- & <- & (HO1 & HO2 & HO3)).
    apply insert_cases in HAc as [HAR HAc].
    set (Θ' := <[R := τa]> Θ) in *.
    assert (HXR : ∀ x, X x → pos_region (loc_pos x) ≠ R) by (intros x Hx; apply (XAvoid_region X _ x R HXa); [set_solver|done]).
    assert (Hne : ∀ Y q, pos_region q ≠ R → obs_at DD Θ' (<[R := Unstarted]> Y) q = obs_at DD Θ Y q).
    { intros Y q Hq. rewrite obs_insert_ne by done. apply obs_theta_agree. by apply lookup_insert_ne. }
    assert (Hat : ∀ Y q o, pos_region q = R → obs_at DD Θ' (<[R := Unstarted]> Y) q = Some o → o = OPhi).
    { intros Y q o Hq Ho. unfold obs_at in Ho. apply observe_spec in Ho as (τR & _ & _ & [[_ ->]|(f & L & HA & _)]); [done|].
      rewrite Hq, lookup_insert in HA. discriminate. }
    assert (HIc : ExtInv DD X Θ' Ac N).
    { apply (ExtInv_obs DD X Θ' (<[R := Unstarted]> A) Ac N N); [intros q; by apply obs_proper|done|].
      split.
      - apply (ei_n _ _ _ _ _ HI).
      - intros q l Ho. destruct (decide (pos_region q = R)) as [Hq|Hq]; [by apply (Hat A q) in Ho|].
        rewrite Hne in Ho by done. by apply (ei_a _ _ _ _ _ HI q).
      - apply (ei_nb _ _ _ _ _ HI).
      - intros q l x Ho. destruct (decide (pos_region q = R)) as [Hq|Hq]; [by apply (Hat A q) in Ho|].
        rewrite Hne in Ho by done. by apply (ei_ab _ _ _ _ _ HI q l).
      - intros q x Ho Hx. destruct (decide (pos_region q = R)) as [Hq|Hq]; [rewrite Hq; by apply HXR|].
        rewrite Hne in Ho by done. by apply (ei_phi _ _ _ _ _ HI q). }
    destruct (IH Ac N (ac_A Oc) (ac_N Oc)) as [Hk HOk]; rewrite ?Hc; try done.
    { simpl. apply (XAvoid_mono X (NRegion R :: expr_binders e)); [set_solver|done]. }
    rewrite Hc in HOk. simpl in HOk. simpl in HO2.
    (* the output observes the body's output off [R], nothing at [R] *)
    assert (Hout' : ∀ q, pos_region q ≠ R → obs_at DD Θ A' q = obs_at DD Θ' (ac_A Oc) q).
    { intros q Hq. rewrite (obs_proper _ _ _ q HA'), (obs_proper _ _ _ q HO1). unfold a_remove.
      rewrite obs_delete_ne by done. apply obs_theta_agree. symmetry. by apply lookup_insert_ne. }
    assert (HoutR : ∀ q, pos_region q = R → obs_at DD Θ A' q = None) by (intros q Hq; apply obs_theta_none; by rewrite Hq).
    split.
    - apply RNone_root_none; [intros y; unfold NodeSub, NodeOcc, NodeAbs; simpl; tauto|].
      intros i k' Hk'. destruct i as [|[]]; simpl in Hk'; try discriminate. by injection Hk' as <-.
    - split.
      + intros x Hx. rewrite <-HO2. by apply (ei_n _ _ _ _ _ HOk).
      + intros q l Ho. destruct (decide (pos_region q = R)) as [Hq|Hq]; [by rewrite HoutR in Ho|].
        rewrite Hout' in Ho by done. by apply (ei_a _ _ _ _ _ HOk q).
      + intros l x Hl. rewrite <-HO2 in Hl. by apply (ei_nb _ _ _ _ _ HOk).
      + intros q l x Ho. destruct (decide (pos_region q = R)) as [Hq|Hq]; [by rewrite HoutR in Ho|].
        rewrite Hout' in Ho by done. by apply (ei_ab _ _ _ _ _ HOk q l).
      + intros q x Ho. destruct (decide (pos_region q = R)) as [Hq|Hq]; [by rewrite HoutR in Ho|].
        rewrite Hout' in Ho by done. by apply (ei_phi _ _ _ _ _ HOk q).
  Qed.

  (** ** The census *)

  Theorem ext_census t : TValid DD FD t → ClauseComplete t → XGoal t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc. rewrite Forall_forall in IH.
    assert (Hcck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros i k Hk; by apply (ClauseComplete_child lab ks i k)).
    assert (IHk : ∀ i k, ks !! i = Some k → XGoal k).
    { intros i k Hk. apply IH; [by eapply elem_of_list_lookup_2| |by apply (Hcck i)].
      apply TValid_node in Hv as [_ Hf]. by eapply Forall_lookup_1. }
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - apply c_value; [done|by left].
    - apply c_value; [done|by right].
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & f & locs & args & t & [A' N' U'] & ->). by apply c_app.
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->). by apply c_data.
    - destruct Hs as (mid & Θ & Γ & Σ & C & [A N U] & x & t1 & e1 & e2 & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Let in Hv' as (k0 & k1 & -> & _).
      apply c_let; [done|by apply (IHk 0)|by apply (IHk 1)].
    - destruct Hs as (Θ & s & Γ & Σ & C & [A N U] & K & bs & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Pattern in Hv' as (_ & k & -> & _). apply c_pattern; [done|by apply (IHk 0)].
    - destruct Hs as (s & Θ & G & [A N U] & v & pats & t & [A' N' U'] & ->). by apply c_case.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Start in Hv' as (_ & k & -> & _). apply c_start; [done|by apply (IHk 0)].
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Tags in Hv' as (_ & k & -> & _). apply c_tags; [done|by apply (IHk 0)].
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_Field in Hv' as (_ & k & -> & _). apply c_field; [done|by apply (IHk 0)].
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_After in Hv' as (_ & k & -> & _). apply c_after; [done|by apply (IHk 0)].
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & [A' N' U'] & ->).
      pose proof Hv as Hv'. apply adequacy_LetRegion in Hv' as (_ & k & -> & _). apply c_letregion; [done|by apply (IHk 0)].
    - destruct Hs as (Nb & Θ & fd & ->). intros A N A' N' Hin. discriminate.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). intros A N A' N' Hin. discriminate.
  Qed.

  (** lem:transport's restrictions (1), (3), (5) for [X], from the census's
      invariant at the input and avoidance (restriction 4). *)
  Corollary census_restrictions t Θ G A N U e τ A' N' U' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
    XAvoid X (expr_binders e) → ExtInv DD X Θ A N →
    (∀ x, X x → ¬ Subtracted DD t x) ∧ (∀ x, X x → ¬ Occupied DD t (loc_pos x)) ∧ (∀ x, X x → ¬ Absent t x) ∧
    ExtInv DD X Θ A' N'.
  Proof.
    intros Hv Hcc Hc HXa HI. destruct (ext_census t Hv Hcc A N A' N') as [Hr HO]; rewrite ?Hc; try done.
    split_and!; [intros x Hx; apply (proj1 (Hr x Hx))|intros x Hx; apply (proj1 (proj2 (Hr x Hx)))|intros x Hx; apply (proj2 (proj2 (Hr x Hx)))|by rewrite Hc in HO].
  Qed.
End census.
