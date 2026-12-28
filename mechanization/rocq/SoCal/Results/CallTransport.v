(** * Call-specific allocation transport

    lem:preservation-ap's Transport step (Lean [ap_transport],
    [ap_transportR], [Results/ApTransport.lean],
    [Results/ApTransportRegion.lean]) as a reusable theorem with explicit
    hypotheses ([call_transport]): a carried body derivation [D_s] at the
    output family's allocation environment [A_s] and pending set [F],
    ending at [A_s] (observationally) and [∅], is carried to the caller's
    replacement state.

    The replacement ([call_aenv]) is the caller's [A] with the output
    family written: a descendant-set update at [ρ_out] with [L_out]'s atom,
    not a replacement of the whole region. It is defined where [A] observes
    a location at [ρ_out]; it observes [L_out]'s atom at every position of
    [Desc(ρ_out)] and [A]'s observation everywhere else, entries of the same
    region outside the output subtree included ([call_aenv_in],
    [call_aenv_out]); it is of its sort and keys exactly [A]'s regions.

    [Δ_N = N ∖ F]. The pending input is [F ∪ Δ_N = N ∪ F] and the output
    [∅ ∪ Δ_N = N ∖ F]; [F ⊆ N] is neither assumed nor used.

    The transport's hypotheses are derived, not assumed:
    - agreement: every [MustAgree(D_s)] position is observed at [A_s]
      ([MustAgree_defined]), so it is an output-family position, where the
      replacement observes the same location;
    - avoidance: an entry the replacement does not share with [A_s] is
      [A]'s own, off the output family, at a region of [dom Θ] (so not a
      local region of the body, which stand outside [dom Θ]) on an atom the
      body does not bind; the replacement keys [A]'s regions, all in
      [dom Θ];
    - restrictions (1), (3), (5) for [Δ_N]: the pending-extension census
      ([census_restrictions]) from its initial invariant: [Δ_N] holds no
      member of [F], and no member strictly beneath an output-family
      position, because T-App's sole-occupancy premise puts every pending
      member strictly beneath [ρ_out] in [F] ([below_out]: typed pending
      positions split at [ρ_out]); pending members at [ρ_out] itself, on
      another atom, are allowed and stay in [Δ_N];
    - restriction (4): [Δ_N]'s atoms are not the body's binders, and its
      regions are in [dom Θ].
    The output is pointwise equal to the replacement ([AEnvEq]): on
    [W(D_s)] it observes [A_s], and [W(D_s)] lies in the output family's
    positions ([writes_in], local regions included); off [W(D_s)] it
    observes the replacement; it keys the replacement's regions; both are
    of their sort ([AEnvEq_of_obs]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Traces Results.Traces Effects Results.Effects Results.StoreWF
  Results.OutputAtoms Results.Weaken Results.TraceMap Results.TraceDom Results.TransportDefs Results.Transport
  Results.PendingCensus Results.WritesIn.

Lemma Desc_trans DD τR π π1 π2 : Desc DD τR π π1 → Desc DD τR π1 π2 → Desc DD τR π π2.
Proof.
  intros (τ & πc1 & Ht & Hp1 & ->) (τ1 & πc2 & Ht1 & Hp2 & ->).
  apply TypeAt_app_inv in Ht1 as (τ0 & Ht0 & Ht01). rewrite (TypeAt_functional _ _ _ _ Ht0 Ht) in Ht01.
  exists τ, (πc1 ++ πc2). split_and!; [done|by apply (PathOf_app _ _ τ1)|by rewrite app_assoc].
Qed.

Lemma obs_loc_pos DD Θ A q l : obs_at DD Θ A q = Some (OLoc l) → loc_pos l = q.
Proof.
  intros Ho. unfold obs_at in Ho. apply observe_spec in Ho as (τR & _ & _ & [[_ Hc]|(f & L & _ & _ & Hc)]); [done|].
  injection Hc as ->. by destruct q.
Qed.

Lemma obs_region_typed DD Θ A q o : obs_at DD Θ A q = Some o → is_Some (Θ !! pos_region q).
Proof. intros Ho. unfold obs_at in Ho. apply observe_spec in Ho as (τR & HΘ & _). by eexists. Qed.

Section call.
  Context {DD : Decls} {FD : list FunDecl}.

  (** ** The replacement state *)

  Definition call_aenv (Θ : Theta) (A : AEnv) (lout : Loc) : option AEnv :=
    a_desc DD Θ A (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) (loc_atom lout).

  Lemma call_aenv_defined Θ A lout : obs_at DD Θ A (loc_pos lout) = Some (OLoc lout) → ∃ A1, call_aenv Θ A lout = Some A1.
  Proof. intros Ho. apply obs_at_spec in Ho. by apply (desc_defined (Θ := Θ) A _ _ (loc_atom lout) lout). Qed.

  Lemma call_aenv_in Θ A lout A1 q : call_aenv Θ A lout = Some A1 → desc_set DD Θ (loc_pos lout) q = true →
    obs_at DD Θ A1 q = Some (OLoc (MkLoc (loc_atom lout) q)).
  Proof. intros H Hq. by apply (desc_own A (loc_pos lout) (loc_atom lout) A1 q H). Qed.

  Lemma call_aenv_out Θ A lout A1 q : call_aenv Θ A lout = Some A1 → desc_set DD Θ (loc_pos lout) q = false →
    obs_at DD Θ A1 q = obs_at DD Θ A q.
  Proof. intros H Hq. by apply (desc_off A (loc_pos lout) (loc_atom lout) A1 q H). Qed.

  Lemma call_aenv_sort Θ A lout A1 : call_aenv Θ A lout = Some A1 → AOfSort DD Θ A → AOfSort DD Θ A1.
  Proof. intros H HA. by apply (AOfSort_desc A (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) (loc_atom lout)). Qed.

  Lemma call_aenv_keys Θ A lout A1 R : call_aenv Θ A lout = Some A1 → is_Some (A1 !! R) ↔ is_Some (A !! R).
  Proof.
    unfold call_aenv. intros (τR & f & _ & _ & Hf & ->)%a_desc_Some. rewrite lookup_insert_is_Some'. split; [|by right].
    intros [<-|H]; [by eexists|done].
  Qed.

  Lemma call_aenv_dom Θ A lout A1 : call_aenv Θ A lout = Some A1 → dom A1 = dom A.
  Proof. intros H. apply set_eq. intros R. rewrite !elem_of_dom. by apply (call_aenv_keys Θ A lout). Qed.

  (** The output family's positions are those of [Desc(ρ_out)]. *)
  Lemma desc_closed Θ ρ : DescClosed DD Θ (λ q, desc_set DD Θ ρ q = true).
  Proof.
    intros q π' Hq (τR' & HΘ' & Hd). unfold desc_set in *. apply bool_decide_eq_true in Hq as [Hr (τR & HΘ & Hd0)].
    apply bool_decide_eq_true. split; [done|]. rewrite Hr in HΘ'. rewrite HΘ in HΘ'. injection HΘ' as <-.
    exists τR. split; [done|]. by apply (Desc_trans DD τR _ (pos_path q)).
  Qed.

  (** T-App's sole occupancy, at typed pending positions: a pending member
      strictly beneath [ρ_out] is a member of the output family. *)
  Lemma below_out Θ (N : LocSet) lout τ x :
    TyAt DD Θ (loc_pos lout) τ →
    (∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N → Lx = loc_atom lout) →
    (∀ l, l ∈ N → ∃ τ', TyAt DD Θ (loc_pos l) τ') →
    x ∈ N → StrictBelow (loc_pos x) (loc_pos lout) →
    loc_atom x = loc_atom lout ∧ desc_set DD Θ (loc_pos lout) (loc_pos x) = true.
  Proof.
    intros (τR & HΘ & Ht) Hoth HNty Hx [Hr (πc & Hne & Hp)].
    destruct (HNty x Hx) as (τ' & τR' & HΘ' & Ht'). rewrite Hr, HΘ in HΘ'. injection HΘ' as <-.
    rewrite Hp in Ht'. apply TypeAt_app_inv in Ht' as (τ0 & Ht0 & Htc).
    rewrite (TypeAt_functional _ _ _ _ Ht0 Ht) in Htc. apply TypeAt_PathOf in Htc.
    assert (Hxe : x = MkLoc (loc_atom x) (pos_extend (loc_pos lout) πc)).
    { destruct x as [Lx [Rx πx]]. unfold pos_extend. simpl in *. by subst. }
    split.
    - apply (Hoth πc Htc Hne). by rewrite <-Hxe.
    - unfold desc_set. apply bool_decide_eq_true. split; [done|]. exists τR. split; [done|]. exists τ, πc. by rewrite Hp.
  Qed.

  (** ** The theorem *)

  Theorem call_transport Θ G Ds As As' (F : LocSet) U U' e t A (N : LocSet) lout τ :
    TValid DD FD Ds → ClauseComplete Ds →
    tconcl Ds = JExp (MkEJ Θ G (MkAlCtx As F U) e t (MkAlCtx As' ∅ U')) →
    (* the carried body's allocation state: the output family exactly *)
    (∀ q, desc_set DD Θ (loc_pos lout) q = true → obs_at DD Θ As q = Some (OLoc (MkLoc (loc_atom lout) q))) →
    (∀ q, desc_set DD Θ (loc_pos lout) q = false → obs_at DD Θ As q = None) →
    (∀ q, obs_at DD Θ As' q = obs_at DD Θ As q) →
    (∀ R, is_Some (As !! R) → is_Some (Θ !! R)) →
    (∀ x, x ∈ F ↔ loc_atom x = loc_atom lout ∧ desc_set DD Θ (loc_pos lout) (loc_pos x) = true) →
    (* the caller: T-App's premises and the configuration's formation *)
    AOfSort DD Θ A → (∀ R, is_Some (A !! R) → is_Some (Θ !! R)) →
    obs_at DD Θ A (loc_pos lout) = Some (OLoc lout) → TyAt DD Θ (loc_pos lout) τ →
    (∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N → Lx = loc_atom lout) →
    (∀ l, l ∈ N → ∃ τ', TyAt DD Θ (loc_pos l) τ') →
    (* the body's binders: no atom of [N] or of [A]'s observations, only regions outside [dom Θ] *)
    (∀ l, l ∈ N → NAtom (loc_atom l) ∉ expr_binders e) →
    (∀ q l, obs_at DD Θ A q = Some (OLoc l) → NAtom (loc_atom l) ∉ expr_binders e) →
    (∀ R, NRegion R ∈ expr_binders e → Θ !! R = None) →
    ∃ A1 t' B, call_aenv Θ A lout = Some A1 ∧
      TValid DD FD t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab (N ∖ F)) Ds t' ∧
      tconcl t' = JExp (MkEJ Θ G (MkAlCtx A1 (F ∪ (N ∖ F)) U) e t (MkAlCtx B (∅ ∪ (N ∖ F)) U')) ∧
      AEnvEq B A1 ∧ F ∪ (N ∖ F) = N ∪ F ∧ ∅ ∪ (N ∖ F) = N ∖ F.
  Proof.
    intros Hv Hcc Hc HAin HAout HAs' HAsdom HF HA HAdom Hobs Hτ Hoth HNty HbN HbA HbR.
    set (ρ := loc_pos lout) in *. set (L := loc_atom lout) in *.
    destruct (call_aenv_defined Θ A lout Hobs) as [A1 HA1].
    set (X := λ x, x ∈ N ∖ F).
    (* the census's initial invariant at the carried body's input *)
    assert (Hbo : ∀ q x, desc_set DD Θ ρ q = true → X x → ¬ StrictBelow (loc_pos x) q).
    { intros q x Hq Hx Hs. apply elem_of_difference in Hx as [HxN HxF].
      assert (Hsρ : StrictBelow (loc_pos x) ρ).
      { unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [Hr (τR & _ & (τ0 & πc & _ & _ & Hp))].
        apply (StrictBelow_ext _ _ πc). destruct q as [Rq πq]. simpl in *. by rewrite <-Hr, <-Hp. }
      destruct (below_out Θ N lout τ x Hτ Hoth HNty HxN Hsρ) as [Ha Hd]. by apply HxF, HF. }
    assert (HI : ExtInv DD X Θ As F).
    { split.
      - intros x Hx. by apply elem_of_difference in Hx as [_ ?].
      - intros q l Ho Hx. apply elem_of_difference in Hx as [_ HxF]. destruct (desc_set DD Θ ρ q) eqn:Eq.
        + rewrite (HAin q Eq) in Ho. injection Ho as <-. by apply HxF, HF.
        + by rewrite (HAout q Eq) in Ho.
      - intros l x Hl Hx. apply HF in Hl as [_ Hl]. by apply Hbo.
      - intros q l x Ho Hx. destruct (desc_set DD Θ ρ q) eqn:Eq; [by apply Hbo|by rewrite (HAout q Eq) in Ho].
      - intros q x Ho. destruct (desc_set DD Θ ρ q) eqn:Eq; [by rewrite (HAin q Eq) in Ho|by rewrite (HAout q Eq) in Ho]. }
    assert (HXa : XAvoid X (expr_binders e)).
    { intros x Hx n Hn Hb. apply elem_of_difference in Hx as [HxN _]. apply elem_of_cons in Hn as [->|Hn].
      - by apply (HbN x HxN).
      - apply elem_of_list_singleton in Hn as ->. destruct (HNty x HxN) as (τ' & τR & HΘ & _).
        by rewrite (HbR _ Hb) in HΘ. }
    destruct (census_restrictions (DD := DD) (FD := FD) X Ds Θ G As F U e t As' ∅ U' Hv Hcc Hc HXa HI)
      as (H1 & H3 & H5 & _).
    (* the transport *)
    destruct (transport_core (DD := DD) (FD := FD) (N ∖ F) Ds Θ G As F U e t As' ∅ U' A1 Hv Hcc Hc
      (call_aenv_sort Θ A lout A1 HA1 HA)) as (t' & B & Hv' & Hcc' & Hrel & Hc' & [T1 T2] & Hd & Hs).
    - (* agreement *)
      intros q Hq. pose proof (MustAgree_defined (FD := FD) Ds Hv Hcc As q ltac:(by rewrite Hc) Hq) as Hdef.
      rewrite Hc in Hdef. simpl in Hdef. destruct (desc_set DD Θ ρ q) eqn:Eq.
      + rewrite (call_aenv_in Θ A lout A1 q HA1 Eq), (HAin q Eq). split; [done|by eexists].
      + rewrite (HAout q Eq) in Hdef. by destruct Hdef.
    - (* avoidance *)
      split.
      + intros q o Ho Hn. destruct (desc_set DD Θ ρ q) eqn:Eq.
        * exfalso. apply Hn. rewrite (HAin q Eq). by rewrite (call_aenv_in Θ A lout A1 q HA1 Eq) in Ho.
        * rewrite (call_aenv_out Θ A lout A1 q HA1 Eq) in Ho. intros n Hnn Hb.
          destruct o as [|l]; simpl in Hnn.
          -- apply elem_of_list_singleton in Hnn as ->. destruct (obs_region_typed DD Θ A q _ Ho) as [τR HτR].
             by rewrite (HbR _ Hb) in HτR.
          -- apply elem_of_cons in Hnn as [->|Hnn]; [by apply (HbA q l Ho)|].
             apply elem_of_list_singleton in Hnn as ->. rewrite (obs_loc_pos DD Θ A q l Ho) in Hb.
             destruct (obs_region_typed DD Θ A q _ Ho) as [τR HτR]. by rewrite (HbR _ Hb) in HτR.
      + intros R HR _ Hb. apply (call_aenv_keys Θ A lout A1 R HA1) in HR. destruct (HAdom R HR) as [τR HτR].
        by rewrite (HbR _ Hb) in HτR.
    - intros x Hx. by apply (H1 x).
    - intros x Hx. by apply (H3 x).
    - exact HXa.
    - intros x Hx. by apply (H5 x).
    - exists A1, t', B. split_and!; [done|done|done|done|done| | |].
      + (* the output is the replacement *)
        assert (HW : ∀ q, W DD Ds q → desc_set DD Θ ρ q = true).
        { destruct (writes_in (DD := DD) (FD := FD) Θ (λ q, desc_set DD Θ ρ q = true) (desc_closed Θ ρ) Ds As As'
            Hv Hcc ltac:(by rewrite Hc) ltac:(by rewrite Hc) ltac:(by rewrite Hc)) as [Hw _]; [|done|done].
          split.
          - intros q l Ho. left. destruct (desc_set DD Θ ρ q) eqn:Eq; [done|by rewrite (HAout q Eq) in Ho].
          - intros q Ho. destruct (desc_set DD Θ ρ q) eqn:Eq; [by rewrite (HAin q Eq) in Ho|by rewrite (HAout q Eq) in Ho]. }
        apply (AEnvEq_of_obs DD Θ); [done|by apply (call_aenv_sort Θ A lout)| |].
        * intros R. by rewrite <-!elem_of_dom, Hd.
        * intros q. apply (dec_by_cases _ (W DD Ds q)); intros Hw.
          -- rewrite (T1 q Hw), HAs'. pose proof (HW q Hw) as Eq.
             by rewrite (HAin q Eq), (call_aenv_in Θ A lout A1 q HA1 Eq).
          -- by rewrite (T2 q Hw).
      + apply leibniz_equiv. intros x. rewrite !elem_of_union, elem_of_difference.
        destruct (decide (x ∈ F)); tauto.
      + apply leibniz_equiv. set_solver.
  Qed.
End call.
