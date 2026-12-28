(** * Where a derivation writes

    The Rocq counterpart of Lean's [HasType.writes_inR] and
    [writes_inR_aux] ([Results/ApTransportRegion.lean]), for valid,
    clause-complete trees of expression and clause judgments, local
    regions included.

    A set [P] of positions closed under typed descent at the root's [Θ₀]
    ([DescClosed]), holding every position the input observes a location
    at and every typed position of a region it observes unstarted
    ([ObsIn]), holds every position the tree writes ([W]) and every such
    position of the output.

    Each node is read at its own [Θ], an extension of [Θ₀]; a write inside
    a [letregion] may stand at the bound region, outside [dom Θ₀]. The
    induction therefore works with [P] enlarged by the positions outside
    [dom Θ₀] ([Pin], [writes_in_aux]); these are internal writes. A
    T-LetRegion node erases its own region from its traces, so a root-visible
    write stands in the root input's domain ([W_dom]); at a root whose input
    keys only regions of [dom Θ₀], every root-visible write is in [P]
    ([writes_in]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Traces Results.Traces Effects Results.Effects Results.StoreWF
  Results.TraceMap Results.TraceDom Results.TransportDefs.

Definition DescClosed (DD : Decls) (Θ0 : Theta) (P : Pos → Prop) : Prop :=
  ∀ ρ π', P ρ → DescAt DD Θ0 ρ π' → P (MkPos (pos_region ρ) π').

Section writes.
  Context {DD : Decls} {FD : list FunDecl} (Θ0 : Theta) (P : Pos → Prop) (HP : DescClosed DD Θ0 P).

  (** [P] enlarged by the positions outside [dom Θ₀]. *)
  Definition Pin (q : Pos) : Prop := P q ∨ Θ0 !! pos_region q = None.

  (** The input's observations lie in [Pin]. *)
  Definition ObsIn (Θ : Theta) (A : AEnv) : Prop :=
    (∀ q l, obs_at DD Θ A q = Some (OLoc l) → Pin q) ∧
    (∀ q, obs_at DD Θ A q = Some OPhi → ∀ π, PathsReg DD Θ (pos_region q) π → Pin (MkPos (pos_region q) π)).

  Lemma ObsIn_obs Θ A A' : (∀ q, obs_at DD Θ A' q = obs_at DD Θ A q) → ObsIn Θ A → ObsIn Θ A'.
  Proof. intros H [H1 H2]. split; intros q; rewrite H; [apply H1|apply H2]. Qed.

  Lemma ObsIn_proper Θ A A' : AEnvEq A A' → ObsIn Θ A → ObsIn Θ A'.
  Proof. intros HA. apply ObsIn_obs. intros q. symmetry. by apply obs_proper. Qed.

  (** Typed descent at an extension of [Θ₀] stays in [Pin]. *)
  Lemma desc_in Θ ρ π' : ThetaExt Θ0 Θ → Pin ρ → DescAt DD Θ ρ π' → Pin (MkPos (pos_region ρ) π').
  Proof.
    intros Hext Hρ (τR & HΘ & Hd). destruct (Θ0 !! pos_region ρ) as [τ|] eqn:E; [|by right].
    left. destruct Hρ as [Hρ|Hρ]; [|congruence]. apply (HP ρ π' Hρ). exists τ. split; [done|].
    rewrite (Hext _ _ E) in HΘ. by injection HΘ as <-.
  Qed.

  Lemma OwnWrite_dec lab q : Decision (OwnWrite DD lab q).
  Proof. destruct (decide (writes q (own_block DD lab))) as [H|H]; [left|right]; by rewrite <-writes_own. Defined.

  (** A rule's own writes lie in [Pin]: at or below its observed read, or
      at a region it reads unstarted. *)
  Lemma own_write_in lab ks A q : TValid DD FD (RNode lab ks) → ThetaExt Θ0 (judg_theta (lconcl lab)) →
    jin (lconcl lab) = Some A → ObsIn (judg_theta (lconcl lab)) A → OwnWrite DD lab q → Pin q.
  Proof.
    intros Hv Hext Hin [Ho Hφ] Hw. unfold OwnWrite, own_block in Hw.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]];
      simpl in Hw, Hin, Hext, Ho, Hφ.
    - destruct Hw as (w & Hw & _). by apply not_elem_of_nil in Hw.
    - destruct Hw as (w & Hw & _). by apply not_elem_of_nil in Hw.
    - destruct Hs as (ts & xs & ef & Θ & G & Ω & f & locs & args & t & Ω' & ->). simpl in Hw.
      destruct Hw as (w & Hw & _). apply elem_of_list_singleton in Hw. discriminate.
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A0 N U] & K & l & args & t & [A' N' U'] & ->). simpl in Hin, Hw, Ho, Hφ, Hext.
      injection Hin as <-. destruct Hw as (w & Hw & Hq).
      apply elem_of_cons in Hw as [Hw|Hw%elem_of_list_singleton]; [discriminate|injection Hw as ->].
      apply adequacy_Data in Hv as (Hr & _). unfold Rule_Data in Hr. simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp1 & Hp0 & _).
      assert (Hρ : Pin (loc_pos l)).
      { destruct (Nat.eq_dec (length args - num_factored τs (lty_ty t)) 0) as [Hg|Hg].
        - destruct (Hp0 Hg) as (a & _ & Hob & _). apply obs_at_spec in Hob. by apply (Ho _ _ Hob).
        - destruct (Hp1 ltac:(lia)) as (a & _ & Hob). apply obs_at_spec in Hob. by apply (Ho _ _ Hob). }
      unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [Hr Hd]. destruct q as [Rq πq]. simpl in Hr. subst Rq.
      by apply (desc_in Θ).
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->). simpl in Hw.
      destruct Hw as (w & Hw & _). by apply not_elem_of_nil in Hw.
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->). simpl in Hw.
      destruct Hw as (w & Hw & _). by apply not_elem_of_nil in Hw.
    - destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->). simpl in Hw.
      destruct Hw as (w & Hw & _). by apply not_elem_of_nil in Hw.
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & R & τ & e & t & Ω' & ->). simpl in Hin, Hw, Ho, Hφ, Hext.
      injection Hin as <-. destruct Hw as (w & Hw & Hq).
      apply elem_of_cons in Hw as [Hw|Hw%elem_of_list_singleton]; [discriminate|injection Hw as ->].
      apply adequacy_Start in Hv as (Hr & _). destruct Hr as (_ & Hob & _). apply obs_at_spec in Hob.
      unfold region_set in Hq. apply bool_decide_eq_true in Hq as [Hr Hp]. destruct q as [Rq πq]. simpl in Hr, Hp. subst Rq.
      by apply (Hφ _ Hob).
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A0 & N & U & l & l' & K & e & t & Ω' & ->). simpl in Hin, Hw, Ho, Hφ, Hext.
      injection Hin as <-. destruct Hw as (w & Hw & Hq).
      apply elem_of_cons in Hw as [Hw|Hw%elem_of_list_singleton]; [discriminate|injection Hw as ->].
      apply adequacy_Tags in Hv as (Hr & _). destruct Hr as (_ & Hob & _). apply obs_at_spec in Hob.
      unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [Hr Hd]. destruct q as [Rq πq]. simpl in Hr. subst Rq.
      apply (desc_in Θ); [done| |done]. by apply (Ho _ _ Hob).
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->). simpl in Hin, Hw, Ho, Hφ, Hext.
      injection Hin as <-. destruct Hw as (w & Hw & Hq).
      apply elem_of_cons in Hw as [Hw|Hw%elem_of_list_singleton]; [discriminate|injection Hw as ->].
      apply adequacy_Field in Hv as (Hr & _). destruct Hr as (_ & _ & Hob & _). apply obs_at_spec in Hob.
      apply bool_decide_eq_true in Hq as ->. by apply (Ho _ _ Hob).
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & t' & e & t & Ω' & ->). simpl in Hin, Hw, Ho, Hφ, Hext.
      injection Hin as <-. destruct Hw as (w & Hw & Hq).
      apply elem_of_cons in Hw as [Hw|Hw%elem_of_list_singleton]; [discriminate|injection Hw as ->].
      apply adequacy_After in Hv as (Hr & _). destruct Hr as (_ & Hob & _). apply obs_at_spec in Hob.
      unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [Hr Hd]. destruct q as [Rq πq]. simpl in Hr. subst Rq.
      apply (desc_in Θ); [done| |done]. by apply (Ho _ _ Hob).
    - destruct Hs as (A2 & U2 & Θ & G & A0 & N & U & R & τa & e & t & Ω' & ->). simpl in Hw.
      destruct Hw as (w & Hw & _). by apply not_elem_of_nil in Hw.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P0 & t & Ω' & ->). done.
  Qed.

  (** The rule-local update keeps [ObsIn]: its own writes install
      locations in [Pin], and off them observations are kept. *)
  Lemma local_in lab ks A A0 : TValid DD FD (RNode lab ks) → writer_rule (rule_name (lrule lab)) →
    ThetaExt Θ0 (judg_theta (lconcl lab)) → jin (lconcl lab) = Some A → ObsIn (judg_theta (lconcl lab)) A →
    local_update DD lab = Some A0 → ObsIn (judg_theta (lconcl lab)) A0.
  Proof.
    intros Hv Hwr Hext Hin HI Hl. pose proof Hv as Hv'. apply TValid_node in Hv' as [[Hr _] _].
    assert (Hown : ∀ q, OwnWrite DD lab q → ∃ L, obs_at DD (judg_theta (lconcl lab)) A0 q = Some (OLoc (MkLoc L q))).
    { intros q Hq. destruct (installed_own (FD := FD) lab q Hr Hwr Hq) as (L & _ & Hi). exists L.
      unfold installed in Hi. by rewrite Hl in Hi. }
    split.
    - intros q l Ho. destruct (OwnWrite_dec lab q) as [Hq|Hq]; [by apply (own_write_in lab ks A)|].
      rewrite (local_update_off lab A A0 q Hin Hl Hq) in Ho. by apply (proj1 HI q l).
    - intros q Ho. destruct (OwnWrite_dec lab q) as [Hq|Hq].
      + destruct (Hown q Hq) as [L HL]. congruence.
      + rewrite (local_update_off lab A A0 q Hin Hl Hq) in Ho. by apply (proj2 HI q).
  Qed.

  Definition WGoal (t : rtree TLabel) : Prop :=
    ThetaExt Θ0 (judg_theta (tconcl t)) → ∀ A A', jin (tconcl t) = Some A → jout (tconcl t) = Some A' →
      ObsIn (judg_theta (tconcl t)) A → (∀ q, W DD t q → Pin q) ∧ ObsIn (judg_theta (tconcl t)) A'.

  Theorem writes_in_aux t : TValid DD FD t → ClauseComplete t → WGoal t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hext A A' Hin Hout HI. rewrite Forall_forall in IH.
    rewrite tconcl_node in Hin, Hout, Hext, HI |- *.
    assert (Hcck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros i k Hk; by apply (ClauseComplete_child lab ks i k)).
    assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → WGoal k).
    { intros i k Hk Hvk. apply IH; [by eapply elem_of_list_lookup_2|done|by apply (Hcck i)]. }
    assert (Htr : ∀ i k Ak, ks !! i = Some k → TValid DD FD k → jin (tconcl k) = Some Ak → ∃ tr, IsTrace DD k tr).
    { intros i k Ak Hk Hvk Hik. apply (traces_nonempty (FD := FD) k Hvk (Hcck i k Hk)). by apply (ExpClause_of_jin _ Ak). }
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    (* the leaves *)
    3: destruct Hs as (ts & xs & ef & Θ & G & Ω & f & locs & args & t & Ω' & ->).
    1-3: (split; [intros q Hq; rewrite W_leaf in Hq by (unfold leaf_rule; simpl; tauto); by apply (own_write_in _ ks A q Hv)|];
      apply (ObsIn_proper _ A); [|done]; symmetry; apply (io_leaf (FD := FD) _ ks A A' Hv); [simpl; tauto|done|done]).
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->).
      split; [intros q Hq; rewrite W_leaf in Hq by (unfold leaf_rule; simpl; tauto); by apply (own_write_in _ ks A q Hv)|].
      pose proof (io_data (FD := FD) _ ks A A' Hv eq_refl Hin Hout) as HA.
      destruct (local_update DD _) as [A0|] eqn:E; [|done]. simpl in HA.
      apply (ObsIn_proper _ A0); [done|]. apply (local_in _ ks A); try done. by right.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Let in Hv' as (k0 & k1 & -> & _).
      destruct (io_let (FD := FD) _ k0 k1 A A' Hv eq_refl Hin Hout)
        as (Hk0 & Hk1 & Hth0 & Hth1 & A0 & M0 & M1 & A1 & Hi0 & HA0 & Ho0 & Hi1 & HM & Ho1 & HA1).
      simpl in Hext, HI, Hth0, Hth1 |- *.
      destruct (IHk 0 k0 eq_refl Hk0 ltac:(by rewrite Hth0) A0 M0 Hi0 Ho0) as [W0 O0]; [rewrite Hth0; by apply (ObsIn_proper _ A)|].
      destruct (IHk 1 k1 eq_refl Hk1 ltac:(by rewrite Hth1) M1 A1 Hi1 Ho1) as [W1 O1].
      { rewrite Hth1. rewrite Hth0 in O0. by apply (ObsIn_proper _ M0). }
      split.
      + intros q Hq. rewrite (W_let DD _ k0 k1 q) in Hq;
          [destruct Hq as [Hq|Hq]; [by apply W0|by apply W1]|reflexivity|exact (Htr 0 k0 A0 eq_refl Hk0 Hi0)|
           exact (Htr 1 k1 M1 eq_refl Hk1 Hi1)].
      + rewrite Hth1 in O1. by apply (ObsIn_proper _ A1).
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Pattern in Hv' as (_ & k & -> & _).
      destruct (io_pattern (FD := FD) _ k A A' Hv eq_refl Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      simpl in Hext, HI, Hth |- *.
      destruct (IHk 0 k eq_refl Hk ltac:(by rewrite Hth) Ac Ak Hi Ho) as [Wk Ok]; [rewrite Hth; by apply (ObsIn_proper _ A)|].
      split; [intros q Hq; rewrite (W_pattern DD _ k q) in Hq by reflexivity; by apply Wk|].
      rewrite Hth in Ok. by apply (ObsIn_proper _ Ak).
    - (* T-Case *)
      destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Case in Hv' as (_ & Hlen & _ & Hks).
      pose proof Hcc as Hcc'. apply ClauseComplete_node in Hcc' as [Hn _]. specialize (Hn (length pats) eq_refl).
      assert (Hcl : ∀ i k, 1 ≤ i → ks !! i = Some k → (∀ q, W DD k q → Pin q) ∧ ObsIn Θ A').
      { intros i k Hi Hk. destruct (io_case (FD := FD) _ ks i k A A' Hv eq_refl Hi Hk Hin Hout)
          as (Hvk & Hth & Ac & Ak & Hi' & HA & Ho & HAk). simpl in Hext, HI, Hth.
        destruct (IHk i k Hk Hvk ltac:(by rewrite Hth) Ac Ak Hi' Ho) as [Wk Ok]; [rewrite Hth; by apply (ObsIn_proper _ A)|].
        split; [done|]. rewrite Hth in Ok. by apply (ObsIn_proper _ Ak). }
      split.
      + intros q Hq. apply W_case in Hq as (i & k & Hi & Hk & Hw); [by apply (Hcl i k Hi Hk)|reflexivity].
      + destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [lia|]. by apply (Hcl 1 k).
    (* the [letloc] rules *)
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & R & τ & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Start in Hv' as (_ & k & -> & _). (destruct (io_prefix (FD := FD) _ k A A' Hv ltac:(unfold prefix_rule; simpl; tauto) Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk);
          simpl in Hext, HI, Hth |- *;
          destruct (local_update DD _) as [Al|] eqn:E; [|done]; simpl in HA;
          assert (HIl : ObsIn Θ Al) by (exact (local_in _ [k] A Al Hv ltac:(left; unfold prefix_rule; simpl; tauto) Hext Hin HI E));
          destruct (IHk 0 k eq_refl Hk ltac:(by rewrite Hth) Ac Ak Hi Ho) as [Wk Ok];
            [rewrite Hth; by apply (ObsIn_proper _ Al)|];
          split; [intros q Hq; rewrite (W_prefix DD _ k q) in Hq;
                    [destruct Hq as [Hq|Hq]; [by apply (own_write_in _ [k] A q Hv)|by apply Wk]
                    |unfold prefix_rule; simpl; tauto|exact (Htr 0 k Ac eq_refl Hk Hi)]|];
          rewrite Hth in Ok; by apply (ObsIn_proper _ Ak)).
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A0 & N & U & l & l' & K & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Tags in Hv' as (_ & k & -> & _). (destruct (io_prefix (FD := FD) _ k A A' Hv ltac:(unfold prefix_rule; simpl; tauto) Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk);
          simpl in Hext, HI, Hth |- *;
          destruct (local_update DD _) as [Al|] eqn:E; [|done]; simpl in HA;
          assert (HIl : ObsIn Θ Al) by (exact (local_in _ [k] A Al Hv ltac:(left; unfold prefix_rule; simpl; tauto) Hext Hin HI E));
          destruct (IHk 0 k eq_refl Hk ltac:(by rewrite Hth) Ac Ak Hi Ho) as [Wk Ok];
            [rewrite Hth; by apply (ObsIn_proper _ Al)|];
          split; [intros q Hq; rewrite (W_prefix DD _ k q) in Hq;
                    [destruct Hq as [Hq|Hq]; [by apply (own_write_in _ [k] A q Hv)|by apply Wk]
                    |unfold prefix_rule; simpl; tauto|exact (Htr 0 k Ac eq_refl Hk Hi)]|];
          rewrite Hth in Ok; by apply (ObsIn_proper _ Ak)).
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Field in Hv' as (_ & k & -> & _). (destruct (io_prefix (FD := FD) _ k A A' Hv ltac:(unfold prefix_rule; simpl; tauto) Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk);
          simpl in Hext, HI, Hth |- *;
          destruct (local_update DD _) as [Al|] eqn:E; [|done]; simpl in HA;
          assert (HIl : ObsIn Θ Al) by (exact (local_in _ [k] A Al Hv ltac:(left; unfold prefix_rule; simpl; tauto) Hext Hin HI E));
          destruct (IHk 0 k eq_refl Hk ltac:(by rewrite Hth) Ac Ak Hi Ho) as [Wk Ok];
            [rewrite Hth; by apply (ObsIn_proper _ Al)|];
          split; [intros q Hq; rewrite (W_prefix DD _ k q) in Hq;
                    [destruct Hq as [Hq|Hq]; [by apply (own_write_in _ [k] A q Hv)|by apply Wk]
                    |unfold prefix_rule; simpl; tauto|exact (Htr 0 k Ac eq_refl Hk Hi)]|];
          rewrite Hth in Ok; by apply (ObsIn_proper _ Ak)).
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & t' & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_After in Hv' as (_ & k & -> & _). (destruct (io_prefix (FD := FD) _ k A A' Hv ltac:(unfold prefix_rule; simpl; tauto) Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk);
          simpl in Hext, HI, Hth |- *;
          destruct (local_update DD _) as [Al|] eqn:E; [|done]; simpl in HA;
          assert (HIl : ObsIn Θ Al) by (exact (local_in _ [k] A Al Hv ltac:(left; unfold prefix_rule; simpl; tauto) Hext Hin HI E));
          destruct (IHk 0 k eq_refl Hk ltac:(by rewrite Hth) Ac Ak Hi Ho) as [Wk Ok];
            [rewrite Hth; by apply (ObsIn_proper _ Al)|];
          split; [intros q Hq; rewrite (W_prefix DD _ k q) in Hq;
                    [destruct Hq as [Hq|Hq]; [by apply (own_write_in _ [k] A q Hv)|by apply Wk]
                    |unfold prefix_rule; simpl; tauto|exact (Htr 0 k Ac eq_refl Hk Hi)]|];
          rewrite Hth in Ok; by apply (ObsIn_proper _ Ak)).
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A0 & N & U & R & τa & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_LetRegion in Hv' as (_ & k & -> & _).
      destruct (io_letregion (FD := FD) _ k R A A' Hv eq_refl eq_refl Hin Hout) as (Hk & HΘ & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      simpl in Hext, HI, HΘ |- *.
      assert (HΘk : judg_theta (tconcl k) = <[R := τa]> Θ).
      { pose proof Hv as Hv''. apply adequacy_LetRegion in Hv'' as (_ & k' & [= <-] & _ & Hp).
        by apply ExpPrem_theta in Hp. }
      assert (HΘ0R : Θ0 !! R = None) by (destruct (Θ0 !! R) eqn:E; [rewrite (Hext _ _ E) in HΘ; discriminate|done]).
      assert (Hext' : ThetaExt Θ0 (<[R := τa]> Θ)).
      { intros R' τ' H'. destruct (decide (R' = R)) as [->|Hne]; [congruence|]. rewrite lookup_insert_ne by done. by apply Hext. }
      assert (HIc : ObsIn (<[R := τa]> Θ) Ac).
      { apply (ObsIn_proper _ (<[R := Unstarted]> A)); [by symmetry|]. split.
        - intros q l Ho'. destruct (decide (pos_region q = R)) as [Hq|Hq].
          + exfalso. unfold obs_at in Ho'. apply observe_spec in Ho' as (τR & _ & _ & [[_ Hc]|(f & L & HA' & _)]); [done|].
            rewrite Hq, lookup_insert in HA'. discriminate.
          + rewrite obs_insert_ne, (obs_theta_agree _ Θ) in Ho' by (try done; by rewrite lookup_insert_ne). by apply (proj1 HI q l).
        - intros q Ho' π Hπ. destruct (decide (pos_region q = R)) as [Hq|Hq]; [right; by rewrite Hq|].
          rewrite obs_insert_ne, (obs_theta_agree _ Θ) in Ho' by (try done; by rewrite lookup_insert_ne).
          apply (proj2 HI q Ho'). destruct Hπ as (τR & Hτ & Hp). exists τR. split; [|done]. by rewrite lookup_insert_ne in Hτ. }
      destruct (IHk 0 k eq_refl Hk ltac:(by rewrite HΘk) Ac Ak Hi Ho) as [Wk Ok]; [by rewrite HΘk|].
      rewrite HΘk in Ok. split.
      + intros q Hq. apply (W_letregion_iff DD _ k R q) in Hq as [Hq _]; [by apply Wk|reflexivity|reflexivity].
      + apply (ObsIn_proper _ (delete R Ak)); [by symmetry|]. split.
        * intros q l Ho'. destruct (decide (pos_region q = R)) as [Hq|Hq]; [by rewrite obs_theta_none in Ho' by by rewrite Hq|].
          rewrite obs_delete_ne, (obs_theta_agree _ (<[R := τa]> Θ)) in Ho' by (try done; by rewrite lookup_insert_ne).
          by apply (proj1 Ok q l).
        * intros q Ho' π Hπ. destruct (decide (pos_region q = R)) as [Hq|Hq]; [by rewrite obs_theta_none in Ho' by by rewrite Hq|].
          rewrite obs_delete_ne, (obs_theta_agree _ (<[R := τa]> Θ)) in Ho' by (try done; by rewrite lookup_insert_ne).
          apply (proj2 Ok q Ho'). destruct Hπ as (τR & Hτ & Hp). exists τR. split; [|done]. by rewrite lookup_insert_ne.
    - destruct Hs as (Nb & Θ & fd & ->). discriminate.
    - destruct Hs as (R0 & L0 & Θ & P0 & t & Ω' & ->). discriminate.
  Qed.

  (** At the root: a root-visible write stands at a region the input keys
      ([W_dom]); where the input keys only regions of [dom Θ₀], it is in
      [P]. The output's observations are in [Pin]. *)
  Theorem writes_in t A A' : TValid DD FD t → ClauseComplete t → judg_theta (tconcl t) = Θ0 →
    jin (tconcl t) = Some A → jout (tconcl t) = Some A' → ObsIn Θ0 A →
    (∀ R, is_Some (A !! R) → is_Some (Θ0 !! R)) →
    (∀ q, W DD t q → P q) ∧ ObsIn Θ0 A'.
  Proof.
    intros Hv Hcc HΘ Hin Hout HI Hdom.
    destruct (writes_in_aux t Hv Hcc ltac:(rewrite HΘ; apply ThetaExt_refl) A A' Hin Hout) as [Hw Ho]; [by rewrite HΘ|].
    split; [|by rewrite HΘ in Ho]. intros q Hq. destruct (Hw q Hq) as [H|H]; [done|exfalso].
    destruct (Hdom _ (W_dom (DD := DD) (FD := FD) t A q Hv Hcc Hin Hq)) as [τ Hτ]. congruence.
  Qed.
End writes.
