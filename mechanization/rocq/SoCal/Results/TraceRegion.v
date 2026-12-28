(** * lem:mustagree-rename, region part (item 2)

    Traces are symbolic blocks; the region action relabels them by
    positions ([rg_block]): a read block at [q] becomes one at
    [θ(q)], a write block [w] becomes [λ q', w(θ⁻¹ q')]. Nothing is
    flattened and no write support is assumed finite.

    At a bijection [σ] on regions, with each renamed node's environment
    related to its original's at every good region ([ThetaRel]) and every
    node naming only good regions ([NodesGood]):
    - each node's own block is the relabelled original's, up to
      [TraceEq] ([own_block_rg]). The positions read and the path and
      descendant write sets are read at the renamed node's own
      environment, at regions the node names, where it agrees with the
      original's. An entry of the environment at a region no node names
      (the retained [Θ(R)]) is never read and creates no event
      ([no_event_at_R]);
    - T-LetRegion erases the renamed binder's positions, the relabelled
      erasure ([erase_rg]);
    - [IsTrace] corresponds both ways ([IsTrace_rg_1], [IsTrace_rg_2]);
    - [W], [W_all], [FirstRead], [MustAgree] at [q'] are the original's at
      [σ⁻¹(q')] ([W_rg] … [MustAgree_rg]), T-Let's [¬ W(D₀)] and T-Case's
      [Asym] included.

    For lem:subst-reg's [rrepl R R_f] under the source hypotheses: every
    event position and every member of the four sets avoids [R_f]
    ([trace_good], [MustAgree_good]). On such positions the replacement
    and the swap agree, so each set of the renamed derivation is exactly
    the image of the original's under the position map
    ([lem_mustagree_rename_region]). [W_all]'s image needs a trace to
    exist, so it uses clause-completeness, as the source does. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Flow Traces Results.Traces
  Results.AllocDomain KeyImage Results.KeyImage RegionMap Results.RegionMap Results.RegionEquiv Results.SubstReg
  Results.OutputAtoms.

Definition rg_block (h h' : Region → Region) (b : Block) : Block :=
  match b with BRead q => BRead (rg_pos h q) | BWrite w => BWrite (λ q, w (rg_pos h' q)) end.
Definition rg_trace (h h' : Region → Region) (tr : Trace) : Trace := rg_block h h' <$> tr.
Definition rg_ev (h : Region → Region) (e : Event) : Event :=
  match e with ERead q => ERead (rg_pos h q) | EWrite q => EWrite (rg_pos h q) end.

Lemma rule_name_rg_lab h Θ' lab : rule_name (lrule (rg_lab h Θ' lab)) = rule_name (lrule lab).
Proof. apply rule_name_rg. Qed.

(** The positions of a trace's events lie in good regions. *)
Definition TraceGood (D : Region → Prop) (tr : Trace) : Prop :=
  Forall (λ b, match b with BRead q => D (pos_region q) | BWrite w => ∀ q, w q = true → D (pos_region q) end) tr.

Section blocks.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.

  Lemma rg_pos_eq_iff q0 q' : rg_pos σ q0 = q' ↔ q0 = rg_pos σ' q'.
  Proof. split; [intros <-; by rewrite rg_pos_gf|intros ->; by rewrite rg_pos_fg]. Qed.

  Lemma block_kproj_rg q' b : block_kproj q' (rg_block σ σ' b) = rg_ev σ <$> block_kproj (rg_pos σ' q') b.
  Proof.
    destruct b as [q0|w]; simpl.
    - destruct (decide (rg_pos σ q0 = q')) as [H|H]; destruct (decide (q0 = rg_pos σ' q')) as [H'|H']; simpl.
      + by rewrite rg_pos_fg.
      + exfalso. apply H'. by apply rg_pos_eq_iff.
      + exfalso. apply H. by apply rg_pos_eq_iff.
      + done.
    - destruct (w (rg_pos σ' q')); simpl; [by rewrite rg_pos_fg|done].
  Qed.

  Lemma kproj_rg q' tr : kproj q' (rg_trace σ σ' tr) = rg_ev σ <$> kproj (rg_pos σ' q') tr.
  Proof.
    induction tr as [|b tr IH]; [done|]. unfold rg_trace. rewrite fmap_cons, !kproj_cons, fmap_app, block_kproj_rg.
    f_equal. apply IH.
  Qed.

  Lemma rg_ev_inj e1 e2 : rg_ev σ e1 = rg_ev σ e2 → e1 = e2.
  Proof.
    destruct e1 as [q1|q1], e2 as [q2|q2]; simpl; intros H; try discriminate; f_equal; apply rg_pos_inj; congruence.
  Qed.

  Lemma writes_rg q' tr : writes q' (rg_trace σ σ' tr) ↔ writes (rg_pos σ' q') tr.
  Proof.
    unfold writes. rewrite kproj_rg, elem_of_list_fmap. split.
    - intros (e & He & Hin). destruct e as [q|q]; simpl in He; [done|].
      assert (Hq : q = rg_pos σ' q') by (apply rg_pos_eq_iff; congruence). by subst q.
    - intros Hin. exists (EWrite (rg_pos σ' q')). split; [|done].
      change (EWrite q' = EWrite (rg_pos σ (rg_pos σ' q'))). by rewrite rg_pos_fg.
  Qed.

  Lemma first_read_rg q' tr : first_read q' (rg_trace σ σ' tr) ↔ first_read (rg_pos σ' q') tr.
  Proof.
    unfold first_read. rewrite kproj_rg. destruct (kproj (rg_pos σ' q') tr) as [|e evs]; simpl; [done|]. split.
    - intros He. f_equal. apply rg_ev_inj. simpl. rewrite rg_pos_fg. congruence.
    - intros He. injection He as ->. change (Some (ERead (rg_pos σ (rg_pos σ' q'))) = Some (ERead q')).
      by rewrite rg_pos_fg.
  Qed.

  Lemma rg_trace_app tr1 tr2 : rg_trace σ σ' (tr1 ++ tr2) = rg_trace σ σ' tr1 ++ rg_trace σ σ' tr2.
  Proof. apply fmap_app. Qed.

  Lemma BlockEq_refl b : BlockEq b b.
  Proof. by destruct b. Qed.

  Lemma TraceEq_refl tr : TraceEq tr tr.
  Proof. induction tr; constructor; [apply BlockEq_refl|done]. Qed.

  Lemma TraceEq_trans tr1 tr2 tr3 : TraceEq tr1 tr2 → TraceEq tr2 tr3 → TraceEq tr1 tr3.
  Proof.
    intros H1. revert tr3. induction H1 as [|b1 b2 tr1 tr2 Hb H1 IH]; intros tr3 H2; inversion H2 as [|? b3 ? tr3' Hb' H2']; subst;
      constructor; [|by apply IH].
    destruct b1, b2, b3; simpl in *; try done; [congruence|]. intros q. by rewrite Hb, Hb'.
  Qed.

  Lemma rg_trace_eq tr1 tr2 : TraceEq tr1 tr2 → TraceEq (rg_trace σ σ' tr1) (rg_trace σ σ' tr2).
  Proof.
    induction 1 as [|b1 b2 tr1 tr2 Hb _ IH]; [constructor|]. constructor; [|done].
    destruct b1, b2; simpl in *; try done; first [by subst|intros q; apply Hb].
  Qed.

  Lemma erase_cons_rg R b tr :
    erase R (b :: tr) = match erase_block R b with Some b' => b' :: erase R tr | None => erase R tr end.
  Proof. done. Qed.

  Lemma erase_eq R tr1 tr2 : TraceEq tr1 tr2 → TraceEq (erase R tr1) (erase R tr2).
  Proof.
    induction 1 as [|b1 b2 tr1 tr2 Hb _ IH]; [constructor|]. rewrite !erase_cons_rg.
    destruct b1 as [q1|w1], b2 as [q2|w2]; simpl in Hb; try done.
    - subst. simpl. destruct (decide (pos_region q2 = R)); [done|]. by constructor.
    - simpl. constructor; [|done]. simpl. intros q. by rewrite Hb.
  Qed.

  (** T-LetRegion's erasure at the renamed binder is the relabelled
      erasure: a position stands at [σ R₀] exactly when its preimage
      stands at [R₀]. *)
  Lemma erase_rg R0 tr : TraceEq (erase (σ R0) (rg_trace σ σ' tr)) (rg_trace σ σ' (erase R0 tr)).
  Proof.
    induction tr as [|b tr IH]; [constructor|]. unfold rg_trace in *. rewrite fmap_cons, !erase_cons_rg.
    destruct b as [q|w]; simpl.
    - destruct (decide (σ (pos_region q) = σ R0)) as [H|H]; destruct (decide (pos_region q = R0)) as [H'|H']; simpl.
      + done.
      + exfalso. by apply H', (inj σ).
      + exfalso. apply H. by rewrite H'.
      + constructor; [done|]. exact IH.
    - constructor; [|exact IH]. simpl. intros q'. f_equal. apply bool_decide_ext.
      destruct q' as [Rq πq]. simpl. split; intros Hne Heq; apply Hne; [by rewrite <-Heq, rg_fg|].
      rewrite Heq. by rewrite rg_gf.
  Qed.

  Lemma BRead_TraceEq X' X q' : TraceEq X' (rg_trace σ σ' X) → BRead q' ∈ X' ↔ BRead (rg_pos σ' q') ∈ X.
  Proof.
    revert X'. induction X as [|b0 X1 IH]; intros X' HX.
    - apply Forall2_nil_inv_r in HX as ->. split; intros H; inversion H.
    - unfold rg_trace in HX. rewrite fmap_cons in HX.
      apply Forall2_cons_inv_r in HX as (b' & X'' & Hb & HX' & ->).
      rewrite !elem_of_cons, (IH X'' HX'). destruct b' as [q1|w1], b0 as [q0|w0]; simpl in Hb; try done.
      + subst. split; intros [Hq|Hq]; try (by right); left.
        * assert (q' = rg_pos σ q0) as -> by congruence. by rewrite rg_pos_gf.
        * f_equal. assert (q0 = rg_pos σ' q') as -> by congruence. by rewrite rg_pos_fg.
      + split; intros [Hq|Hq]; try (by right); done.
  Qed.

  Lemma BWrite_TraceEq X' X q' : TraceEq X' (rg_trace σ σ' X) →
    (∃ w, BWrite w ∈ X' ∧ w q' = true) ↔ (∃ w, BWrite w ∈ X ∧ w (rg_pos σ' q') = true).
  Proof.
    revert X'. induction X as [|b0 X1 IH]; intros X' HX.
    - apply Forall2_nil_inv_r in HX as ->. split; intros (w & Hw & _); inversion Hw.
    - unfold rg_trace in HX. rewrite fmap_cons in HX.
      apply Forall2_cons_inv_r in HX as (b' & X'' & Hb & HX' & ->). specialize (IH X'' HX'). split.
      + intros (w & [Heq|Hin]%elem_of_cons & Hw).
        * subst b'. destruct b0 as [q0|w0]; simpl in Hb; [done|]. exists w0. split; [by left|]. by rewrite <-Hb.
        * destruct (proj1 IH (ex_intro _ w (conj Hin Hw))) as (w' & ? & ?). exists w'. split; [by right|done].
      + intros (w & [Heq|Hin]%elem_of_cons & Hw).
        * subst b0. destruct b' as [q1|w1]; simpl in Hb; [done|]. exists w1. split; [by left|]. by rewrite Hb.
        * destruct (proj2 IH (ex_intro _ w (conj Hin Hw))) as (w' & ? & ?). exists w'. split; [by right|done].
  Qed.
End blocks.

(** ** Own blocks and the bound region *)

Section own.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.
  Context (DD : Decls) (D : Region → Prop).

  Lemma desc_set_rg Θ Θ2 ρ q :
    Θ2 !! σ (pos_region ρ) = Θ !! pos_region ρ → desc_set DD Θ2 (rg_pos σ ρ) q = desc_set DD Θ ρ (rg_pos σ' q).
  Proof.
    intros HΘ. unfold desc_set. apply bool_decide_ext. destruct q as [Rq πq]. simpl.
    rewrite <-(DescAt_rg (σ := σ) DD Θ Θ2 ρ πq HΘ). split; intros [Hr Hd]; split; try done.
    - by rewrite Hr, rg_gf.
    - rewrite <-Hr. by rewrite rg_fg.
  Qed.

  Lemma region_set_rg Θ Θ2 R0 q :
    Θ2 !! σ R0 = Θ !! R0 → region_set DD Θ2 (σ R0) q = region_set DD Θ R0 (rg_pos σ' q).
  Proof.
    intros HΘ. unfold region_set. apply bool_decide_ext. destruct q as [Rq πq]. simpl.
    rewrite <-(PathsReg_rg (σ := σ) DD Θ Θ2 R0 πq HΘ). split; intros [Hr Hp]; split; try done.
    - by rewrite Hr, rg_gf.
    - rewrite <-Hr. by rewrite rg_fg.
  Qed.

  (** A node's own block, renamed: the relabelled original's. *)
  Lemma own_block_rg lab Θ2 :
    ThetaRel (σ := σ) D (judg_theta (lconcl lab)) Θ2 → (∀ R', LabNOcc lab (NRegion R') → D R') →
    TraceEq (own_block DD (rg_lab σ Θ2 lab)) (rg_trace σ σ' (own_block DD lab)).
  Proof.
    intros HΘ Hg. destruct lab as [r [[Θ G Ω e t Ω']| | |]]; unfold own_block; simpl in *;
      destruct r; simpl; try apply TraceEq_refl.
    all: destruct e as [| |K l args| | l le e0| |]; simpl; try apply TraceEq_refl.
    all: try (destruct le as [R0 τ| | |]; simpl; try apply TraceEq_refl).
    all: try (constructor; [done|constructor; [|constructor]]; simpl; intros q).
    all: try (apply desc_set_rg; apply HΘ, Hg; left; simpl; left; unfold loc_names, pos_names; set_solver).
    all: try (apply region_set_rg; apply HΘ, Hg; left; simpl; left; set_solver).
    all: try (apply bool_decide_ext; split; [intros ->; apply rg_pos_gf|intros <-; by rewrite rg_pos_fg]).
  Qed.

  Lemma letregion_of_rg Θ2 lab : letregion_of (rg_lab σ Θ2 lab) = σ <$> letregion_of lab.
  Proof. destruct lab as [r [[Θ G Ω e t Ω']| | |]]; unfold letregion_of; simpl; try done. by destruct e. Qed.

  Lemma OwnRead_rg lab Θ2 q' :
    ThetaRel (σ := σ) D (judg_theta (lconcl lab)) Θ2 → (∀ R', LabNOcc lab (NRegion R') → D R') →
    OwnRead DD (rg_lab σ Θ2 lab) q' ↔ OwnRead DD lab (rg_pos σ' q').
  Proof. intros HΘ Hg. unfold OwnRead. apply (BRead_TraceEq (σ := σ)). by apply own_block_rg. Qed.

  Lemma OwnWrite_rg lab Θ2 q' :
    ThetaRel (σ := σ) D (judg_theta (lconcl lab)) Θ2 → (∀ R', LabNOcc lab (NRegion R') → D R') →
    OwnWrite DD (rg_lab σ Θ2 lab) q' ↔ OwnWrite DD lab (rg_pos σ' q').
  Proof. intros HΘ Hg. unfold OwnWrite. apply (BWrite_TraceEq (σ := σ)). by apply own_block_rg. Qed.
End own.

(** ** The invariant and its passage to children *)

Section inv.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.
  Context (DD : Decls) (FD : list FunDecl) (D : Region → Prop).

  Definition Inv (t : rtree TLabel) (Θ2 : Theta) : Prop :=
    TValid DD FD t ∧ NodesGood D t ∧ ThetaRel (σ := σ) D (judg_theta (tconcl t)) Θ2.

  Lemma Inv_child lab ks i k Θ2 : Inv (RNode lab ks) Θ2 → ks !! i = Some k → Inv k (child_theta σ Θ2 lab).
  Proof.
    intros (Hv & Hg & HΘ) Hk. split_and!; [by eapply TValid_child|by eapply NodesGood_child|].
    unfold tconcl in HΘ. simpl in HΘ.
    destruct lab as [r [[Θ G Ω e t Ω']|j|j|j]]; unfold child_theta; cbn [lrule lconcl judg_theta ej_e ej_theta] in *.
    - destruct (TValid_child_theta _ _ _ _ Hv Hk) as [Hc|(A2 & U2 & Θ' & G' & Ω'' & R0 & τa & e' & t' & Ω''' & Heq & Hc)].
      + destruct r; try (by rewrite Hc).
        destruct e as [| | | | |R0 τa e0|]; try (by rewrite Hc).
        destruct Ω as [A0 N0 U0]. apply adequacy_LetRegion in Hv as (Hr & k' & -> & _ & Hp). apply list_lookup_singleton_Some in Hk as [_ <-].
        apply ExpPrem_theta_rg in Hp. rewrite Hp. by apply theta_rel_child.
      + injection Heq as -> -> -> -> -> -> ->. simpl in *. rewrite Hc. by apply theta_rel_child.
    - destruct (TValid_child_theta _ _ _ _ Hv Hk) as [Hc|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Heq & _)];
        [destruct r; by rewrite Hc|done].
    - destruct (TValid_child_theta _ _ _ _ Hv Hk) as [Hc|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Heq & _)];
        [destruct r; by rewrite Hc|done].
    - destruct (TValid_child_theta _ _ _ _ Hv Hk) as [Hc|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Heq & _)];
        [destruct r; by rewrite Hc|done].
  Qed.

  Lemma Inv_root lab ks Θ2 : Inv (RNode lab ks) Θ2 →
    ThetaRel (σ := σ) D (judg_theta (lconcl lab)) Θ2 ∧ ∀ R', LabNOcc lab (NRegion R') → D R'.
  Proof. intros (_ & Hg & HΘ). split; [done|]. exact (NodesGood_root D lab ks Hg). Qed.
End inv.

(** ** Traces, both directions *)

Section traces.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.
  Context (DD : Decls) (FD : list FunDecl) (D : Region → Prop).

  Local Notation Inv := (Inv (σ := σ) DD FD D).

  Theorem IsTrace_rg_1 t tr : IsTrace DD t tr → ∀ Θ2, Inv t Θ2 →
    ∃ tr', IsTrace DD (rg_tree σ Θ2 t) tr' ∧ TraceEq tr' (rg_trace σ σ' tr).
  Proof.
    induction 1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R0 Hp HR _ IH|lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1
      |lab ks i k tr Hp Hi Hk' _ IH]; intros Θ2 HI; destruct (Inv_root DD FD D _ _ _ HI) as [HΘ Hg]; cbn [rg_tree].
    - exists (own_block DD (rg_lab σ Θ2 lab)). split; [apply IT_leaf; by rewrite rule_name_rg_lab|].
      by apply (own_block_rg DD D).
    - destruct (IH _ (Inv_child DD FD D _ _ 0 _ _ HI eq_refl)) as (tr' & Ht & Heq).
      exists (own_block DD (rg_lab σ Θ2 lab) ++ tr'). split; [apply IT_prefix; [by rewrite rule_name_rg_lab|done]|].
      rewrite rg_trace_app. apply Forall2_app; [by apply (own_block_rg DD D)|done].
    - destruct (IH _ (Inv_child DD FD D _ _ 0 _ _ HI eq_refl)) as (tr' & Ht & Heq).
      exists tr'. split; [apply IT_pattern; [by rewrite rule_name_rg_lab|done]|done].
    - destruct (IH _ (Inv_child DD FD D _ _ 0 _ _ HI eq_refl)) as (tr' & Ht & Heq).
      exists (erase (σ R0) tr'). split.
      + apply (IT_letregion _ _ _ _ (σ R0)); [by rewrite rule_name_rg_lab|by rewrite letregion_of_rg, HR|done].
      + eapply TraceEq_trans; [by apply erase_eq|apply erase_rg].
    - destruct (IH0 _ (Inv_child DD FD D _ _ 0 _ _ HI eq_refl)) as (tr0' & Ht0 & Heq0).
      destruct (IH1 _ (Inv_child DD FD D _ _ 1 _ _ HI eq_refl)) as (tr1' & Ht1 & Heq1).
      exists (tr0' ++ tr1'). split; [apply IT_let; [by rewrite rule_name_rg_lab|done|done]|].
      rewrite rg_trace_app. by apply Forall2_app.
    - destruct (IH _ (Inv_child DD FD D _ _ i _ _ HI Hk')) as (tr' & Ht & Heq).
      exists tr'. split; [|done]. apply (IT_case _ _ _ i (rg_tree σ (child_theta σ Θ2 lab) k)); [by rewrite rule_name_rg_lab|done| |done].
      by rewrite list_lookup_map_std, Hk'.
  Qed.

  Theorem IsTrace_rg_2 u tr' : IsTrace DD u tr' → ∀ t Θ2, u = rg_tree σ Θ2 t → Inv t Θ2 →
    ∃ tr, IsTrace DD t tr ∧ TraceEq tr' (rg_trace σ σ' tr).
  Proof.
    induction 1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R0 Hp HR _ IH|lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1
      |lab ks i k tr Hp Hi Hk' _ IH]; intros [lab' ks'] Θ2 [= -> Hks] HI; destruct (Inv_root DD FD D _ _ _ HI) as [HΘ Hg].
    - exists (own_block DD lab'). split; [apply IT_leaf; by rewrite <-(rule_name_rg_lab σ Θ2)|]. by apply (own_block_rg DD D).
    - destruct ks' as [|k' []]; try discriminate. injection Hks as ->.
      destruct (IH k' _ eq_refl (Inv_child DD FD D _ _ 0 _ _ HI eq_refl)) as (tr0 & Ht & Heq).
      exists (own_block DD lab' ++ tr0). split; [apply IT_prefix; [by rewrite <-(rule_name_rg_lab σ Θ2)|done]|].
      rewrite rg_trace_app. apply Forall2_app; [by apply (own_block_rg DD D)|done].
    - destruct ks' as [|k' []]; try discriminate. injection Hks as ->.
      destruct (IH k' _ eq_refl (Inv_child DD FD D _ _ 0 _ _ HI eq_refl)) as (tr0 & Ht & Heq).
      exists tr0. split; [apply IT_pattern; [by rewrite <-(rule_name_rg_lab σ Θ2)|done]|done].
    - destruct ks' as [|k' []]; try discriminate. injection Hks as ->.
      destruct (IH k' _ eq_refl (Inv_child DD FD D _ _ 0 _ _ HI eq_refl)) as (tr0 & Ht & Heq).
      rewrite letregion_of_rg in HR. destruct (letregion_of lab') as [R1|] eqn:E; simpl in HR; [|done].
      injection HR as <-. exists (erase R1 tr0). split.
      + apply (IT_letregion _ _ _ _ R1); [by rewrite <-(rule_name_rg_lab σ Θ2)|done|done].
      + eapply TraceEq_trans; [by apply erase_eq|apply erase_rg].
    - destruct ks' as [|k0' [|k1' []]]; try discriminate. injection Hks as -> ->.
      destruct (IH0 k0' _ eq_refl (Inv_child DD FD D _ _ 0 _ _ HI eq_refl)) as (tr0' & Ht0 & Heq0).
      destruct (IH1 k1' _ eq_refl (Inv_child DD FD D _ _ 1 _ _ HI eq_refl)) as (tr1' & Ht1 & Heq1).
      exists (tr0' ++ tr1'). split; [apply IT_let; [by rewrite <-(rule_name_rg_lab σ Θ2)|done|done]|].
      rewrite rg_trace_app. by apply Forall2_app.
    - subst ks. rewrite list_lookup_map_std in Hk'. destruct (ks' !! i) as [k'|] eqn:E; [|done].
      injection Hk' as <-. destruct (IH k' _ eq_refl (Inv_child DD FD D _ _ i _ _ HI E)) as (tr0 & Ht & Heq).
      exists tr0. split; [|done]. apply (IT_case _ _ _ i k'); [by rewrite <-(rule_name_rg_lab σ Θ2)|done|done|done].
  Qed.

  Theorem W_rg t Θ2 q' : Inv t Θ2 → W DD (rg_tree σ Θ2 t) q' ↔ W DD t (rg_pos σ' q').
  Proof.
    intros HI. split.
    - intros (tr' & Ht & Hw). destruct (IsTrace_rg_2 _ _ Ht t Θ2 eq_refl HI) as (tr & Ht0 & Heq).
      exists tr. split; [done|]. apply writes_rg. by apply (writes_eq _ _ _ Heq).
    - intros (tr & Ht & Hw). destruct (IsTrace_rg_1 _ _ Ht Θ2 HI) as (tr' & Ht' & Heq).
      exists tr'. split; [done|]. apply (writes_eq _ _ _ Heq). by apply writes_rg.
  Qed.

  Theorem W_all_rg t Θ2 q' : Inv t Θ2 → W_all DD (rg_tree σ Θ2 t) q' ↔ W_all DD t (rg_pos σ' q').
  Proof.
    intros HI. split.
    - intros Hall tr Ht. destruct (IsTrace_rg_1 _ _ Ht Θ2 HI) as (tr' & Ht' & Heq).
      apply writes_rg. apply (writes_eq _ _ _ Heq). by apply Hall.
    - intros Hall tr' Ht'. destruct (IsTrace_rg_2 _ _ Ht' t Θ2 eq_refl HI) as (tr & Ht & Heq).
      apply (writes_eq _ _ _ Heq). apply writes_rg. by apply Hall.
  Qed.

  Theorem FirstRead_rg t Θ2 q' : Inv t Θ2 → FirstRead DD (rg_tree σ Θ2 t) q' ↔ FirstRead DD t (rg_pos σ' q').
  Proof.
    intros HI. split.
    - intros (tr' & Ht & Hf). destruct (IsTrace_rg_2 _ _ Ht t Θ2 eq_refl HI) as (tr & Ht0 & Heq).
      exists tr. split; [done|]. apply first_read_rg. by apply (first_read_eq _ _ _ Heq).
    - intros (tr & Ht & Hf). destruct (IsTrace_rg_1 _ _ Ht Θ2 HI) as (tr' & Ht' & Heq).
      exists tr'. split; [done|]. apply (first_read_eq _ _ _ Heq). by apply first_read_rg.
  Qed.

  Lemma Asym_rg lab ks Θ2 q' : Inv (RNode lab ks) Θ2 →
    Asym DD (List.map (rg_tree σ (child_theta σ Θ2 lab)) ks) q' ↔ Asym DD ks (rg_pos σ' q').
  Proof.
    intros HI. unfold Asym. setoid_rewrite list_lookup_map_std. split.
    - intros [(i & k & Hi & Hk & HW) Hn']. split.
      + apply fmap_Some in Hk as (k0 & Hk & ->). exists i, k0. split_and!; [done|done|].
        by apply (W_rg _ _ _ (Inv_child DD FD D _ _ i _ _ HI Hk)).
      + intros Hall. apply Hn'. intros j k' Hj Hk'. apply fmap_Some in Hk' as (k0 & Hk' & ->).
        apply (W_rg _ _ _ (Inv_child DD FD D _ _ j _ _ HI Hk')). by apply (Hall j).
    - intros [(i & k & Hi & Hk & HW) Hn']. split.
      + exists i, (rg_tree σ (child_theta σ Θ2 lab) k). rewrite Hk. split_and!; [done|done|].
        by apply (W_rg _ _ _ (Inv_child DD FD D _ _ i _ _ HI Hk)).
      + intros Hall. apply Hn'. intros j k' Hj Hk'. apply (W_rg _ _ _ (Inv_child DD FD D _ _ j _ _ HI Hk')).
        apply (Hall j); [done|by rewrite Hk'].
  Qed.

  Local Lemma mas_rg lab ks Θ2 i q' : Inv (RNode lab ks) Θ2 →
    Forall (λ k, ∀ Θk q, Inv k Θk → MustAgree DD (rg_tree σ Θk k) q ↔ MustAgree DD k (rg_pos σ' q)) ks →
    (∃ M, List.map (MustAgree DD) (List.map (rg_tree σ (child_theta σ Θ2 lab)) ks) !! i = Some M ∧ M q') ↔
    (∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M (rg_pos σ' q')).
  Proof.
    intros HI IH. rewrite !list_lookup_map_std. destruct (ks !! i) as [k|] eqn:E; simpl.
    - pose proof (Forall_lookup_1 _ _ _ _ IH E) as Hk'.
      pose proof (Hk' _ q' (Inv_child DD FD D _ _ i _ _ HI E)) as Hkq.
      split; intros (M & [= <-] & HM); eexists; split; try done; by apply Hkq.
    - split; by intros (M & ? & _).
  Qed.

  Theorem MustAgree_rg t Θ2 q' : Inv t Θ2 → MustAgree DD (rg_tree σ Θ2 t) q' ↔ MustAgree DD t (rg_pos σ' q').
  Proof.
    revert Θ2 q'. induction t as [lab ks IH] using rtree_ind'. intros Θ2 q' HI.
    destruct (Inv_root DD FD D _ _ _ HI) as [HΘ Hg]. cbn [rg_tree MustAgree].
    rewrite rule_name_rg_lab. destruct (rule_name (lrule lab)); try done.
    - by apply (OwnRead_rg DD D).
    - by apply (OwnRead_rg DD D).
    - rewrite !(mas_rg lab ks Θ2) by done. apply or_iff_compat_l. apply and_iff_compat_l.
      rewrite list_lookup_map_std. split.
      + intros (k0 & Hk0 & HW). apply fmap_Some in Hk0 as (k0' & Hk0 & ->). exists k0'. split; [done|].
        by rewrite (W_rg _ _ _ (Inv_child DD FD D _ _ 0 _ _ HI Hk0)) in HW.
      + intros (k0 & Hk0 & HW). exists (rg_tree σ (child_theta σ Θ2 lab) k0). rewrite Hk0. split; [done|].
        by rewrite (W_rg _ _ _ (Inv_child DD FD D _ _ 0 _ _ HI Hk0)).
    - by rewrite (mas_rg lab ks Θ2).
    - rewrite (Asym_rg lab ks Θ2) by done. apply or_iff_compat_r. split.
      + intros (i & M & Hi & HM & Hq). destruct (proj1 (mas_rg lab ks Θ2 i q' HI IH) (ex_intro _ M (conj HM Hq)))
          as (M' & ? & ?). by exists i, M'.
      + intros (i & M & Hi & HM & Hq). destruct (proj2 (mas_rg lab ks Θ2 i q' HI IH) (ex_intro _ M (conj HM Hq)))
          as (M' & ? & ?). by exists i, M'.
    - by rewrite (mas_rg lab ks Θ2), (OwnRead_rg DD D), (OwnWrite_rg DD D).
    - by rewrite (mas_rg lab ks Θ2), (OwnRead_rg DD D), (OwnWrite_rg DD D).
    - by rewrite (mas_rg lab ks Θ2), (OwnRead_rg DD D), (OwnWrite_rg DD D).
    - by rewrite (mas_rg lab ks Θ2), (OwnRead_rg DD D), (OwnWrite_rg DD D).
    - rewrite (mas_rg lab ks Θ2) by done. apply and_iff_compat_l. rewrite letregion_of_rg.
      destruct (letregion_of lab) as [R0|]; simpl; [|done]. destruct q' as [Rq πq]. simpl.
      split; intros Hne Heq; apply Hne; [injection Heq as ->; by rewrite rg_fg|injection Heq as <-; by rewrite rg_gf].
  Qed.
End traces.

(** ** Good positions *)

Section good.
  Context (DD : Decls) (D : Region → Prop).

  Lemma own_block_good lab : (∀ R', LabNOcc lab (NRegion R') → D R') → TraceGood D (own_block DD lab).
  Proof.
    intros Hg. assert (Hs : ∀ l, NRegion (pos_region (loc_pos l)) ∈ loc_names l) by (intros; by right; left).
    destruct lab as [r [[Θ G Ω e t Ω']| | |]]; unfold own_block, TraceGood; simpl in *; destruct r; try constructor.
    - apply Hg. left. simpl. right. right. left. apply Hs.
    - constructor.
    - destruct e as [| |K l args| | | |]; repeat constructor.
      + apply Hg. left. simpl. left. unfold loc_names, pos_names. set_solver.
      + intros q Hq. unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [-> _].
        apply Hg. left. simpl. left. unfold loc_names, pos_names. set_solver.
    - destruct e as [| | | |l le e0| |]; try constructor. destruct le as [R0 τ| | |]; repeat constructor.
      + apply Hg. left. simpl. left. set_solver.
      + intros q Hq. unfold region_set in Hq. apply bool_decide_eq_true in Hq as [-> _]. apply Hg. left. simpl. left.
        set_solver.
    - destruct e as [| | | |l le e0| |]; repeat constructor.
      + apply Hg. left. simpl. left. unfold loc_names, pos_names. set_solver.
      + intros q Hq. unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [-> _].
        apply Hg. left. simpl. left. unfold loc_names, pos_names. set_solver.
    - destruct e as [| | | |l le e0| |]; try constructor. destruct le; repeat constructor.
      + apply Hg. left. simpl. left. unfold loc_names, pos_names. set_solver.
      + intros q Hq. apply bool_decide_eq_true in Hq as ->. apply Hg. left. simpl. left. unfold loc_names, pos_names.
        set_solver.
    - destruct e as [| | | |l le e0| |]; repeat constructor.
      + apply Hg. left. simpl. left. unfold loc_names, pos_names. set_solver.
      + intros q Hq. unfold desc_set in Hq. apply bool_decide_eq_true in Hq as [-> _].
        apply Hg. left. simpl. left. unfold loc_names, pos_names. set_solver.
  Qed.

  Lemma TraceGood_app tr1 tr2 : TraceGood D tr1 → TraceGood D tr2 → TraceGood D (tr1 ++ tr2).
  Proof. apply Forall_app_2. Qed.

  Lemma TraceGood_erase R tr : TraceGood D tr → TraceGood D (erase R tr).
  Proof.
    induction 1 as [|b tr Hb _ IH]; [constructor|]. rewrite erase_cons_rg.
    destruct b as [q|w]; simpl.
    - destruct (decide (pos_region q = R)); [done|]. by constructor.
    - constructor; [|done]. intros q Hq. apply andb_true_iff in Hq as [Hq _]. by apply Hb.
  Qed.

  Theorem trace_good t tr : IsTrace DD t tr → NodesGood D t → TraceGood D tr.
  Proof.
    induction 1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R0 Hp HR _ IH|lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1
      |lab ks i k tr Hp Hi Hk' _ IH]; intros Hg.
    - exact (own_block_good lab (NodesGood_root D lab ks Hg)).
    - apply TraceGood_app; [exact (own_block_good lab (NodesGood_root D lab [k] Hg))|apply IH; by eapply (NodesGood_child D _ _ 0)].
    - apply IH. by eapply (NodesGood_child D _ _ 0).
    - apply TraceGood_erase, IH. by eapply (NodesGood_child D _ _ 0).
    - apply TraceGood_app; [apply IH0; by eapply (NodesGood_child D _ _ 0)|apply IH1; by eapply (NodesGood_child D _ _ 1)].
    - apply IH. by eapply NodesGood_child.
  Qed.

  Lemma writes_good q tr : TraceGood D tr → writes q tr → D (pos_region q).
  Proof.
    unfold writes, kproj. intros Hg Hw. apply elem_of_list_join in Hw as (evs & Hin & Hb).
    apply elem_of_list_fmap in Hb as (b & -> & Hb). unfold TraceGood in Hg. rewrite Forall_forall in Hg.
    specialize (Hg b Hb). destruct b as [q0|w]; simpl in *.
    - destruct (decide (q0 = q)); set_solver.
    - destruct (w q) eqn:E; [by apply Hg|set_solver].
  Qed.

  Lemma first_read_good q tr : TraceGood D tr → first_read q tr → D (pos_region q).
  Proof.
    unfold first_read. intros Hg Hf. assert (Hin : ERead q ∈ kproj q tr).
    { destruct (kproj q tr) as [|e evs]; simpl in Hf; [done|]. injection Hf as ->. by left. }
    unfold kproj in Hin. apply elem_of_list_join in Hin as (evs & Hin & Hb).
    apply elem_of_list_fmap in Hb as (b & -> & Hb). unfold TraceGood in Hg. rewrite Forall_forall in Hg.
    specialize (Hg b Hb). destruct b as [q0|w]; simpl in *.
    - destruct (decide (q0 = q)); [by subst|set_solver].
    - destruct (w q); set_solver.
  Qed.

  Lemma W_good t q : NodesGood D t → W DD t q → D (pos_region q).
  Proof. intros Hg (tr & Ht & Hw). eapply writes_good; [|done]. by eapply trace_good. Qed.

  Lemma FirstRead_good t q : NodesGood D t → FirstRead DD t q → D (pos_region q).
  Proof. intros Hg (tr & Ht & Hf). eapply first_read_good; [|done]. by eapply trace_good. Qed.

  Lemma OwnRead_good lab q : (∀ R', LabNOcc lab (NRegion R') → D R') → OwnRead DD lab q → D (pos_region q).
  Proof.
    intros Hg Hq. pose proof (own_block_good lab Hg) as Hb. unfold TraceGood in Hb. rewrite Forall_forall in Hb.
    exact (Hb _ Hq).
  Qed.

  Theorem MustAgree_good t q : NodesGood D t → MustAgree DD t q → D (pos_region q).
  Proof.
    revert q. induction t as [lab ks IH] using rtree_ind'. intros q Hg. cbn [MustAgree].
    pose proof (NodesGood_root D _ _ Hg) as Hr.
    assert (Hc : ∀ i M, List.map (MustAgree DD) ks !! i = Some M → M q → D (pos_region q)).
    { intros i M HM Hq. rewrite list_lookup_map_std in HM. apply fmap_Some in HM as (k & Hk & ->).
      rewrite Forall_forall in IH. apply (IH k ltac:(by eapply elem_of_list_lookup_2)); [|done].
      by eapply NodesGood_child. }
    assert (HW : ∀ i k, ks !! i = Some k → W DD k q → D (pos_region q))
      by (intros i k Hk; apply W_good; by eapply NodesGood_child).
    destruct (rule_name (lrule lab)); try done; intros H.
    - by apply (OwnRead_good lab).
    - by apply (OwnRead_good lab).
    - destruct H as [(M & HM & Hq)|((M & HM & Hq) & _)]; by eapply Hc.
    - destruct H as (M & HM & Hq). by eapply Hc.
    - destruct H as [(i & M & _ & HM & Hq)|((i & k & _ & Hk & HWk) & _)]; [by eapply Hc|by eapply HW].
    - destruct H as [H|((M & HM & Hq) & _)]; [by apply (OwnRead_good lab)|by eapply Hc].
    - destruct H as [H|((M & HM & Hq) & _)]; [by apply (OwnRead_good lab)|by eapply Hc].
    - destruct H as [H|((M & HM & Hq) & _)]; [by apply (OwnRead_good lab)|by eapply Hc].
    - destruct H as [H|((M & HM & Hq) & _)]; [by apply (OwnRead_good lab)|by eapply Hc].
    - destruct H as ((M & HM & Hq) & _). by eapply Hc.
  Qed.
End good.

(** ** lem:mustagree-rename, item 2 *)

Section item2.
  Context (DD : Decls) (FD : list FunDecl) (R Rf : Region).

  Local Notation good := (λ R' : Region, R' ≠ Rf).
  Local Notation σ := (rswp R Rf).
  Local Notation θ := (rg_pos (rrepl R Rf)).

  Lemma rg_pos_repl_swp q : pos_region q ≠ Rf → θ q = rg_pos σ q.
  Proof. intros H. unfold rg_pos. by rewrite rrepl_rswp. Qed.

  (** The image of a set of good positions under [θ], characterized. *)
  Lemma image_char (P P' : Pos → Prop) :
    (∀ q', P' q' ↔ P (rg_pos σ q')) → (∀ q, P q → pos_region q ≠ Rf) → ∀ q', P' q' ↔ ∃ q, q' = θ q ∧ P q.
  Proof.
    intros HP Hg q'. rewrite HP. split.
    - intros Hq. exists (rg_pos σ q'). split; [|done]. rewrite rg_pos_repl_swp by (by apply Hg).
      by rewrite (rg_pos_fg (σ := σ) (σ' := σ)).
    - intros (q & -> & Hq). rewrite rg_pos_repl_swp by (by apply Hg). by rewrite (rg_pos_gf (σ := σ) (σ' := σ)).
  Qed.

  (** No position of the renamed sets stands at [R] when [R ≠ R_f]: the
      retained entry [Θ(R)] creates no event. *)
  Lemma image_not_R q : R ≠ Rf → pos_region (θ q) ≠ R.
  Proof. intros Hne. unfold rg_pos, rrepl. simpl. case_decide; congruence. Qed.

  Context (t : rtree TLabel).
  Context (Hv : TValid DD FD t) (Hep : IsExpOrPat (tconcl t)) (Hf : DerivFresh (NRegion Rf) t)
    (HΘ : judg_theta (tconcl t) !! Rf = None).

  Local Notation Θ2 := (theta_ext R Rf (judg_theta (tconcl t))).

  Lemma item2_inv : Inv (σ := σ) DD FD good t Θ2.
  Proof. split_and!; [done|by apply fresh_nodes_good|by apply theta_ext_rel]. Qed.

  Lemma item2_rel : rtree_rel LabelEq (rg_tree σ Θ2 t) (subst_reg_tree R Rf t).
  Proof.
    unfold subst_reg_tree. apply rg_tree_agree. intros p lab R' Hl HR. symmetry. apply rrepl_rswp.
    intros ->. by apply (proj1 (Hf p lab Hl)).
  Qed.

  Lemma item2_good : NodesGood good t.
  Proof. by apply fresh_nodes_good. Qed.

  (** The traces correspond both ways, up to relabelling. The theorems
      after it give each set of the renamed derivation as the image of the
      original's. *)
  Theorem IsTrace_subst_reg :
    (∀ tr', IsTrace DD (subst_reg_tree R Rf t) tr' → ∃ tr, IsTrace DD t tr ∧ TraceEq tr' (rg_trace σ σ tr)) ∧
    (∀ tr, IsTrace DD t tr → ∃ tr', IsTrace DD (subst_reg_tree R Rf t) tr' ∧ TraceEq tr' (rg_trace σ σ tr)).
  Proof.
    split.
    - intros tr' H. apply (IsTrace_rel (DD := DD) _ _ tr' item2_rel) in H.
      exact (IsTrace_rg_2 DD FD good _ _ H t Θ2 eq_refl item2_inv).
    - intros tr Ht. destruct (IsTrace_rg_1 DD FD good _ _ Ht Θ2 item2_inv) as (tr' & Ht' & Heq).
      exists tr'. split; [|done]. by apply (IsTrace_rel (DD := DD) _ _ tr' item2_rel).
  Qed.

  Theorem W_subst_reg q' : W DD (subst_reg_tree R Rf t) q' ↔ ∃ q, q' = θ q ∧ W DD t q.
  Proof.
    revert q'. apply image_char; [|intros q Hq; exact (W_good DD good t q item2_good Hq)].
    intros q'. rewrite <-(W_rel (DD := DD) _ _ q' item2_rel). exact (W_rg DD FD good t Θ2 q' item2_inv).
  Qed.

  Theorem FirstRead_subst_reg q' : FirstRead DD (subst_reg_tree R Rf t) q' ↔ ∃ q, q' = θ q ∧ FirstRead DD t q.
  Proof.
    revert q'. apply image_char; [|intros q Hq; exact (FirstRead_good DD good t q item2_good Hq)].
    intros q'. rewrite <-(FirstRead_rel (DD := DD) _ _ q' item2_rel). exact (FirstRead_rg DD FD good t Θ2 q' item2_inv).
  Qed.

  Theorem MustAgree_subst_reg q' : MustAgree DD (subst_reg_tree R Rf t) q' ↔ ∃ q, q' = θ q ∧ MustAgree DD t q.
  Proof.
    revert q'. apply image_char; [|intros q Hq; exact (MustAgree_good DD good t q item2_good Hq)].
    intros q'. rewrite <-(MustAgree_rel (DD := DD) _ _ q' item2_rel). exact (MustAgree_rg DD FD good t Θ2 q' item2_inv).
  Qed.

  (** [W_all]: pointwise always; as an image when a trace exists, which
      clause-completeness gives (traces are defined at clause-complete
      derivations). *)
  Theorem W_all_subst_reg_pointwise q' : W_all DD (subst_reg_tree R Rf t) q' ↔ W_all DD t (rg_pos σ q').
  Proof. rewrite <-(W_all_rel (DD := DD) _ _ q' item2_rel). exact (W_all_rg DD FD good t Θ2 q' item2_inv). Qed.

  Theorem W_all_subst_reg (Hcc : ClauseComplete t) q' :
    W_all DD (subst_reg_tree R Rf t) q' ↔ ∃ q, q' = θ q ∧ W_all DD t q.
  Proof.
    revert q'. apply image_char; [apply W_all_subst_reg_pointwise|].
    intros q Hq. destruct (traces_nonempty (DD := DD) (FD := FD) t Hv Hcc ltac:(by destruct (tconcl t))) as [tr Ht].
    eapply writes_good; [by eapply trace_good, item2_good|]. by apply Hq.
  Qed.
End item2.

(** The retained [Θ(R)] creates no event: when [R ≠ R_f], no trace of the
    renamed derivation reads or writes a position of [R]. *)
Lemma no_event_at_R DD FD R Rf t tr' q :
  TValid DD FD t → DerivFresh (NRegion Rf) t → judg_theta (tconcl t) !! Rf = None →
  R ≠ Rf → IsTrace DD (subst_reg_tree R Rf t) tr' → pos_region q = R → ¬ writes q tr' ∧ BRead q ∉ tr'.
Proof.
  intros Hv Hf HΘ Hne Ht Hq.
  destruct (proj1 (IsTrace_subst_reg DD FD R Rf t Hv Hf HΘ) tr' Ht) as (tr & Ht0 & Heq).
  pose proof (trace_good DD (λ R', R' ≠ Rf) t tr Ht0 (fresh_nodes_good Rf t Hf)) as Hg.
  split.
  - intros Hw. apply (writes_eq _ _ _ Heq) in Hw. apply (writes_rg (σ := rswp R Rf) (σ' := rswp R Rf)) in Hw.
    apply (writes_good _ _ _ Hg) in Hw. apply Hw. destruct q as [Rq πq]. simpl in *. subst. unfold rswp.
    repeat case_decide; congruence.
  - intros Hr. apply (BRead_TraceEq (σ := rswp R Rf) (σ' := rswp R Rf) _ _ _ Heq) in Hr.
    unfold TraceGood in Hg. rewrite Forall_forall in Hg. apply Hg in Hr. apply Hr. destruct q as [Rq πq].
    simpl in *. subst. unfold rswp. repeat case_decide; congruence.
Qed.

(** The source's item 2, at an expression root: [D] clause-complete, and
    [R_f] fresh as lem:subst-reg asks (the derivation, the declarations,
    [dom Θ]). [Dθ] is a valid clause-complete derivation, and each of the
    four sets is the image under [θ] of [D]'s. *)
Theorem lem_mustagree_rename_region DD FD R Rf t Θ G Ω e τ̂ Ω' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
  DerivFresh (NRegion Rf) t → NRegion Rf ∉ fundecls_names FD → Θ !! Rf = None →
  let Dθ := subst_reg_tree R Rf t in let θ := rg_pos (rrepl R Rf) in
  TValid DD FD Dθ ∧ ClauseComplete Dθ ∧
  (∀ q', W DD Dθ q' ↔ ∃ q, q' = θ q ∧ W DD t q) ∧
  (∀ q', W_all DD Dθ q' ↔ ∃ q, q' = θ q ∧ W_all DD t q) ∧
  (∀ q', FirstRead DD Dθ q' ↔ ∃ q, q' = θ q ∧ FirstRead DD t q) ∧
  (∀ q', MustAgree DD Dθ q' ↔ ∃ q, q' = θ q ∧ MustAgree DD t q).
Proof.
  intros Hv Hcc Hc Hf HFD HΘ Dθ θ. assert (Hep : IsExpOrPat (tconcl t)) by (by rewrite Hc).
  assert (HΘ' : judg_theta (tconcl t) !! Rf = None) by (by rewrite Hc).
  destruct (rename_reg_tree DD FD R Rf t Hv Hep Hf HΘ') as (H1 & H2 & _).
  split_and!; [done|by apply H2|exact (W_subst_reg DD FD R Rf t Hv Hf HΘ')
    |exact (W_all_subst_reg DD FD R Rf t Hv Hep Hf HΘ' Hcc)|exact (FirstRead_subst_reg DD FD R Rf t Hv Hf HΘ')
    |exact (MustAgree_subst_reg DD FD R Rf t Hv Hf HΘ')].
Qed.

(** The same at a clause root (T-Pattern's judgment), through the clause
    form of lem:subst-reg. *)
Theorem lem_mustagree_rename_region_pat DD FD R Rf t Θ s G Ω p τ̂ Ω' :
  TValid DD FD t → ClauseComplete t → tconcl t = JPat (MkPJ Θ s G Ω p τ̂ Ω') →
  DerivFresh (NRegion Rf) t → NRegion Rf ∉ fundecls_names FD → Θ !! Rf = None →
  let Dθ := subst_reg_tree R Rf t in let θ := rg_pos (rrepl R Rf) in
  TValid DD FD Dθ ∧ ClauseComplete Dθ ∧
  (∀ q', W DD Dθ q' ↔ ∃ q, q' = θ q ∧ W DD t q) ∧
  (∀ q', W_all DD Dθ q' ↔ ∃ q, q' = θ q ∧ W_all DD t q) ∧
  (∀ q', FirstRead DD Dθ q' ↔ ∃ q, q' = θ q ∧ FirstRead DD t q) ∧
  (∀ q', MustAgree DD Dθ q' ↔ ∃ q, q' = θ q ∧ MustAgree DD t q).
Proof.
  intros Hv Hcc Hc Hf HFD HΘ Dθ θ. assert (Hep : IsExpOrPat (tconcl t)) by (by rewrite Hc).
  assert (HΘ' : judg_theta (tconcl t) !! Rf = None) by (by rewrite Hc).
  destruct (rename_reg_tree DD FD R Rf t Hv Hep Hf HΘ') as (H1 & H2 & _).
  split_and!; [done|by apply H2|exact (W_subst_reg DD FD R Rf t Hv Hf HΘ')
    |exact (W_all_subst_reg DD FD R Rf t Hv Hep Hf HΘ' Hcc)|exact (FirstRead_subst_reg DD FD R Rf t Hv Hf HΘ')
    |exact (MustAgree_subst_reg DD FD R Rf t Hv Hf HΘ')].
Qed.
