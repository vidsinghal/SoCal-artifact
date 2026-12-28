(** * lem:transport on actual derivations

    Every positive example applies [transport_core] or [lem_transport]
    ([SoCal.Results.Transport]) to an actual valid clause-complete tree of
    the example library and reads its output relation; every failure shows
    that no valid derivation of the transported judgment exists, with the
    restrictions other than the one at issue holding.

    Positive:
    - [ex_lr_partial_total]: [letregion R5 : P in letloc l5 = start R5 in
      let q = MkP l5 in w] ([tlr]) at the empty input [A] (no region, no
      observation) and a replacement keying [R_b] and [R2] with total
      families; [Δ_N = {L_b^{R_b}}] (allowed: off the input's domain,
      [restrictions_off_domain]). The replacement's unwritten entries are
      carried to the output; the local region [R5] is observed nowhere at
      the node ([Θ] has no [R5]) on either side; the output keys exactly
      [R_b] and [R2].
    - [ex_leaf_partial_total]: [Leaf L^R] ([bleaf_in]) at a partial
      family ([L] at [R.ε] only) and the total constant family. [W] is
      [Desc(R, ε)], and the output observes the original output there,
      including at [R.(Node,1)], where the original input was undefined.
    - [ex_start_written]: [letloc l5 = start R5 in …] ([tst]) at an
      unstarted [R5], with a replacement adding [R2]. At [R5.ε], in [W],
      the output observes the original output's [L5], not the replacement
      input's [φ]; at [R2.ε], off [W], the replacement's [L_w]; at [R_b.ε],
      off [W] and undefined in the replacement, undefined.
    - [ex_let_intermediate]: [let q = MkP l5 in w] ([tlet5]) with a
      replacement adding [R2]: the transported T-Let node's intermediate
      state observes [L_w] at [R2.ε], where the original's observes
      nothing.
    - [ex_case_asym]: [tasym], whose clauses write different sets
      ([Desc(R, ε)] and nothing), with a replacement adding [R_f]: one
      output for both clauses, the original's at [R.ε] and [R.(Node,1)]
      (at these [Asym] positions the replacement must agree with the input,
      which equals the output by lem:silent-clause), the replacement's at
      [R_f.ε]. [ex_case_asym_mustagree] (predicate
      only): [R.(Node,1)] is in [MustAgree] by [Asym], though no rule of
      the tree reads it.
    - [ex_after_source]: the same instance through [lem_transport], the
      source's statement with all five restrictions.
    - [ex_after_same_position]: [letloc L3^R = after(Tree@L2^R) in …]
      ([t5] of [SoCal.Examples.Typing]) with [Δ_N = {L9^{R.ε}}]: a pending
      member at the very position After reads is allowed (After constrains
      the occupancy of the proper descendants only).

    Failures (each: no valid derivation of the transported judgment, at
    every replacement input for the restriction failures):
    - [ex_after_disagree]: the replacement observes [L9] where After reads
      [L2] ([R.ε ∈ MustAgree]); sort and avoidance hold.
    - [ex_after_occupied]: [Δ_N = {L9^{R.(Node,1)}}], at a position whose
      occupancy After constrains (restriction 3); (1), (2), (4), (5) hold.
    - [ex_after_absent]: [Δ_N = {L2^R}], the location After requires absent
      (restriction 5); its position is not occupancy-constrained and (1),
      (2), (4) hold.
    - [ex_lr_key_collision]: a replacement keying [R5], unstarted, the
      region the [letregion] binds; [R5 ∉ dom Θ], so it shows at no
      position: sort, entry avoidance and agreement hold, region-key
      avoidance fails.

    Predicate-only: [ex_obs_not_env] (two environments with the same
    observations everywhere and the same keys are not pointwise equal when
    one is not of its sort; with different keys, observations alone do not
    tell a missing region from an unstarted one outside [dom Θ]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Traces Results.Traces
  Effects Results.Effects Results.StoreWF Results.Weaken Results.TraceMap Results.TraceDom
  Results.TransportDefs Results.Transport
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.TraceCase.

Ltac cc := apply cc_of_labels; intros ?lab ?Hl; simpl in Hl;
  repeat (apply elem_of_cons in Hl as [->|Hl]; [intros ?n ?Hn; discriminate Hn|]); by apply not_elem_of_nil in Hl.

Notation L9 := (MkAtom 30).

(** ** Helpers *)

Lemma AOfSort_const Θ R τ L : Θ !! R = Some τ → AOfSort DD Θ {[R := Started (fam_const DD τ L)]}.
Proof.
  intros HΘ R' f Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-. exists τ. split; [done|].
  intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
Qed.

(** What a constant-family environment observes. *)
Lemma obs_const_inv Θ R τ L q o : obs_at DD Θ {[R := Started (fam_const DD τ L)]} q = Some o →
  pos_region q = R ∧ o = OLoc (MkLoc L q).
Proof.
  intros Ho. unfold obs_at in Ho. apply observe_spec in Ho as (τR & HΘ & Hp & [[HA _]|(f & L' & HA & Hf & ->)]).
  - apply lookup_singleton_Some in HA as [_ HA]. discriminate.
  - apply lookup_singleton_Some in HA as [HR HA]. injection HA as <-. unfold fam_const in Hf.
    case_decide; [|done]. injection Hf as ->. split; [done|]. by destruct q.
Qed.

Lemma obs_const_root Θ R τ L : Θ !! R = Some τ →
  obs_at DD Θ {[R := Started (fam_const DD τ L)]} (MkPos R []) = Some (OLoc (MkLoc L (MkPos R []))).
Proof.
  intros HΘ. rewrite (obs_at_started DD Θ _ R [] τ _ HΘ ltac:(constructor) (lookup_singleton _ _)).
  unfold fam_const. destruct (decide (PathOf DD τ [])) as [_|Hp]; [done|]. exfalso. apply Hp. constructor.
Qed.

(** The root of a valid tree whose subject is a [letloc … after …] is a
    T-LetLoc-After instance; likewise for [letregion]. *)
Lemma after_rule FD lab ks j : TValid DD FD (RNode lab ks) → lconcl lab = JExp j →
  (∃ l t' e, ej_e j = ELetLoc l (LAfter t') e) → Rule_After DD j.
Proof.
  intros Hv Hj (l & t' & e & He). apply TValid_node in Hv as [[Hr _] _]. unfold RuleConcl in Hr. rewrite Hj in Hr.
  destruct j as [Θ [Γ Σ C] [A N U] e0 t [A' N' U']]; simpl in He; subst e0.
  destruct (lrule lab); simpl in Hr; done.
Qed.

Lemma letregion_rule FD lab ks j : TValid DD FD (RNode lab ks) → lconcl lab = JExp j →
  (∃ R τ e, ej_e j = ELetRegion R τ e) → ∃ A2 U2, Rule_LetRegion A2 U2 j.
Proof.
  intros Hv Hj (R & τ & e & He). apply TValid_node in Hv as [[Hr _] _]. unfold RuleConcl in Hr. rewrite Hj in Hr.
  destruct j as [Θ [Γ Σ C] [A N U] e0 t [A' N' U']]; simpl in He; subst e0.
  destruct (lrule lab) as [| | | | | | | | | | |A2 U2| |]; simpl in Hr; try done. by exists A2, U2.
Qed.

Ltac nodes H := apply AtNode_labels in H as (lab & Hlab & H); simpl in Hlab;
  repeat (apply elem_of_cons in Hlab as [->|Hlab]; [unfold NodeSub, NodeOcc, NodeAbs in H; simpl in H|]);
  [..|by apply not_elem_of_nil in Hlab].
Ltac refute := repeat match goal with
  | H : _ ∨ _ |- _ => destruct H
  | H : ∃ _, _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  | H : _ ∈ _ :: _ |- _ => apply elem_of_cons in H as [H|H]
  | H : _ ∈ [] |- _ => by apply not_elem_of_nil in H
  end; unfold pos_extend in *; simpl in *; simplify_eq; try done.

(** ** T-LetLoc-After: [t5], at [Θ_b], input [Ω4 = (A_c(L2), N4, U4)] *)

Lemma cc_t5 : ClauseComplete t5.
Proof. cc. Qed.

Definition j5 (A : AEnv) (N : LocSet) (B : AEnv) (N' U' : LocSet) : Judg :=
  JExp (MkEJ Θb (MkTyCtx Γ4 Σ4 C2) (MkAlCtx A N U4) e5 tT (MkAlCtx B N' U')).

Lemma no_t5 A N P : (Rule_After DD (MkEJ Θb (MkTyCtx Γ4 Σ4 C2) (MkAlCtx A N U4) e5 tT P) → False) →
  ¬ ∃ t', TValid DD [] t' ∧ ∃ B N' U', tconcl t' = j5 A N B N' U' ∧ P = MkAlCtx B N' U'.
Proof.
  intros Hn ([lab ks] & Hv & B & N' & U' & Hc & ->). apply Hn. unfold tconcl in Hc. simpl in Hc.
  apply (after_rule [] lab ks _ Hv Hc). by do 3 eexists.
Qed.

Lemma t5_binders : expr_binders e5 = [NAtom L3; NVar vz].
Proof. done. Qed.

Lemma PathsAt_N1 : PathsAt DD Θb pR [κN1].
Proof. exists Tree. split; [tyat|apply PathOf_Tree_N1]. Qed.

(** A member at [R.(Node,1)]: After constrains that position's occupancy. *)
Notation x9N := (MkLoc L9 pRN).
Notation x9 := (MkLoc L9 pR).

Theorem ex_after_occupied :
  Occupied DD t5 (loc_pos x9N) ∧ ¬ Subtracted DD t5 x9N ∧ ¬ Required t5 x9N ∧ ¬ Absent t5 x9N ∧ Avd x9N (expr_binders e5) ∧
  ∀ A1, ¬ ∃ t', TValid DD [] t' ∧ ∃ B N' U', tconcl t' = j5 A1 (N4 ∪ {[x9N]}) B N' U'.
Proof.
  split_and!.
  - exists [], (rlabel t5). split; [done|]. simpl. exists [κN1]. split_and!; [apply PathsAt_N1|done|done].
  - intros H. nodes H; refute.
  - intros H. apply AtNode_labels in H as (lab & Hlab & H); simpl in Hlab;
      repeat (apply elem_of_cons in Hlab as [->|Hlab]; [unfold NodeReq in H; simpl in H; refute|]);
      by apply not_elem_of_nil in Hlab.
  - intros H. nodes H; refute.
  - rewrite t5_binders. intros n Hn. unfold loc_names, pos_names in Hn. simpl in Hn. set_solver.
  - intros A1 (t' & Hv & B & N' & U' & Hc). apply (no_t5 A1 (N4 ∪ {[x9N]}) (MkAlCtx B N' U')); [|by exists t'; split; [|by exists B, N', U']].
    intros (_ & _ & _ & _ & _ & _ & _ & Hdesc & _). apply (Hdesc [κN1] L9 PathsAt_N1); [done|]. set_solver.
Qed.

(** The location After requires absent: a single location, at a position
    whose occupancy no premise constrains. *)
Theorem ex_after_absent :
  Absent t5 (lr L2) ∧ ¬ Occupied DD t5 (loc_pos (lr L2)) ∧ ¬ Subtracted DD t5 (lr L2) ∧ ¬ Required t5 (lr L2) ∧
  Avd (lr L2) (expr_binders e5) ∧
  ∀ A1, ¬ ∃ t', TValid DD [] t' ∧ ∃ B N' U', tconcl t' = j5 A1 (N4 ∪ {[lr L2]}) B N' U'.
Proof.
  split_and!.
  - exists [], (rlabel t5). by split.
  - intros H. nodes H; refute.
  - intros H. nodes H; refute.
  - intros H. apply AtNode_labels in H as (lab & Hlab & H); simpl in Hlab;
      repeat (apply elem_of_cons in Hlab as [->|Hlab]; [unfold NodeReq in H; simpl in H; refute|]);
      by apply not_elem_of_nil in Hlab.
  - rewrite t5_binders. intros n Hn. unfold loc_names, pos_names in Hn. simpl in Hn. set_solver.
  - intros A1 (t' & Hv & B & N' & U' & Hc). apply (no_t5 A1 (N4 ∪ {[lr L2]}) (MkAlCtx B N' U')); [|by exists t'; split; [|by exists B, N', U']].
    intros (_ & _ & _ & _ & _ & HnN & _). apply HnN. set_solver.
Qed.

(** Disagreement at After's read. *)
Theorem ex_after_disagree :
  MustAgree DD t5 pR ∧ obs_at DD Θb (Ac L9) pR ≠ obs_at DD Θb (Ac L2) pR ∧
  AOfSort DD Θb (Ac L9) ∧ TAvoid DD Θb (Ac L2) (Ac L9) (expr_binders e5) ∧
  ∀ N, ¬ ∃ t', TValid DD [] t' ∧ ∃ B N' U', tconcl t' = j5 (Ac L9) N B N' U'.
Proof.
  split_and!.
  - simpl. left. unfold OwnRead, own_block. simpl. apply elem_of_cons. by left.
  - rewrite !obs_const_root by reflexivity. congruence.
  - by apply AOfSort_const.
  - split.
    + intros q o Ho _ n Hn Hb. rewrite t5_binders in Hb. apply obs_const_inv in Ho as [_ ->].
      simpl in Hn. set_solver.
    + intros R HR HN. exfalso. destruct (decide (R = Rb)) as [->|Hne]; [by rewrite lookup_singleton in HN|].
      rewrite lookup_singleton_ne in HR by done. by destruct HR.
  - intros N (t' & Hv & B & N' & U' & Hc). apply (no_t5 (Ac L9) N (MkAlCtx B N' U')); [|by exists t'; split; [|by exists B, N', U']].
    intros (_ & Hobs & _). apply obs_at_spec, obs_const_inv in Hobs as [_ Hobs]. discriminate.
Qed.

(** A pending member at the position After reads is allowed. *)
Theorem ex_after_same_position :
  ∃ t' B, TValid DD [] t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab {[x9]}) t5 t' ∧
    tconcl t' = j5 (Ac L2) (N4 ∪ {[x9]}) B (∅ ∪ {[x9]}) {[lr Lb]} ∧ AEnvEq B (Ac Lb).
Proof.
  set (ΔN := {[x9]} : LocSet).
  assert (HΔ : TDelta (DD := DD) ΔN t5).
  { intros x Hx. apply elem_of_singleton in Hx as ->. split_and!; intros H; nodes H; refute. }
  destruct (transport_core (DD := DD) (FD := []) ΔN t5 Θb (MkTyCtx Γ4 Σ4 C2) (Ac L2) N4 U4 e5 tT (Ac Lb) ∅ {[lr Lb]} (Ac L2)
    valid_t5 cc_t5 eq_refl (AOfSort_const Θb Rb Tree L2 eq_refl)) as (t' & B & Hv & Hcc & Hrel & Hc & [T1 T2] & Hd & Hs).
  - apply (Agree_extend (FD := []) t5); [exact valid_t5|exact cc_t5|done|done].
  - apply TAvoid_extend; [done|]. intros R s HN HS. by rewrite HN in HS.
  - intros x Hx. apply (HΔ x Hx).
  - intros x Hx. apply (HΔ x Hx).
  - intros x Hx n Hn Hb. apply elem_of_singleton in Hx as ->. rewrite t5_binders in Hb. unfold loc_names, pos_names in Hn.
    simpl in Hn. set_solver.
  - intros x Hx. apply (HΔ x Hx).
  - exists t', B. split_and!; [done|done|done|done|].
    (* the output: [W] is [Desc(R, ε)], all of [R]; the original output there *)
    apply (AEnvEq_of_obs DD Θb); [done|by apply AOfSort_const| |].
    + intros R. rewrite <-!elem_of_dom, Hd. by rewrite !dom_singleton_L.
    + intros q. apply (dec_by_cases _ (W DD t5 q)); intros Hw; [by rewrite (T1 q Hw)|].
      rewrite (T2 q Hw). apply (not_W_silent (FD := []) t5 (Ac L2) (Ac Lb) q valid_t5 cc_t5 Hw); done.
Qed.

Ltac notin_names := let Hb := fresh in intros Hb; simpl in Hb;
  repeat (apply elem_of_cons in Hb as [Hb|Hb]; [discriminate Hb|]); by apply not_elem_of_nil in Hb.

Lemma HF5c : FamEq F5c (fam_const DD P L5).
Proof. by intros π. Qed.

(** ** A local region: [tlr], at [Θ_g = {R_b ↦ Tree, R2 ↦ P}] and the
    empty input *)

Definition A1lr : AEnv := <[Rb := Started (fam_const DD Tree Lb)]> {[R2 := Started (fam_const DD P Lw)]}.

Lemma AOfSort_A1lr : AOfSort DD Θg A1lr.
Proof.
  intros R f Hf. unfold A1lr in Hf. apply lookup_insert_Some in Hf as [[<- Hf]|[_ Hf]].
  - injection Hf as <-. by apply (AOfSort_const Θg Rb Tree Lb eq_refl Rb), lookup_singleton.
  - apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
    by apply (AOfSort_const Θg R2 P Lw eq_refl R2), lookup_singleton.
Qed.

Lemma cc_tlr : ClauseComplete (tlr F5c).
Proof. cc. Qed.

Lemma elr_binders : expr_binders elr = [NRegion R5; NAtom L5; NVar vq].
Proof. done. Qed.

(** The empty input, partial everywhere; a replacement keying [R_b] and
    [R2] with total families; [Δ_N = {L_b^{R_b}}]. *)
Theorem ex_lr_partial_total :
  ∃ t' B, TValid DD [] t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab {[lr Lb]}) (tlr F5c) t' ∧
    tconcl t' = JExp (MkEJ Θg (MkTyCtx Γd Σd ∅) (MkAlCtx A1lr (∅ ∪ {[lr Lb]}) ∅) elr tw (MkAlCtx B (∅ ∪ {[lr Lb]}) ∅)) ∧
    obs_at DD Θg ∅ pR = None ∧
    obs_at DD Θg B pR = Some (OLoc (lr Lb)) ∧ obs_at DD Θg B (MkPos R2 []) = Some (OLoc lw) ∧
    obs_at DD Θg B (MkPos R5 []) = None ∧ dom B = {[Rb; R2]}.
Proof.
  assert (Hv := valid_tlr F5c HF5c).
  assert (Hin : jin (tconcl (tlr F5c)) = Some (∅ : AEnv)) by reflexivity.
  destruct (transport_core (DD := DD) (FD := []) {[lr Lb]} (tlr F5c) Θg (MkTyCtx Γd Σd ∅) ∅ ∅ ∅ elr tw ∅ ∅ ∅ A1lr
    Hv cc_tlr eq_refl AOfSort_A1lr) as (t' & B & Hv' & Hcc & Hrel & Hc & [T1 T2] & Hd & Hs).
  - apply (Agree_extend (FD := []) (tlr F5c)); [done|apply cc_tlr|exact Hin|]. intros R s Hs. by rewrite lookup_empty in Hs.
  - apply TAvoid_extend; [intros R s Hs; by rewrite lookup_empty in Hs|]. intros R s _ HS. rewrite elr_binders.
    unfold A1lr in HS. apply lookup_insert_Some in HS as [[<- <-]|[_ HS]]; [|apply lookup_singleton_Some in HS as [<- <-]];
      (split; [notin_names|intros f π L [= <-] Hf; unfold fam_const in Hf; case_decide; [|done]; injection Hf as <-; notin_names]).
  - intros x Hx. apply (restrictions_off_domain {[lr Lb]} (tlr F5c) ∅ Hv cc_tlr Hin); [|done].
    intros y ->%elem_of_singleton. split; [by eexists|done].
  - intros x Hx. apply (restrictions_off_domain {[lr Lb]} (tlr F5c) ∅ Hv cc_tlr Hin); [|done].
    intros y ->%elem_of_singleton. split; [by eexists|done].
  - intros x ->%elem_of_singleton n Hn. rewrite elr_binders. simpl in Hn. revert Hn. set_solver.
  - intros x Hx. apply (restrictions_off_domain {[lr Lb]} (tlr F5c) ∅ Hv cc_tlr Hin); [|done].
    intros y ->%elem_of_singleton. split; [by eexists|done].
  - (* nothing is written outside the input's (empty) domain *)
    assert (HW : ∀ q, ¬ W DD (tlr F5c) q).
    { intros q Hw. destruct (W_dom (DD := DD) (FD := []) (tlr F5c) ∅ q Hv cc_tlr Hin Hw) as [s Hs']. by rewrite lookup_empty in Hs'. }
    exists t', B. split_and!; [done|done|done|done|done| | | |].
    + rewrite (T2 _ (HW _)). unfold A1lr. rewrite (obs_at_started DD Θg _ Rb [] Tree _ eq_refl ltac:(constructor) (lookup_insert _ _ _)).
      unfold fam_const. by rewrite decide_True by constructor.
    + rewrite (T2 _ (HW _)). unfold A1lr.
      assert (HR2 : <[Rb := Started (fam_const DD Tree Lb)]> {[R2 := Started (fam_const DD P Lw)]} !! R2 =
        Some (Started (fam_const DD P Lw))) by (rewrite lookup_insert_ne; [apply lookup_singleton|by_decide]).
      rewrite (obs_at_started DD Θg _ R2 [] P _ eq_refl ltac:(constructor) HR2).
      unfold fam_const. by rewrite decide_True by constructor.
    + by rewrite obs_theta_none.
    + rewrite Hd. unfold A1lr. by rewrite dom_insert_L, dom_singleton_L.
Qed.

(** A region [A₁] keys and [A] does not, bound by the [letregion]: it
    shows at no position, so entry avoidance and agreement hold; no
    transported derivation exists. *)
Theorem ex_lr_key_collision :
  let A1 : AEnv := {[R5 := Unstarted]} in
  AOfSort DD Θg A1 ∧ (∀ q, obs_at DD Θg A1 q = None) ∧ Agree DD Θg (MustAgree DD (tlr F5c)) ∅ A1 ∧
  is_Some (A1 !! R5) ∧ (∅ : AEnv) !! R5 = None ∧ NRegion R5 ∈ expr_binders elr ∧
  ¬ ∃ t', TValid DD [] t' ∧ ∃ B N' U', tconcl t' = JExp (MkEJ Θg (MkTyCtx Γd Σd ∅) (MkAlCtx A1 ∅ ∅) elr tw (MkAlCtx B N' U')).
Proof.
  intros A1. split_and!.
  - intros R f Hf. apply lookup_singleton_Some in Hf as [_ Hf]. discriminate.
  - intros q. destruct (obs_at DD Θg A1 q) as [o|] eqn:Ho; [|done]. exfalso. unfold obs_at in Ho.
    assert (HΘ5 : Θg !! R5 = None) by reflexivity.
    apply observe_spec in Ho as (τR & HΘ & _ & [[HA _]|(f & L & HA & _)]); apply lookup_singleton_Some in HA as [HR _];
      rewrite <-HR in HΘ; congruence.
  - apply (Agree_extend (FD := []) (tlr F5c)); [apply (valid_tlr F5c HF5c)|apply cc_tlr|reflexivity|].
    intros R s Hs. by rewrite lookup_empty in Hs.
  - unfold A1. rewrite lookup_singleton. by eexists.
  - done.
  - rewrite elr_binders. apply elem_of_cons. by left.
  - intros ([lab ks] & Hv & B & N' & U' & Hc). unfold tconcl in Hc. simpl in Hc.
    destruct (letregion_rule [] lab ks _ Hv Hc ltac:(by do 3 eexists)) as (A2 & U2 & Hr).
    destruct Hr as (_ & (_ & _ & _ & HA & _) & _). apply HA. exists R5, Unstarted. split; [apply lookup_singleton|by left].
Qed.

(** ** A partial original family: [Leaf L^R] ([bleaf_in]) at [Θ_f] *)

Definition fpart : Family := λ π, if decide (π = []) then Some Lb else None.

Lemma fpart_support π L' : fpart π = Some L' → PathOf DD Tree π.
Proof. unfold fpart. case_decide as H; [intros _; subst; constructor|done]. Qed.

Lemma obs_Ac Θ R τ L π : Θ !! R = Some τ → PathOf DD τ π →
  obs_at DD Θ {[R := Started (fam_const DD τ L)]} (MkPos R π) = Some (OLoc (MkLoc L (MkPos R π))).
Proof.
  intros HΘ Hp. rewrite (obs_at_started DD Θ _ R π τ _ HΘ Hp (lookup_singleton _ _)).
  unfold fam_const. by rewrite decide_True.
Qed.

(** The original family observes [L] at [R.ε] only; the replacement is the
    constant family. The output is the original output, including at
    [R.(Node,1)], where the original input observed nothing. *)
Theorem ex_leaf_partial_total :
  obs_at DD Θf {[Rb := Started fpart]} pRN = None ∧ obs_at DD Θf (Ac Lb) pRN = Some (OLoc lf) ∧
  ∃ t' B, TValid DD FDf t' ∧ ClauseComplete t' ∧
    tconcl t' = JExp (MkEJ Θf (Gs Γc Σc) (MkAlCtx (Ac Lb) (N0 ∪ ∅) ∅) (EData Leaf (lr Lb) []) tT
      (MkAlCtx B (∅ ∪ ∅) (∅ ∪ {[lr Lb]}))) ∧
    W DD (bleaf_in fpart Γc Σc) pRN ∧ AEnvEq B (Ac Lb).
Proof.
  assert (Hv := valid_bleaf_in fpart Γc Σc eq_refl fpart_support).
  assert (Hcc : ClauseComplete (bleaf_in fpart Γc Σc)) by cc.
  assert (HpR : obs_at DD Θf {[Rb := Started fpart]} pR = Some (OLoc (lr Lb))).
  { rewrite (obs_at_started DD Θf _ Rb [] Tree _ eq_refl ltac:(constructor) (lookup_singleton _ _)). done. }
  assert (HW : ∀ q, W DD (bleaf_in fpart Γc Σc) q ↔ desc_set DD Θf pR q = true).
  { intros q. unfold bleaf_in, leaf. rewrite W_leaf by (unfold leaf_rule; simpl; tauto). split.
    - by apply (OwnWrite_two_l DD _ pR).
    - by apply (OwnWrite_two_r DD _ pR). }
  split_and!.
  - rewrite (obs_at_started DD Θf _ Rb [κN1] Tree _ eq_refl PathOf_Tree_N1 (lookup_singleton _ _)). done.
  - by apply obs_Ac; [|apply PathOf_Tree_N1].
  - destruct (transport_core (DD := DD) (FD := FDf) ∅ (bleaf_in fpart Γc Σc) Θf (Gs Γc Σc) {[Rb := Started fpart]} N0 ∅
      (EData Leaf (lr Lb) []) tT (Ac Lb) ∅ (∅ ∪ {[lr Lb]}) (Ac Lb) Hv Hcc eq_refl (AOfSort_const Θf Rb Tree Lb eq_refl))
      as (t' & B & Hv' & Hcc' & Hrel & Hc & [T1 T2] & Hd & Hs); [| |intros ?x ?Hx; by apply not_elem_of_empty in Hx|intros ?x ?Hx; by apply not_elem_of_empty in Hx|intros ?x ?Hx; by apply not_elem_of_empty in Hx|intros ?x ?Hx; by apply not_elem_of_empty in Hx|].
    + intros q Hq. simpl in Hq. unfold OwnRead, own_block in Hq. simpl in Hq.
      apply elem_of_cons in Hq as [Hq|Hq]; [injection Hq as ->|by apply elem_of_list_singleton in Hq].
      rewrite HpR. split; [apply obs_Ac; [done|constructor]|by eexists].
    + split; [intros q o _ _ n _ Hb; by apply not_elem_of_nil in Hb|intros R _ _ Hb; by apply not_elem_of_nil in Hb].
    + exists t', B. split_and!; [done|done|done|by apply HW, desc_pRN|].
      apply (AEnvEq_of_obs DD Θf); [done|by apply AOfSort_const| |].
      * intros R. by rewrite <-!elem_of_dom, Hd.
      * intros q. apply (dec_by_cases _ (W DD (bleaf_in fpart Γc Σc) q)); intros Hw; [by rewrite (T1 q Hw)|by rewrite (T2 q Hw)].
Qed.

Notation ρ5 := (MkPos R5 []).

(** ** T-LetLoc-Start's written entry: [tst], at [Θ_d' = Θ_g[R5 ↦ P]] *)

Definition A1st : AEnv := <[R2 := Started (fam_const DD P Lw)]> {[R5 := Unstarted]}.

Lemma cc_tst : ClauseComplete (tst F5c).
Proof. cc. Qed.

Lemma AOfSort_A1st : AOfSort DD Θd' A1st.
Proof.
  intros R f Hf. unfold A1st in Hf. apply lookup_insert_Some in Hf as [[<- Hf]|[_ Hf]].
  - injection Hf as <-. by apply (AOfSort_const Θd' R2 P Lw eq_refl R2), lookup_singleton.
  - apply lookup_singleton_Some in Hf as [_ Hf]. discriminate.
Qed.

Lemma A1st_ext R s : ({[R5 := Unstarted]} : AEnv) !! R = Some s → A1st !! R = Some s.
Proof.
  intros Hs. apply lookup_singleton_Some in Hs as [<- <-]. unfold A1st. rewrite lookup_insert_ne; [apply lookup_singleton|by_decide].
Qed.

Lemma A1st_new (bs : list Name) R s : (NRegion R2 ∉ bs) → (NAtom Lw ∉ bs) →
  ({[R5 := Unstarted]} : AEnv) !! R = None → A1st !! R = Some s →
  NRegion R ∉ bs ∧ ∀ f π L, s = Started f → f π = Some L → NAtom L ∉ bs.
Proof.
  intros H1 H2 HN HS. unfold A1st in HS. apply lookup_insert_Some in HS as [[<- <-]|[_ HS]].
  - split; [done|]. intros f π L [= <-] Hf. unfold fam_const in Hf. case_decide; [|done]. by injection Hf as <-.
  - by rewrite HS in HN.
Qed.

(** At [R5.ε], written by the start, the output observes the original
    output's [L5], not the replacement input's [φ]; at [R2.ε], unwritten,
    the replacement's [L_w]; at [R_b.ε], unwritten and undefined in the
    replacement, nothing. *)
Theorem ex_start_written :
  obs_at DD Θd' A1st ρ5 = Some OPhi ∧
  ∃ t' B, TValid DD [] t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab ∅) (tst F5c) t' ∧
    tconcl t' = JExp (MkEJ Θd' (MkTyCtx Γd Σd ∅) (MkAlCtx A1st (∅ ∪ ∅) ∅) estart tw (MkAlCtx B (∅ ∪ ∅) U5)) ∧
    W DD (tst F5c) ρ5 ∧ obs_at DD Θd' B ρ5 = Some (OLoc l5) ∧
    obs_at DD Θd' B (MkPos R2 []) = Some (OLoc lw) ∧ obs_at DD Θd' B pR = None.
Proof.
  assert (Hv := valid_tst F5c HF5c).
  assert (Hin : jin (tconcl (tst F5c)) = Some ({[R5 := Unstarted]} : AEnv)) by reflexivity.
  assert (Hρ5 : W DD (tst F5c) ρ5).
  { apply W_prefix; [unfold prefix_rule; simpl; tauto| |].
    - apply (traces_nonempty (FD := []) (tlet5 F5c)); [apply (valid_tlet5 F5c HF5c)|cc|done].
    - left. apply (OwnWrite_two_r DD _ ρ5 (region_set DD Θd' R5)); [done|].
      unfold region_set. apply bool_decide_eq_true. split; [done|]. exists P. split; [done|constructor]. }
  assert (HnW : ∀ R π, R ≠ R5 → ¬ W DD (tst F5c) (MkPos R π)).
  { intros R π HR Hw. destruct (W_dom (DD := DD) (FD := []) (tst F5c) _ _ Hv cc_tst Hin Hw) as [s Hs].
    apply lookup_singleton_Some in Hs as [HR5 _]. simpl in HR5. by subst. }
  split.
  - unfold A1st. rewrite (obs_at_unstarted DD Θd' _ R5 [] P eq_refl ltac:(constructor)); [done|].
    rewrite lookup_insert_ne; [apply lookup_singleton|by_decide].
  - destruct (transport_core (DD := DD) (FD := []) ∅ (tst F5c) Θd' (MkTyCtx Γd Σd ∅) {[R5 := Unstarted]} ∅ ∅ estart tw
      {[R5 := Started F5c]} ∅ U5 A1st Hv cc_tst eq_refl AOfSort_A1st) as (t' & B & Hv' & Hcc' & Hrel & Hc & [T1 T2] & Hd & Hs);
      [| |intros ?x ?Hx; by apply not_elem_of_empty in Hx|intros ?x ?Hx; by apply not_elem_of_empty in Hx|intros ?x ?Hx; by apply not_elem_of_empty in Hx|intros ?x ?Hx; by apply not_elem_of_empty in Hx|].
    + apply (Agree_extend (FD := []) (tst F5c)); [done|apply cc_tst|exact Hin|apply A1st_ext].
    + apply TAvoid_extend; [apply A1st_ext|]. intros R s HN HS. apply (A1st_new _ R s); [notin_names|notin_names|done|done].
    + exists t', B. split_and!; [done|done|done|done|done| | |].
      * rewrite (T1 _ Hρ5). apply obs_Ac; [done|constructor].
      * rewrite (T2 _ (HnW R2 [] ltac:(by_decide))). unfold A1st.
        rewrite (obs_at_started DD Θd' _ R2 [] P _ eq_refl ltac:(constructor) (lookup_insert _ _ _)).
        unfold fam_const. by rewrite decide_True by constructor.
      * rewrite (T2 _ (HnW Rb [] ltac:(by_decide))). destruct (obs_at DD Θd' A1st pR) as [o|] eqn:E; [|done]. exfalso.
        unfold obs_at in E. apply observe_spec in E as (τR & _ & _ & [[HA _]|(f & L & HA & _)]); unfold A1st in HA;
          rewrite lookup_insert_ne, lookup_singleton_ne in HA by by_decide; discriminate.
Qed.

(** ** T-Let's intermediate state: [tlet5], at [Θ_d'] *)

Definition A1let : AEnv := <[R2 := Started (fam_const DD P Lw)]> {[R5 := Started F5c]}.

Lemma AOfSort_A1let : AOfSort DD Θd' A1let.
Proof.
  intros R f Hf. unfold A1let in Hf. apply lookup_insert_Some in Hf as [[<- Hf]|[_ Hf]].
  - injection Hf as <-. by apply (AOfSort_const Θd' R2 P Lw eq_refl R2), lookup_singleton.
  - apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
    by apply (AOfSort_const Θd' R5 P L5 eq_refl R5), lookup_singleton.
Qed.

Lemma cc_tlet5 : ClauseComplete (tlet5 F5c).
Proof. cc. Qed.

(** The transported T-Let node's intermediate state observes [L_w] at
    [R2.ε]; the original's, [A5], observes nothing there. *)
Theorem ex_let_intermediate :
  lrule (rlabel (tlet5 F5c)) = RLet (MkAlCtx {[R5 := Started F5c]} ∅ U5) ∧
  obs_at DD Θd' {[R5 := Started F5c]} (MkPos R2 []) = None ∧
  ∃ t' mid', TValid DD [] t' ∧ rtree_rel (TrLab ∅) (tlet5 F5c) t' ∧ jin (tconcl t') = Some A1let ∧
    lrule (rlabel t') = RLet mid' ∧ obs_at DD Θd' (ac_A mid') (MkPos R2 []) = Some (OLoc lw).
Proof.
  assert (Hv := valid_tlet5 F5c HF5c).
  assert (Hin : jin (tconcl (tlet5 F5c)) = Some ({[R5 := Started F5c]} : AEnv)) by reflexivity.
  assert (Hext : ∀ R s, ({[R5 := Started F5c]} : AEnv) !! R = Some s → A1let !! R = Some s).
  { intros R s Hs. apply lookup_singleton_Some in Hs as [<- <-]. unfold A1let.
    rewrite lookup_insert_ne; [apply lookup_singleton|by_decide]. }
  split_and!; [done| |].
  { destruct (obs_at DD Θd' {[R5 := Started F5c]} (MkPos R2 [])) as [o|] eqn:E; [|done]. exfalso.
    unfold obs_at in E. apply observe_spec in E as (τR & _ & _ & [[HA _]|(f & L & HA & _)]);
      rewrite lookup_singleton_ne in HA by by_decide; discriminate. }
  destruct (transport_core (DD := DD) (FD := []) ∅ (tlet5 F5c) Θd' (MkTyCtx Γd Σd C5) {[R5 := Started F5c]} {[l5]} ∅
    elet tw {[R5 := Started F5c]} ∅ U5 A1let Hv cc_tlet5 eq_refl AOfSort_A1let)
    as (t' & B & Hv' & Hcc' & Hrel & Hc & [T1 T2] & Hd & Hs);
    [| |intros ?x ?Hx; by apply not_elem_of_empty in Hx..|].
  - apply (Agree_extend (FD := []) (tlet5 F5c)); [done|apply cc_tlet5|exact Hin|exact Hext].
  - apply TAvoid_extend; [exact Hext|]. intros R s HN HS. unfold A1let in HS.
    apply lookup_insert_Some in HS as [[<- <-]|[_ HS]]; [|by rewrite HS in HN].
    split; [notin_names|intros f π L [= <-] Hf; unfold fam_const in Hf; case_decide; [|done]; injection Hf as <-; notin_names].
  - (* [R2.ε] is unwritten: [W] stands in the input's domain *)
    assert (HnW : ¬ W DD (tlet5 F5c) (MkPos R2 [])).
    { intros Hw. destruct (W_dom (DD := DD) (FD := []) (tlet5 F5c) _ _ Hv cc_tlet5 Hin Hw) as [s Hs'].
      simpl in Hs'. rewrite lookup_singleton_ne in Hs' by (intros [=]). discriminate. }
    pose proof Hrel as Hrel0. destruct t' as [[r' J'] ks']. apply rtree_rel_node in Hrel as [[Hr _] Hks].
    simpl in Hr. destruct Hr as (mid' & -> & _).
    unfold tconcl in Hc. simpl in Hc. subst J'.
    exists (RNode (MkTLabel (RLet mid') (JExp (MkEJ Θd' (MkTyCtx Γd Σd C5) (MkAlCtx A1let ({[l5]} ∪ ∅) ∅) elet tw
      (MkAlCtx B (∅ ∪ ∅) U5)))) ks'), mid'.
    split_and!; [done|done|done|done|].
    pose proof Hv' as Hv''. apply adequacy_Let in Hv'' as (k0 & k1 & -> & _ & Hvk1 & _ & H1).
    apply ExpPrem_inv in H1 as (G1 & Ac & Nc & Uc & Oc & Hc1 & _ & HAc & _ & _ & HO).
    (* the second premise is a variable leaf: its output is its input *)
    inversion Hks as [|? ? ? ? _ Hks1]. inversion Hks1 as [|? ? ? ? Hrel1 _].
    destruct k1 as [lab1 ks1]. apply rtree_rel_node in Hrel1 as [[Hr1 _] _]. simpl in Hr1.
    assert (HOA : AEnvEq (ac_A Oc) Ac).
    { unfold tconcl in Hc1. simpl in Hc1.
      apply (io_leaf (FD := []) lab1 ks1 Ac (ac_A Oc) Hvk1); [left; by rewrite Hr1|by rewrite Hc1|by rewrite Hc1]. }
    destruct HO as (HBO & _). simpl in HBO.
    rewrite (obs_proper _ _ _ _ HAc), <-(obs_proper _ _ _ _ HOA), <-(obs_proper _ _ _ _ HBO), (T2 _ HnW).
    unfold A1let. rewrite (obs_at_started DD Θd' _ R2 [] P _ eq_refl ltac:(constructor) (lookup_insert _ _ _)).
    unfold fam_const. by rewrite decide_True by constructor.
Qed.

(** ** Clauses with different write sets: [tasym], at [Θ_f] *)

Definition A1cs : AEnv := <[Rf := Started (fam_const DD Tree L9)]> (Ac Lb).

Lemma A1cs_ext R s : (Ac Lb) !! R = Some s → A1cs !! R = Some s.
Proof.
  intros Hs. apply lookup_singleton_Some in Hs as [<- <-]. unfold A1cs.
  rewrite lookup_insert_ne; [apply lookup_singleton|by_decide].
Qed.

Lemma AOfSort_A1cs : AOfSort DD Θf A1cs.
Proof.
  intros R f Hf. unfold A1cs in Hf. apply lookup_insert_Some in Hf as [[<- Hf]|[_ Hf]].
  - injection Hf as <-. by apply (AOfSort_const Θf Rf Tree L9 eq_refl Rf), lookup_singleton.
  - by apply (AOfSort_const Θf Rb Tree Lb eq_refl R).
Qed.

(** One output for both clauses: the original's at [R.ε] and
    [R.(Node,1)] (written on one trace, not on the other), the
    replacement's at [R_f.ε]. *)
Theorem ex_case_asym :
  W DD tasym pR ∧ ¬ W_all DD tasym pR ∧
  ∃ t' B, TValid DD FDf t' ∧ ClauseComplete t' ∧ rtree_rel (TrLab ∅) tasym t' ∧
    jin (tconcl t') = Some A1cs ∧ jout (tconcl t') = Some B ∧
    obs_at DD Θf B pR = Some (OLoc (lr Lb)) ∧ obs_at DD Θf B pRN = Some (OLoc lf) ∧
    obs_at DD Θf B (MkPos Rf []) = Some (OLoc (MkLoc L9 (MkPos Rf []))).
Proof.
  destruct ex_asym_W as (Hv & Hcc & HW & HnW & _).
  assert (Hin : jin (tconcl tasym) = Some (Ac Lb)) by reflexivity.
  split_and!; [done|done|].
  destruct (transport_core (DD := DD) (FD := FDf) ∅ tasym Θf Gk (Ac Lb) N0 ∅
    (ECase (VVar vy) [PClause Leaf [] (EData Leaf (lr Lb) []); PClause Node bsN main_f]) tT (Ac Lb) ∅ (∅ ∪ {[lr Lb]}) A1cs
    Hv Hcc eq_refl AOfSort_A1cs) as (t' & B & Hv' & Hcc' & Hrel & Hc & [T1 T2] & Hd & Hs);
    [| |intros ?x ?Hx; by apply not_elem_of_empty in Hx..|].
  - apply (Agree_extend (FD := FDf) tasym); [done|done|exact Hin|exact A1cs_ext].
  - apply TAvoid_extend; [exact A1cs_ext|]. intros R s HN HS. unfold A1cs in HS.
    apply lookup_insert_Some in HS as [[<- <-]|[_ HS]]; [|by rewrite HS in HN].
    split; [notin_names|intros f π L [= <-] Hf; unfold fam_const in Hf; case_decide; [|done]; injection Hf as <-; notin_names].
  - (* both sides equal the constant family at [R], written or not *)
    assert (HRb : ∀ π, PathOf DD Tree π → obs_at DD Θf B (MkPos Rb π) = Some (OLoc (MkLoc Lb (MkPos Rb π)))).
    { intros π Hp. apply (dec_by_cases _ (W DD tasym (MkPos Rb π))); intros Hw.
      - rewrite (T1 _ Hw). by apply obs_Ac.
      - rewrite (T2 _ Hw). unfold A1cs. rewrite obs_insert_ne by by_decide. by apply obs_Ac. }
    assert (HnWf : ¬ W DD tasym (MkPos Rf [])).
    { intros Hw. destruct (W_dom (DD := DD) (FD := FDf) tasym _ _ Hv Hcc Hin Hw) as [s Hs']. simpl in Hs'.
      rewrite lookup_singleton_ne in Hs' by (intros [=]). discriminate. }
    exists t', B. rewrite Hc. split_and!; [done|done|done|done|done|by apply HRb; constructor|by apply HRb, PathOf_Tree_N1|].
    rewrite (T2 _ HnWf). unfold A1cs. rewrite (obs_at_started DD Θf _ Rf [] Tree _ eq_refl ltac:(constructor) (lookup_insert _ _ _)).
    unfold fam_const. by rewrite decide_True by constructor.
Qed.

(** Predicate only: [R.(Node,1)] is in [MustAgree] by [Asym] (one clause
    writes it, the other does not), though no rule of the tree reads it. *)
Theorem ex_case_asym_mustagree :
  MustAgree DD tasym pRN ∧ ∀ lab, lab ∈ labels tasym → ¬ OwnRead DD lab pRN.
Proof.
  split.
  - simpl. right. split.
    + exists 1, (cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) [])). split_and!; [lia|done|].
      unfold cleaf. rewrite W_pattern by done. unfold bleaf, bleaf_in, leaf. rewrite W_leaf by (unfold leaf_rule; simpl; tauto).
      apply (OwnWrite_two_r DD _ pR (desc_set DD Θf pR)); [done|apply desc_pRN].
    + intros Hall. specialize (Hall 2 (cnode (bcall (bind_vars Γc bsN) (bind_locs Σc bsN)) main_f) ltac:(lia) eq_refl).
      unfold cnode in Hall. rewrite W_pattern in Hall by done. unfold bcall, leaf in Hall.
      rewrite W_leaf in Hall by (unfold leaf_rule; simpl; tauto). destruct Hall as (w & Hw & _).
      apply elem_of_list_singleton in Hw. discriminate.
  - intros lab Hl. simpl in Hl.
    repeat (apply elem_of_cons in Hl as [->|Hl];
      [unfold OwnRead, own_block; simpl; intros Ho;
       repeat (apply elem_of_cons in Ho as [Ho|Ho]; [discriminate Ho|]); by apply not_elem_of_nil in Ho|]).
    by apply not_elem_of_nil in Hl.
Qed.

(** ** Predicate only: observations do not identify environments *)

Lemma obs_none_off Θ (X : AEnv) R q : Θ !! R = None → (∀ R', R' ≠ R → X !! R' = None) → obs_at DD Θ X q = None.
Proof.
  intros HΘ HX. destruct (obs_at DD Θ X q) as [o|] eqn:E; [|done]. exfalso. unfold obs_at in E.
  apply observe_spec in E as (τR & HΘq & _ & [[HA _]|(f & L & HA & _)]);
    (destruct (decide (pos_region q = R)) as [HqR|HqR]; [rewrite HqR in HΘq; congruence|by rewrite HX in HA]).
Qed.

Notation Aa := ({[Rf := Started (λ _, None)]} : AEnv).
Notation Ab := ({[Rf := Unstarted]} : AEnv).

Theorem ex_obs_not_env :
  (* same observations, same keys, not pointwise equal: [Aa] is not of its sort *)
  (∀ q, obs_at DD Θb Aa q = obs_at DD Θb Ab q) ∧ (∀ R, is_Some (Aa !! R) ↔ is_Some (Ab !! R)) ∧
  ¬ AEnvEq Aa Ab ∧ ¬ AOfSort DD Θb Aa ∧ AOfSort DD Θb Ab ∧
  (* same observations, both of their sort, not equal: the keys differ *)
  (∀ q, obs_at DD Θb ∅ q = obs_at DD Θb Ab q) ∧ AOfSort DD Θb ∅ ∧ ¬ AEnvEq ∅ Ab.
Proof.
  assert (HΘ : Θb !! Rf = None) by reflexivity.
  assert (HAa : ∀ R', R' ≠ Rf → Aa !! R' = None) by (intros R' HR; by rewrite lookup_singleton_ne).
  assert (HAb : ∀ R', R' ≠ Rf → Ab !! R' = None) by (intros R' HR; by rewrite lookup_singleton_ne).
  split_and!.
  - intros q. by rewrite (obs_none_off Θb Aa Rf q HΘ HAa), (obs_none_off Θb Ab Rf q HΘ HAb).
  - intros R. destruct (decide (R = Rf)) as [->|HR]; [rewrite !lookup_singleton; split; by eexists|].
    rewrite (HAa R HR), (HAb R HR). done.
  - intros H. specialize (H Rf). rewrite !lookup_singleton in H. done.
  - intros H. destruct (H Rf (λ _, None) (lookup_singleton _ _)) as (τR & Hτ & _). congruence.
  - intros R f Hf. apply lookup_singleton_Some in Hf as [_ Hf]. discriminate.
  - intros q. rewrite (obs_none_off Θb ∅ Rf q HΘ ltac:(intros; apply lookup_empty)). by rewrite (obs_none_off Θb Ab Rf q HΘ HAb).
  - intros R f Hf. by rewrite lookup_empty in Hf.
  - intros H. specialize (H Rf). rewrite lookup_empty, lookup_singleton in H. done.
Qed.

(** The source's statement, [lem_transport], with all five restrictions,
    at [t5] and [Δ_N = {L9^{R.ε}}]. *)
Theorem ex_after_source :
  ∃ t' B, TValid DD [] t' ∧ ClauseComplete t' ∧ tconcl t' = j5 (Ac L2) (N4 ∪ {[x9]}) B (∅ ∪ {[x9]}) {[lr Lb]} ∧
    (∀ R, is_Some (B !! R) ↔ is_Some ((Ac L2) !! R) ∨ (is_Some ((Ac Lb) !! R) ∧ (Ac L2) !! R = None)).
Proof.
  assert (HΔ : TDelta (DD := DD) {[x9]} t5).
  { intros x Hx. apply elem_of_singleton in Hx as ->. split_and!; intros H; nodes H; refute. }
  destruct (lem_transport (DD := DD) (FD := []) {[x9]} t5 Θb (MkTyCtx Γ4 Σ4 C2) (Ac L2) N4 U4 e5 tT (Ac Lb) ∅ {[lr Lb]} (Ac L2)
    DD_wf valid_t5 cc_t5 eq_refl (AOfSort_const Θb Rb Tree L2 eq_refl))
    as (t' & B & Hv & Hcc & Hc & _ & _ & Hk).
  - intros q Hq. destruct (Agree_extend (FD := []) t5 (Ac L2) (Ac L2) valid_t5 cc_t5 eq_refl ltac:(done) q Hq) as [_ [o Ho]].
    by exists o.
  - intros q o H1 H2. by exfalso.
  - intros R HR HN. exfalso. rewrite HN in HR. by destruct HR.
  - intros x Hx. apply (HΔ x Hx).
  - intros x ->%elem_of_singleton H. apply AtNode_labels in H as (lab & Hlab & H); simpl in Hlab;
      repeat (apply elem_of_cons in Hlab as [->|Hlab]; [unfold NodeReq in H; simpl in H; refute|]);
      by apply not_elem_of_nil in Hlab.
  - intros x Hx. apply (HΔ x Hx).
  - intros x ->%elem_of_singleton n Hn Hb. rewrite t5_binders in Hb. unfold loc_names, pos_names in Hn. simpl in Hn. set_solver.
  - intros x Hx. apply (HΔ x Hx).
  - by exists t', B.
Qed.
