(** * The three value sites of the continuation's T-App value restriction

    lem:preservation-le's value restriction refuses an added entry naming,
    as its predecessor, a location at a non-root position of the output
    family of a T-App in the let's continuation
    (lem-preservation-le.proof.tex, "Its value restriction …", cases
    Advance-Field, Advance-Tags and After). This file proves the three site
    arguments, at an actual valid, clause-complete derivation [t] of an
    expression judgment [Θ; G; Ω ⊢ e : τ ⊣ Ω'] whose subject satisfies scope
    discipline ([ScopeDisc e]), for a contracted [letloc] node at the
    actual address [pR] (any node [Θ], [G], [Ω]) whose argument is on an
    atom [L'] that no [letloc] of [t] binds ([FreeAtom t L']). Each
    concludes with an actual T-DataConstructor node [p0] whose destination
    is pending at the root input; [le_close] ([Results.LEValueAscent])
    turns that into the contradiction. Lean: [le_site_field],
    [le_site_tags], [le_site_after] ([Results/LEValueSite.lean]).

    Hypotheses, separately per site (nothing is strengthened uniformly):
    - [le_site_field]: only the redex label ([LAdvField (MkLoc L' ρ) …])
      and [FreeAtom t L'] (and the section's root data). No store, no
      order, no root output. Conclusion: the constructor [p0] is in the
      redex's continuation subtree ([(pR ++ [0]) `prefix_of` p0]), which
      the caller turns into comparability with the call.
    - [le_site_tags]: also the root output's [U] at [ε] (D_root discharged
      outright), [pos_path ρ ≠ []], the call's input [MkBnd pK SIn] a
      boundary, and every boundary of the redex subtree flowing to it.
      Conclusion: comparability of [p0]'s and [pK]'s inputs.
    - [le_site_after]: also the root output's [U] at [ε],
      [pos_path ρ ≠ []] and [Flow (pR, In) (pK, In)]; scope discipline is
      not read. Conclusion: comparability, and either the constructor
      stands at [ρ] itself (the chain site) or at the immediate parent
      [ρ = ρ'.κ] with destination atom [L'] (the factored site).

    The argument, per site.
    - Removal, not consumption, for Field and Tags: the bound location
      [L^ρ] is pending at the continuation's input and not at its output
      (the rule's [l ∉ N'] premise). Along the continuation's
      input-to-output flow it leaves [N] across one edge
      ([Flow_pending_leaves]), at the input of a node [q] of one of
      lem:nursery-exit's four forms ([Gen_N_exit]); [q] lies inside the
      continuation ([flow_inside]), so its [C] holds the recorded entry
      (lem:cenv, [cont_entry]). Forms refused: a constructor's destination
      or a T-App's output (or output-family member) is outside
      [FieldLinks(C)], against an [advanceField] entry (Field); a T-App's
      family member strictly below its output, a constructor's
      properly-below removal, and a T-LetLoc-Advance-Tags' removal put the
      bound atom pending, or as a chain root, at a proper prefix of its
      binder's position ([bound_prefix_absurd], [chainroot_bound_absurd]:
      lem:nursery's position clause with scope discipline's single binder,
      and lem:pinned for a root entry). Field keeps the constructor's
      field-link form: its chain premise names [L'] at index [i]; read back
      through root entries ([fieldchain_dest_free]: lem:cenv at free keys
      with lem:pinned), the destination atom is free and the destination
      is pending at the root input ([dest_root], lem:root-atom-unbound).
      Tags keeps the forms that put [L^ρ] into [U] (the constructor's
      destination, the T-App's output).
    - Consumption, for Tags and After, on a branch chosen before reading
      along it: the branch through the location's entry into [U] (Tags:
      the removal node's output; After: the redex's input, where its
      premise has [L'^ρ ∈ U]) and the call's input
      ([comparable_iff_branch]). The location is off the empty path, so it
      is not in the root output's [U] (D_root discharged outright) and a
      T-LetRegion cannot mask it (masking is at a region root);
      cor:claim-removal-reader-first names the first consumer on that
      branch, a T-DataConstructor, by its actual address. lem:claim-site
      at it: Tags — the factored site would put the bound atom pending one
      key above its binder (refused); at the chain site the consumer's [C]
      entry at [L^ρ] is the binder's own (lem:cenv, a single binder), so
      the self-recursive chain index is [0] and the consumer's tag link is
      the recorded [advanceTags (L'^ρ)]: its field chain ends at [L'],
      read back to a free destination atom. After — the factored site has
      destination [L'^{ρ'}] with [ρ = ρ'.κ] ([L'] free); the chain site
      reads back the [after] chain, the tag link and the field chain
      ([chain_dest_free]).

    Differences from Lean: Lean's [lem_nursery_exit] is applied to the
    continuation's own subtree, giving its removal node by an address
    inside it; here the removal is read on [t] itself between the
    continuation's two boundaries and placed inside by [flow_inside]. Lean
    reads [L ≠ L_0] for Tags' pending premise from freshness; the Rocq
    Tags premise subtracts [L_0]-locations only at proper extensions, so it
    is not needed. Lean states the redex's derivation at the root's [Θ];
    here the redex node's [Θ], [G], [Ω] are arbitrary. The binder
    discipline is [ScopeDisc] of the root subject (Lean: the tree's binder
    list [Nodup] with [Scoped]).

    Differences from the TeX route (shared with Lean): After's TeX case
    After-i (the location still in [U] at the call, refuted by
    lem:call-disjoint) and the [|π_v|]-fold iteration of the factored site
    are not taken. One first consumer on one branch through the redex and
    the call suffices, in either order relative to the call, since
    [le_close] needs only comparability; the factored site returns the
    destination on [L'] one key up, which [le_close]'s [a0 = loc_atom lout]
    alternative and its own ascent absorb. No store invariant,
    preservation, value restriction or post-state invariant is read here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission Results.Admission
  Results.AllocDomain Results.OutputAtoms Flow Results.Flow Results.Nursery Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope Results.RootAtom Results.ClaimDescends Results.NurseryExit
  Results.Inversion Results.AdvanceClaimBelow Results.StraddleBack Results.LEValueAscent.

(** ** Standalone facts *)

(** A chain root is the location itself or the argument of an
    [advanceField] entry. *)
Lemma ChainRoot_adv_source C l r : ChainRoot C l r → r = l ∨ ∃ k K j t0, C !! k = Some (LAdvField r K j t0).
Proof.
  induction 1 as [l Hl|l l' K k t r HC Hp Hr IH]; [by left|right].
  destruct IH as [->|(k' & K' & j' & t' & Hk)]; [by exists l, K, k, t|by exists k', K', j', t'].
Qed.

(** A boundary between a node's input and its output lies in the node's
    subtree. *)
Lemma flow_inside t q b : Flow t (MkBnd q SIn) b → Flow t b (MkBnd q SOut) → q `prefix_of` b_addr b.
Proof.
  intros (_ & _ & H1) H2. destruct (decide (q `prefix_of` b_addr b)) as [?|Hn]; [done|exfalso].
  destruct (rtc_exit t q _ _ H1 ltac:(simpl; reflexivity) Hn) as (b' & _ & Hg & Hr).
  pose proof (Gen_rank t _ _ Hg). pose proof (rtc_rank t _ _ Hr). pose proof (Flow_rank t _ _ H2). lia.
Qed.

Section le_site.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ Ω'))
    (Hsc : ScopeDisc e).

  (** ** Nodes and their sets *)

  Lemma label_sub p lab : label_at t p = Some lab → ∃ ks, subtree_at t p = Some (RNode lab ks) ∧ TValid DD FD (RNode lab ks).
  Proof.
    intros Hl. unfold label_at in Hl. destruct (subtree_at t p) as [[lab' ks]|] eqn:Hs; simpl in Hl; [|done].
    injection Hl as <-. exists ks. split; [done|]. by eapply TValid_subtree.
  Qed.

  Lemma label_rule p lab : label_at t p = Some lab → RuleConcl DD FD lab.
  Proof. intros Hl. destruct (label_sub p lab Hl) as (ks & _ & Hvs). exact (TValid_RuleConcl _ _ Hvs). Qed.

  Lemma BN_label q lab j sd : label_at t q = Some lab → lconcl lab = JExp j →
    BN t (MkBnd q sd) = ac_N (side_ctx sd (ej_in j) (ej_out j)).
  Proof. intros Hl Hj. unfold BN, nodeJ. simpl. rewrite Hl. simpl. by rewrite Hj. Qed.

  Lemma BU_label q lab j sd : label_at t q = Some lab → lconcl lab = JExp j →
    BU t (MkBnd q sd) = ac_U (side_ctx sd (ej_in j) (ej_out j)).
  Proof. intros Hl Hj. unfold BU, nodeJ. simpl. rewrite Hl. simpl. by rewrite Hj. Qed.

  Lemma nodeC_exp q lab j : label_at t q = Some lab → lconcl lab = JExp j → nodeC t q = Some (tc_C (ej_ty j)).
  Proof. intros Hl Hj. rewrite (nodeC_label _ _ _ Hl), Hj. by destruct j as [? [] ? ? ? ?]. Qed.

  (** A node whose subject is no value has boundaries. *)
  Lemma HasBnd_exp q lab j : label_at t q = Some lab → lconcl lab = JExp j → (∀ v, ej_e j ≠ EVal v) → HasBnd t q.
  Proof. intros Hl Hj Hnv. exact (HasBnd_nonval t q lab j Hv Hl Hj Hnv). Qed.

  Lemma letloc_HasBnd a lab l le : label_at t a = Some lab → letloc_entry lab = Some (l, le) → HasBnd t a.
  Proof.
    intros Hl He. unfold letloc_entry in He. destruct (Nursery.is_letloc_rule (lrule lab)); [|done].
    destruct (lconcl lab) as [j| | |] eqn:Hj; try done.
    apply (HasBnd_nonval t a lab j Hv Hl Hj). intros v Hve. by rewrite Hve in He.
  Qed.

  (** A body premise (not a value premise) has boundaries. *)
  Lemma body_HasBnd p lab k : subtree_at t (p ++ [0]) = Some k → label_at t p = Some lab →
    ExpClause (tconcl k) → child_role lab 0 ≠ RoleValuePrem → HasBnd t (p ++ [0]).
  Proof.
    intros Hk Hl HE Hr. split.
    - exists (rlabel k). split; [unfold label_at; by rewrite Hk|done].
    - rewrite role_at_snoc, Hl. simpl. intros [= H]. by apply Hr.
  Qed.

  (** ** A bound atom *)

  Lemma bound_not_free aB labB l le : label_at t aB = Some labB → letloc_entry labB = Some (l, le) → ¬ FreeAtom t (loc_atom l).
  Proof. intros Hl He Hf. exact (Hf aB l le (entry_LetlocAt t aB labB l le Hl He) eq_refl). Qed.

  (** lem:nursery's position clause, along the flow from the root input: a
      location on a bound atom is pending only at its binder's position or
      a descendant (the one binder of the atom, by scope discipline). *)
  Lemma bound_pending_ext aB labB l le w ρ'' :
    label_at t aB = Some labB → letloc_entry labB = Some (l, le) → BndIn t w →
    MkLoc (loc_atom l) ρ'' ∈ BN t w → PosExt (loc_pos l) ρ''.
  Proof.
    intros HlB HeB Hw Hx.
    assert (Hx0 : MkLoc (loc_atom l) ρ'' ∉ BN t (MkBnd [] SIn)).
    { rewrite (BN_at t [] t SIn Θ G Ω τ Ω' (subtree_at_root t) ltac:(by rewrite Hc)). simpl. intros Hn.
      exact (bound_not_free aB labB l le HlB HeB (rootN_free t Θ G Ω e τ Ω' Hv Hcc Hc Hsc _ Hn)). }
    destruct (sandwich t Hv Hcc (root_expclause t Θ G Ω e τ Ω' Hc) w Hw) as [(_ & _ & Hr) _].
    destruct (rtc_pending_enters t _ _ _ Hr Hx0 Hx) as (b1 & b2 & _ & Hg & _ & Hb1 & Hb2).
    destruct (Gen_N_step t b1 b2 _ Hv Hg Hb1 Hb2)
      as (p & l' & le' & Θp & Gp & Ωp & τp & Ωp' & -> & -> & Hl' & _ & Hat & _ & Hd).
    simpl in Hat. destruct (LetlocAt_entry t p l' le' Hl') as (lab' & Hlab' & He').
    assert (p = aB) as ->.
    { exact (letloc_unique p t (SExp e) aB lab' labB l' le' l le Hv (root_expclause t Θ G Ω e τ Ω' Hc)
        (root_subj t Θ G Ω e τ Ω' Hc) Hsc Hlab' He' HlB HeB (eq_sym Hat)). }
    rewrite HlB in Hlab'. injection Hlab' as <-. rewrite HeB in He'. injection He' as <- <-.
    exact (ValidDesc_prefix _ _ _ _ Hd).
  Qed.

  (** A bound atom pending at a proper prefix of its binder's position is
      refused. *)
  Lemma bound_prefix_absurd aB labB l le w ρ' κ π' :
    label_at t aB = Some labB → letloc_entry labB = Some (l, le) → BndIn t w →
    MkLoc (loc_atom l) ρ' ∈ BN t w → pos_path (loc_pos l) = pos_path ρ' ++ κ :: π' → False.
  Proof.
    intros HlB HeB Hw Hx Hp. destruct (bound_pending_ext aB labB l le w ρ' HlB HeB Hw Hx) as (_ & π1 & Hp1).
    rewrite Hp in Hp1. apply (f_equal length) in Hp1. rewrite !length_app in Hp1. simpl in Hp1. lia.
  Qed.

  (** A chain root on a bound atom, at a proper prefix of its binder's
      position, read at a node's input: the chain starts at a pending
      location on the atom there, or at an [advanceField] entry naming it,
      which is the root's (then the atom is free, lem:pinned) or a
      [letloc]'s, whose argument is pending at that [letloc]'s input. *)
  Lemma chainroot_bound_absurd aB labB l le c Cc l'' κ π' :
    label_at t aB = Some labB → letloc_entry labB = Some (l, le) → HasBnd t c → nodeC t c = Some Cc →
    l'' ∈ BN t (MkBnd c SIn) → ChainRoot Cc l'' (MkLoc (loc_atom l) (loc_pos l'')) →
    pos_path (loc_pos l) = pos_path (loc_pos l'') ++ κ :: π' → False.
  Proof.
    intros HlB HeB Hcb HC Hl'' Hcr Hp.
    destruct (ChainRoot_adv_source _ _ _ Hcr) as [Heq|(k & K & j & t0 & Hk)].
    - rewrite <-Heq in Hl''. exact (bound_prefix_absurd aB labB l le (MkBnd c SIn) (loc_pos l'') κ π' HlB HeB Hcb Hl'' Hp).
    - destruct (proj1 (lem_cenv t c (tc_C G) Cc Hv (root_C t Θ G Ω e τ Ω' Hc) HC k _) Hk)
        as [Hr|(a0 & r & lab0 & _ & Hl0 & He0)].
      + apply (bound_not_free aB labB l le HlB HeB). apply (rootC_free t Θ G Ω e τ Ω' Hv Hc).
        apply elem_of_cenv_names. exists k, (LAdvField (MkLoc (loc_atom l) (loc_pos l'')) K j t0). split; [done|]. right.
        apply (le_source_loc_names (LAdvField (MkLoc (loc_atom l) (loc_pos l'')) K j t0) _ eq_refl). by left.
      + pose proof (letloc_field_argN t a0 lab0 k _ K j t0 Hv Hl0 He0) as Harg.
        exact (bound_prefix_absurd aB labB l le (MkBnd a0 SIn) (loc_pos l'') κ π' HlB HeB
          (letloc_HasBnd a0 lab0 _ _ Hl0 He0) Harg Hp).
  Qed.

  (** ** The continuation of a [letloc] *)

  (** A location pending at the continuation's input and not at its output
      leaves [N] at the input of a node inside the continuation, of one of
      lem:nursery-exit's forms. *)
  Lemma cont_removal pR x :
    HasBnd t (pR ++ [0]) → x ∈ BN t (MkBnd (pR ++ [0]) SIn) → x ∉ BN t (MkBnd (pR ++ [0]) SOut) →
    ∃ q lab r, label_at t q = Some lab ∧ q = pR ++ 0 :: r ∧ HasBnd t q ∧ x ∈ BN t (MkBnd q SIn) ∧
      RemovesAs DD lab x.
  Proof.
    intros Hb Hin Hout.
    destruct (sandwich_at t (pR ++ [0]) (MkBnd (pR ++ [0]) SOut) Hv Hcc Hb Hb ltac:(simpl; reflexivity)) as [Hf _].
    destruct (Flow_pending_leaves t _ _ x Hf Hin Hout) as (b1 & b2 & Hf1 & Hg & Hf2 & Hx1 & Hx2).
    destruct (Gen_N_exit t b1 b2 x Hv Hg Hx1 Hx2) as (q & lab & Hl & -> & Hrem).
    assert (Hfq : Flow t (MkBnd q SIn) (MkBnd (pR ++ [0]) SOut)).
    { eapply Flow_trans; [apply Flow_of_Gen; exact Hg|exact Hf2]. }
    destruct (flow_inside t (pR ++ [0]) (MkBnd q SIn) Hf1 Hfq) as [r Hr]. simpl in Hr.
    exists q, lab, r. split_and!; [done|by rewrite Hr, <-app_assoc|exact (proj1 (Gen_BndIn t _ _ Hg))|done|done].
  Qed.

  (** lem:cenv: inside a binder's continuation, its entry. *)
  Lemma cont_entry pR labR l le r Cq : label_at t pR = Some labR → letloc_entry labR = Some (l, le) →
    nodeC t (pR ++ 0 :: r) = Some Cq → Cq !! l = Some le.
  Proof.
    intros Hl He HC. apply (proj2 (lem_cenv t _ (tc_C G) Cq Hv (root_C t Θ G Ω e τ Ω' Hc) HC l le)).
    right. by exists pR, r, labR.
  Qed.

  (** An entry at a key on a bound atom is its binder's own. *)
  Lemma bound_key_entry aB labB l le c Cc k ek : label_at t aB = Some labB → letloc_entry labB = Some (l, le) →
    nodeC t c = Some Cc → Cc !! k = Some ek → loc_atom k = loc_atom l → k = l ∧ ek = le.
  Proof.
    intros HlB HeB HC Hk Ha.
    destruct (proj1 (lem_cenv t c (tc_C G) Cc Hv (root_C t Θ G Ω e τ Ω' Hc) HC k ek) Hk)
      as [Hr|(a0 & r & lab0 & _ & Hl0 & He0)].
    - exfalso. apply (bound_not_free aB labB l le HlB HeB). rewrite <-Ha. apply (rootC_free t Θ G Ω e τ Ω' Hv Hc).
      apply elem_of_cenv_names. exists k, ek. split; [done|]. left. by left.
    - assert (a0 = aB) as ->.
      { exact (letloc_unique a0 t (SExp e) aB lab0 labB k ek l le Hv (root_expclause t Θ G Ω e τ Ω' Hc)
          (root_subj t Θ G Ω e τ Ω' Hc) Hsc Hl0 He0 HlB HeB Ha). }
      rewrite HlB in Hl0. injection Hl0 as <-. rewrite HeB in He0. by injection He0 as -> ->.
  Qed.

  (** The removal forms, by the removing node's rule. *)
  Lemma removes_cases q lab x : label_at t q = Some lab → RemovesAs DD lab x →
    (∃ τs Ls Ls' Θq Γq Σq Cq Aq Nq Uq Kd ld args tq Aq' Nq' Uq',
       DataNode DD t q τs Ls Ls' Θq Γq Σq Cq Aq Nq Uq Kd ld args tq Aq' Nq' Uq' ∧
       (x = ld ∨ (∃ a, a ∈ Ls ∧ x = MkLoc a (loc_pos ld)) ∨ ProperBelow (loc_atom ld) (loc_pos ld) x)) ∨
    (∃ ts xs ef Θq Γq Σq Cq Aq Nq Uq f locs args tq Aq' Nq' Uq',
       label_at t q = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θq (MkTyCtx Γq Σq Cq) (MkAlCtx Aq Nq Uq)
         (EApp f locs args) tq (MkAlCtx Aq' Nq' Uq')))) ∧
       Rule_App DD FD ts xs ef (MkEJ Θq (MkTyCtx Γq Σq Cq) (MkAlCtx Aq Nq Uq) (EApp f locs args) tq (MkAlCtx Aq' Nq' Uq')) ∧
       ∃ π, PathOf DD (lty_ty tq) π ∧ x = MkLoc (loc_atom (lty_loc tq)) (pos_extend (loc_pos (lty_loc tq)) π)) ∨
    (∃ τs L0 Θq Gq Ωq ln l'n Kn en tq Ωq',
       label_at t q = Some (MkTLabel (RTags τs L0) (JExp (MkEJ Θq Gq Ωq (ELetLoc ln (LAdvTags l'n Kn) en) tq Ωq'))) ∧
       Rule_Tags DD τs L0 (MkEJ Θq Gq Ωq (ELetLoc ln (LAdvTags l'n Kn) en) tq Ωq') ∧ ProperBelow L0 (loc_pos ln) x).
  Proof.
    intros Hl Hrem. pose proof (label_rule q lab Hl) as Hr.
    destruct lab as [rq Jq]. destruct rq; destruct Jq as [jq| | |]; unfold RemovesAs in Hrem; simpl in Hrem;
      try contradiction; unfold RuleConcl in Hr; simpl in Hr.
    - (* T-App *)
      destruct jq as [Θq [Γq Σq Cq] [Aq Nq Uq] eqq tq [Aq' Nq' Uq']]. destruct eqq; simpl in Hr; try contradiction.
      right; left. do 17 eexists. split_and!; [exact Hl|exact Hr|exact Hrem].
    - (* T-DataConstructor *)
      destruct jq as [Θq [Γq Σq Cq] [Aq Nq Uq] eqq tq [Aq' Nq' Uq']]. simpl in Hrem. destruct eqq; simpl in Hr; try contradiction.
      left. do 17 eexists. split; [split; [exact Hl|exact Hr]|exact Hrem].
    - (* T-LetLoc-Advance-Tags *)
      destruct jq as [Θq Gq Ωq eqq tq Ωq']. simpl in Hrem. destruct eqq as [| | | |ln len en| |]; try contradiction.
      destruct len; try contradiction. right; right. do 11 eexists. split_and!; [exact Hl|exact Hr|exact Hrem].
  Qed.

  (** ** Reading chains back to a free destination *)

  (** A constructor's destination atom is free once one atom of its field
      chain is: each link's entry is keyed by a free atom, so it is the
      root's (lem:cenv), and the atom it names occurs in the root [C]
      (lem:pinned). *)
  Lemma fieldchain_dest_free c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' i a :
    DataNode DD t c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' →
    i ≤ num_factored τs (lty_ty tc) → (loc_atom d :: Ls) !! i = Some a → FreeAtom t a → FreeAtom t (loc_atom d).
  Proof.
    intros [Hl Hrule] Hi Ha Hfa. assert (HC : nodeC t c = Some Cc) by (by rewrite (nodeC_label _ _ _ Hl)).
    simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & _ & _ & Hfc & _).
    revert a Ha Hfa. induction i as [|i IH]; intros a Ha Hfa.
    - simpl in Ha. by injection Ha as <-.
    - destruct (Hfc (S i) ltac:(lia) Hi) as (aj & aj1 & τj & Haj & Haj1 & _ & HCj).
      rewrite Ha in Haj. injection Haj as <-. replace (S i - 1) with i in Haj1 by lia.
      apply (IH ltac:(lia) aj1 Haj1).
      exact (source_free t Θ G Ω e τ Ω' Hv Hc _ _ _ (free_key_root t Θ G Ω e τ Ω' Hv Hc c Cc _ _ HC HCj Hfa) eq_refl).
  Qed.

  (** At a self-recursive chain consumption on a free atom: the [after]
      chain, the tag link and the field chain, read back, give a free
      destination atom ([chain_step]'s store-free half). *)
  Lemma chain_dest_free c x d : ChainConsumes DD t c x d → FreeAtom t (loc_atom x) → FreeAtom t (loc_atom d).
  Proof.
    intros (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & tt & a &
      Hdn & Htt & ->) Hfx.
    pose proof Hdn as [Hl Hrule].
    assert (HC : nodeC t c = Some Cc) by (by rewrite (nodeC_label _ _ _ Hl)).
    simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & HLs & HLs' & _ & Htg & Haf & _).
    assert (Htp : tt < length args - num_factored τs (lty_ty tc)) by (rewrite <-HLs'; by eapply lookup_lt_Some).
    assert (Faft : ∀ j, j ≤ tt → ∀ b, Ls' !! (tt - j) = Some b → FreeAtom t b).
    { intros j. induction j as [|j IH]; intros Hj b Hb.
      - rewrite Nat.sub_0_r, Htt in Hb. injection Hb as <-. exact Hfx.
      - destruct (Haf (tt - j) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & Hak1 & HCk).
        replace (tt - j - 1) with (tt - S j) in Hak1 by lia. rewrite Hb in Hak1. injection Hak1 as <-.
        exact (source_free t Θ G Ω e τ Ω' Hv Hc _ _ _
          (free_key_root t Θ G Ω e τ Ω' Hv Hc c Cc _ _ HC HCk (IH ltac:(lia) ak Hak)) eq_refl). }
    destruct (Htg ltac:(lia)) as (a0 & am & Ha0 & Ham & HCt).
    pose proof (Faft tt ltac:(lia) a0 ltac:(by rewrite Nat.sub_diag)) as Fa0.
    pose proof (source_free t Θ G Ω e τ Ω' Hv Hc _ _ _ (free_key_root t Θ G Ω e τ Ω' Hv Hc c Cc _ _ HC HCt Fa0) eq_refl)
      as Fm.
    exact (fieldchain_dest_free c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' (num_factored τs (lty_ty tc)) am Hdn ltac:(lia) Ham Fm).
  Qed.

  (** A constructor's destination on a free atom is pending at the root
      input (lem:root-atom-unbound). *)
  Lemma dest_root c d : DestAt (DD := DD) t c d → FreeAtom t (loc_atom d) → d ∈ ac_N Ω.
  Proof.
    intros Hd Hf. destruct (data_node_io t c d Hd) as [Hin _].
    destruct Hd as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & Hl & _).
    apply (free_pending_root t Θ G Ω e τ Ω' Hv Hcc Hc d (MkBnd c SIn) Hf); [|done].
    apply (HasBnd_nonval t c _ _ Hv Hl eq_refl). intros v Hve. simpl in Hve. discriminate.
  Qed.

  (** ** V3, Advance-Field *)

  Theorem le_site_field pR labR ΘR GR ΩR L L' ρ K j t0 e0 τR ΩR' :
    label_at t pR = Some labR →
    lconcl labR = JExp (MkEJ ΘR GR ΩR (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e0) τR ΩR') →
    FreeAtom t L' →
    ∃ p0 a0, DestAt (DD := DD) t p0 (MkLoc a0 ρ) ∧ MkLoc a0 ρ ∈ ac_N Ω ∧ (pR ++ [0]) `prefix_of` p0.
  Proof.
    intros HlR HcR Hfree.
    destruct (label_sub pR labR HlR) as (ks & Hs & Hvs).
    destruct GR as [Γ Σ C], ΩR as [A N U].
    destruct (tinv_field (RNode labR ks) ΘR Γ Σ C A N U _ _ K j t0 e0 τR ΩR' Hvs HcR) as (k & Heq & Hrule & _ & HP).
    injection Heq as -> ->.
    apply ExpPrem_inv in HP as (Gk & Ak & Nk & Uk & Ok & Hck & _ & _ & <- & _ & HOk).
    assert (Hsk : subtree_at t (pR ++ [0]) = Some k) by (by rewrite subtree_at_snoc, Hs).
    assert (He : letloc_entry (MkTLabel RField (JExp (MkEJ ΘR (MkTyCtx Γ Σ C) (MkAlCtx A N U)
      (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e0) τR ΩR'))) = Some (MkLoc L ρ, LAdvField (MkLoc L' ρ) K j t0))
      by reflexivity.
    assert (Hb0 : HasBnd t (pR ++ [0])) by (apply (body_HasBnd pR _ k Hsk HlR); [by rewrite Hck|done]).
    assert (Hlk : label_at t (pR ++ [0]) = Some (rlabel k)) by (unfold label_at; by rewrite Hsk).
    assert (Hin : MkLoc L ρ ∈ BN t (MkBnd (pR ++ [0]) SIn)).
    { rewrite (BN_label _ _ _ SIn Hlk Hck). simpl. set_solver. }
    assert (Hout : MkLoc L ρ ∉ BN t (MkBnd (pR ++ [0]) SOut)).
    { rewrite (BN_label _ _ _ SOut Hlk Hck). simpl. rewrite <-(AlCtxEq_N _ _ HOk).
      simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HlN & _). exact HlN. }
    destruct (cont_removal pR _ Hb0 Hin Hout) as (q & lab & r & Hl & -> & Hq & HxN & Hrem).
    assert (Hpre : (pR ++ [0]) `prefix_of` (pR ++ 0 :: r)) by (exists r; by rewrite <-app_assoc).
    destruct (removes_cases _ lab _ Hl Hrem) as [Hd|[Ha|Ht]].
    - (* a T-DataConstructor *)
      destruct Hd as (τs & Ls & Ls' & Θq & Γq & Σq & Cq & Aq & Nq & Uq & Kd & ld & args & tq & Aq' & Nq' & Uq' & Hdn & Hrm).
      pose proof Hdn as [Hlq Hrq]. assert (HCq : nodeC t (pR ++ 0 :: r) = Some Cq) by (by rewrite (nodeC_label _ _ _ Hlq)).
      pose proof (cont_entry pR _ _ _ r Cq HlR He HCq) as Hent.
      destruct ld as [La ρd]. simpl in Hrq. destruct Hrq as (_ & _ & _ & _ & HLs & _ & Hfc & _ & _ & HdN & Hnfl & _).
      destruct Hrm as [Hx|[(a & Ha & Hx)|(π & Hπ & Hx)]].
      + (* the destination: outside FieldLinks, against the recorded entry *)
        exfalso. apply Hnfl. rewrite <-Hx. by do 4 eexists.
      + (* a field link: the recorded entry is the constructor's link [S i], naming [L'] *)
        simpl in Hx. injection Hx as -> ->. apply elem_of_list_lookup in Ha as [i Hi].
        assert (Hil : i < length Ls) by (by eapply lookup_lt_Some).
        destruct (Hfc (S i) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & Haj1 & _ & HCj).
        simpl in Haj. rewrite Hi in Haj. injection Haj as <-. replace (S i - 1) with i in Haj1 by lia.
        rewrite Hent in HCj. injection HCj as <- _ _ _.
        pose proof (fieldchain_dest_free _ τs Ls Ls' Θq Γq Σq Cq Aq Nq Uq Kd _ args tq Aq' Nq' Uq' i L' Hdn
          ltac:(lia) Haj1 Hfree) as HfD.
        assert (HdA : DestAt (DD := DD) t (pR ++ 0 :: r) (MkLoc La ρd)) by (do 16 eexists; exact Hdn).
        exists (pR ++ 0 :: r), La. split_and!; [exact HdA|exact (dest_root _ _ HdA HfD)|exact Hpre].
      + (* properly below the destination: the bound atom pending above its binder *)
        exfalso. simpl in Hx. injection Hx as -> ->. destruct π as [|κ π']; [done|].
        apply (bound_prefix_absurd pR _ _ _ (MkBnd (pR ++ 0 :: r) SIn) ρd κ π' HlR He Hq); [|done].
        rewrite (BN_label _ _ _ SIn Hlq eq_refl). exact HdN.
    - (* a T-App: its output or a member of its output family, outside FieldLinks *)
      exfalso.
      destruct Ha as (ts & xs & ef & Θq & Γq & Σq & Cq & Aq & Nq & Uq & f & locs & args & tq & Aq' & Nq' & Uq' & Hlq & Hrq
        & π & Hπ & Hx).
      assert (HCq : nodeC t (pR ++ 0 :: r) = Some Cq) by (by rewrite (nodeC_label _ _ _ Hlq)).
      pose proof (cont_entry pR _ _ _ r Cq HlR He HCq) as Hent.
      simpl in Hrq. destruct Hrq as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hnfl & _ & Hfam & _).
      destruct (decide (π = [])) as [->|Hne].
      + apply Hnfl. rewrite pos_extend_nil in Hx. destruct (lty_loc tq) as [Lo ρo]. simpl in Hx. rewrite <-Hx.
        by do 4 eexists.
      + apply (proj1 (Hfam π Hπ Hne)). rewrite <-Hx. by do 4 eexists.
    - (* a T-LetLoc-Advance-Tags: the bound atom a chain root above its binder *)
      exfalso.
      destruct Ht as (τs & L0 & Θq & Gq & Ωq & ln & l'n & Kn & en & tq & Ωq' & Hlq & Hrq & (π & Hπ & Hx)).
      destruct (rule_tags_inv _ _ _ _ _ _ _ _ _ _ _ Hrq) as (Hpos & _ & Hl'N & _ & Hcr & _).
      injection Hx as -> ->. destruct π as [|κ π']; [done|].
      apply (chainroot_bound_absurd pR _ _ _ (pR ++ 0 :: r) (tc_C Gq) l'n κ π' HlR He Hq).
      + exact (nodeC_exp _ _ _ Hlq eq_refl).
      + rewrite (BN_label _ _ _ SIn Hlq eq_refl). exact Hl'N.
      + simpl. rewrite Hpos. exact Hcr.
      + simpl. by rewrite Hpos.
  Qed.
  (** ** V3, Advance-Tags *)

  Theorem le_site_tags pR labR ΘR GR ΩR L L' ρ K e0 τR ΩR' pK :
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    label_at t pR = Some labR →
    lconcl labR = JExp (MkEJ ΘR GR ΩR (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e0) τR ΩR') →
    FreeAtom t L' → pos_path ρ ≠ [] → BndIn t (MkBnd pK SIn) →
    (∀ b, BndIn t b → pR `prefix_of` b_addr b → Flow t b (MkBnd pK SIn)) →
    ∃ p0 a0, DestAt (DD := DD) t p0 (MkLoc a0 ρ) ∧ MkLoc a0 ρ ∈ ac_N Ω ∧ Comparable t (MkBnd p0 SIn) (MkBnd pK SIn).
  Proof.
    intros Hrout HlR HcR Hfree Hρ HbK HsubK.
    destruct (label_sub pR labR HlR) as (ks & Hs & Hvs).
    destruct GR as [Γ Σ C], ΩR as [A N U].
    destruct (tinv_tags (RNode labR ks) ΘR Γ Σ C A N U _ _ K e0 τR ΩR' Hvs HcR) as (τs & L0 & k & Heq & Hrule & _ & HP).
    injection Heq as -> ->.
    apply ExpPrem_inv in HP as (Gk & Ak & Nk & Uk & Ok & Hck & _ & _ & HNk & _ & HOk).
    assert (Hsk : subtree_at t (pR ++ [0]) = Some k) by (by rewrite subtree_at_snoc, Hs).
    assert (He : letloc_entry (MkTLabel (RTags τs L0) (JExp (MkEJ ΘR (MkTyCtx Γ Σ C) (MkAlCtx A N U)
      (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e0) τR ΩR'))) = Some (MkLoc L ρ, LAdvTags (MkLoc L' ρ) K))
      by reflexivity.
    assert (Hb0 : HasBnd t (pR ++ [0])) by (apply (body_HasBnd pR _ k Hsk HlR); [by rewrite Hck|done]).
    assert (Hlk : label_at t (pR ++ [0]) = Some (rlabel k)) by (unfold label_at; by rewrite Hsk).
    pose proof Hrule as Hrule'. simpl in Hrule'.
    destruct Hrule' as (_ & _ & _ & (τρ & (τRρ & HΘρ & HTρ) & _) & _ & _ & _ & HlN & _).
    (* the bound location is pending at the continuation's input: its own position is a descendant, and the
       subtracted [L_0]-locations stand strictly below [ρ] *)
    assert (Hin : MkLoc L ρ ∈ BN t (MkBnd (pR ++ [0]) SIn)).
    { rewrite (BN_label _ _ _ SIn Hlk Hck). simpl. apply HNk. split.
      - right. exists (pos_path ρ). split; [exists τRρ; split; [exact HΘρ|by eapply Desc_self]|by destruct ρ].
      - intros (κ & π' & _ & _ & Hx). injection Hx as _ Hx. apply (f_equal pos_path) in Hx.
        unfold pos_extend in Hx. simpl in Hx. apply (f_equal length) in Hx. rewrite length_app in Hx. simpl in Hx. lia. }
    assert (Hout : MkLoc L ρ ∉ BN t (MkBnd (pR ++ [0]) SOut)).
    { rewrite (BN_label _ _ _ SOut Hlk Hck). simpl. rewrite <-(AlCtxEq_N _ _ HOk). exact HlN. }
    destruct (cont_removal pR _ Hb0 Hin Hout) as (q & lab & r & Hl & -> & Hq & HxN & Hrem).
    assert (HpR : pR `prefix_of` (pR ++ 0 :: r)) by (by exists (0 :: r)).
    (* the removal forms left put [L^ρ] into [U] at the removal's output *)
    assert (HU : MkLoc L ρ ∈ BU t (MkBnd (pR ++ 0 :: r) SOut)).
    { destruct (removes_cases _ lab _ Hl Hrem) as [Hd|[Ha|Ht]].
      - destruct Hd as (τs' & Ls & Ls' & Θq & Γq & Σq & Cq & Aq & Nq & Uq & Kd & ld & args & tq & Aq' & Nq' & Uq' & Hdn & Hrm).
        pose proof Hdn as [Hlq Hrq].
        assert (HCq : nodeC t (pR ++ 0 :: r) = Some Cq) by (by rewrite (nodeC_label _ _ _ Hlq)).
        pose proof (cont_entry pR _ _ _ r Cq HlR He HCq) as Hent.
        rewrite (BU_label _ _ _ SOut Hlq eq_refl). simpl.
        destruct ld as [La ρd]. simpl in Hrq.
        destruct Hrq as (_ & _ & _ & _ & HLs & _ & Hfc & _ & _ & HdN & _ & _ & _ & _ & _ & _ & _ & _ & _ & HU').
        destruct Hrm as [Hx|[(a & Ha & Hx)|(π & Hπ & Hx)]].
        + (* the destination *)
          rewrite Hx. apply HU'. by right.
        + (* a field link: refused at the exact key, an [advanceField] entry against the recorded [advanceTags] *)
          exfalso. simpl in Hx. injection Hx as -> ->. apply elem_of_list_lookup in Ha as [i Hi].
          assert (Hil : i < length Ls) by (by eapply lookup_lt_Some).
          destruct (Hfc (S i) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & _ & _ & HCj).
          simpl in Haj. rewrite Hi in Haj. injection Haj as <-. rewrite Hent in HCj. discriminate.
        + (* properly below the destination *)
          exfalso. simpl in Hx. injection Hx as -> ->. destruct π as [|κ π']; [done|].
          apply (bound_prefix_absurd pR _ _ _ (MkBnd (pR ++ 0 :: r) SIn) ρd κ π' HlR He Hq); [|done].
          rewrite (BN_label _ _ _ SIn Hlq eq_refl). exact HdN.
      - destruct Ha as (ts & xs & ef & Θq & Γq & Σq & Cq & Aq & Nq & Uq & f & locs & args & tq & Aq' & Nq' & Uq' & Hlq & Hrq
          & π & Hπ & Hx).
        rewrite (BU_label _ _ _ SOut Hlq eq_refl). simpl.
        destruct tq as [τq [Lo ρo]]. simpl in Hx, Hrq.
        destruct Hrq as (_ & _ & _ & _ & _ & _ & _ & _ & HoN & _ & _ & _ & _ & _ & HU').
        destruct π as [|κ π'].
        + (* the call's output *)
          rewrite pos_extend_nil in Hx. rewrite HU', Hx. set_solver.
        + (* a member of its family strictly below its output *)
          exfalso. injection Hx as -> ->.
          apply (bound_prefix_absurd pR _ _ _ (MkBnd (pR ++ 0 :: r) SIn) ρo κ π' HlR He Hq); [|done].
          rewrite (BN_label _ _ _ SIn Hlq eq_refl). exact HoN.
      - exfalso.
        destruct Ht as (τs' & L0' & Θq & Gq & Ωq & ln & l'n & Kn & en & tq & Ωq' & Hlq & Hrq & (π & Hπ & Hx)).
        destruct (rule_tags_inv _ _ _ _ _ _ _ _ _ _ _ Hrq) as (Hpos & _ & Hl'N & _ & Hcr & _).
        injection Hx as -> ->. destruct π as [|κ π']; [done|].
        apply (chainroot_bound_absurd pR _ _ _ (pR ++ 0 :: r) (tc_C Gq) l'n κ π' HlR He Hq).
        + exact (nodeC_exp _ _ _ Hlq eq_refl).
        + rewrite (BN_label _ _ _ SIn Hlq eq_refl). exact Hl'N.
        + simpl. rewrite Hpos. exact Hcr.
        + simpl. by rewrite Hpos. }
    (* a branch through the removal's output and the call's input; the first consumer on it *)
    assert (HoK : Flow t (MkBnd (pR ++ 0 :: r) SOut) (MkBnd pK SIn)) by (apply HsubK; [exact Hq|exact HpR]).
    destruct (proj1 (comparable_iff_branch t _ _) (or_introl HoK)) as (Sb & HS & HoS & HKS).
    assert (Hnot : MkLoc L ρ ∉ BU t (MkBnd [] SOut)).
    { rewrite (BU_root_out t Θ G Ω τ Ω' ltac:(by rewrite Hc)). intros Hy. exact (Hρ (Hrout _ Hy)). }
    destruct (cor_claim_removal_reader_first t Sb _ _ Hv Hcc (root_expclause t Θ G Ω e τ Ω' Hc) HS HoS HU Hnot
      (or_intror Hρ)) as (c & (Hcons & HcS & _) & _ & _ & _).
    destruct (consumes_data t Hv c _ Hcons)
      as (τs1 & Ls1 & Ls1' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & Kc & ld & args & tc & Ac' & Nc' & Uc' & Hdn & HxU & HxU'
        & HCc & HBN).
    pose proof Hdn as [Hlc Hrc].
    assert (Hcmp : Comparable t (MkBnd c SIn) (MkBnd pK SIn)) by (destruct HS as [[_ Hcm] _]; by apply Hcm).
    assert (HcB : BndIn t (MkBnd c SIn)) by (destruct HS as [[HSin _] _]; by apply HSin).
    destruct (lem_claim_site DD τs1 Ls1 Ls1' Θc Γc Σc Cc Ac Nc Uc Kc ld args tc Ac' Nc' Uc' _ Hrc HxU HxU')
      as ([((jj & _ & _ & Hx) & _)|((tt & a & Htt & Hx & HCx) & _)] & _ & HldN); cbv zeta in Hx, HldN.
    - (* the factored site: the bound atom pending one key above its binder *)
      exfalso. destruct ld as [La ρd]. simpl in Hx. injection Hx as -> ->.
      apply (bound_prefix_absurd pR _ _ _ (MkBnd c SIn) ρd (MkKey Kc jj) [] HlR He HcB); [|done].
      rewrite HBN. exact HldN.
    - (* the chain site: the consumer's entry at [L^ρ] is the binder's, so its tag link is the recorded
         [advanceTags], and its field chain ends at [L'] *)
      destruct ld as [La ρd]. simpl in Hx. injection Hx as -> ->.
      destruct HCx as [ε Hε].
      destruct (bound_key_entry pR _ _ _ c Cc _ _ HlR He HCc Hε eq_refl) as [_ ->].
      simpl in Hrc. destruct Hrc as (_ & _ & _ & _ & HLs & HLs' & _ & Htg & Haf & _).
      assert (Htp : tt < length args - num_factored τs1 (lty_ty tc)) by (rewrite <-HLs'; by eapply lookup_lt_Some).
      destruct tt as [|tt].
      2: { exfalso. destruct (Haf (S tt) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & _ & HCk).
           rewrite Htt in Hak. injection Hak as <-. rewrite Hε in HCk. discriminate. }
      destruct (Htg ltac:(lia)) as (a0 & am & Ha0 & Ham & HCt).
      rewrite Htt in Ha0. injection Ha0 as <-. rewrite Hε in HCt.
      assert (am = L') as -> by congruence.
      pose proof (fieldchain_dest_free c τs1 Ls1 Ls1' Θc Γc Σc Cc Ac Nc Uc Kc (MkLoc La ρd) args tc Ac' Nc' Uc'
        (num_factored τs1 (lty_ty tc)) L' Hdn ltac:(lia) Ham Hfree) as HfD.
      assert (HdA : DestAt (DD := DD) t c (MkLoc La ρd)) by (do 16 eexists; exact Hdn).
      exists c, La. split_and!; [exact HdA|exact (dest_root _ _ HdA HfD)|exact Hcmp].
  Qed.

  (** ** V3, After *)

  Theorem le_site_after pR labR ΘR GR ΩR L L' ρ τ' e0 τR ΩR' pK :
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    label_at t pR = Some labR →
    lconcl labR = JExp (MkEJ ΘR GR ΩR (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e0) τR ΩR') →
    FreeAtom t L' → pos_path ρ ≠ [] → Flow t (MkBnd pR SIn) (MkBnd pK SIn) →
    ∃ p0 a0 ρ', DestAt (DD := DD) t p0 (MkLoc a0 ρ') ∧ MkLoc a0 ρ' ∈ ac_N Ω ∧
      Comparable t (MkBnd p0 SIn) (MkBnd pK SIn) ∧ (ρ' = ρ ∨ (a0 = L' ∧ ∃ κ, ρ = pos_extend ρ' [κ])).
  Proof.
    intros Hrout HlR HcR Hfree Hρ HRK.
    destruct (label_sub pR labR HlR) as (ks & Hs & Hvs).
    destruct GR as [Γ Σ C], ΩR as [A N U].
    destruct (tinv_after (RNode labR ks) ΘR Γ Σ C A N U _ _ e0 τR ΩR' Hvs HcR) as (k & Heq & Hrule & _).
    injection Heq as -> ->.
    (* the argument is in [U] at the redex's input (its premise) *)
    destruct (rule_after_inv _ _ _ _ _ _ _ _ Hrule) as (_ & _ & _ & HxU & _).
    assert (HxR : MkLoc L' ρ ∈ BU t (MkBnd pR SIn)) by (rewrite (BU_label _ _ _ SIn HlR eq_refl); exact HxU).
    (* the branch is fixed first, through the redex's input and the call's input *)
    destruct (proj1 (comparable_iff_branch t _ _) (or_introl HRK)) as (Sb & HS & HRS & HKS).
    assert (Hnot : MkLoc L' ρ ∉ BU t (MkBnd [] SOut)).
    { rewrite (BU_root_out t Θ G Ω τ Ω' ltac:(by rewrite Hc)). intros Hy. exact (Hρ (Hrout _ Hy)). }
    destruct (cor_claim_removal_reader_first t Sb _ _ Hv Hcc (root_expclause t Θ G Ω e τ Ω' Hc) HS HRS HxR Hnot
      (or_intror Hρ)) as (c & (Hcons & HcS & _) & _ & _ & _).
    destruct (consumes_data t Hv c _ Hcons)
      as (τs1 & Ls1 & Ls1' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & Kc & ld & args & tc & Ac' & Nc' & Uc' & Hdn & HyU & HyU'
        & HCc & HBN).
    pose proof Hdn as [Hlc Hrc].
    assert (Hcmp : Comparable t (MkBnd c SIn) (MkBnd pK SIn)) by (destruct HS as [[_ Hcm] _]; by apply Hcm).
    assert (HcB : BndIn t (MkBnd c SIn)) by (destruct HS as [[HSin _] _]; by apply HSin).
    destruct (lem_claim_site DD τs1 Ls1 Ls1' Θc Γc Σc Cc Ac Nc Uc Kc ld args tc Ac' Nc' Uc' _ Hrc HyU HyU')
      as ([((jj & _ & _ & Hx) & _)|((tt & a & Htt & Hx & _) & _)] & _ & HldN); cbv zeta in Hx, HldN.
    - (* the factored site: the destination on [L'], one key above [ρ] *)
      destruct ld as [La ρd]. simpl in Hx. injection Hx as <- Hρd.
      exists c, L', ρd. split_and!.
      + do 16 eexists. exact Hdn.
      + apply (free_pending_root t Θ G Ω e τ Ω' Hv Hcc Hc (MkLoc L' ρd) (MkBnd c SIn) Hfree HcB). rewrite HBN. exact HldN.
      + exact Hcmp.
      + right. split; [done|]. by exists (MkKey Kc jj).
    - (* the chain site: the destination at [ρ], read back through the consumer's chains *)
      assert (Hch : ChainConsumes DD t c (MkLoc L' ρ) ld) by (do 18 eexists; split_and!; [exact Hdn|exact Htt|exact Hx]).
      pose proof (chain_dest_free c _ ld Hch Hfree) as HfD.
      destruct ld as [La ρd]. simpl in Hx. injection Hx as -> ->.
      assert (HdA : DestAt (DD := DD) t c (MkLoc La ρd)) by (do 16 eexists; exact Hdn).
      exists c, La, ρd. split_and!; [exact HdA|exact (dest_root _ _ HdA HfD)|exact Hcmp|by left].
  Qed.
End le_site.
