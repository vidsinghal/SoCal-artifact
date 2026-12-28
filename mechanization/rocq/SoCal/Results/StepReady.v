(** * Step-readiness: transport, descent, and configurations

    - [StepReadyAt_proper]: step-readiness reads the allocation inputs up to
      [AEnvEq].
    - [ExprAdq_fill], [Adequate_subject_fill]: along evaluation-context
      first premises the subject's adequacy descends (def:region-environment-
      adequacy, item adeq:other at each [let]). The invariant's frame has no
      result slot, so nothing else of the frame changes.
    - [adequate_result_let]: the separate result-slot reading. If the frame
      with the [let]'s result is adequate, so is its first premise's frame
      with the [let]'s own annotation as result, by adequacy of that
      annotation (item adeq:other).
    - [step_ready_descent]: the node [lem_descent] selects is step-ready at
      the same [Θ], [S] and [M].
    - [step_ready_cfgwf]: a [CfgWF] witness is step-ready. Its witness
      tree's clause-completeness ([CfgWFAt_clause_complete]) is not part of
      step-readiness and is not needed by progress. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve StoreView Traversal
  Results.Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Admission Coherent Results.Coherent
  Alloc Results.Alloc StoreWF Results.StoreWF Results.Inversion Results.Descent StepReady.

Section ready.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv}.

  Lemma StepReadyAt_proper G Ω Ω2 e :
    AlCtxEq Ω Ω2 → StepReadyAt DD FD b Θ S M G Ω e → StepReadyAt DD FD b Θ S M G Ω2 e.
  Proof.
    destruct Ω as [A N U], Ω2 as [A2 N2 U2]. intros (HA & HN & HU) H. simpl in HA, HN, HU. subst N2 U2.
    destruct H as (HG & Hwf & Hfun & Hlog & Hc & Hcr & Hn & Hadq & HM).
    split_and!; try done. by apply (Adequate_frame_proper (DD := DD) (Θ := Θ) G A A2).
  Qed.

  (** The subject's adequacy descends through evaluation-context layers. *)
  Lemma ExprAdq_fill E e0 : ExprAdq DD Θ (fill E e0) → ExprAdq DD Θ e0.
  Proof. induction E as [|x t E IH e2]; simpl; [done|]. intros (_ & H & _). by apply IH. Qed.

  (** Only the subject of the invariant's frame depends on the subject. *)
  Lemma Adequate_subject G Ω e e' :
    ExprAdq DD Θ e' → Adequate DD Θ (judg_frame G Ω None (Some e) S M FD (Some b)) →
    Adequate DD Θ (judg_frame G Ω None (Some e') S M FD (Some b)).
  Proof.
    intros He' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    split_and!; try done. simpl. by constructor.
  Qed.

  Lemma Adequate_subject_adq G Ω e :
    Adequate DD Θ (judg_frame G Ω None (Some e) S M FD (Some b)) → ExprAdq DD Θ e.
  Proof. intros (_ & _ & H3 & _). simpl in H3. by inversion H3. Qed.

  Corollary Adequate_subject_fill G Ω E e0 :
    Adequate DD Θ (judg_frame G Ω None (Some (fill E e0)) S M FD (Some b)) →
    Adequate DD Θ (judg_frame G Ω None (Some e0) S M FD (Some b)).
  Proof. intros H. apply (Adequate_subject _ _ (fill E e0)); [|done]. by eapply ExprAdq_fill, Adequate_subject_adq. Qed.

  Corollary StepReadyAt_fill G Ω E e0 :
    StepReadyAt DD FD b Θ S M G Ω (fill E e0) → StepReadyAt DD FD b Θ S M G Ω e0.
  Proof.
    intros (HG & Hwf & Hfun & Hlog & Hc & Hcr & Hn & Hadq & HM). split_and!; try done.
    by eapply Adequate_subject_fill.
  Qed.

  (** The result-slot reading, at one [let] layer: the conclusion's frame
      with its result adequate gives the first premise's frame with the
      [let]'s annotation as result. *)
  Lemma adequate_result_let G Ω x t1 e1 e2 τ̂ bo :
    Adequate DD Θ (judg_frame G Ω (Some τ̂) (Some (ELet x t1 e1 e2)) S M FD bo) →
    Adequate DD Θ (judg_frame G Ω (Some t1) (Some e1) S M FD bo).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    simpl in H3. apply Forall_singleton in H3 as (Ht1 & He1 & _). destruct Ht1 as [(τR & HR & Hd) Hcoh].
    assert (Hreg : ∀ R, NRegion R ∈ lty_names t1 → R = pos_region (loc_pos (lty_loc t1))).
    { intros R HR'. unfold lty_names, loc_names, pos_names in HR'.
      apply elem_of_cons in HR' as [HR'|HR']; [discriminate|]. apply elem_of_list_singleton in HR'. by injection HR'. }
    split_and!; simpl in *; try done.
    - intros R [HR'|[(t' & [= <-] & HR')|HR']].
      + apply H1. by left.
      + rewrite (Hreg R HR'). by eexists.
      + apply H1. by do 2 right.
    - by constructor.
    - intros t' [Ht'|[Ht'|[= <-]]]; [apply H8; by left|apply H8; by right; left|done].
    - intros R [HR'|[(t' & [= <-] & HR')|HR']].
      + apply H9. by left.
      + rewrite (Hreg R HR'). by exists τR.
      + apply H9. by do 2 right.
  Qed.

  (** Step-readiness descends to the node [lem_descent] selects. *)
  Theorem step_ready_descent t G Ω E e0 τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E e0) τ̂ Ω') →
    StepReadyAt DD FD b Θ S M G Ω (fill E e0) →
    ∃ k Ω0 t0 Ω0', subtree_at t (ctx_addr E) = Some k ∧ TValid DD FD k ∧
      tconcl k = JExp (MkEJ Θ G Ω0 e0 t0 Ω0') ∧ AlCtxEq Ω0 Ω ∧ StepReadyAt DD FD b Θ S M G Ω0 e0.
  Proof.
    intros Hv Hc Hr. destruct (descent_node E t Θ G Ω e0 τ̂ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & Hk & Hvk & Hck & HΩ & _).
    exists k, Ω0, t0, Ω0'. split_and!; try done.
    apply (StepReadyAt_proper G Ω); [by symmetry|]. by eapply StepReadyAt_fill.
  Qed.

  (** A well-formed configuration's witness is step-ready. *)
  Theorem step_ready_cfgwf e τ :
    CfgWF DD FD b Θ S M e τ →
    ∃ t G Ω l Ω', tconcl t = JExp (MkEJ Θ G Ω e (MkLTy τ l) Ω') ∧ StepReady DD FD b Θ S M t ∧
      StepReadyAt DD FD b Θ S M G Ω e.
  Proof.
    intros (Hwf & Hfun & t & G & Ω & l & Ω' & HG & Hv & Hc & _ & _ & _ & (Hlog & _ & Hs & Hadq) & _ & (Hty & Hu & _)).
    destruct Hs as (Hcomp & Hcr & _ & Hn & _).
    assert (Hr : StepReadyAt DD FD b Θ S M G Ω e) by (split_and!; try done; by split).
    exists t, G, Ω, l, Ω'. split_and!; [done| |done]. split; [done|]. by exists G, Ω, e, τ, l, Ω'.
  Qed.
End ready.
