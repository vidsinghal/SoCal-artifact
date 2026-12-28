(** * D-App reconstruction at a full well-formed configuration

    [reconstruct_dapp_cfg_disjoint] works at a configuration
    witness ([CfgWFAt]) and keeps two explicit hypotheses: the function
    world (valid, clause-complete T-FunctionDef derivations at the
    configuration's [Θ]) and scheme agreement. Here both are derived from
    the full [CfgWF], which also carries ⊢data and function typing at the
    current [Θ]:
    - [cfg_fun_trees]: function typing gives an actual valid
      T-FunctionDef tree, whose single premise is the body at
      T-FunctionDef's judgment ([fun_body_premise]);
    - [fundef_cc]: that tree is clause-complete. Typing alone does not give
      this (a zero-clause [case] is typable). lem:clause-complete-declared
      ([lem_clause_complete_declared_exp]) needs ⊢data, which [CfgWF] carries;
      that [Θ] declares every region the body names, which the witness's
      adequacy frame gives through its "declaration bodies" condition
      ([ExprAdq_declared]); that [Θ] declares every region the parameters'
      located types name, which are scheme regions, declared by the
      frame's declaredness condition ([params_scheme_names]); and that every
      [letregion] annotation is declared ([ExprAdq_lr_declared]);
    - [cfg_scheme_agree]: scheme agreement is the frame's root agreement
      for declarations ([scheme_pairs]);
    - [dapp_step_inv]: a contextual D-App step determines the declaration,
      the supply, the freshened body, the argument substitution and the
      exact reduct.

    [reconstruct_dapp_cfgwf] takes a full [CfgWF] and an actual D-App
    [BasicStep] at a context, and constructs a valid, clause-complete
    derivation [D₅] of the step's exact reduct at the witness's [Γ], [Σ],
    [C] and input [U], with no supplied function-world, scheme-agreement,
    exclusion, disjointness or census premise. It also states D-App's
    trace transport at that step ([dapp_trace_chain]): [D₅]'s traces and
    four sets are σ_out's images of the declaration body's. [CfgWF] and
    [CfgWFAt] stay distinct: the witness is an output, and the
    witness-level theorem is unchanged. The reconstructed allocation
    environment and pending set remain the synthesized σ_out images: this is
    not preservation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause Results.InitPrereq Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Results.DAppDisjoint Results.TraceMap Results.TraceChain.

(** ** The function world from [CfgWF] *)

Lemma params_scheme_names fd R : NRegion R ∈ tenv_names (tc_G (fun_ctx fd)) → NRegion R ∈ scheme_names (fd_scheme fd).
Proof.
  intros (x & t & Hx & [Hn|Hn])%elem_of_tenv_names; [discriminate|].
  apply elem_of_list_to_map_2, elem_of_zip_r in Hx. unfold scheme_names.
  apply elem_of_app. right. apply elem_of_app. left. apply elem_of_list_join. exists (lty_names t). split; [done|].
  by apply elem_of_list_fmap_1.
Qed.

Section funworld.
  Context {DD : Decls} {FD : list FunDecl} {Θ : Theta}.
  Context (G : TyCtx) (Ω : AlCtx) (e : Expr) (S : Store) (M : MEnv) (b : Boot).
  Context (Hwf : WfDecl DD) (Hadq : Adequate DD Θ (judg_frame G Ω None (Some e) S M FD (Some b))).

  (** lem:clause-complete-declared's hypotheses, from the frame, at a
      declaration's T-FunctionDef derivation. *)
  Theorem fundef_cc fd Nb ks : fd ∈ FD → TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks).
  Proof.
    intros Hfd Hv. destruct (fun_body_premise DD FD _ Θ fd Hv eq_refl) as (Nb' & kb & A0 & N0 & Oc & Heq & _ & Hvb & Hcb & _).
    injection Heq as <- ->.
    destruct Hadq as (_ & _ & _ & Hbodies & _ & _ & _ & _ & Hdecl & _). simpl in Hbodies, Hdecl.
    rewrite Forall_forall in Hbodies. pose proof (Hbodies fd Hfd) as Hb.
    assert (Hcck : ClauseComplete kb).
    { apply (lem_clause_complete_declared_exp (FD := FD) kb Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) (fd_body fd)
        (sch_res (fd_scheme fd)) Oc Hwf Hvb Hcb).
      - intros R τ [HR|HR] HL; [exact (ExprAdq_declared (DD := DD) Θ (fd_body fd) Hb R τ HR HL)|].
        destruct (Hdecl R) as (τ' & HL' & Hd).
        + do 4 right. exists fd. split; [done|]. by apply params_scheme_names.
        + rewrite HL in HL'. by injection HL' as <-.
      - exact (ExprAdq_lr_declared (DD := DD) Θ (fd_body fd) Hb). }
    apply ClauseComplete_node. split; [done|]. by constructor.
  Qed.

  (** Scheme agreement: the frame's root agreement for declarations. *)
  Theorem scheme_agree_of_frame fd : fd ∈ FD → SchemeAgree DD Θ (fd_scheme fd).
  Proof.
    intros Hfd. destruct Hadq as (_ & _ & _ & _ & _ & Hsch & _). simpl in Hsch. split.
    - intros a Ha. apply (Hsch fd (lty_pair a) Hfd). unfold scheme_pairs. right. by apply elem_of_list_fmap_1.
    - apply (Hsch fd (lty_pair (sch_res (fd_scheme fd))) Hfd). unfold scheme_pairs. by left.
  Qed.
End funworld.

Lemma cfg_frame DD FD b Θ S M e τ t G Ω l Ω' : CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' →
  WfDecl DD ∧ Adequate DD Θ (judg_frame G Ω None (Some e) S M FD (Some b)).
Proof. intros (_ & _ & _ & _ & _ & _ & (_ & Hwf & _ & Hadq) & _). done. Qed.

(** Function typing at the configuration's [Θ] gives actual valid,
    clause-complete T-FunctionDef trees. *)
Theorem cfg_fun_trees DD FD b Θ S M e τ : CfgWF DD FD b Θ S M e τ →
  ∀ fd, fd ∈ FD → ∃ Nb ks,
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks).
Proof.
  intros (Hwf & Hfun & t & G & Ω & l & Ω' & Hw) fd Hfd. destruct (cfg_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Hw) as [_ Hadq].
  pose proof (Hfun fd Hfd) as Hty. apply Typing_iff_tree in Hty as (tf & Hvf & Hcf).
  destruct (fun_body_premise DD FD tf Θ fd Hvf Hcf) as (Nb & kb & _ & _ & _ & -> & _).
  exists Nb, [kb]. split; [done|]. by apply (fundef_cc G Ω e S M b Hwf Hadq).
Qed.

Corollary cfg_fun_world DD FD b Θ S M e τ fn : CfgWF DD FD b Θ S M e τ →
  ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks).
Proof. intros H fd Hfd _. by apply (cfg_fun_trees DD FD b Θ S M e τ H). Qed.

Theorem cfg_scheme_agree DD FD b Θ S M e τ t G Ω l Ω' : CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' →
  ∀ fd, fd ∈ FD → SchemeAgree DD Θ (fd_scheme fd).
Proof.
  intros Hw. destruct (cfg_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Hw) as [Hwf Hadq]. by apply (scheme_agree_of_frame G Ω e S M b).
Qed.

(** ** The step *)

Theorem dapp_step_inv DD FD Θ S M E fn locs vs Θ' S' M' r' :
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧ ∃ ts xs e sup e1 θ,
    FunctionLookup FD fn ts xs e ∧ SchemeForm ts ∧ length vs = length xs ∧ length xs = length (sch_args ts) ∧
    length locs = length (sch_args ts) + 1 ∧
    (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
       locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) ∧
    FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧ vec_subst xs vs = Some θ ∧
    r' = vsub θ (dapp_stage2 ts locs e1).
Proof.
  inversion 1; subst. split_and!; try done. do 6 eexists. split_and!; try done.
Qed.

(** ** Reconstruction at a full configuration *)

Theorem reconstruct_dapp_cfgwf DD FD b Θ S M E fn locs vs τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τr →
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ ts xs e sup e1 θ t G Ω l Ω',
    CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' ∧
    FunctionLookup FD fn ts xs e ∧ FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧
    vec_subst xs vs = Some θ ∧ r' = vsub θ (dapp_stage2 ts locs e1) ∧
    ∃ ts0 xs0 ef0 ks Ω0 t0 Ωc fd Nb kf k A2 N0 Ω2,
      subtree_at t (ctx_addr E) =
        Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) ∧
      AlCtxEq Ω0 Ω ∧ fd ∈ FD ∧ fd_name fd = fn ∧
      TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) kf) ∧
      ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) kf) ∧ kf = [k] ∧
      fd_body fd = e ∧ TValid DD FD k ∧ ClauseComplete k ∧
      (∃ A0 N0' Oc, tconcl k = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0' ∅) e (sch_res ts) Oc)) ∧
      let lout := lty_loc t0 in
      let R := pos_region (loc_pos (lty_loc (sch_res ts))) in
      let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
      let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
      let D3 := rl_tree (par_loc (dapp_sigma ts locs) R R') (sl_tree (loc_atom (lty_loc (sch_res ts))) R L' R' π t') in
      let w := MkWk ∅ (tc_S G) (tc_C G) (ac_U Ω0) in
      let D5 := stree θ (tc_G G) (wk_tree w D3) in
      let Ωin := wk_al w (sl_alctx (loc_atom (lty_loc (sch_res ts))) R L' R' π (MkAlCtx A2 N0 ∅)) in
      let sp := sl_pos R R' π in
      (* the exact reduct's derivation *)
      ac_U Ωin = ac_U Ω0 ∧ ac_A Ωin = sl_aenv (loc_atom (lty_loc (sch_res ts))) R L' R' π A2 ∧
      TValid DD FD D5 ∧ ClauseComplete D5 ∧
      tconcl D5 = JExp (MkEJ Θ G Ωin r' (MkLTy (lty_ty (sch_res ts)) lout)
        (wk_al w (sl_alctx (loc_atom (lty_loc (sch_res ts))) R L' R' π Ω2))) ∧
      (* its trace transport from the declaration body [k] *)
      (∀ tr, IsTrace DD k tr → ∃ tr5, IsTrace DD D5 tr5 ∧ TraceMap sp tr tr5) ∧
      (∀ tr5, IsTrace DD D5 tr5 → ∃ tr, IsTrace DD k tr ∧ TraceMap sp tr tr5) ∧
      ∀ q', (W DD D5 q' ↔ ∃ q, sp q = q' ∧ W DD k q) ∧ (W_all DD D5 q' ↔ ∃ q, sp q = q' ∧ W_all DD k q) ∧
            (FirstRead DD D5 q' ↔ ∃ q, sp q = q' ∧ FirstRead DD k q) ∧
            (MustAgree DD D5 q' ↔ ∃ q, sp q = q' ∧ MustAgree DD k q).
Proof.
  intros Hcfg Hst. pose proof Hcfg as (Hwf & Hfun & t & G & Ω & l & Ω' & Hw).
  destruct (dapp_step_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hst)
    as (-> & -> & -> & ts & xs & e & sup & e1 & θ & Hfl & HSF & Hvl & Hxl & Hll & Hcons & Hpk & Hfr & Hθ & ->).
  split_and!; [done..|]. exists ts, xs, e, sup, e1, θ, t, G, Ω, l, Ω'. split_and!; try done.
  pose proof (cfg_fun_world _ _ _ _ _ _ _ _ fn Hcfg) as Hok. pose proof (cfg_scheme_agree _ _ _ _ _ _ _ _ _ _ _ _ _ Hw) as Hadq.
  destruct (reconstruct_dapp_cfg_disjoint DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e sup e1 θ Hw Hfl Hpk Hfr Hθ Hok Hadq)
    as (ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & fd & Nb & kf & k & A2 & N0 & Ω2 & Hs & HΩ0 & Hfd & Hname & Hvf & -> & H).
  cbv zeta in H. destruct H as (HU & HA & HD5v & HD5cc & HD5c).
  destruct (cfg_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Hw) as [_ Hfr0].
  assert (Hccf : ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [k])) by (by apply (fundef_cc G Ω _ S M b Hwf Hfr0)).
  pose proof Hw as (_ & Hv & _ & _ & Hsb & _).
  assert (Happ := TValid_subtree (DD := DD) (FD := FD) _ _ _ Hv Hs).
  destruct G as [Γc Σc Cc], Ω0 as [Ac Nc Uc].
  destruct (dapp_trace_chain DD FD Θ S M E fn locs vs ts xs e sup e1 (b_atom b) (b_reg b) ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t0 Ωc
    ks fd Nb [k] Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf) as (k' & Hk & H).
  injection Hk as <-. cbv zeta in H. destruct H as (Hb & Hvk & Hcck & Hck & _ & _ & _ & _ & _ & _ & H5).
  destruct (H5 (MkWk ∅ Σc Cc Uc) θ Γc) as (T1 & T2 & T3).
  exists ts0, xs0, ef0, ks, (MkAlCtx Ac Nc Uc), t0, Ωc, fd, Nb, [k], k, A2, N0, Ω2. cbv zeta. split_and!; try done.
Qed.
