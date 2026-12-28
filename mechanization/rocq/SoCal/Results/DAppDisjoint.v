(** * D-App reconstruction with the output-family exclusion discharged

    [reconstruct_dapp_census] keeps one hypothesis: the call node's input
    [U] holds no proper member of the call's output family
    (lem:call-disjoint's conclusion). lem:call-disjoint
    ([Results/CallDisjoint.v]) now proves it, at an enclosing derivation
    whose output [U] stands at empty paths:
    - [exclusion_of_enclosing]: at any valid, clause-complete enclosing
      derivation of an expression or clause judgment with that output
      condition, at the address of the call's T-App occurrence;
    - [reconstruct_dapp_enclosed]: [reconstruct_dapp_census] with the
      exclusion derived from such an enclosing derivation (the step-level
      form);
    - [reconstruct_dapp_cfg_disjoint]: [reconstruct_dapp_cfg] with no
      exclusion hypothesis: the enclosing derivation is the configuration
      witness's root derivation ([cfg_call_disjoint_hyp]: ⊢data, valid and
      clause-complete, output [U] at empty paths), the call node the one at
      [ctx_addr E] (lem:descent).

    The function world and scheme agreement remain explicit hypotheses. The
    reconstructed derivation's allocation environment and pending set are
    the synthesized [σ_out] images ([dapp_state]), not the caller's: no
    allocation transport or invariant preservation is claimed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint.

(** The exclusion at a T-App occurrence of an enclosing derivation, read
    against the step's declaration. *)
Theorem exclusion_of_enclosing DD FD tE ΘE GE ΩE τE ΩE' p ts0 xs0 ef0 Θ G Ω0 fn locs vs t0 Ωc ks ts xs e :
  TValid DD FD tE → ClauseComplete tE → JStat (tconcl tE) = Some (ΘE, GE, ΩE, τE, ΩE') →
  (∀ y, y ∈ ac_U ΩE' → pos_path (loc_pos y) = []) →
  subtree_at tE p = Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) →
  FunctionLookup FD fn ts xs e →
  ∀ πc, PathOf DD (lty_ty (sch_res ts)) πc → πc ≠ [] →
    MkLoc (loc_atom (lty_loc t0)) (pos_extend (loc_pos (lty_loc t0)) πc) ∉ ac_U Ω0.
Proof.
  intros Hv Hcc Hj Hout Hs Hfl πc Hp Hne.
  pose proof (lem_call_disjoint_core (DD := DD) (FD := FD) tE ΘE GE ΩE τE ΩE' Hv Hcc Hj Hout p _
    ltac:(unfold label_at; by rewrite Hs)) as Hcd.
  pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs.
  destruct G as [Γ Σ C], Ω0 as [A N U], Ωc as [A' N' U'].
  apply adequacy_App in Hvs as (Hr & _). simpl in Hr. destruct Hr as (R1 & _ & _ & _ & _ & R6 & _).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ R1 Hfl) as (-> & _ & _).
  unfold CallDisjoint in Hcd. simpl in Hcd. simpl. apply Hcd; [by rewrite R6|done].
Qed.

(** The step-level form: [reconstruct_dapp_census] with the exclusion
    derived from an enclosing derivation holding the call's T-App node. *)
Theorem reconstruct_dapp_enclosed DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc
    ks fd Nb kf tE ΘE GE ΩE τE ΩE' p :
  FunctionLookup FD fn ts xs e → SchemeForm ts → length locs = length (sch_args ts) + 1 →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 → vec_subst xs vs = Some θ →
  TValid DD FD (RNode (MkTLabel (RApp ts0 xs0 ef0)
    (JExp (MkEJ Θ (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EApp fn locs vs) t Ωc))) ks) →
  SinglyBoundAgainst (fill E (EApp fn locs vs)) FD Lb Rb →
  (∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (∀ fd, fd ∈ FD → SchemeAgree DD Θ (fd_scheme fd)) →
  fd ∈ FD → fd_name fd = fn →
  TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) kf) →
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) kf) →
  WfDecl DD → LocsIn Γc Σc →
  (∀ n, n ∈ expr_binders (dapp_stage2 ts locs e1) →
     n ∉ locset_names Σc ∧ n ∉ cenv_names Cc ∧ n ∉ locset_names Uc) →
  (* an enclosing derivation holding the call node *)
  TValid DD FD tE → ClauseComplete tE → JStat (tconcl tE) = Some (ΘE, GE, ΩE, τE, ΩE') →
  (∀ y, y ∈ ac_U ΩE' → pos_path (loc_pos y) = []) →
  subtree_at tE p = Some (RNode (MkTLabel (RApp ts0 xs0 ef0)
    (JExp (MkEJ Θ (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EApp fn locs vs) t Ωc))) ks) →
  let lout := lty_loc t in
  let σ := dapp_sigma ts locs in
  ∃ k A2 N0 Ω2,
    kf = [k] ∧
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
    let D3 := rl_tree (par_loc σ (res_region ts) R') (sl_tree (res_atom ts) (res_region ts) L' R' π t') in
    let w := MkWk ∅ Σc Cc Uc in
    let D5 := stree θ Γc (wk_tree w D3) in
    let Ωin := wk_al w (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A2 N0 ∅)) in
    ac_U Ωin = Uc ∧ ac_A Ωin = sl_aenv (res_atom ts) (res_region ts) L' R' π A2 ∧
    TValid DD FD D5 ∧ ClauseComplete D5 ∧
    tconcl D5 = JExp (MkEJ Θ (MkTyCtx Γc Σc Cc) Ωin (vsub θ (dapp_stage2 ts locs e1)) (MkLTy (lty_ty (sch_res ts)) lout)
      (wk_al w (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2))).
Proof.
  intros Hfl HSF Hll Hcons Hpk Hfr Hθ Happ Hsb Hok Hadq Hfd Hname Hvf Hccf Hwf HLc Hbfr HvE HccE HjE HoutE HsE.
  exact (reconstruct_dapp_census DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks
    fd Nb kf Hfl HSF Hll Hcons Hpk Hfr Hθ Happ Hsb Hok Hadq Hfd Hname Hvf Hccf Hwf HLc Hbfr
    (exclusion_of_enclosing DD FD tE ΘE GE ΩE τE ΩE' p ts0 xs0 ef0 Θ (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) fn locs vs
       t Ωc ks ts xs e HvE HccE HjE HoutE HsE Hfl)).
Qed.

(** At a configuration witness: no exclusion, consumption-disjointness or
    census hypothesis. Explicit: the function world and scheme agreement. *)
Theorem reconstruct_dapp_cfg_disjoint DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e sup e1 θ :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  FunctionLookup FD fn ts xs e → FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
  vec_subst xs vs = Some θ →
  (* the function world *)
  (∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (* scheme agreement *)
  (∀ fd, fd ∈ FD → SchemeAgree DD Θ (fd_scheme fd)) →
  ∃ ts0 xs0 ef0 ks Ω0 t0 Ωc fd Nb kf k A2 N0 Ω2,
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) ∧
    AlCtxEq Ω0 Ω ∧ fd ∈ FD ∧ fd_name fd = fn ∧
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) kf) ∧ kf = [k] ∧
    let lout := lty_loc t0 in
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
    let D3 := rl_tree (par_loc (dapp_sigma ts locs) (res_region ts) R') (sl_tree (res_atom ts) (res_region ts) L' R' π t') in
    let w := MkWk ∅ (tc_S G) (tc_C G) (ac_U Ω0) in
    let D5 := stree θ (tc_G G) (wk_tree w D3) in
    let Ωin := wk_al w (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A2 N0 ∅)) in
    ac_U Ωin = ac_U Ω0 ∧ ac_A Ωin = sl_aenv (res_atom ts) (res_region ts) L' R' π A2 ∧
    TValid DD FD D5 ∧ ClauseComplete D5 ∧
    tconcl D5 = JExp (MkEJ Θ G Ωin (vsub θ (dapp_stage2 ts locs e1)) (MkLTy (lty_ty (sch_res ts)) lout)
      (wk_al w (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2))).
Proof.
  intros Hcfg Hfl Hpk Hfr Hθ Hok Hadq.
  apply (reconstruct_dapp_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e sup e1 θ Hcfg Hfl Hpk Hfr Hθ Hok Hadq).
  intros ts0 xs0 ef0 ks Ω0 t0 Ωc Hs πc Hp Hne.
  destruct (cfg_call_disjoint_hyp DD FD b Θ S M _ τr t G Ω l Ω' Hcfg) as (_ & Hv & Hcc & Hout).
  pose proof Hcfg as (_ & _ & Hc & _).
  exact (exclusion_of_enclosing DD FD t Θ G Ω (MkLTy τr l) Ω' (ctx_addr E) ts0 xs0 ef0 Θ G Ω0 fn locs vs t0 Ωc ks ts xs e
    Hv Hcc ltac:(by rewrite Hc) Hout Hs Hfl πc Hp Hne).
Qed.
