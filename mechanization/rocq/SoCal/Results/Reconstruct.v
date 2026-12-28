(** * Toward the caller's contexts at D-App: weakening, then argument substitution

    The pipeline from the [D₃] of [call_stage_dapp] (the
    location-substituted body at [Γ_b σ], [Σ_b σ], [σ_out(∅)], [σ_out]'s
    images of T-FunctionDef's allocation components):
    1. one weakening ([wk_tree], lem:weaken-gs/-u/-c together) raises [Σ]
       to the caller's [Σ_c], [C] to [C_c] and [U] to [U_c], keeping
       [Γ_b σ] (as Lean's [ap_carried] does);
    2. the argument substitution ([stree]) moves [Γ_b σ] to
       the caller's [Γ_c] and the subject to the step's reduct.

    [reconstruct_dapp] proves the result valid and clause-complete,
    concluding the step's exact reduct at the caller's [Γ_c], [Σ_c],
    [C_c] and input [U_c], under two kinds of hypotheses, stated as such:
    - configuration hypotheses: [Γ_c]'s entries are located in [Σ_c], and
      the carried body's binders are fresh for the names of [Σ_c], [C_c]
      and [U_c] (environment-name containment with the supply's
      freshness; not derived here);
    - retained conditions, conclusions of the consumption census with
      lem:call-disjoint (Lean [HasType.gcensus], [hUout]), neither
      mechanized: [U_c] meets none of [D₃]'s consumed locations, and
      lem:weaken-c's restrictions 2 and 3 hold of [C_c] at every node of
      [D₃] ([CRootOK]). They are premises of the conclusion.

    The allocation environment is [σ_out]'s image of T-FunctionDef's
    ([A_s]), and the pending set [σ_out]'s image of its seed: not the
    caller's [A] and [N]; lem:transport is still to relate them. This is
    not D-App preservation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken.

(** A value premise's location is complete at its context. *)
Lemma val_loc_in DD FD k Θ Γ Σ C Ω v t Ω' :
  TValid DD FD k → tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal v) t Ω') → lty_loc t ∈ Σ.
Proof.
  destruct k as [lab ks]. intros Hv Hc. unfold tconcl in Hc. simpl in Hc.
  destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|Hs]].
  - simpl in Hc. injection Hc as ->. apply adequacy_Var in Hv as [Hr _]. simpl in Hr.
    destruct v as [x|l]; [|done]. by destruct Hr as (_ & HS & _).
  - simpl in Hc. injection Hc as ->. apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr.
    destruct v as [x|l]; [done|]. destruct Hr as (<- & HS & _). done.
  - exfalso. repeat destruct Hs as [Hs|Hs]; repeat match goal with H : ∃ _, _ |- _ => destruct H as [? H] end;
      subst; simpl in Hc; congruence.
Qed.

(** The call's argument locations are in the caller's [Σ]. *)
Lemma app_arg_in DD FD ts xs ef Θ Γ Σ C Ω fn locs args t Ω' ks :
  TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EApp fn locs args) t Ω'))) ks) →
  ∀ i l, i < length args → locs !! i = Some l → l ∈ Σ.
Proof.
  intros Hv i l Hi Hl. pose proof (app_arity _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv) as Har.
  apply adequacy_App in Hv as (_ & Hlen & Hks).
  destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [done|].
  destruct (lookup_lt_is_Some_2 ks i) as [k Hk]; [lia|].
  destruct (Hks i v k Hv0 Hk) as (Hvk & a & l' & _ & Hl' & Hp). rewrite Hl in Hl'. injection Hl' as <-.
  apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & _). exact (val_loc_in DD FD k _ _ _ _ _ _ _ _ Hvk Hc).
Qed.

Theorem reconstruct_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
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
  (* configuration hypotheses *)
  LocsIn Γc Σc →
  (∀ n, n ∈ expr_binders (dapp_stage2 ts locs e1) →
     n ∉ locset_names Σc ∧ n ∉ cenv_names Cc ∧ n ∉ locset_names Uc) →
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
    (* retained: the consumption census with lem:call-disjoint, and the census's restrictions *)
    ((∀ l, l ∈ Uc → l ∉ consumed D3) → CRootOK DD Cc D3 →
      TValid DD FD D5 ∧ ClauseComplete D5 ∧
      tconcl D5 = JExp (MkEJ Θ (MkTyCtx Γc Σc Cc) Ωin (vsub θ (dapp_stage2 ts locs e1)) (MkLTy (lty_ty (sch_res ts)) lout)
        (wk_al w (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2)))).
Proof.
  intros Hfl HSF Hll Hcons Hpk Hfr Hθ Happ Hsb Hok Hadq Hfd Hname Hvf Hccf HLc Hbfr lout σ. subst σ lout.
  destruct (call_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf)
    as (Hts0 & Hty & Hlo & k & A2 & N0 & Ω2 & HNb & Hkf & Hfts & Hfxs & Hfbody & H).
  cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HD3v & HD3cc & HD3c).
  subst ts0. subst xs.
  assert (Hla : length vs = length (sch_args ts)) by (eapply app_arity; exact Happ).
  assert (Hwf : LSWF (dapp_sigma ts locs)).
  { apply dapp_sigma_wf; [| |exact Hcons].
    - unfold SchemeForm in HSF. destruct HSF as (Hq & _). lia.
    - apply adequacy_FunDef in Hvf as (Hr & _). destruct Hr as (_ & _ & Hnd & _). by rewrite <-Hfts. }
  assert (Hargs : ∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → vs !! i = Some v →
            SValAt Γc v (MkLTy (lty_ty a) l)) by (eapply app_arg_SValAt; exact Happ).
  assert (Hav : BindersAvoid θ (dapp_stage2 ts locs e1))
    by (exact (call_BindersAvoid FD fd ts locs vs θ Hθ Θ S M E fn sup e e1 Hpk Hfr)).
  (* Σσ ⊆ Σc, C3 = ∅ *)
  assert (HΣ : set_map (ls_loc (dapp_sigma ts locs)) (tc_S (fun_ctx fd)) ⊆ Σc).
  { intros l Hl. apply elem_of_map in Hl as (l0 & -> & Hl0). cbn [fun_ctx tc_S] in Hl0.
    apply elem_of_list_to_set, elem_of_list_fmap in Hl0 as (a & -> & Ha). rewrite Hfts in Ha.
    apply elem_of_list_lookup_1 in Ha as [i Hi].
    destruct (lookup_lt_is_Some_2 locs i) as [l Hl]; [apply lookup_lt_Some in Hi; lia|].
    rewrite (dapp_sigma_root ts locs i a l Hwf HSF Hi Hl). eapply app_arg_in; [exact Happ| |exact Hl].
    apply lookup_lt_Some in Hi. lia. }
  assert (HC3 : sl_cenv (res_atom ts) (res_region ts) (loc_atom (lty_loc t)) (pos_region (loc_pos (lty_loc t))) (pos_path (loc_pos (lty_loc t))) ∅
                  = (∅ : CEnv)) by reflexivity.
  exists k, A2, N0, Ω2. split; [done|]. cbv zeta. split_and!.
  - unfold wk_al, sl_alctx. simpl. rewrite sl_locset_empty. set_solver.
  - done.
  - intros HV HCr.
    destruct (weaken_all DD FD (MkWk ∅ Σc Cc Uc) _ Θ _ _ _ _ (dapp_stage2 ts locs e1) _ _ HD3v HD3c) as (HWv & HWc & HWcc & _).
    + unfold AvdAll. simpl. split_and!.
      * intros y s Hy. by rewrite lookup_empty in Hy.
      * intros l Hl _ n Hn Hb. apply (proj1 (Hbfr n Hb)). apply elem_of_locset_names. by exists l.
      * intros k0 le Hk _. split.
        -- intros n Hn Hb. apply (proj1 (proj2 (Hbfr n Hb))). apply elem_of_cenv_names. exists k0, le. by split; [|left].
        -- intros n Hn Hb. apply (proj1 (proj2 (Hbfr n Hb))). apply elem_of_cenv_names. exists k0, le. by split; [|right].
      * intros l Hl n Hn Hb. apply (proj2 (proj2 (Hbfr n Hb))). apply elem_of_locset_names. by exists l.
    + done.
    + done.
    + cbn [wk_G wk_S wk_C wk_V] in HWc. rewrite map_union_empty, HC3, map_empty_union in HWc.
      assert (HΣ' : set_map (ls_loc (dapp_sigma ts locs)) (tc_S (fun_ctx fd)) ∪ Σc = Σc) by (apply leibniz_equiv; set_solver).
      rewrite HΣ' in HWc.
      destruct (sim_subst DD FD _ Θ _ Σc Cc _ (dapp_stage2 ts locs e1) _ _ θ Γc HWv HWc
        (call_SubRel fd ts locs vs θ Hθ Hfts HSF Hwf Hla Hll Γc _ Hargs) HLc (proj1 VCap_of_avoid _ _ Hav))
        as (HSv & HSc & HScc & _).
      split_and!; [done|by apply HScc, HWcc|done].
Qed.
