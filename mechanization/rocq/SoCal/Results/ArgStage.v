(** * D-App's argument stage on the location-substituted body

    The derivation [D₃] of [call_stage_dapp] derives D-App's
    location-substitution stage [dapp_stage2 ts locs e₁] at the [σ]-images
    of T-FunctionDef's contexts: [Γ_b σ] (the parameters at their
    call-site located types), [Σ_b σ] (the call's argument locations),
    [C], [A], [N], [U] and the outputs at [σ_out]'s images. The step's
    last stage substitutes the arguments [vs] for the parameters [xs], [θ
    = vec_subst xs vs], by [vsub θ] (simultaneous, no binder renamed).

    - [arg_stage_dapp], [arg_stage_at]: [stree θ Γ_a D₃] is a valid,
      clause-complete derivation of the exact term [vsub θ (dapp_stage2
      ts locs e₁)], the step's reduct, at [D₃]'s own [Θ], [Σ], [C], inputs,
      located type and outputs, and at the variable environment [Γ_a =
      arg_env Γ_c vs], the caller's entries at the variable arguments.
      [Γ_a]'s locations are the call's argument locations, members of
      [Σ_b σ]; no caller-context reconstruction is asked. The step's own
      data are exposed: arity and distinct parameters, [θ]'s lookups,
      the parameters' located types against the actual locations, the
      free variables of the substituted body (all parameters), and the
      binders' freshness for the arguments.
    - [arg_stage_caller] (conditional): at any derivation [D_w] of the
      location-substituted body at [Γ_b σ] and contexts [Σ_w], [C_w],
      [Ω_w] in which the caller's whole [Γ_c] is located (the derivation
      lem:weaken-gs, lem:weaken-u and lem:weaken-c would build from
      [D₃]), the substitution gives the reduct's derivation at [Γ_c]. The
      weakenings are not mechanized; [D_w] is its hypothesis.

    Location arguments and variable arguments are both handled; no
    argument is assumed to be a location. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst.

(** ** The argument environment *)

(** The caller's entries at the variable arguments. *)
Definition arg_env (Γc : TEnv) (vs : list Val) : TEnv := filter (λ p : Var * LTy, VVar p.1 ∈ vs) Γc.

Lemma arg_env_lookup Γc vs w t : arg_env Γc vs !! w = Some t ↔ Γc !! w = Some t ∧ VVar w ∈ vs.
Proof. unfold arg_env. by rewrite map_lookup_filter_Some. Qed.

(** ** Small facts *)

Lemma val_SValAt DD FD k Θ Γ Σ C Ω v t Ω' :
  TValid DD FD k → tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal v) t Ω') → SValAt Γ v t.
Proof.
  destruct k as [lab ks]. intros Hv Hc. unfold tconcl in Hc. simpl in Hc.
  destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|Hs]].
  - simpl in Hc. injection Hc as ->. apply adequacy_Var in Hv as [Hr _]. simpl in Hr.
    destruct v as [x|l]; [|done]. by destruct Hr as (Hx & _).
  - simpl in Hc. injection Hc as ->. apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr.
    destruct v as [x|l]; [done|]. by destruct Hr as (<- & _).
  - exfalso. repeat destruct Hs as [Hs|Hs]; repeat match goal with H : ∃ _, _ |- _ => destruct H as [? H] end;
      subst; simpl in Hc; congruence.
Qed.

(** The caller's argument premises: each argument is typed, in the
    caller's [Γ], at its parameter's type and the actual location. *)
Lemma app_arg_SValAt DD FD ts xs ef Θ Γ Σ C Ω fn locs args t Ω' ks :
  TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EApp fn locs args) t Ω'))) ks) →
  ∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → args !! i = Some v → SValAt Γ v (MkLTy (lty_ty a) l).
Proof.
  intros Hv i a l v Ha Hl Hvi. apply adequacy_App in Hv as (_ & Hlen & Hks).
  destruct (lookup_lt_is_Some_2 ks i) as [k Hk]; [rewrite Hlen; by eapply lookup_lt_Some|].
  destruct (Hks i v k Hvi Hk) as (Hvk & a' & l' & Ha' & Hl' & Hp).
  rewrite Ha in Ha'. injection Ha' as <-. rewrite Hl in Hl'. injection Hl' as <-.
  apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & _).
  exact (val_SValAt DD FD k _ _ _ _ _ _ _ _ Hvk Hc).
Qed.

Lemma app_arity DD FD ts xs ef Θ G Ω fn locs args t Ω' ks :
  TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω (EApp fn locs args) t Ω'))) ks) →
  length args = length (sch_args ts).
Proof.
  intros Hv. apply adequacy_App in Hv as (Hr & _). destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
  simpl in Hr. by destruct Hr as (_ & _ & Hla & _).
Qed.

Lemma list_to_map_zip_inv {A} (xs : list Var) (l : list A) z a :
  (list_to_map (zip xs l) : gmap Var A) !! z = Some a → ∃ i, xs !! i = Some z ∧ l !! i = Some a.
Proof.
  intros H. apply elem_of_list_to_map_2, elem_of_list_lookup_1 in H as [i Hi].
  apply lookup_zip_with_Some in Hi as (x & y & [= <- <-] & Hx & Hy). by exists i.
Qed.

Lemma list_to_map_zip_lookup {A} (xs : list Var) (l : list A) i z a :
  NoDup xs → length xs = length l → xs !! i = Some z → l !! i = Some a → (list_to_map (zip xs l) : gmap Var A) !! z = Some a.
Proof.
  intros Hnd Hl Hz Ha. apply elem_of_list_to_map_1; [rewrite fst_zip by lia; done|].
  apply elem_of_list_lookup_2 with i. by apply lookup_zip_pair.
Qed.

Lemma vec_subst_inv xs vs θ z v : vec_subst xs vs = Some θ → θ !! z = Some v → ∃ i, xs !! i = Some z ∧ vs !! i = Some v.
Proof.
  unfold vec_subst. destruct (decide _) as [[Hl Hnd]|]; [|done]. intros [= <-] Hz. by apply list_to_map_zip_inv.
Qed.

(** [σ] sends a parameter's root location to the actual location. *)
Lemma dapp_sigma_root ts locs i a l :
  LSWF (dapp_sigma ts locs) → SchemeForm ts → sch_args ts !! i = Some a → locs !! i = Some l →
  ls_loc (dapp_sigma ts locs) (lty_loc a) = l.
Proof.
  intros Hwf (_ & Hargs & _) Ha Hl. destruct (Hargs i a Ha) as ([L R] & Hq & ->). unfold loc_root. simpl.
  rewrite (ls_loc_root (dapp_sigma ts locs) Hwf i L R l [] Hq Hl). destruct l as [b [r π]]. unfold pos_extend. simpl.
  by rewrite app_nil_r.
Qed.

(** [ls_expr] keeps every variable binder. *)
Lemma binders_ls_var σ :
  (∀ e x, NVar x ∈ expr_binders (ls_expr σ e) → NVar x ∈ expr_binders e) ∧
  (∀ p x, NVar x ∈ pat_binders_names (ls_pat σ p) → NVar x ∈ pat_binders_names p).
Proof.
  apply (Expr_mutind (λ e, ∀ x, NVar x ∈ expr_binders (ls_expr σ e) → NVar x ∈ expr_binders e)
    (λ p, ∀ x, NVar x ∈ pat_binders_names (ls_pat σ p) → NVar x ∈ pat_binders_names p)); simpl; try done.
  - intros y t e1 e2 IH1 IH2 x Hx. apply elem_of_cons in Hx as [->|Hx]; [by left|right].
    apply elem_of_app in Hx as [Hx|Hx]; apply elem_of_app; [left; by apply IH1|right; by apply IH2].
  - intros l le e IH x Hx. apply elem_of_cons in Hx as [Hx|Hx]; [done|right; by apply IH].
  - intros R τ e IH x Hx. apply elem_of_cons in Hx as [Hx|Hx]; [done|right; by apply IH].
  - intros v pats IH x Hx. induction IH as [|p ps Hp _ IHps]; simpl in *; [done|].
    apply elem_of_app in Hx as [Hx|Hx]; apply elem_of_app; [left; by apply Hp|right; by apply IHps].
  - intros K bs e IH x Hx. apply elem_of_app in Hx as [Hx|Hx]; apply elem_of_app; [left|right; by apply IH].
    apply elem_of_mjoin_fmap in Hx as (b & Hb & Hx). apply elem_of_list_fmap in Hb as (b0 & -> & Hb0).
    apply elem_of_mjoin_fmap. exists b0. split; [done|]. simpl in *. set_solver.
Qed.

(** ** The conditions at the call *)

Section call.
  Context (DD : Decls) (FD : list FunDecl) (fd : FunDecl) (ts : Scheme) (locs : list Loc) (vs : list Val).
  Context (θ : gmap Var Val).
  Context (Hθ : vec_subst (fd_params fd) vs = Some θ) (Hfts : fd_scheme fd = ts) (HSF : SchemeForm ts).
  Context (Hwf : LSWF (dapp_sigma ts locs)) (Hla : length vs = length (sch_args ts)).
  Context (Hll : length locs = length (sch_args ts) + 1).
  Notation σ := (dapp_sigma ts locs).
  Notation Γσ := (ls_lty σ <$> tc_G (fun_ctx fd)).
  Notation Σσ := (set_map (ls_loc σ) (tc_S (fun_ctx fd)) : LocSet).

  Lemma call_arity : length (fd_params fd) = length vs ∧ NoDup (fd_params fd).
  Proof. by destruct (vec_subst_lookup _ _ _ Hθ) as (? & ? & _). Qed.

  (** A parameter is at its scheme type and the actual location. *)
  Lemma Γσ_lookup i x a l :
    fd_params fd !! i = Some x → sch_args ts !! i = Some a → locs !! i = Some l → Γσ !! x = Some (MkLTy (lty_ty a) l).
  Proof.
    intros Hx Ha Hl. destruct call_arity as [Hlen Hnd]. rewrite lookup_fmap. cbn [fun_ctx tc_G].
    rewrite (list_to_map_zip_lookup _ _ i x a Hnd); [|rewrite Hfts; lia|done|by rewrite Hfts]. simpl.
    unfold ls_lty. by rewrite (dapp_sigma_root ts locs i a l Hwf HSF Ha Hl).
  Qed.

  Lemma Γσ_lookup_inv x s :
    Γσ !! x = Some s → ∃ i a l, fd_params fd !! i = Some x ∧ sch_args ts !! i = Some a ∧ locs !! i = Some l ∧
      s = MkLTy (lty_ty a) l.
  Proof.
    rewrite lookup_fmap. intros Hs. apply fmap_Some in Hs as (a & Ha & ->). cbn [fun_ctx tc_G] in Ha.
    apply list_to_map_zip_inv in Ha as (i & Hx & Ha). rewrite Hfts in Ha.
    destruct (lookup_lt_is_Some_2 locs i) as [l Hl]; [apply lookup_lt_Some in Ha; lia|].
    exists i, a, l. split_and!; [done|done|done|]. unfold ls_lty. by rewrite (dapp_sigma_root ts locs i a l Hwf HSF Ha Hl).
  Qed.

  (** [SubRel] from the arguments' typing in a target environment. *)
  Lemma call_SubRel Γ' (fv : Var → Prop) :
    (∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → vs !! i = Some v → SValAt Γ' v (MkLTy (lty_ty a) l)) →
    SubRel θ fv Γσ Γ'.
  Proof.
    intros Hargs z s _ Hz. destruct (Γσ_lookup_inv z s Hz) as (i & a & l & Hx & Ha & Hl & ->).
    destruct (lookup_lt_is_Some_2 vs i) as [v Hv]; [apply lookup_lt_Some in Ha; lia|].
    destruct (vec_subst_lookup _ _ _ Hθ) as (_ & _ & Hlk & _). rewrite (Hlk i z v Hx Hv). by apply (Hargs i a l v).
  Qed.

  (** The argument environment is located in [Σ_b σ]. *)
  Lemma arg_env_LocsIn Γc :
    (∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → vs !! i = Some v → SValAt Γc v (MkLTy (lty_ty a) l)) →
    LocsIn (arg_env Γc vs) Σσ.
  Proof.
    intros Hargs w s Hw. apply arg_env_lookup in Hw as [Hw Hin]. apply elem_of_list_lookup_1 in Hin as [i Hi].
    destruct (lookup_lt_is_Some_2 (sch_args ts) i) as [a Ha]; [apply lookup_lt_Some in Hi; lia|].
    destruct (lookup_lt_is_Some_2 locs i) as [l Hl]; [apply lookup_lt_Some in Hi; lia|].
    specialize (Hargs i a l (VVar w) Ha Hl Hi). simpl in Hargs. rewrite Hw in Hargs. injection Hargs as ->. simpl.
    rewrite <-(dapp_sigma_root ts locs i a l Hwf HSF Ha Hl). apply elem_of_map_2. cbn [fun_ctx tc_S].
    apply elem_of_list_to_set, elem_of_list_fmap. exists a. split; [done|]. rewrite Hfts. by eapply elem_of_list_lookup_2.
  Qed.

  Lemma arg_env_args Γc :
    (∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → vs !! i = Some v → SValAt Γc v (MkLTy (lty_ty a) l)) →
    ∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → vs !! i = Some v →
      SValAt (arg_env Γc vs) v (MkLTy (lty_ty a) l).
  Proof.
    intros Hargs i a l v Ha Hl Hv. specialize (Hargs i a l v Ha Hl Hv). destruct v as [w|l']; simpl in *; [|done].
    apply arg_env_lookup. split; [done|]. by eapply elem_of_list_lookup_2.
  Qed.

  (** No binder of the location-substituted body is a variable argument. *)
  Lemma call_BindersAvoid Θ S M E fn sup e e1 :
    FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 → BindersAvoid θ (ls_expr σ e1).
  Proof.
    intros Hpk Hfr x z y Hx Hz ->. apply (proj1 (binders_ls_var σ)) in Hx. rewrite (freshen_binders _ _ _ Hfr) in Hx.
    destruct (vec_subst_inv _ _ _ _ _ Hθ Hz) as (i & _ & Hvi).
    destruct Hpk as [_ Hpk]. rewrite Forall_forall in Hpk. apply (proj1 (Hpk _ Hx)).
    unfold transition_names. rewrite !elem_of_app. right. right. left. apply expr_names_fill. simpl. right.
    apply elem_of_app. right. apply elem_of_mjoin_fmap. exists (VVar x). split; [by eapply elem_of_list_lookup_2|by left].
  Qed.
End call.

(** ** The argument stage at the step's premises *)

Theorem arg_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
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
  let lout := lty_loc t in
  let σ := dapp_sigma ts locs in
  ts0 = ts ∧ lty_ty t = lty_ty (sch_res ts) ∧ locs !! length (sch_args ts) = Some lout ∧
  (* the step's argument data *)
  fd_params fd = xs ∧ length xs = length vs ∧ length vs = length (sch_args ts) ∧ NoDup xs ∧
  (∀ i x v, xs !! i = Some x → vs !! i = Some v → θ !! x = Some v) ∧ (∀ z, z ∉ xs → θ !! z = None) ∧
  (∀ i x a l, xs !! i = Some x → sch_args ts !! i = Some a → locs !! i = Some l →
     (ls_lty σ <$> tc_G (fun_ctx fd)) !! x = Some (MkLTy (lty_ty a) l)) ∧
  (∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → vs !! i = Some v → SValAt Γc v (MkLTy (lty_ty a) l)) ∧
  (∀ z, FreeIn (NVar z) (dapp_stage2 ts locs e1) → z ∈ xs) ∧
  BindersAvoid θ (dapp_stage2 ts locs e1) ∧
  ∃ k A2 N0 Ω2,
    Nb = ∅ ∧ kf = [k] ∧
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
    let D2 := sl_tree (res_atom ts) (res_region ts) L' R' π t' in
    let D3 := rl_tree (par_loc σ (res_region ts) R') D2 in
    let Γa := arg_env Γc vs in
    let D4 := stree θ Γa D3 in
    TValid DD FD D3 ∧ ClauseComplete D3 ∧
    tconcl D3 =
      JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                     (sl_cenv (res_atom ts) (res_region ts) L' R' π ∅))
        (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A2 N0 ∅))
        (dapp_stage2 ts locs e1) (MkLTy (lty_ty (sch_res ts)) lout)
        (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2)) ∧
    (* the argument stage *)
    LocsIn Γa (set_map (ls_loc σ) (tc_S (fun_ctx fd))) ∧
    TValid DD FD D4 ∧ ClauseComplete D4 ∧
    tconcl D4 =
      JExp (MkEJ Θ (MkTyCtx Γa (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                     (sl_cenv (res_atom ts) (res_region ts) L' R' π ∅))
        (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A2 N0 ∅))
        (vsub θ (dapp_stage2 ts locs e1)) (MkLTy (lty_ty (sch_res ts)) lout)
        (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2)) ∧
    (∀ p, (IsNode D4 p ↔ IsNode D3 p) ∧ role_at D4 p = role_at D3 p) ∧
    (∀ tr, IsTrace DD D4 tr ↔ IsTrace DD D3 tr) ∧ (∀ q, MustAgree DD D4 q ↔ MustAgree DD D3 q).
Proof.
  intros Hfl HSF Hll Hcons Hpk Hfr Hθ Happ Hsb Hok Hadq Hfd Hname Hvf Hccf lout σ.
  destruct (call_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf)
    as (Hts0 & Hty & Hlo & k & A2 & N0 & Ω2 & HNb & Hkf & Hfts & Hfxs & Hfbody & H).
  cbv zeta in H. destruct H as (Hv' & Hcc' & Hc' & HA2 & HN0 & HAo & HNo & HUo & HAft & HD2v & HD2cc & HD2c &
    HD3v & HD3cc & HD3c).
  subst ts0. rewrite <-Hfxs in Hθ.
  assert (Hla : length vs = length (sch_args ts)) by (eapply app_arity; exact Happ).
  assert (Hwf : LSWF σ).
  { apply dapp_sigma_wf; [| |exact Hcons].
    - unfold SchemeForm in HSF. destruct HSF as (Hq & _). lia.
    - apply adequacy_FunDef in Hvf as (Hr & _). destruct Hr as (_ & _ & Hnd & _). by rewrite <-Hfts. }
  assert (Hargs : ∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → vs !! i = Some v →
            SValAt Γc v (MkLTy (lty_ty a) l)) by (eapply app_arg_SValAt; exact Happ).
  destruct (vec_subst_lookup _ _ _ Hθ) as (Hlxv & Hnd & Hlk & Hnone).
  assert (Hcov : ∀ z, FreeIn (NVar z) (dapp_stage2 ts locs e1) → z ∈ fd_params fd).
  { intros z Hz. pose proof (fv_typed DD FD _ HD3v) as Hf. rewrite HD3c in Hf. simpl in Hf.
    destruct (Hf z Hz) as [s Hs]. destruct (Γσ_lookup_inv fd ts locs vs Hfts HSF Hwf Hla Hll z s Hs)
      as (i & a & l & Hx & _). by eapply elem_of_list_lookup_2. }
  assert (Hav : BindersAvoid θ (dapp_stage2 ts locs e1))
    by (exact (call_BindersAvoid FD fd ts locs vs θ Hθ Θ S M E fn sup e e1 Hpk Hfr)).
  destruct (sim_subst DD FD _ Θ _ _ _ _ (dapp_stage2 ts locs e1) _ _ θ (arg_env Γc vs) HD3v HD3c
    (call_SubRel fd ts locs vs θ Hθ Hfts HSF Hwf Hla Hll (arg_env Γc vs) _
       (arg_env_args ts locs vs Γc Hargs))
    (arg_env_LocsIn fd ts locs vs Hfts HSF Hwf Hla Hll Γc Hargs)
    (proj1 VCap_of_avoid _ _ Hav)) as (HD4v & HD4c & HD4cc & HD4n & HD4t & HD4m).
  subst xs.
  split; [done|]. split; [done|]. split; [done|]. split; [done|]. split; [done|]. split; [done|]. split; [done|].
  split; [exact Hlk|]. split; [exact Hnone|].
  split; [intros i x a l Hx Ha Hl; exact (Γσ_lookup fd ts locs vs θ Hθ Hfts HSF Hwf Hla Hll i x a l Hx Ha Hl)|].
  split; [exact Hargs|]. split; [exact Hcov|]. split; [exact Hav|].
  exists k, A2, N0, Ω2. cbv zeta. split_and!; try done.
  - exact (arg_env_LocsIn fd ts locs vs Hfts HSF Hwf Hla Hll Γc Hargs).
  - by apply HD4cc.
Qed.

(** The same at the D-App step itself, its premises by inversion: the
    argument stage's tree derives the step's reduct, the executable
    preparation's result. *)
Theorem arg_stage_at DD FD Θ S M E fn locs vs Θ' S' M' r' Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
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
  ∃ ts xs e sup e1 θ D4,
    FunctionLookup FD fn ts xs e ∧ FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧
    vec_subst xs vs = Some θ ∧ Θ' = Θ ∧ S' = S ∧ M' = M ∧
    r' = vsub θ (dapp_stage2 ts locs e1) ∧ dapp_prepare FD fn locs vs sup = Some r' ∧
    TValid DD FD D4 ∧ ClauseComplete D4 ∧
    ∃ Σ4 C4 Ω4 Ω4', tconcl D4 = JExp (MkEJ Θ (MkTyCtx (arg_env Γc vs) Σ4 C4) Ω4 r' (MkLTy (lty_ty (sch_res ts)) (lty_loc t)) Ω4') ∧
      LocsIn (arg_env Γc vs) Σ4.
Proof.
  intros Hstep Happ Hsb Hok Hadq Hfd Hname Hvf Hccf.
  destruct (call_stage_at DD FD Θ S M E fn locs vs Θ' S' M' r' Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hstep Happ Hsb Hok Hadq Hfd Hname Hvf Hccf)
    as (ts & xs & e & sup & e1 & θ & _ & _ & _ & _ & Hfl & Hpk & Hfr & Hθ & HΘ & HS & HM & Hr & Hprep & _).
  destruct (inv_app _ _ _ _ _ _ _ _ _ _ _ Hstep)
    as (ts1 & xs1 & e' & quant & args & res & sup1 & e1' & θ1 & Hfl1 & Hts & HSF & _ & _ & Hll & Hcons & _ & _ & _ & _ & _).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl1 Hfl) as (-> & -> & ->).
  assert (Hll' : length locs = length (sch_args ts) + 1) by (by subst ts).
  assert (Hcons' : ∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) by (subst ts; exact Hcons).
  pose proof (arg_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll' Hcons' Hpk Hfr Hθ Happ Hsb Hok Hadq Hfd Hname Hvf Hccf) as H.
  cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & k & A2 & N0 & Ω2 & _ & _ & H).
  destruct H as (_ & _ & _ & HL & HD4v & HD4cc & HD4c & _).
  eexists ts, xs, e, sup, e1, θ, _. split_and!; try done.
  do 4 eexists. split; [|exact HL]. rewrite HD4c. by rewrite Hr.
Qed.

(** ** At the caller's contexts (conditional) *)

(** The caller-context form. [D_w] is a valid derivation of the
    location-substituted body at [Γ_b σ] and contexts [Σ_w], [C_w], [Ω_w]
    in which the caller's whole [Γ_c] is located; clause-completeness is
    carried if it holds. [D_w] is what σ_out's normalization, the
    consumption census, lem:weaken-gs, lem:weaken-u (with lem:call-disjoint)
    and lem:weaken-c, under the supply's freshness for the caller's
    components, are to build from [D₃]; none is mechanized, and [D_w] is
    assumed. Such a [D_w] carries the synthesized [A_s] and the output
    family, not the caller's [A] and [N]. Then the argument substitution
    gives the reduct's derivation at [Γ_c]. *)
Theorem arg_stage_caller DD FD fd ts locs vs θ Γc Θ Σw Cw Ωw e1 τ Ωw' Dw :
  vec_subst (fd_params fd) vs = Some θ → fd_scheme fd = ts → SchemeForm ts → LSWF (dapp_sigma ts locs) →
  length vs = length (sch_args ts) → length locs = length (sch_args ts) + 1 →
  (∀ i a l v, sch_args ts !! i = Some a → locs !! i = Some l → vs !! i = Some v → SValAt Γc v (MkLTy (lty_ty a) l)) →
  BindersAvoid θ (dapp_stage2 ts locs e1) →
  TValid DD FD Dw →
  tconcl Dw = JExp (MkEJ Θ (MkTyCtx (ls_lty (dapp_sigma ts locs) <$> tc_G (fun_ctx fd)) Σw Cw) Ωw (dapp_stage2 ts locs e1) τ Ωw') →
  LocsIn Γc Σw →
  TValid DD FD (stree θ Γc Dw) ∧
  tconcl (stree θ Γc Dw) = JExp (MkEJ Θ (MkTyCtx Γc Σw Cw) Ωw (vsub θ (dapp_stage2 ts locs e1)) τ Ωw') ∧
  (ClauseComplete Dw → ClauseComplete (stree θ Γc Dw)).
Proof.
  intros Hθ Hfts HSF Hwf Hla Hll Hargs Hav Hv Hc HL.
  destruct (sim_subst DD FD Dw Θ _ Σw Cw Ωw (dapp_stage2 ts locs e1) τ Ωw' θ Γc Hv Hc
    (call_SubRel fd ts locs vs θ Hθ Hfts HSF Hwf Hla Hll Γc _ Hargs) HL (proj1 VCap_of_avoid _ _ Hav))
    as (H1 & H2 & H3 & _). by split_and!.
Qed.
