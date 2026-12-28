(** * lem:sigma-split, item ss:carry, at the source's own hypotheses

    The source states ss:carry conditionally: on the call's T-App
    argument premises (each argument typed at its actual location), on
    region adequacy's scheme agreement at the scheme's regions, and on
    lem:subst-loc having carried the freshened body's own derivation by
    [σ_out]. [lem_sigma_split_carry] takes exactly those, reading the
    argument premises as derivations, and concludes what the source
    concludes: [σ_par] carries that derivation to a valid,
    clause-complete one, leaving [C], [A], [N], [U] and the outputs at
    [σ_out]'s images, the composite being [σ]'s action on the term, the
    variable environment, the complete-location set and the result
    ([sigma_par_carry_call]).

    Of those hypotheses, the scheme agreement at the result region and
    lem:subst-loc's hypotheses at [σ_out] are not needed: the first is
    taken as the source states it, the second is not taken, [D₂]'s
    existence being the conclusion they would give.

    [lem_sigma_split_all] states the three items together. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain
  Subst Results.Subst LocAction Results.LocAction Rename Results.Rename Prepare Results.Prepare Admission
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar.

(** The argument premises, as derivations at the caller's components. *)
Definition ArgPrems (DD : Decls) (FD : list FunDecl) (Θ : Theta) (ts : Scheme) (locs : list Loc) (vs : list Val) : Prop :=
  length vs = length (sch_args ts) ∧
  ∀ i v a l, vs !! i = Some v → sch_args ts !! i = Some a → locs !! i = Some l →
    ∃ k Gc Ωc Oc, TValid DD FD k ∧ tconcl k = JExp (MkEJ Θ Gc Ωc (EVal v) (MkLTy (lty_ty a) l) Oc).

Lemma ArgPrems_TyAt DD FD Θ ts locs vs :
  ArgPrems DD FD Θ ts locs vs →
  ∀ i a l, sch_args ts !! i = Some a → locs !! i = Some l → TyAt DD Θ (loc_pos l) (lty_ty a).
Proof.
  intros [Hlen Hk] i a l Ha Hl.
  destruct (lookup_lt_is_Some_2 vs i) as [v Hv]; [rewrite Hlen; by eapply lookup_lt_Some|].
  destruct (Hk i v a l Hv Ha Hl) as (k & Gc & Ωc & Oc & Hvk & Hc).
  exact (val_TyAt DD FD k _ _ _ v _ _ Hvk Hc).
Qed.

(** Region adequacy's scheme agreement: [Θ(R_ι) = τ_ι], [Θ(R) = τ]. *)
Definition SchemeAgree (DD : Decls) (Θ : Theta) (ts : Scheme) : Prop :=
  (∀ a, a ∈ sch_args ts → Θ !! pos_region (loc_pos (lty_loc a)) = Some (lty_ty a)) ∧
  Θ !! pos_region (loc_pos (lty_loc (sch_res ts))) = Some (lty_ty (sch_res ts)).

Theorem lem_sigma_split_carry DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout (Σ N : LocSet) fd A0 N0 Ω' D2 :
  WfDecl DD →
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd', fd' ∈ FD → fd_name fd' = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd'))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd'))) ks)) →
  FreshPicks Θc S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  length (sch_quant ts) = length locs →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  locs !! length (sch_args ts) = Some lout →
  lout ∈ N → (∀ l, l ∈ firstn (length (sch_args ts)) locs → l ∈ Σ) → Σ ∩ N = ∅ →
  ArgPrems DD FD Θ ts locs vs → SchemeAgree DD Θ ts →
  fd ∈ FD → fd_name fd = f →
  StartedOnly DD Θ (res_region ts) (res_atom ts) A0 → SeedSet DD Θ (res_region ts) (res_atom ts) N0 →
  let σ := dapp_sigma ts locs in
  let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
  let par := par_loc σ (res_region ts) R' in
  TValid DD FD D2 → ClauseComplete D2 →
  tconcl D2 = JExp (sl_ej (res_atom ts) (res_region ts) L' R' π
    (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e0 (sch_res ts) Ω')) →
  TValid DD FD (rl_tree par D2) ∧ ClauseComplete (rl_tree par D2) ∧
  tconcl (rl_tree par D2) =
    JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                   (sl_cenv (res_atom ts) (res_region ts) L' R' π ∅))
      (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A0 N0 ∅))
      (ls_expr σ e0) (MkLTy (lty_ty (sch_res ts)) lout) (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω')).
Proof.
  intros Hwd Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo HlN HΣ HΣN Hargs [Hag _] Hfd Hname HA0 HN0.
  exact (sigma_par_carry_call DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout Σ N fd A0 N0 Ω' D2
    Hwd Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo HlN HΣ HΣN (ArgPrems_TyAt DD FD Θ ts locs vs Hargs) Hag Hfd Hname HA0 HN0).
Qed.

(** lem:sigma-split, its three items: ss:wf and ss:inj ([lem_sigma_split]) and ss:carry, conditional as the
    source states it. *)
Theorem lem_sigma_split_all DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout (Σ N : LocSet) :
  WfDecl DD →
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd', fd' ∈ FD → fd_name fd' = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd'))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd'))) ks)) →
  FreshPicks Θc S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  length (sch_quant ts) = length locs →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  locs !! length (sch_args ts) = Some lout →
  lout ∈ N → (∀ l, l ∈ firstn (length (sch_args ts)) locs → l ∈ Σ) → Σ ∩ N = ∅ →
  let σ := dapp_sigma ts locs in
  let so := sl_sigma (res_atom ts) (res_region ts) (loc_atom lout) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) in
  let par := par_loc σ (res_region ts) (pos_region (loc_pos lout)) in
  (* ss:wf *)
  (LSWF σ ∧ LSWF so ∧
   IsRelocation par (par_pos σ (res_region ts)) (par_MA σ) (par_TA σ) (par_MR σ (res_region ts)) ∧
   (∀ l, is_Some (ls_pos σ (pos_region (loc_pos l))) → par (ls_loc so l) = ls_loc σ l) ∧
   (∀ ρ, is_Some (ls_pos σ (pos_region ρ)) →
      par_pos σ (res_region ts) (sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ) =
      ls_posact σ ρ) ∧
   (∀ e', (∀ l, l ∈ expr_locs e' → is_Some (ls_pos σ (pos_region (loc_pos l)))) → lm_expr par (ls_expr so e') = ls_expr σ e') ∧
   (∀ t, is_Some (ls_pos σ (pos_region (loc_pos (lty_loc t)))) → lm_lty par (ls_lty so t) = ls_lty σ t) ∧
   (∀ Γ : TEnv, (∀ x t, Γ !! x = Some t → is_Some (ls_pos σ (pos_region (loc_pos (lty_loc t))))) →
      lm_tenv par (ls_lty so <$> Γ) = ls_lty σ <$> Γ) ∧
   (∀ X : LocSet, (∀ l, l ∈ X → is_Some (ls_pos σ (pos_region (loc_pos l)))) →
      lm_locset par (set_map (ls_loc so) X) = set_map (ls_loc σ) X)) ∧
  (* ss:inj: the census and the separation, then injectivity *)
  (∀ l, l ∈ expr_locs e0 ∨ l = lty_loc (sch_res ts) → CallNamed ts sup l) ∧
  (∀ fd, FunctionLookup FD f ts xs e → fd ∈ FD → fd_name fd = f → fd_scheme fd = ts →
     ∀ A0 N0, StartedOnly DD Θ (res_region ts) (res_atom ts) A0 → SeedSet DD Θ (res_region ts) (res_atom ts) N0 →
     ∀ n, StaticOcc (fun_ctx fd) (MkAlCtx A0 N0 ∅) n → sort_of n ≠ 2 → QName ts n) ∧
  (pos_region (loc_pos lout) ∉ (sch_quant ts).*2 ∧ loc_atom lout ∉ (sch_quant ts).*1 ∧
   NRegion (pos_region (loc_pos lout)) ∉ sup ∧ NAtom (loc_atom lout) ∉ sup) ∧
  (∀ l1 l2, CallNamed ts sup l1 → CallNamed ts sup l2 → ls_loc so l1 = ls_loc so l2 → l1 = l2) ∧
  (∀ ρ1 ρ2, pos_region ρ1 ∈ (sch_quant ts).*2 → pos_region ρ2 ∈ (sch_quant ts).*2 →
     sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ1 =
     sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ2 → ρ1 = ρ2) ∧
  (* ss:carry *)
  (ArgPrems DD FD Θ ts locs vs → SchemeAgree DD Θ ts →
   ∀ fd A0 N0 Ω' D2, fd ∈ FD → fd_name fd = f →
     StartedOnly DD Θ (res_region ts) (res_atom ts) A0 → SeedSet DD Θ (res_region ts) (res_atom ts) N0 →
     TValid DD FD D2 → ClauseComplete D2 →
     tconcl D2 = JExp (sl_ej (res_atom ts) (res_region ts) (loc_atom lout) (pos_region (loc_pos lout))
       (pos_path (loc_pos lout)) (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e0 (sch_res ts) Ω')) →
     TValid DD FD (rl_tree par D2) ∧ ClauseComplete (rl_tree par D2) ∧
     tconcl (rl_tree par D2) =
       JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                      (sl_cenv (res_atom ts) (res_region ts) (loc_atom lout) (pos_region (loc_pos lout))
                         (pos_path (loc_pos lout)) ∅))
         (sl_alctx (res_atom ts) (res_region ts) (loc_atom lout) (pos_region (loc_pos lout)) (pos_path (loc_pos lout))
            (MkAlCtx A0 N0 ∅))
         (ls_expr σ e0) (MkLTy (lty_ty (sch_res ts)) lout)
         (sl_alctx (res_atom ts) (res_region ts) (loc_atom lout) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) Ω'))).
Proof.
  intros Hwd Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo HlN HΣ HΣN σ so par.
  destruct (lem_sigma_split DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout Σ N
    Hwd Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo HlN HΣ HΣN) as (Hwf & Hcen & Hnm & Hsep & Hinj & Hpinj).
  split; [exact Hwf|]. split; [exact Hcen|]. split; [exact Hnm|]. split; [exact Hsep|].
  split; [exact Hinj|]. split; [exact Hpinj|].
  intros Hargs Hag fd A0 N0 Ω' D2 Hfd Hname HA0 HN0 Hv Hcc Hc.
  exact (lem_sigma_split_carry DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout Σ N fd A0 N0 Ω' D2
    Hwd Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo HlN HΣ HΣN Hargs Hag Hfd Hname HA0 HN0 Hv Hcc Hc).
Qed.
