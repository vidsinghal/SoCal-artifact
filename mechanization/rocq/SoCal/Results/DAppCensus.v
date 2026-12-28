(** * The consumption census at D-App

    The general census ([Results/Census.v]) instantiated on the exact [D₃]
    of [call_stage_dapp] — the tree [reconstruct_dapp] weakens and
    substitutes:
    1. the synthesized state normalized: [σ_out]'s image of T-FunctionDef's
       bootstrap environment observes exactly the embedded output family
       (pointwise, its undefined observations explicit); the input pending
       set is that family; [U] and [C] are empty; the outputs are the
       function-body forms ([dapp_state]);
    2. the census on [D₃] at [G] = the output family together with every
       location on an atom the carried body binds, its hypotheses derived
       from T-App's premises, scheme agreement, the step's fresh supply and
       binder freshness for the caller's [C] ([dapp_census]): [CRootOK] for
       the caller's [C], and every consumed location is a proper member of
       the output family or on a bound atom — never the output location
       itself;
    3. the U obligation reduced to the proper descendants of the output
       family ([call_U_reduce]), the content of lem:call-disjoint, and the
       reconstruction corollary with only that exclusion assumed
       ([reconstruct_dapp_census]); lem:call-disjoint is proved in
       [Results/CallDisjoint.v] and supplies the exclusion in
       [Results/DAppDisjoint.v]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause.

(** A call's output family [F]: [L_out] at every path of the result type
    below [ρ_out] (Lean [outFam]). *)
Definition OutFam (DD : Decls) (lout : Loc) (τ : Ty) (x : Loc) : Prop :=
  ∃ πc, PathOf DD τ πc ∧ x = MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc).

(** ** [σ_out] of the bootstrap state *)

Section boot.
  Context (DD : Decls) (Θ : Theta) (L : Atom) (R : Region) (L' : Atom) (R' : Region) (π : Path) (τ : Ty).

  Notation sa := (sl_aenv L R L' R' π).

  Lemma StartedOnly_lookup A :
    StartedOnly DD Θ R L A → Θ !! R = Some τ →
    (∃ f, A !! R = Some (Started f) ∧ FamEq (fam_const DD τ L) f) ∧ ∀ R0, R0 ≠ R → A !! R0 = None.
  Proof.
    intros (τR & HΘ & HA) HΘ'. rewrite HΘ' in HΘ. injection HΘ as <-. split.
    - pose proof (HA R) as H. rewrite lookup_singleton in H.
      destruct (A !! R) as [[|f]|]; simpl in H; try done. exists f. split; [done|]. intros π0. by rewrite H.
    - intros R0 Hne. pose proof (HA R0) as H. rewrite lookup_singleton_ne in H by done. by destruct (A !! R0).
  Qed.

  (** Pointwise: [R'] is [σ_out(A_b)]'s one region, its family [L'] exactly
      at [π ++ paths(τ)]; every other region has no entry. *)
  Theorem boot_aenv A :
    R ≠ R' → Θ !! R = Some τ → StartedOnly DD Θ R L A →
    (∀ R0, R0 ≠ R' → sa A !! R0 = None) ∧ sa A !! R' = Some (Started (sl_tgt L R L' R' π A)) ∧
    ∀ π0 La, sl_tgt L R L' R' π A π0 = Some La ↔ La = L' ∧ ∃ πc, PathOf DD τ πc ∧ π0 = π ++ πc.
  Proof.
    intros HRR HΘ HA. destruct (StartedOnly_lookup A HA HΘ) as ((f & HAR & Hf) & Hoth). split_and!.
    - intros R0 Hne. unfold sl_aenv. rewrite lookup_insert_ne by done.
      destruct (decide (R0 = R)) as [->|HR0]; [by rewrite lookup_delete|]. rewrite lookup_delete_ne by done.
      by apply Hoth.
    - unfold sl_aenv. by rewrite lookup_insert.
    - intros π0 La. unfold sl_tgt. destruct (strip_prefix π π0) as [q0|] eqn:Hs.
      + apply strip_prefix_Some in Hs as ->. rewrite HAR, <-Hf. unfold fam_const.
        destruct (decide (PathOf DD τ q0)) as [Hp|Hp]; simpl.
        * unfold sl_atom. rewrite decide_True by done. split; [intros [= <-]; eauto|intros [-> _]; done].
        * split; [done|]. intros (_ & πc & Hpc & Heq). apply app_inv_head in Heq as ->. done.
      + rewrite (Hoth R') by done. split; [done|]. intros (_ & πc & _ & ->). by rewrite strip_prefix_app in Hs.
  Qed.

  (** What [σ_out(A_b)] observes: [L'] at the output family's positions,
      and nothing elsewhere — neither a location nor [φ]. *)
  Theorem boot_obs A τR' :
    R ≠ R' → Θ !! R = Some τ → Θ !! R' = Some τR' → TypeAt DD τR' π τ → StartedOnly DD Θ R L A →
    ∀ R0 π0 o, Observe DD Θ (sa A) R0 π0 o ↔
      R0 = R' ∧ (∃ πc, PathOf DD τ πc ∧ π0 = π ++ πc) ∧ o = OLoc (MkLoc L' (MkPos R' π0)).
  Proof.
    intros HRR HΘ HΘ' HT HA. destruct (boot_aenv A HRR HΘ HA) as (Hoth & HR' & Hf). intros R0 π0 o. split.
    - intros (τ0 & HΘ0 & Hp & Ho). destruct (decide (R0 = R')) as [->|Hne].
      + rewrite HR' in Ho. destruct Ho as [[[=] _]|(g & La & [= <-] & Hg & ->)].
        apply Hf in Hg as [-> Hc]. split_and!; done.
      + rewrite (Hoth R0 Hne) in Ho. by destruct Ho as [[? _]|(? & ? & ? & _)].
    - intros (-> & (πc & Hpc & ->) & ->). exists τR'. split_and!; [done|by eapply PathOf_app|].
      right. exists (sl_tgt L R L' R' π A), L'. split_and!; [done| |done]. apply Hf. eauto.
  Qed.

  Corollary boot_obs_undef A τR' R0 π0 :
    R ≠ R' → Θ !! R = Some τ → Θ !! R' = Some τR' → TypeAt DD τR' π τ → StartedOnly DD Θ R L A →
    (R0 ≠ R' ∨ ¬ ∃ πc, PathOf DD τ πc ∧ π0 = π ++ πc) → ∀ o, ¬ Observe DD Θ (sa A) R0 π0 o.
  Proof.
    intros HRR HΘ HΘ' HT HA Hn o Ho. apply (boot_obs A τR' HRR HΘ HΘ' HT HA) in Ho as (-> & Hc & _).
    destruct Hn as [Hn|Hn]; by apply Hn.
  Qed.

  (** [σ_out] of the seed is the output family. *)
  Theorem boot_pending N0 :
    SeedSet DD Θ R L N0 → Θ !! R = Some τ →
    ∀ x, x ∈ sl_locset L R L' R' π N0 ↔ OutFam DD (MkLoc L' (MkPos R' π)) τ x.
  Proof.
    intros HN HΘ x. unfold sl_locset. rewrite elem_of_map. split.
    - intros (y & -> & Hy). apply HN in Hy as (π0 & (τ0 & HΘ0 & Hp) & ->). rewrite HΘ in HΘ0. injection HΘ0 as <-.
      exists π0. split; [done|]. rewrite lsl_MkLoc. simpl. rewrite sp_R, sa_R, decide_True by done. done.
    - intros (πc & Hp & ->). exists (MkLoc L (MkPos R πc)). split.
      + rewrite lsl_MkLoc. simpl. rewrite sp_R, sa_R, decide_True by done. done.
      + apply HN. exists πc. split; [|done]. by exists τ.
  Qed.
End boot.

(** ** The census on a call's carried body *)

Lemma le_source_names le l : le_source le = Some l → NAtom (loc_atom l) ∈ locexpr_names le.
Proof.
  destruct le; simpl; intros [= <-]; unfold lty_names, loc_names; set_solver.
Qed.

Section core.
  Context (DD : Decls) (FD : list FunDecl) (Θ : Theta) (lout : Loc) (τ τro : Ty) (Cc : CEnv) (e2 : Expr).
  Context (HR : Θ !! pos_region (loc_pos lout) = Some τro) (HT : TypeAt DD τro (pos_path (loc_pos lout)) τ).

  (** Lean's census set at a call: the output family, and every location on
      an atom the carried body binds. *)
  Definition CallG (x : Loc) : Prop := OutFam DD lout τ x ∨ NAtom (loc_atom x) ∈ expr_binders e2.
  (** The keys: on a bound atom. *)
  Definition CallGK (x : Loc) : Prop := NAtom (loc_atom x) ∈ expr_binders e2.
  (** The proper part: a non-root member of the output family, or on a bound atom. *)
  Definition CallGP (x : Loc) : Prop :=
    (∃ πc, PathOf DD τ πc ∧ πc ≠ [] ∧ x = MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc)) ∨
    NAtom (loc_atom x) ∈ expr_binders e2.

  (** Descendant closure, at every extension of [Θ] (a local region's
      [Θ[R ↦ τ_R]] included): [ρ_out]'s region is in [dom Θ], so every
      extension reads it at [τ_ro]. *)
  Lemma outfam_extend Θ' a ρ τR τρ π0 :
    Θ ⊆ Θ' → OutFam DD lout τ (MkLoc a ρ) → Θ' !! pos_region ρ = Some τR →
    TypeAt DD τR (pos_path ρ) τρ → PathOf DD τρ π0 →
    ∃ πc, OutFam DD lout τ (MkLoc a ρ) ∧ PathOf DD τ (πc ++ π0) ∧ a = loc_atom lout ∧
      ρ = pos_extend (loc_pos lout) πc.
  Proof.
    intros HΘ (πc & Hpc & Heq) HR' HT' HP. injection Heq as -> ->.
    assert (τR = τro) as ->.
    { simpl in HR'. rewrite (lookup_weaken _ _ _ _ HR HΘ) in HR'. by injection HR' as <-. }
    simpl in HT'. destruct (TypeAt_app_inv _ _ _ _ HT') as (τ0 & H0 & H1).
    rewrite (TypeAt_functional _ _ _ _ H0 HT) in H1.
    exists πc. split_and!; [by exists πc|by eapply PathOf_app|done|done].
  Qed.

  Lemma callG_ext : GExt DD Θ CallG.
  Proof.
    intros Θ' a ρ τR τρ π0 HΘ [Ho|Hb] HR' HT' HP; [|by right].
    destruct (outfam_extend Θ' a ρ τR τρ π0 HΘ Ho HR' HT' HP) as (πc & _ & Hp & -> & ->).
    left. exists (πc ++ π0). split; [done|]. by rewrite pos_extend_app.
  Qed.

  Lemma callG_extP : GExtP DD Θ CallG CallGP.
  Proof.
    intros Θ' a ρ τR τρ π0 HΘ [Ho|Hb] HR' HT' HP Hne; [|by right].
    destruct (outfam_extend Θ' a ρ τR τρ π0 HΘ Ho HR' HT' HP) as (πc & _ & Hp & -> & ->).
    left. exists (πc ++ π0). split_and!; [done| |by rewrite pos_extend_app].
    intros Happ. apply Hne. by apply app_eq_nil in Happ as [_ ->].
  Qed.

  Context (Hfr : ∀ n, n ∈ expr_binders e2 → n ∉ cenv_names Cc).
  Context (Hlink : ¬ InFieldLinks Cc lout)
    (Hlinks : ∀ πc, PathOf DD τ πc → πc ≠ [] →
       ¬ InFieldLinks Cc (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc)) ∧
       ¬ InSources Cc (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc))).

  (** No member of [G] is a field link of [C_c]: T-App's root and
      descendant field-link premises, and freshness for the bound atoms. *)
  Lemma callG_nolink : GNoLink CallG Cc.
  Proof.
    intros k [(πc & Hp & ->)|Hb] (l' & K & j & t & Hk).
    - destruct πc as [|κ πc].
      + apply Hlink. rewrite pos_extend_nil in Hk.
        replace (MkLoc (loc_atom lout) (loc_pos lout)) with lout in Hk by (by destruct lout). by exists l', K, j, t.
      + apply (proj1 (Hlinks (κ :: πc) Hp ltac:(done))). by exists l', K, j, t.
    - apply (Hfr _ Hb). apply elem_of_cenv_names. exists k, (LAdvField l' K j t). split; [done|left].
      unfold loc_names. by left.
  Qed.

  (** No proper extension of a member of [G] is a source of [C_c]: T-App's
      descendant source premise, and freshness for the bound atoms. *)
  Lemma callG_nosrc : GNoSrc DD Θ CallG Cc.
  Proof.
    intros Θ' a ρ τR τρ π0 HΘ [Ho|Hb] HR' HT' HP Hne (l1 & le & Hl1 & Hs).
    - destruct (outfam_extend Θ' a ρ τR τρ π0 HΘ Ho HR' HT' HP) as (πc & _ & Hp & -> & ->).
      rewrite pos_extend_app in Hs. apply (proj2 (Hlinks (πc ++ π0) Hp ltac:(by intros [_ ->]%app_eq_nil))).
      by exists l1, le.
    - apply (Hfr _ Hb). apply elem_of_cenv_names. exists l1, le. split; [done|right].
      by apply (le_source_names le (MkLoc a (pos_extend ρ π0))).
  Qed.

  Context (Hwf : WfDecl DD).

  (** The census on a tree concluding at the call's normalized state:
      [C_c]'s restrictions at every node, and every consumed location a
      proper member of the output family or on a bound atom. *)
  Theorem call_census_core D3 Γ0 Σ0 As Ns τl Ωo :
    TValid DD FD D3 → ClauseComplete D3 →
    tconcl D3 = JExp (MkEJ Θ (MkTyCtx Γ0 Σ0 ∅) (MkAlCtx As Ns ∅) e2 τl Ωo) →
    (∀ R0 π0 l, Observe DD Θ As R0 π0 (OLoc l) → OutFam DD lout τ l) →
    (∀ x, x ∈ Ns → OutFam DD lout τ x) →
    CRootOK DD Cc D3 ∧ ∀ x, x ∈ consumed D3 → CallGP x.
  Proof.
    intros Hv Hcc Hc HA HN.
    destruct (census DD FD Θ CallG CallGK CallGP Cc Hwf callG_ext callG_extP callG_nolink callG_nosrc D3 Hv Hcc)
      as (_ & Hcons & Hr).
    - rewrite Hc. simpl. split_and!.
      + done.
      + intros a ρ Ha. split; [by right|done].
      + split; intros k le; by rewrite lookup_empty.
      + intros k le. by rewrite lookup_empty.
      + split; [intros x Hx; left; by apply HN|intros R0 π0 l Hl; left; by eapply HA].
    - split; [done|]. intros x Hx. destruct (Hcons x Hx) as [_ [Hk|Hp]]; [by right|done].
  Qed.
End core.

(** ** The bound atoms of the location-substituted body *)

Lemma ls_loc_atom_not_root σ l : loc_atom l ∉ (ls_roots σ).*1 → loc_atom (ls_loc σ l) = loc_atom l.
Proof. intros Ha. unfold ls_loc. destruct (ls_pos σ _); simpl; [by apply ls_atom_not_root|done]. Qed.

(** [ls_expr] keeps every binder, the atoms outside [σ]'s root atoms. *)
Lemma binders_ls σ :
  (∀ e n, (∀ a, NAtom a ∈ expr_binders e → a ∉ (ls_roots σ).*1) →
     n ∈ expr_binders (ls_expr σ e) → n ∈ expr_binders e) ∧
  (∀ p n, (∀ a, NAtom a ∈ pat_binders_names p → a ∉ (ls_roots σ).*1) →
     n ∈ pat_binders_names (ls_pat σ p) → n ∈ pat_binders_names p).
Proof.
  apply (Expr_mutind
    (λ e, ∀ n, (∀ a, NAtom a ∈ expr_binders e → a ∉ (ls_roots σ).*1) →
       n ∈ expr_binders (ls_expr σ e) → n ∈ expr_binders e)
    (λ p, ∀ n, (∀ a, NAtom a ∈ pat_binders_names p → a ∉ (ls_roots σ).*1) →
       n ∈ pat_binders_names (ls_pat σ p) → n ∈ pat_binders_names p)); simpl; try done.
  - intros y t e1 e2 IH1 IH2 n Hr Hn. apply elem_of_cons in Hn as [->|Hn]; [by left|right].
    apply elem_of_app in Hn as [Hn|Hn]; apply elem_of_app.
    + left. apply IH1; [|done]. intros a Ha. apply Hr. right. apply elem_of_app. by left.
    + right. apply IH2; [|done]. intros a Ha. apply Hr. right. apply elem_of_app. by right.
  - intros l le e IH n Hr Hn. apply elem_of_cons in Hn as [->|Hn].
    + rewrite ls_loc_atom_not_root; [by left|]. apply Hr. by left.
    + right. apply IH; [|done]. intros a Ha. apply Hr. by right.
  - intros R τ e IH n Hr Hn. apply elem_of_cons in Hn as [->|Hn]; [by left|right].
    apply IH; [|done]. intros a Ha. apply Hr. by right.
  - intros v pats IH n Hr Hn. induction IH as [|p ps Hp _ IHps]; simpl in *; [done|].
    apply elem_of_app in Hn as [Hn|Hn]; apply elem_of_app.
    + left. apply Hp; [|done]. intros a Ha. apply Hr. apply elem_of_app. by left.
    + right. apply IHps; [|done]. intros a Ha. apply Hr. apply elem_of_app. by right.
  - intros K bs e IH n Hr Hn. apply elem_of_app in Hn as [Hn|Hn]; apply elem_of_app.
    + left. apply elem_of_mjoin_fmap in Hn as (b1 & Hb1 & Hn). apply elem_of_list_fmap in Hb1 as (b0 & -> & Hb0).
      apply elem_of_mjoin_fmap. exists b0. split; [done|]. simpl in Hn.
      apply elem_of_cons in Hn as [->|Hn]; [by left|]. apply elem_of_list_singleton in Hn as ->.
      cbn [ls_lty lty_loc]. rewrite ls_loc_atom_not_root; [by right; left|].
      apply Hr. apply elem_of_app. left. apply elem_of_mjoin_fmap. exists b0. split; [done|]. by right; left.
    + right. apply IH; [|done]. intros a Ha. apply Hr. apply elem_of_app. by right.
Qed.

(** ** The synthesized state at D-App, normalized *)

(** [call_stage_dapp]'s [D₃], with the facts its existentials hide made
    explicit: [A_s = σ_out(A_b)] for T-FunctionDef's bootstrap [A_b]
    ([StartedOnly]), observing exactly the embedded output family (every
    other observation undefined); [N_s = σ_out(N_b)] the output family;
    [U = ∅], [C = ∅]; the outputs [σ_out(A_b')] (the same observations),
    [∅] and [{L_out'^{ρ_out}}]. *)
Theorem dapp_state DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
  FunctionLookup FD fn ts xs e → SchemeForm ts → length locs = length (sch_args ts) + 1 →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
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
  let lout := lty_loc t in let τ := lty_ty (sch_res ts) in
  let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
  ∃ k A2 N0 Ω2,
    kf = [k] ∧
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    let σ := dapp_sigma ts locs in
    let D3 := rl_tree (par_loc σ (res_region ts) R') (sl_tree (res_atom ts) (res_region ts) L' R' π t') in
    let Ωin := sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A2 N0 ∅) in
    let Ωout := sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2 in
    TValid DD FD D3 ∧ ClauseComplete D3 ∧
    tconcl D3 = JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd))) ∅)
      Ωin (dapp_stage2 ts locs e1) (MkLTy τ lout) Ωout) ∧
    (* the input state *)
    StartedOnly DD Θ (res_region ts) (res_atom ts) A2 ∧
    ac_A Ωin = sl_aenv (res_atom ts) (res_region ts) L' R' π A2 ∧
    (∀ R0 π0 o, Observe DD Θ (ac_A Ωin) R0 π0 o ↔
       R0 = R' ∧ (∃ πc, PathOf DD τ πc ∧ π0 = π ++ πc) ∧ o = OLoc (MkLoc L' (MkPos R' π0))) ∧
    (∀ x, x ∈ ac_N Ωin ↔ OutFam DD lout τ x) ∧ ac_U Ωin = ∅ ∧
    (* the outputs *)
    (∀ R0 π0 o, Observe DD Θ (ac_A Ωout) R0 π0 o ↔
       R0 = R' ∧ (∃ πc, PathOf DD τ πc ∧ π0 = π ++ πc) ∧ o = OLoc (MkLoc L' (MkPos R' π0))) ∧
    ac_N Ωout = ∅ ∧ ac_U Ωout = {[lout]}.
Proof.
  intros Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf lout τ L' R' π. subst lout τ L' R' π.
  destruct (call_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf)
    as (Hts0 & Hty & Hlo & k & A2 & N0 & Ω2 & HNb & Hkf & Hfts & Hfxs & Hfbody & H).
  cbv zeta in H.
  destruct H as (_ & _ & _ & HA2 & HN0 & HAo & HNo & HUo & _ & _ & _ & _ & HD3v & HD3cc & HD3c).
  (* the regions and types *)
  destruct Ωc as [Ac' Nc' Uc']. pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hr & _).
  simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & _ & (τro & HR' & HT') & _).
  rewrite Hty in HT'.
  destruct (Hadq fd Hfd) as [_ HΘR]. rewrite Hfts in HΘR.
  destruct HSF as (_ & _ & (q & Hq & Hres)).
  assert (HRR : res_region ts ≠ pos_region (loc_pos (lty_loc t))).
  { destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
    destruct (call_separation FD E fn locs vs Lb Rb Θ S M sup i fd (lty_loc t) Hsb Hi Hpk ltac:(by eapply elem_of_list_lookup_2))
      as (HR'q & _). rewrite Hfts in HR'q. intros Heq. apply HR'q. rewrite <-Heq, Hres. simpl.
    apply elem_of_list_fmap. exists q. split; [done|]. by eapply elem_of_list_lookup_2. }
  assert (Hout : ls_loc (sl_sigma (res_atom ts) (res_region ts) (loc_atom (lty_loc t)) (pos_region (loc_pos (lty_loc t)))
                   (pos_path (loc_pos (lty_loc t)))) (lty_loc (sch_res ts)) = lty_loc t).
  { rewrite lsl_sl. unfold sl_loc, sl_atom, sl_pos. rewrite !decide_True by done. rewrite Hres. simpl.
    rewrite app_nil_r. by destruct (lty_loc t) as [? []]. }
  assert (HAo2 : StartedOnly DD Θ (res_region ts) (res_atom ts) (ac_A Ω2))
    by (eapply StartedOnly_closed; [exact HA2|by symmetry]).
  exists k, A2, N0, Ω2. split; [done|]. cbv zeta. split_and!.
  - done.
  - done.
  - rewrite HD3c. reflexivity.
  - done.
  - done.
  - exact (boot_obs DD Θ _ _ _ _ _ _ A2 τro HRR HΘR HR' HT' HA2).
  - intros x. cbn [sl_alctx ac_N]. rewrite (boot_pending DD Θ _ _ _ _ _ _ N0 HN0 HΘR x).
    by destruct (lty_loc t) as [? []].
  - cbn [sl_alctx ac_U]. apply sl_locset_empty.
  - exact (boot_obs DD Θ _ _ _ _ _ _ (ac_A Ω2) τro HRR HΘR HR' HT' HAo2).
  - cbn [sl_alctx ac_N]. rewrite HNo. apply sl_locset_empty.
  - cbn [sl_alctx ac_U]. rewrite HUo, sl_locset_singleton. by rewrite Hout.
Qed.

(** ** The census on [D₃] *)

(** On the exact tree [reconstruct_dapp] weakens: [C_c]'s restrictions at
    every node ([CRootOK]), every consumed location a proper member of the
    output family or on an atom the carried body binds, and the output
    location itself never consumed. The census's hypotheses are derived:
    descendant closure from T-App's positional type, field links and
    sources from T-App's premises and the binders' freshness for [C_c],
    the initial invariant from [dapp_state]. *)
Theorem dapp_census DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
  FunctionLookup FD fn ts xs e → SchemeForm ts → length locs = length (sch_args ts) + 1 →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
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
  WfDecl DD →
  (∀ n, n ∈ expr_binders (dapp_stage2 ts locs e1) → n ∉ cenv_names Cc) →
  let lout := lty_loc t in let τ := lty_ty (sch_res ts) in
  ∃ k,
    kf = [k] ∧
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
    let D3 := rl_tree (par_loc (dapp_sigma ts locs) (res_region ts) R') (sl_tree (res_atom ts) (res_region ts) L' R' π t') in
    CRootOK DD Cc D3 ∧
    (∀ x, x ∈ consumed D3 → CallGP DD lout τ (dapp_stage2 ts locs e1) x) ∧
    lout ∉ consumed D3.
Proof.
  intros Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf Hwf Hfrc lout τ. subst lout τ.
  destruct (call_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf)
    as (Hts0 & Hty & Hlo & _ & _ & _ & _ & _ & _ & Hfts & _).
  destruct (dapp_state DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf) as (k & A2 & N0 & Ω2 & Hkf & H).
  cbv zeta in H. destruct H as (Hv & Hcc & Hc & _ & _ & Hobs & HN & _).
  destruct Ωc as [Ac' Nc' Uc']. pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hr & _).
  simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & _ & (τro & HR' & HT') & _ & Hlink & _ & Hlinks & _).
  rewrite Hty in HT', Hlinks.
  exists k. split; [done|]. cbv zeta.
  destruct (call_census_core DD FD Θ (lty_loc t) (lty_ty (sch_res ts)) τro Cc (dapp_stage2 ts locs e1) HR' HT' Hfrc
    Hlink (λ πc Hp Hne, conj (proj1 (Hlinks πc Hp Hne)) (proj1 (proj2 (Hlinks πc Hp Hne)))) Hwf _ _ _ _ _ _ _ Hv Hcc Hc)
    as [Hroot Hconsd].
  - intros R0 π0 l Hl. apply Hobs in Hl as (-> & (πc & Hp & ->) & Ho). injection Ho as ->. by exists πc.
  - intros x Hx. by apply HN.
  - split_and!; [done|done|]. intros Hin. destruct (Hconsd _ Hin) as [(πc & _ & Hne & Heq)|Hb].
    + destruct (lty_loc t) as [a [r p]]. injection Heq as Heq. apply Hne.
      apply (f_equal length) in Heq. rewrite length_app in Heq. destruct πc; [done|simpl in Heq; lia].
    + (* the output atom is no binder: a supply atom, and the supply avoids it *)
      destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
      destruct (call_separation FD E fn locs vs Lb Rb Θ S M sup i fd (lty_loc t) Hsb Hi Hpk
        ltac:(by eapply elem_of_list_lookup_2)) as (_ & _ & _ & HL'). apply HL'.
      rewrite <-(freshen_binders _ _ _ Hfr). apply (proj1 (binders_ls (dapp_sigma ts locs)) e1); [|exact Hb].
      intros a Ha Hq. rewrite (freshen_binders _ _ _ Hfr) in Ha. simpl in Hq.
      apply elem_of_list_fmap in Hq as (q & -> & Hq).
      apply (qname_not_sup Θ S M E (EApp fn locs vs) FD sup fd ts (NAtom q.1) Hpk Hfd Hfts); [|exact Ha].
      exists q. split; [done|by left].
Qed.

(** ** The U obligation *)

(** The binders' freshness for [U_c] keeps every member of [U_c] off the
    bound atoms. *)
Lemma U_not_bound e2 (Uc : LocSet) :
  (∀ n, n ∈ expr_binders e2 → n ∉ locset_names Uc) → ∀ l, l ∈ Uc → NAtom (loc_atom l) ∉ expr_binders e2.
Proof.
  intros Hfr l Hl Hb. apply (Hfr _ Hb). apply elem_of_locset_names. exists l. split; [done|]. by left.
Qed.

(** lem:weaken-u's disjointness at D-App, reduced: given the census's
    conclusion and the binders' freshness for [U_c], it is exactly that
    [U_c] holds no proper member of the output family — lem:call-disjoint's
    conclusion (the output location itself is never consumed,
    [dapp_census]). *)
Lemma call_U_reduce DD lout τ e2 (Uc : LocSet) (D : rtree TLabel) :
  (∀ x, x ∈ consumed D → CallGP DD lout τ e2 x) →
  (∀ n, n ∈ expr_binders e2 → n ∉ locset_names Uc) →
  (∀ πc, PathOf DD τ πc → πc ≠ [] → MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc) ∉ Uc) →
  ∀ l, l ∈ Uc → l ∉ consumed D.
Proof.
  intros Hc Hfr Hcd l Hl Hin. destruct (Hc l Hin) as [(πc & Hp & Hne & ->)|Hb].
  - by apply (Hcd πc Hp Hne).
  - by apply (U_not_bound e2 Uc Hfr l Hl).
Qed.

(** ** Reconstruction with the census discharged *)

(** [reconstruct_dapp]'s retained premises discharged: [CRootOK C_c D₃]
    by the census, and [U_c ∩ consumed(D₃) = ∅] by the census and the
    binders' freshness, from one remaining hypothesis — [U_c] holds no
    proper member of the output family ([Hcd], lem:call-disjoint's
    conclusion at the call, proved in [Results/CallDisjoint.v] and supplied
    by [Results/DAppDisjoint.v]; read at the enclosing derivation it needs
    that derivation's output [U] at empty paths). The
    output location itself needs no hypothesis. *)
Theorem reconstruct_dapp_census DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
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
  WfDecl DD → LocsIn Γc Σc →
  (∀ n, n ∈ expr_binders (dapp_stage2 ts locs e1) →
     n ∉ locset_names Σc ∧ n ∉ cenv_names Cc ∧ n ∉ locset_names Uc) →
  (* the output-family exclusion (lem:call-disjoint's conclusion) *)
  (∀ πc, PathOf DD (lty_ty (sch_res ts)) πc → πc ≠ [] →
     MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc) ∉ Uc) →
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
  intros Hfl HSF Hll Hcons Hpk Hfr Hθ Happ Hsb Hok Hadq Hfd Hname Hvf Hccf Hwf HLc Hbfr Hcd lout σ. subst lout σ.
  destruct (reconstruct_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Hθ Happ Hsb Hok Hadq Hfd Hname Hvf Hccf HLc Hbfr) as (k & A2 & N0 & Ω2 & Hkf & H).
  cbv zeta in H. destruct H as (HU & HA & Himp).
  destruct (dapp_census DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf Hwf (λ n Hn, proj1 (proj2 (Hbfr n Hn))))
    as (k' & Hkf' & H'). rewrite Hkf in Hkf'. injection Hkf' as <-. cbv zeta in H'. destruct H' as (Hroot & Hconsd & _).
  exists k, A2, N0, Ω2. split; [done|]. cbv zeta. split_and!; [done|done| | |].
  all: refine (_ (Himp _ Hroot)); [intros (? & ? & ?); done|].
  all: eapply call_U_reduce; [exact Hconsd| |exact Hcd]; intros n Hn; exact (proj2 (proj2 (Hbfr n Hn))).
Qed.

(** ** Configuration-side freshness *)

Lemma NVar_not_loc_names x l : NVar x ∉ loc_names l.
Proof.
  unfold loc_names, pos_names. intros H. apply elem_of_cons in H as [H|H]; [done|].
  apply elem_of_cons in H as [H|H]; [done|]. by apply elem_of_nil in H.
Qed.

Lemma NVar_not_locset_names x X : NVar x ∉ locset_names X.
Proof. intros (l & _ & Hl)%elem_of_locset_names. by apply (NVar_not_loc_names x l). Qed.

Lemma NVar_not_cenv_names x C : NVar x ∉ cenv_names C.
Proof.
  intros (l & le & _ & [Hl|Hl])%elem_of_cenv_names; [by apply (NVar_not_loc_names x l)|].
  destruct le as [R τ|l' K|t'|l' K j t']; cbn [locexpr_names lty_names] in Hl.
  - apply elem_of_list_singleton in Hl. done.
  - by apply (NVar_not_loc_names x l').
  - by apply (NVar_not_loc_names x (lty_loc t')).
  - apply elem_of_app in Hl as [Hl|Hl]; [by apply (NVar_not_loc_names x l')|by apply (NVar_not_loc_names x (lty_loc t'))].
Qed.

(** The binders of the location-substituted body avoid the caller's [Σ],
    [C] and [U]: they are the step's supply (the scheme's quantifier atoms
    never among them), fresh for the transition, and a grounded
    configuration names nothing outside it; a variable names no location. *)
Theorem dapp_binders_fresh DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e sup e1 :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  FunctionLookup FD fn ts xs e → FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
  ∀ Ω0, AlCtxEq Ω0 Ω → ∀ n, n ∈ expr_binders (dapp_stage2 ts locs e1) →
    n ∉ locset_names (tc_S G) ∧ n ∉ cenv_names (tc_C G) ∧ n ∉ locset_names (ac_U Ω0).
Proof.
  intros (_ & _ & _ & _ & _ & Hgr & _) (fd & Hfd & _ & Hts & _ & _ & _) Hpk Hfr Ω0 (_ & _ & HU) n Hn.
  rewrite HU.
  assert (Hn1 : n ∈ sup).
  { rewrite <-(freshen_binders _ _ _ Hfr). apply (proj1 (binders_ls (dapp_sigma ts locs)) e1); [|exact Hn].
    intros a Ha Hq. rewrite (freshen_binders _ _ _ Hfr) in Ha. simpl in Hq.
    apply elem_of_list_fmap in Hq as (q & -> & Hq).
    apply (qname_not_sup Θ S M E (EApp fn locs vs) FD sup fd ts (NAtom q.1) Hpk Hfd Hts); [|exact Ha].
    exists q. split; [done|by left]. }
  destruct (decide (sort_of n = 2)) as [Hs|Hs].
  - destruct n as [a|r|x]; simpl in Hs; try done.
    split_and!; [apply NVar_not_locset_names|apply NVar_not_cenv_names|apply NVar_not_locset_names].
  - destruct Hpk as [_ Hpk]. rewrite Forall_forall in Hpk.
    destruct (grounded_transition_fresh Θ S M E (EApp fn locs vs) FD G Ω n Hgr (Hpk n Hn1) Hs)
      as (_ & H2 & H3 & _ & _ & H6).
    split_and!; [exact H2|exact H3|exact H6].
Qed.

(** ** At a configuration *)

(** lem:call-disjoint's hypotheses on the enclosing derivation — [⊢data],
    a valid clause-complete derivation, its output consumable set wholly at
    the empty path — hold of the configuration witness's root derivation:
    the invariant's [⊢data], the witness's tree, [CfgWFAt_clause_complete],
    and its being discharged outright (def:settled). [Hcd] below is that lemma's conclusion, read at this
    derivation and the redex's T-App node; [Results/DAppDisjoint.v] proves it
    there by lem:call-disjoint. *)
Lemma cfg_call_disjoint_hyp DD FD b Θ S M e τ t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' →
  WfDecl DD ∧ TValid DD FD t ∧ ClauseComplete t ∧ ∀ x, x ∈ ac_U Ω' → pos_path (loc_pos x) = [].
Proof.
  intros Hw. pose proof (CfgWFAt_clause_complete _ _ _ _ _ Hw) as Hcc.
  destruct Hw as (_ & Hv & _ & (_ & HU) & _ & _ & (_ & Hwf & _) & _). done.
Qed.

(** D-App reconstruction at a configuration witness ([CfgWFAt]) and the
    step's own data (the declaration, supply, Freshen output and argument
    substitution). Derived here: the redex's T-App node (lem:descent, at
    the root's [Θ], typing context and inputs up to [AlCtxEq]), its
    scheme form, arity and prefix consistency (T-App), [⊢data] (the
    invariant), [Γ_c = ∅] (so [Γ_c]'s range lies in [Σ_c]), single binding
    (the witness), and the binders' freshness ([dapp_binders_fresh]).
    Explicit, as hypotheses:
    - the function world: every declaration named [f] has a valid,
      clause-complete T-FunctionDef derivation at [Θ];
    - scheme agreement at [Θ];
    - [Hcd], lem:call-disjoint's conclusion at the redex's node: its input
      [U] holds no proper member of the node's output family. *)
Theorem reconstruct_dapp_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e sup e1 θ :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  FunctionLookup FD fn ts xs e → FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
  vec_subst xs vs = Some θ →
  (* the function world *)
  (∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (* scheme agreement *)
  (∀ fd, fd ∈ FD → SchemeAgree DD Θ (fd_scheme fd)) →
  (* the output-family exclusion at the redex's node (lem:call-disjoint's conclusion) *)
  (∀ ts0 xs0 ef0 ks Ω0 t0 Ωc,
     subtree_at t (ctx_addr E) =
       Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) →
     ∀ πc, PathOf DD (lty_ty (sch_res ts)) πc → πc ≠ [] →
       MkLoc (loc_atom (lty_loc t0)) (pos_extend (loc_pos (lty_loc t0)) πc) ∉ ac_U Ω0) →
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
  intros Hcfg Hfl Hpk Hfr Hθ Hok Hadq Hcd.
  pose proof Hcfg as (HG0 & Hv & Hc & _ & Hsb & _ & (_ & Hwf & _) & _).
  destruct (descent_node E t Θ G Ω (EApp fn locs vs) (MkLTy τr l) Ω' Hv Hc) as (k0 & Ω0 & t0 & Ωc & Hk & Hvk & Hck & HΩ & _).
  destruct (tinv_app _ _ _ _ _ _ _ _ _ Hvk Hck) as (ts0 & xs0 & ef0 & ks & -> & Hr & _).
  destruct G as [Γc Σc Cc]. destruct Ω0 as [A0 N0' U0]. destruct Ωc as [A0' N0'' U0'].
  pose proof Hr as Hr'. simpl in Hr'. destruct Hr' as (R1 & R2 & R3 & R4 & R5 & _).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ R1 Hfl) as (-> & -> & ->).
  pose proof Hfl as (fd & Hfd & Hname & Hts & Hxs & Hb & _).
  destruct (Hok fd Hfd Hname) as (Nb & kf & Hvf & Hccf).
  assert (Hll : length locs = length (sch_args ts) + 1) by lia.
  assert (HLc : LocsIn Γc Σc). { intros z s Hz. simpl in HG0. subst Γc. by rewrite lookup_empty in Hz. }
  pose proof (dapp_binders_fresh DD FD b Θ S M E fn locs vs τr t _ Ω l Ω' ts xs e sup e1 Hcfg Hfl Hpk Hfr
    (MkAlCtx A0 N0' U0) HΩ) as Hbfr. simpl in Hbfr.
  destruct (reconstruct_dapp_census DD FD Θ S M E fn locs vs ts xs e sup e1 θ (b_atom b) (b_reg b) ts xs e
    Γc Σc Cc A0 N0' U0 t0 (MkAlCtx A0' N0'' U0') ks fd Nb kf
    Hfl R2 Hll R5 Hpk Hfr Hθ Hvk Hsb Hok Hadq Hfd Hname Hvf Hccf Hwf HLc Hbfr (Hcd _ _ _ _ _ _ _ Hk))
    as (k & A2 & N0 & Ω2 & Hkf & H).
  exists ts, xs, e, ks, (MkAlCtx A0 N0' U0), t0, (MkAlCtx A0' N0'' U0'), fd, Nb, kf, k, A2, N0, Ω2.
  split_and!; try done.
Qed.

(** ** The names of small environments, by membership *)

Lemma locset_names_singleton n l : n ∈ locset_names {[l]} ↔ n ∈ loc_names l.
Proof.
  rewrite elem_of_locset_names. split; [intros (l' & ->%elem_of_singleton & H); done|intros H; exists l; set_solver].
Qed.

Lemma locset_names_empty n : n ∉ locset_names ∅.
Proof. rewrite elem_of_locset_names. intros (l & Hl & _). by apply elem_of_empty in Hl. Qed.

Lemma cenv_names_singleton n k le : n ∈ cenv_names {[k := le]} ↔ n ∈ loc_names k ∨ n ∈ locexpr_names le.
Proof.
  rewrite elem_of_cenv_names. split.
  - intros (l & le' & Hl & H). apply lookup_singleton_Some in Hl as [<- <-]. done.
  - intros H. exists k, le. split; [apply lookup_singleton|done].
Qed.
