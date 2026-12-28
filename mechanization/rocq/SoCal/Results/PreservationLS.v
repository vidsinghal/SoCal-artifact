(** * lem:preservation-ls at a general rooted D_step

    Lean [Results/PreservationLS.lean] ([lem_preservation_ls],
    [lem_preservation_ls_package]). Lean imports [PreservationCA] for its
    adequacy-transport helpers ([Expr.adeq_mapPos], [Adequate.reduct]),
    not for D-Case preservation.

    The contract is [PresHyps] (lem:preservation-lv's), at a D_step deriving
    [letloc L^{R.ε} = start R τ in e], rooted in a D_root of
    [E_out[letloc …]] through an explicit D₀, a finite inert set [Q] and an
    address. [Γ] is arbitrary and [Q] may be nonempty. No configuration is
    assumed. The statement's two target conditions are explicit
    hypotheses: no member of [N_tgt] is built on [L] or on [L_f].

    The step is the actual D-LetLoc-Start contraction: its fresh atom
    [L_f], its own zero cursor [c] (the step's [IsZeroCursor] witness, not
    the computed one), and its exact lexical reduct [atom_rename L L_f e].
    The reduct is lem:rename-atom's textual image [am_expr (repl L L_f) e]
    ([SoCal.Results.LSBridge.ls_textual]).

    - [ls_inversion]: T-LetLoc-Start, its continuation premise at
      [C[L^{R.ε} ↦ start R τ]], [A[R ↦ L]] and [N ∪ L's family].
    - [ls_typing]: lem:rename-atom on the continuation at its own
      components. [L_f]'s freshness comes from the step and
      lem:env-in-config, and the binder exclusion from the redex's binder
      discipline.
    - [lem_preservation_ls]: the complete package. The runtime map gains
      the fresh root binding, and every store clause holds at the new state
      ([SoCal.Results.StoreStart]).
    - [lem_preservation_ls_package]: the existential form.
    - [cfg_ls_hyps], [ls_package_cfg]: at a configuration whose focus is a
      D-LetLoc-Start redex, the [Q = ∅] instance. There the two target
      conditions are derived: [L] by [bound_not_pending], [L_f] by
      lem:output-atoms and freshness. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic
  Rename Results.Rename Results.Adequacy StoreWF Results.StoreWF Alloc Resolve Results.Resolve Results.CfgClause
  Results.Descent Results.Inversion Results.StepReady Results.ReductSingly Results.DAppCfg Results.DAppReduct Package
  Results.DAppPackage Results.Restriction Results.InertRestore Results.Rooted Results.UnkeyedPending
  Results.PendingPaths Results.TsFacts Results.ApRooted Prepare Results.Prepare Results.PendingOut
  Results.PreservationLV AtomMap Results.AtomMap Results.AtomEquiv Results.SubstBridge Results.RenameAtom
  Results.EnvInConfig Results.LSBridge Results.ScopeTransport Results.ReductAdequacy Results.ReductScope
  Results.WorldWeaken Results.StrengthenRegion Results.BinderScope Results.MapFresh Results.StoreStart
  Results.PreservationLR.

(** ** Inversion at the redex *)

Theorem ls_inversion DD FD Dstep Θ Γ Σ C A N U L R τ e τ̂ Ωo :
  TValid DD FD Dstep →
  tconcl Dstep = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂ Ωo) →
  ∃ k Ak Nk Ok,
    Dstep = RNode (MkTLabel RStart (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U)
      (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂ Ωo))) [k] ∧
    TValid DD FD k ∧
    tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ (<[MkLoc L (MkPos R []) := LStart R τ]> C)) (MkAlCtx Ak Nk U) e τ̂ Ok) ∧
    A !! R = Some Unstarted ∧ Θ !! R = Some τ ∧ AEnvEq Ak (<[R := Started (fam_const DD τ L)]> A) ∧
    (∀ x, x ∈ Nk ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc L (MkPos R π)) ∧ AlCtxEq Ωo Ok ∧
    FreshCtx (NAtom L) (MkTyCtx Γ Σ C) (MkAlCtx A N U) ∧ MkLoc L (MkPos R []) ∉ ac_N Ωo ∧
    lty_loc τ̂ ≠ MkLoc L (MkPos R []).
Proof.
  intros Hv Hc. destruct (tinv_start (DD := DD) (FD := FD) Dstep Θ Γ Σ C A N U _ R τ e τ̂ Ωo Hv Hc)
    as (k & -> & Hr & Hvk & Hp).
  apply ExpPrem_inv in Hp as (G' & Ak & Nk & Uk & Ok & Hck & <- & HAk & HNk & <- & HOk).
  destruct Hr as (_ & Hphi & HΘ & Hfr & HNo & Hres). apply Observe_phi_iff in Hphi as [HRu _].
  cbn [loc_atom] in HAk. destruct (a_start DD Θ A R L) as [A1|] eqn:E; [|done]. simpl in HAk.
  apply a_start_Some in E as (τR & HτR & ->). rewrite HΘ in HτR. injection HτR as <-.
  exists k, Ak, Nk, Ok. split_and!; try done.
Qed.

(** ** The continuation's names, and its freshness for [L_f] *)

Lemma ls_static_fresh DD Θ Γ Σ C A N U L R τ Ak Nk Lf :
  ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf) → Lf ≠ L →
  AEnvEq Ak (<[R := Started (fam_const DD τ L)]> A) →
  (∀ x, x ∈ Nk ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc L (MkPos R π)) →
  ¬ StaticOcc (MkTyCtx Γ Σ (<[MkLoc L (MkPos R []) := LStart R τ]> C)) (MkAlCtx Ak Nk U) (NAtom Lf).
Proof.
  intros HS Hne HAk HNk [H|[H|[H|[H|[H|H]]]]]; simpl in H.
  - apply HS. by left.
  - apply HS. by right; left.
  - apply cenv_names_insert in H as [H|[H|H]].
    + unfold loc_names in H. simpl in H. set_solver.
    + simpl in H. set_solver.
    + apply HS. by right; right; left.
  - apply (AEnvOcc_proper _ _ _ HAk) in H as (R' & s & HR' & Ho).
    destruct (decide (R' = R)) as [->|HR].
    + rewrite lookup_insert in HR'. injection HR' as <-. destruct Ho as [[=]|(π & a & Ha & [= ->])].
      unfold fam_const in Ha. case_decide; [|done]. injection Ha as ->. done.
    + rewrite lookup_insert_ne in HR' by congruence. apply HS. do 3 right. left. by exists R', s.
  - apply elem_of_locset_names in H as (x & Hx & Hn). apply HNk in Hx as [Hx|(π & _ & ->)].
    + apply HS. do 4 right. left. apply elem_of_locset_names. by exists x.
    + unfold loc_names in Hn. simpl in Hn. set_solver.
  - apply HS. by do 5 right.
Qed.

(** The renamed pending set: [N ∪ L_f]'s family. *)
Lemma ls_family_ren DD Θ N R L Lf Nk :
  NAtom L ∉ locset_names N →
  (∀ x, x ∈ Nk ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc L (MkPos R π)) →
  ∀ x, x ∈ am_locset (repl L Lf) Nk ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc Lf (MkPos R π).
Proof.
  intros HN HNk x. rewrite elem_of_am_locset. split.
  - intros (y & -> & Hy). apply HNk in Hy as [Hy|(π & Hp & ->)].
    + left. rewrite am_loc_fix; [done|]. intros Ha. apply HN. apply elem_of_locset_names. exists y.
      split; [done|]. unfold loc_names. rewrite Ha. set_solver.
    + right. exists π. split; [done|]. unfold am_loc, repl. simpl. by rewrite decide_True.
  - intros [Hx|(π & Hp & ->)].
    + exists x. split; [|apply HNk; by left]. symmetry. apply am_loc_fix. intros Ha. apply HN.
      apply elem_of_locset_names. exists x. split; [done|]. unfold loc_names. rewrite Ha. set_solver.
    + exists (MkLoc L (MkPos R π)). split; [unfold am_loc, repl; simpl; by rewrite decide_True|]. apply HNk. right. by exists π.
Qed.

(** ** Typing of the exact reduct *)

Theorem ls_typing DD FD Dstep Θ Γ Σ C A N U L R τ e τ̂ Ao No Uo Lf :
  TValid DD FD Dstep → ClauseComplete Dstep →
  tconcl Dstep = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂
    (MkAlCtx Ao No Uo)) →
  NAtom Lf ∉ expr_names (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) →
  ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf) → NAtom L ∉ expr_binders e →
  ∃ Nk,
    (∀ x, x ∈ Nk ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc L (MkPos R π)) ∧
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ (<[MkLoc Lf (MkPos R []) := LStart R τ]> C))
      (MkAlCtx (<[R := Started (fam_const DD τ Lf)]> A) (am_locset (repl L Lf) Nk) U) (am_expr (repl L Lf) e)
      (am_lty (repl L Lf) τ̂) (MkAlCtx (am_aenv (repl L Lf) Ao) (am_locset (repl L Lf) No) (am_locset (repl L Lf) Uo)))).
Proof.
  intros Hv Hcc Hc Hef HSf Hb.
  destruct (ls_inversion DD FD Dstep Θ Γ Σ C A N U L R τ e τ̂ _ Hv Hc)
    as (k & Ak & Nk & Ok & HDs & Hvk & Hck & HAR & HΘ & HAk & HNk & HOk & Hfr & HNo & Hres).
  assert (Hcck : ClauseComplete k) by (rewrite HDs in Hcc; by eapply (ClauseComplete_child _ _ 0 k Hcc)).
  assert (HLLf : Lf ≠ L) by (intros ->; apply Hef; cbn [expr_names loc_names]; set_solver).
  assert (Hef' : NAtom Lf ∉ expr_names e) by (intros H; apply Hef; cbn [expr_names]; set_solver).
  destruct (lem_rename_atom DD FD L Lf k Θ _ _ e τ̂ Ok Hvk Hcck Hck Hef'
    (ls_static_fresh DD Θ Γ Σ C A N U L R τ Ak Nk Lf HSf HLLf HAk HNk) Hb) as (Hv1 & _ & Hc1 & Htext).
  exists Nk. split; [done|].
  pose proof (tree_Typing (DD := DD) (FD := FD) _ Hv1) as HT. rewrite Hc1, Htext in HT.
  apply (Typing_proper (DD := DD) (FD := FD) _ HT). destruct Hfr as (HΓ & HΣ & HC & HAf & HN & HUf).
  (* the constraint environment: the transposition, at a key image *)
  assert (HCf : am_cenv (repl L Lf) (<[MkLoc L (MkPos R []) := LStart R τ]> C) = <[MkLoc Lf (MkPos R []) := LStart R τ]> C).
  { rewrite (am_cenv_agree (repl L Lf) (swp L Lf)).
    - rewrite (am_cenv_insert (f := swp L Lf) (g := swp L Lf)). unfold am_loc. simpl.
      unfold swp. rewrite decide_True by done. f_equal.
      rewrite (am_cenv_agree (swp L Lf) (λ a, a)); [apply am_cenv_id|]. intros a Ha. unfold swp.
      rewrite !decide_False; [done| |]; intros ->; [apply HSf; by right; right; left|by apply HC].
    - intros a Ha. apply repl_swp. intros ->. apply cenv_names_insert in Ha as [Ha|[Ha|Ha]].
      + unfold loc_names in Ha. simpl in Ha. set_solver.
      + simpl in Ha. set_solver.
      + apply HSf. by right; right; left. }
  destruct HOk as (HA & HN' & HU').
  unfold JudgEq, EJEq, AlCtxEq, am_tyctx, am_alctx. simpl. split_and!; [done| | |done| |done|done| | | ].
  - rewrite HCf, am_tenv_fix, am_locset_fix; [done| |]; intros H; [by apply HΣ|by apply HΓ].
  - (* the input allocation environment: [A[R ↦ L_f]] *)
    intros R'. eapply opt_rel_trans; [apply (am_aenv_proper_g (repl L Lf) _ _ HAk)|].
    rewrite am_aenv_insert_g. destruct (decide (R' = R)) as [->|HR].
    + rewrite !lookup_insert. simpl. intros π. rewrite am_fam_const_g. unfold repl. by rewrite decide_True.
    + rewrite !lookup_insert_ne by congruence. apply am_aenv_fix. exact HAf.
  - by rewrite am_locset_fix by (intros H; by apply HUf).
  - (* the output: the redex's own, renamed *)
    apply am_aenv_proper_g. by symmetry.
  - simpl in HN'. by rewrite <-HN'.
  - simpl in HU'. by rewrite <-HU'.
Qed.

(** ** Helpers for the package *)

Lemma menv_names_insert_old (M : MEnv) k c n : M !! k = None → n ∈ menv_names M → n ∈ menv_names (<[k := c]> M).
Proof.
  intros Hk (l & c' & Hl & Hn)%elem_of_menv_names. apply elem_of_menv_names. exists l, c'. split; [|done].
  rewrite lookup_insert_ne; [done|]. intros ->. congruence.
Qed.

Lemma menv_names_insert_key (M : MEnv) k c n : n ∈ loc_names k → n ∈ menv_names (<[k := c]> M).
Proof. intros Hn. apply elem_of_menv_names. exists k, c. by rewrite lookup_insert. Qed.

Lemma cenv_starts_insert C k le p : p ∈ cenv_starts (<[k := le]> C) → p ∈ le_starts le ∨ p ∈ cenv_starts C.
Proof.
  unfold cenv_starts. intros ([k' le'] & Hp & Hkv)%elem_of_list_bind. apply elem_of_map_to_list in Hkv.
  apply lookup_insert_Some in Hkv as [[<- <-]|[_ Hkv]]; [by left|right].
  apply elem_of_list_bind. exists (k', le'). split; [done|]. by apply elem_of_map_to_list.
Qed.

Lemma binders_fill E e n : n ∈ expr_binders e → n ∈ expr_binders (fill E e).
Proof. induction E as [|x t E IH e2]; simpl; [done|]. intros Hn. right. apply elem_of_app. left. by apply IH. Qed.

(** Adequacy at the reduct: a new region of its frame is typed and
    declared, a new start entry agrees with Θ, and no new located type. *)
Lemma adequate_ext DD Θ G Ω G'' Ω'' e e'' S M M'' FD b :
  Adequate DD Θ (judg_frame G Ω None (Some e) S M FD b) →
  (∀ R, StaticOcc G'' Ω'' (NRegion R) ∨ NRegion R ∈ menv_names M'' →
     StaticOcc G Ω (NRegion R) ∨ NRegion R ∈ menv_names M ∨ ∃ τ, Θ !! R = Some τ ∧ Declared DD τ) →
  (∀ p, p ∈ cenv_starts (tc_C G'') → p ∈ cenv_starts (tc_C G) ∨ Θ !! p.1 = Some p.2) →
  (∀ t, (∃ x, tc_G G'' !! x = Some t) ∨ (∃ l le, tc_C G'' !! l = Some le ∧ t ∈ le_ltys le) →
     (∃ x, tc_G G !! x = Some t) ∨ (∃ l le, tc_C G !! l = Some le ∧ t ∈ le_ltys le)) →
  ExprAdq DD Θ e'' → Adequate DD Θ (judg_frame G'' Ω'' None (Some e'') S M'' FD b).
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10) Hocc Hst Hlt He. simpl in *.
  assert (Hsub : ∀ R, (StaticOcc G'' Ω'' (NRegion R) ∨ (∃ t, None = Some t ∧ NRegion R ∈ lty_names t) ∨
      NRegion R ∈ store_names S ∨ NRegion R ∈ menv_names M'' ∨ ∃ fd, fd ∈ FD ∧ NRegion R ∈ scheme_names (fd_scheme fd)) →
    (StaticOcc G Ω (NRegion R) ∨ (∃ t, None = Some t ∧ NRegion R ∈ lty_names t) ∨
      NRegion R ∈ store_names S ∨ NRegion R ∈ menv_names M ∨ ∃ fd, fd ∈ FD ∧ NRegion R ∈ scheme_names (fd_scheme fd)) ∨
    ∃ τ, Θ !! R = Some τ ∧ Declared DD τ).
  { intros R [HR|[(t & [=] & _)|[HR|[HR|HR]]]].
    - destruct (Hocc R (or_introl HR)) as [H|[H|H]]; [left; by left|left; by do 3 right; left|by right].
    - left. by right; right; left.
    - destruct (Hocc R (or_intror HR)) as [H|[H|H]]; [left; by left|left; by do 3 right; left|by right].
    - left. by do 4 right. }
  split_and!; try done.
  - intros R HR. destruct (Hsub R HR) as [H|(τ & Hτ & _)]; [by apply H1|by eexists].
  - by constructor.
  - intros R τ HR. destruct (Hst (R, τ) HR) as [H|H]; [by apply H5|done].
  - intros t Ht. apply H8. destruct Ht as [Ht|[Ht|[=]]]; [destruct (Hlt t (or_introl Ht)) as [?|?]|destruct (Hlt t (or_intror Ht)) as [?|?]];
      first [by left|by right; left].
  - intros R HR. destruct (Hsub R HR) as [H|(τ & Hτ & Hd)]; [by apply H9|by exists τ].
Qed.

Lemma fresh_ctx_static_n a G Ω : FreshCtx a G Ω → ¬ StaticOcc G Ω a.
Proof. intros (H1 & H2 & H3 & H4 & H5 & H6) [H|[H|[H|[H|[H|H]]]]]; by eauto. Qed.

(** Containment at the reduct: [C''], [A''], [N''] gain only [L_f] and
    [R], both names of the new key of [M'']. *)
Lemma grounded_ls DD Γ Σ C A N U M Eout L R τ e e'' FD Lf c N'' :
  Grounded (MkTyCtx Γ Σ C) (MkAlCtx A N U) M (fill Eout (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)) FD →
  FreshCtx (NAtom L) (MkTyCtx Γ Σ C) (MkAlCtx A N U) → M !! MkLoc Lf (MkPos R []) = None →
  (∀ x, x ∈ N'' → x ∈ N ∨ (loc_atom x = Lf ∧ pos_region (loc_pos x) = R)) →
  (∀ a, a ∈ expr_names e → a ≠ NAtom L → a ∈ expr_names e'') →
  Grounded (MkTyCtx Γ Σ (<[MkLoc Lf (MkPos R []) := LStart R τ]> C)) (MkAlCtx (<[R := Started (fam_const DD τ Lf)]> A) N'' U)
    (<[MkLoc Lf (MkPos R []) := c]> M) (fill Eout e'') FD.
Proof.
  intros Hgr Hfr HMn HN He a Hs Ho.
  assert (Hnew : a = NAtom Lf ∨ a = NRegion R →
    a ∈ menv_names (<[MkLoc Lf (MkPos R []) := c]> M) ++ expr_names (fill Eout e'') ++ fundecls_names FD).
  { intros Ha. apply elem_of_app. left. apply menv_names_insert_key. unfold loc_names, pos_names. simpl.
    destruct Ha as [->| ->]; set_solver. }
  assert (Hold : StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) a →
    a ∈ menv_names (<[MkLoc Lf (MkPos R []) := c]> M) ++ expr_names (fill Eout e'') ++ fundecls_names FD).
  { intros Ho'. pose proof (Hgr a Hs Ho') as Hin. apply elem_of_app in Hin as [Hin|Hin].
    { apply elem_of_app. left. by apply menv_names_insert_old. }
    apply elem_of_app in Hin as [Hin|Hin]; [|apply elem_of_app; right; apply elem_of_app; by right].
    apply (fill_names_inv Eout _ e'') in Hin as [Hin|Hin]; [apply elem_of_app; right; apply elem_of_app; by left|].
    cbn [expr_names loc_names pos_names locexpr_names loc_atom loc_pos pos_region] in Hin.
    apply elem_of_cons in Hin as [->|Hin]; [exfalso; by apply (fresh_ctx_static_n (NAtom L) _ _ Hfr)|].
    apply elem_of_app in Hin as [Hin|Hin]; [apply Hnew; right; set_solver|].
    apply elem_of_app in Hin as [Hin|Hin]; [apply Hnew; right; set_solver|].
    destruct (decide (a = NAtom L)) as [->|Hne]; [exfalso; by apply (fresh_ctx_static_n (NAtom L) _ _ Hfr)|].
    apply elem_of_app. right. apply elem_of_app. left. apply expr_names_fill. by apply He. }
  destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
  - apply Hold. by left.
  - apply Hold. by right; left.
  - apply cenv_names_insert in Ho as [Ho|[Ho|Ho]].
    + apply Hnew. unfold loc_names, pos_names in Ho. simpl in Ho. set_solver.
    + apply Hnew. right. simpl in Ho. set_solver.
    + apply Hold. by right; right; left.
  - destruct Ho as (R' & s & HR' & Ho). destruct (decide (R' = R)) as [->|HR].
    + rewrite lookup_insert in HR'. injection HR' as <-. apply Hnew.
      destruct Ho as [->|(π & a0 & Ha0 & ->)]; [by right|left]. unfold fam_const in Ha0. case_decide; [|done].
      by injection Ha0 as ->.
    + rewrite lookup_insert_ne in HR' by congruence. apply Hold. do 3 right. left. by exists R', s.
  - apply elem_of_locset_names in Ho as (x & Hx & Hn). destruct (HN x Hx) as [Hx'|[Ha Hr]].
    + apply Hold. do 4 right. left. apply elem_of_locset_names. by exists x.
    + apply Hnew. destruct x as [ax [rx πx]]. simpl in Ha, Hr. subst. unfold loc_names, pos_names in Hn. simpl in Hn.
      set_solver.
  - apply Hold. by do 5 right.
Qed.

(** ** lem:preservation-ls *)

Theorem lem_preservation_ls DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L R τ e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) Θ' S' M' r' →
  (* the statement's two target conditions *)
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf (MkPos R []) = None → M' = <[MkLoc Lf (MkPos R []) := c]> M →
     ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf c N'' A''' D'',
    (* the actual step: its fresh atom, its zero cursor, its exact lexical reduct *)
    FreshForTransition Θ S M Eout (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) FD (NAtom Lf) ∧
    IsZeroCursor DD τ c ∧ Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf (MkPos R []) := c]> M ∧ r' = atom_rename L Lf e ∧
    (* the bridge to the textual renaming *)
    r' = am_expr (repl L Lf) e ∧
    (* the step's own data *)
    StartStepOf M M' (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) r' (ls_sd L Lf R τ) ∧
    (* N'' = N ∪ L_f's family; A''' = A_oρ *)
    (∀ x, x ∈ N'' ↔ x ∈ ac_N Ω ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc Lf (MkPos R π)) ∧
    A''' = am_aenv (repl L Lf) (ac_A Ωo) ∧
    (* the sorts *)
    AOfSort DD Θ (<[R := Started (fam_const DD τ Lf)]> (ac_A Ω)) ∧ AOfSort DD Θ A''' ∧ MWF DD Θ M' ∧
    (* def:reduct-package *)
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂ Ωo) Ntgt Utgt S M
      Θ S M' r' Eout CHole (ls_sd L Lf R τ) (tc_S G) (<[MkLoc Lf (MkPos R []) := LStart R τ]> (tc_C G))
      (<[R := Started (fam_const DD τ Lf)]> (ac_A Ω)) N'' (ac_U Ω) A''' ∅ D''.
Proof.
  intros H Hst HNL HNLf.
  pose proof (ph_wf H) as Hwf. pose proof (ph_swf H) as Hswf. pose proof (ph_frame H) as Hadq.
  destruct (ph_rooted_facts H) as (Hcc & HsA & HsAo & Hk1 & Hk2 & Hdom).
  pose proof (ph_out_paths H) as Hpaths.
  pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
  pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
  pose proof (ph_dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hdis.
  pose proof (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
  pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
  pose proof (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & _).
  pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HMs.
  destruct (StartStepOf_step DD FD Θ S M Eout L R τ e Θ' S' M' r' Hst)
    as (Lf & c & Hfr & HΘR & Hc0 & -> & -> & HM' & Hr' & Hsd). subst M'.
  destruct G as [Γ Σ C], Ω as [A N U], Ωo as [Ao No Uo].
  (* the fresh atom *)
  assert (Hef : NAtom Lf ∉ expr_names (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e))
    by exact (fresh_redex _ _ _ _ _ _ _ Hfr).
  pose proof (proj1 (FreshTr_parts S M _ FD _) (proj1 Hfr)) as (_ & HMf & _ & HFDf).
  pose proof (menv_fresh_lookup M Lf (MkLoc Lf (MkPos R [])) HMf eq_refl) as HMnone.
  assert (HSf : ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf)).
  { apply (lem_env_in_config _ _ S M _ FD _ Hgr); [done|exact (proj1 Hfr)]. }
  assert (HLLf : Lf ≠ L) by (intros ->; apply Hef; cbn [expr_names loc_names]; set_solver).
  assert (Hef' : NAtom Lf ∉ expr_names e) by (intros Hn; apply Hef; cbn [expr_names]; set_solver).
  pose proof (ls_binder_free _ _ e FD _ _ Hsb) as Hb. simpl in Hb.
  pose proof (ls_textual _ _ e Lf FD _ _ Hsb) as Htext. simpl in Htext.
  (* T-LetLoc-Start *)
  destruct (ls_inversion DD FD Dstep Θ Γ Σ C A N U L R τ e τ̂ _ Hv Hc)
    as (k & Ak & Nk0 & Ok & HDs & Hvk & Hck & HAR & HΘR' & HAk & HNk0 & HOk & Hfrc & HNo & Hres).
  pose proof Hfrc as (HΓL & HΣL & HCL & HAL & HNL' & HUL).
  destruct (ls_typing DD FD Dstep Θ Γ Σ C A N U L R τ e τ̂ Ao No Uo Lf Hv Hcc Hc Hef HSf Hb) as (Nk & HNk & HT).
  pose proof (ls_family_ren DD Θ N R L Lf Nk HNL' HNk) as HN''.
  destruct (Typing_tree (DD := DD) (FD := FD) _ HT) as (D'' & HvD & HcD).
  (* the fresh atom in each input component *)
  assert (HΣf : NAtom Lf ∉ locset_names Σ) by (intros Hn; apply HSf; by right; left).
  assert (HCf : NAtom Lf ∉ cenv_names C) by (intros Hn; apply HSf; by right; right; left).
  assert (HAf : ¬ AEnvOcc A (NAtom Lf)) by (intros Hn; apply HSf; by do 3 right; left).
  assert (HNf : NAtom Lf ∉ locset_names N) by (intros Hn; apply HSf; by do 4 right; left).
  assert (HUf : NAtom Lf ∉ locset_names U) by (intros Hn; apply HSf; by do 5 right).
  assert (HCnone : C !! MkLoc Lf (MkPos R []) = None).
  { destruct (C !! MkLoc Lf (MkPos R [])) as [le|] eqn:E; [|done]. exfalso. apply HCf.
    exact (cenv_key_atom C _ le E). }
  (* what the renaming fixes *)
  assert (HΣρ : am_locset (repl L Lf) Σ = Σ) by (apply am_locset_fix; intros Hn; by apply HΣL).
  assert (HCρ : am_cenv (repl L Lf) C = C) by (apply am_cenv_fix; intros Hn; by apply HCL).
  assert (HNρ : am_locset (repl L Lf) N = N) by (apply am_locset_fix; intros Hn; by apply HNL').
  assert (HUρ : am_locset (repl L Lf) U = U) by (apply am_locset_fix; intros Hn; by apply HUL).
  assert (HNtρ : am_locset (repl L Lf) Ntgt = Ntgt).
  { apply am_locset_fix. intros (x & Hx & Hn)%elem_of_locset_names. apply (HNL x Hx).
    unfold loc_names in Hn. apply elem_of_cons in Hn as [Hn|Hn]; [by injection Hn|set_solver]. }
  (* the redex's adequacy at its start *)
  pose proof (Adequate_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ Hadq) as Hea.
  destruct Hea as (_ & (_ & Hdecl) & Hea).
  exists Lf, c, (am_locset (repl L Lf) Nk), (am_aenv (repl L Lf) Ao), D''.
  do 6 (split; [done|]). split; [by rewrite Hr'|]. split; [done|]. split; [exact HN''|]. split; [done|].
  split.
  { intros R' f Hf. destruct (decide (R' = R)) as [->|HR].
    - rewrite lookup_insert in Hf. injection Hf as <-. exists τ. split; [done|]. intros π. unfold fam_const.
      case_decide; split; intros H'; [done|done|by destruct H'|done].
    - rewrite lookup_insert_ne in Hf by congruence. by apply HsA. }
  split.
  { intros R' f Hf. rewrite lookup_am_aenv in Hf. destruct (Ao !! R') as [[|F]|] eqn:E; simpl in Hf; try done.
    injection Hf as <-. destruct (HsAo R' F E) as (τR & HτR & Hp). exists τR. split; [done|]. intros π.
    rewrite <-Hp. unfold am_fam. destruct (F π); simpl; split; intros [? ?]; by eexists. }
  split; [by apply (start_mwf M Lf R τ c)|].
  subst r'. rewrite Htext. unfold ReductPackageAt.
  cbn [sd_ren ls_sd ls_ren rn_locset rn_cenv rn_aenv rn_lty sd_QB sd_callOut sd_bound sd_atoms sd_regions sd_wdest
    sd_row ej_theta ej_ty ej_in ej_out ej_e ej_t tc_G tc_S tc_C ac_A ac_N ac_U].
  rewrite HΣρ, HCρ, HNρ, HUρ, HNtρ.
  split_and!.
  - exact Hc.
  - intros R' τ' HR'. done.
  - exact HvD.
  - rewrite HcD. by rewrite union_empty_r_L.
  - intros l Hl. by apply not_elem_of_empty in Hl.
  - intros l _ Hl. by apply not_elem_of_nil in Hl.
  - (* rp:settled *)
    rewrite union_empty_r_L. split.
    + apply leibniz_equiv. intros x. rewrite elem_of_intersection. split; [|set_solver]. intros [Hx Hxt]. exfalso.
      apply HN'' in Hx as [Hx|(π & _ & ->)].
      * destruct Hdis as [Hd _]. set_solver.
      * by apply (HNLf Lf c HMnone eq_refl _ Hxt).
    + intros l Hl. apply elem_of_am_locset in Hl as (y & -> & Hy). rewrite am_loc_pos. by apply (proj2 Hdis).
  - (* rp:grounded *)
    apply (grounded_ls DD Γ Σ C A N U M Eout L R τ e _ FD Lf c _ Hgr Hfrc HMnone).
    + intros x Hx. apply HN'' in Hx as [Hx|(π & _ & ->)]; [by left|by right].
    + intros a Ha Hne. rewrite (proj1 (names_amf _)). replace a with (am_name (repl L Lf) a) at 1
        by (by apply am_name_fix). by apply elem_of_list_fmap_1.
  - (* rp:singly *)
    assert (Hbe : expr_binders (am_expr (repl L Lf) e) = expr_binders e).
    { rewrite (proj1 (binders_amf _)). by apply am_names_fix. }
    pose proof Hsb as (Ha & Hrg & Hms & Hds). split_and!.
    + unfold sb_atoms in *. rewrite Hbe. cbn [expr_binders loc_atom] in Ha.
      change (atoms_of (NAtom L :: expr_binders e)) with (L :: atoms_of (expr_binders e)) in Ha.
      by apply NoDup_cons in Ha as [_ Ha].
    + unfold sb_regions in *. rewrite Hbe. cbn [expr_binders loc_atom] in Hrg.
      change (regions_of (NAtom L :: expr_binders e)) with (regions_of (expr_binders e)) in Hrg. exact Hrg.
    + apply ScopeDisc_MainScope_main. apply (proj1 (ScopeDisc_am _)); [|by apply AInj_repl].
      pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsc. cbn [ScopeDisc] in Hsc. apply Hsc.
    + apply (DeclScope_replace (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) _ FD Hds). intros n Hn Hs.
      rewrite (proj1 (names_amf _)) in Hn. apply elem_of_list_fmap in Hn as (m & -> & Hm).
      destruct (decide (m = NAtom L)) as [->|Hne].
      * right. simpl. unfold repl. by rewrite decide_True.
      * left. rewrite am_name_fix by done. cbn [expr_names]. set_solver.
  - (* rp:invariant *)
    split_and!.
    + by apply (start_wlog M S Lf R c).
    + done.
    + exact (storewf_start Σ C A N U M S Lf R τ c _ Hlog Hswf HAR HΘR Hc0 HMf HΣf HCf HAf HNf HUf HN'').
    + apply (adequate_ext DD Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) _ _ (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) _
        S M _ FD (Some b) Hadq).
      * intros R' [Ho|Ho].
        -- destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
           ++ left. by left.
           ++ left. by right; left.
           ++ apply cenv_names_insert in Ho as [Ho|[Ho|Ho]].
              ** right; right. exists τ. unfold loc_names, pos_names in Ho. simpl in Ho.
                 assert (R' = R) as -> by set_solver. done.
              ** right; right. exists τ. simpl in Ho. assert (R' = R) as -> by set_solver. done.
              ** left. by right; right; left.
           ++ destruct Ho as (R'' & s & HR'' & Ho). destruct (decide (R'' = R)) as [->|HR].
              ** rewrite lookup_insert in HR''. injection HR'' as <-.
                 destruct Ho as [[= ->]|(π & a0 & _ & [=])]. right; right. by exists τ.
              ** rewrite lookup_insert_ne in HR'' by congruence. left. do 3 right. left. by exists R'', s.
           ++ apply elem_of_locset_names in Ho as (x & Hx & Hn). apply HN'' in Hx as [Hx|(π & _ & ->)].
              ** left. do 4 right. left. apply elem_of_locset_names. by exists x.
              ** right; right. exists τ. unfold loc_names, pos_names in Hn. simpl in Hn.
                 assert (R' = R) as -> by set_solver. done.
           ++ left. by do 5 right.
        -- apply elem_of_menv_names in Ho as (l & c' & Hl & Hn). apply lookup_insert_Some in Hl as [[<- _]|[_ Hl]].
           ++ right; right. exists τ. unfold loc_names, pos_names in Hn. simpl in Hn.
              assert (R' = R) as -> by set_solver. done.
           ++ right; left. apply elem_of_menv_names. by exists l, c'.
      * intros [R' τ'] Hp. apply cenv_starts_insert in Hp as [Hp|Hp]; [|by left].
        right. simpl in Hp. apply elem_of_list_singleton in Hp. injection Hp as -> ->. done.
      * intros t [Ht|(l & le & Hl & Ht)]; [by left|]. simpl in Hl. apply lookup_insert_Some in Hl as [[_ <-]|[_ Hl]];
          [simpl in Ht; by apply not_elem_of_nil in Ht|]. right. by exists l, le.
      * by apply (proj1 (ExprAdq_am (repl L Lf) DD)).

  - done.
  - intros l le Hl. rewrite lookup_insert_ne; [done|]. intros <-. congruence.
  - intros l le H1 H2. apply lookup_insert_Some in H1 as [[<- <-]|[_ H1]]; [done|congruence].
  - (* agreement at every output pending position *)
    intros q (l & Hl & <-). apply elem_of_am_locset in Hl as (y & -> & Hy). rewrite am_loc_pos.
    destruct (obs_defined DD Θ Ao _ _ HsAo (Hk2 y Hy) (Hpaths y Hy)) as [o Ho].
    exists (am_obs (repl L Lf) o). split; by apply Observe_amg.
  - (* agreement at the root of every key of D_step's own input *)
    intros R' HR'.
    assert (HΘR'' : ∃ τR, Θ !! R' = Some τR).
    { destruct HR' as [s0 Hs']. destruct Hadq as [Hcov _]. destruct (Hcov R') as [τR HR]; [|by exists τR].
      simpl. left. do 3 right. left. exists R', s0. split; [done|by left]. }
    destruct HΘR'' as [τR HτR].
    assert (HkR : is_Some (Ao !! R')) by (apply elem_of_dom; simpl in Hdom; rewrite Hdom; by apply elem_of_dom).
    destruct (obs_defined DD Θ Ao R' [] HsAo HkR (ex_intro _ τR (conj HτR (PathOf_nil _ _)))) as [o Ho].
    exists (am_obs (repl L Lf) o). split; by apply Observe_amg.
  - (* entry names *)
    intros R' f π a HR' Hf. rewrite lookup_am_aenv in HR'. destruct (Ao !! R') as [[|F]|] eqn:E; simpl in HR'; try done.
    injection HR' as <-. unfold am_fam in Hf. destruct (F π) as [a0|] eqn:EF; simpl in Hf; [|done]. injection Hf as <-.
    destruct (decide (a0 = L)) as [->|Hne]; [right; right; unfold repl; rewrite decide_True by done; by left|].
    rewrite repl_other by done.
    assert (Hocc : OutOcc (MkAlCtx Ao No Uo) (NAtom a0)).
    { left. exists R', (Started F). split; [done|]. right. by exists π, a0. }
    destruct (lem_output_atoms (DD := DD) (FD := FD) Dstep Θ _ _ _ τ̂ _ Hwf Hv Hcc Hc a0 Hocc) as [He|Hs].
    + by right; left.
    + by left.
  - intros R' HR'. by apply not_elem_of_nil in HR'.
  - intros q. left. intros o. done.
  - intros lout DB [=].
  - intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB, HDB''. injection HDB as <-. injection HDB'' as <-.
    rewrite HcD in HcB. injection HcB as <-.
    exists (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂ (MkAlCtx Ao No Uo)).
    split; [done|]. exact HN''.
  - intros n ev Hn Hev. rewrite lookup_ge_None_2 in Hev; [done|lia].
  - (* rp:local *)
    split_and!.
    + intros l Hl. by apply not_elem_of_empty in Hl.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l Hl Hn. apply HN'' in Hl as [Hl|(π & _ & ->)]; [by apply Hn in Hl|]. split.
      * right. simpl. by left.
      * left. cbn [expr_names loc_names pos_names loc_pos pos_region]. set_solver.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l le H1 H2. apply lookup_insert_Some in H1 as [[<- <-]|[_ H1]]; [|congruence]. split.
      * split; [right; simpl; by left|left; cbn [expr_names loc_names pos_names loc_pos pos_region]; set_solver].
      * intros n Hn. simpl in Hn. apply elem_of_list_singleton in Hn as ->. split; [done|].
        intros R' [= <-]. left. cbn [expr_names loc_names pos_names loc_pos pos_region]. set_solver.
    + intros R' s H1 H2. exfalso. rewrite lookup_am_aenv in H2. destruct (decide (R' = R)) as [->|HR].
      * by rewrite HAR in H2.
      * rewrite lookup_insert_ne in H1 by congruence. rewrite H1 in H2. done.
    + intros q l1 l2 H1 H2 Hne. exfalso. unfold ObsAt in H1, H2.
      apply Observe_amg_inv in H2 as (o & H2 & Ho). destruct o as [|l0]; [done|]. injection Ho as ->.
      destruct (decide (pos_region q = R)) as [Hq|Hq].
      * rewrite Hq in H2. exact (observe_unstarted_loc DD Θ A R (pos_path q) l0 HAR H2).
      * apply (Observe_rel _ _ _ A) in H1; [|rewrite lookup_insert_ne by congruence; apply opt_rel_refl].
        assert (Hocc : AEnvOcc A (NAtom (loc_atom l1))).
        { destruct H1 as (τR & _ & _ & [[_ [=]]|(F & La & HF & HFa & Hl)]). injection Hl as Hl. subst l1. simpl.
          exists (pos_region q), (Started F). split; [done|]. right. by exists (pos_path q), La. }
        pose proof (Observe_functional _ _ _ _ _ H1 H2) as Heq. injection Heq as Heq. subst l0.
        apply Hne. symmetry. apply am_loc_fix. intros HL. apply HAL. rewrite <-HL. exact Hocc.
    + intros q l1 l2 H1 H2 Hne. exfalso. apply Hne. unfold ObsAt in H1, H2.
      by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros R' s H1 H2. by rewrite H2 in H1.
Qed.

(** The package with its components existential (def:reduct-package's own
    form), at the step's own data. *)
Corollary lem_preservation_ls_package DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L R τ e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) Θ' S' M' r' →
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf (MkPos R []) = None → M' = <[MkLoc Lf (MkPos R []) := c]> M →
     ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf, StartStepOf M M' (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) r' (ls_sd L Lf R τ) ∧
    ReductPackage DD FD b Dstep (MkEJ Θ G Ω (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂ Ωo) Ntgt Utgt S M
      Θ' S' M' r' Eout CHole (ls_sd L Lf R τ).
Proof.
  intros H Hst HNL HNLf.
  destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & c & N'' & A''' & D'' & _ & _ & -> & -> & HM & _ & _ & Hsd & _ & _ & _ & _ & _ & Hpkg).
  exists Lf. split; [done|]. by eexists _, _, _, _, _, _, _, _.
Qed.

(** ** The configuration's focused D-LetLoc-Start redex: the [Q = ∅] instance *)

Theorem cfg_ls_hyps DD FD b Θ S M E l le e0 τr t G Ω lr Ω' :
  CfgWFAt DD FD b Θ S M (fill E (ELetLoc l le e0)) τr t G Ω lr Ω' →
  ∃ Dstep Ω0 τ Ωc, subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧
    PresHyps DD FD b Θ S M E Dstep t Dstep ∅ (ctx_addr E) G Ω0 (ELetLoc l le e0) τ Ωc (ac_N Ω') (ac_U Ω').
Proof.
  intros Hw.
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (ELetLoc l le e0)) (τ := τr) t G Ω lr Ω' Hw) as Hcc.
  pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & (Hlog & Hwf & Hswf & Hadq) & Hboot & (HMk & Hu & Hsort & _)).
  destruct (cfg_rooted (DD := DD) (FD := FD) b Θ S M _ τr t G Ω lr Ω' E (ELetLoc l le e0) Hw eq_refl) as (k & Hk & Hrt).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (ELetLoc l le e0) (MkLTy τr lr) Ω' Hv Hc)
    as (k' & Ω0 & τ & Ωc & Hk' & Hvk & Hck & HΩ & _).
  rewrite Hk in Hk'. injection Hk' as <-.
  exists k, Ω0, τ, Ωc. split_and!; [done|done|].
  pose proof HΩ as (HA & HN & HU).
  constructor.
  - exact Hck.
  - exact Hvk.
  - split_and!; [done|done| |].
    + rewrite HN, HU. eapply StoreWF_proper; [symmetry; exact HA|exact Hswf].
    + destruct Ω0 as [A0 N0 U0], Ω as [Ar Nr Ur]. simpl in HA, HN, HU. subst N0 U0.
      apply (Adequate_frame_proper G Ar A0 Nr Ur None (Some (ELetLoc l le e0)) S M FD (Some b)); [by symmetry|].
      by apply (Adequate_subject_fill (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) G _ E).
  - destruct Hdis as [HdN HdU]. split; [|done]. simpl in HdN. by rewrite HN.
  - destruct Ω0 as [A0 N0 U0], Ω as [Ar Nr Ur]. simpl in HA, HN, HU. subst N0 U0.
    apply (Grounded_proper G A0 Ar Nr Ur M _ FD HA). exact Hgr.
  - intros z s Hz. rewrite HG0 in Hz. by rewrite lookup_empty in Hz.
  - by apply (SinglyBound_fill_sub E).
  - exact Hrt.
  - exact Hv.
  - exists G, Ω, (MkLTy τr lr), Ω'. split; [done|exact Hsort].
  - exact Hcc.
  - by split.
Qed.

(** At a configuration whose focus is a D-LetLoc-Start redex, the package
    from the general theorem at [Q = ∅], against the witness's outputs. The
    two target conditions are derived. No root output pending location
    stands on [L], a binder of the whole expression ([bound_not_pending]).
    None stands on [L_f], which lem:output-atoms and the step's freshness
    exclude. *)
Corollary ls_package_cfg DD FD b Θ S M E L R τ e τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)) τr →
  BasicStep DD FD Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) Θ' S' M' r' →
  ∃ Lf c t G Ω lr Ω' Dstep Ω0 τ0 Ωc N'' A''' D'',
    CfgWFAt DD FD b Θ S M (fill E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)) τr t G Ω lr Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf (MkPos R []) := c]> M ∧ r' = atom_rename L Lf e ∧
    StartStepOf M M' (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) r' (ls_sd L Lf R τ) ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω0 (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ0 Ωc) (ac_N Ω') (ac_U Ω')
      S M Θ S M' r' E CHole (ls_sd L Lf R τ) (tc_S G) (<[MkLoc Lf (MkPos R []) := LStart R τ]> (tc_C G))
      (<[R := Started (fam_const DD τ Lf)]> (ac_A Ω0)) N'' (ac_U Ω0) A''' ∅ D''.
Proof.
  intros Hcfg Hst. pose proof Hcfg as (_ & _ & t & G & Ω & lr & Ω' & Hw).
  destruct (cfg_ls_hyps DD FD b Θ S M E _ _ e τr t G Ω lr Ω' Hw) as (Dstep & Ω0 & τ0 & Ωc & Hs & HΩ & H).
  pose proof Hw as (_ & Hv & Hc & _ & Hsb & Hgr & (_ & Hwf & _ & _) & _ & _).
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)) (τ := τr) t G Ω lr Ω' Hw) as Hcc.
  (* no root output pending location on L: a binder of the whole expression *)
  assert (HNL : ∀ x, x ∈ ac_N Ω' → loc_atom x ≠ L).
  { intros x Hx HxL. pose proof (bound_not_pending (DD := DD) (FD := FD) t Hv Hcc) as Hb. rewrite Hc in Hb.
    simpl in Hb. apply (Hb ltac:(destruct Hsb as (Ha & _); unfold sb_atoms in Ha; by apply NoDup_app in Ha as [? _])
      x Hx). rewrite HxL. apply elem_of_atoms_of. apply binders_fill. simpl. by left. }
  (* none on the step's fresh atom: lem:output-atoms and freshness *)
  assert (HNLf : ∀ Lf c, M !! MkLoc Lf (MkPos R []) = None → M' = <[MkLoc Lf (MkPos R []) := c]> M →
     ∀ x, x ∈ ac_N Ω' → loc_atom x ≠ Lf).
  { intros Lf c HMn HM' x Hx HxLf.
    destruct (StartStepOf_step DD FD Θ S M E L R τ e Θ' S' M' r' Hst) as (Lf' & c' & Hfr & _ & _ & _ & _ & HM'' & _).
    assert (Lf' = Lf) as ->.
    { rewrite HM' in HM''. destruct (decide (Lf' = Lf)) as [|Hne]; [done|]. exfalso.
      assert (Hl : <[MkLoc Lf (MkPos R []) := c]> M !! MkLoc Lf (MkPos R []) =
                   <[MkLoc Lf' (MkPos R []) := c']> M !! MkLoc Lf (MkPos R [])) by (by rewrite HM'').
      rewrite lookup_insert, lookup_insert_ne in Hl by congruence. congruence. }
    assert (Hocc : OutOcc Ω' (NAtom Lf)).
    { right. left. apply elem_of_locset_names. exists x. split; [done|]. rewrite <-HxLf. unfold loc_names. set_solver. }
    destruct (lem_output_atoms (DD := DD) (FD := FD) t Θ G Ω _ _ Ω' Hwf Hv Hcc Hc Lf Hocc) as [He|Hst'].
    - apply (proj1 Hfr). unfold transition_names. rewrite !elem_of_app. right. right. by left.
    - by apply (lem_env_in_config G Ω S M _ FD (NAtom Lf) Hgr ltac:(done) (proj1 Hfr)). }
  destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & c & N'' & A''' & D'' & _ & _ & HΘ & HS & HM & Hr & _ & Hsd & _ & _ & _ & _ & _ & Hpkg).
  exists Lf, c, t, G, Ω, lr, Ω', Dstep, Ω0, τ0, Ωc, N'', A''', D''. split_and!; try done.
  apply (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
