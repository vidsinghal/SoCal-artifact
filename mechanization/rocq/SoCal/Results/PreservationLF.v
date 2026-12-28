(** * lem:preservation-lf at a general rooted D_step

    Lean [Results/PreservationLF.lean] ([lem_preservation_lf],
    [lem_preservation_lf_package]).

    The contract is [PresHyps] (lem:preservation-lv's), at a D_step deriving
    [letloc L^ρ = advanceField L'^ρ (K,j) t₀ in e], rooted in a D_root of
    [E_out[letloc …]] through an explicit D₀, a finite inert set [Q] and an
    address. [Γ] is arbitrary and [Q] may be nonempty. No configuration is
    assumed, and neither is a store invariant at an interior judgment or a
    post-state bound. The statement's two target conditions are explicit
    hypotheses: no member of [N_tgt] is built on [L] or on [L_f].

    The step is the actual D-LetLoc-Advance-Field contraction
    ([FieldStepOf_step]): its fresh atom [L_f], the argument's resolution
    [c = M(L'^ρ)], the projection [c_K] at [κ = (K,j)], the traversal from
    [c_K] at [ρ.κ] and the annotation's type with end cursor [g], the
    replacement [replace c κ g], and the exact lexical reduct
    [atom_rename L L_f e] ([ls_textual]). The annotation [t₀] is kept
    whole: its type [lty_ty t₀] is the traversal's type, and its location
    [lty_loc t₀ = L_0^{ρ.κ}] is read off T-LetLoc-Advance-Field's premises
    ([Rule_Field]: it stands in [Σ ∩ U] at [ρ.κ], and the field chain runs
    from [L_0^ρ]). Datatype agreement, [typeOfField(K,j) = lty_ty t₀], is
    the rule's premise.

    - [lf_inversion]: T-LetLoc-Advance-Field, its continuation premise at
      [C[L^ρ ↦ advanceField …]], [A]'s point update at [ρ] and [N ∪ {L^ρ}].
    - [lf_typing]: lem:rename-atom on the continuation at its own components.
    - [adequate_ext_coh]: [adequate_ext] for a new constraint entry whose
      located type is coherent at [Θ] (the annotation, by the redex's own
      subject adequacy).
    - [lem_preservation_lf]: the complete package;
      [lem_preservation_lf_package]: the existential form; [lf_focus]: the
      focused nodes; [lf_package_cfg]: the configuration's [Q = ∅]
      instance, the two target conditions derived. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic
  Rename Results.Rename Results.Adequacy StoreWF Results.StoreWF Alloc Results.Alloc Resolve Results.Resolve Chains
  Results.Chains Results.CfgClause Results.Descent Results.Inversion Results.StepReady Results.ReductSingly
  Results.DAppCfg Results.DAppReduct Package Results.DAppPackage Results.Restriction Results.InertRestore
  Results.Rooted Results.UnkeyedPending Results.PendingPaths Results.TsFacts Results.ApRooted Prepare
  Results.Prepare Results.PendingOut Results.PreservationLV AtomMap Results.AtomMap Results.AtomEquiv
  Results.SubstBridge Results.RenameAtom Results.EnvInConfig Results.LSBridge Results.ScopeTransport
  Results.ReductAdequacy Results.ReductScope Results.WorldWeaken Results.StrengthenRegion Results.BinderScope
  Results.MapFresh Results.StoreStart Results.PreservationLR Results.PreservationLS Results.Effects
  Results.TransportDefs Results.PackageFocus Results.PackageFocusCases Results.LFBridge Results.StoreField.

(** ** Inversion at the redex *)

Theorem lf_inversion DD FD Dstep Θ Γ Σ C A N U L L' ρ K j t0 e τ̂ Ωo :
  TValid DD FD Dstep →
  tconcl Dstep = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) τ̂ Ωo) →
  ∃ k Ak Ok,
    Dstep = RNode (MkTLabel RField (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U)
      (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) τ̂ Ωo))) [k] ∧
    TValid DD FD k ∧
    tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ (<[MkLoc L ρ := LAdvField (MkLoc L' ρ) K j t0]> C))
      (MkAlCtx Ak (N ∪ {[MkLoc L ρ]}) U) e τ̂ Ok) ∧
    opt_rel AEnvEq (a_point DD Θ A (pos_region ρ) (pos_path ρ) L) (Some Ak) ∧ AlCtxEq Ωo Ok ∧
    lty_loc t0 = MkLoc (loc_atom (lty_loc t0)) (pos_child ρ (MkKey K j)) ∧
    ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) ∧ MkLoc L' ρ ∈ N ∧ lty_loc t0 ∈ Σ ∧ lty_loc t0 ∈ U ∧
    TypeOfField DD K j (lty_ty t0) ∧
    FieldChain DD C (MkLoc (loc_atom (lty_loc t0)) ρ) K j (MkLoc L' ρ) ∧
    FreshCtx (NAtom L) (MkTyCtx Γ Σ C) (MkAlCtx A N U) ∧ MkLoc L ρ ∉ ac_N Ωo ∧ lty_loc τ̂ ≠ MkLoc L ρ.
Proof.
  intros Hv Hc. destruct (tinv_field (DD := DD) (FD := FD) Dstep Θ Γ Σ C A N U _ _ K j t0 e τ̂ Ωo Hv Hc)
    as (k & -> & Hr & Hvk & Hp).
  apply ExpPrem_inv in Hp as (G' & Ak & Nk & Uk & Ok & Hck & <- & HAk & <- & <- & HOk).
  pose proof Hr as Hr'. simpl in Hr'.
  destruct Hr' as (_ & Hl0 & Hobs & HN & HΣ & HU & Hty & Hch & Hfr & HNo & Hres).
  exists k, Ak, Ok. split_and!; try done.
  destruct (lty_loc t0) as [L0 ρ0]. simpl in Hl0 |- *. by rewrite Hl0.
Qed.

(** ** The continuation's names, and its freshness for [L_f] *)

Lemma lf_static_fresh DD Θ Γ Σ C A N U L L' ρ K j t0 Ak Lf :
  ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf) → Lf ≠ L → ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) →
  lty_loc t0 ∈ Σ →
  opt_rel AEnvEq (a_point DD Θ A (pos_region ρ) (pos_path ρ) L) (Some Ak) →
  ¬ StaticOcc (MkTyCtx Γ Σ (<[MkLoc L ρ := LAdvField (MkLoc L' ρ) K j t0]> C)) (MkAlCtx Ak (N ∪ {[MkLoc L ρ]}) U)
    (NAtom Lf).
Proof.
  intros HS Hne Hobs Ht0 HAk.
  assert (HL' : L' ≠ Lf).
  { intros ->. apply HS. do 3 right. left. unfold ObsAt in Hobs.
    apply Observe_loc_iff in Hobs as (τR & f & La & _ & _ & HfR & Hfa & Hl). injection Hl as -> _.
    exists (pos_region ρ), (Started f). split; [done|]. right. by exists (pos_path ρ), La. }
  assert (HL0 : NAtom Lf ∉ lty_names t0).
  { intros Hn. apply HS. right; left. apply elem_of_locset_names. by exists (lty_loc t0). }
  intros [H|[H|[H|[H|[H|H]]]]]; simpl in H.
  - apply HS. by left.
  - apply HS. by right; left.
  - apply cenv_names_insert in H as [H|[H|H]].
    + unfold loc_names in H. simpl in H. set_solver.
    + simpl in H. unfold loc_names in H. simpl in H. apply elem_of_cons in H as [H|[H|H]%elem_of_cons];
        [injection H; congruence|discriminate|done].
    + apply HS. by right; right; left.
  - destruct (a_point DD Θ A (pos_region ρ) (pos_path ρ) L) as [A1|] eqn:E; [|done]. simpl in HAk.
    apply (AEnvOcc_proper _ _ _ (symmetry HAk)) in H.
    destruct (a_point_occ_elim A _ _ L A1 (NAtom Lf) E H) as [[= ->]|H']; [done|].
    apply HS. do 3 right. by left.
  - apply elem_of_locset_names in H as (x & Hx & Hn). apply elem_of_union in Hx as [Hx|Hx].
    + apply HS. do 4 right. left. apply elem_of_locset_names. by exists x.
    + apply elem_of_singleton in Hx as ->. unfold loc_names in Hn. simpl in Hn. set_solver.
  - apply HS. by do 5 right.
Qed.

(** The renamed pending set: [N ∪ {L^ρ}] carried to [N ∪ {L_f^ρ}]. *)
Lemma lf_pending_ren N L Lf ρ :
  NAtom L ∉ locset_names N → am_locset (repl L Lf) (N ∪ {[MkLoc L ρ]}) = N ∪ {[MkLoc Lf ρ]}.
Proof.
  intros HN. apply set_eq. intros x. rewrite elem_of_am_locset, elem_of_union, elem_of_singleton. split.
  - intros (y & -> & Hy). apply elem_of_union in Hy as [Hy|Hy].
    + left. rewrite am_loc_fix; [done|]. intros Ha. apply HN. apply elem_of_locset_names. exists y.
      split; [done|]. unfold loc_names. rewrite Ha. set_solver.
    + apply elem_of_singleton in Hy as ->. right. unfold am_loc, repl. simpl. by rewrite decide_True.
  - intros [Hx| ->].
    + exists x. split; [|by apply elem_of_union_l].
      symmetry. apply am_loc_fix. intros Ha. apply HN. apply elem_of_locset_names. exists x. split; [done|].
      unfold loc_names. rewrite Ha. set_solver.
    + exists (MkLoc L ρ). split; [unfold am_loc, repl; simpl; by rewrite decide_True|]. set_solver.
Qed.

(** ** Typing of the exact reduct *)

Theorem lf_typing DD FD k Θ Γ Σ C A N U L L' ρ K j t0 e τ̂ Ak Ok Ao No Uo Lf :
  TValid DD FD k → ClauseComplete k →
  tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ (<[MkLoc L ρ := LAdvField (MkLoc L' ρ) K j t0]> C))
    (MkAlCtx Ak (N ∪ {[MkLoc L ρ]}) U) e τ̂ Ok) →
  opt_rel AEnvEq (a_point DD Θ A (pos_region ρ) (pos_path ρ) L) (Some Ak) → AlCtxEq (MkAlCtx Ao No Uo) Ok →
  ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) → lty_loc t0 ∈ Σ → FreshCtx (NAtom L) (MkTyCtx Γ Σ C) (MkAlCtx A N U) →
  NAtom Lf ∉ expr_names (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) →
  ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf) → NAtom L ∉ expr_binders e →
  opt_rel AEnvEq (a_point DD Θ A (pos_region ρ) (pos_path ρ) Lf) (Some (am_aenv (repl L Lf) Ak)) ∧
  Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ (<[MkLoc Lf ρ := LAdvField (MkLoc L' ρ) K j t0]> C))
    (MkAlCtx (am_aenv (repl L Lf) Ak) (N ∪ {[MkLoc Lf ρ]}) U) (am_expr (repl L Lf) e)
    (am_lty (repl L Lf) τ̂) (MkAlCtx (am_aenv (repl L Lf) Ao) (am_locset (repl L Lf) No) (am_locset (repl L Lf) Uo)))).
Proof.
  intros Hvk Hcck Hck HAk HOk Hobs Ht0 Hfr Hef HSf Hb.
  assert (HLLf : Lf ≠ L) by (intros ->; apply Hef; cbn [expr_names loc_names]; set_solver).
  assert (Hef' : NAtom Lf ∉ expr_names e) by (intros H; apply Hef; cbn [expr_names]; set_solver).
  pose proof Hfr as (HΓ & HΣ & HC & HAf & HN & HUf).
  assert (HL'L : L' ≠ L).
  { intros ->. apply HAf. unfold ObsAt in Hobs.
    apply Observe_loc_iff in Hobs as (τR & f & La & _ & _ & HfR & Hfa & Hl). injection Hl as -> _.
    exists (pos_region ρ), (Started f). split; [done|]. right. by exists (pos_path ρ), La. }
  assert (HL'f : L' ≠ Lf).
  { intros ->. apply HSf. do 3 right. left. unfold ObsAt in Hobs.
    apply Observe_loc_iff in Hobs as (τR & f & La & _ & _ & HfR & Hfa & Hl). injection Hl as -> _.
    exists (pos_region ρ), (Started f). split; [done|]. right. by exists (pos_path ρ), La. }
  (* the annotation's atom is a name of [Σ], so neither [L] nor [L_f] *)
  assert (HL0L : loc_atom (lty_loc t0) ≠ L).
  { intros Ha. apply HΣ. apply elem_of_locset_names. exists (lty_loc t0). split; [done|].
    unfold loc_names. rewrite Ha. set_solver. }
  assert (HL0f : loc_atom (lty_loc t0) ≠ Lf).
  { intros Ha. apply HSf. right; left. apply elem_of_locset_names. exists (lty_loc t0). split; [done|].
    unfold loc_names. rewrite Ha. set_solver. }
  destruct (lem_rename_atom DD FD L Lf k Θ _ _ e τ̂ Ok Hvk Hcck Hck Hef'
    (lf_static_fresh DD Θ Γ Σ C A N U L L' ρ K j t0 Ak Lf HSf HLLf Hobs Ht0 HAk) Hb) as (Hv1 & _ & Hc1 & Htext).
  split.
  { pose proof (a_point_am (f := repl L Lf) DD Θ A _ _ L Ak HAk) as H. rewrite am_aenv_fix in H by exact HAf.
    assert (Hr : repl L Lf L = Lf) by (unfold repl; by rewrite decide_True). by rewrite Hr in H. }
  pose proof (tree_Typing (DD := DD) (FD := FD) _ Hv1) as HT. rewrite Hc1, Htext in HT.
  apply (Typing_proper (DD := DD) (FD := FD) _ HT).
  (* the constraint environment: the transposition, at a key image *)
  assert (HCf : am_cenv (repl L Lf) (<[MkLoc L ρ := LAdvField (MkLoc L' ρ) K j t0]> C) =
                <[MkLoc Lf ρ := LAdvField (MkLoc L' ρ) K j t0]> C).
  { rewrite (am_cenv_agree (repl L Lf) (swp L Lf)).
    - rewrite (am_cenv_insert (f := swp L Lf) (g := swp L Lf)).
      assert (H1 : swp L Lf L = Lf) by (unfold swp; by rewrite decide_True).
      assert (H2 : swp L Lf L' = L') by (unfold swp; rewrite !decide_False; congruence).
      assert (H3 : am_loc (swp L Lf) (MkLoc L' ρ) = MkLoc L' ρ) by (unfold am_loc; simpl; by rewrite H2).
      assert (H4 : am_lty (swp L Lf) t0 = t0).
      { destruct t0 as [τ' [L0 ρ0]]. unfold am_lty, am_loc. simpl in *. unfold swp.
        by rewrite !decide_False by congruence. }
      unfold am_le. rewrite H3, H4. unfold am_loc at 1. simpl. rewrite H1. f_equal.
      rewrite (am_cenv_agree (swp L Lf) (λ a, a)); [apply am_cenv_id|]. intros a Ha. unfold swp.
      rewrite !decide_False; [done| |]; intros ->; [apply HSf; by right; right; left|by apply HC].
    - intros a Ha. apply repl_swp. intros ->. apply cenv_names_insert in Ha as [Ha|[Ha|Ha]].
      + unfold loc_names in Ha. simpl in Ha. set_solver.
      + simpl in Ha. unfold loc_names in Ha. simpl in Ha. apply elem_of_cons in Ha as [Ha|[Ha|Ha]%elem_of_cons];
          [injection Ha; congruence|discriminate|].
        apply HSf. right; left. apply elem_of_locset_names. exists (lty_loc t0). split; [done|]. exact Ha.
      + apply HSf. by right; right; left. }
  destruct HOk as (HA & HN' & HU').
  unfold JudgEq, EJEq, AlCtxEq, am_tyctx, am_alctx. simpl. split_and!; [done| |done| | |done|done| | | ].
  - rewrite HCf, am_tenv_fix, am_locset_fix; [done| |]; intros H; [by apply HΣ|by apply HΓ].
  - apply lf_pending_ren. intros H; by apply HN.
  - by rewrite am_locset_fix by (intros H; by apply HUf).
  - apply am_aenv_proper_g. by symmetry.
  - simpl in HN'. by rewrite <-HN'.
  - simpl in HU'. by rewrite <-HU'.
Qed.

(** ** Adequacy with a new, coherent located type *)

(** [adequate_ext] with its located-type obligation relaxed: a located type
    of the new components is an old one or coherent at [Θ]. *)
Lemma adequate_ext_coh DD Θ G Ω G'' Ω'' e e'' S M M'' FD b :
  Adequate DD Θ (judg_frame G Ω None (Some e) S M FD b) →
  (∀ R, StaticOcc G'' Ω'' (NRegion R) ∨ NRegion R ∈ menv_names M'' →
     StaticOcc G Ω (NRegion R) ∨ NRegion R ∈ menv_names M ∨ ∃ τ, Θ !! R = Some τ ∧ Declared DD τ) →
  (∀ p, p ∈ cenv_starts (tc_C G'') → p ∈ cenv_starts (tc_C G) ∨ Θ !! p.1 = Some p.2) →
  (∀ t, (∃ x, tc_G G'' !! x = Some t) ∨ (∃ l le, tc_C G'' !! l = Some le ∧ t ∈ le_ltys le) →
     (∃ x, tc_G G !! x = Some t) ∨ (∃ l le, tc_C G !! l = Some le ∧ t ∈ le_ltys le) ∨ LtyCoherent DD Θ t) →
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
  - intros t Ht. destruct Ht as [Ht|[Ht|[=]]].
    + destruct (Hlt t (or_introl Ht)) as [?|[?|?]]; [apply H8; by left|apply H8; by right; left|done].
    + destruct (Hlt t (or_intror Ht)) as [?|[?|?]]; [apply H8; by left|apply H8; by right; left|done].
  - intros R HR. destruct (Hsub R HR) as [H|(τ & Hτ & Hd)]; [by apply H9|by exists τ].
Qed.

(** ** Names the package reads *)

(** The point update keeps [A]'s sort: [L_f] is written at one path the
    family already covers. *)
Lemma lf_AOfSort_point DD Θ A R π L A1 :
  AOfSort DD Θ A → opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → AOfSort DD Θ A1.
Proof.
  intros Hs H. destruct (a_point DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl in H.
  apply a_point_Some in E as (τR0 & f & HΘ0 & Hp & HR & ->).
  intros R' f' Hf'. specialize (H R'). rewrite Hf' in H.
  destruct (decide (R' = R)) as [->|Hne].
  - rewrite lookup_insert in H. simpl in H. destruct (Hs R f HR) as (τR & HΘ & Hdom).
    rewrite HΘ in HΘ0. injection HΘ0 as <-.
    exists τR. split; [done|]. intros π'. rewrite <-(H π'). destruct (decide (π' = π)) as [->|Hn].
    + rewrite fam_point_at. split; [intros _; done|by eexists].
    + by rewrite fam_point_ne.
  - rewrite lookup_insert_ne in H by congruence. destruct (A !! R') as [[|g]|] eqn:EA; simpl in H; try done.
    destruct (Hs R' g EA) as (τR' & HΘ' & Hdom). exists τR'. split; [done|]. intros π'. by rewrite <-(H π').
Qed.

(** An observation after the point update is the new one at [R.π], or one
    the input made at another position. *)
Lemma point_obs_old DD Θ A R π L A1 q l :
  opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → ObsAt DD Θ A1 q (OLoc l) →
  (q = MkPos R π ∧ l = MkLoc L q) ∨ (q ≠ MkPos R π ∧ ObsAt DD Θ A q (OLoc l)).
Proof.
  intros H Ho. destruct (a_point DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl in H.
  assert (Ho0 : ObsAt DD Θ A0 q (OLoc l)) by (unfold ObsAt in *; apply (Observe_proper_1 A1 A0); [by symmetry|done]).
  clear Ho. rename Ho0 into Ho. apply obs_at_spec in Ho. destruct (decide (q = MkPos R π)) as [->|Hq].
  - left. split; [done|]. rewrite (point_own A R π L A0 E) in Ho. by injection Ho.
  - right. split; [done|]. rewrite (point_off A R π L A0 q E Hq) in Ho. by apply obs_at_spec.
Qed.

(** Containment at the reduct: [C''], [A''], [N''] gain only [L_f] and [R],
    both names of the new key of [M'']; [L'] is a name of [M], which resolves
    [L'^ρ]; the annotation's names are [Σ]'s. *)
Lemma grounded_lf DD Θ Γ Σ C A N U M Eout L L' ρ K j t0 e e'' FD Lf c c' c0 A'' :
  Grounded (MkTyCtx Γ Σ C) (MkAlCtx A N U) M (fill Eout (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e)) FD →
  FreshCtx (NAtom L) (MkTyCtx Γ Σ C) (MkAlCtx A N U) → M !! MkLoc Lf ρ = None →
  MRes DD Θ M (MkLoc L' ρ) c' → MRes DD Θ M (lty_loc t0) c0 →
  opt_rel AEnvEq (a_point DD Θ A (pos_region ρ) (pos_path ρ) Lf) (Some A'') →
  (∀ a, a ∈ expr_names e → a ≠ NAtom L → a ∈ expr_names e'') →
  Grounded (MkTyCtx Γ Σ (<[MkLoc Lf ρ := LAdvField (MkLoc L' ρ) K j t0]> C)) (MkAlCtx A'' (N ∪ {[MkLoc Lf ρ]}) U)
    (<[MkLoc Lf ρ := c]> M) (fill Eout e'') FD.
Proof.
  intros Hgr Hfr HMn Hc' Hc0 HA He a Hs Ho.
  assert (Hnew : a = NAtom Lf ∨ a = NRegion (pos_region ρ) →
    a ∈ menv_names (<[MkLoc Lf ρ := c]> M) ++ expr_names (fill Eout e'') ++ fundecls_names FD).
  { intros Ha. apply elem_of_app. left. apply menv_names_insert_key. unfold loc_names, pos_names. simpl.
    destruct Ha as [->| ->]; set_solver. }
  assert (HL' : NAtom L' ∈ menv_names (<[MkLoc Lf ρ := c]> M)).
  { apply menv_names_insert_old; [done|]. destruct Hc' as (π0 & π1 & τR & τ0 & c2 & Hk & _).
    apply elem_of_menv_names. eexists _, c2. split; [exact Hk|]. unfold loc_names. set_solver. }
  (* the annotation's names: its location resolves in [M] *)
  assert (Ht0 : ∀ a', a' ∈ lty_names t0 → a' ∈ menv_names (<[MkLoc Lf ρ := c]> M)).
  { intros a' Ha'. apply menv_names_insert_old; [done|]. destruct Hc0 as (π0 & π1 & τR & τ0 & c1 & Hk & _).
    apply elem_of_menv_names. eexists _, c1. split; [exact Hk|]. unfold lty_names, loc_names, pos_names in Ha' |- *.
    simpl in *. set_solver. }
  assert (Hold : StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) a →
    a ∈ menv_names (<[MkLoc Lf ρ := c]> M) ++ expr_names (fill Eout e'') ++ fundecls_names FD).
  { intros Ho'. pose proof (Hgr a Hs Ho') as Hin. apply elem_of_app in Hin as [Hin|Hin].
    { apply elem_of_app. left. by apply menv_names_insert_old. }
    apply elem_of_app in Hin as [Hin|Hin]; [|apply elem_of_app; right; apply elem_of_app; by right].
    apply (fill_names_inv Eout _ e'') in Hin as [Hin|Hin]; [apply elem_of_app; right; apply elem_of_app; by left|].
    assert (Hin' : a = NAtom L ∨ a = NRegion (pos_region ρ) ∨ a = NAtom L' ∨ a ∈ lty_names t0 ∨
      a ∈ expr_names e).
    { cbn [expr_names loc_names pos_names locexpr_names loc_atom loc_pos] in Hin. set_solver. }
    destruct Hin' as [->|[->|[->|[Hin'|Hin']]]].
    - exfalso. by apply (fresh_ctx_static_n (NAtom L) _ _ Hfr).
    - apply Hnew. by right.
    - apply elem_of_app. by left.
    - apply elem_of_app. left. by apply Ht0.
    - destruct (decide (a = NAtom L)) as [->|Hne]; [exfalso; by apply (fresh_ctx_static_n (NAtom L) _ _ Hfr)|].
      apply elem_of_app. right. apply elem_of_app. left. apply expr_names_fill. by apply He. }
  destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
  - apply Hold. by left.
  - apply Hold. by right; left.
  - apply cenv_names_insert in Ho as [Ho|[Ho|Ho]].
    + apply Hnew. unfold loc_names, pos_names in Ho. simpl in Ho. set_solver.
    + simpl in Ho. unfold loc_names, pos_names in Ho. simpl in Ho.
      apply elem_of_cons in Ho as [->|[->|Ho]%elem_of_cons]; [apply elem_of_app; by left|apply Hnew; by right|].
      apply elem_of_app. left. by apply Ht0.
    + apply Hold. by right; right; left.
  - destruct (a_point DD Θ A (pos_region ρ) (pos_path ρ) Lf) as [A1|] eqn:E; [|done]. simpl in HA.
    apply (AEnvOcc_proper _ _ _ (symmetry HA)) in Ho.
    destruct (a_point_occ_elim A _ _ Lf A1 a E Ho) as [->|Ho']; [apply Hnew; by left|].
    apply Hold. do 3 right. by left.
  - apply elem_of_locset_names in Ho as (x & Hx & Hn). apply elem_of_union in Hx as [Hx|Hx].
    + apply Hold. do 4 right. left. apply elem_of_locset_names. by exists x.
    + apply elem_of_singleton in Hx as ->. apply Hnew. unfold loc_names, pos_names in Hn. simpl in Hn. set_solver.
  - apply Hold. by do 5 right.
Qed.

(** ** lem:preservation-lf *)

Theorem lem_preservation_lf DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L L' ρ K j t0 e τ̂ Ωo Ntgt Utgt
    Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) τ̂ Ωo
    Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) Θ' S' M' r' →
  (* the statement's two target conditions *)
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf c cK g A'' A''' D'',
    (* the actual step: its fresh atom, the argument's cursor, the field's projection, the traversal *)
    FreshForTransition Θ S M Eout (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) FD (NAtom Lf) ∧
    MRes DD Θ M (MkLoc L' ρ) c ∧ proj c [MkKey K j] = Some cK ∧
    VWF DD S (pos_child ρ (MkKey K j)) cK (lty_ty t0) g ∧
    (* the annotation: its location at [ρ.(K,j)], the field value whose end the traversal reaches *)
    lty_loc t0 = MkLoc (loc_atom (lty_loc t0)) (pos_child ρ (MkKey K j)) ∧
    TypeOfField DD K j (lty_ty t0) ∧ EndOf DD Θ S M (lty_loc t0) g ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf ρ := replace c (MkKey K j) g]> M ∧
    r' = atom_rename L Lf e ∧
    (* the bridge to the textual renaming *)
    r' = am_expr (repl L Lf) e ∧
    (* the step's own data *)
    FieldStepOf M M' (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) r' (lf_sd L Lf L' ρ K j t0) ∧
    (* A'' the point update at [ρ]; A''' = A_oρ *)
    opt_rel AEnvEq (a_point DD Θ (ac_A Ω) (pos_region ρ) (pos_path ρ) Lf) (Some A'') ∧
    A''' = am_aenv (repl L Lf) (ac_A Ωo) ∧
    (* the sorts *)
    AOfSort DD Θ A'' ∧ AOfSort DD Θ A''' ∧ MWF DD Θ M' ∧
    (* def:reduct-package *)
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) τ̂ Ωo) Ntgt Utgt
      S M Θ S M' r' Eout CHole (lf_sd L Lf L' ρ K j t0) (tc_S G)
      (<[MkLoc Lf ρ := LAdvField (MkLoc L' ρ) K j t0]> (tc_C G))
      A'' (ac_N Ω ∪ {[MkLoc Lf ρ]}) (ac_U Ω) A''' ∅ D''.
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
  destruct (FieldStepOf_step DD FD Θ S M Eout L ρ L' K j t0 e Θ' S' M' r' Hst)
    as (Lf & c & cK & g & Hfr & Hl0s & Hcres & HcK & Hvwf & -> & -> & HM' & Hr' & Hsd). subst M'.
  destruct G as [Γ Σ C], Ω as [A N U], Ωo as [Ao No Uo].
  (* the fresh atom *)
  assert (Hef : NAtom Lf ∉ expr_names (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e))
    by exact (fresh_redex _ _ _ _ _ _ _ Hfr).
  pose proof (proj1 (FreshTr_parts S M _ FD _) (proj1 Hfr)) as (_ & HMf & _ & HFDf).
  pose proof (menv_fresh_lookup M Lf (MkLoc Lf ρ) HMf eq_refl) as HMnone.
  assert (HSf : ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf)).
  { apply (lem_env_in_config _ _ S M _ FD _ Hgr); [done|exact (proj1 Hfr)]. }
  assert (HLLf : Lf ≠ L) by (intros ->; apply Hef; cbn [expr_names loc_names]; set_solver).
  assert (Hef' : NAtom Lf ∉ expr_names e) by (intros Hn; apply Hef; cbn [expr_names]; set_solver).
  pose proof (ls_binder_free _ _ e FD _ _ Hsb) as Hb. simpl in Hb.
  pose proof (ls_textual _ _ e Lf FD _ _ Hsb) as Htext. simpl in Htext.
  (* T-LetLoc-Advance-Field *)
  destruct (lf_inversion DD FD Dstep Θ Γ Σ C A N U L L' ρ K j t0 e τ̂ _ Hv Hc)
    as (k & Ak & Ok & HDs & Hvk & Hck & HAk & HOk & Hl0 & Hobs & HN' & HΣ0 & HU0 & Hty & Hch & Hfrc & HNo & Hres).
  pose proof Hfrc as (HΓL & HΣL & HCL & HAL & HNL' & HUL).
  assert (Hcck : ClauseComplete k) by (rewrite HDs in Hcc; by eapply (ClauseComplete_child _ _ 0 k Hcc)).
  destruct (lf_typing DD FD k Θ Γ Σ C A N U L L' ρ K j t0 e τ̂ Ak Ok Ao No Uo Lf Hvk Hcck Hck HAk HOk Hobs HΣ0 Hfrc
    Hef HSf Hb) as (HA'' & HT).
  (* the type at [ρ], from the observation *)
  assert (HTρ : ∃ τρ, TyAt DD Θ ρ τρ).
  { pose proof Hobs as Ho. unfold ObsAt in Ho. apply Observe_loc_iff in Ho as (τR & f & La & HΘR & Hp & _).
    destruct (PathOf_TypeAt _ _ Hp) as [τρ Hτρ]. exists τρ, τR. done. }
  destruct HTρ as [τρ HTρ].
  (* the annotation's location resolves: it stands in [U] (claims-walk) *)
  assert (Hc0 : ∃ c0, MRes DD Θ M (lty_loc t0) c0).
  { pose proof Hswf as (_ & _ & _ & _ & Hwalk & _). destruct (Hwalk _ HU0) as (c0 & Hc0 & _). by exists c0. }
  destruct Hc0 as [c0 Hc0].
  (* the fresh atom in each input component *)
  assert (HΣf : NAtom Lf ∉ locset_names Σ) by (intros Hn; apply HSf; by right; left).
  assert (HCf : NAtom Lf ∉ cenv_names C) by (intros Hn; apply HSf; by right; right; left).
  assert (HAf : ¬ AEnvOcc A (NAtom Lf)) by (intros Hn; apply HSf; by do 3 right; left).
  assert (HNf : NAtom Lf ∉ locset_names N) by (intros Hn; apply HSf; by do 4 right; left).
  assert (HUf : NAtom Lf ∉ locset_names U) by (intros Hn; apply HSf; by do 5 right).
  destruct (Typing_tree (DD := DD) (FD := FD) _ HT) as (D'' & HvD & HcD).
  assert (HΣρ : am_locset (repl L Lf) Σ = Σ) by (apply am_locset_fix; intros Hn; by apply HΣL).
  assert (HCρ : am_cenv (repl L Lf) C = C) by (apply am_cenv_fix; intros Hn; by apply HCL).
  assert (HAρ : AEnvEq (am_aenv (repl L Lf) A) A) by (apply am_aenv_fix; exact HAL).
  assert (HNρ : am_locset (repl L Lf) N = N) by (apply am_locset_fix; intros Hn; by apply HNL').
  assert (HUρ : am_locset (repl L Lf) U = U) by (apply am_locset_fix; intros Hn; by apply HUL).
  assert (HNtρ : am_locset (repl L Lf) Ntgt = Ntgt).
  { apply am_locset_fix. intros (x & Hx & Hn)%elem_of_locset_names. apply (HNL x Hx).
    unfold loc_names in Hn. apply elem_of_cons in Hn as [Hn|Hn]; [by injection Hn|set_solver]. }
  pose proof (Adequate_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ Hadq) as Hea.
  destruct Hea as (Hla & Hle & Hea).
  assert (HfR' : ∃ fR, A !! pos_region ρ = Some (Started fR)).
  { pose proof Hobs as Ho. unfold ObsAt in Ho. apply Observe_loc_iff in Ho as (τR & f & La & _ & _ & HfR & _).
    by exists f. }
  destruct HfR' as [fR HfR].
  exists Lf, c, cK, g, (am_aenv (repl L Lf) Ak), (am_aenv (repl L Lf) Ao), D''.
  split; [exact Hfr|]. split; [exact Hcres|]. split; [exact HcK|]. split; [exact Hvwf|]. split; [exact Hl0|].
  split; [exact Hty|]. split.
  { rewrite Hl0. exact (field_endof M S C (loc_atom (lty_loc t0)) L' ρ τρ K j (lty_ty t0) c cK g HMs
      (proj1 (proj2 Hswf)) HTρ Hty Hch Hcres HcK Hvwf). }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hr'|].
  split; [by rewrite Hr'|]. split; [exact Hsd|]. split; [exact HA''|]. split; [reflexivity|].
  split; [exact (lf_AOfSort_point DD Θ A _ _ Lf _ HsA HA'')|].
  split.
  { intros R' f Hf. rewrite lookup_am_aenv in Hf. destruct (Ao !! R') as [[|F]|] eqn:E; simpl in Hf; try done.
    injection Hf as <-. destruct (HsAo R' F E) as (τR & HτR & Hp). exists τR. split; [done|]. intros π.
    rewrite <-Hp. unfold am_fam. destruct (F π); simpl; split; intros [? ?]; by eexists. }
  split; [exact (field_mwf M S Lf L' ρ τρ c K j cK (lty_ty t0) g HMs HTρ Hcres Hty HcK Hvwf HMf)|].
  subst r'. rewrite Htext. unfold ReductPackageAt.
  cbn [sd_ren lf_sd ls_ren rn_locset rn_cenv rn_aenv rn_lty sd_QB sd_callOut sd_bound sd_atoms sd_regions sd_wdest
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
      apply elem_of_union in Hx as [Hx|Hx].
      * destruct Hdis as [Hd _]. set_solver.
      * apply elem_of_singleton in Hx as ->. by apply (HNLf Lf (replace c (MkKey K j) g) HMnone eq_refl _ Hxt).
    + intros l Hl. apply elem_of_am_locset in Hl as (y & -> & Hy). rewrite am_loc_pos. by apply (proj2 Hdis).
  - (* rp:grounded *)
    apply (grounded_lf DD Θ Γ Σ C A N U M Eout L L' ρ K j t0 e _ FD Lf (replace c (MkKey K j) g) c c0 _ Hgr Hfrc
      HMnone Hcres Hc0 HA'').
    intros a Ha Hne. rewrite (proj1 (names_amf _)). replace a with (am_name (repl L Lf) a) at 1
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
    + apply (DeclScope_replace (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) _ FD Hds). intros n Hn Hs.
      rewrite (proj1 (names_amf _)) in Hn. apply elem_of_list_fmap in Hn as (m & -> & Hm).
      destruct (decide (m = NAtom L)) as [->|Hne].
      * right. simpl. unfold repl. by rewrite decide_True.
      * left. rewrite am_name_fix by done. cbn [expr_names]. set_solver.
  - (* rp:invariant *)
    split_and!.
    + exact (field_wlog M S Lf ρ c (MkKey K j) g HMf Hlog).
    + done.
    + destruct t0 as [τ' l0]. cbn [lty_ty lty_loc] in Hl0, HU0, Hty, Hch, Hvwf |- *. rewrite Hl0 in HU0 |- *.
      exact (storewf_field Σ C A _ N U M S L' (loc_atom l0) Lf K j ρ τρ τ' c cK g HMs Hswf Hobs HN' HU0 HTρ Hty Hch
        Hcres HcK Hvwf HA'' HMf HΣf HCf HAf HNf HUf).
    + apply (adequate_ext_coh DD Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) _ _
        (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) _ S M _ FD (Some b) Hadq).
      * assert (HRold : StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion (pos_region ρ))).
        { do 3 right. left. exists (pos_region ρ), (Started fR). split; [done|by left]. }
        intros R' [Ho|Ho].
        -- destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
           ++ left. by left.
           ++ left. by right; left.
           ++ apply cenv_names_insert in Ho as [Ho|[Ho|Ho]].
              ** left. unfold loc_names, pos_names in Ho. simpl in Ho. assert (R' = pos_region ρ) as -> by set_solver. done.
              ** simpl in Ho. unfold loc_names, pos_names in Ho. simpl in Ho.
                 apply elem_of_cons in Ho as [Ho|[Ho|Ho]%elem_of_cons]; [done| |].
                 { injection Ho as ->. left. exact HRold. }
                 left. right; left. apply elem_of_locset_names. by exists (lty_loc t0).
              ** left. by right; right; left.
           ++ destruct (a_point DD Θ A (pos_region ρ) (pos_path ρ) Lf) as [A1|] eqn:E; [|done]. simpl in HA''.
              apply (AEnvOcc_proper _ _ _ (symmetry HA'')) in Ho.
              destruct (a_point_occ_elim A _ _ Lf A1 _ E Ho) as [[=]|Ho']. left. do 3 right. by left.
           ++ apply elem_of_locset_names in Ho as (x & Hx & Hn). apply elem_of_union in Hx as [Hx|Hx].
              ** left. do 4 right. left. apply elem_of_locset_names. by exists x.
              ** apply elem_of_singleton in Hx as ->. left. unfold loc_names, pos_names in Hn. simpl in Hn.
                 assert (R' = pos_region ρ) as -> by set_solver. done.
           ++ left. by do 5 right.
        -- apply elem_of_menv_names in Ho as (l & c' & Hl & Hn). apply lookup_insert_Some in Hl as [[<- _]|[_ Hl]].
           ++ left. unfold loc_names, pos_names in Hn. simpl in Hn. assert (R' = pos_region ρ) as -> by set_solver. done.
           ++ right; left. apply elem_of_menv_names. by exists l, c'.
      * intros [R' τ'] Hp. apply cenv_starts_insert in Hp as [Hp|Hp]; [|by left]. simpl in Hp.
        by apply not_elem_of_nil in Hp.
      * intros t [Ht|(l & le & Hl & Ht)]; [by left|]. simpl in Hl. apply lookup_insert_Some in Hl as [[_ <-]|[_ Hl]].
        -- simpl in Ht. apply elem_of_list_singleton in Ht as ->. right; right. exact (proj2 (proj2 Hle)).
        -- right; left. by exists l, le.
      * by apply (proj1 (ExprAdq_am (repl L Lf) DD)).
  - done.
  - intros l le Hl. rewrite lookup_insert_ne; [done|]. intros <-. apply HCf. exact (cenv_key_atom C _ le Hl).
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
  - (* rp:pending: the row of D-LetLoc-Advance-Field *)
    intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB, HDB''. injection HDB as <-. injection HDB'' as <-.
    rewrite HcD in HcB. injection HcB as <-. unfold PendUp. eexists. split; [exact Hc|]. reflexivity.
  - intros n ev Hn Hev. rewrite lookup_ge_None_2 in Hev; [done|lia].
  - (* rp:local *)
    assert (HRe : NRegion (pos_region ρ) ∈ expr_names (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e))
      by (cbn [expr_names loc_names pos_names loc_pos]; set_solver).
    split_and!.
    + intros l Hl. by apply not_elem_of_empty in Hl.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l Hl Hn. apply elem_of_union in Hl as [Hl|Hl]; [by apply Hn in Hl|]. apply elem_of_singleton in Hl as ->.
      split.
      * right. simpl. by left.
      * left. exact HRe.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l le H1 H2. apply lookup_insert_Some in H1 as [[<- <-]|[_ H1]]; [|congruence]. split.
      * split; [right; simpl; by left|left; exact HRe].
      * intros n Hn. split.
        -- intros a ->. destruct (decide (a = Lf)) as [->|Hna]; [right; simpl; by left|left].
           cbn [expr_names locexpr_names]. simpl in Hn. set_solver.
        -- intros R' ->. left. cbn [expr_names locexpr_names]. simpl in Hn. set_solver.
    + intros R' s H1 H2. exfalso.
      destruct (a_point DD Θ A (pos_region ρ) (pos_path ρ) Lf) as [A1|] eqn:E; [|done]. simpl in HA''.
      apply a_point_Some in E as (τR0 & f0 & _ & _ & HR0 & ->). specialize (HA'' R'). rewrite H1 in HA''.
      specialize (HAρ R'). rewrite H2 in HAρ.
      destruct (decide (R' = pos_region ρ)) as [->|Hne].
      * rewrite HR0 in HAρ. done.
      * rewrite lookup_insert_ne in HA'' by congruence. destruct (A !! R'); done.
    + intros q l1 l2 H1 H2 Hne. unfold ObsAt in H2. apply (Observe_proper_1 _ _ _ _ _ HAρ) in H2.
      fold (ObsAt DD Θ A q (OLoc l2)) in H2.
      destruct (point_obs_old DD Θ A _ _ Lf _ q l1 HA'' H1) as [[Hq ->]|[_ Hold]].
      * split; [left; rewrite Hq; exact HRe|right; simpl; by left].
      * exfalso. apply Hne. unfold ObsAt in Hold, H2. by injection (Observe_functional _ _ _ _ _ Hold H2).
    + intros q l1 l2 H1 H2 Hne. exfalso. apply Hne. unfold ObsAt in H1, H2.
      by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros R' s H1 H2. by rewrite H2 in H1.
Qed.

(** The package with its components existential (def:reduct-package's own
    form), at the step's own data. *)
Corollary lem_preservation_lf_package DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L L' ρ K j t0 e τ̂ Ωo Ntgt Utgt
    Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) τ̂ Ωo
    Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) Θ' S' M' r' →
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf, FieldStepOf M M' (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) r' (lf_sd L Lf L' ρ K j t0) ∧
    ReductPackage DD FD b Dstep (MkEJ Θ G Ω (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) τ̂ Ωo) Ntgt Utgt
      S M Θ' S' M' r' Eout CHole (lf_sd L Lf L' ρ K j t0).
Proof.
  intros H Hst HNL HNLf.
  destruct (lem_preservation_lf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & c & cK & g & A'' & A''' & D'' & _ & _ & _ & _ & _ & _ & _ & -> & -> & HM & _ & _ & Hsd & _ & _ & _ & _ & _ &
        Hpkg).
  exists Lf. split; [done|]. by eexists _, _, _, _, _, _, _, _.
Qed.

(** ** The package's focused nodes (the linkage of [SoCal.Results.PackageFocus])

    At the empty context the focused nodes are the two roots
    ([package_hole_root]): the reduct's derivation types [r'] at input
    [N''], and the pending update is D-LetLoc-Advance-Field's row. *)
Corollary lf_focus DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L L' ρ K j t0 e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) τ̂ Ωo
    Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) Θ' S' M' r' →
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf, FieldStepOf M M' (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) r' (lf_sd L Lf L' ρ K j t0) ∧
    ∃ N'' D'' jB'', TValid DD FD D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
      PendUp DD (PR_Field Lf ρ) Dstep N''.
Proof.
  intros H Hst HNL HNLf.
  destruct (lem_preservation_lf_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & Hsd & Hpkg).
  exists Lf. split; [done|].
  destruct (package_hole_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (N'' & D'' & jB'' & Hv & _ & _ & Hc & He & HN & HP).
  by exists N'', D'', jB''.
Qed.

(** ** The configuration's focused D-LetLoc-Advance-Field redex: the [Q = ∅] instance

    At a configuration whose focus is a D-LetLoc-Advance-Field redex, the
    package from the general theorem at [Q = ∅], against the witness's
    outputs; [cfg_ls_hyps] is stated for any [letloc] redex. The two target
    conditions are derived: no root output pending location stands on [L], a
    binder of the whole expression ([bound_not_pending]); none on [L_f], which
    lem:output-atoms and the step's freshness exclude. *)
Corollary lf_package_cfg DD FD b Θ S M E L L' ρ K j t0 e τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e)) τr →
  BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) Θ' S' M' r' →
  ∃ Lf c cK g t G Ω lr Ω' Dstep Ω0 τ0 Ωc A'' A''' D'',
    CfgWFAt DD FD b Θ S M (fill E (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e)) τr t G Ω lr Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    MRes DD Θ M (MkLoc L' ρ) c ∧ proj c [MkKey K j] = Some cK ∧
    VWF DD S (pos_child ρ (MkKey K j)) cK (lty_ty t0) g ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf ρ := replace c (MkKey K j) g]> M ∧ r' = atom_rename L Lf e ∧
    FieldStepOf M M' (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) r' (lf_sd L Lf L' ρ K j t0) ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω0 (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) τ0 Ωc)
      (ac_N Ω') (ac_U Ω') S M Θ S M' r' E CHole (lf_sd L Lf L' ρ K j t0) (tc_S G)
      (<[MkLoc Lf ρ := LAdvField (MkLoc L' ρ) K j t0]> (tc_C G)) A'' (ac_N Ω0 ∪ {[MkLoc Lf ρ]}) (ac_U Ω0) A''' ∅ D''.
Proof.
  intros Hcfg Hst. pose proof Hcfg as (_ & _ & t & G & Ω & lr & Ω' & Hw).
  destruct (cfg_ls_hyps DD FD b Θ S M E _ _ e τr t G Ω lr Ω' Hw) as (Dstep & Ω0 & τ0 & Ωc & Hs & HΩ & H).
  pose proof Hw as (_ & Hv & Hc & _ & Hsb & Hgr & (_ & Hwf & _ & _) & _ & _).
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e)) (τ := τr) t G Ω lr Ω' Hw) as Hcc.
  (* no root output pending location on L: a binder of the whole expression *)
  assert (HNL : ∀ x, x ∈ ac_N Ω' → loc_atom x ≠ L).
  { intros x Hx HxL. pose proof (bound_not_pending (DD := DD) (FD := FD) t Hv Hcc) as Hb. rewrite Hc in Hb.
    simpl in Hb. apply (Hb ltac:(destruct Hsb as (Ha & _); unfold sb_atoms in Ha; by apply NoDup_app in Ha as [? _])
      x Hx). rewrite HxL. apply elem_of_atoms_of. apply binders_fill. simpl. by left. }
  (* none on the step's fresh atom: lem:output-atoms and freshness *)
  assert (HNLf : ∀ Lf c, M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M → ∀ x, x ∈ ac_N Ω' → loc_atom x ≠ Lf).
  { intros Lf c HMn HM' x Hx HxLf.
    destruct (FieldStepOf_step DD FD Θ S M E L ρ L' K j t0 e Θ' S' M' r' Hst)
      as (Lf' & c' & cK' & g' & Hfr & _ & _ & _ & _ & _ & _ & HM'' & _).
    assert (Lf' = Lf) as ->.
    { rewrite HM' in HM''. destruct (decide (Lf' = Lf)) as [|Hne]; [done|]. exfalso.
      assert (Hl : <[MkLoc Lf ρ := c]> M !! MkLoc Lf ρ = <[MkLoc Lf' ρ := replace c' (MkKey K j) g']> M !! MkLoc Lf ρ)
        by (by rewrite HM'').
      rewrite lookup_insert, lookup_insert_ne in Hl by congruence. congruence. }
    assert (Hocc : OutOcc Ω' (NAtom Lf)).
    { right. left. apply elem_of_locset_names. exists x. split; [done|]. rewrite <-HxLf. unfold loc_names. set_solver. }
    destruct (lem_output_atoms (DD := DD) (FD := FD) t Θ G Ω _ _ Ω' Hwf Hv Hcc Hc Lf Hocc) as [He|Hst'].
    - apply (proj1 Hfr). unfold transition_names. rewrite !elem_of_app. right. right. by left.
    - by apply (lem_env_in_config G Ω S M _ FD (NAtom Lf) Hgr ltac:(done) (proj1 Hfr)). }
  destruct (lem_preservation_lf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & c & cK & g & A'' & A''' & D'' & _ & Hc0 & HcK & Hvwf & _ & _ & _ & HΘ & HS & HM & Hr & _ & Hsd & _ & _ &
        _ & _ & _ & Hpkg).
  exists Lf, c, cK, g, t, G, Ω, lr, Ω', Dstep, Ω0, τ0, Ωc, A'', A''', D''. split_and!; try done.
  apply (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
