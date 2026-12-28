(** * lem:preservation-la at a general rooted D_step

    Lean [Results/PreservationLA.lean] ([lem_preservation_la],
    [lem_preservation_la_package]).

    The contract is [PresHyps] (lem:preservation-lv's), at a D_step deriving
    [letloc L^ρ = after τ'@L'^ρ in e], rooted in a D_root of [E_out[letloc …]]
    through an explicit D₀, a finite inert set [Q] and an address. [Γ] is
    arbitrary and [Q] may be nonempty. No configuration is assumed, and neither
    are a future consumer, the written-index bound after the traversal or a
    store invariant at an interior judgment. The statement's two target
    conditions are explicit hypotheses: no member of [N_tgt] is built on [L] or
    on [L_f].

    The step is the actual D-LetLoc-After contraction ([AfterStepOf_step]): its
    fresh atom [L_f], the argument's resolution [c = M(L'^ρ)], the traversal
    from [c] at [ρ] and [τ'] with end cursor [c'], the binding [c'], and the
    exact lexical reduct [atom_rename L L_f e] ([ls_textual]).

    - [la_inversion]: T-LetLoc-After, its continuation premise at
      [C[L^ρ ↦ after τ'@L'^ρ]], [A]'s descendant override at [ρ] and [N ∪ L]'s
      family beneath [ρ] (no subtraction).
    - [la_typing]: lem:rename-atom on the continuation at its own components.
    - [la_root_bounds]: the written-index bound (†) at [ρ] and the two
      family-wide bounds, derived. At [π = ε], [la_dagger_root]. At a nonempty
      [π = π₀.κ], the factored-field consumer at D_root
      ([lem_future_claim_rooted]), lem:live-prefix and lem:field-projection
      give the parent entry pending with its projection identified, and
      [la_dagger_deep] closes. lem:family-frontier and
      lem:advance-claim-below are applied at D_root and D₀'s own node; their
      conclusions read only [N], [U], [M] and [S], which D_step shares with
      the root.
    - [lem_preservation_la]: the complete package;
      [lem_preservation_la_package]: the existential form; [la_focus]: the
      focused nodes; [la_package_cfg]: the configuration's [Q = ∅] instance,
      the two target conditions derived. *)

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
  Results.TransportDefs Results.PackageFocus Results.PackageFocusCases Results.ClaimBelow Results.ClaimDescends
  Results.FamilyFrontier Results.AdvanceClaimBelow Results.PreservationLT Results.PreservationLF Results.ChainForward
  Results.LivePrefix Results.FutureClaimBranch Results.LABridge Results.StoreTags Results.StoreAfter.

(** The rule's pending set: [N] and [a]'s family beneath [ρ], no subtraction. *)
Definition AfterN (DD : Decls) (Θ : Theta) (N : LocSet) (a : Atom) (ρ : Pos) (x : Loc) : Prop :=
  x ∈ N ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc a (MkPos (pos_region ρ) q).

(** ** Inversion at the redex *)

Theorem la_inversion DD FD Dstep Θ Γ Σ C A N U L L' ρ τ' e τ̂ Ωo :
  TValid DD FD Dstep →
  tconcl Dstep = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ωo) →
  ∃ k Ak Nk Ok,
    Dstep = RNode (MkTLabel RAfter (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U)
      (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ωo))) [k] ∧
    TValid DD FD k ∧
    tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ (<[MkLoc L ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> C)) (MkAlCtx Ak Nk U) e τ̂ Ok) ∧
    opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) (Some Ak) ∧
    (∀ x, x ∈ Nk ↔ AfterN DD Θ N L ρ x) ∧ AlCtxEq Ωo Ok ∧
    ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) ∧ MkLoc L' ρ ∈ Σ ∧ TyAt DD Θ ρ τ' ∧
    MkLoc L' ρ ∈ U ∧ MkLoc L' ρ ∉ N ∧
    (∀ πc Lx, PathsAt DD Θ ρ πc → πc ≠ [] → MkLoc Lx (pos_extend ρ πc) ∉ N) ∧
    FreshCtx (NAtom L) (MkTyCtx Γ Σ C) (MkAlCtx A N U) ∧ MkLoc L ρ ∉ ac_N Ωo ∧ lty_loc τ̂ ≠ MkLoc L ρ.
Proof.
  intros Hv Hc. destruct (tinv_after (DD := DD) (FD := FD) Dstep Θ Γ Σ C A N U _ _ e τ̂ Ωo Hv Hc)
    as (k & -> & Hr & Hvk & Hp).
  apply ExpPrem_inv in Hp as (G' & Ak & Nk & Uk & Ok & Hck & <- & HAk & HNk & <- & HOk).
  pose proof Hr as Hr'. simpl in Hr'.
  destruct Hr' as (_ & Hobs & HΣ & Hτ & HU & HN & _ & Hsole & Hfr & HNo & Hres).
  exists k, Ak, Nk, Ok. split_and!; try done.
Qed.

(** ** The continuation's names, and its freshness for [L_f] *)

Lemma la_static_fresh DD Θ Γ Σ C A N U L L' ρ τ' Ak Nk Lf :
  ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf) → Lf ≠ L → ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) →
  opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) (Some Ak) →
  (∀ x, x ∈ Nk ↔ AfterN DD Θ N L ρ x) →
  ¬ StaticOcc (MkTyCtx Γ Σ (<[MkLoc L ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> C)) (MkAlCtx Ak Nk U) (NAtom Lf).
Proof.
  intros HS Hne Hobs HAk HNk.
  assert (HL' : L' ≠ Lf).
  { intros ->. apply HS. do 3 right. left. unfold ObsAt in Hobs.
    apply Observe_loc_iff in Hobs as (τR & f & La & _ & _ & HfR & Hfa & Hl). injection Hl as -> _.
    exists (pos_region ρ), (Started f). split; [done|]. right. by exists (pos_path ρ), La. }
  intros [H|[H|[H|[H|[H|H]]]]]; simpl in H.
  - apply HS. by left.
  - apply HS. by right; left.
  - apply cenv_names_insert in H as [H|[H|H]].
    + unfold loc_names in H. simpl in H. set_solver.
    + simpl in H. unfold lty_names, loc_names in H. simpl in H. set_solver.
    + apply HS. by right; right; left.
  - destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) as [A1|] eqn:E; [|done]. simpl in HAk.
    apply (AEnvOcc_proper _ _ _ (symmetry HAk)) in H.
    destruct (a_desc_occ_elim A _ _ L A1 (NAtom Lf) E H) as [[= ->]|H']; [done|].
    apply HS. do 3 right. by left.
  - apply elem_of_locset_names in H as (x & Hx & Hn). apply HNk in Hx as [Hx|(q & _ & ->)].
    + apply HS. do 4 right. left. apply elem_of_locset_names. by exists x.
    + unfold loc_names in Hn. simpl in Hn. set_solver.
  - apply HS. by do 5 right.
Qed.

(** The renamed pending set: [L]'s family carried to [L_f]. *)
Lemma la_family_ren DD Θ N L Lf ρ Nk :
  NAtom L ∉ locset_names N → (∀ x, x ∈ Nk ↔ AfterN DD Θ N L ρ x) →
  ∀ x, x ∈ am_locset (repl L Lf) Nk ↔ AfterN DD Θ N Lf ρ x.
Proof.
  intros HN HNk x. rewrite elem_of_am_locset. unfold AfterN. split.
  - intros (y & -> & Hy). apply HNk in Hy as [Hy|(q & Hq & ->)].
    + left. rewrite am_loc_fix; [done|]. intros Ha. apply HN. apply elem_of_locset_names. exists y. split; [done|].
      unfold loc_names. rewrite Ha. set_solver.
    + right. exists q. split; [done|]. unfold am_loc, repl. simpl. by rewrite decide_True.
  - intros [Hx|(q & Hq & ->)].
    + exists x. split.
      * symmetry. apply am_loc_fix. intros Ha. apply HN. apply elem_of_locset_names. exists x. split; [done|].
        unfold loc_names. rewrite Ha. set_solver.
      * apply HNk. by left.
    + exists (MkLoc L (MkPos (pos_region ρ) q)). split; [unfold am_loc, repl; simpl; by rewrite decide_True|].
      apply HNk. right. by exists q.
Qed.

(** ** Typing of the exact reduct *)

Theorem la_typing DD FD k Θ Γ Σ C A N U L L' ρ τ' e τ̂ Ak Nk Ok Ao No Uo Lf :
  TValid DD FD k → ClauseComplete k →
  tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ (<[MkLoc L ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> C)) (MkAlCtx Ak Nk U) e τ̂ Ok) →
  opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) (Some Ak) →
  (∀ x, x ∈ Nk ↔ AfterN DD Θ N L ρ x) → AlCtxEq (MkAlCtx Ao No Uo) Ok →
  ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) → FreshCtx (NAtom L) (MkTyCtx Γ Σ C) (MkAlCtx A N U) →
  NAtom Lf ∉ expr_names (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) →
  ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf) → NAtom L ∉ expr_binders e →
  opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf) (Some (am_aenv (repl L Lf) Ak)) ∧
  Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ (<[MkLoc Lf ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> C))
    (MkAlCtx (am_aenv (repl L Lf) Ak) (am_locset (repl L Lf) Nk) U) (am_expr (repl L Lf) e)
    (am_lty (repl L Lf) τ̂) (MkAlCtx (am_aenv (repl L Lf) Ao) (am_locset (repl L Lf) No) (am_locset (repl L Lf) Uo)))).
Proof.
  intros Hvk Hcck Hck HAk HNk HOk Hobs Hfr Hef HSf Hb.
  assert (HLLf : Lf ≠ L) by (intros ->; apply Hef; cbn [expr_names loc_names]; set_solver).
  assert (HL'f : L' ≠ Lf).
  { intros ->. apply HSf. do 3 right. left. unfold ObsAt in Hobs.
    apply Observe_loc_iff in Hobs as (τR & f & La & _ & _ & HfR & Hfa & Hl). injection Hl as -> _.
    exists (pos_region ρ), (Started f). split; [done|]. right. by exists (pos_path ρ), La. }
  assert (Hef' : NAtom Lf ∉ expr_names e) by (intros H; apply Hef; cbn [expr_names]; set_solver).
  pose proof Hfr as (HΓ & HΣ & HC & HAf & HN & HUf).
  assert (HL'L : L' ≠ L).
  { intros ->. apply HAf. unfold ObsAt in Hobs.
    apply Observe_loc_iff in Hobs as (τR & f & La & _ & _ & HfR & Hfa & Hl). injection Hl as -> _.
    exists (pos_region ρ), (Started f). split; [done|]. right. by exists (pos_path ρ), La. }
  destruct (lem_rename_atom DD FD L Lf k Θ _ _ e τ̂ Ok Hvk Hcck Hck Hef'
    (la_static_fresh DD Θ Γ Σ C A N U L L' ρ τ' Ak Nk Lf HSf HLLf Hobs HAk HNk) Hb) as (Hv1 & _ & Hc1 & Htext).
  split.
  { pose proof (a_desc_am (f := repl L Lf) DD Θ A _ _ L Ak HAk) as H. rewrite am_aenv_fix in H by exact HAf.
    assert (Hr : repl L Lf L = Lf) by (unfold repl; by rewrite decide_True). by rewrite Hr in H. }
  pose proof (tree_Typing (DD := DD) (FD := FD) _ Hv1) as HT. rewrite Hc1, Htext in HT.
  apply (Typing_proper (DD := DD) (FD := FD) _ HT).
  (* the constraint environment: the transposition, at a key image *)
  assert (HCf : am_cenv (repl L Lf) (<[MkLoc L ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> C) =
                <[MkLoc Lf ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> C).
  { rewrite (am_cenv_agree (repl L Lf) (swp L Lf)).
    - rewrite (am_cenv_insert (f := swp L Lf) (g := swp L Lf)).
      assert (H1 : swp L Lf L = Lf) by (unfold swp; by rewrite decide_True).
      assert (H2 : swp L Lf L' = L') by (unfold swp; rewrite !decide_False; congruence).
      assert (H4 : am_lty (swp L Lf) (MkLTy τ' (MkLoc L' ρ)) = MkLTy τ' (MkLoc L' ρ))
        by (unfold am_lty, am_loc; simpl; by rewrite H2).
      unfold am_le. rewrite H4. unfold am_loc at 1. simpl. rewrite H1. f_equal.
      rewrite (am_cenv_agree (swp L Lf) (λ a, a)); [apply am_cenv_id|]. intros a Ha. unfold swp.
      rewrite !decide_False; [done| |]; intros ->; [apply HSf; by right; right; left|by apply HC].
    - intros a Ha. apply repl_swp. intros ->. apply cenv_names_insert in Ha as [Ha|[Ha|Ha]].
      + unfold loc_names in Ha. simpl in Ha. set_solver.
      + simpl in Ha. unfold lty_names, loc_names in Ha. simpl in Ha. set_solver.
      + apply HSf. by right; right; left. }
  destruct HOk as (HA & HN' & HU').
  unfold JudgEq, EJEq, AlCtxEq, am_tyctx, am_alctx. simpl. split_and!; [done| |done|done| |done|done| | | ].
  - rewrite HCf, am_tenv_fix, am_locset_fix; [done| |]; intros H; [by apply HΣ|by apply HΓ].
  - by rewrite am_locset_fix by (intros H; by apply HUf).
  - apply am_aenv_proper_g. by symmetry.
  - simpl in HN'. by rewrite <-HN'.
  - simpl in HU'. by rewrite <-HU'.
Qed.

(** ** Containment at the reduct *)

(** [C''], [A''], [N''] gain only [L_f] and [R], both names of the new key of
    [M'']; [L'] is a name of [M], which resolves [L'^ρ]. *)
Lemma grounded_la DD Θ Γ Σ C A N U M Eout L L' ρ τ' e e'' FD Lf c1 c0 N'' A'' :
  Grounded (MkTyCtx Γ Σ C) (MkAlCtx A N U) M (fill Eout (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)) FD →
  FreshCtx (NAtom L) (MkTyCtx Γ Σ C) (MkAlCtx A N U) → M !! MkLoc Lf ρ = None →
  MRes DD Θ M (MkLoc L' ρ) c0 →
  opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf) (Some A'') →
  (∀ x, x ∈ N'' → x ∈ N ∨ (loc_atom x = Lf ∧ pos_region (loc_pos x) = pos_region ρ)) →
  (∀ a, a ∈ expr_names e → a ≠ NAtom L → a ∈ expr_names e'') →
  Grounded (MkTyCtx Γ Σ (<[MkLoc Lf ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> C)) (MkAlCtx A'' N'' U)
    (<[MkLoc Lf ρ := c1]> M) (fill Eout e'') FD.
Proof.
  intros Hgr Hfr HMn Hc0 HA HN He a Hs Ho.
  assert (Hnew : a = NAtom Lf ∨ a = NRegion (pos_region ρ) →
    a ∈ menv_names (<[MkLoc Lf ρ := c1]> M) ++ expr_names (fill Eout e'') ++ fundecls_names FD).
  { intros Ha. apply elem_of_app. left. apply menv_names_insert_key. unfold loc_names, pos_names. simpl.
    destruct Ha as [->| ->]; set_solver. }
  assert (HL' : NAtom L' ∈ menv_names (<[MkLoc Lf ρ := c1]> M)).
  { apply menv_names_insert_old; [done|]. destruct Hc0 as (π0 & π1 & τR & τ0 & c2 & Hk & _).
    apply elem_of_menv_names. eexists _, c2. split; [exact Hk|]. unfold loc_names. set_solver. }
  assert (Hold : StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) a →
    a ∈ menv_names (<[MkLoc Lf ρ := c1]> M) ++ expr_names (fill Eout e'') ++ fundecls_names FD).
  { intros Ho'. pose proof (Hgr a Hs Ho') as Hin. apply elem_of_app in Hin as [Hin|Hin].
    { apply elem_of_app. left. by apply menv_names_insert_old. }
    apply elem_of_app in Hin as [Hin|Hin]; [|apply elem_of_app; right; apply elem_of_app; by right].
    apply (fill_names_inv Eout _ e'') in Hin as [Hin|Hin]; [apply elem_of_app; right; apply elem_of_app; by left|].
    assert (Hin' : a = NAtom L ∨ a = NRegion (pos_region ρ) ∨ a = NAtom L' ∨ a ∈ expr_names e).
    { cbn [expr_names loc_names pos_names locexpr_names lty_names lty_loc loc_atom loc_pos] in Hin. set_solver. }
    destruct Hin' as [->|[->|[->|Hin']]].
    - exfalso. by apply (fresh_ctx_static_n (NAtom L) _ _ Hfr).
    - apply Hnew. by right.
    - apply elem_of_app. by left.
    - destruct (decide (a = NAtom L)) as [->|Hne]; [exfalso; by apply (fresh_ctx_static_n (NAtom L) _ _ Hfr)|].
      apply elem_of_app. right. apply elem_of_app. left. apply expr_names_fill. by apply He. }
  destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
  - apply Hold. by left.
  - apply Hold. by right; left.
  - apply cenv_names_insert in Ho as [Ho|[Ho|Ho]].
    + apply Hnew. unfold loc_names, pos_names in Ho. simpl in Ho. set_solver.
    + simpl in Ho. unfold lty_names, loc_names, pos_names in Ho. simpl in Ho.
      apply elem_of_cons in Ho as [->|Ho]; [apply elem_of_app; by left|]. apply Hnew. set_solver.
    + apply Hold. by right; right; left.
  - destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf) as [A1|] eqn:E; [|done]. simpl in HA.
    apply (AEnvOcc_proper _ _ _ (symmetry HA)) in Ho.
    destruct (a_desc_occ_elim A _ _ Lf A1 a E Ho) as [->|Ho']; [apply Hnew; by left|].
    apply Hold. do 3 right. by left.
  - apply elem_of_locset_names in Ho as (x & Hx & Hn). destruct (HN x Hx) as [Hx'|[Ha Hr]].
    + apply Hold. do 4 right. left. apply elem_of_locset_names. by exists x.
    + apply Hnew. destruct x as [ax [rx πx]]. simpl in Ha, Hr. subst. unfold loc_names, pos_names in Hn. simpl in Hn.
      set_solver.
  - apply Hold. by do 5 right.
Qed.

(** ** The written-index bounds *)

(** The bound (†) at [ρ], the frontier bound at every path of the type at [ρ]
    (the empty path included), and lem:advance-claim-below, parts 1 and 3, at
    every consumable descendant, all at the traversal's end [c']: derived, not
    assumed.
    - [π = ε]: [la_dagger_root].
    - [π = π₀.κ]: the factored-field consumer at D_root
      ([lem_future_claim_rooted]) names [L_v]; lem:live-prefix puts the parent
      entry [E] in the root's [N] and its chain's links below [j];
      lem:field-projection identifies [E]'s projection at [κ] with [M(L_v^ρ)];
      [la_dagger_deep] closes at D_step's own input, which the rooted relation
      equates in [N] and, at the observations a location answers, in [A].
    - The family-wide bounds: lem:advance-claim-below and lem:family-frontier
      at D_root and D₀'s own node, with the root's restored store well-formedness. *)
Theorem la_root_bounds DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L L' ρ τ' e τ̂ Ωo Ntgt Utgt c c' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ωo
    Ntgt Utgt →
  MRes DD Θ M (MkLoc L' ρ) c → VWF DD S ρ c τ' c' →
  (Z.of_nat (cur_idx c') > max_idx S ρ)%Z ∧
  (∀ πc, PathOf DD τ' πc → ∃ k, root_at c' πc = Some k ∧ (Z.of_nat k > max_idx S (pos_extend ρ πc))%Z) ∧
  (∀ πd Lu, PathOf DD τ' πd → πd ≠ [] → MkLoc Lu (pos_extend ρ πd) ∈ ac_U Ω →
     ∃ κ, πd = [κ] ∧ ∀ ce τκ πe, EndOf DD Θ S M (MkLoc Lu (pos_extend ρ πd)) ce →
       TypeAt DD τ' πd τκ → PathOf DD τκ πe →
       ∃ a b, root_at ce πe = Some a ∧ root_at c' (πd ++ πe) = Some b ∧ a ≤ b).
Proof.
  intros H Hc Hvw.
  pose proof (ph_wf H) as Hwf. pose proof (ph_swf H) as Hswf.
  pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hcs0.
  pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
  pose proof (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & _).
  pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HMs.
  destruct (ph_rooted_facts H) as (_ & HsA & _).
  pose proof (ph_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hvr.
  pose proof (ph_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hccr.
  destruct G as [Γ Σ C], Ω as [A N U].
  destruct (la_inversion DD FD Dstep Θ Γ Σ C A N U L L' ρ τ' e τ̂ Ωo Hv Hcs0)
    as (k & Ak & Nk & Ok & _ & _ & _ & _ & _ & _ & Hobs & _ & HTρ & _ & HN' & _ & _ & _ & _).
  assert (Hfront : Front DD Θ S M N (MkLoc L' ρ) c') by (eapply Front_traversal; [exact HN'|exact Hc|exact HTρ|exact Hvw]).
  (* the root and the actual After occurrence D₀ *)
  destruct (rooted_node b M Dstep Droot D0 Q p Hvr Hccr (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as
    (Θ1 & G1 & Ωr & er & τr & Ωr' & Ω0 & e0 & τ0 & Ω0' & Ω1 & Ω1' & Hcr & Hdis & Hsb & Hpth & Hs & Hv0 & Hcc0 & Hc0 &
     HΩ0 & Hrel & Hvs & Hccs & Hcs & HΩ & HΩ' & HQ & Hres & HNe & HUe & Hup & _).
  rewrite Hcs0 in Hcs. injection Hcs as <- <- <- <- <- <-.
  destruct (ph_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Gr & Ωr2 & τr2 & Ωr2' & Hcr2 & Hsort).
  rewrite Hcr in Hcr2. injection Hcr2 as HG2 HΩr2 Her Hτr2 HΩr2'. subst Gr Ωr2 τr2 Ωr2'.
  pose proof (Hup S Hswf) as HswfR.
  assert (HobsR : Observe DD Θ (ac_A Ωr) (pos_region ρ) (pos_path ρ) (OLoc (MkLoc L' ρ))).
  { apply (Observe_proper_1 (a_restore Q A)); [exact Hres|]. by apply observe_restore_loc. }
  destruct (observe_root_of DD Θ _ _ _ _ Hsort HobsR) as (E0 & HE0).
  assert (Hout : ∀ y, y ∈ ac_U Ωr' → pos_path (loc_pos y) = []) by (destruct Hdis as [_ Hd]; exact Hd).
  assert (HN0r : ac_N Ωr = N) by (simpl in HNe; by rewrite HNe).
  assert (HFr : Front DD Θ S M (ac_N Ωr) (MkLoc L' ρ) c') by (rewrite HN0r; exact Hfront).
  (* (†) *)
  assert (Hdag : (Z.of_nat (cur_idx c') > max_idx S ρ)%Z).
  { destruct (decide (pos_path ρ = [])) as [Hp0|Hne].
    - exact (la_dagger_root Σ C A N U M S L' ρ c' HMs Hswf Hwf Hlog HsA Hobs Hp0 Hfront).
    - destruct (exists_last Hne) as (π0 & [DC j] & Hπ).
      assert (Hl : loc_pos (MkLoc L ρ) = MkPos (pos_region ρ) (π0 ++ [MkKey DC j])).
      { simpl. rewrite <-Hπ. by rewrite pos_eta. }
      destruct (lem_future_claim_rooted DD FD b Θ S M Eout Dstep Droot D0 Q p _ _ _ _ _ _ _ _ _ _ π0 DC j H Hl)
        as (Ωr3 & τr3 & Ωr3' & Ω3 & Ω3' & Hcr3 & _ & _ & _ & _ & _ & Br & _ & _ & Hffc).
      rewrite Hcr in Hcr3. injection Hcr3 as HΩr3 Hτr3 HΩr3'. subst Ωr3 τr3 Ωr3'.
      destruct Hffc as (Lv & cc & lC & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & -> & Hlabc & _ & HN0 & HN1 & _ & _ &
        _ & Hj1 & Hj2 & _ & E & HE & HRoot).
      destruct Gc as [Γc Σc Cc], Ωc as [Ac Nc Uc], Ωc' as [Ac' Nc' Uc'].
      assert (Hrd : Rule_Data DD τs Ls Ls' (MkEJ Θc (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc)
        (EData DC (MkLoc Lv (MkPos (pos_region ρ) π0)) args) τC (MkAlCtx Ac' Nc' Uc'))).
      { pose proof Hlabc as Hl0. unfold label_at in Hl0. destruct (subtree_at Droot cc) as [s0|] eqn:Hs0; [|done].
        injection Hl0 as Hl0. pose proof (TValid_subtree _ _ _ Hvr Hs0) as Hvs0. destruct s0 as [lab0 ks0].
        simpl in Hl0. subst lab0. exact (TValid_RuleConcl _ _ Hvs0). }
      assert (Hfc : FieldConsumes DD Droot cc (MkLoc Lv (pos_extend (MkPos (pos_region ρ) π0) [MkKey DC j]))
        (MkLoc Lv (MkPos (pos_region ρ) π0)) (MkKey DC j)).
      { exists τs, Ls, Ls', Θc, Γc, Σc, Cc, Ac, Nc, Uc, DC, args, τC, Ac', Nc', Uc', j. split_and!; try done. }
      pose proof (ChainRoot_seq _ _ _ HRoot) as (Hpos & r & ls & Hls0 & Hlsr & Hlinks).
      pose proof HE as HE'. unfold ObsAt in HE'. simpl in HE'.
      assert (HEp : loc_pos E = MkPos (pos_region ρ) π0).
      { apply Observe_loc_iff in HE' as (τR & f & La & _ & _ & _ & _ & ->). done. }
      rewrite HEp in Hlinks. cbn [loc_atom] in Hls0.
      destruct (lem_live_prefix DD FD Droot Θ (MkTyCtx Γ Σ C) Ωr _ τr Ωr' S M _ _ (MkPos (pos_region ρ) π0) DC j E Lv cc
        Hwf Hlog Hvr Hccr Hcr Hsort HMs HswfR Hsb HE HRoot HN0 HN1 Hfc r ls Hls0 Hlsr Hlinks) as (HlN & HlC & Hrj).
      assert (HEN : E ∈ ac_N Ωr).
      { pose proof (HlN r ltac:(lia)) as H1. rewrite Hlsr, <-HEp in H1. by destruct E. }
      pose proof HswfR as (_ & Hcre & _ & Hnur & _).
      assert (HMDE : MDef DD Θ M E) by (destruct (Hnur _ HEN) as (cE & HcE & _); by exists cE).
      assert (HMDv : MDef DD Θ M (MkLoc Lv (MkPos (pos_region ρ) (π0 ++ [MkKey DC j]))))
        by (destruct (Hnur _ HN1) as (cv & Hcv & _); by exists cv).
      assert (Hproj := proj2 (lem_field_projection (DD := DD) (Θ := Θ) S C (ac_A Ωr) (ac_N Ωr) M (pos_region ρ) π0 DC j E Lv
        (proj2 Hlog) Hsort HMs Hcre HE' HRoot HN1 HMDE HMDv
        (ex_intro _ r (ex_intro _ ls (conj Hls0 (conj Hlsr (λ i H1 H2, match HlC i H1 H2 with
           ex_intro _ t1 Ht1 => ex_intro _ i (ex_intro _ t1 (conj (ltac:(lia) : i < j) Ht1)) end))))))).
      (* back at D_step's own input *)
      assert (HEA : ObsAt DD Θ A (MkPos (pos_region ρ) π0) (OLoc E)).
      { unfold ObsAt. simpl. apply (proj1 (observe_restore_loc DD Θ Q A _ _ _)).
        apply (Observe_proper_1 (ac_A Ωr)); [by symmetry|exact HE']. }
      assert (Hρe : MkPos (pos_region ρ) (π0 ++ [MkKey DC j]) = ρ) by (rewrite <-Hπ; by rewrite pos_eta).
      rewrite Hρe in HN1, Hproj. rewrite HN0r in HEN, HN1.
      exact (la_dagger_deep Σ C A N U M S L' Lv ρ τ' c c' π0 (MkKey DC j) E Hswf HMs Hobs HTρ HN' Hc Hvw Hπ HEA HEN HN1 Hproj). }
  (* the actual occurrence D₀ *)
  destruct Ω0 as [A0 N0 U0].
  destruct (tinv_after (DD := DD) (FD := FD) D0 Θ Γ Σ C A0 N0 U0 _ _ e τ̂ Ω0' Hv0 Hc0) as (k0 & HD0 & _).
  assert (HJ : label_at Droot p = Some (MkTLabel RAfter
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A0 N0 U0) (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ω0')))).
  { unfold label_at. rewrite Hs, HD0. done. }
  destruct HΩ0 as (HA0 & HN0 & HU0). simpl in HA0, HN0, HU0.
  split_and!.
  - exact Hdag.
  - intros πc Hπc. destruct (decide (πc = [])) as [->|Hne].
    + exists (cur_idx c'). split; [done|]. by rewrite pos_extend_nil.
    + exact (lem_family_frontier_after (DD := DD) (FD := FD) Droot Θ (MkTyCtx Γ Σ C) Ωr er τr Ωr' Hvr Hccr Hcr
        S M (b_atom b) (b_reg b) Hwf Hlog Hsort HMs HswfR Hsb Hout ρ E0 HE0 p Θ (MkTyCtx Γ Σ C)
        (MkAlCtx A0 N0 U0) (MkLoc L ρ) (MkLTy τ' (MkLoc L' ρ)) e τ̂ Ω0' HJ HA0 HN0 HU0 eq_refl τ' c' HTρ HFr Hdag
        πc Hπc Hne).
  - intros πd Lu Hπd Hne HU.
    destruct (lem_advance_claim_below_after (DD := DD) (FD := FD) Droot Θ (MkTyCtx Γ Σ C) Ωr er τr Ωr' Hvr Hccr Hcr
      S M (b_atom b) (b_reg b) Hwf Hlog Hsort HMs HswfR Hsb Hout ρ E0 HE0 p Θ (MkTyCtx Γ Σ C)
      (MkAlCtx A0 N0 U0) (MkLoc L ρ) (MkLTy τ' (MkLoc L' ρ)) e τ̂ Ω0' HJ HA0 HN0 HU0 eq_refl τ' πd Lu HTρ Hπd Hne
      ltac:(simpl in HUe; by rewrite <-HUe))
      as ((K2 & jj & _ & -> & _) & _ & _ & H4).
    exists (MkKey K2 jj). split; [done|]. intros ce τκ πe Hce Hτκ Hπe. exact (H4 ce c' Hce HFr τκ πe Hτκ Hπe).
Qed.

(** ** lem:preservation-la *)

Theorem lem_preservation_la DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L L' ρ τ' e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ωo
    Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) Θ' S' M' r' →
  (* the statement's two target conditions *)
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf c c' N'' A'' A''' D'',
    (* the actual step: its fresh atom, the argument's cursor, the traversal *)
    FreshForTransition Θ S M Eout (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) FD (NAtom Lf) ∧
    MRes DD Θ M (MkLoc L' ρ) c ∧ VWF DD S ρ c τ' c' ∧
    (* the traversal's end is the argument's end and frontier *)
    EndOf DD Θ S M (MkLoc L' ρ) c' ∧ Front DD Θ S M (ac_N Ω) (MkLoc L' ρ) c' ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf ρ := c']> M ∧ r' = atom_rename L Lf e ∧
    (* the bridge to the textual renaming *)
    r' = am_expr (repl L Lf) e ∧
    (* the step's own data *)
    AfterStepOf M M' (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) r' (la_sd L Lf L' ρ τ') ∧
    (* N'' = N ∪ L_f's family beneath ρ; A'' the override; A''' = A_oρ *)
    (∀ x, x ∈ N'' ↔ AfterN DD Θ (ac_N Ω) Lf ρ x) ∧
    opt_rel AEnvEq (a_desc DD Θ (ac_A Ω) (pos_region ρ) (pos_path ρ) Lf) (Some A'') ∧
    A''' = am_aenv (repl L Lf) (ac_A Ωo) ∧
    (* the bound (†) *)
    (Z.of_nat (cur_idx c') > max_idx S ρ)%Z ∧
    (* the sorts *)
    AOfSort DD Θ A'' ∧ AOfSort DD Θ A''' ∧ MWF DD Θ M' ∧
    (* def:reduct-package *)
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ωo) Ntgt Utgt
      S M Θ S M' r' Eout CHole (la_sd L Lf L' ρ τ') (tc_S G)
      (<[MkLoc Lf ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> (tc_C G))
      A'' N'' (ac_U Ω) A''' ∅ D''.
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
  destruct (AfterStepOf_step DD FD Θ S M Eout L ρ L' τ' e Θ' S' M' r' Hst)
    as (Lf & c & c' & Hfr & Hcres & Hvw & -> & -> & HM' & Hr' & Hsd). subst M'.
  (* the bounds, before the components are destructed *)
  destruct (la_root_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ L L' ρ τ' e τ̂ _ _ _ c c' H Hcres Hvw) as (Hdag & Hff & Hacb).
  destruct G as [Γ Σ C], Ω as [A N U], Ωo as [Ao No Uo].
  (* the fresh atom *)
  assert (Hef : NAtom Lf ∉ expr_names (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e))
    by exact (fresh_redex _ _ _ _ _ _ _ Hfr).
  pose proof (proj1 (FreshTr_parts S M _ FD _) (proj1 Hfr)) as (_ & HMf & _ & HFDf).
  pose proof (menv_fresh_lookup M Lf (MkLoc Lf ρ) HMf eq_refl) as HMnone.
  assert (HSf : ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom Lf)).
  { apply (lem_env_in_config _ _ S M _ FD _ Hgr); [done|exact (proj1 Hfr)]. }
  assert (HLLf : Lf ≠ L) by (intros ->; apply Hef; cbn [expr_names loc_names]; set_solver).
  assert (Hef' : NAtom Lf ∉ expr_names e) by (intros Hn; apply Hef; cbn [expr_names]; set_solver).
  pose proof (ls_binder_free _ _ e FD _ _ Hsb) as Hb. simpl in Hb.
  pose proof (ls_textual _ _ e Lf FD _ _ Hsb) as Htext. simpl in Htext.
  (* T-LetLoc-After *)
  destruct (la_inversion DD FD Dstep Θ Γ Σ C A N U L L' ρ τ' e τ̂ _ Hv Hc)
    as (k & Ak & Nk & Ok & HDs & Hvk & Hck & HAk & HNk & HOk & Hobs & HΣ0 & HTρ & HU0 & HN' & Hsole & Hfrc & HNo & Hres).
  pose proof Hfrc as (HΓL & HΣL & HCL & HAL & HNL' & HUL).
  assert (Hcck : ClauseComplete k) by (rewrite HDs in Hcc; by eapply (ClauseComplete_child _ _ 0 k Hcc)).
  destruct (la_typing DD FD k Θ Γ Σ C A N U L L' ρ τ' e τ̂ Ak Nk Ok Ao No Uo Lf Hvk Hcck Hck HAk HNk HOk Hobs Hfrc
    Hef HSf Hb) as (HA'' & HT).
  (* the fresh atom in each input component *)
  assert (HΣf : NAtom Lf ∉ locset_names Σ) by (intros Hn; apply HSf; by right; left).
  assert (HCf : NAtom Lf ∉ cenv_names C) by (intros Hn; apply HSf; by right; right; left).
  assert (HAf : ¬ AEnvOcc A (NAtom Lf)) by (intros Hn; apply HSf; by do 3 right; left).
  assert (HNf : NAtom Lf ∉ locset_names N) by (intros Hn; apply HSf; by do 4 right; left).
  assert (HUf : NAtom Lf ∉ locset_names U) by (intros Hn; apply HSf; by do 5 right).
  pose proof (la_family_ren DD Θ N L Lf ρ Nk HNL' HNk) as HN''.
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
  exists Lf, c, c', (am_locset (repl L Lf) Nk), (am_aenv (repl L Lf) Ak), (am_aenv (repl L Lf) Ao), D''.
  split; [exact Hfr|]. split; [exact Hcres|]. split; [exact Hvw|].
  destruct (after_end_front S M N L' ρ τ' c c' HTρ Hcres Hvw HN') as [HEnd HFront].
  split; [exact HEnd|]. split; [exact HFront|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hr'|].
  split; [by rewrite Hr'|]. split; [exact Hsd|]. split; [exact HN''|]. split; [exact HA''|]. split; [reflexivity|].
  split; [exact Hdag|].
  split; [exact (lt_AOfSort_desc DD Θ A _ _ Lf _ HsA HA'')|].
  split.
  { intros R' f Hf. rewrite lookup_am_aenv in Hf. destruct (Ao !! R') as [[|F]|] eqn:E; simpl in Hf; try done.
    injection Hf as <-. destruct (HsAo R' F E) as (τR & HτR & Hp). exists τR. split; [done|]. intros π.
    rewrite <-Hp. unfold am_fam. destruct (F π); simpl; split; intros [? ?]; by eexists. }
  split; [exact (after_mwf M S Lf ρ τ' c c' HMs HTρ Hvw HMf)|].
  subst r'. rewrite Htext. unfold ReductPackageAt.
  cbn [sd_ren la_sd ls_ren rn_locset rn_cenv rn_aenv rn_lty sd_QB sd_callOut sd_bound sd_atoms sd_regions sd_wdest
    sd_row ej_theta ej_ty ej_in ej_out ej_e ej_t tc_G tc_S tc_C ac_A ac_N ac_U].
  rewrite HΣρ, HCρ, HNρ, HUρ, HNtρ.
  split_and!.
  - exact Hc.
  - intros R' τ0 HR'. done.
  - exact HvD.
  - rewrite HcD. by rewrite union_empty_r_L.
  - intros l Hl. by apply not_elem_of_empty in Hl.
  - intros l _ Hl. by apply not_elem_of_nil in Hl.
  - (* rp:settled *)
    rewrite union_empty_r_L. split.
    + apply leibniz_equiv. intros x. rewrite elem_of_intersection. split; [|set_solver]. intros [Hx Hxt]. exfalso.
      apply HN'' in Hx as [Hx|(q & _ & ->)].
      * destruct Hdis as [Hd _]. set_solver.
      * by apply (HNLf Lf c' HMnone eq_refl _ Hxt).
    + intros l Hl. apply elem_of_am_locset in Hl as (y & -> & Hy). rewrite am_loc_pos. by apply (proj2 Hdis).
  - (* rp:grounded *)
    apply (grounded_la DD Θ Γ Σ C A N U M Eout L L' ρ τ' e _ FD Lf c' c _ _ Hgr Hfrc HMnone Hcres HA'').
    + intros x Hx. apply HN'' in Hx as [Hx|(q & _ & ->)]; [by left|by right].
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
    + apply (DeclScope_replace (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) _ FD Hds). intros n Hn Hs.
      rewrite (proj1 (names_amf _)) in Hn. apply elem_of_list_fmap in Hn as (m & -> & Hm).
      destruct (decide (m = NAtom L)) as [->|Hne].
      * right. simpl. unfold repl. by rewrite decide_True.
      * left. rewrite am_name_fix by done. cbn [expr_names]. set_solver.
  - (* rp:invariant *)
    split_and!.
    + exact (after_wlog M S Lf ρ c' HMf Hlog).
    + done.
    + exact (storewf_after Σ C A _ N U M S L' Lf ρ τ' c c' _ HMs Hswf Hobs HN' HU0 HTρ Hsole Hcres Hvw HA'' HMf HΣf HCf HAf
        HNf HUf HN'' Hff Hacb).
    + apply (adequate_ext_coh DD Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) _ _
        (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) _ S M _ FD (Some b) Hadq).
      * assert (HRold : StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion (pos_region ρ))).
        { do 3 right. left. exists (pos_region ρ), (Started fR). split; [done|by left]. }
        intros R' [Ho|Ho].
        -- destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
           ++ left. by left.
           ++ left. by right; left.
           ++ apply cenv_names_insert in Ho as [Ho|[Ho|Ho]].
              ** left. unfold loc_names, pos_names in Ho. simpl in Ho. assert (R' = pos_region ρ) as -> by set_solver. done.
              ** left. simpl in Ho. unfold lty_names, loc_names, pos_names in Ho. simpl in Ho.
                 assert (R' = pos_region ρ) as -> by set_solver. done.
              ** left. by right; right; left.
           ++ destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf) as [A1|] eqn:E; [|done]. simpl in HA''.
              apply (AEnvOcc_proper _ _ _ (symmetry HA'')) in Ho.
              destruct (a_desc_occ_elim A _ _ Lf A1 _ E Ho) as [[=]|Ho']. left. do 3 right. by left.
           ++ apply elem_of_locset_names in Ho as (x & Hx & Hn). apply HN'' in Hx as [Hx|(q & _ & ->)].
              ** left. do 4 right. left. apply elem_of_locset_names. by exists x.
              ** left. unfold loc_names, pos_names in Hn. simpl in Hn. assert (R' = pos_region ρ) as -> by set_solver.
                 done.
           ++ left. by do 5 right.
        -- apply elem_of_menv_names in Ho as (l & c0 & Hl & Hn). apply lookup_insert_Some in Hl as [[<- _]|[_ Hl]].
           ++ left. unfold loc_names, pos_names in Hn. simpl in Hn. assert (R' = pos_region ρ) as -> by set_solver. done.
           ++ right; left. apply elem_of_menv_names. by exists l, c0.
      * intros [R' τ0] Hp. apply cenv_starts_insert in Hp as [Hp|Hp]; [|by left]. simpl in Hp.
        by apply not_elem_of_nil in Hp.
      * intros t [Ht|(l & le & Hl & Ht)]; [by left|]. simpl in Hl. apply lookup_insert_Some in Hl as [[_ <-]|[_ Hl]].
        -- simpl in Ht. apply elem_of_list_singleton in Ht as ->. right; right. exact (proj2 Hle).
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
  - (* rp:pending: the row of D-LetLoc-After *)
    intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB, HDB''. injection HDB as <-. injection HDB'' as <-.
    rewrite HcD in HcB. injection HcB as <-. unfold PendUp. eexists. split; [exact Hc|]. exact HN''.
  - intros n ev Hn Hev. rewrite lookup_ge_None_2 in Hev; [done|lia].
  - (* rp:local *)
    assert (HRe : NRegion (pos_region ρ) ∈ expr_names (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e))
      by (cbn [expr_names loc_names pos_names loc_pos]; set_solver).
    split_and!.
    + intros l Hl. by apply not_elem_of_empty in Hl.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l Hl Hn. apply HN'' in Hl as [Hl|(q & _ & ->)]; [by apply Hn in Hl|]. split.
      * right. simpl. by left.
      * left. exact HRe.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l le H1 H2. apply lookup_insert_Some in H1 as [[<- <-]|[_ H1]]; [|congruence]. split.
      * split; [right; simpl; by left|left; exact HRe].
      * intros n Hn. simpl in Hn. unfold lty_names, loc_names, pos_names in Hn. simpl in Hn. split.
        -- intros a ->. left. apply elem_of_cons in Hn as [[= ->]|Hn]; [|set_solver].
           cbn [expr_names loc_names pos_names locexpr_names lty_names lty_loc loc_atom loc_pos]. set_solver.
        -- intros R' ->. left. assert (R' = pos_region ρ) as -> by set_solver. exact HRe.
    + intros R' s H1 H2. exfalso. specialize (HAρ R'). rewrite H2 in HAρ.
      destruct (A !! R') eqn:EA; [done|]. clear HAρ. rename EA into H2'.
      pose proof (dom_desc A _ _ Lf _ HA'') as Hd.
      assert (Hin : R' ∈ dom A) by (rewrite <-Hd; by apply elem_of_dom).
      apply elem_of_dom in Hin as [s' Hs']. congruence.
    + intros q l1 l2 H1 H2 Hne. unfold ObsAt in H2. apply (Observe_proper_1 _ _ _ _ _ HAρ) in H2.
      fold (ObsAt DD Θ A q (OLoc l2)) in H2.
      destruct (desc_obs_old DD Θ A _ _ Lf _ q l1 HA'' H1) as [[Ha Hq]|Hold].
      * split; [left; rewrite Hq; exact HRe|right; rewrite Ha; by left].
      * exfalso. apply Hne. unfold ObsAt in Hold, H2. by injection (Observe_functional _ _ _ _ _ Hold H2).
    + intros q l1 l2 H1 H2 Hne. exfalso. apply Hne. unfold ObsAt in H1, H2.
      by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros R' s H1 H2. by rewrite H2 in H1.
Qed.

(** The package with its components existential (def:reduct-package's own
    form), at the step's own data. *)
Corollary lem_preservation_la_package DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L L' ρ τ' e τ̂ Ωo Ntgt Utgt
    Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ωo
    Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) Θ' S' M' r' →
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf, AfterStepOf M M' (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) r' (la_sd L Lf L' ρ τ') ∧
    ReductPackage DD FD b Dstep (MkEJ Θ G Ω (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ωo) Ntgt Utgt
      S M Θ' S' M' r' Eout CHole (la_sd L Lf L' ρ τ').
Proof.
  intros H Hst HNL HNLf.
  destruct (lem_preservation_la _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & c & c' & N'' & A'' & A''' & D'' & _ & _ & _ & _ & _ & -> & -> & HM & _ & _ & Hsd & _ & _ & _ & _ & _ & _ & _ &
        Hpkg).
  exists Lf. split; [done|]. by eexists _, _, _, _, _, _, _, _.
Qed.

(** ** The package's focused nodes (the linkage of [SoCal.Results.PackageFocus])

    At the empty context the focused nodes are the two roots
    ([package_hole_root]): the reduct's derivation types [r'] at input
    [N''], and the pending update is D-LetLoc-After's row. *)
Corollary la_focus DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L L' ρ τ' e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ̂ Ωo
    Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) Θ' S' M' r' →
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M → ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf, AfterStepOf M M' (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) r' (la_sd L Lf L' ρ τ') ∧
    ∃ N'' D'' jB'', TValid DD FD D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
      PendUp DD (PR_After Lf ρ) Dstep N''.
Proof.
  intros H Hst HNL HNLf.
  destruct (lem_preservation_la_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & Hsd & Hpkg).
  exists Lf. split; [done|].
  destruct (package_hole_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (N'' & D'' & jB'' & Hv & _ & _ & Hc & He & HN & HP).
  by exists N'', D'', jB''.
Qed.

(** ** The configuration's focused D-LetLoc-After redex: the [Q = ∅] instance

    At a configuration whose focus is a D-LetLoc-After redex, the package from
    the general theorem at [Q = ∅], against the witness's outputs; [cfg_ls_hyps]
    is stated for any [letloc] redex. The two target conditions are derived: no
    root output pending location stands on [L], a binder of the whole expression
    ([bound_not_pending]); none on [L_f], which lem:output-atoms and the step's
    freshness exclude. *)
Corollary la_package_cfg DD FD b Θ S M E L L' ρ τ' e τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)) τr →
  BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) Θ' S' M' r' →
  ∃ Lf c c' t G Ω lr Ω' Dstep Ω0 τ0 Ωc N'' A'' A''' D'',
    CfgWFAt DD FD b Θ S M (fill E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)) τr t G Ω lr Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    MRes DD Θ M (MkLoc L' ρ) c ∧ VWF DD S ρ c τ' c' ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf ρ := c']> M ∧ r' = atom_rename L Lf e ∧
    AfterStepOf M M' (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) r' (la_sd L Lf L' ρ τ') ∧
    (∀ x, x ∈ N'' ↔ AfterN DD Θ (ac_N Ω0) Lf ρ x) ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω0 (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) τ0 Ωc)
      (ac_N Ω') (ac_U Ω') S M Θ S M' r' E CHole (la_sd L Lf L' ρ τ') (tc_S G)
      (<[MkLoc Lf ρ := LAfter (MkLTy τ' (MkLoc L' ρ))]> (tc_C G)) A'' N'' (ac_U Ω0) A''' ∅ D''.
Proof.
  intros Hcfg Hst. pose proof Hcfg as (_ & _ & t & G & Ω & lr & Ω' & Hw).
  destruct (cfg_ls_hyps DD FD b Θ S M E _ _ e τr t G Ω lr Ω' Hw) as (Dstep & Ω0 & τ0 & Ωc & Hs & HΩ & H).
  pose proof Hw as (_ & Hv & Hc & _ & Hsb & Hgr & (_ & Hwf & _ & _) & _ & _).
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)) (τ := τr) t G Ω lr Ω' Hw) as Hcc.
  (* no root output pending location on L: a binder of the whole expression *)
  assert (HNL : ∀ x, x ∈ ac_N Ω' → loc_atom x ≠ L).
  { intros x Hx HxL. pose proof (bound_not_pending (DD := DD) (FD := FD) t Hv Hcc) as Hb. rewrite Hc in Hb.
    simpl in Hb. apply (Hb ltac:(destruct Hsb as (Ha & _); unfold sb_atoms in Ha; by apply NoDup_app in Ha as [? _])
      x Hx). rewrite HxL. apply elem_of_atoms_of. apply binders_fill. simpl. by left. }
  (* none on the step's fresh atom: lem:output-atoms and freshness *)
  assert (HNLf : ∀ Lf c, M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M → ∀ x, x ∈ ac_N Ω' → loc_atom x ≠ Lf).
  { intros Lf c HMn HM' x Hx HxLf.
    destruct (AfterStepOf_step DD FD Θ S M E L ρ L' τ' e Θ' S' M' r' Hst)
      as (Lf' & c1 & c1' & Hfr & _ & _ & _ & _ & HM'' & _).
    assert (Lf' = Lf) as ->.
    { rewrite HM' in HM''. destruct (decide (Lf' = Lf)) as [|Hne]; [done|]. exfalso.
      assert (Hl : <[MkLoc Lf ρ := c]> M !! MkLoc Lf ρ = <[MkLoc Lf' ρ := c1']> M !! MkLoc Lf ρ)
        by (by rewrite HM'').
      rewrite lookup_insert, lookup_insert_ne in Hl by congruence. congruence. }
    assert (Hocc : OutOcc Ω' (NAtom Lf)).
    { right. left. apply elem_of_locset_names. exists x. split; [done|]. rewrite <-HxLf. unfold loc_names. set_solver. }
    destruct (lem_output_atoms (DD := DD) (FD := FD) t Θ G Ω _ _ Ω' Hwf Hv Hcc Hc Lf Hocc) as [He|Hst'].
    - apply (proj1 Hfr). unfold transition_names. rewrite !elem_of_app. right. right. by left.
    - by apply (lem_env_in_config G Ω S M _ FD (NAtom Lf) Hgr ltac:(done) (proj1 Hfr)). }
  destruct (lem_preservation_la _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & c & c' & N'' & A'' & A''' & D'' & _ & Hc0 & Hvw & _ & _ & HΘ & HS & HM & Hr & _ & Hsd & HN'' & _ & _ & _ & _ &
        _ & _ & Hpkg).
  exists Lf, c, c', t, G, Ω, lr, Ω', Dstep, Ω0, τ0, Ωc, N'', A'', A''', D''. split_and!; try done.
  apply (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
