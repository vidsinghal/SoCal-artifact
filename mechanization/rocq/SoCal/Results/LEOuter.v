(** * lem:preservation-le: the outer package assembled

    The last two clauses of def:reduct-package for the rebuilt T-Let
    [Dlet] of [le_rebuild] — rp:pending and rp:local — and the
    assembly of the complete outer [ReductPackageAt] at the actual T-Let,
    with its existential, focused and source-lemma forms.

    The outer instance: [D_step] the actual T-Let deriving
    [J = (Θ; Γ, Σ, C; Ω ⊢ let x : t₁ = E'[r] in e₂ : τ̂; Ω_o)], the context
    [let x = E' in e₂] under [E_out], the reduct [let x : t₁ = e₁'' in e₂],
    the components [Σ''], [C''], the restored input [a_restore Q′ A''],
    [N''], [U''], the transport output [A₄], the inner package's own [𝒱]
    and step data [sd], and the supplied target pair [(N_tgt, U_tgt)].

    ** What is proved

    - [le_focus_ids], [le_pending] (rp:pending): the focused nodes by
      address. [ctx_addr (let x = E' in e₂) = 0 :: ctx_addr E']; in
      [D_step] the node there is [D₁]'s at [ctx_addr E'] (its first child),
      in [Dlet] it is [rq_tree Q′ w] for the node [w] of [D''] at [ctx_addr E']
      ([subtree_at_rq]). Restoration keeps [N] at every node
      ([tconcl_rq]); the inner package's rp:pending at the restricted node
      [rs_tree Q′ u] ([subtree_at_rs]) moves to [u] ([PendUp_rs]). The row
      is the actual step's [sd_row sd].
    - [le_local] (rp:local): every production component at the original
      subject [let x : t₁ = E'[r] in e₂], against the renamed originals.
      The inner clauses are read at [E'[r]] and lifted by subject
      monotonicity ([let_names_first]). [N]/[U]: the inner input's are the
      outer's ([AlCtxEq Ω_in Ω]). The restored input [a_restore Q′ A'']: a
      key of [Q′] is [Unstarted] in [A_Ω] ([elem_of_le_Q]) and kept by the
      renaming ([sr_aenv_unst]; the renaming's regions are off [Q′]), so it
      is not new; it observes [φ], so it is no position of differing
      locations; off [Q′] both environments are the inner package's
      ([sr_aenv_drop_eq]). The output [A₄]: a position of differing
      locations is not in [W(D₂w)] (on [W], [A₄] observes as [ρ(A_o)],
      [le_on_W]), is off [Q′] (there both observe alike), and there [A₄]
      and [ρ(A_o)] observe as the inner package's [A'''] and
      [ρ(A_{O₁} ∖ Q′)] ([le_off_W_cases]). A new key [R] of [A₄]:
      [dom A₄ = dom (a_restore Q′ A''')] ([le_rebuild]) and
      [dom ρ(A_o) = dom ρ(A₁)] (lem:aenv-domain-grows on [D₂w]), so [R] is
      off [Q′] (a restored key is a key of [ρ(A₁)]), a key of [A'''] and
      not of [ρ(A_{O₁} ∖ Q′)]: the inner new-key clause gives the region;
      each entry atom of [A₄] at [R] is observed by [A₄] where [ρ(A_o)] is
      undefined, so that position is unwritten and [A₄]'s entry there is
      [A''']'s — the inner clause gives the atom. [Σ''], [C''], [𝒱]: the
      inner clauses, lifted.
    - [le_package] (assembly, explicit tree): the complete outer
      [ReductPackageAt] at [Dlet = le_let_tree mid J (rq_tree Q′ D'')
      (le_cont_wk 𝒱 D₂t)] — the tree [le_rebuild] builds, with its
      witnesses and equations re-exported — at the same [sd], the same [𝒱],
      discharged against the supplied [(N_tgt, U_tgt)]. Clause by clause:
      rp:theta, rp:outputs (a), rp:settled, rp:senv, rp:cenv, rp:forward
      from [le_verbatim]; rp:typing from [le_rebuild] (its root's
      [sr_lty k τ̂ = ρ(τ̂)] and [sr_locset k = ρ] equations); rp:outputs (b),
      rp:grounded, rp:invariant from [Results.LEOuterStatic]; rp:singly from
      [Results.LEOuterSingly]; rp:aenv (agreement, entry names, the cone
      clause) from [Results.LEOuterAenv] at [le_rebuild]'s own witnesses;
      rp:pending and rp:local here. Beside it: [AOfSort Θ''] of the input
      [a_restore Q′ A''] and of the output [A₄], [ClauseComplete Dlet], the
      subject linkage [E_out[let x : t₁ = e₁'' in e₂] =
      (E_out ∘ (let x = E' in e₂))[r'']], and the transport
      characterization of [A₄].
    - [le_package_ex]: the existential form (components and tree
      existential, each component identified with the TeX's; [sd] and [𝒱]
      explicit, so "the same 𝒱" and "the actual step's metadata" are part of
      the type), with the sorts, clause-completeness, the reassembled first
      premise ending at [a_restore Q′ A'''], and [A₄] as transport's output.
    - [le_package_focus]: the linked focused form ([package_focus] on the
      outer package; [Linked] holds by [fill] and [e₁'' = E'[r'']]): the
      actual nodes [DB] of [D_step] (= [D₁]'s at [ctx_addr E']) and [DB''] of
      [Dlet] (= [rq_tree Q′ w]), both valid, with their conclusions; the
      pending row at [DB] (at [N''] and at the input of [DB'']), also at the
      restricted inner node; the cone conditions relative to the
      allocation input of [DB] whenever their trigger holds. Every node exists, so
      neither contextual guard holds vacuously.
    - [lem_preservation_le]: the source lemma's conditional contract, a
      corollary of [le_package_ex].

    ** Induction inputs vs proved facts

    Actual objects: [PresHyps] (the actual T-Let, general rooted),
    [StepMeta] (the actual step with its linked metadata at
    [E_out ∘ (let x = E' in e₂)]), the first premise [D₁] and its
    conclusion. Induction inputs, exactly [le_rebuild]'s: the inner
    [ReductPackageAt] at the [le_Q] restriction [rs_tree Q′ D₁], its linkage
    [e₁'' = E'[r'']], and the inner input's sort [AOfSort Θ'' A''] (the
    statement's explicit assumption "A₁'' is of its allocation-environment
    sort at Θ''", which each case supplies beside its package; the output
    sort is derived, [rpa_out_sort]). Source hypothesis: the called declaration's
    typing at [Θ] (read only at a call; a consequence of ⊢ FD_i at
    clause-complete bodies). Nothing of the outer package is assumed.

    ** Scope

    [lem_preservation_le] is the CONDITIONAL statement of the source lemma:
    given the inner package at the restricted first premise (with its input
    sort), the reduct linkage and the call typing, the outer package holds.
    It is NOT full context preservation: the preservation-core induction
    that supplies the inner package and the transfer of core:bound and
    core:callout are [lem_preservation_core]
    ([SoCal.Results.PreservationCore]), and the composition with the
    configuration and configuration preservation are [thm_preservation]
    ([SoCal.Results.CfgPreservation]).

    Constructive throughout; no new axiom. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Prepare
  Results.Prepare Dynamic Results.Dynamic Package Traces StoreWF Results.StoreWF Alloc Effects KeyImage
  Results.KeyImage AtomMap Results.AtomMap RegionMap Results.RegionMap Results.RegionEquiv Resolve
  Results.CallTransport Results.DAppCensus Results.DAppPackage Results.ApRooted Results.PreservationAP Results.LSBridge
  Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge Results.CABridge Results.PreservationDC
  Results.Rooted Results.Restriction Results.InertRestore Results.InertWeaken Results.BinderScope Results.Descent
  Results.Inversion Results.AllocDomain Results.Effects Results.Alloc Results.TraceDom Results.Transport
  Results.Weaken Results.CfgClause Results.TransportDefs Results.PreservationLV Results.WorldWeaken Results.LRCensus
  Results.LEScope Results.LECarry Results.StepMeta Results.PackageFocus Results.LERemoval Results.LELinked
  Results.ReductNames Results.LEWeaken Results.LEValue Results.LERestore Results.LEReconcile Results.LEKeyRestrict
  Results.CallCone Results.TraceMap Results.TraceChain Results.LEInterface Results.LERestoreWF Results.LERebuild
  Results.Cursor Results.Traces Flow Results.Flow Results.OutputAtoms Results.Nursery Results.ClaimFlow
  Results.ConeBlock Results.LEOuterStatic Results.LEOuterSingly Results.LEOuterAenv.

(** ** 1. General helpers *)

(** Local provenance is monotone in the subject's names. *)
Lemma AtomLocal_mono e e' fa a :
  (∀ n, n ∈ expr_names e → n ∈ expr_names e') → AtomLocal e fa a → AtomLocal e' fa a.
Proof. intros Hs [Ha|Ha]; [left; by apply Hs|by right]. Qed.

Lemma RegionLocal_mono e e' fr R :
  (∀ n, n ∈ expr_names e → n ∈ expr_names e') → RegionLocal e fr R → RegionLocal e' fr R.
Proof. intros Hs [HR|HR]; [left; by apply Hs|by right]. Qed.

Lemma LocLocal_mono e e' fa fr l :
  (∀ n, n ∈ expr_names e → n ∈ expr_names e') → LocLocal e fa fr l → LocLocal e' fa fr l.
Proof. intros Hs [Ha HR]. split; [exact (AtomLocal_mono e e' fa _ Hs Ha)|exact (RegionLocal_mono e e' fr _ Hs HR)]. Qed.

(** The bound expression's names are the [let]'s. *)
Lemma let_names_first x t1 e1 e2 n : n ∈ expr_names e1 → n ∈ expr_names (ELet x t1 e1 e2).
Proof. exact (expr_names_fill (CLet x t1 CHole e2) e1 n). Qed.

(** No observation at a region the environment does not key. *)
Lemma obs_at_none DD Θ A q : A !! pos_region q = None → obs_at DD Θ A q = None.
Proof.
  intros HA. destruct (obs_at DD Θ A q) as [o|] eqn:E; [|done].
  destruct (obs_at_some _ _ _ _ _ E) as (s & Hs & _). congruence.
Qed.

(** An unstarted entry observes no location. *)
Lemma obs_at_unst_loc DD Θ A q l : A !! pos_region q = Some Unstarted → obs_at DD Θ A q ≠ Some (OLoc l).
Proof.
  intros HA E. destruct (obs_at_some _ _ _ _ _ E) as (s & Hs & [(_ & Hc)|(f & L & -> & _ & _)]); [discriminate|congruence].
Qed.

(** ** 2. rp:pending: the focused nodes by address *)

(** The let's focus is one link deeper: in [D_step] the first premise's
    node at [ctx_addr E'], in a tree whose first child is the restored
    [D''] the restoration of the node of [D''] there. *)
Lemma le_focus_ids (Dstep D1 Dlet D' : rtree TLabel) (Q' : gset Region) x t1 E' e2 :
  subtree_at Dstep [0] = Some D1 → subtree_at Dlet [0] = Some (rq_tree Q' D') →
  subtree_at Dstep (ctx_addr (CLet x t1 E' e2)) = subtree_at D1 (ctx_addr E') ∧
  subtree_at Dlet (ctx_addr (CLet x t1 E' e2)) = rq_tree Q' <$> subtree_at D' (ctx_addr E').
Proof.
  intros H1 H2. change (ctx_addr (CLet x t1 E' e2)) with ([0] ++ ctx_addr E').
  rewrite <-(subtree_at_sub Dstep [0] D1 (ctx_addr E') H1), <-(subtree_at_sub Dlet [0] _ (ctx_addr E') H2).
  split; [done|]. apply subtree_at_rq.
Qed.

(** rp:pending of the outer package, at any tree whose first child is the
    restored inner reduct derivation: the inner package's row at the
    restricted node holds at the original node, against the restored
    node's input pending set (restoration keeps [N]). *)
Theorem le_pending DD FD b Dstep D1 Dlet Q' J Ntgt Utgt S M Θ'' S'' M'' e'' Fout x t1 E' e2 sd
    Σ'' C'' A'' N'' U'' A''' V D'' :
  ReductPackageAt DD FD b (rs_tree Q' D1) J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  subtree_at Dstep [0] = Some D1 → subtree_at Dlet [0] = Some (rq_tree Q' D'') →
  ∀ DB DB'' jB'', subtree_at Dstep (ctx_addr (CLet x t1 E' e2)) = Some DB →
    subtree_at Dlet (ctx_addr (CLet x t1 E' e2)) = Some DB'' → tconcl DB'' = JExp jB'' →
    PendUp DD (sd_row sd) DB (ac_N (ej_in jB'')).
Proof.
  intros Hpkg H1 H2 DB DB'' jB'' HDB HDB'' Hj.
  destruct (le_focus_ids Dstep D1 Dlet D'' Q' x t1 E' e2 H1 H2) as [E1 E2].
  rewrite E1 in HDB. rewrite E2 in HDB''. apply fmap_Some in HDB'' as (w & Hw & ->).
  revert Hj. rewrite tconcl_rq.
  destruct (tconcl w) as [[Θw Gw Ωw ew tw Ωw']|[]|[]|[]] eqn:Hcw; cbn [rq_judg]; intros Hj; try discriminate.
  injection Hj as <-. cbn [ej_in rq_al ac_N].
  assert (HDBr : subtree_at (rs_tree Q' D1) (ctx_addr E') = Some (rs_tree Q' DB)) by (by rewrite subtree_at_rs, HDB).
  pose proof (rpa_pending _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg _ _ _ HDBr Hw Hcw) as HP.
  cbn [ej_in] in HP. by apply PendUp_rs in HP.
Qed.

(** ** 3. At the actual T-Let, step and inner package *)

Section outer.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {Γ : TEnv} {Σ : LocSet} {C : CEnv} {Ω : AlCtx} {x : Var} {t1 : LTy} {E' : Ctx} {r e2 : Expr}
    {τ̂ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r'' : Expr} {sd : StepData} {D1 : rtree TLabel}
    {Ωin O1 : AlCtx} {e1'' : Expr} {Σ'' : LocSet} {C'' : CEnv} {A'' : AEnv} {N'' U'' : LocSet} {A''' : AEnv}
    {V : LocSet} {D'' : rtree TLabel}.

  Local Notation Q' := (le_Q (ac_A Ω) (fill E' r) e2).

  (* the actual T-Let, general rooted *)
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo
    Ntgt Utgt).
  (* the actual step at the whole expression, with its linked metadata *)
  Context (Hm : StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd).
  (* the first premise *)
  Context (HD1 : subtree_at Dstep [0] = Some D1).
  Context (Hc1 : tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1)).
  (* induction input: the inner package at the [le_Q] restriction of the first premise *)
  Context (Hpkg : ReductPackageAt DD FD b (rs_tree Q' D1)
    (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'').
  (* induction input: the inner package's reduct is the step's *)
  Context (He1 : e1'' = fill E' r'').
  (* source hypothesis (⊢ FD_i at clause-complete bodies), read only at a call: the called declaration is typed at Θ *)
  Context (Hfun : ∀ fn locs vs, r = EApp fn locs vs → ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)).
  (* induction input, beside the inner package: its input allocation's sort *)
  Context (Hs : AOfSort DD Θ'' A'').

  Section wit.
    (* [le_rebuild]'s witnesses, with its conjuncts identifying them *)
    Context {k : StepRen} {D2 : rtree TLabel} {Ω1 Ωo2 : AlCtx} {A4 : AEnv}.
    Context (Hk : StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k).
    Context (HD2 : subtree_at Dstep [1] = Some D2).
    Context (Hc2 : tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2)).
    Context (HWon : ∀ q, W DD (le_carried k Θ'' Σ'' C'' t1 D2) q →
      obs_at DD Θ'' A4 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo2)) q).
    Context (HWoff : ∀ q, ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q →
      obs_at DD Θ'' A4 q = obs_at DD Θ'' (a_restore Q' A''') q).
    Context (Hs4 : AOfSort DD Θ'' A4).
    Context (Hdom4 : dom A4 = dom (a_restore Q' A''')).

    (** *** rp:local *)

    Theorem le_local :
      LocallyProvided DD Θ'' (ELet x t1 (fill E' r) e2) (sd_atoms sd) (sd_regions sd)
        Σ'' (rn_locset (sd_ren sd) Σ) N'' (rn_locset (sd_ren sd) (ac_N Ω)) U'' (rn_locset (sd_ren sd) (ac_U Ω))
        C'' (rn_cenv (sd_ren sd) C) (a_restore Q' A'') (rn_aenv (sd_ren sd) (ac_A Ω))
        A4 (rn_aenv (sd_ren sd) (ac_A Ωo)) V.
    Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4 Hdom4.
      destruct (le_aenv_setup H Hm HD1 Hc1 Hpkg Hk HD2 Hc2) as
        (Hρ & HΩ1 & HΩo2 & HΩin & _ & Hv2 & Hcc2 & Hc2w & _ & Hkoff & HQf & _ & _).
      pose proof (le_restore_absent Hm Hpkg) as Habs.
      pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hloc).
      unfold LocallyProvided in Hloc.
      destruct Hloc as (Hrev & HlS & HlN & HlU & HlC & HlAk & HlAd & HlOd & HlOk).
      cbn [ej_theta ej_ty ej_in ej_out ej_e tc_S tc_C rs_al ac_A ac_N ac_U] in
        HlS, HlN, HlU, HlC, HlAk, HlAd, HlOd, HlOk, Hrev.
      rewrite Hρ in HlS, HlN, HlU, HlC, HlAk, HlAd, HlOd, HlOk.
      cbn [rn_locset rn_cenv rn_aenv sr_ren] in HlS, HlN, HlU, HlC, HlAk, HlAd, HlOd, HlOk.
      rewrite (proj1 (proj2 HΩin)) in HlN. rewrite (proj2 (proj2 HΩin)) in HlU.
      unfold LocallyProvided. rewrite Hρ. cbn [rn_locset rn_cenv rn_aenv sr_ren].
      pose proof (let_names_first x t1 (fill E' r) e2) as Hsub.
      (* the renaming's regions are off Q′ *)
      assert (Hk0 : ∀ R0 Rf, k = SR_region R0 Rf → R0 ∉ Q') by (intros R0 Rf Hk1; exact (proj1 (Hkoff R0 Rf Hk1))).
      (* the domain of the carried continuation's allocation environment does not grow *)
      pose proof (lem_aenv_domain_grows (le_carried k Θ'' Σ'' C'' t1 D2) (ac_A (sr_alctx k Ω1)) (ac_A (sr_alctx k Ωo2))
        Hv2 Hcc2 ltac:(by rewrite Hc2w) ltac:(by rewrite Hc2w)) as Hdom2.
      cbn [sr_alctx ac_A] in Hdom2.
      split_and!.
      - (* loc:revealed *)
        intros l Hl. exact (LocLocal_mono _ _ _ _ _ Hsub (Hrev l Hl)).
      - (* loc:sets *)
        intros l H1 H2. exact (LocLocal_mono _ _ _ _ _ Hsub (HlS l H1 H2)).
      - intros l H1 H2. exact (LocLocal_mono _ _ _ _ _ Hsub (HlN l H1 H2)).
      - intros l H1 H2. exact (LocLocal_mono _ _ _ _ _ Hsub (HlU l H1 H2)).
      - (* loc:cenv *)
        intros l le H1 H2. destruct (HlC l le H1 H2) as [Hl Hn]. split; [exact (LocLocal_mono _ _ _ _ _ Hsub Hl)|].
        intros n Hn'. destruct (Hn n Hn') as [Ha HR]. split.
        + intros a ->. exact (AtomLocal_mono _ _ _ _ Hsub (Ha a eq_refl)).
        + intros R ->. exact (RegionLocal_mono _ _ _ _ Hsub (HR R eq_refl)).
      - (* loc:aenv, a new key of the restored input *)
        intros R s HR HN. destruct (decide (R ∈ Q')) as [HQ|HQ].
        + exfalso. pose proof HQ as HQ'. apply elem_of_le_Q in HQ' as (_ & HA & _).
          assert (HU : sr_aenv k (ac_A Ω) !! R = Some Unstarted).
          { apply sr_aenv_unst; [done|]. intros R0 Rf Hk1. destruct (Hkoff R0 Rf Hk1) as [H0 H1].
            split; intros ->; done. }
          rewrite HU in HN. discriminate.
        + rewrite a_restore_out in HR by done.
          assert (HN' : sr_aenv k (a_drop Q' (ac_A Ωin)) !! R = None).
          { rewrite sr_aenv_drop_eq by done.
            destruct (sr_aenv k (ac_A Ωin) !! R) eqn:E; [exfalso|done].
            assert (Hsm : is_Some (sr_aenv k (ac_A Ω) !! R)).
            { apply (AEnvEq_dom _ _ R (sr_aenv_proper k _ _ (proj1 HΩin))). rewrite E. by eexists. }
            rewrite HN in Hsm. by destruct Hsm. }
          destruct (HlAk R s HR HN') as [Hr Ha]. split; [exact (RegionLocal_mono _ _ _ _ Hsub Hr)|].
          intros f π a -> Hf. exact (AtomLocal_mono _ _ _ _ Hsub (Ha f π a eq_refl Hf)).
      - (* loc:aenv, a position of differing locations at the restored input *)
        intros q l1 l2 H1 H2 Hne. apply obs_at_spec in H1, H2.
        destruct (decide (pos_region q ∈ Q')) as [HQ|HQ].
        + exfalso. refine (obs_at_unst_loc DD Θ'' (a_restore Q' A'') q l1 _ H1).
          apply a_restore_new; [exact (proj1 (Habs _ HQ))|done].
        + rewrite (obs_at_region DD Θ'' _ A'' q) in H1 by (by apply a_restore_out).
          assert (E2 : obs_at DD Θ'' (sr_aenv k (a_drop Q' (ac_A Ωin))) q = obs_at DD Θ'' (sr_aenv k (ac_A Ω)) q).
          { rewrite (obs_at_region DD Θ'' _ (sr_aenv k (ac_A Ωin)) q).
            - apply obs_proper, sr_aenv_proper, (proj1 HΩin).
            - by apply sr_aenv_drop_eq. }
          rewrite <-E2 in H2. apply obs_at_spec in H1, H2.
          destruct (HlAd q l1 l2 H1 H2 Hne) as [Hr Ha].
          split; [exact (RegionLocal_mono _ _ _ _ Hsub Hr)|exact (AtomLocal_mono _ _ _ _ Hsub Ha)].
      - (* loc:aenv3, a position of differing locations at the output *)
        intros q l1 l2 H1 H2 Hne. apply obs_at_spec in H1, H2.
        assert (HnW : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q).
        { intros HW. destruct (le_on_W H Hm HD1 Hc1 Hpkg Hk HD2 Hc2 HWon q HW) as [E _].
          rewrite E, H2 in H1. injection H1 as Heq. by apply Hne. }
        destruct (le_off_W_cases H Hm HD1 Hc1 Hpkg Hk HD2 Hc2 HWoff q HnW) as [(_ & E)|(_ & E1 & E2)].
        + exfalso. rewrite E, H2 in H1. injection H1 as Heq. by apply Hne.
        + rewrite E1 in H1. rewrite E2 in H2. apply obs_at_spec in H1, H2.
          destruct (HlOd q l1 l2 H1 H2 Hne) as [Hr Ha].
          split; [exact (RegionLocal_mono _ _ _ _ Hsub Hr)|exact (AtomLocal_mono _ _ _ _ Hsub Ha)].
      - (* loc:aenv3, a new key of the output *)
        intros R s HR HN.
        assert (HN1 : sr_aenv k (ac_A Ω1) !! R = None).
        { apply not_elem_of_dom. rewrite <-Hdom2, (AEnvEq_dom_eq _ _ (sr_aenv_proper k _ _ (proj1 HΩo2))).
          by apply not_elem_of_dom. }
        assert (HRQ : R ∉ Q') by (intros HQ; rewrite (proj1 (HQf R HQ)) in HN1; discriminate).
        assert (HR3 : is_Some (A''' !! R)).
        { rewrite <-(a_restore_out Q' A''' R HRQ). apply elem_of_dom. rewrite <-Hdom4. apply elem_of_dom. by eexists. }
        destruct HR3 as [s3 HR3].
        assert (HNi : sr_aenv k (a_drop Q' (ac_A O1)) !! R = None).
        { rewrite sr_aenv_drop_eq by done. apply not_elem_of_dom.
          rewrite <-(AEnvEq_dom_eq _ _ (sr_aenv_proper k _ _ (proj1 HΩ1))). by apply not_elem_of_dom. }
        destruct (HlOk R s3 HR3 HNi) as [Hr Ha3]. split; [exact (RegionLocal_mono _ _ _ _ Hsub Hr)|].
        intros f π a -> Hf.
        destruct (Hs4 R f HR) as (τR & HΘR & Hpaths).
        assert (Hp : PathOf DD τR π) by (apply Hpaths; by eexists).
        assert (Ho4 : obs_at DD Θ'' A4 (MkPos R π) = Some (OLoc (MkLoc a (MkPos R π)))).
        { rewrite (obs_at_started DD Θ'' A4 R π τR f HΘR Hp HR), Hf. done. }
        assert (Hoo : obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) (MkPos R π) = None) by (by apply obs_at_none).
        (* the entry's position is unwritten: on [W], [A₄] would observe as the undefined [ρ(A_o)] *)
        assert (HnW : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) (MkPos R π)).
        { intros HW. destruct (le_on_W H Hm HD1 Hc1 Hpkg Hk HD2 Hc2 HWon _ HW) as [E _].
          rewrite E, Hoo in Ho4. discriminate. }
        destruct (le_off_W_cases H Hm HD1 Hc1 Hpkg Hk HD2 Hc2 HWoff _ HnW) as [(HQ & _)|(_ & E1 & _)];
          [cbn [pos_region] in HQ; contradiction|].
        rewrite E1 in Ho4.
        destruct (obs_at_some _ _ _ _ _ Ho4) as (s' & Hs' & [(_ & Hc)|(g & L & -> & Hg & Hc)]); [discriminate Hc|].
        cbn [pos_region pos_path] in Hs', Hg. injection Hc as HL. subst L.
        rewrite HR3 in Hs'. injection Hs' as ->.
        exact (AtomLocal_mono _ _ _ _ Hsub (Ha3 g π a eq_refl Hg)).
    Qed.
  End wit.

  (** *** The assembly: the complete outer package at [le_rebuild]'s tree *)

  Theorem le_package :
    ∃ k D2 Ω1 Ωo2 D2t A4 mid J Dlet,
      (* [le_rebuild]'s witnesses and equations *)
      StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
      subtree_at Dstep [1] = Some D2 ∧
      tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
      AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo ∧
      TValid DD FD D2t ∧ ClauseComplete D2t ∧ rtree_rel (TrLab ∅) (le_carried k Θ'' Σ'' C'' t1 D2) D2t ∧
      mid = le_mid k Q' A''' Ω1 V ∧
      J = le_let_root k Q' Θ'' Γ Σ'' C'' A'' N'' U'' x t1 e1'' e2 τ̂ A4 Ωo V ∧
      Dlet = le_let_tree mid J (rq_tree Q' D'') (le_cont_wk V D2t) ∧
      (* the package: the same [sd], the same [𝒱], the supplied target pair *)
      ReductPackageAt DD FD b Dstep (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) Ntgt Utgt S M
        Θ'' S'' M'' (ELet x t1 e1'' e2) Eout (CLet x t1 E' e2) sd Σ'' C'' (a_restore Q' A'') N'' U'' A4 V Dlet ∧
      (* beside it: the sorts, clause-completeness, the subject linkage *)
      AOfSort DD Θ'' (a_restore Q' A'') ∧ AOfSort DD Θ'' A4 ∧ ClauseComplete Dlet ∧
      fill Eout (ELet x t1 e1'' e2) = fill (ctx_comp Eout (CLet x t1 E' e2)) r'' ∧
      (* the first premise ends at the restored inner output *)
      subtree_at Dlet [0] = Some (rq_tree Q' D'') ∧
      tconcl (rq_tree Q' D'') = JExp (MkEJ Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') e1'' t1 mid) ∧
      ac_A mid = a_restore Q' A''' ∧
      (* [A₄] is the transport's output *)
      (∀ q, W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A4 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo2)) q) ∧
      (∀ q, ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A4 q = obs_at DD Θ'' (a_restore Q' A''') q).
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    destruct (le_rebuild H Hm HD1 Hc1 Hpkg He1 Hfun Hs) as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet &
      Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & _ & Hmid & HJ & HDlet & Hvlet & Hcclet & _ & Hclet & HDl0 & _ & HJeq &
      Hτ & HNo & HUo & _ & _ & _ & _ & Hcq & _ & _ & HmA & _ & _ & _ & _ & Hv2t & Hcc2t & Hrel & _ & _ & _ & _ &
      HWon & HWoff & Hdom4 & _ & _ & _ & _ & _ & Hs1 & _ & Hs4 & _ & _ & _ & _).
    pose proof (le_verbatim H Hm HD1 Hc1 Hpkg He1 Hfun Hs) as Hverb. cbv zeta in Hverb.
    destruct Hverb as (_ & _ & HΘ & HVa & Hdis & Hsenv & Hcen1 & Hcen2 & Hfwd).
    cbn [ej_theta ej_ty tc_S tc_C] in HΘ, Hsenv, Hcen1, Hcen2, Hfwd.
    exists k, D2, Ω1, Ωo2, D2t, A4, mid, J, Dlet.
    split_and!; try done.
    - (* the package, clause by clause *)
      unfold ReductPackageAt. cbv zeta.
      cbn [ej_theta ej_ty ej_in ej_out ej_e ej_t tc_G tc_S tc_C].
      split_and!.
      + exact (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
      + exact HΘ.
      + exact Hvlet.
      + rewrite Hclet, HJeq, Hτ, HNo, HUo. reflexivity.
      + exact HVa.
      + exact (le_outputs_b H Hm HD1 Hc1 Hpkg He1 Hfun Hs).
      + exact Hdis.
      + exact (le_grounded H Hm HD1 Hc1 Hpkg He1 Hfun Hs).
      + exact (le_singly H Hm HD1 Hc1 Hpkg He1 Hfun Hs).
      + exact (le_wfinv H Hm HD1 Hc1 Hpkg He1 Hfun Hs).
      + exact Hsenv.
      + exact Hcen1.
      + exact Hcen2.
      + exact (le_agree_N H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4).
      + exact (le_agree_K H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4).
      + exact (le_entry_names H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4).
      + exact (le_cone_a H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4).
      + exact (le_cone_b H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4).
      + exact (le_cone_c H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4).
      + exact (le_pending DD FD b Dstep D1 Dlet Q' _ Ntgt Utgt S M Θ'' S'' M'' e1'' _ x t1 E' e2 sd
          Σ'' C'' A'' N'' U'' A''' V D'' Hpkg HD1 HDl0).
      + exact Hfwd.
      + exact (le_local Hk HD2 Hc2 HWon HWoff Hs4 Hdom4).
    - by rewrite He1, fill_comp.
  Qed.

  (** *** The existential form *)

  Theorem le_package_ex :
    ∃ Σ1 C1 A1 N1 U1 A3 D',
      (* the components, as the source names them *)
      Σ1 = Σ'' ∧ C1 = C'' ∧ A1 = a_restore Q' A'' ∧ N1 = N'' ∧ U1 = U'' ∧
      (* the package at the actual step's [sd] and the inner package's [𝒱] *)
      ReductPackageAt DD FD b Dstep (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) Ntgt Utgt S M
        Θ'' S'' M'' (ELet x t1 e1'' e2) Eout (CLet x t1 E' e2) sd Σ1 C1 A1 N1 U1 A3 V D' ∧
      AOfSort DD Θ'' A1 ∧ AOfSort DD Θ'' A3 ∧ ClauseComplete D' ∧
      (* the reassembled T-Let's first premise ends at [a_restore Q′ A'''] *)
      (∃ D1r mid, subtree_at D' [0] = Some D1r ∧
         tconcl D1r = JExp (MkEJ Θ'' (MkTyCtx Γ Σ1 C1) (MkAlCtx A1 N1 U1) e1'' t1 mid) ∧
         ac_A mid = a_restore Q' A''') ∧
      (* [A₃] is what transport returns carrying [D₂] to that restored output *)
      (∃ k D2, StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
         subtree_at Dstep [1] = Some D2 ∧
         (∀ q, W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A3 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) q) ∧
         (∀ q, ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A3 q = obs_at DD Θ'' (a_restore Q' A''') q)).
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    destruct le_package as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & _ & _ & HΩo2 & _ & _ & _ &
      _ & _ & _ & Hpkg' & Hs1 & Hs4 & Hcc & _ & HDl0 & Hcq & HmA & HWon & HWoff).
    exists Σ'', C'', (a_restore Q' A''), N'', U'', A4, Dlet. split_and!; try done.
    - exists (rq_tree Q' D''), mid. split_and!; done.
    - exists k, D2. split_and!; try done.
      intros q HW. rewrite (HWon q HW). apply obs_proper, sr_aenv_proper, (proj1 HΩo2).
  Qed.

  (** *** The linked focused form *)

  Theorem le_package_focus :
    ∃ k D2 Ω1 Ωo2 D2t A4 mid J Dlet,
      StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
      subtree_at Dstep [1] = Some D2 ∧ AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo ∧
      mid = le_mid k Q' A''' Ω1 V ∧
      J = le_let_root k Q' Θ'' Γ Σ'' C'' A'' N'' U'' x t1 e1'' e2 τ̂ A4 Ωo V ∧
      Dlet = le_let_tree mid J (rq_tree Q' D'') (le_cont_wk V D2t) ∧
      ReductPackageAt DD FD b Dstep (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) Ntgt Utgt S M
        Θ'' S'' M'' (ELet x t1 e1'' e2) Eout (CLet x t1 E' e2) sd Σ'' C'' (a_restore Q' A'') N'' U'' A4 V Dlet ∧
      (* the linkage of the outer package to the actual reduction *)
      Linked (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) (ELet x t1 e1'' e2) (CLet x t1 E' e2) r r'' ∧
      (* the actual focused nodes, one link below the let *)
      ∃ DB DB'' w ΩB tB ΩB' ΩB2 tB2 ΩB2',
        subtree_at Dstep (ctx_addr (CLet x t1 E' e2)) = Some DB ∧ subtree_at D1 (ctx_addr E') = Some DB ∧
        subtree_at Dlet (ctx_addr (CLet x t1 E' e2)) = Some DB'' ∧ subtree_at D'' (ctx_addr E') = Some w ∧
        DB'' = rq_tree Q' w ∧
        TValid DD FD DB ∧ TValid DD FD DB'' ∧
        tconcl DB = JExp (MkEJ Θ (MkTyCtx Γ Σ C) ΩB r tB ΩB') ∧
        tconcl DB'' = JExp (MkEJ Θ'' (MkTyCtx Γ Σ'' C'') ΩB2 r'' tB2 ΩB2') ∧
        AlCtxEq ΩB Ω ∧ AlCtxEq ΩB2 (MkAlCtx (a_restore Q' A'') N'' U'') ∧
        (* rp:pending at the actual nodes: the actual step's row *)
        PendUp DD (sd_row sd) DB (ac_N ΩB2) ∧ PendUp DD (sd_row sd) DB N'' ∧
        PendUp DD (sd_row sd) (rs_tree Q' DB) N'' ∧
        (* the cone conditions, relative to the actual original node's allocation input *)
        (∀ lout, sd_callOut sd = Some lout →
           (∃ q, InConeProper DD Θ'' (loc_pos lout) q ∧ ¬ ObsEq DD Θ'' A4 (rn_aenv (sd_ren sd) (ac_A Ωo)) q) →
           ConeInv DD Θ'' lout (ac_A ΩB) (rn_aenv (sd_ren sd) (ac_A Ωo)) (rn_locset (sd_ren sd) (ac_N Ωo))).
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    destruct le_package as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & _ & HΩ1 & HΩo2 & _ & _ & _ &
      Hmid & HJ & HDlet & Hpkg' & _ & _ & _ & _ & HDl0 & _ & _ & _ & _).
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    assert (Hlk : Linked (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) (ELet x t1 e1'' e2)
      (CLet x t1 E' e2) r r'').
    { split; [done|]. by rewrite He1. }
    destruct (package_focus (DD := DD) (FD := FD) b Dstep Θ (MkTyCtx Γ Σ C) Ω (CLet x t1 E' e2) r τ̂ Ωo Ntgt Utgt S M
      Θ'' S'' M'' (ELet x t1 e1'' e2) r'' Eout sd Σ'' C'' (a_restore Q' A'') N'' U'' A4 V Dlet Hv Hlk Hpkg')
      as (DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
        HP1 & HP2 & Hcone).
    destruct (le_focus_ids Dstep D1 Dlet D'' Q' x t1 E' e2 HD1 HDl0) as [E1 E2].
    assert (HDB1 : subtree_at D1 (ctx_addr E') = Some DB) by (by rewrite <-E1).
    pose proof HDB'' as HDBl. rewrite E2 in HDBl. apply fmap_Some in HDBl as (w & Hw & HDBw).
    exists k, D2, Ω1, Ωo2, D2t, A4, mid, J, Dlet. split_and!; try done.
    exists DB, DB'', w, ΩB, tB, ΩB', ΩB2, tB2, ΩB2'. split_and!; try done.
    by apply PendUp_rs.
  Qed.
End outer.

(** ** 4. lem:preservation-le: the source lemma's conditional contract *)

(** As the source states it: at the actual T-Let under the general rooted
    hypotheses ([PresHyps]: lem:preservation-lv's configuration hypotheses,
    ⊢wfdecl, discharged against [(N_tgt, U_tgt)], [D_root] and [D₀]), the
    actual step lifting one basic contraction at [let x = E' in e₂] under
    [E_out] ([StepMeta]: its renaming ρ, its metadata), the first premise
    [D₁], the reduct package of the inner step at the restricted first
    premise [D₁⁻ = rs_tree Q′ D₁] at [E_out ∘ (let x = □ in e₂)], the same
    [sd] and target pair, with components [Σ₁'', C₁'', A₁'', N₁'', U₁'',
    A₁'''] and a set [𝒱] — with its input sort, the reduct linkage
    [e₁'' = E'[r'']] and the called declaration's typing at [Θ] at a
    clause-complete body: the reduct package of the whole step holds at
    [J], at [E_out], with the same [sd] and the same [𝒱], with
    [Σ'' = Σ₁''], [C'' = C₁''], [A'' = A₁''^{+Q′}], [N'' = N₁''],
    [U'' = U₁''], the reassembled T-Let's first premise ending at
    [A₁'''^{+Q′}], and [A'''] the environment transport returns carrying
    [D₂] to that restored output. Beside it: the input and output sorts and
    clause-completeness for the next layer.

    This is the CONDITIONAL statement only, NOT full context preservation:
    the preservation-core induction supplying the inner package and
    core:bound / core:callout are [lem_preservation_core]; the composition
    with the configuration and configuration preservation are
    [thm_preservation]. *)
Theorem lem_preservation_le {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r'' sd D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D''} :
  let Q' := le_Q (ac_A Ω) (fill E' r) e2 in
  (* the actual T-Let, general rooted *)
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
  (* the actual step at the whole expression, with its linked metadata *)
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  (* the first premise *)
  subtree_at Dstep [0] = Some D1 → tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) →
  (* the inner package at the restricted first premise D₁⁻ *)
  ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  (* the inner step's reduct *)
  e1'' = fill E' r'' →
  (* the called declaration is typed at Θ at a clause-complete body *)
  (∀ fn locs vs, r = EApp fn locs vs → ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (* the inner package's input sort *)
  AOfSort DD Θ'' A'' →
  ∃ A3 D',
    ReductPackageAt DD FD b Dstep (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) Ntgt Utgt S M
      Θ'' S'' M'' (ELet x t1 e1'' e2) Eout (CLet x t1 E' e2) sd Σ'' C'' (a_restore Q' A'') N'' U'' A3 V D' ∧
    AOfSort DD Θ'' (a_restore Q' A'') ∧ AOfSort DD Θ'' A3 ∧ ClauseComplete D' ∧
    (∃ D1r mid, subtree_at D' [0] = Some D1r ∧
       tconcl D1r = JExp (MkEJ Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') e1'' t1 mid) ∧
       ac_A mid = a_restore Q' A''') ∧
    (∃ k D2, StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
       subtree_at Dstep [1] = Some D2 ∧
       (∀ q, W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A3 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) q) ∧
       (∀ q, ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A3 q = obs_at DD Θ'' (a_restore Q' A''') q)).
Proof.
  intros Q' H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
  destruct (le_package_ex H Hm HD1 Hc1 Hpkg He1 Hfun Hs) as (Σ1 & C1 & A1 & N1 & U1 & A3 & D' & -> & -> & -> & -> & -> &
    Hpkg' & Hs1 & Hs3 & Hcc & Hfirst & Htr).
  exists A3, D'. split_and!; done.
Qed.
