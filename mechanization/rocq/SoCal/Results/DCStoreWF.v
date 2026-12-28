(** * lem:preservation-dc: store well-formedness at the constructor post-state

    All fourteen clauses of def:storewf at
    [Σ ∪ {l}, C, A_o, N_o, U_o, M, S⁺], [S⁺ = S · (ρ[i], K)]: the Rocq
    counterpart of Lean's [dc_storeWF] ([Results/PreservationDC.lean]).
    The eleven clauses of [SoCal.Results.DCStoreWF1] ([SWFEleven]) and the
    three proved here (swf:node-order, swf:member-front, swf:cursor-cut)
    are combined through [StoreWF_iff_eleven]; no post-state StoreWF is a
    premise of any of them.

    - [dcs_ready], [dcs_readyU]: lem:ready-nursery and lem:ready-survivor
      at the constructor instance, read as [DCReady] and [DCReadyU].
    - [dc_storewf]: the store theorem. At a valid derivation whose root is
      the T-DataConstructor instance (the [cov] context of
      [SoCal.Results.CoverDatacon]), with ⊢wfdecl,
      [MWF], the write log, input StoreWF and [A]'s sort; the
      destination's resolution [⟨i⟩CF] and its traversal [f] over [S⁺];
      and the root readings (R1) [DCRestores] at the outputs, (R2)
      [DCPostBound], (R3) [DCAncestorBound]
      ([dc_root_facts] supplies all three at a rooted [D_step]).
    - [dc_post_storewf]: the rooted application. From lem:preservation-lv's
      hypotheses at a [D_step] deriving [K(l, v⃗)] ([Γ] arbitrary, [Q]
      possibly nonempty, no [CfgWF], no post-state invariant supplied) and
      the actual D-DataConstructor [BasicStep]: StoreWF and AllocWF at
      [D_step]'s own post-state, with the step's equations, the
      resolution (unique), the traversal [f], [D_step]'s own rule instance
      (its output equations), the sorts of [A_o] and [M], and no key of
      [Q] in [A_o]. [D_root]'s restored components appear in no
      conclusion. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Decide Deriv Results.Deriv Typing Results.Typing
  Coherent Results.Coherent Admission Results.Admission Dynamic Results.Dynamic Results.Adequacy Chains StoreWF
  Results.StoreWF Alloc Results.Alloc Results.Inversion Results.ChainWalk Results.DCStep Results.CoverDatacon
  Results.WriteOnceDatacon Results.ReadyNursery Results.ReadySurvivor Results.PreservationLV Results.DCRoot
  Results.DCWhere Results.DCAlloc Results.DCStoreWF1 Results.DCNodeOrder Results.DCMemberFront Results.DCCursorCut.

Section dcsw.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (τs : list Ty) (Ls Ls' : list Atom) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) (K : Con) (l : Loc) (vs : list Val) (t : LTy) (A' : AEnv) (N' U' : LocSet)
    (ks : list (rtree TLabel)).
  Context (HvD : TValid DD FD (RNode (MkTLabel (RData τs Ls Ls')
    (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U')))) ks)).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M) (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St)
    (Hswf : StoreWF DD Θ Σ C A N U M St) (Hsort : AOfSort DD Θ A).
  Context (i : nat) (CF : gmap Key cursor) (Hc : MRes DD Θ M l (CMk i CF)).
  Context (f : cursor) (Hf : VWF DD (snoc St (MkAddr (loc_pos l) i) K) (loc_pos l) (CMk i CF) (lty_ty t) f).

  Local Notation ρ := (loc_pos l).
  Local Notation τ := (lty_ty t).
  Local Notation Sp := (snoc St (MkAddr (loc_pos l) i) K).

  (** lem:ready-nursery at [J]: every member of [N_o] at [ρ] is at or below
      [M(l)]'s root. *)
  Lemma dcs_ready : DCReady DD Θ M N' l.
  Proof.
    intros x c cx Hx Hpos Hlc Hxc.
    destruct Hswf as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & Hemax & _).
    exact (lem_ready_nursery_root _ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) K l vs t (MkAlCtx A' N' U') St M x HvD
      eq_refl Hwf HM Hwl Hcr Hnur Hwalk Hemax Hpos Hx c cx Hlc Hxc).
  Qed.

  (** lem:ready-survivor at [J]: every retained consumable at [ρ] ends at or
      below [M(l)]'s root, over [S]. *)
  Lemma dcs_readyU : DCReadyU DD Θ St M U U' l.
  Proof.
    intros lu c ce HuU HuU' Hpos Hlc Hce.
    destruct Hswf as (_ & Hcr & _ & Hnur & Hwalk & _ & Hdis & _ & _ & _ & _ & _ & Hmf & _).
    destruct (lem_ready_survivor _ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U') St M []
      τs Ls Ls' Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) K l vs t (MkAlCtx A' N' U') lu Hwf Hwl HvD eq_refl Hsort HM Hcr
      Hnur Hwalk Hdis Hmf eq_refl eq_refl (AEnvEq_of_eq A A eq_refl) eq_refl eq_refl Hpos HuU HuU')
      as (i0 & CF0 & cu & τu & eu & _ & _ & _ & _ & _ & _ & _ & _ & Hall).
    exact (Hall c ce Hlc Hce).
  Qed.

  (** The store theorem: all fourteen clauses at the post-state. *)
  Theorem dc_storewf :
    DCRestores DD Θ St M l K τ i CF f A' N' U' → DCPostBound DD St l K τ i f → DCAncestorBound DD Θ St M l N U i →
    StoreWF DD Θ (Σ ∪ {[l]}) C A' N' U' M Sp.
  Proof.
    intros HR1 HR2 HR3.
    pose proof Hswf as (Hcomp & Hcr & Halloc & Hnur & Hwalk & Hcov & Hdis & Hch & Hemax & Hno & Hcc & Hstr & Hmf & Hnc).
    pose proof (cov_rule _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD) as Hr.
    pose proof (cov_wo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwl Hcr Hnur Hwalk i CF Hc) as Hwo.
    pose proof (cov_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwl Hcr Hnur Hwalk i CF Hc) as Hext.
    pose proof (DCRestores_famfacts _ _ _ _ _ _ _ _ _ _ _ _ _ HR1) as HF.
    destruct (lem_cover_datacon _ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) K l vs t (MkAlCtx A' N' U') St M HvD eq_refl
      Hwf HM Hwl Hswf) as (i' & CF' & Hc' & _ & _ & Hwalk' & Hcov' & _ & Hdis').
    pose proof (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc) as [= -> ->].
    assert (Halloc' : AllocWF DD Θ Sp M A' N') by exact (dc_allocwf_core Hr St M i Halloc Hwo HF).
    apply StoreWF_iff_eleven. unfold SWFEleven. split_and!.
    - (* swf:complete *) exact (dc_complete_core St Sp M Σ l (CMk i CF) τ f Hcomp Hext Hwo Hc (dcw_tyat Hr) Hf).
    - (* swf:constraints *) exact (CReal_extend St Sp C M Hext Hwo Hcr).
    - (* swf:allocation *) exact Halloc'.
    - (* swf:nursery *) exact (dc_nursery_core Hr St M i CF Hnur Hch Hc).
    - exact Hwalk'.
    - exact Hcov'.
    - exact Hdis'.
    - (* swf:chains *) exact (dc_chains_core Hr (DCFamFacts_obs HF) M Hch).
    - (* swf:entry-max *) exact (dc_entrymax_core Hr (DCFamFacts_obs HF) M Hemax dcs_ready).
    - (* swf:straddler *) exact (dc_straddler_core Hr (DCFamFacts_obs HF) Hstr).
    - (* swf:nursery-cross *) exact (NurseryCross_sub M N N' (dcw_N_sub Hr) Hnc).
    - (* swf:node-order *)
      exact (dc_nodeorder_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwf Hwl Hcr Hnur Hwalk i CF Hc Hno).
    - (* swf:cursor-cut *)
      exact (dc_cursorcut_core Hr St M i CF f Hwf HM Hext Hwo Hwalk Hc Hf Hcc dcs_ready dcs_readyU HR2 HR3).
    - (* swf:member-front *)
      exact (dc_memberfront_core Hr St M i CF f Hwf HM Hext Hwo Hwalk Hc Hf Hmf Halloc' HR1 HR2
        (dc_entry_front _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwf Hwl Hcr Hnur Hwalk i CF Hc f Hf)).
  Qed.
End dcsw.

(** ** The rooted application *)

Section dcsw_rooted.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {St : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {K : Con} {l : Loc} {vs : list Val} {τ̂ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ St M Eout Dstep Droot D0 Q p G Ω (EData K l vs) τ̂ Ωo Ntgt Utgt).

  Local Notation ρ := (loc_pos l).

  Theorem dc_post_storewf Θ' S' M' r' :
    BasicStep DD FD Θ St M Eout (EData K l vs) Θ' S' M' r' →
    ∃ i CF f τs Ls Ls',
      (* the actual step *)
      MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ S' = snoc St (MkAddr ρ i) K ∧
      MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) S' ∧
      TyAt DD Θ ρ (lty_ty τ̂) ∧ VWF DD S' ρ (CMk i CF) (lty_ty τ̂) f ∧
      (* D_step's own rule instance: the output equations *)
      Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω (EData K l vs) τ̂ Ωo) ∧
      (* sorts, and no inert key in the post-state *)
      MWF DD Θ M ∧ AOfSort DD Θ (ac_A Ω) ∧ AOfSort DD Θ (ac_A Ωo) ∧ (∀ R, R ∈ Q → ac_A Ωo !! R = None) ∧
      (* store and allocation well-formedness at D_step's own post-state *)
      StoreWF DD Θ (tc_S G ∪ {[l]}) (tc_C G) (ac_A Ωo) (ac_N Ωo) (ac_U Ωo) M S' ∧
      AllocWF DD Θ S' M (ac_A Ωo) (ac_N Ωo).
  Proof.
    intros Hst.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hct.
    pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HM.
    destruct (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & Hwf & Hswf & _).
    destruct (ph_rooted_facts H) as (_ & HsA & HsAo & _).
    destruct (dcr_occurrence H) as (Ωr & er & τr & Ωr' & Ω0 & Ω0' & τs0 & Ls0 & Ls0' & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HQ & _).
    destruct (dc_root_facts H _ _ _ _ Hst)
      as (i & CF & f & Hc & Hu & -> & -> & -> & -> & Hfr & Hwl & _ & Hty & Hf & _ & HR1 & HR2 & HR3).
    destruct (tinv_data Dstep Θ G Ω K l vs τ̂ Ωo Hv Hct) as (τs & Ls & Ls' & ks & HD & Hr & _).
    assert (HQ' : ∀ R, R ∈ Q → ac_A Ωo !! R = None) by (intros R HR; by destruct (HQ R HR) as (_ & _ & _ & ? & _)).
    assert (Hswf' : StoreWF DD Θ (tc_S G ∪ {[l]}) (tc_C G) (ac_A Ωo) (ac_N Ωo) (ac_U Ωo) M
      (snoc St (MkAddr ρ i) K)).
    { rewrite HD in Hv. destruct G as [Γ Σ C], Ω as [A N U], Ωo as [A' N' U'].
      cbn [tc_S tc_C ac_A ac_N ac_U] in *.
      exact (dc_storewf τs Ls Ls' Θ Γ Σ C A N U K l vs τ̂ A' N' U' ks Hv St M HM Hwf Hlog Hswf HsA i CF Hc f Hf
        HR1 HR2 HR3). }
    exists i, CF, f, τs, Ls, Ls'. split_and!; try done.
    exact (proj1 (proj2 (proj2 Hswf'))).
  Qed.
End dcsw_rooted.
