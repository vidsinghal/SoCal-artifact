(** * D-App: the reduct-side invariant facts at a configuration

    From full [CfgWF] and an actual D-App step, on the configuration
    witness, call node and transported reduct derivation [t₅]
    ([dapp_transport_cfgwf]), [dapp_reduct_facts] assembles what the
    reduct package asks of the reduct and its replacement input state
    [Ω'' = ⟨A₁; N ∪ F; U⟩] (A₁ = [call_aenv]):
    - rp:typing and rp:outputs: [t₅] derives the exact reduct at the
      caller's [Γ], [Σ], [C] and [Ω''], its output pending and
      consumable sets T-App's own ([N ∖ F], [{L_out} ∪ U]; [𝒱 = ∅], [ρ]
      the identity, [Θ'' = Θ]);
    - rp:invariant: [WfInv] at [Ω''] for the reduct (the allocation and
      store well-formedness of [SoCal.Results.DAppInvariant] and the
      exact-frame adequacy of [ReductAdequacy]), and adequacy of the frame
      of the whole reduct expression [E[r']];
    - rp:grounded: environment-name containment of [Γ, Σ, C, Ω''] for
      [M; E[r']] ([grounded_replace]): the names the call syntax takes
      away are [M]'s;
    - rp:singly: def:singlybound for [r'] and for [E[r']];
    - rp:settled, read at the enclosing derivation's target pair, the
      configuration root's outputs [N', U'] against which [CfgWF]
      discharges it: [Discharged (N ∪ F) N' U'], with the source's
      condition, [N'] holds no location on [L_out]'s atom, derived
      ([root_output_atom], lem:root-atom-unbound). The reusable form
      [discharge_replacement] keeps that condition as a hypothesis. T-App's
      own output pair is not a target pair: [N ∪ F] meets [N ∖ F]
      wherever [N] has a member outside the family.

    Not established: the reduct's derivation reconstructed in its context
    [E] (the whole reduct expression's typing), rooted-inner derivations
    (def:rooted, lem:inert-restore), and configuration preservation.
    rp:aenv, rp:pending, rp:forward and rp:local, and the package itself,
    are [SoCal.Results.DAppPackage]'s. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause Results.InitPrereq Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Results.DAppDisjoint Results.TraceMap Results.TraceChain
  Results.CrealWF Results.Adequacy Results.DAppCensus Results.DAppDisjoint Results.Descent Results.TraceMap
  Results.TraceDom Results.TraceChain Results.DAppCfg Results.TransportDefs Results.Transport Results.PendingCensus
  Results.WritesIn Results.CallTransport Effects Results.Effects Results.StoreWF Alloc Resolve Results.Resolve
  Results.DAppTransport Results.FreshenInv Results.ScopeTransport Results.ReductScope Results.ReductSingly Results.StepReady
  Results.ReductAdequacy Results.RootAtom Results.ApSetup Results.ApInvariant Results.DAppInvariant.

(** ** Environment-name containment at a replacement *)

Theorem grounded_replace G Ω Ω'' M E e0 e1 FD :
  Grounded G Ω M (fill E e0) FD →
  (∀ a, sort_of a ≠ 2 → StaticOcc G Ω'' a → StaticOcc G Ω a ∨ a ∈ menv_names M) →
  (∀ a, a ∈ expr_names e0 → sort_of a ≠ 2 → a ∈ menv_names M ∨ a ∈ expr_names e1) →
  Grounded G Ω'' M (fill E e1) FD.
Proof.
  intros Hgr Hst He0 a Hs Ho. destruct (Hst a Hs Ho) as [Ho'|HM]; [|apply elem_of_app; by left].
  pose proof (Hgr a Hs Ho') as H. apply elem_of_app in H as [H|H]; [apply elem_of_app; by left|].
  apply elem_of_app in H as [H|H]; [|apply elem_of_app; right; apply elem_of_app; by right].
  destruct (fill_names_inv E e0 e1 a H) as [H'|H'].
  - apply elem_of_app. right. apply elem_of_app. by left.
  - destruct (He0 a H' Hs) as [HM|He1]; [apply elem_of_app; by left|].
    apply elem_of_app. right. apply elem_of_app. left. by apply expr_names_fill.
Qed.

(** ** Discharge against a target pair (def:settled) *)

(** The source's form: the target pending set holds no location on the
    output atom, and every added member is on it. *)
Theorem discharge_replacement (N F Ntgt Utgt : LocSet) lout :
  Discharged N Ntgt Utgt → (∀ x, x ∈ F → loc_atom x = loc_atom lout) →
  (∀ l, l ∈ Ntgt → loc_atom l ≠ loc_atom lout) → Discharged (N ∪ F) Ntgt Utgt.
Proof.
  intros [HN HU] HF Ht. split; [|done]. apply set_eq. intros x. rewrite elem_of_intersection, elem_of_union.
  split; [|set_solver]. intros [[Hx|Hx] Hxt].
  - assert (x ∈ N ∩ Ntgt) by set_solver. by rewrite HN in H.
  - exfalso. by apply (Ht x Hxt), HF.
Qed.

(** At a configuration: the root's output pending set holds no location on
    the atom of a location pending at its input. The atom is bound by no
    [letloc] of the root (lem:root-atom-unbound, item 1), so a pending
    output on it was pending at the root input (item 2), which outright
    discharge excludes. *)
Theorem root_output_atom DD FD b Θ S M e τ t G Ω l Ω' lp :
  CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → lp ∈ ac_N Ω → ∀ x, x ∈ ac_N Ω' → loc_atom x ≠ loc_atom lp.
Proof.
  intros Hw Hlp x Hx Hxa. pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := e) (τ := τ) t G Ω l Ω' Hw) as Hcc.
  destruct Hw as (_ & Hv & Hc & [Hdis _] & Hsb & _).
  destruct (lem_root_atom_unbound DD FD t Θ G Ω e (MkLTy τ l) Ω' (b_atom b) (b_reg b) Hv Hcc Hc Hsb) as [H1 H2].
  assert (Hfree : FreeAtom t (loc_atom x)) by (rewrite Hxa; apply H1; left; by exists lp).
  destruct (H2 x Hfree) as [Hback _].
  assert (Hin : x ∈ ac_N Ω).
  { apply (Hback (MkBnd [] SOut)).
    - apply HasBnd_root. by rewrite Hc.
    - rewrite (BN_at t [] t SOut Θ G Ω (MkLTy τ l) Ω' (subtree_at_root t) ltac:(by rewrite Hc)). done. }
  simpl in Hdis. assert (x ∈ ac_N Ω ∩ ac_N Ω') by set_solver. by rewrite Hdis in H.
Qed.

(** ** The call's names are [M]'s *)

Lemma call_names_menv DD FD Θ S M ts xs ef Γ Σ C A N U fn locs vs t Ωc ks :
  TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp fn locs vs) t Ωc))) ks) →
  Complete DD Θ S M Σ → Nursery DD Θ S M N →
  ∀ a, a ∈ expr_names (EApp fn locs vs) → sort_of a ≠ 2 → a ∈ menv_names M.
Proof.
  intros Happ Hcomp Hnur a Ha Hs.
  assert (HΣ : ∀ l, l ∈ Σ → ∀ n, n ∈ loc_names l → n ∈ menv_names M).
  { intros l Hl n Hn. destruct (Hcomp l Hl) as (c & Hc & _). destruct (MDef_names DD Θ M l (ex_intro _ c Hc)) as [H1 H2].
    unfold loc_names, pos_names in Hn. apply elem_of_cons in Hn as [->|Hn]; [done|]. by apply elem_of_list_singleton in Hn as ->. }
  pose proof Happ as Happ'. destruct Ωc as [A' N' U']. apply adequacy_App in Happ' as (Hr & Hlen & Hk). simpl in Hr.
  destruct Hr as (_ & _ & Hla & Hll & _ & _ & Hlast & _ & HlN & _).
  cbn [expr_names] in Ha. apply elem_of_cons in Ha as [->|Ha]; [done|]. apply elem_of_app in Ha as [Ha|Ha].
  - apply elem_of_list_join in Ha as (ns & Hn & (l & -> & Hl)%elem_of_list_fmap).
    apply elem_of_list_lookup in Hl as (i & Hi). destruct (decide (i < length vs)) as [Hlt|Hge].
    + apply (HΣ l); [|done]. by apply (app_arg_in DD FD ts xs ef Θ Γ Σ C (MkAlCtx A N U) fn locs vs t (MkAlCtx A' N' U') ks Happ i l).
    + assert (i = length vs) as -> by (apply lookup_lt_Some in Hi; lia). rewrite Hlast in Hi. injection Hi as <-.
      destruct (Hnur _ HlN) as (c & Hc & _). destruct (MDef_names DD Θ M _ (ex_intro _ c Hc)) as [H1 H2].
      unfold loc_names, pos_names in Hn. apply elem_of_cons in Hn as [->|Hn]; [done|]. by apply elem_of_list_singleton in Hn as ->.
  - apply elem_of_list_join in Ha as (ns & Hn & (v & -> & Hv)%elem_of_list_fmap).
    apply elem_of_list_lookup in Hv as (i & Hvi).
    destruct (lookup_lt_is_Some_2 ks i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
    destruct (Hk i v k Hvi Hki) as (Hvk & a0 & l0 & Ha0 & Hl0 & Hp).
    apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & _).
    destruct (value_premise _ _ _ _ _ _ _ Hvk Hc) as (_ & Hin & Hm). destruct v as [x|l']; [simpl in Hn; set_solver|].
    simpl in Hm, Hin, Hn. subst l'. exact (HΣ _ Hin a Hn).
Qed.

(** ** The replacement's static occurrences *)

Lemma static_replacement DD Θ G A A1 N U (F : LocSet) lout τ a :
  call_aenv (DD := DD) Θ A lout = Some A1 → (∀ x, x ∈ F ↔ OutFam DD lout τ x) →
  StaticOcc G (MkAlCtx A1 (N ∪ F) U) a → StaticOcc G (MkAlCtx A N U) a ∨ a = NAtom (loc_atom lout).
Proof.
  intros HA1 HF Ho. pose proof HA1 as HA1'. unfold call_aenv in HA1'.
  apply a_desc_Some in HA1' as (τR & f & _ & _ & Hf & _).
  assert (Hkey : AEnvOcc A (NRegion (pos_region (loc_pos lout)))) by (exists (pos_region (loc_pos lout)), (Started f); by split; [|left]).
  unfold StaticOcc in *. cbn [ac_A ac_N ac_U] in *.
  destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; try (left; tauto).
  - destruct (call_aenv_occ DD Θ A lout A1 a HA1 Ho) as [H| ->]; [left; tauto|by right].
  - apply elem_of_locset_names in Ho as (x & Hx & Hn). apply elem_of_union in Hx as [Hx|Hx].
    + left. do 4 right. left. apply elem_of_locset_names. by exists x.
    + apply HF in Hx as (πc & _ & ->). unfold loc_names, pos_names in Hn. simpl in Hn.
      apply elem_of_cons in Hn as [->|Hn]; [by right|]. apply elem_of_list_singleton in Hn as ->. left. do 3 right. by left.
Qed.

(** ** The reduct-side facts at a configuration *)

Theorem dapp_reduct_facts DD FD b Θ S M E fn locs vs τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τr →
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ t G Ω l Ω' ts0 xs0 ef0 ks Ω0 t0 Ωc F A1 t5 B,
    CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' ∧
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) ∧
    AlCtxEq Ω0 Ω ∧
    (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
    call_aenv (DD := DD) Θ (ac_A Ω0) (lty_loc t0) = Some A1 ∧
    (* rp:typing, rp:outputs *)
    TValid DD FD t5 ∧ ClauseComplete t5 ∧
    tconcl t5 = JExp (MkEJ Θ G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) r' t0
      (MkAlCtx B (ac_N Ω0 ∖ F) ({[lty_loc t0]} ∪ ac_U Ω0))) ∧
    AEnvEq B A1 ∧ ac_N Ωc = ac_N Ω0 ∖ F ∧ ac_U Ωc = {[lty_loc t0]} ∪ ac_U Ω0 ∧ AEnvEq (ac_A Ωc) (ac_A Ω0) ∧
    (* rp:invariant *)
    WfInv DD FD b Θ G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) M S r' ∧
    Adequate DD Θ (judg_frame G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) None (Some (fill E r')) S M FD (Some b)) ∧
    (* rp:grounded, for the whole reduct expression *)
    Grounded G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) M (fill E r') FD ∧
    (* rp:singly *)
    SinglyBoundAgainst r' FD (b_atom b) (b_reg b) ∧ SinglyBoundAgainst (fill E r') FD (b_atom b) (b_reg b) ∧
    (* rp:settled at the enclosing derivation's target pair *)
    (∀ x, x ∈ ac_N Ω' → loc_atom x ≠ loc_atom (lty_loc t0)) ∧
    Discharged (ac_N Ω0 ∪ F) (ac_N Ω') (ac_U Ω') ∧
    (* the step's own supply: the names it freshens are the reduct's binders *)
    (∃ sup, FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ expr_binders r' = sup).
Proof.
  intros Hcfg Hst.
  destruct (dapp_transport_cfgwf DD FD b Θ S M E fn locs vs τr Θ' S' M' r' Hcfg Hst)
    as (-> & -> & -> & ts & xs & e & sup & e1 & θ & t & G & Ω & l & Ω' & ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc &
        fd & Nb & k & Hw & Hfl & Hpk & Hfr & Hθ & Hr' & Hs & HΩ & Hfd & Hname & Hvf & Hccf & Hbody & _ & _ & H).
  cbv zeta in H. destruct H as (_ & _ & _ & F & As & As' & A1 & t5 & B & _ & _ & _ & HF & _ & _ & HA1 & Hv5 & Hcc5 &
    _ & Hc5 & HB).
  destruct (dapp_step_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hst)
    as (_ & _ & _ & ts' & xs' & e' & sup' & e1' & θ' & Hfl' & HSF & _ & _ & Hll & Hcons & _).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl Hfl') as (<- & <- & <-).
  destruct (replacement_storewf_at DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e ts0 xs0 ef0 ks Ω0 t0 Ωc F A1
    Hw Hfl Hs HΩ HF HA1) as (Hτ & Hal & Hswf).
  pose proof Hcfg as [Hwf _]. pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & (Hlog & _ & Hswf0 & Hadq0) & Hboot & _).
  pose proof HΩ as (HA & HN & HU).
  assert (Happ := TValid_subtree (DD := DD) (FD := FD) _ _ _ Hv Hs).
  pose proof (cfg_fun_world _ _ _ _ _ _ _ _ fn Hcfg) as Hok.
  pose proof (cfg_scheme_agree _ _ _ _ _ _ _ _ _ _ _ _ _ Hw) as Hagr.
  (* scope, binders and names; binder uniqueness *)
  assert (Hcore : ScopeDisc r' ∧ expr_binders r' = sup ∧
            (∀ n, n ∈ expr_names r' → sort_of n ≠ 2 → n ∈ sup ∨ n ∈ expr_names (EApp fn locs vs)) ∧
            SinglyBoundAgainst r' FD (b_atom b) (b_reg b) ∧ SinglyBoundAgainst (fill E r') FD (b_atom b) (b_reg b)).
  { subst r'. destruct G as [Γc Σc Cc], Ω0 as [Ac Nc Uc].
    destruct (reduct_scope_core DD FD Θ S M E fn locs vs ts xs e sup e1 θ (b_atom b) (b_reg b) ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc
      t0 Ωc ks fd Nb [k] Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hagr Hfd Hname Hvf Hccf Hθ) as (_ & H1 & _ & H2 & H3).
    destruct (dapp_singly DD FD Θ S M E fn locs vs ts xs e sup e1 θ (b_atom b) (b_reg b) ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc
      t0 Ωc ks fd Nb [k] Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hagr Hfd Hname Hvf Hccf Hθ Hboot) as [H4 H5].
    done. }
  destruct Hcore as (HSr & Hbr & Hnr & HSB1 & HSB2).
  (* the subject's adequacy, read at every node of t₅ *)
  assert (Hold : ExprAdq DD Θ (EApp fn locs vs)).
  { apply (ExprAdq_fill (DD := DD) (Θ := Θ) E).
    exact (CfgWFAt_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ _ _ Hw). }
  assert (Hred : ExprAdq DD Θ r').
  { pose proof (lem_annotations_coherent Hwf t5 Hv5 Hcc5) as Han. rewrite Hc5 in Han.
    destruct (Han (cfg_coherent_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ Hw)) as (_ & _ & Hall).
    pose proof (typed_adequate_names (FD := FD) Hwf t5 Hv5 Hcc5 Hall) as Hta. rewrite Hc5 in Hta. apply Hta. split.
    - intros R τ HR HL. destruct (Hnr (NRegion R) HR ltac:(done)) as [Hp|He].
      + exfalso. apply (pick_region Θ S M E _ FD sup Hpk _ R Hp eq_refl). by apply elem_of_dom; eexists.
      + destruct (ExprAdq_declared_lr (DD := DD) Θ _ Hold) as [HD _]. by apply (HD R τ He HL).
    - subst r'. rewrite (lr_reduct ts locs sup e e1 θ Hfr). rewrite <-Hbody.
      destruct Hadq0 as (_ & _ & _ & Hbodies & _). simpl in Hbodies. rewrite Forall_forall in Hbodies.
      exact (proj2 (ExprAdq_declared_lr (DD := DD) Θ _ (Hbodies fd Hfd))). }
  (* the replacement's static occurrences are the configuration's, or L_out's atom *)
  assert (Hocc : ∀ a, StaticOcc G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) a → StaticOcc G Ω a ∨ a = NAtom (loc_atom (lty_loc t0))).
  { intros a Ha. rewrite <-Hτ in HF. destruct (static_replacement DD Θ G (ac_A Ω0) A1 (ac_N Ω0) (ac_U Ω0) F (lty_loc t0) (lty_ty t0) a
      HA1 HF Ha) as [H|H]; [left|by right]. apply (StaticOcc_same G Ω Ω0). done. by destruct Ω0. }
  (* T-App's own outputs *)
  destruct G as [Γc Σc Cc], Ω0 as [Ac Nc Uc], Ωc as [Ac' Nc' Uc']. simpl in *.
  pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hrule & _). simpl in Hrule.
  destruct Hrule as (_ & _ & _ & _ & _ & _ & _ & _ & HlN & _ & _ & _ & HAo & HNo & HUo).
  assert (HlM : NAtom (loc_atom (lty_loc t0)) ∈ menv_names M).
  { destruct Hswf0 as (_ & _ & _ & Hnur & _). rewrite <-HN in Hnur. destruct (Hnur _ HlN) as (c & Hc' & _).
    exact (proj1 (MDef_names DD Θ M _ (ex_intro _ c Hc'))). }
  do 3 (split; [done|]). exists t, (MkTyCtx Γc Σc Cc), Ω, l, Ω', ts0, xs0, ef0, ks, (MkAlCtx Ac Nc Uc), t0,
    (MkAlCtx Ac' Nc' Uc'), F, A1, t5, B. simpl. rewrite <-Hτ in HF, Hc5.
  assert (Ht0 : MkLTy (lty_ty t0) (lty_loc t0) = t0) by (by destruct t0). rewrite Ht0 in Hc5. split_and!; try done.
  - apply set_eq. intros x. rewrite HNo, elem_of_difference, HF. unfold OutFam. tauto.
  - rewrite HUo. set_solver.
  - (* WfInv *) split_and!; [done|done|exact Hswf|].
    apply (adequate_replace DD Θ (MkTyCtx Γc Σc Cc) Ω _ (fill E (EApp fn locs vs)) r' S M FD (Some b) Hadq0); [|done].
    intros R HR. by destruct (Hocc _ HR).
  - apply (adequate_replace DD Θ (MkTyCtx Γc Σc Cc) Ω _ (fill E (EApp fn locs vs)) (fill E r') S M FD (Some b) Hadq0).
    + intros R HR. by destruct (Hocc _ HR).
    + apply (ExprAdq_fill_replace DD Θ E (EApp fn locs vs) r'); [|done].
      exact (CfgWFAt_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ _ _ Hw).
  - apply (grounded_replace _ Ω _ M E (EApp fn locs vs) r' FD Hgr).
    + intros a Hs' Ha. destruct (Hocc a Ha) as [H| ->]; [by left|by right].
    + intros a Ha Hs'. left. destruct Hswf0 as (Hcomp & _ & _ & Hnur & _). simpl in Hcomp, Hnur. rewrite <-HN in Hnur.
      by apply (call_names_menv DD FD Θ S M ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc fn locs vs t0 (MkAlCtx Ac' Nc' Uc') ks Happ Hcomp Hnur a).
  - intros x Hx. apply (root_output_atom DD FD b Θ S M _ τr t (MkTyCtx Γc Σc Cc) Ω l Ω' (lty_loc t0) Hw); [|done].
    by rewrite <-HN.
  - rewrite HN. apply (discharge_replacement _ _ _ _ (lty_loc t0)); [exact Hdis| |].
    + intros x Hx. apply HF in Hx as (πc & _ & ->). done.
    + intros x Hx. apply (root_output_atom DD FD b Θ S M _ τr t (MkTyCtx Γc Σc Cc) Ω l Ω' (lty_loc t0) Hw); [|done].
      by rewrite <-HN.
  - by exists sup.
Qed.
