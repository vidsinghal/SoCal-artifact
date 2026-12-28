(** * lem:preservation-ca at a general rooted D_step

    Lean [Results/PreservationCA.lean] ([lem_preservation_ca],
    [lem_preservation_ca_package]).

    The contract is [PresHyps] (lem:preservation-lv's), at a D_step deriving
    [case locval(ls) of pats], rooted in a D_root of [E_out[case …]] through an
    explicit D₀, a finite inert set [Q] and an address. [Γ] is arbitrary and [Q]
    may be nonempty. No configuration is assumed. Unlike the [letloc] cases the
    statement has no target-atom condition: the step's renaming is the identity.

    The step is the actual D-Case contraction ([inv_case]): the scrutinee's
    resolution and tag, the selected clause, the fresh atoms, the threaded cursors
    [d], [g], [f], [cj], and the exact reduct [osub … θ (rn (case_ren bs Lfs) eκ)],
    at the whole expression's footprint. The new map bindings are the **starting**
    cursors [case_starts cj f m n]; the traversals' ends ([case_end]) only thread.
    The clause-local [case_ren] is no step renaming: [ca_sd] carries [ren_id]. [CasePicks]
    ties [ca_sd]'s atoms to the post-state map.

    - [ca_scrutinee]: T-Case and T-Concrete-Loc: the scrutinee stands in [Σ].
    - [lem_preservation_ca]: the complete package, typed by [dcase_reduct_typed],
      with [CaseAtomsFixed] derived ([case_atoms_fixed]);
      [lem_preservation_ca_package]: the existential form; [ca_focus]: the focused
      nodes; [cfg_ca_hyps], [ca_package_cfg]: the configuration's [Q = ∅] instance. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic
  Rename Results.Rename Subst Results.Subst CASubst Results.CASubst ValSubst Results.ValSubst OpSubst Results.OpSubst
  Results.Adequacy StoreWF Results.StoreWF Alloc Results.Alloc Resolve
  Results.Resolve Chains Results.Chains Results.CfgClause Results.Descent Results.Inversion Results.StepReady
  Results.ReductSingly Results.DAppCfg Results.DAppReduct Package Results.DAppPackage Results.Restriction
  Results.InertRestore Results.Rooted Results.UnkeyedPending Results.PendingPaths Results.TsFacts Results.ApRooted
  Prepare Results.Prepare Results.PendingOut Results.PreservationLV AtomMap Results.AtomMap Results.AtomEquiv
  Results.SubstBridge Results.CaseAtoms Results.EnvInConfig Results.LSBridge Results.ReductAdequacy Results.ReductScope
  Results.MapFresh Results.PreservationLS Results.PackageFocus Results.PackageFocusCases Results.CABridge
  Results.StoreCase Results.NameCensus Results.CaseReduct.

(** ** The scrutinee *)

Lemma ca_scrutinee DD FD Dstep Θ G Ω ls pats τ̂ Ωo :
  TValid DD FD Dstep → tconcl Dstep = JExp (MkEJ Θ G Ω (ECase (VLoc ls) pats) τ̂ Ωo) → ls ∈ tc_S G.
Proof.
  intros Hv Hc. destruct (tinv_case (DD := DD) (FD := FD) Dstep _ _ _ _ _ _ _ Hv Hc)
    as (s & ks & _ & _ & _ & (k0 & _ & Hv0 & Hp0) & _).
  apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & _ & _ & _).
  destruct (tinv_concloc (DD := DD) (FD := FD) k0 _ _ _ _ _ _ Hv0 Hc0) as (_ & Hcl0). destruct G as [Γ Σ C].
  simpl in Hcl0. destruct Hcl0 as (_ & H & _). exact H.
Qed.

(** One datatype, one selected clause: the step's constructor entry and clause are
    the typing's. T-Concrete-Loc types the scrutinee at the position's type, swf:complete
    and lem:vwf-inv read [K] in that type, and ⊢data makes the field vector unique; so the
    selected clause's T-Pattern premises compute the step's field types and positions, in
    binder order. T-Case's distinctness is what makes the selection unique, and T-Pattern's
    make the clause's annotation atoms and variables distinct: at a typed clause neither
    is read from the raw rule, whose duplicate-domain decision stays open. *)
Theorem ca_clause_agrees DD FD Dstep Θ Γ Σ C Ω ls pats τ̂ Ωo St M i CF K τ τs κ bs eκ :
  WfDecl DD → MWF DD Θ M → Complete DD Θ St M Σ → TValid DD FD Dstep →
  tconcl Dstep = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ECase (VLoc ls) pats) τ̂ Ωo) →
  MRes DD Θ M ls (CMk i CF) → TagAt St (loc_pos ls) i K → InCtors DD τ K τs → pats !! κ = Some (PClause K bs eκ) →
  ∃ s, lty_loc s = ls ∧ lty_ty s = τ ∧ NoDup (pat_con <$> pats) ∧ ((λ b : Var * LTy, lty_ty b.2) <$> bs) = τs ∧
    NoDup (binder_atoms bs) ∧ NoDup bs.*1 ∧
    ∀ h b, bs !! h = Some b → loc_pos (lty_loc b.2) =
      if decide (h < num_factored τs τ) then pos_extend (loc_pos ls) [MkKey K (S h)] else loc_pos ls.
Proof.
  intros Hwf HMs Hcomp Hv Hc Hres Htag HInC Hκ.
  destruct (tinv_case (DD := DD) (FD := FD) Dstep _ _ _ _ _ _ _ Hv Hc) as (s & ks & Htr & Hrc & Hlen & (k0 & _ & Hv0 & Hp0) & Hcl).
  apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & _ & _ & _).
  destruct (tinv_concloc (DD := DD) (FD := FD) k0 _ _ _ _ _ _ Hv0 Hc0) as (_ & Hcl0). simpl in Hcl0.
  destruct Hcl0 as (Hsl & HlsΣ & HTs & _).
  destruct (lookup_lt_is_Some_2 ks (Datatypes.S κ)) as [kc Hkc].
  { rewrite Hlen. apply lookup_lt_Some in Hκ. lia. }
  destruct (Hcl κ _ kc Hκ Hkc) as (Hvc & Hpc).
  apply PatPrem_inv in Hpc as (Gc & Ac & Nc & Uc & Oc & Hcc' & <- & _ & <- & <- & _).
  destruct (tinv_pattern (DD := DD) (FD := FD) kc _ _ _ _ _ _ _ _ _ _ _ Hvc Hcc') as (kb & _ & Hrp & _).
  simpl in Hrp. destruct Hrp as (HInCb & _ & Hnda & Hndv & _ & Hposp).
  destruct (case_facts Σ St M ls i CF K τ τs (lty_ty s) Hwf HMs Hcomp HlsΣ HTs Hres Htag HInC)
    as [Hτ Huq].
  destruct (Huq _ _ HInCb) as [_ Hτs]. simpl in Hrc.
  exists s. split_and!; [by rewrite Hsl|done|apply Hrc|done|exact Hnda|exact Hndv|].
  intros h b Hb. rewrite (Hposp h b Hb), Hτs, Hτ, Hsl. done.
Qed.

(** ** lem:preservation-ca *)

Theorem lem_preservation_ca DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω ls pats τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ECase (VLoc ls) pats) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ECase (VLoc ls) pats) Θ' S' M' r' →
  ∃ i CF K τ τs κ bs eκ n m (d g f cj : nat → cursor) Lfs θ D'',
    (* the actual step: the scrutinee, the selected clause, its fresh atoms *)
    MRes DD Θ M ls (CMk i CF) ∧ TagAt S (loc_pos ls) i K ∧ InCtors DD τ K τs ∧ TyAt DD Θ (loc_pos ls) τ ∧
    pats !! κ = Some (PClause K bs eκ) ∧ (∀ κ' p', pats !! κ' = Some p' → pat_con p' = K → κ' = κ) ∧
    n = length τs ∧ length bs = n ∧ m = num_factored τs τ ∧
    (∀ h b, bs !! h = Some b →
       τs !! h = Some (lty_ty b.2) ∧ loc_pos (lty_loc b.2) = case_pos (loc_pos ls) K m (h + 1)) ∧
    (* the selection and field order agree with T-Case's and T-Pattern's premises *)
    (∃ s, lty_loc s = ls ∧ lty_ty s = τ ∧ NoDup (pat_con <$> pats) ∧ ((λ b : Var * LTy, lty_ty b.2) <$> bs) = τs ∧
       NoDup (binder_atoms bs) ∧ NoDup bs.*1 ∧
       ∀ h b, bs !! h = Some b → loc_pos (lty_loc b.2) =
         if decide (h < m) then pos_extend (loc_pos ls) [MkKey K (Datatypes.S h)] else loc_pos ls) ∧
    length Lfs = n ∧ FreshPicks Θ S M Eout (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) ∧
    (* the step's cursor threading: factored fields replace, then the tag advances *)
    (d 0 = CMk i CF ∧ (∀ j, 1 ≤ j → j ≤ m → proj (d (j - 1)) [MkKey K j] = Some (cj j)) ∧
     (∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)) ∧ f 0 = tag_next (d m)) ∧
    (* each field's traversal, from its starting cursor to its end *)
    (∀ h τh, τs !! h = Some τh →
       VWF DD S (case_pos (loc_pos ls) K m (Datatypes.S h)) (case_start cj f m (Datatypes.S h)) τh
         (case_end g f m (Datatypes.S h))) ∧
    (* the state: the bindings are the starting cursors *)
    Θ' = Θ ∧ S' = S ∧
    M' = list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M ∧
    (* the step's substitution; the exact operational reduct, and the plain substitution it is *)
    vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ ∧
    r' = osub (footprint FD Θ S M Eout (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ) ∧
    r' = vsub θ (rn (case_ren bs Lfs) eκ) ∧
    (* the step's own data *)
    CaseStepOf DD FD Θ S M Eout (ECase (VLoc ls) pats) r' (ca_sd Lfs) ∧ CasePicks M M' Lfs ∧
    (* the sorts *)
    AOfSort DD Θ (ac_A Ω) ∧ AOfSort DD Θ (ac_A Ωo) ∧ MWF DD Θ M' ∧
    (* def:reduct-package: C, A, N, U unchanged, A''' = A_o, 𝒱 = ∅ *)
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (ECase (VLoc ls) pats) τ̂ Ωo) Ntgt Utgt S M Θ S M' r' Eout CHole (ca_sd Lfs)
      (tc_S G ∪ list_to_set (zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n))) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω)
      (ac_A Ωo) ∅ D''.
Proof.
  intros H Hst.
  pose proof (ph_wf H) as Hwf. pose proof (ph_swf H) as Hswf. pose proof (ph_frame H) as Hadq.
  destruct (ph_rooted_facts H) as (Hcc & HsA & HsAo & Hk1 & Hk2 & Hdom).
  pose proof (ph_out_paths H) as Hpaths.
  pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
  pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
  pose proof (ph_dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hdis.
  pose proof (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
  pose proof (ph_locs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HΓ.
  pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
  pose proof (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & _).
  pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HMs.
  pose proof (ca_scrutinee DD FD Dstep Θ G Ω ls pats τ̂ Ωo Hv Hc) as HlsΣ.
  pose proof Hst as Hst'.
  apply inv_case in Hst' as (ls' & i & CF & K & τ & τs & κ & bs & eκ & n & m & pp & d & g & f & τf & cj & Lfs & θ & Hrest).
  destruct Hrest as (Hls & Hres & Htag & HInC & Hκ & Huq & Hn & Hbn & Hm & Hpp & Hd0 & Hτf & Hcj & Hfac & Hdj & Hf0 & Hself &
    Hpos & HLn & Hfp & _ & Hθ & -> & -> & HM' & Hr').
  injection Hls as <-. subst pp.
  destruct G as [Γ Σ C], Ω as [A N U], Ωo as [Ao No Uo]. simpl in HlsΣ.
  (* the step's cursors, packaged *)
  assert (Hcs : CaseCursors DD S (loc_pos ls) K τ τs n m g f τf cj) by (split; try done).
  destruct (case_picks Θ S M Eout (ECase (VLoc ls) pats) FD Lfs Hfp) as [HndLf HLfM].
  (* the fresh atoms are fresh for every static component (lem:env-in-config) *)
  assert (HLfS : ∀ a, a ∈ Lfs → ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom a)).
  { intros a Ha. destruct Hfp as [_ Hf]. rewrite Forall_forall in Hf.
    apply (lem_env_in_config _ _ S M _ FD _ Hgr); [done|]. apply (proj1 (Hf (NAtom a) ltac:(by apply elem_of_list_fmap_1))). }
  assert (HLfΣ : ∀ a, a ∈ Lfs → NAtom a ∉ locset_names Σ) by (intros a Ha Hn'; apply (HLfS a Ha); by right; left).
  assert (HLfC : ∀ a, a ∈ Lfs → NAtom a ∉ cenv_names C) by (intros a Ha Hn'; apply (HLfS a Ha); by right; right; left).
  assert (HLfA : ∀ a, a ∈ Lfs → ¬ AEnvOcc A (NAtom a)) by (intros a Ha Hn'; apply (HLfS a Ha); by do 3 right; left).
  assert (HLfN : ∀ a, a ∈ Lfs → NAtom a ∉ locset_names N) by (intros a Ha Hn'; apply (HLfS a Ha); by do 4 right; left).
  assert (HLfU : ∀ a, a ∈ Lfs → NAtom a ∉ locset_names U) by (intros a Ha Hn'; apply (HLfS a Ha); by do 5 right).
  pose proof Hswf as Hswf0. destruct Hswf0 as (Hcomp & _).
  pose proof (case_scrutinee_tyat Σ S M ls i CF K τ τs Hwf HMs Hcomp HlsΣ Hres Htag HInC) as HTρ.
  (* the selected clause against the typing: its annotation atoms are distinct by T-Pattern *)
  destruct (ca_clause_agrees DD FD Dstep Θ Γ Σ C (MkAlCtx A N U) ls pats τ̂ (MkAlCtx Ao No Uo) S M i CF K τ τs κ bs eκ Hwf HMs Hcomp Hv Hc
    Hres Htag HInC Hκ) as (s & Hsl & Hsτ & Hnd & Hbτ & Hnda & Hndv & Hbp).
  (* the exact reduct, typed at D_step's own result and outputs *)
  destruct (dcase_reduct_typed DD FD Θ S M Eout Γ Σ C (MkAlCtx A N U) ls pats τ̂ (MkAlCtx Ao No Uo) Dstep K τ τs κ bs eκ n m
    Lfs θ Hwf Hv Hcc Hc HΓ Hgr (case_atoms_fixed Dstep _ _ _ _ _ _ _ Hv Hcc Hc) Hκ Hn Hbn Hm Hpos HLn Hfp Hnda Hθ)
    as [Hred HTr].
  destruct (Typing_tree (DD := DD) (FD := FD) _ HTr) as (D'' & HvD & HcD).
  assert (Hrv : r' = vsub θ (rn (case_ren bs Lfs) eκ)) by (rewrite Hr'; exact Hred).
  rewrite <-Hrv in HcD.
  assert (HMs' : MWF DD Θ (list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M))
    by exact (case_mwf M S Lfs (loc_pos ls) K τ τs n m g f τf cj Hwf HMs Hcs HTρ HLn HndLf HLfM).
  assert (HΘR : ∀ R, is_Some (A !! R) → ∃ τR, Θ !! R = Some τR).
  { intros R [s0 Hs']. destruct Hadq as [Hcov _]. destruct (Hcov R) as [τR HR]; [|by exists τR].
    simpl. left. do 3 right. left. exists R, s0. split; [done|by left]. }
  subst M'.
  exists i, CF, K, τ, τs, κ, bs, eκ, n, m, d, g, f, cj, Lfs, θ, D''.
  split; [exact Hres|]. split; [exact Htag|]. split; [exact HInC|]. split; [exact HTρ|]. split; [exact Hκ|]. split; [exact Huq|].
  split; [exact Hn|]. split; [exact Hbn|]. split; [exact Hm|]. split; [exact Hpos|].
  split; [exists s; split_and!; [done|done|done|done|done|done|]; intros h x Hx; rewrite (Hbp h x Hx); by subst m|].
  split; [exact HLn|]. split; [exact Hfp|]. split; [split_and!; done|].
  split; [intros h τh Hh; exact (case_start_vwf _ _ _ _ _ _ _ _ _ _ _ _ _ Hwf Hcs Hh)|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hθ|]. split; [exact Hr'|]. split; [exact Hrv|].
  split; [exists ls, pats, i, CF, τ, τs, κ, K, bs, eκ, m, Lfs, θ; split_and!; try done; [lia|by rewrite Hbn]|].
  split; [apply (case_picks_of Θ S M Eout (ECase (VLoc ls) pats) FD); [rewrite length_case_poss; lia|rewrite length_case_starts; lia|done]|].
  split; [exact HsA|]. split; [exact HsAo|]. split; [exact HMs'|].
  unfold ReductPackageAt. cbn [sd_ren ca_sd ren_id rn_locset rn_cenv rn_aenv rn_lty sd_QB sd_callOut sd_bound sd_atoms
    sd_regions sd_wdest sd_row ej_theta ej_ty ej_in ej_out ej_e ej_t tc_G tc_S tc_C ac_A ac_N ac_U id].
  split_and!.
  - exact Hc.
  - intros R τR HR. done.
  - exact HvD.
  - rewrite HcD. by rewrite union_empty_r_L.
  - intros l Hl. by apply not_elem_of_empty in Hl.
  - intros l _ Hl. by apply not_elem_of_nil in Hl.
  - by rewrite union_empty_r_L.
  - (* rp:grounded *)
    rewrite Hrv. exact (case_grounded Dstep Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) ls pats τ̂ (MkAlCtx Ao No Uo) M S S Eout Eout κ K bs eκ
      Lfs m n cj f θ Hv Hcc Hc Hswf HsA HΓ Hgr Hκ HLn Hfp).
  - (* rp:singly *)
    rewrite Hrv. exact (case_singly Θ S M Eout ls pats κ K bs eκ FD (b_atom b) (b_reg b) Lfs m n θ Hκ Hfp ltac:(lia) Hnda Hθ Hsb).
  - (* rp:invariant *)
    split_and!.
    + exact (case_wlog M Lfs (loc_pos ls) K m n cj f S HLfM Hlog).
    + done.
    + exact (storewf_case Σ C A N U M S ls i CF K τ τs n m g f τf cj Lfs Hwf HMs Hswf HlsΣ Hres Htag Hcs HLn HndLf HLfM HLfΣ
        HLfC HLfA HLfN HLfU).
    + rewrite Hrv. exact (case_adequate DD Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) ls pats S M FD (Some b) κ K bs eκ Lfs m n cj f θ Hκ Hθ Hadq).
  - intros l Hl. apply elem_of_union_l. exact Hl.
  - intros l le Hl. done.
  - intros l le H1 H2. by rewrite H2 in H1.
  - (* agreement at every output pending position: both defined *)
    intros q (l & Hl & <-). destruct (obs_defined DD Θ Ao _ _ HsAo (Hk2 l Hl) (Hpaths l Hl)) as [o Ho].
    by exists o.
  - (* agreement at the root of every key of D_step's own input *)
    intros R HR. destruct (HΘR R HR) as [τR HτR].
    assert (HkR : is_Some (Ao !! R)) by (apply elem_of_dom; simpl in Hdom; rewrite Hdom; by apply elem_of_dom).
    destruct (obs_defined DD Θ Ao R [] HsAo HkR (ex_intro _ τR (conj HτR (PathOf_nil _ _)))) as [o Ho].
    by exists o.
  - (* entry names: lem:output-atoms *)
    intros R f0 π a HR Hf.
    assert (Hocc : OutOcc (MkAlCtx Ao No Uo) (NAtom a)).
    { left. exists R, (Started f0). split; [done|]. right. by exists π, a. }
    destruct (lem_output_atoms (DD := DD) (FD := FD) Dstep Θ _ _ _ τ̂ _ Hwf Hv Hcc Hc a Hocc) as [He|Hs].
    + by right; left.
    + by left.
  - intros R HR. by apply not_elem_of_nil in HR.
  - intros q. left. intros o. done.
  - intros lout DB [=].
  - (* rp:pending: N'' = N *)
    intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB, HDB''. injection HDB as <-. injection HDB'' as <-.
    rewrite HcD in HcB. injection HcB as <-. eexists. split; [exact Hc|]. reflexivity.
  - intros n0 ev Hn0 Hev. rewrite lookup_ge_None_2 in Hev; [done|lia].
  - (* rp:local: only Σ'' has new members: the picked atoms, at the scrutinee's region *)
    split_and!.
    + intros l Hl. by apply not_elem_of_empty in Hl.
    + intros l Hl Hn0. apply elem_of_union in Hl as [Hl|Hl]; [by apply Hn0 in Hl|].
      exact (case_new_loc_local ls pats Lfs _ K m n l Hl).
    + intros l Hl Hn0. by apply Hn0 in Hl.
    + intros l Hl Hn0. by apply Hn0 in Hl.
    + intros l le H1 H2. by rewrite H2 in H1.
    + intros R s0 H1 H2. by rewrite H2 in H1.
    + intros q l1 l2 H1 H2 Hne. exfalso. apply Hne. unfold ObsAt in H1, H2.
      by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros q l1 l2 H1 H2 Hne. exfalso. apply Hne. unfold ObsAt in H1, H2.
      by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros R s0 H1 H2. by rewrite H2 in H1.
Qed.

(** The package with its components existential (def:reduct-package's own form), at
    the step's own data. *)
Corollary lem_preservation_ca_package DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω ls pats τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ECase (VLoc ls) pats) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ECase (VLoc ls) pats) Θ' S' M' r' →
  ∃ Lfs, CaseStepOf DD FD Θ S M Eout (ECase (VLoc ls) pats) r' (ca_sd Lfs) ∧ CasePicks M M' Lfs ∧
    ReductPackage DD FD b Dstep (MkEJ Θ G Ω (ECase (VLoc ls) pats) τ̂ Ωo) Ntgt Utgt S M Θ' S' M' r' Eout CHole (ca_sd Lfs).
Proof.
  intros H Hst.
  destruct (lem_preservation_ca _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (i & CF & K & τ & τs & κ & bs & eκ & n & m & d & g & f & cj & Lfs & θ & D'' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        _ & _ & _ & -> & -> & HM & _ & _ & _ & Hsd & Hpk & _ & _ & _ & Hpkg).
  exists Lfs. split; [done|]. split; [done|]. by eexists _, _, _, _, _, _, _, _.
Qed.

(** ** The package's focused nodes (the linkage of [SoCal.Results.PackageFocus]) *)
Corollary ca_focus DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω ls pats τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ECase (VLoc ls) pats) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ECase (VLoc ls) pats) Θ' S' M' r' →
  ∃ Lfs, CaseStepOf DD FD Θ S M Eout (ECase (VLoc ls) pats) r' (ca_sd Lfs) ∧ CasePicks M M' Lfs ∧
    ∃ N'' D'' jB'', TValid DD FD D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
      PendUp DD PR_Same Dstep N''.
Proof.
  intros H Hst.
  destruct (lem_preservation_ca_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst) as (Lfs & Hsd & Hpk & Hpkg).
  exists Lfs. split; [done|]. split; [done|].
  destruct (package_hole_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (N'' & D'' & jB'' & Hv & _ & _ & Hc & He & HN & HP).
  by exists N'', D'', jB''.
Qed.

(** ** The configuration's focused D-Case redex: the [Q = ∅] instance *)

Theorem cfg_ca_hyps DD FD b Θ S M E ls pats τr t G Ω lr Ω' :
  CfgWFAt DD FD b Θ S M (fill E (ECase (VLoc ls) pats)) τr t G Ω lr Ω' →
  ∃ Dstep Ω0 τ Ωc, subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧
    PresHyps DD FD b Θ S M E Dstep t Dstep ∅ (ctx_addr E) G Ω0 (ECase (VLoc ls) pats) τ Ωc (ac_N Ω') (ac_U Ω').
Proof.
  intros Hw.
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (ECase (VLoc ls) pats)) (τ := τr) t G Ω lr Ω' Hw) as Hcc.
  pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & (Hlog & Hwf & Hswf & Hadq) & Hboot & (HMk & Hu & Hsort & _)).
  destruct (cfg_rooted (DD := DD) (FD := FD) b Θ S M _ τr t G Ω lr Ω' E (ECase (VLoc ls) pats) Hw eq_refl) as (k & Hk & Hrt).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (ECase (VLoc ls) pats) (MkLTy τr lr) Ω' Hv Hc)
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
      apply (Adequate_frame_proper G Ar A0 Nr Ur None (Some (ECase (VLoc ls) pats)) S M FD (Some b)); [by symmetry|].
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

Corollary ca_package_cfg DD FD b Θ S M E ls pats τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (ECase (VLoc ls) pats)) τr →
  BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧
  ∃ t G Ω lr Ω' Dstep Ω0 τ Ωc Lfs,
    CfgWFAt DD FD b Θ S M (fill E (ECase (VLoc ls) pats)) τr t G Ω lr Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    CaseStepOf DD FD Θ S M E (ECase (VLoc ls) pats) r' (ca_sd Lfs) ∧ CasePicks M M' Lfs ∧
    ReductPackage DD FD b Dstep (MkEJ Θ G Ω0 (ECase (VLoc ls) pats) τ Ωc) (ac_N Ω') (ac_U Ω') S M Θ' S' M' r' E CHole (ca_sd Lfs).
Proof.
  intros Hcfg Hst. pose proof Hcfg as (_ & _ & t & G & Ω & lr & Ω' & Hw).
  destruct (cfg_ca_hyps DD FD b Θ S M E ls pats τr t G Ω lr Ω' Hw) as (Dstep & Ω0 & τ & Ωc & Hs & HΩ & H).
  destruct (lem_preservation_ca _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (i & CF & K & τ0 & τs & κ & bs & eκ & n & m & d & g & f & cj & Lfs & θ & D'' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        _ & _ & _ & HΘ & HS & HM & _ & _ & _ & Hsd & Hpk & _ & _ & _ & Hpkg).
  split; [done|]. split; [done|]. exists t, G, Ω, lr, Ω', Dstep, Ω0, τ, Ωc, Lfs. split_and!; try done.
  - apply (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - subst Θ' S'. by eexists _, _, _, _, _, _, _, _.
Qed.
