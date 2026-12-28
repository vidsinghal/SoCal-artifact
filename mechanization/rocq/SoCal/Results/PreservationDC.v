(** * lem:preservation-dc: Preservation at D-DataConstructor

    The reduct package (def:reduct-package) of a D-DataConstructor
    contraction at a general rooted [D_step]: the Rocq counterpart of
    Lean's [lem_preservation_dc_package] and [lem_preservation_dc]
    ([Results/PreservationDC.lean]).

    The contract is [PresHyps] (lem:preservation-lv's) at a [D_step]
    deriving [Θ; G; Ω ⊢ K(l, v⃗) : τ̂ ⊣ Ω_o] — [Γ] arbitrary, [Q] possibly
    nonempty, no configuration — discharged against [N_tgt, U_tgt], and the
    actual [BasicStep Θ S M E_out (K(l, v⃗)) Θ' S' M' r']. Nothing else is
    assumed: no target-atom exclusion, no post-state invariant, no package
    clause.

    - The step data ([dc_sd], [DataStepOf]): identity renaming, no
      allocated region, no call output, no bound key, no freshened atom or
      region, the write destination [l], the row [PR_Data]; tied to the
      step by [DataStepOf_step] (the resolution [⟨i⟩CF], the returned
      location, the store [S · (ρ[i], K)]) and determined by it
      ([DataStepOf_unique]: the data and the store, hence the root index,
      the appended address being [ρ[i]]).
    - The reduct's typing ([dc_tree]): the one-node T-Concrete-Loc
      derivation at the redex's own located type [τ̂], at
      [Γ; Σ ∪ {l}; C; A_o, N_o, U_o] with outputs [A_o, N_o, U_o ∪ ∅]
      ([dc_tree_valid]; [U_o ∪ ∅ = U_o]).
    - Helpers: [adequate_store_ext] (adequacy across a change of [Σ], the
      allocation context and the store, the new regions old ones),
      [grounded_dc] (containment at the whole reduct expression: every new
      name is [M]'s), [dc_redex_names] (the redex's names other than
      variables are [M]'s: the destination resolves, every argument
      location is complete — so the names discarded with the arguments
      lose nothing), [dc_args_complete] (the arguments' value premises
      put their locations in [Σ]), [singly_dc].
    - [lem_preservation_dc]: the step, the exact reduct [r' = l],
      [S' = S⁺], [DataStepOf], StoreWF and AllocWF at the post-state
      ([dc_post_storewf], [dc_allocwf]), the sorts, no [Q] key in [A_o], and
      [ReductPackageAt] at [Σ'' = Σ ∪ {l}], [C'' = C],
      [A'' = A''' = A_o], [N'' = N_o], [U'' = U_o], [𝒱 = ∅], [D'' =
      dc_tree …], the containment context [E_out] (the step's own), the
      D-Ctx context the hole. Item rp:forward is read at the one appended
      event (index [|S|], address [ρ[i]]) through lem:ancestry-bound.
    - [lem_preservation_dc_package] (existential), [dc_focus] (the focused
      nodes, [package_hole_root]), [dc_package_cfg] (at a configuration,
      [Q = ∅], through [cfg_dc_hyps], with the whole
      reduct expression's adequacy and binder discipline, the latter
      through [SinglyBound_replace]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic
  Rename Results.Rename Results.Adequacy StoreWF Results.StoreWF Alloc Results.Alloc Resolve Results.Resolve Chains
  Results.Chains Results.CfgClause Results.Descent Results.Inversion Results.StepReady Results.ReductSingly
  Results.ReductAdequacy Results.MapFresh Package Results.DAppPackage Results.Restriction Results.InertRestore
  Results.Rooted Results.PreservationLV Results.PackageFocus Results.PackageFocusCases Results.AncestryBound
  Results.DCStep Results.DCRoot Results.DCWhere Results.DCStoreWF.

(** ** The step data *)

(** Identity renaming, no allocated region, no call output, no bound key,
    no freshened name, the write destination [l], the row [N'' = N_o]. *)
Definition dc_sd (l : Loc) : StepData := MkSD ren_id [] None None [] [] (Some l) PR_Data.

(** The step data of a D-DataConstructor contraction of [r] to [r'] with
    store [S'']: [r = K(l, v⃗)], [M(l) = ⟨i⟩CF], [r' = l],
    [S'' = S · (ρ[i], K)], and the data [dc_sd l]. *)
Definition DataStepOf (DD : Decls) (Θ : Theta) (S : Store) (M : MEnv) (r r' : Expr) (S'' : Store) (sd : StepData) : Prop :=
  ∃ K l vs i CF, r = EData K l vs ∧ MRes DD Θ M l (CMk i CF) ∧ r' = EVal (VLoc l) ∧
    S'' = snoc S (MkAddr (loc_pos l) i) K ∧ sd = dc_sd l.

Lemma DataStepOf_step DD FD Θ S M E K l vs Θ' S' M' r' :
  BasicStep DD FD Θ S M E (EData K l vs) Θ' S' M' r' →
  Θ' = Θ ∧ M' = M ∧ DataStepOf DD Θ S M (EData K l vs) r' S' (dc_sd l).
Proof.
  intros (i & CF & Hc & -> & -> & -> & ->)%dc_step_inv. split_and!; [done|done|].
  by exists K, l, vs, i, CF.
Qed.

(** The step determines its data and its store (and so its root index,
    the one address the store appends). *)
Lemma DataStepOf_unique DD Θ S M r r' S1 S2 sd1 sd2 :
  MAtomsUnique M → DataStepOf DD Θ S M r r' S1 sd1 → DataStepOf DD Θ S M r r' S2 sd2 → sd1 = sd2 ∧ S1 = S2.
Proof.
  intros Hu (K & l & vs & i & CF & -> & Hc & _ & -> & ->) (K' & l' & vs' & i' & CF' & He & Hc' & _ & -> & ->).
  injection He as <- <- <-. pose proof (MRes_functional _ _ _ _ Hu Hc Hc') as [= <- <-]. done.
Qed.

(** ** The reduct's typing *)

Definition dc_tree (Θ : Theta) (G : TyCtx) (Ωo : AlCtx) (l : Loc) (τ̂ : LTy) : rtree TLabel :=
  RNode (MkTLabel RConcLoc (JExp (MkEJ Θ (MkTyCtx (tc_G G) (tc_S G ∪ {[l]}) (tc_C G))
    (MkAlCtx (ac_A Ωo) (ac_N Ωo) (ac_U Ωo)) (EVal (VLoc l)) τ̂ (MkAlCtx (ac_A Ωo) (ac_N Ωo) (ac_U Ωo ∪ ∅))))) [].

Lemma dc_tree_valid DD FD Θ G Ωo l τ̂ :
  lty_loc τ̂ = l → TyAt DD Θ (loc_pos l) (lty_ty τ̂) → TValid DD FD (dc_tree Θ G Ωo l τ̂).
Proof.
  intros Hl HT. apply adequacy_ConcLoc. split; [|done]. destruct G as [Γ Σ C]. cbn. split_and!; [done|set_solver|done|].
  split_and!; [reflexivity|done|]. cbn. by rewrite union_empty_r_L.
Qed.

(** ** Adequacy across the append *)

Lemma adequate_store_ext DD Θ G Ω G'' Ω'' e e'' S S'' M FD b :
  Adequate DD Θ (judg_frame G Ω None (Some e) S M FD b) →
  (∀ R, StaticOcc G'' Ω'' (NRegion R) ∨ NRegion R ∈ store_names S'' →
     StaticOcc G Ω (NRegion R) ∨ NRegion R ∈ store_names S) →
  tc_G G'' = tc_G G → tc_C G'' = tc_C G →
  ExprAdq DD Θ e'' → Adequate DD Θ (judg_frame G'' Ω'' None (Some e'') S'' M FD b).
Proof.
  intros Hold Hocc HG HC He. destruct Hold as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  assert (Hsub : ∀ R, af_occ (judg_frame G'' Ω'' None (Some e'') S'' M FD b) R →
    af_occ (judg_frame G Ω None (Some e) S M FD b) R).
  { cbn [judg_frame af_occ]. intros R [HR|[HR|[HR|[HR|HR]]]].
    - destruct (Hocc R (or_introl HR)) as [H|H]; [by left|by right; right; left].
    - by right; left.
    - destruct (Hocc R (or_intror HR)) as [H|H]; [by left|by right; right; left].
    - by right; right; right; left.
    - by do 4 right. }
  refine (conj _ (conj H2 (conj _ (conj H4 (conj _ (conj H6 (conj H7 (conj _ (conj _ H10))))))))).
  - intros R HR. exact (H1 R (Hsub R HR)).
  - cbn [judg_frame af_subjects from_option]. by constructor.
  - intros R τ HR. apply H5. cbn [judg_frame af_starts] in HR |- *. by rewrite <-HC.
  - intros t Ht. apply H8. cbn [judg_frame af_ltys] in Ht |- *. by rewrite <-HG, <-HC.
  - intros R HR. exact (H9 R (Hsub R HR)).
Qed.

Lemma store_names_snoc S a K n : n ∈ store_names (snoc S a K) ↔ n ∈ store_names S ∨ n ∈ pos_names (addr_pos a).
Proof.
  unfold store_names, snoc. rewrite fmap_app, join_app, elem_of_app. simpl. rewrite ?app_nil_r. done.
Qed.

(** ** Containment at the whole reduct expression *)

Lemma grounded_dc Γ Σ C A N U A' N' U' M E r r' l FD :
  Grounded (MkTyCtx Γ Σ C) (MkAlCtx A N U) M (fill E r) FD →
  (∀ a, a ∈ expr_names r → sort_of a ≠ 2 → a ∈ menv_names M) →
  (∀ a, a ∈ loc_names l → a ∈ menv_names M) →
  (∀ a, AEnvOcc A' a → AEnvOcc A a ∨ a ∈ loc_names l) →
  (∀ x, x ∈ N' → x ∈ N) → (∀ x, x ∈ U' → x = l ∨ x ∈ U) →
  Grounded (MkTyCtx Γ (Σ ∪ {[l]}) C) (MkAlCtx A' N' U') M (fill E r') FD.
Proof.
  intros Hgr Hr Hl HA HN HU a Hs Ho.
  assert (HM : a ∈ menv_names M → a ∈ menv_names M ++ expr_names (fill E r') ++ fundecls_names FD)
    by (intros; apply elem_of_app; by left).
  assert (Hold : StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) a →
    a ∈ menv_names M ++ expr_names (fill E r') ++ fundecls_names FD).
  { intros Ho'. pose proof (Hgr a Hs Ho') as Hin.
    apply elem_of_app in Hin as [Hin|Hin]; [by apply HM|].
    apply elem_of_app in Hin as [Hin|Hin]; [|apply elem_of_app; right; apply elem_of_app; by right].
    apply (fill_names_inv E _ r') in Hin as [Hin|Hin]; [apply elem_of_app; right; apply elem_of_app; by left|].
    apply HM. by apply Hr. }
  destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
  - apply Hold. by left.
  - apply elem_of_locset_names in Ho as (x & Hx & Hn). apply elem_of_union in Hx as [Hx|Hx%elem_of_singleton].
    + apply Hold. right; left. apply elem_of_locset_names. by exists x.
    + subst x. by apply HM, Hl.
  - apply Hold. by right; right; left.
  - destruct (HA a Ho) as [Ho'|Ho']; [apply Hold; by do 3 right; left|by apply HM, Hl].
  - apply elem_of_locset_names in Ho as (x & Hx & Hn). apply Hold. do 4 right. left.
    apply elem_of_locset_names. exists x. split; [by apply HN|done].
  - apply elem_of_locset_names in Ho as (x & Hx & Hn). destruct (HU x Hx) as [->|Hx'].
    + by apply HM, Hl.
    + apply Hold. do 5 right. apply elem_of_locset_names. by exists x.
Qed.

Lemma loc_names_menv DD Θ M l : MDef DD Θ M l → ∀ a, a ∈ loc_names l → a ∈ menv_names M.
Proof.
  intros Hl a Ha. destruct (MDef_names _ _ _ _ Hl) as [H1 H2]. unfold loc_names, pos_names in Ha. set_solver.
Qed.

(** The redex's names, variables aside, are [M]'s: the destination resolves
    and every argument location is complete. *)
Lemma dc_redex_names DD Θ M K l vs :
  MDef DD Θ M l → (∀ l', VLoc l' ∈ vs → MDef DD Θ M l') →
  ∀ a, a ∈ expr_names (EData K l vs) → sort_of a ≠ 2 → a ∈ menv_names M.
Proof.
  intros Hl Hvs a Ha Hs. cbn [expr_names] in Ha. apply elem_of_app in Ha as [Ha|Ha]; [by apply (loc_names_menv DD Θ M l)|].
  apply elem_of_list_join in Ha as (ns & Ha & Hns). apply elem_of_list_fmap in Hns as (v & -> & Hv).
  destruct v as [x|l']; simpl in Ha.
  - apply elem_of_list_singleton in Ha as ->. done.
  - by apply (loc_names_menv DD Θ M l' (Hvs l' Hv)).
Qed.

(** Every argument location is in [Σ] (the arguments' value premises). *)
Lemma dc_args_complete DD FD Dstep Θ Γ Σ C Ω K l vs τ̂ Ωo :
  TValid DD FD Dstep → tconcl Dstep = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EData K l vs) τ̂ Ωo) →
  ∀ l', VLoc l' ∈ vs → l' ∈ Σ.
Proof.
  intros Hv Hc l' Hl'.
  destruct (tinv_data (DD := DD) (FD := FD) Dstep Θ _ Ω K l vs τ̂ Ωo Hv Hc) as (τs & Ls & Ls' & ks & _ & _ & Hlen & Hks).
  apply elem_of_list_lookup_1 in Hl' as [j Hj].
  destruct (lookup_lt_is_Some_2 ks j) as [k Hk]; [rewrite Hlen; by eapply lookup_lt_Some|].
  destruct (Hks j _ k Hj Hk) as (Hvk & Hf & Hsf).
  assert (HP : ∃ s, ExpPrem Θ (eq (MkTyCtx Γ Σ C)) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal (VLoc l')) s
      (AlCtxEq Ω) (tconcl k)).
  { destruct (decide (j < num_factored τs (lty_ty τ̂))) as [Hlt|Hge].
    - destruct (Hf Hlt) as (τj & _ & HP). by eexists.
    - destruct (Hsf ltac:(lia)) as (a & _ & HP). by eexists. }
  destruct HP as (s & HP). apply ExpPrem_inv in HP as (G0 & A0 & N0 & U0 & O0 & Hck & <- & _).
  destruct (value_premise (DD := DD) (FD := FD) k _ _ _ _ _ _ Hvk Hck) as (_ & HΣ & Hls). simpl in HΣ, Hls.
  by rewrite <-Hls.
Qed.

Lemma singly_dc K l vs FD Lb Rb : SinglyBoundAgainst (EData K l vs) FD Lb Rb → SinglyBoundAgainst (EVal (VLoc l)) FD Lb Rb.
Proof.
  intros (Ha & Hr & Hm & Hd). split_and!; [exact Ha|exact Hr| |].
  - intros n bd o Hs. by apply not_elem_of_nil in Hs.
  - apply (DeclScope_replace (EData K l vs) _ FD Hd). intros n Hn _. left. cbn [expr_names val_names] in Hn |- *.
    set_solver.
Qed.

(** ** lem:preservation-dc *)

Theorem lem_preservation_dc DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω K l vs τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (EData K l vs) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (EData K l vs) Θ' S' M' r' →
  Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧
  ∃ i CF,
    (* the step: the resolution, the append, the step data *)
    MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
    S' = snoc S (MkAddr (loc_pos l) i) K ∧ MkAddr (loc_pos l) i ∉ addrs S ∧
    DataStepOf DD Θ S M (EData K l vs) r' S' (dc_sd l) ∧
    (* the sorts, and no inert key *)
    AOfSort DD Θ (ac_A Ω) ∧ AOfSort DD Θ (ac_A Ωo) ∧ MWF DD Θ M ∧ (∀ R, R ∈ Q → ac_A Ωo !! R = None) ∧
    (* the post-state invariants *)
    StoreWF DD Θ (tc_S G ∪ {[l]}) (tc_C G) (ac_A Ωo) (ac_N Ωo) (ac_U Ωo) M S' ∧
    AllocWF DD Θ S' M (ac_A Ωo) (ac_N Ωo) ∧
    (* the reduct's typing *)
    TValid DD FD (dc_tree Θ G Ωo l τ̂) ∧ lty_loc τ̂ = l ∧ TyAt DD Θ (loc_pos l) (lty_ty τ̂) ∧
    (* def:reduct-package *)
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (EData K l vs) τ̂ Ωo) Ntgt Utgt S M Θ S' M r' Eout CHole (dc_sd l)
      (tc_S G ∪ {[l]}) (tc_C G) (ac_A Ωo) (ac_N Ωo) (ac_U Ωo) (ac_A Ωo) ∅ (dc_tree Θ G Ωo l τ̂).
Proof.
  intros H Hst.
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
  pose proof (DataStepOf_step DD FD Θ S M Eout K l vs Θ' S' M' r' Hst) as (_ & _ & Hsd).
  destruct (dc_post_storewf H Θ' S' M' r' Hst) as (i & CF & f & τs & Ls & Ls' & Hres & Huniq & -> & -> & -> & HS' &
    Hfr & Hwl' & HTy & _ & Hr & _ & _ & _ & HQ & Hswf' & Halloc').
  destruct G as [Γ Σ C], Ω as [A N U], Ωo as [Ao No Uo]. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in *.
  pose proof (dc_loc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as Hloc.
  pose proof (dc_dest_N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as HlN.
  (* names: the destination and every argument location resolve *)
  assert (Hcomp : ∀ l', l' ∈ Σ → MDef DD Θ M l').
  { intros l' Hl'. destruct Hswf as (Hco & _). destruct (Hco l' Hl') as (c & Hc' & _). by exists c. }
  assert (HlM : MDef DD Θ M l) by (by exists (CMk i CF)).
  assert (Hvs : ∀ l', VLoc l' ∈ vs → MDef DD Θ M l')
    by (intros l' Hl'; apply Hcomp; exact (dc_args_complete DD FD Dstep Θ Γ Σ C _ K l vs τ̂ _ Hv Hc l' Hl')).
  (* A_o's occurrences: A's, or the destination's atom *)
  assert (HAo : ∀ a, AEnvOcc Ao a → AEnvOcc A a ∨ a ∈ loc_names l).
  { intros a Ha. pose proof (dc_A' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as HA.
    destruct (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) as [A1|] eqn:E; [|done].
    simpl in HA. apply (AEnvOcc_proper _ _ _ HA) in Ha.
    destruct (a_desc_occ_elim A _ _ _ A1 a E Ha) as [->|Ha']; [right; unfold loc_names; set_solver|by left]. }
  assert (HρN : StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion (pos_region (loc_pos l)))).
  { do 4 right. left. apply elem_of_locset_names. exists l. split; [done|]. unfold loc_names, pos_names. set_solver. }
  (* adequacy of the reduct state *)
  assert (Hea : ExprAdq DD Θ (EData K l vs))
    by exact (Adequate_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ Hadq).
  assert (Hadq' : Adequate DD Θ (judg_frame (MkTyCtx Γ (Σ ∪ {[l]}) C) (MkAlCtx Ao No Uo) None (Some (EVal (VLoc l)))
      (snoc S (MkAddr (loc_pos l) i) K) M FD (Some b))).
  { apply (adequate_store_ext DD Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) _ _ (EData K l vs) _ S _ M FD (Some b) Hadq);
      [|done|done|exact (proj1 Hea)].
    intros R [Ho|Ho].
    - destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
      + left. by left.
      + apply elem_of_locset_names in Ho as (x & Hx & Hn). apply elem_of_union in Hx as [Hx|Hx%elem_of_singleton].
        * left. right; left. apply elem_of_locset_names. by exists x.
        * subst x. left. unfold loc_names, pos_names in Hn. assert (R = pos_region (loc_pos l)) as -> by set_solver.
          exact HρN.
      + left. by right; right; left.
      + destruct (HAo _ Ho) as [Ho'|Ho']; [left; by do 3 right; left|].
        left. unfold loc_names, pos_names in Ho'. assert (R = pos_region (loc_pos l)) as -> by set_solver. exact HρN.
      + apply elem_of_locset_names in Ho as (x & Hx & Hn). left. do 4 right. left. apply elem_of_locset_names.
        exists x. split; [exact (dcw_N_sub Hr x Hx)|done].
      + apply elem_of_locset_names in Ho as (x & Hx & Hn). destruct (dcw_U_cases Hr x Hx) as [->|Hx'].
        * left. unfold loc_names, pos_names in Hn. assert (R = pos_region (loc_pos l)) as -> by set_solver. exact HρN.
        * left. do 5 right. apply elem_of_locset_names. by exists x.
    - apply store_names_snoc in Ho as [Ho|Ho]; [by right|]. left. simpl in Ho.
      apply elem_of_list_singleton in Ho. injection Ho as ->. exact HρN. }
  assert (HΘR : ∀ R, is_Some (A !! R) → ∃ τR, Θ !! R = Some τR).
  { intros R [s0 Hs']. destruct Hadq as [Hcov _]. destruct (Hcov R) as [τR HR]; [|by exists τR].
    simpl. left. do 3 right. left. exists R, s0. split; [done|by left]. }
  pose proof (dc_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as (_ & HTρ & _).
  assert (HvD : TValid DD FD (dc_tree Θ (MkTyCtx Γ Σ C) (MkAlCtx Ao No Uo) l τ̂)) by (by apply dc_tree_valid).
  split_and!; [done|done|done|]. exists i, CF. subst S'.
  refine (conj Hres (conj Huniq (conj eq_refl (conj Hfr (conj Hsd (conj HsA (conj HsAo (conj HMs (conj HQ
    (conj Hswf' (conj Halloc' (conj HvD (conj Hloc (conj HTρ _)))))))))))))).
  remember (dc_tree Θ (MkTyCtx Γ Σ C) (MkAlCtx Ao No Uo) l τ̂) as D'' eqn:HD''.
  assert (HcD : tconcl D'' = JExp (MkEJ Θ (MkTyCtx Γ (Σ ∪ {[l]}) C) (MkAlCtx Ao No Uo) (EVal (VLoc l)) τ̂
    (MkAlCtx Ao No (Uo ∪ ∅)))) by (by rewrite HD'').
  assert (HsubD : subtree_at D'' (ctx_addr CHole) = Some D'') by (by rewrite HD'').
  clear HD''.
  - unfold ReductPackageAt. cbn. split_and!.
    + (* the stepping derivation *) exact Hc.
    + (* rp:theta *) intros R τR HR. done.
    + (* rp:typing *) exact HvD.
    + (* rp:outputs *) exact HcD.
    + intros l' Hl'. by apply not_elem_of_empty in Hl'.
    + intros l' _ Hl'. by apply not_elem_of_nil in Hl'.
    + (* rp:settled, against the target pair *)
      destruct Hdis as [HdN HdU]. split; [|intros x Hx; apply HdU; set_solver].
      apply set_eq. intros x. split; [|set_solver]. intros [Hx1 Hx2]%elem_of_intersection.
      apply (proj1 (set_eq _ _) HdN x). apply elem_of_intersection. split; [exact (dcw_N_sub Hr x Hx1)|done].
    + (* rp:grounded, at the whole reduct expression *)
      exact (grounded_dc Γ Σ C A N U Ao No Uo M Eout (EData K l vs) (EVal (VLoc l)) l FD Hgr
        (dc_redex_names DD Θ M K l vs HlM Hvs) (loc_names_menv DD Θ M l HlM) HAo (dcw_N_sub Hr) (dcw_U_cases Hr)).
    + (* rp:singly *) exact (singly_dc K l vs FD (b_atom b) (b_reg b) Hsb).
    + (* rp:invariant *) split_and!; [done|done|exact Hswf'|exact Hadq'].
    + (* rp:senv *) set_solver.
    + intros l' le Hl'. done.
    + intros l' le H1 H2. by rewrite H2 in H1.
    + (* agreement at every output pending position: both defined *)
      intros q (l' & Hl' & <-). destruct (obs_defined DD Θ Ao _ _ HsAo (Hk2 l' Hl') (Hpaths l' Hl')) as [o Ho].
      by exists o.
    + (* agreement at the root of every key of D_step's own input *)
      intros R HR. destruct (HΘR R HR) as [τR HτR].
      assert (HkR : is_Some (Ao !! R)) by (apply elem_of_dom; simpl in Hdom; rewrite Hdom; by apply elem_of_dom).
      destruct (obs_defined DD Θ Ao R [] HsAo HkR (ex_intro _ τR (conj HτR (PathOf_nil _ _)))) as [o Ho].
      by exists o.
    + (* entry names: lem:output-atoms *)
      intros R f0 π a HR Hf0.
      assert (Hocc : OutOcc (MkAlCtx Ao No Uo) (NAtom a)).
      { left. exists R, (Started f0). split; [done|]. right. by exists π, a. }
      destruct (lem_output_atoms (DD := DD) (FD := FD) Dstep Θ _ _ _ τ̂ _ Hwf Hv Hcc Hc a Hocc) as [He|Hs].
      * by right; left.
      * by left.
    + intros R HR. by apply not_elem_of_nil in HR.
    + intros q. left. intros o. done.
    + intros lout DB [=].
    + (* rp:pending: the row [N'' = N_o] *)
      intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB. injection HDB as <-. cbn in HDB''.
      injection HDB'' as <-. rewrite HcD in HcB. injection HcB as <-. eexists. split; [exact Hc|]. done.
    + (* rp:forward: the one appended event, through lem:ancestry-bound *)
      intros n ev Hn Hev l' Hl' ly Hanc Hdef π1 c c' Hπ Hc' Hproj.
      unfold snoc in Hev. rewrite lookup_app_r in Hev by lia.
      destruct (decide (n - length S = 0)) as [H0|H0]; [|rewrite lookup_ge_None_2 in Hev; [done|simpl; lia]].
      rewrite H0 in Hev. injection Hev as <-. injection Hl' as <-. simpl.
      destruct (lem_ancestry_bound S Σ C A N U M ly l π1 Hwf Hlog Hswf HMs HlM Hdef Hanc Hπ)
        as (cx & cy & c1 & _ & _ & _ & _ & Hall).
      destruct (Hall (CMk i CF) c Hres Hc') as (c1' & Hp1' & Hle'). rewrite Hproj in Hp1'. injection Hp1' as <-.
      exact Hle'.
    + (* rp:local *)
      assert (Hlocl : LocLocal (EData K l vs) [] [] l).
      { split; left; cbn [expr_names]; unfold loc_names, pos_names; set_solver. }
      split_and!.
      * intros x Hx. by apply not_elem_of_empty in Hx.
      * intros x Hx Hn. apply elem_of_union in Hx as [Hx|Hx%elem_of_singleton]; [done|subst x; exact Hlocl].
      * intros x Hx Hn. exfalso. apply Hn. exact (dcw_N_sub Hr x Hx).
      * intros x Hx Hn. destruct (dcw_U_cases Hr x Hx) as [->|Hx']; [exact Hlocl|done].
      * intros x le H1 H2. by rewrite H2 in H1.
      * intros R s H1 H2. exfalso. destruct (proj1 (dcw_dom Hr R) (ex_intro _ s H1)) as [s' Hs'].
        by rewrite H2 in Hs'.
      * intros q l1 l2 H1 H2 Hne. destruct q as [R π].
        destruct (decide (DCFam (loc_pos l) (MkPos R π))) as [Hin|Hout].
        -- destruct (dcw_fam_obs Hr Ao R π _ Hin H1) as (π' & Heq & Hp & _).
           pose proof (dcw_obs_in Hr π' Hp) as Hob. unfold ObsAt in Hob, H1. rewrite <-Heq in Hob.
           pose proof (Observe_functional _ _ _ _ _ H1 Hob) as [= ->].
           assert (R = pos_region (loc_pos l)) as -> by (unfold pos_extend in Heq; by injection Heq).
           split; left; cbn [expr_names]; unfold loc_names, pos_names; simpl; set_solver.
        -- exfalso. apply Hne. unfold ObsAt in H1, H2. apply (dcw_obs_out Hr) in H1; [|done].
           by injection (Observe_functional _ _ _ _ _ H1 H2).
      * intros q l1 l2 H1 H2 Hne. exfalso. apply Hne. unfold ObsAt in H1, H2.
        by injection (Observe_functional _ _ _ _ _ H1 H2).
      * intros R s0 H1 H2. by rewrite H2 in H1.
Qed.

(** The package with its components existential, at the step's own data. *)
Corollary lem_preservation_dc_package DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω K l vs τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (EData K l vs) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (EData K l vs) Θ' S' M' r' →
  DataStepOf DD Θ S M (EData K l vs) r' S' (dc_sd l) ∧
  ReductPackage DD FD b Dstep (MkEJ Θ G Ω (EData K l vs) τ̂ Ωo) Ntgt Utgt S M Θ' S' M' r' Eout CHole (dc_sd l).
Proof.
  intros H Hst. destruct (lem_preservation_dc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (-> & -> & -> & i & CF & _ & _ & _ & _ & Hsd & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpkg).
  split; [done|]. by eexists _, _, _, _, _, _, _, _.
Qed.

(** The focused nodes: at the empty context, the roots. *)
Corollary dc_focus DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω K l vs τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (EData K l vs) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (EData K l vs) Θ' S' M' r' →
  DataStepOf DD Θ S M (EData K l vs) r' S' (dc_sd l) ∧
  ∃ N'' D'' jB'', TValid DD FD D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
    PendUp DD PR_Data Dstep N''.
Proof.
  intros H Hst. destruct (lem_preservation_dc_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (Hsd & Hpkg). split; [done|].
  destruct (package_hole_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (N'' & D'' & jB'' & Hv & _ & _ & Hc & He & HN & HP).
  by exists N'', D'', jB''.
Qed.

(** At a configuration whose focus is a D-DataConstructor redex: the
    package from the general theorem at [Q = ∅] ([cfg_dc_hyps]), against
    the witness's outputs, and the whole reduct expression adequate. *)
Corollary dc_package_cfg DD FD b Θ S M E K l vs τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (EData K l vs)) τr →
  BasicStep DD FD Θ S M E (EData K l vs) Θ' S' M' r' →
  Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ ExprAdq DD Θ (fill E r') ∧
  SinglyBoundAgainst (fill E r') FD (b_atom b) (b_reg b) ∧
  ∃ t G Ω lr Ω' Dstep Ω0 τ Ωc i CF,
    CfgWFAt DD FD b Θ S M (fill E (EData K l vs)) τr t G Ω lr Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    MRes DD Θ M l (CMk i CF) ∧ S' = snoc S (MkAddr (loc_pos l) i) K ∧
    DataStepOf DD Θ S M (EData K l vs) r' S' (dc_sd l) ∧
    StoreWF DD Θ (tc_S G ∪ {[l]}) (tc_C G) (ac_A Ωc) (ac_N Ωc) (ac_U Ωc) M S' ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω0 (EData K l vs) τ Ωc) (ac_N Ω') (ac_U Ω') S M Θ S' M r' E CHole
      (dc_sd l) (tc_S G ∪ {[l]}) (tc_C G) (ac_A Ωc) (ac_N Ωc) (ac_U Ωc) (ac_A Ωc) ∅ (dc_tree Θ G Ωc l τ).
Proof.
  intros Hcfg Hst. pose proof Hcfg as (_ & _ & t & G & Ω & lr & Ω' & Hw).
  destruct (cfg_dc_hyps DD FD b Θ S M E K l vs τr t G Ω lr Ω' Hw) as (Dstep & Ω0 & τ & Ωc & Hs & HΩ & H).
  destruct (lem_preservation_dc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (-> & -> & -> & i & CF & Hres & _ & HS' & _ & Hsd & _ & _ & _ & _ & Hswf' & _ & _ & _ & _ & Hpkg).
  pose proof Hw as (_ & _ & _ & _ & Hsbw & _ & (_ & _ & _ & Hadq) & _).
  pose proof (Adequate_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ Hadq) as Hwhole.
  split_and!; [done|done|done| | |].
  - apply (ExprAdq_fill_replace DD Θ E (EData K l vs)); [exact Hwhole|].
    exact (proj1 (ExprAdq_fill (DD := DD) (Θ := Θ) E (EData K l vs) Hwhole)).
  - (* the whole reduct expression's binder discipline: the redex and the reduct bind nothing *)
    apply (SinglyBound_replace E (EData K l vs) (EVal (VLoc l)) FD _ _ Hsbw); [done|done|constructor| |].
    + intros n Hn. by apply not_elem_of_nil in Hn.
    + intros n Hn _. left. cbn [expr_names val_names] in Hn |- *. set_solver.
  - exists t, G, Ω, lr, Ω', Dstep, Ω0, τ, Ωc, i, CF. split_and!; try done.
    apply (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
