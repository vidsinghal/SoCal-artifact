(** * D-App: adequacy for the exact reduct

    def:region-environment-adequacy's subject half for the exact reduct
    [r' = vsub θ (σ(Freshen_sup(body)))], and the whole invariant frame at
    the replacement state.

    - [typed_adequate_names]: the converse of [ExprAdq_declared_lr]. A
      valid, clause-complete derivation whose nodes are coherent, at a
      [Θ] declaring every region its subject names (where [Θ] defines it)
      and every [letregion] annotation, has an adequate subject. It is
      [typed_adequate] with [AllDecl Θ] weakened to the subject's own
      regions: a configuration's [Θ] is declared only at the regions the
      frame names. [letregion] is read at its extended [Θ[R ↦ τ]], the
      binder declared by its annotation.
    - the reduct's adequacy [ExprAdq Θ r'] (proved inline in
      [dapp_reduct_facts] from these lemmas), from the transported
      derivation [t₅] of [dapp_transport_cfgwf] of the exact [r']
      (lem:annotations-coherent at its root context). Its regions are
      Freshen's picks (outside [dom Θ]) or the call's (adequate in the
      redex), by [reduct_scope_core]; its [letregion] annotations are the
      body's (Freshen renames binders only, σ and [vsub] move no
      annotation), declared by the frame's declaration-body adequacy.
      Adequacy is not inferred from result-location coherence: it is read
      at every node.
    - [adequate_replace]: the frame [judg_frame G Ω'' None (Some e'')]
      from [judg_frame G Ω None (Some e)], when the new components' regions
      are the old ones' and [e''] is adequate. *)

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
  Results.DAppTransport Results.FreshenInv Results.ScopeTransport Results.ReductScope Results.ReductSingly Results.StepReady.

Section adequate_names.
  Context {DD : Decls} {FD : list FunDecl} (Hwf : WfDecl DD).

  (** [Θ(R)] is declared at every region of [ns] that [Θ] defines. *)
  Definition DeclN (Θ : Theta) (ns : list Name) : Prop := ∀ R τ, NRegion R ∈ ns → Θ !! R = Some τ → Declared DD τ.

  Definition AdqHypN (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ Θ _ _ e _ _) => DeclN Θ (expr_names e) ∧ Forall (Declared DD) (lr_binders e).*2
    | JPat (MkPJ Θ s _ _ p _ _) => DeclN Θ (pat_names p) ∧ Forall (Declared DD) (pat_lr_binders p).*2 ∧ LtyCoherent DD Θ s
    | _ => False
    end.

  Lemma DeclN_sub Θ ns ns' : (∀ n, n ∈ ns → n ∈ ns') → DeclN Θ ns' → DeclN Θ ns.
  Proof. intros Hs H R τ HR. by apply H, Hs. Qed.

  Lemma loc_region_name l : NRegion (pos_region (loc_pos l)) ∈ loc_names l.
  Proof. unfold loc_names, pos_names. by right; left. Qed.

  Lemma LocAdq_of_TyAtN Θ ns l τ : DeclN Θ ns → NRegion (pos_region (loc_pos l)) ∈ ns → TyAt DD Θ (loc_pos l) τ → LocAdq DD Θ l.
  Proof. intros Hd Hn (τR & H & _). exists τR. split; [done|by eapply Hd]. Qed.

  Lemma LocAdq_of_ObsN Θ ns A l o : DeclN Θ ns → NRegion (pos_region (loc_pos l)) ∈ ns → ObsAt DD Θ A (loc_pos l) o → LocAdq DD Θ l.
  Proof. intros Hd Hn (τR & H & _). exists τR. split; [done|by eapply Hd]. Qed.

  Lemma LtyAdq_of_cohN Θ ns t : DeclN Θ ns → NRegion (pos_region (loc_pos (lty_loc t))) ∈ ns → LtyCoherent DD Θ t → LtyAdq DD Θ t.
  Proof. intros Hd Hn Hc. split; [|done]. destruct Hc as (τR & H & _). exists τR. split; [done|by eapply Hd]. Qed.

  Lemma ValAdq_of_kidN k Θ G Ω v s Ω' ns :
    DeclN Θ ns → (∀ n, n ∈ val_names v → n ∈ ns) → TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal v) s Ω') → ValAdq DD Θ v.
  Proof.
    intros Hd Hns Hv Hc. destruct (value_premise _ _ _ _ _ _ _ Hv Hc) as (HT & _ & Hm). destruct v as [x|l]; [done|].
    simpl. subst l. eapply LocAdq_of_TyAtN; [done| |exact HT]. apply Hns. simpl. by apply (loc_region_name (lty_loc s)).
  Qed.

  Theorem typed_adequate_names t :
    TValid DD FD t → ClauseComplete t → AllNodes (NodeCoherent DD) t → AdqHypN (tconcl t) → AdqConcl DD (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Han Hh.
    pose proof Hcc as Hcc0. apply ClauseComplete_node in Hcc as [_ Hcck].
    pose proof Han as Han0. apply AllNodes_node in Han as [Hroot Hank].
    assert (IHk : ∀ k, k ∈ ks → TValid DD FD k → AdqHypN (tconcl k) → AdqConcl DD (tconcl k)).
    { intros k Hk Hvk. rewrite Forall_forall in IH, Hcck, Hank. by apply IH; [| |apply Hcck|apply Hank]. }
    assert (CCk : ∀ k, k ∈ ks → ClauseComplete k) by (by apply Forall_forall).
    pose proof (TValid_shape _ _ Hv) as Hs.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - apply adequacy_Var in Hv as [Hr _]. destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] τ̂ Ω']; done.
    - apply adequacy_ConcLoc in Hv as [Hr _]. destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] τ̂ Ω']; try done.
      destruct Hr as (<- & _ & HT & _). destruct Hh as [Hd _]. eapply LocAdq_of_TyAtN; [done| |exact HT].
      apply loc_region_name.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & f & locs & args & τ̂ & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hk). destruct Hh as [Hd _].
      destruct Hr as (_ & _ & Hla & Hll & _ & _ & Hlast & HT & _). simpl.
      assert (Hloc : ∀ l, l ∈ locs → NRegion (pos_region (loc_pos l)) ∈ expr_names (EApp f locs args)).
      { intros l Hl. cbn [expr_names]. right. apply elem_of_app. left. apply elem_of_list_join. exists (loc_names l).
        split; [apply loc_region_name|by apply elem_of_list_fmap_1]. }
      split.
      + apply Forall_lookup. intros i l Hl. destruct (decide (i < length args)) as [Hi|Hi].
        * destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [done|].
          destruct (lookup_lt_is_Some_2 ks i) as [k Hki]; [lia|].
          destruct (Hk i v k Hvi Hki) as (Hvk & a & l' & _ & Hl' & Hp). rewrite Hl in Hl'. injection Hl' as <-.
          apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _).
          destruct (value_premise _ _ _ _ _ _ _ Hvk Hc) as (HT' & _). eapply LocAdq_of_TyAtN; [done| |exact HT'].
          apply Hloc. by eapply elem_of_list_lookup_2.
        * assert (i = length args) as -> by (apply lookup_lt_Some in Hl; lia). rewrite Hlast in Hl.
          injection Hl as <-. eapply LocAdq_of_TyAtN; [done| |exact HT]. apply Hloc. exact (elem_of_list_lookup_2 _ _ _ Hlast).
      + apply Forall_lookup. intros i v Hvi.
        destruct (lookup_lt_is_Some_2 ks i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hvi Hki) as (Hvk & a & l' & _ & _ & Hp).
        apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _). eapply ValAdq_of_kidN; [exact Hd| |exact Hvk|exact Hc].
        intros n Hn. cbn [expr_names]. right. apply elem_of_app. right. by eapply elem_of_mjoin_args.
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & τ̂ & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hk). destruct Hh as [Hd _].
      destruct Hr as (_ & _ & HT & _). simpl. split.
      { eapply LocAdq_of_TyAtN; [done| |exact HT]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_name. }
      apply Forall_lookup. intros i v Hvi.
      destruct (lookup_lt_is_Some_2 ks i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
      assert (Hns : ∀ n, n ∈ val_names v → n ∈ expr_names (EData K l args)).
      { intros n Hn. cbn [expr_names]. apply elem_of_app. right. by eapply elem_of_mjoin_args. }
      destruct (Hk i v k Hvi Hki) as (Hvk & H1 & H2).
      destruct (decide (i < num_factored τs (lty_ty τ̂))) as [Hm|Hm].
      + destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _).
        by eapply ValAdq_of_kidN.
      + destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _).
        by eapply ValAdq_of_kidN.
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & τ̂ & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). destruct Hh as [Hd Hl]. simpl in Hl.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & _).
      pose proof (lem_located_coherent _ Hv0 (CCk k0 ltac:(set_solver))) as Ht1. rewrite Hc0 in Ht1.
      rewrite fmap_app in Hl. apply Forall_app in Hl as [Hl1 Hl2].
      pose proof (IHk k0 ltac:(set_solver) Hv0) as IH0. rewrite Hc0 in IH0.
      pose proof (IHk k1 ltac:(set_solver) Hv1) as IH1. rewrite Hc1 in IH1. simpl.
      split_and!.
      + eapply LtyAdq_of_cohN; [done| |by apply LtyCoherent_TyAt]. cbn [expr_names]. right. apply elem_of_app. left.
        apply loc_region_name.
      + apply IH0. split; [|done]. (eapply DeclN_sub; [|exact Hd]; intros ? ?; cbn [expr_names pat_names]; set_solver).
      + apply IH1. split; [|done]. (eapply DeclN_sub; [|exact Hd]; intros ? ?; cbn [expr_names pat_names]; set_solver).
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & τ̂ & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & H0). destruct Hh as (Hd & Hl & Hsc).
      destruct Hr as (Hc & _ & _ & _ & _ & Hpos).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl. split.
      + apply Forall_lookup. intros i [x [τi [L ρ]]] Hi. eapply LtyAdq_of_cohN; [done| |].
        * apply (elem_of_pat_names_binder K bs e (x, MkLTy τi (MkLoc L ρ))); [by eapply elem_of_list_lookup_2|].
          apply loc_region_name.
        * eapply (binder_coherent _ s K _ i τi); [done|done|exact Hc| |].
          -- by rewrite list_lookup_fmap, Hi.
          -- apply (Hpos i (x, MkLTy τi (MkLoc L ρ)) Hi).
      + apply IH0. split; [|done]. (eapply DeclN_sub; [|exact Hd]; intros ? ?; cbn [expr_names pat_names]; set_solver).
    - destruct Hs as (s & Θ & G & Ω & v & pats & τ̂ & Ω' & ->).
      apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & Hv0 & H0) & Hkp). destruct Hh as [Hd Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      assert (Hk0in : k0 ∈ ks) by (by eapply elem_of_list_lookup_2).
      pose proof (lem_located_coherent _ Hv0 (CCk k0 Hk0in)) as Hs. rewrite Hc0 in Hs. simpl in Hs.
      apply LtyCoherent_TyAt in Hs.
      assert (Hcl : ∀ i p, pats !! i = Some p → PatAdq DD Θ p).
      { intros i p Hp. destruct (lookup_lt_is_Some_2 ks (Datatypes.S i)) as [k Hk]; [apply lookup_lt_Some in Hp; lia|].
        destruct (Hkp i p k Hp Hk) as [Hvk Hpp]. apply PatPrem_inv in Hpp as (G1 & A1 & N1 & U1 & O1 & Hc1 & _).
        pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) Hvk) as IH1. rewrite Hc1 in IH1. apply IH1.
        split_and!; [| |done].
        - apply (DeclN_sub _ _ _ (λ n H, elem_of_case_names v pats i p n Hp H) Hd).
        - eapply Forall_snd_sub; [exact Hl|]. intros y Hy. by eapply elem_of_case_lr. }
      simpl. split.
      + eapply ValAdq_of_kidN; [exact Hd| |exact Hv0|exact Hc0]. intros n Hn. cbn [expr_names]. apply elem_of_app. by left.
      + clear -Hcl. induction pats as [|p pats IHp]; [done|].
        split; [by apply (Hcl 0)|]. apply IHp. intros i q Hq. by apply (Hcl (Datatypes.S i)).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & τ̂ & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (Hpl & _ & HR & _). destruct Hh as [Hd Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl.
      assert (HdR : Declared DD τ) by (apply (Hd R τ); [cbn [expr_names locexpr_names]; set_solver|done]).
      refine (conj _ (conj (conj HR HdR) _)).
      + exists τ. rewrite Hpl. by split.
      + apply IH0. split; [|done]. (eapply DeclN_sub; [|exact Hd]; intros ? ?; cbn [expr_names pat_names]; set_solver).
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & τ̂ & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (Hpl & HO & _). destruct Hh as [Hd Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl. split_and!.
      + eapply LocAdq_of_ObsN; [exact Hd| |exact HO]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_name.
      + eapply LocAdq_of_ObsN; [exact Hd| |]. { cbn [expr_names locexpr_names]. apply elem_of_app. right.
          apply elem_of_app. left. apply loc_region_name. } rewrite Hpl. exact HO.
      + apply IH0. split; [|done]. (eapply DeclN_sub; [|exact Hd]; intros ? ?; cbn [expr_names pat_names]; set_solver).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & τ̂ & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (Hpl & Hp0 & HO & _ & HΣ & _ & Htf & _).
      destruct Hh as [Hd Hl]. unfold NodeCoherent in Hroot. simpl in Hroot.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl. split_and!.
      + eapply LocAdq_of_ObsN; [exact Hd| |exact HO]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_name.
      + eapply LocAdq_of_ObsN; [exact Hd| |]. { cbn [expr_names locexpr_names]. apply elem_of_app. right.
          apply elem_of_app. left. apply elem_of_app. left. apply loc_region_name. } rewrite Hpl. exact HO.
      + eapply LtyAdq_of_cohN; [exact Hd| |by eapply field_annotation_coherent]. cbn [expr_names locexpr_names].
        apply elem_of_app. right. apply elem_of_app. left. apply elem_of_app. right. apply loc_region_name.
      + apply IH0. split; [|done]. (eapply DeclN_sub; [|exact Hd]; intros ? ?; cbn [expr_names pat_names]; set_solver).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & τ̂ & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (Hpl & HO & _ & HT & _).
      destruct Hh as [Hd Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl. split_and!.
      + eapply LocAdq_of_ObsN; [exact Hd| |exact HO]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_name.
      + eapply LtyAdq_of_cohN; [exact Hd| |]. { cbn [expr_names locexpr_names]. apply elem_of_app. right.
          apply elem_of_app. left. apply loc_region_name. } apply LtyCoherent_TyAt. by rewrite Hpl.
      + apply IH0. split; [|done]. (eapply DeclN_sub; [|exact Hd]; intros ? ?; cbn [expr_names pat_names]; set_solver).
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & τ̂ & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (HR & _).
      destruct Hh as [Hd Hl]. simpl in Hl. apply Forall_cons in Hl as [Hτa Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl.
      split_and!; [done|done|]. apply IH0. split; [|done].
      intros R' τ' HR' HL. apply lookup_insert_Some in HL as [[<- <-]|[Hne HL]]; [done|].
      apply (Hd R' τ'); [cbn [expr_names]; by right|done].
    - by destruct Hs as (Nb & Θ & fd & ->).
    - by destruct Hs as (R & L & Θ & P & τ̂ & Ω' & ->).
  Qed.
End adequate_names.

(** ** The [letregion] annotations of the reduct are the body's *)

Lemma lr_vsub : (∀ e θ, lr_binders (vsub θ e) = lr_binders e) ∧ (∀ p θ, pat_lr_binders (vsub_pat θ p) = pat_lr_binders p).
Proof.
  apply (Expr_mutind (λ e, ∀ θ, lr_binders (vsub θ e) = lr_binders e) (λ p, ∀ θ, pat_lr_binders (vsub_pat θ p) = pat_lr_binders p));
    cbn [vsub vsub_pat lr_binders pat_lr_binders].
  - done.
  - done.
  - done.
  - intros x t e1 e2 IH1 IH2 θ. by rewrite IH1, IH2.
  - intros l le e IH θ. by rewrite IH.
  - intros R τ e IH θ. by rewrite IH.
  - intros v pats IH θ. f_equal. induction IH as [|p ps Hp _ IHps]; [done|]. simpl. by rewrite Hp, IHps.
  - intros K bs e IH θ. by rewrite IH.
Qed.

Lemma lr_lm f : (∀ e, lr_binders (lm_expr f e) = lr_binders e) ∧ (∀ p, pat_lr_binders (lm_pat f p) = pat_lr_binders p).
Proof.
  apply (Expr_mutind (λ e, lr_binders (lm_expr f e) = lr_binders e) (λ p, pat_lr_binders (lm_pat f p) = pat_lr_binders p));
    cbn [lm_expr lm_pat lr_binders pat_lr_binders].
  - done.
  - done.
  - done.
  - intros x t e1 e2 IH1 IH2. by rewrite IH1, IH2.
  - intros l le e IH. by rewrite IH.
  - intros R τ e IH. by rewrite IH.
  - intros v pats IH. f_equal. induction IH as [|p ps Hp _ IHps]; [done|]. simpl. by rewrite Hp, IHps.
  - intros K bs e IH. by rewrite IH.
Qed.

Lemma lr_fr :
  (∀ e Γ sup e' sup', fr Γ e sup = Some (e', sup') → (lr_binders e').*2 = (lr_binders e).*2) ∧
  (∀ p Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → (pat_lr_binders p').*2 = (pat_lr_binders p).*2).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ sup e' sup', fr Γ e sup = Some (e', sup') → (lr_binders e').*2 = (lr_binders e).*2)
    (λ p, ∀ Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → (pat_lr_binders p').*2 = (pat_lr_binders p).*2)).
  - intros v Γ sup e' sup' [= <- <-]. done.
  - intros f locs args Γ sup e' sup' [= <- <-]. done.
  - intros K l args Γ sup e' sup' [= <- <-]. done.
  - intros x t e1 e2 IH1 IH2 Γ sup e' sup' H. simpl in H.
    destruct (take (NVar x) sup) as [[nx sup1]|]; [|done]. simpl in H.
    destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E2; [|done]. simpl in H.
    destruct (fr ((NVar x, nx) :: Γ) e2 sup2) as [[e2' sup3]|] eqn:E3; [|done]. simpl in H. injection H as <- <-.
    cbn [lr_binders]. rewrite !fmap_app. by rewrite (IH1 _ _ _ _ E2), (IH2 _ _ _ _ E3).
  - intros l le e IH Γ sup e' sup' H. simpl in H.
    destruct (take (NAtom (loc_atom l)) sup) as [[na sup1]|]; [|done]. simpl in H.
    destruct (fr ((NAtom (loc_atom l), na) :: Γ) e sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H.
    injection H as <- <-. cbn [lr_binders]. by apply (IH _ _ _ _ E2).
  - intros R τ e IH Γ sup e' sup' H. simpl in H.
    destruct (take (NRegion R) sup) as [[nr sup1]|]; [|done]. simpl in H.
    destruct (fr ((NRegion R, nr) :: Γ) e sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H.
    injection H as <- <-. cbn [lr_binders]. rewrite !fmap_cons. simpl. by rewrite (IH _ _ _ _ E2).
  - intros v pats IH Γ sup e' sup' H. simpl in H.
    match type of H with context [?g pats sup] => destruct (g pats sup) as [[pats' sup'']|] eqn:Ego end; [|done].
    simpl in H. injection H as <- <-. cbn [lr_binders].
    revert sup pats' sup'' Ego. induction IH as [|p ps Hp _ IHps]; intros sup pats' sup'' Ego.
    + by injection Ego as <- <-.
    + simpl in Ego. destruct (fr_pat Γ p sup) as [[p' s1]|] eqn:Ep; [|done]. simpl in Ego.
      match type of Ego with context [?g ps s1] => destruct (g ps s1) as [[ps'' s2]|] eqn:Eps end; [|done].
      simpl in Ego. injection Ego as <- <-. simpl. rewrite !fmap_app. by rewrite (Hp _ _ _ _ Ep), (IHps _ _ _ Eps).
  - intros K bs e IH Γ sup p' sup' H. simpl in H.
    destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|]; [|done]. simpl in H.
    destruct (fr (P ++ Γ) e sup1) as [[e0' sup2]|] eqn:Ee; [|done]. simpl in H. injection H as <- <-.
    cbn [pat_lr_binders]. by apply (IH _ _ _ _ Ee).
Qed.

Corollary lr_reduct ts locs sup e e1 θ : freshen sup e = Some e1 →
  (lr_binders (vsub θ (dapp_stage2 ts locs e1))).*2 = (lr_binders e).*2.
Proof.
  intros Hfr. rewrite (proj1 lr_vsub). unfold dapp_stage2. rewrite (proj1 (lm_expr_ls _)), (proj1 (lr_lm _)).
  unfold freshen in Hfr. destruct (fr [] e sup) as [[e0 [|? ?]]|] eqn:E; try done. injection Hfr as <-.
  exact (proj1 lr_fr _ _ _ _ _ E).
Qed.

(** ** The replacement allocation environment's occurrences *)

Lemma call_aenv_occ DD Θ A lout A1 a : call_aenv (DD := DD) Θ A lout = Some A1 → AEnvOcc A1 a →
  AEnvOcc A a ∨ a = NAtom (loc_atom lout).
Proof.
  unfold call_aenv. intros (τR & f & _ & _ & Hf & ->)%a_desc_Some Ha.
  apply AEnvOcc_insert in Ha as [->|[(q & L & Hq & ->)|Ha]].
  - left. exists (pos_region (loc_pos lout)), (Started f). by split; [|left].
  - unfold fam_desc in Hq. destruct (decide _); [injection Hq as <-; by right|].
    left. exists (pos_region (loc_pos lout)), (Started f). split; [done|]. right. by exists q, L.
  - left. by apply AEnvOcc_delete_sub in Ha.
Qed.

(** ** The configuration's root context is coherent *)

Lemma cfg_coherent_ctx DD FD b Θ S M e τ t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → CoherentCtx DD Θ G.
Proof.
  intros (_ & _ & _ & _ & _ & _ & (_ & _ & Hswf & Hadq) & _).
  destruct Hswf as (Hcomp & _). destruct Hadq as (_ & _ & _ & _ & Hst & _ & _ & Hlty & _). simpl in Hst, Hlty.
  split_and!.
  - intros x t' Hx. apply Hlty. left. by exists x.
  - intros l' Hl. destruct (Hcomp l' Hl) as (c & _ & τ' & c' & (τR & HR & HT) & _). exists τR. split; [done|].
    by eapply TypeAt_PathOf.
  - intros l' R τ' Hl. apply Hst. unfold cenv_starts. apply elem_of_list_bind. exists (l', LStart R τ'). split; [by left|].
    by apply elem_of_map_to_list.
  - intros l' le t' Hl Ht. apply Hlty. right. left. by exists l', le.
Qed.

(** ** The frame at replaced components *)

Lemma adequate_replace DD Θ G Ω Ω'' e e'' S M FD b :
  Adequate DD Θ (judg_frame G Ω None (Some e) S M FD b) →
  (∀ R, StaticOcc G Ω'' (NRegion R) → StaticOcc G Ω (NRegion R)) → ExprAdq DD Θ e'' →
  Adequate DD Θ (judg_frame G Ω'' None (Some e'') S M FD b).
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10) Hocc He. simpl in *.
  assert (Hsub : ∀ R, (StaticOcc G Ω'' (NRegion R) ∨ (∃ t, None = Some t ∧ NRegion R ∈ lty_names t) ∨
              NRegion R ∈ store_names S ∨ NRegion R ∈ menv_names M ∨
              ∃ fd, fd ∈ FD ∧ NRegion R ∈ scheme_names (fd_scheme fd)) →
            StaticOcc G Ω (NRegion R) ∨ (∃ t, None = Some t ∧ NRegion R ∈ lty_names t) ∨
              NRegion R ∈ store_names S ∨ NRegion R ∈ menv_names M ∨
              ∃ fd, fd ∈ FD ∧ NRegion R ∈ scheme_names (fd_scheme fd)).
  { intros R [HR|HR]; [left; by apply Hocc|by right]. }
  split_and!; try done.
  - intros R HR. by apply H1, Hsub.
  - by constructor.
  - intros R HR. by apply H9, Hsub.
Qed.

(** [E[e]]'s adequacy, at an adequate replacement of its hole. *)
Lemma ExprAdq_fill_replace DD Θ E e0 e1 : ExprAdq DD Θ (fill E e0) → ExprAdq DD Θ e1 → ExprAdq DD Θ (fill E e1).
Proof. induction E as [|x t E IH e2]; simpl; [done|]. intros (H1 & H2 & H3) He. split_and!; [done|by apply IH|done]. Qed.
