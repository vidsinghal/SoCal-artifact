(** * Adequacy, discharge and environment-name containment: results

    - Environment-name containment (def:grounded):
      - [Grounded_proper]: invariant under pointwise equality of the
        allocation environment (and so of judgments and trees, which
        compare it pointwise);
      - [grounded_FreshCtx], [grounded_transition_fresh]: a name outside the
        right-hand footprint (in particular, one fresh for a transition) is
        fresh for the six static components;
      - [grounded_atoms_finite]: under containment, the atoms occurring in
        the allocation environment lie in a finite list. This is a
        consequence of containment, not a claim about allocation families
        in general.
    - [typed_adequate] (with [typed_adequate_exp], [typed_adequate_pat]):
      a clause-complete derivation whose nodes read coherent triples, at
      an environment whose entries and whose subject's [letregion]
      annotations are declared, has an adequate subject (the term half of
      def:region-environment-adequacy). It is derived from the derivation,
      not assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Subst Prepare
  Admission Coherent Results.Coherent.

(** ** Environment-name containment *)

Section grounded.
  Lemma Grounded_proper G A1 A2 N U M e FD :
    AEnvEq A1 A2 → Grounded G (MkAlCtx A1 N U) M e FD ↔ Grounded G (MkAlCtx A2 N U) M e FD.
  Proof.
    intros Heq. unfold Grounded, StaticOcc. simpl. split; intros H a Hs Ho; apply H; [done| |done|].
    - destruct Ho as [?|[?|[?|[Ho|?]]]]; [by left|by right;left|by right;right;left| |by right;right;right;right].
      do 3 right. left. by apply (AEnvOcc_proper _ _ _ Heq).
    - destruct Ho as [?|[?|[?|[Ho|?]]]]; [by left|by right;left|by right;right;left| |by right;right;right;right].
      do 3 right. left. by apply (AEnvOcc_proper _ _ _ Heq).
  Qed.

  (** A name (atom or region) outside the right-hand footprint is fresh for
      the six static components. *)
  Theorem grounded_FreshCtx G Ω M e FD a :
    Grounded G Ω M e FD → sort_of a ≠ 2 → a ∉ menv_names M ++ expr_names e ++ fundecls_names FD →
    FreshCtx a G Ω.
  Proof.
    intros Hg Hs Hn. unfold FreshCtx, Fresh, AFresh.
    split_and!; intros Ho; apply Hn, Hg; [done|by left|done|by right;left|done|by right;right;left
      |done|by do 3 right; left|done|by do 4 right; left|done|by do 5 right].
  Qed.

  (** In particular, a name fresh for a transition at [E[r]] is fresh for
      components grounded at [M] and [E[r]]. *)
  Corollary grounded_transition_fresh Θ S M E r FD G Ω a :
    Grounded G Ω M (fill E r) FD → FreshForTransition Θ S M E r FD a → sort_of a ≠ 2 → FreshCtx a G Ω.
  Proof.
    intros Hg [Hf _] Hs. apply (grounded_FreshCtx _ _ _ _ _ _ Hg Hs). intros Hin. apply Hf.
    unfold transition_names. set_solver.
  Qed.

  (** Under containment, every atom occurring in the allocation environment
      is in one finite list, whatever the families' supports. *)
  Theorem grounded_atoms_finite G Ω M e FD :
    Grounded G Ω M e FD →
    ∀ L, AEnvOcc (ac_A Ω) (NAtom L) → L ∈ atoms_of (menv_names M ++ expr_names e ++ fundecls_names FD).
  Proof. intros Hg L Ho. apply elem_of_atoms_of, Hg; [done|]. by do 3 right; left. Qed.
End grounded.

(** ** Adequate subjects, from a derivation *)

Definition AllDecl (DD : Decls) (Θ : Theta) : Prop := ∀ R τ, Θ !! R = Some τ → Declared DD τ.

Definition AdqHyp (DD : Decls) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ Θ _ _ e _ _) => AllDecl DD Θ ∧ Forall (Declared DD) (lr_binders e).*2
  | JPat (MkPJ Θ s _ _ p _ _) => AllDecl DD Θ ∧ Forall (Declared DD) (pat_lr_binders p).*2 ∧ LtyCoherent DD Θ s
  | _ => False
  end.

Definition AdqConcl (DD : Decls) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ Θ _ _ e _ _) => ExprAdq DD Θ e
  | JPat (MkPJ Θ _ _ _ p _ _) => PatAdq DD Θ p
  | _ => True
  end.

Section adequate.
  Context {DD : Decls} {FD : list FunDecl} (Hwf : WfDecl DD).

  Lemma LocAdq_of_TyAt Θ l τ : AllDecl DD Θ → TyAt DD Θ (loc_pos l) τ → LocAdq DD Θ l.
  Proof. intros Hd (τR & H & _). exists τR. split; [done|by eapply Hd]. Qed.

  Lemma LocAdq_of_Obs Θ A l o : AllDecl DD Θ → ObsAt DD Θ A (loc_pos l) o → LocAdq DD Θ l.
  Proof. intros Hd (τR & H & _). exists τR. split; [done|by eapply Hd]. Qed.

  Lemma LtyAdq_of_coh Θ t : AllDecl DD Θ → LtyCoherent DD Θ t → LtyAdq DD Θ t.
  Proof. intros Hd Hc. split; [|done]. destruct Hc as (τR & H & _). exists τR. split; [done|by eapply Hd]. Qed.

  Lemma ValAdq_of_kid k Θ G Ω v s Ω' :
    AllDecl DD Θ → TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal v) s Ω') → ValAdq DD Θ v.
  Proof.
    intros Hd Hv Hc. destruct (value_premise _ _ _ _ _ _ _ Hv Hc) as (HT & _ & Hm). destruct v as [x|l]; [done|].
    simpl. subst l. by eapply LocAdq_of_TyAt.
  Qed.

  (** Advance-Field's annotation is coherent: its path from [Σ]'s
      coherence, its type from [TypeOfField]. *)
  Lemma field_annotation_coherent Θ Γ Σ C t0 ρ K jj :
    CoherentCtx DD Θ (MkTyCtx Γ Σ C) → loc_pos (lty_loc t0) = pos_extend ρ [MkKey K jj] →
    lty_loc t0 ∈ Σ → TypeOfField DD K jj (lty_ty t0) → LtyCoherent DD Θ t0.
  Proof.
    intros (_ & H2 & _ & _) Hp0 HΣ Htf. destruct (H2 _ HΣ) as (τR & HΘ & Hpo).
    rewrite Hp0 in HΘ, Hpo. simpl in HΘ, Hpo.
    destruct (PathOf_TypeAt _ _ Hpo) as [τ' Ht'].
    destruct (TypeAt_app_inv _ _ _ _ Ht') as (τπ & _ & Hκ).
    apply TypeAt_cons_inv in Hκ as (_ & τj & Htj & Hnil). apply TypeAt_nil_inv in Hnil. subst τ'. simpl in Htj.
    assert (τj = lty_ty t0) as Hj by exact (TypeOfField_functional _ _ _ _ Htj Htf). subst τj.
    unfold LtyCoherent. rewrite Hp0. simpl. exists τR. split_and!; done.
  Qed.

  Lemma AllDecl_insert Θ R τ : AllDecl DD Θ → Declared DD τ → AllDecl DD (<[R := τ]> Θ).
  Proof. intros H Hτ R' τ' HL. apply lookup_insert_Some in HL as [[_ <-]|[_ HL]]; [done|by eapply H]. Qed.

  Theorem typed_adequate t :
    TValid DD FD t → ClauseComplete t → AllNodes (NodeCoherent DD) t → AdqHyp DD (tconcl t) → AdqConcl DD (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Han Hh.
    pose proof Hcc as Hcc0. apply ClauseComplete_node in Hcc as [_ Hcck].
    pose proof Han as Han0. apply AllNodes_node in Han as [Hroot Hank].
    assert (IHk : ∀ k, k ∈ ks → TValid DD FD k → AdqHyp DD (tconcl k) → AdqConcl DD (tconcl k)).
    { intros k Hk Hvk. rewrite Forall_forall in IH, Hcck, Hank. by apply IH; [| |apply Hcck|apply Hank]. }
    assert (CCk : ∀ k, k ∈ ks → ClauseComplete k) by (by apply Forall_forall).
    pose proof (TValid_shape _ _ Hv) as Hs.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - apply adequacy_Var in Hv as [Hr _]. destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] τ̂ Ω']; done.
    - apply adequacy_ConcLoc in Hv as [Hr _]. destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] τ̂ Ω']; try done.
      destruct Hr as (<- & _ & HT & _). destruct Hh as [Hd _]. by eapply LocAdq_of_TyAt.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & f & locs & args & τ̂ & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hk). destruct Hh as [Hd _].
      destruct Hr as (_ & _ & Hla & Hll & _ & _ & Hlast & HT & _). simpl. split.
      + apply Forall_lookup. intros i l Hl. destruct (decide (i < length args)) as [Hi|Hi].
        * destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [done|].
          destruct (lookup_lt_is_Some_2 ks i) as [k Hki]; [lia|].
          destruct (Hk i v k Hvi Hki) as (Hvk & a & l' & _ & Hl' & Hp). rewrite Hl in Hl'. injection Hl' as <-.
          apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _).
          destruct (value_premise _ _ _ _ _ _ _ Hvk Hc) as (HT' & _). by eapply LocAdq_of_TyAt.
        * assert (i = length args) as -> by (apply lookup_lt_Some in Hl; lia). rewrite Hlast in Hl.
          injection Hl as <-. by eapply LocAdq_of_TyAt.
      + apply Forall_lookup. intros i v Hvi.
        destruct (lookup_lt_is_Some_2 ks i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hvi Hki) as (Hvk & a & l' & _ & _ & Hp).
        apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _). by eapply ValAdq_of_kid.
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & τ̂ & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hk). destruct Hh as [Hd _].
      destruct Hr as (_ & _ & HT & _). simpl. split; [by eapply LocAdq_of_TyAt|].
      apply Forall_lookup. intros i v Hvi.
      destruct (lookup_lt_is_Some_2 ks i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
      destruct (Hk i v k Hvi Hki) as (Hvk & H1 & H2).
      destruct (decide (i < num_factored τs (lty_ty τ̂))) as [Hm|Hm].
      + destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _).
        by eapply ValAdq_of_kid.
      + destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _).
        by eapply ValAdq_of_kid.
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & τ̂ & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). destruct Hh as [Hd Hl]. simpl in Hl.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & _).
      pose proof (lem_located_coherent _ Hv0 (CCk k0 ltac:(set_solver))) as Ht1. rewrite Hc0 in Ht1.
      rewrite fmap_app in Hl. apply Forall_app in Hl as [Hl1 Hl2].
      pose proof (IHk k0 ltac:(set_solver) Hv0) as IH0. rewrite Hc0 in IH0.
      pose proof (IHk k1 ltac:(set_solver) Hv1) as IH1. rewrite Hc1 in IH1. simpl.
      split_and!; [by apply LtyAdq_of_coh, LtyCoherent_TyAt|by apply IH0|by apply IH1].
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & τ̂ & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & H0). destruct Hh as (Hd & Hl & Hsc).
      destruct Hr as (Hc & _ & _ & _ & _ & Hpos).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl. split; [|by apply IH0].
      apply Forall_lookup. intros i [x [τi [L ρ]]] Hi. apply LtyAdq_of_coh; [done|].
      eapply (binder_coherent _ s K _ i τi); [done|done|exact Hc| |].
      + by rewrite list_lookup_fmap, Hi.
      + apply (Hpos i (x, MkLTy τi (MkLoc L ρ)) Hi).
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
        split_and!; [done| |done]. eapply Forall_snd_sub; [exact Hl|]. intros y Hy. by eapply elem_of_case_lr. }
      simpl. split; [by eapply ValAdq_of_kid|]. clear -Hcl. induction pats as [|p pats IHp]; [done|].
      split; [by apply (Hcl 0)|]. apply IHp. intros i q Hq. by apply (Hcl (Datatypes.S i)).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & τ̂ & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (Hpl & _ & HR & _). destruct Hh as [Hd Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl.
      refine (conj _ (conj (conj HR (Hd R τ HR)) _)).
      + exists τ. rewrite Hpl. split; [done|exact (Hd R τ HR)].
      + by apply IH0.
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & τ̂ & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (Hpl & HO & _). destruct Hh as [Hd Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl. split_and!.
      + by eapply LocAdq_of_Obs.
      + eapply LocAdq_of_Obs; [done|]. rewrite Hpl. exact HO.
      + by apply IH0.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & τ̂ & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (Hpl & Hp0 & HO & _ & HΣ & _ & Htf & _).
      destruct Hh as [Hd Hl]. unfold NodeCoherent in Hroot. simpl in Hroot.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl. split_and!.
      + by eapply LocAdq_of_Obs.
      + eapply LocAdq_of_Obs; [done|]. rewrite Hpl. exact HO.
      + apply LtyAdq_of_coh; [done|]. by eapply field_annotation_coherent.
      + by apply IH0.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & τ̂ & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (Hpl & HO & _ & HT & _).
      destruct Hh as [Hd Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl. split_and!.
      + by eapply LocAdq_of_Obs.
      + apply LtyAdq_of_coh; [done|]. apply LtyCoherent_TyAt. by rewrite Hpl.
      + by apply IH0.
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & τ̂ & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (HR & _).
      destruct Hh as [Hd Hl]. simpl in Hl. apply Forall_cons in Hl as [Hτa Hl].
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl.
      split_and!; [done|done|]. apply IH0. split; [by apply AllDecl_insert|done].
    - by destruct Hs as (Nb & Θ & fd & ->).
    - by destruct Hs as (R & L & Θ & P & τ̂ & Ω' & ->).
  Qed.
End adequate.

(** In the source's form: coherence of the root triple suffices, since
    lem:annotations-coherent gives it at every node. *)
Corollary typed_adequate_root {DD FD} t Θ G Ω e τ̂ Ω' :
  WfDecl DD → TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
  CoherentCtx DD Θ G → AllDecl DD Θ → Forall (Declared DD) (lr_binders e).*2 → ExprAdq DD Θ e.
Proof.
  intros Hwf Hv Hcc Hc Hctx Hd Hl.
  pose proof (lem_annotations_coherent Hwf t Hv Hcc) as Han. rewrite Hc in Han. destruct (Han Hctx) as (_ & _ & Hall).
  pose proof (typed_adequate Hwf t Hv Hcc Hall) as H. rewrite Hc in H. by apply H.
Qed.

(** A frame with a result gives the frame without it: the invariant
    judgment's frame, which has no result, is the weaker one. *)
Lemma Adequate_drop_result DD Θ G Ω t e S M FD b :
  Adequate DD Θ (judg_frame G Ω (Some t) e S M FD b) → Adequate DD Θ (judg_frame G Ω None e S M FD b).
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10). simpl in *.
  split_and!; try done.
  - intros R HR. apply H1. destruct HR as [?|[(u & [=] & _)|?]]; [by left|by right; right].
  - intros u Hu. apply H8. destruct Hu as [?|[?|[=]]]; [by left|by right; left].
  - intros R HR. apply H9. destruct HR as [?|[(u & [=] & _)|?]]; [by left|by right; right].
Qed.
