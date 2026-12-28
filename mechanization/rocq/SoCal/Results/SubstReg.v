(** * lem:subst-reg on typing trees

    Two steps, as for lem:rename-atom.

    - At a bijection [σ] on regions, the region action on a valid tree
      whose root is an expression or clause judgment is again a valid tree
      ([TValid_rg]). This holds at any target region typing environment
      [Θ₂] that agrees with the root's original one at every good region
      ([D]), renamed: [Θ₂ !! σ R' = Θ !! R'] for [D R']. Every node names
      only good regions. This is the source's generalized induction: the
      children's targets are built top-down ([child_theta]), and the
      relation passes to them, at T-LetRegion's body too, since both sides
      are extended at the binder alike ([theta_rel_child]). Every rule is
      checked: side conditions, outputs, rule data and premises.
    - lem:subst-reg's operation is [rrepl R R_f], not a bijection. Take
      [D := (≠ R_f)] and [σ := rswp R R_f]. The source hypotheses make
      every node name only good regions (derivation freshness), and the
      root's target [theta_ext R R_f Θ] is related to [Θ] ([Θ !! R_f = None]).
      On good regions [rrepl] and [rswp] agree ([rrepl_rswp]), so the
      renamed trees are equivalent node for node ([rg_tree_agree]), and
      validity transports ([TValid_proper]).

    T-App's rule data (the declaration's scheme, parameters and body) is
    not renamed. The call's locations are renamed, and region consistency
    (equal scheme regions imply equal call-site positions) transports by
    rewriting with the original's equality. The premises read the
    scheme's argument types at the renamed call-site locations. Freshness
    for the declarations is a hypothesis of the source theorem and is
    stated; the proof does not read it, nor derivation freshness's clause
    on T-App's datum: the scheme's regions are compared only with each
    other. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Deriv Results.Deriv Chains Typing Results.Typing Coherent Results.Coherent
  Traversal Results.AllocDomain KeyImage Results.KeyImage RegionMap Results.RegionMap Results.RegionEquiv
  Results.OutputAtoms.

Ltac conjs := repeat match goal with |- _ ∧ _ => split end.

Section helpers.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.

  Lemma rg_loc_g_MkLoc a ρ : rg_loc σ' (MkLoc a (rg_pos σ ρ)) = MkLoc a ρ.
  Proof. unfold rg_loc. simpl. by rewrite rg_pos_gf. Qed.

  Lemma MkLoc_rg_locset a ρ X : MkLoc a (rg_pos σ ρ) ∈ rg_locset σ X ↔ MkLoc a ρ ∈ X.
  Proof. change (MkLoc a (rg_pos σ ρ)) with (rg_loc σ (MkLoc a ρ)). apply rg_locset_bij. Qed.

  Lemma rg_pos_ne ρ1 ρ2 : ρ1 ≠ ρ2 → rg_pos σ ρ1 ≠ rg_pos σ ρ2.
  Proof. intros H Heq. by apply H, rg_pos_inj. Qed.

  Lemma rg_loc_ne l1 l2 : l1 ≠ l2 → rg_loc σ l1 ≠ rg_loc σ l2.
  Proof. intros H Heq. by apply H, rg_loc_inj. Qed.

  Lemma ExpPrem_rg Θc Θc2 PG PA PN PU e t PO PG' PA' PN' PU' PO' c :
    (∀ G, PG G → PG' (rg_tyctx σ G)) → (∀ A, PA A → PA' (rg_aenv σ A)) → (∀ N, PN N → PN' (rg_locset σ N)) →
    (∀ U, PU U → PU' (rg_locset σ U)) → (∀ O, PO O → PO' (rg_alctx σ O)) →
    ExpPrem Θc PG PA PN PU e t PO c → ExpPrem Θc2 PG' PA' PN' PU' (rg_expr σ e) (rg_lty σ t) PO' (rg_judg σ Θc2 c).
  Proof.
    intros HG HA HN HU HO (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%ExpPrem_inv.
    apply ExpPrem_intro; auto.
  Qed.

  Lemma PatPrem_rg Θc Θc2 s PG PA PN PU p t PO PG' PA' PN' PU' PO' c :
    (∀ G, PG G → PG' (rg_tyctx σ G)) → (∀ A, PA A → PA' (rg_aenv σ A)) → (∀ N, PN N → PN' (rg_locset σ N)) →
    (∀ U, PU U → PU' (rg_locset σ U)) → (∀ O, PO O → PO' (rg_alctx σ O)) →
    PatPrem Θc s PG PA PN PU p t PO c →
    PatPrem Θc2 (rg_lty σ s) PG' PA' PN' PU' (rg_pat σ p) (rg_lty σ t) PO' (rg_judg σ Θc2 c).
  Proof.
    intros HG HA HN HU HO (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%PatPrem_inv.
    apply PatPrem_intro; auto.
  Qed.

  Lemma AEnvEq_rg A : ∀ A', AEnvEq A A' → AEnvEq (rg_aenv σ A) (rg_aenv σ A').
  Proof. intros ?. apply rg_aenv_proper. Qed.
  Lemma AlCtxEq_rg Ω : ∀ Ω', AlCtxEq Ω Ω' → AlCtxEq (rg_alctx σ Ω) (rg_alctx σ Ω').
  Proof. intros ?. apply rg_alctx_proper. Qed.

  Lemma tconcl_rg' Θ' t : tconcl (rg_tree σ Θ' t) = rg_judg σ Θ' (tconcl t).
  Proof. by destruct t. Qed.

  Lemma rg_tree_node Θ' lab ks :
    rg_tree σ Θ' (RNode lab ks) = RNode (rg_lab σ Θ' lab) (rg_tree σ (child_theta σ Θ' lab) <$> ks).
  Proof. done. Qed.
End helpers.

(** ** The rules at a bijection *)

Section rules.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.
  Context (DD : Decls) (FD : list FunDecl) (D : Region → Prop) (Θ Θ2 : Theta).
  Context (HΘ : ∀ R', D R' → Θ2 !! σ R' = Θ !! R').

  (** The good regions of a subject and a result type. *)
  Local Ltac good H := apply HΘ, H; simpl; unfold loc_names, pos_names; set_solver.

  Lemma Rule_Var_rg G Ω e t Ω' :
    (∀ R', NRegion R' ∈ lty_names t → D R') →
    Rule_Var DD (MkEJ Θ G Ω e t Ω') → Rule_Var DD (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros Ht. destruct G as [Γ Σ C]. destruct e as [[x|l]| | | | | |]; simpl; try done.
    intros (Hx & HS & HT & HΩ). conjs.
    - by rewrite lookup_rg_tenv, Hx.
    - by apply rg_locset_bij.
    - refine (TyAt_rg DD Θ Θ2 _ _ _ HT); good Ht.
    - by apply rg_alctx_proper.
  Qed.

  Lemma Rule_ConcLoc_rg G Ω e t Ω' :
    (∀ R', NRegion R' ∈ expr_names e → D R') →
    Rule_ConcLoc DD (MkEJ Θ G Ω e t Ω') → Rule_ConcLoc DD (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros He. destruct G as [Γ Σ C]. destruct e as [[x|l]| | | | | |]; simpl; try done.
    intros (Hl & HS & HT & HΩ). conjs.
    - by rewrite Hl.
    - by apply rg_locset_bij.
    - refine (TyAt_rg DD Θ Θ2 _ _ _ HT); good He.
    - by apply rg_alctx_proper.
  Qed.

  Lemma Rule_App_rg ts xs ef G Ω e t Ω' :
    (∀ R', NRegion R' ∈ lty_names t → D R') →
    Rule_App DD FD ts xs ef (MkEJ Θ G Ω e t Ω') → Rule_App DD FD ts xs ef (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros Ht. destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
    destruct e as [|fn locs args| | | | |]; simpl; try done.
    intros (Hlk & Hsf & Hla & Hll & Hreg & Hty & Hlast & HT & HN & HFL & HO & Hpath & HA & HN' & HU').
    refine (conj Hlk (conj Hsf (conj _ (conj _ (conj _ (conj Hty (conj _ (conj _ (conj _ (conj _ (conj _
      (conj _ (conj _ (conj _ _)))))))))))))).
    - by rewrite length_fmap.
    - by rewrite !length_fmap.
    - intros i k qi qk li lk Hqi Hqk Hli Hlk'. rewrite list_lookup_fmap in Hli. rewrite list_lookup_fmap in Hlk'.
      apply fmap_Some in Hli as (li0 & Hli & ->). apply fmap_Some in Hlk' as (lk0 & Hlk' & ->). intros Hq. simpl.
      by rewrite (Hreg i k qi qk li0 lk0 Hqi Hqk Hli Hlk' Hq).
    - by rewrite list_lookup_fmap, length_fmap, Hlast.
    - refine (TyAt_rg DD Θ Θ2 _ _ _ HT); good Ht.
    - by apply rg_locset_bij.
    - intros H. by apply HFL, (InFieldLinks_rg_inv (σ := σ)).
    - exact (ObsAt_rg (σ := σ) DD Θ Θ2 A (loc_pos (lty_loc t)) _ ltac:(good Ht) HO).
    - intros πc Hp Hne. destruct (Hpath πc Hp Hne) as (H1 & H2 & H3). refine (conj _ (conj _ _)).
      + intros H. apply H1. apply (InFieldLinks_rg_inv (σ := σ)). exact H.
      + intros H. apply H2. apply (InSources_rg_inv (σ := σ)). exact H.
      + intros Lx HLx. apply (H3 Lx). apply (rg_locset_bij (σ := σ)). exact HLx.
    - by apply rg_aenv_proper.
    - apply forall_rg_loc. intros y. rewrite !rg_locset_bij, HN'. simpl. split.
      + intros [Hy Hn]. split; [done|]. intros (π'' & Hp & Heq). apply Hn. exists π''. split; [done|].
        apply rg_loc_inj. by rewrite Heq.
      + intros [Hy Hn]. split; [done|]. intros (π'' & Hp & ->). apply Hn. by exists π''.
    - by rewrite HU', rg_locset_union, rg_locset_singleton.
  Qed.

  Lemma Rule_Data_rg τs Ls Ls' G Ω e t Ω' :
    (∀ R', NRegion R' ∈ expr_names e → D R') →
    Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω e t Ω') → Rule_Data DD τs Ls Ls' (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros He. destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
    destruct e as [| |K l args| | | |]; simpl; try done.
    assert (Hρ : Θ2 !! σ (pos_region (loc_pos l)) = Θ !! pos_region (loc_pos l)) by good He.
    rewrite !length_fmap.
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20).
    conjs.
    - by rewrite H1.
    - done.
    - by apply (TyAt_rg DD Θ Θ2).
    - done.
    - done.
    - done.
    - intros jj Hj1 Hj2. destruct (H7 jj Hj1 Hj2) as (aj & aj1 & τj & Ha & Ha1 & Hτ & HC).
      exists aj, aj1, τj. conjs; [done|done|done|]. rewrite rg_cenv_bij', rg_loc_g_MkLoc, HC. done.
    - intros Hp. destruct (H8 Hp) as (a0 & am & Ha0 & Ham & HC). exists a0, am. conjs; [done|done|].
      rewrite rg_cenv_bij', rg_loc_g_MkLoc, HC. done.
    - intros k Hk1 Hk2. destruct (H9 k Hk1 Hk2) as (ak & ak1 & Hak & Hak1 & HC). exists ak, ak1. conjs; [done|done|].
      rewrite rg_cenv_bij', rg_loc_g_MkLoc, HC. done.
    - by apply rg_locset_bij.
    - intros H. by apply H11, (InFieldLinks_rg_inv (σ := σ)).
    - intros jj a Hj1 Hj2 Ha. apply MkLoc_rg_locset. eauto.
    - intros π' Lx Hp Hne HLx. apply (H13 π' Lx Hp Hne). apply (rg_locset_bij (σ := σ)). exact HLx.
    - intros Hp. destruct (H14 Hp) as (a & Ha & HO). exists a. split; [done|].
      exact (ObsAt_rg (σ := σ) DD Θ Θ2 A _ _ Hρ HO).
    - intros Hp. destruct (H15 Hp) as (a & Ha & HO & HN). exists a. conjs.
      + done.
      + exact (ObsAt_rg (σ := σ) DD Θ Θ2 A _ _ Hρ HO).
      + by apply MkLoc_rg_locset.
    - intros jj Hj1 Hj2. apply (proj2 (rg_locset_bij (σ := σ) U (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])))).
      eauto.
    - intros tt a Ha. apply MkLoc_rg_locset. eauto.
    - exact (a_desc_rg (σ := σ) DD Θ Θ2 A _ _ _ _ Hρ H18).
    - apply forall_rg_loc. intros y. rewrite !rg_locset_bij, H19. split.
      + intros (Hy & Hne & Hall & Hnex). conjs.
        * done.
        * by apply rg_loc_ne.
        * intros a Ha Heq. apply (Hall a Ha). apply rg_loc_inj. by rewrite Heq.
        * intros (K' & j' & π' & Hp & HK & Heq). apply Hnex. exists K', j', π'. conjs; [done|done|].
          apply rg_loc_inj. by rewrite Heq.
      + intros (Hy & Hne & Hall & Hnex). conjs.
        * done.
        * intros Heq. apply Hne. by rewrite Heq.
        * intros a Ha Heq. apply (Hall a Ha). by rewrite Heq.
        * intros (K' & j' & π' & Hp & HK & ->). apply Hnex. by exists K', j', π'.
    - apply forall_rg_loc. intros y. rewrite !rg_locset_bij, H20. split.
      + intros [(Hy & Hj & Hall)|Heq].
        * left. conjs.
          -- done.
          -- intros jj Hj1 Hj2 Heq. apply (Hj jj Hj1 Hj2). apply rg_loc_inj. by rewrite Heq.
          -- intros a Ha Heq. apply (Hall a Ha). apply rg_loc_inj. by rewrite Heq.
        * right. by rewrite Heq.
      + intros [(Hy & Hj & Hall)|Heq].
        * left. conjs.
          -- done.
          -- intros jj Hj1 Hj2 Heq. apply (Hj jj Hj1 Hj2). by rewrite Heq.
          -- intros a Ha Heq. apply (Hall a Ha). by rewrite Heq.
        * right. by apply rg_loc_inj.
  Qed.

  Lemma Rule_Let_rg G Ω e t Ω' : Rule_Let (MkEJ Θ G Ω e t Ω') → Rule_Let (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof. by destruct e. Qed.

  Lemma binder_tys_rg (bs : list (Var * LTy)) :
    (λ b : Var * LTy, lty_ty b.2) <$> (rg_binder σ <$> bs) = (λ b : Var * LTy, lty_ty b.2) <$> bs.
  Proof. rewrite <-list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma binder_atoms_rg (bs : list (Var * LTy)) :
    (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> (rg_binder σ <$> bs) = (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs.
  Proof. rewrite <-list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma binder_vars_rg (bs : list (Var * LTy)) : fst <$> (rg_binder σ <$> bs) = fst <$> bs.
  Proof. rewrite <-list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma Rule_Pattern_rg s G Ω p t Ω' :
    Rule_Pattern DD (MkPJ Θ s G Ω p t Ω') → Rule_Pattern DD (rg_pj σ Θ2 (MkPJ Θ s G Ω p t Ω')).
  Proof.
    destruct p as [K bs e]. simpl. rewrite binder_tys_rg, binder_atoms_rg, binder_vars_rg.
    intros (HC & HF & HND1 & HND2 & Hne & Hpos). conjs.
    - done.
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      exact (FreshCtx_rg (σ := σ) _ _ _ (HF i b0 Hb)).
    - done.
    - done.
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      apply rg_loc_ne. by apply (Hne i).
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      simpl. rewrite (Hpos i b0 Hb). by destruct (decide _).
  Qed.

  Lemma pat_con_rg pats : pat_con <$> List.map (rg_pat σ) pats = pat_con <$> pats.
  Proof. induction pats as [|[K bs e] pats IH]; [done|]. cbn [List.map]. by rewrite !fmap_cons, IH. Qed.

  Lemma Rule_Case_rg s G Ω e t Ω' :
    Rule_Case DD s (MkEJ Θ G Ω e t Ω') → Rule_Case DD (rg_lty σ s) (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof. destruct e; try done. unfold Rule_Case. simpl. by rewrite pat_con_rg. Qed.

  Lemma Rule_Start_rg G Ω e t Ω' :
    (∀ R', NRegion R' ∈ expr_names e → D R') →
    Rule_Start DD (MkEJ Θ G Ω e t Ω') → Rule_Start DD (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros He. destruct e as [| | | |l le e0| |]; try done. destruct le as [R0 τ| | |]; try done. simpl.
    assert (HR0 : Θ2 !! σ R0 = Θ !! R0) by good He.
    intros (Hpos & HO & HΘ0 & HF & HN & Hne). conjs.
    - by rewrite Hpos.
    - exact (ObsAt_rg (σ := σ) DD Θ Θ2 _ (MkPos R0 []) OPhi HR0 HO).
    - by rewrite HR0.
    - exact (FreshCtx_rg (σ := σ) _ _ _ HF).
    - by apply rg_locset_nin.
    - by apply rg_loc_ne.
  Qed.

  Lemma Rule_Tags_rg τs L0 G Ω e t Ω' :
    (∀ R', NRegion R' ∈ expr_names e → D R') →
    Rule_Tags DD τs L0 (MkEJ Θ G Ω e t Ω') → Rule_Tags DD τs L0 (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros He. destruct G as [Γ Σ C], Ω as [A N U]. destruct e as [| | | |l le e0| |]; try done.
    destruct le; try done. simpl.
    assert (Hρ : Θ2 !! σ (pos_region (loc_pos l)) = Θ !! pos_region (loc_pos l)) by good He.
    intros (Hpos & HO & HN & (τρ & HT & HI & Hlen & HFC) & HCR & Hall & HF & HN' & Hne). conjs.
    - by rewrite Hpos.
    - exact (ObsAt_rg (σ := σ) DD Θ Θ2 _ _ _ Hρ HO).
    - by apply rg_locset_bij.
    - exists τρ. conjs; [by apply (TyAt_rg DD Θ Θ2)|done|done|]. exact (FieldChain_rg (σ := σ) DD C _ _ _ _ HFC).
    - exact (ChainRoot_rg (σ := σ) C _ _ HCR).
    - intros κ π' Lx HP HLx. apply (PathsAt_rg (σ := σ) DD Θ Θ2 _ _ Hρ) in HP.
      apply (Hall κ π' Lx HP). apply (rg_locset_bij (σ := σ)). exact HLx.
    - exact (FreshCtx_rg (σ := σ) _ _ _ HF).
    - by apply rg_locset_nin.
    - by apply rg_loc_ne.
  Qed.

  Lemma Rule_Field_rg G Ω e t Ω' :
    (∀ R', NRegion R' ∈ expr_names e → D R') →
    Rule_Field DD (MkEJ Θ G Ω e t Ω') → Rule_Field DD (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros He. destruct G as [Γ Σ C], Ω as [A N U]. destruct e as [| | | |l le e0| |]; try done.
    destruct le; try done. simpl.
    assert (Hρ : Θ2 !! σ (pos_region (loc_pos l)) = Θ !! pos_region (loc_pos l)) by good He.
    intros (Hpos & Hpos0 & HO & HN & HS & HU & HTF & HFC & HF & HN' & Hne). conjs.
    - by rewrite Hpos.
    - by rewrite Hpos0.
    - exact (ObsAt_rg (σ := σ) DD Θ Θ2 _ _ _ Hρ HO).
    - by apply rg_locset_bij.
    - by apply rg_locset_bij.
    - by apply rg_locset_bij.
    - done.
    - exact (FieldChain_rg (σ := σ) DD C _ _ _ _ HFC).
    - exact (FreshCtx_rg (σ := σ) _ _ _ HF).
    - by apply rg_locset_nin.
    - by apply rg_loc_ne.
  Qed.

  Lemma Rule_After_rg G Ω e t Ω' :
    (∀ R', NRegion R' ∈ expr_names e → D R') →
    Rule_After DD (MkEJ Θ G Ω e t Ω') → Rule_After DD (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros He. destruct G as [Γ Σ C], Ω as [A N U]. destruct e as [| | | |l le e0| |]; try done.
    destruct le; try done. simpl.
    assert (Hρ : Θ2 !! σ (pos_region (loc_pos l)) = Θ !! pos_region (loc_pos l)) by good He.
    intros (Hpos & HO & HS & HT & HU & HNn & Hex & Hall & HF & HN' & Hne). conjs.
    - by rewrite Hpos.
    - exact (ObsAt_rg (σ := σ) DD Θ Θ2 _ _ _ Hρ HO).
    - by apply rg_locset_bij.
    - by apply (TyAt_rg DD Θ Θ2).
    - by apply rg_locset_bij.
    - by apply rg_locset_nin.
    - intros Hp. destruct (Hex Hp) as [Lx HLx]. exists Lx. by apply MkLoc_rg_locset.
    - intros πc Lx HP Hne' HLx. apply (PathsAt_rg (σ := σ) DD Θ Θ2 _ _ Hρ) in HP.
      apply (Hall πc Lx HP Hne'). apply (rg_locset_bij (σ := σ)). exact HLx.
    - exact (FreshCtx_rg (σ := σ) _ _ _ HF).
    - by apply rg_locset_nin.
    - by apply rg_loc_ne.
  Qed.

  Lemma Rule_LetRegion_rg A2 U2 G Ω e t Ω' :
    (∀ R', NRegion R' ∈ expr_names e → D R') →
    Rule_LetRegion A2 U2 (MkEJ Θ G Ω e t Ω') → Rule_LetRegion (rg_aenv σ A2) (rg_locset σ U2) (rg_ej σ Θ2 (MkEJ Θ G Ω e t Ω')).
  Proof.
    intros He. destruct Ω' as [A' N' U']. destruct e as [| | | | |R0 τa e0|]; try done. simpl.
    assert (HR0 : Θ2 !! σ R0 = Θ !! R0) by good He.
    intros (HΘ0 & HF & HR & HN & HU2 & HA & HU'). conjs.
    - by rewrite HR0.
    - exact (FreshCtx_rg (σ := σ) (NRegion R0) G Ω HF).
    - intros Heq. apply HR. by apply (inj σ).
    - intros x Hx. apply rg_locset_iff in Hx. specialize (HN _ Hx). intros Heq. apply HN.
      apply (inj σ). rewrite <-Heq. destruct x. simpl. by rewrite rg_fg.
    - intros x Hx Hr. apply rg_locset_iff in Hx. apply (HU2 _ Hx). apply (inj σ). rewrite <-Hr.
      destruct x as [a [Rx πx]]. simpl. by rewrite rg_fg.
    - rewrite <-a_remove_rg. by apply rg_aenv_proper.
    - rewrite HU'. apply rg_locset_filter. intros l. simpl. split; intros H Heq; apply H; [by rewrite Heq|].
      by apply (inj σ) in Heq.
  Qed.
End rules.

(** ** Validity at a bijection, any related target *)

Section valid.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.
  Context (DD : Decls) (FD : list FunDecl) (D : Region → Prop).

  (** Every node names only good regions. *)
  Definition NodesGood (t : rtree TLabel) : Prop :=
    ∀ p lab R', label_at t p = Some lab → LabNOcc lab (NRegion R') → D R'.

  Definition ThetaRel (Θ Θ2 : Theta) : Prop := ∀ R', D R' → Θ2 !! σ R' = Θ !! R'.

  Lemma NodesGood_root lab ks : NodesGood (RNode lab ks) → ∀ R', LabNOcc lab (NRegion R') → D R'.
  Proof. intros H R' HR. by apply (H [] lab). Qed.

  Lemma NodesGood_child lab ks i k : NodesGood (RNode lab ks) → ks !! i = Some k → NodesGood k.
  Proof.
    intros H Hk p lab' R' Hl HR. apply (H (i :: p) lab'); [|done]. unfold label_at in *. rewrite subtree_at_cons.
    simpl. by rewrite Hk.
  Qed.

  (** The relation passes to T-LetRegion's body: both sides are extended
      at the binder alike. *)
  Lemma theta_rel_child Θ Θ2 R0 τa : ThetaRel Θ Θ2 → ThetaRel (<[R0 := τa]> Θ) (<[σ R0 := τa]> Θ2).
  Proof.
    intros H R' HR'. destruct (decide (R' = R0)) as [->|Hne].
    - by rewrite !lookup_insert.
    - rewrite !lookup_insert_ne; [by apply H|done|]. intros Heq. by apply Hne, (inj σ).
  Qed.

  Lemma IsExpOrPat_ExpPrem' Θ PG PA PN PU e t PO c : ExpPrem Θ PG PA PN PU e t PO c → IsExpOrPat c.
  Proof. by intros (? & ? & ? & ? & ? & -> & _)%ExpPrem_inv. Qed.

  Lemma IsExpOrPat_PatPrem' Θ s PG PA PN PU p t PO c : PatPrem Θ s PG PA PN PU p t PO c → IsExpOrPat c.
  Proof. by intros (? & ? & ? & ? & ? & -> & _)%PatPrem_inv. Qed.

  Lemma ExpPrem_theta_rg Θ PG PA PN PU e t PO c : ExpPrem Θ PG PA PN PU e t PO c → judg_theta c = Θ.
  Proof. by intros (? & ? & ? & ? & ? & -> & _)%ExpPrem_inv. Qed.

  Lemma PatPrem_theta_rg Θ s PG PA PN PU p t PO c : PatPrem Θ s PG PA PN PU p t PO c → judg_theta c = Θ.
  Proof. by intros (? & ? & ? & ? & ? & -> & _)%PatPrem_inv. Qed.

  Lemma seed_rg (Nc : LocSet) (P Q : Loc → Prop) :
    (∀ x, x ∈ Nc ↔ P x) → (∀ y, P y ↔ Q (rg_loc σ y)) → ∀ x, x ∈ rg_locset σ Nc ↔ Q x.
  Proof. intros HN HPQ. apply forall_rg_loc. intros y. by rewrite rg_locset_bij, HN, HPQ. Qed.

  Ltac prem H := rewrite tconcl_rg'; refine (ExpPrem_rg (σ := σ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H);
    try (intros ? <-; reflexivity); try apply AEnvEq_rg; try apply AlCtxEq_rg.

  Ltac child IHk H := apply IHk; [first [by left|by eapply elem_of_list_lookup_2]|done|by eapply IsExpOrPat_ExpPrem'
    |first [by eapply (NodesGood_child _ _ 0)|by eapply NodesGood_child]|by rewrite (ExpPrem_theta_rg _ _ _ _ _ _ _ _ _ H)].

  Theorem TValid_rg t Θ2 :
    TValid DD FD t → IsExpOrPat (tconcl t) → NodesGood t → ThetaRel (judg_theta (tconcl t)) Θ2 →
    TValid DD FD (rg_tree σ Θ2 t).
  Proof.
    revert Θ2. induction t as [lab ks IH] using rtree_ind'. intros Θ2 Hv Hep Hg HΘ.
    assert (IHk : ∀ k Θk, k ∈ ks → TValid DD FD k → IsExpOrPat (tconcl k) → NodesGood k →
                    ThetaRel (judg_theta (tconcl k)) Θk → TValid DD FD (rg_tree σ Θk k))
      by (rewrite Forall_forall in IH; intros; by apply IH).
    pose proof (NodesGood_root _ _ Hg) as Hr0.
    assert (He : ∀ Θ G Ω e t Ω', lconcl lab = JExp (MkEJ Θ G Ω e t Ω') → ∀ R', NRegion R' ∈ expr_names e → D R')
      by (intros ? ? ? ? ? ? Hl R' HR; apply Hr0; left; rewrite Hl; by left).
    assert (Ht : ∀ Θ G Ω e t Ω', lconcl lab = JExp (MkEJ Θ G Ω e t Ω') → ∀ R', NRegion R' ∈ lty_names t → D R')
      by (intros ? ? ? ? ? ? Hl R' HR; apply Hr0; left; rewrite Hl; by right; right; left).
    rewrite rg_tree_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ G Ω e t Ω']. apply adequacy_Var in Hv as [Hr ->]. apply adequacy_Var. split; [|done].
      exact (Rule_Var_rg DD _ Θ Θ2 HΘ G Ω e t Ω' (Ht _ _ _ _ _ _ eq_refl) Hr).
    - (* T-Concrete-Loc *)
      destruct j as [Θ G Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr ->]. apply adequacy_ConcLoc. split; [|done].
      exact (Rule_ConcLoc_rg DD _ Θ Θ2 HΘ G Ω e t Ω' (He _ _ _ _ _ _ eq_refl) Hr).
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & G & Ω & fn & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). apply adequacy_App. conjs.
      + exact (Rule_App_rg DD FD _ Θ Θ2 HΘ ts xs ef G Ω _ t Ω' (Ht _ _ _ _ _ _ eq_refl) Hr).
      + by rewrite !length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hvi as (v0 & Hvi & ->). apply fmap_Some in Hk as (k0 & Hk & ->).
        destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * child IHk Hp.
        * exists a, (rg_loc σ l'). conjs; [done|by rewrite list_lookup_fmap, Hl'|]. prem Hp.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). apply adequacy_Data. conjs.
      + exact (Rule_Data_rg DD _ Θ Θ2 HΘ τs Ls Ls' G Ω _ t Ω' (He _ _ _ _ _ _ eq_refl) Hr).
      + by rewrite !length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hvi as (v0 & Hvi & ->). apply fmap_Some in Hk as (k0 & Hk & ->).
        destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & H1 & H2). conjs.
        * destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). child IHk Hp.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). child IHk Hp.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. prem Hp.
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. prem Hp.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). apply adequacy_Let.
      exists (rg_tree σ Θ2 k0), (rg_tree σ Θ2 k1). conjs.
      + done.
      + apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem'|by eapply (NodesGood_child _ _ 0)|].
        by rewrite (ExpPrem_theta_rg _ _ _ _ _ _ _ _ _ H0).
      + apply IHk; [by right; left|done|by eapply IsExpOrPat_ExpPrem'|by eapply (NodesGood_child _ _ 1)|].
        by rewrite (ExpPrem_theta_rg _ _ _ _ _ _ _ _ _ H1).
      + prem H0.
      + prem H1. intros ? <-. unfold rg_tyctx. cbn [ej_ty tc_G tc_S tc_C].
        by rewrite rg_tenv_insert, rg_locset_union, rg_locset_singleton.
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Pattern. split.
      + exact (Rule_Pattern_rg DD Θ Θ2 s _ Ω _ t Ω' Hr).
      + exists (rg_tree σ Θ2 k). conjs; [done| |].
        * apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem'|by eapply (NodesGood_child _ _ 0)|].
          by rewrite (ExpPrem_theta_rg _ _ _ _ _ _ _ _ _ Hp).
        * prem Hp. intros ? <-. unfold rg_tyctx. cbn [pj_ty tc_G tc_S tc_C]. by rewrite rg_bind_vars, rg_bind_locs.
    - (* T-Case *)
      destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks). apply adequacy_Case. conjs.
      + exact (Rule_Case_rg DD Θ Θ2 s G Ω _ t Ω' Hr).
      + by rewrite length_fmap, length_map.
      + exists (rg_tree σ Θ2 k0). rewrite list_lookup_fmap, Hk0. conjs; [done| |].
        * child IHk H0.
        * prem H0.
      + intros i p k Hp Hk. rewrite list_lookup_map_std in Hp. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hp as (p0 & Hp & ->). apply fmap_Some in Hk as (k1 & Hk & ->).
        destruct (Hks i p0 k1 Hp Hk) as (Hv1 & H1). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|by eapply IsExpOrPat_PatPrem'|by eapply NodesGood_child|].
          by rewrite (PatPrem_theta_rg _ _ _ _ _ _ _ _ _ _ H1).
        * rewrite tconcl_rg'. refine (PatPrem_rg (σ := σ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1);
            try (intros ? <-; reflexivity); try apply AEnvEq_rg; try apply AlCtxEq_rg.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R0 & τ & e & t & Ω' & ->).
      assert (HR0 : Θ2 !! σ R0 = Θ !! R0) by (apply HΘ, (He _ _ _ _ _ _ eq_refl); simpl; set_solver).
      apply adequacy_Start in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Start. split.
      + exact (Rule_Start_rg DD D Θ Θ2 HΘ _ _ _ t Ω' (He _ _ _ _ _ _ eq_refl) Hr).
      + exists (rg_tree σ Θ2 k). conjs; [done| |].
        * child IHk Hp.
        * prem Hp.
          -- intros ? <-. unfold rg_tyctx. cbn [ej_ty tc_G tc_S tc_C]. by rewrite rg_cenv_insert.
          -- intros Ac HA. exact (a_start_rg (σ := σ) DD Θ Θ2 A R0 _ _ HR0 HA).
          -- intros Nc HN. apply (seed_rg Nc _ _ HN). intros y. simpl. rewrite rg_locset_bij.
             apply or_iff_compat_l. split.
             ++ intros (π & Hπ & ->). exists π. split; [by apply (PathsReg_rg (σ := σ) DD Θ Θ2)|done].
             ++ intros (π & Hπ & Heq). exists π. split; [by apply (PathsReg_rg (σ := σ) DD Θ Θ2 R0 π HR0)|].
                apply rg_loc_inj. by rewrite Heq.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      assert (Hρ : Θ2 !! σ (pos_region (loc_pos l)) = Θ !! pos_region (loc_pos l))
        by (apply HΘ, (He _ _ _ _ _ _ eq_refl); simpl; unfold loc_names, pos_names; set_solver).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Tags. split.
      + exact (Rule_Tags_rg DD D Θ Θ2 HΘ τs L0 _ _ _ t Ω' (He _ _ _ _ _ _ eq_refl) Hr).
      + exists (rg_tree σ Θ2 k). conjs; [done| |].
        * child IHk Hp.
        * prem Hp.
          -- intros ? <-. unfold rg_tyctx. cbn [ej_ty tc_G tc_S tc_C]. by rewrite rg_cenv_insert.
          -- intros Ac HA. exact (a_desc_rg (σ := σ) DD Θ Θ2 A _ _ _ _ Hρ HA).
          -- intros Nc HN. apply (seed_rg Nc _ _ HN). intros y. simpl. rewrite rg_locset_bij.
             assert (HP : ∀ πc, PathsAt DD Θ (loc_pos l) πc ↔ PathsAt DD Θ2 (rg_pos σ (loc_pos l)) πc)
               by (intros; by apply (PathsAt_rg DD Θ Θ2)).
             assert (HD : ∀ q, DescAt DD Θ (loc_pos l) q ↔ DescAt DD Θ2 (rg_pos σ (loc_pos l)) q)
               by (intros; by apply (DescAt_rg DD Θ Θ2)).
             split.
             ++ intros [Hin Hn]. split.
                ** destruct Hin as [Hy|(q & Hq & ->)]; [by left|right]. exists q. by rewrite <-HD.
                ** intros (κ & π' & HPκ & HK & Heq). apply Hn. exists κ, π'. split_and!; [by rewrite HP|done|].
                   apply rg_loc_inj. by rewrite Heq.
             ++ intros [Hin Hn]. split.
                ** destruct Hin as [Hy|(q & Hq & Heq)]; [by left|right]. exists q. split; [by rewrite HD|].
                   apply rg_loc_inj. by rewrite Heq.
                ** intros (κ & π' & HPκ & HK & ->). apply Hn. exists κ, π'. split_and!; [by rewrite <-HP|done|done].
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      assert (Hρ : Θ2 !! σ (pos_region (loc_pos l)) = Θ !! pos_region (loc_pos l))
        by (apply HΘ, (He _ _ _ _ _ _ eq_refl); simpl; unfold loc_names, pos_names; set_solver).
      apply adequacy_Field in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Field. split.
      + exact (Rule_Field_rg DD D Θ Θ2 HΘ _ _ _ t Ω' (He _ _ _ _ _ _ eq_refl) Hr).
      + exists (rg_tree σ Θ2 k). conjs; [done| |].
        * child IHk Hp.
        * prem Hp.
          -- intros ? <-. unfold rg_tyctx. cbn [ej_ty tc_G tc_S tc_C]. by rewrite rg_cenv_insert.
          -- intros Ac HA. exact (a_point_rg (σ := σ) DD Θ Θ2 A _ _ _ _ Hρ HA).
          -- intros ? <-. by rewrite rg_locset_union, rg_locset_singleton.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      assert (Hρ : Θ2 !! σ (pos_region (loc_pos l)) = Θ !! pos_region (loc_pos l))
        by (apply HΘ, (He _ _ _ _ _ _ eq_refl); simpl; unfold loc_names, pos_names; set_solver).
      apply adequacy_After in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_After. split.
      + exact (Rule_After_rg DD D Θ Θ2 HΘ _ _ _ t Ω' (He _ _ _ _ _ _ eq_refl) Hr).
      + exists (rg_tree σ Θ2 k). conjs; [done| |].
        * child IHk Hp.
        * prem Hp.
          -- intros ? <-. unfold rg_tyctx. cbn [ej_ty tc_G tc_S tc_C]. by rewrite rg_cenv_insert.
          -- intros Ac HA. exact (a_desc_rg (σ := σ) DD Θ Θ2 A _ _ _ _ Hρ HA).
          -- intros Nc HN. apply (seed_rg Nc _ _ HN). intros y. simpl. rewrite rg_locset_bij.
             apply or_iff_compat_l. split.
             ++ intros (q & Hq & ->). exists q. split; [by apply (DescAt_rg (σ := σ) DD Θ Θ2)|done].
             ++ intros (q & Hq & Heq). exists q. split; [by apply (DescAt_rg (σ := σ) DD Θ Θ2 _ _ Hρ)|].
                apply rg_loc_inj. by rewrite Heq.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_LetRegion. split.
      + exact (Rule_LetRegion_rg D Θ Θ2 HΘ A2 U2 G _ _ t Ω' (He _ _ _ _ _ _ eq_refl) Hr).
      + exists (rg_tree σ (<[σ R0 := τa]> Θ2) k). conjs; [done| |].
        * apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem'|by eapply (NodesGood_child _ _ 0)|].
          rewrite (ExpPrem_theta_rg _ _ _ _ _ _ _ _ _ Hp). by apply theta_rel_child.
        * rewrite tconcl_rg'. refine (ExpPrem_rg (σ := σ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp);
            try (intros ? <-; reflexivity).
          -- intros Ac HA. exact (a_insert_rg (σ := σ) A R0 _ HA).
          -- intros [Ao No Uo] (H1 & H2 & H3). simpl in *. subst. refine (conj _ (conj eq_refl eq_refl)).
             by apply rg_aenv_proper.
    - (* T-FunctionDef *)
      destruct Hs as (Nb & Θ & fd & ->). done.
    - (* T-Program *)
      destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End valid.

(** ** lem:subst-reg *)

Section subst_reg.
  Context (DD : Decls) (FD : list FunDecl) (R Rf : Region).

  Local Notation good := (λ R' : Region, R' ≠ Rf).

  (** Freshness for the derivation makes every node name only regions
      other than [R_f]. *)
  Lemma fresh_nodes_good t : DerivFresh (NRegion Rf) t → NodesGood good t.
  Proof. intros Hf p lab R' Hl HR ->. by apply (proj1 (Hf p lab Hl)). Qed.

  (** The root's target is related to the root's environment, given
      [R_f ∉ dom Θ]. *)
  Lemma theta_ext_rel Θ : Θ !! Rf = None → ThetaRel (σ := rswp R Rf) good Θ (theta_ext R Rf Θ).
  Proof.
    intros HRf R' HR'. rewrite theta_ext_lookup. unfold rswp.
    repeat case_decide; subst; try done. destruct (Θ !! R); done.
  Qed.

  (** The local environments' part of derivation freshness follows from
      the root's and the judgments': every node's environment is the
      root's extended at [letregion] binders, which name no [R_f]. *)
  Lemma theta_fresh_nodes t :
    TValid DD FD t → (∀ p lab, label_at t p = Some lab → ¬ LabNOcc lab (NRegion Rf)) →
    judg_theta (tconcl t) !! Rf = None →
    ∀ p lab, label_at t p = Some lab → judg_theta (lconcl lab) !! Rf = None.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hf HΘ [|i p] lab' Hl.
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. done.
    - unfold label_at in Hl. rewrite subtree_at_cons in Hl. simpl in Hl.
      destruct (ks !! i) as [k|] eqn:Hk; [|done]. rewrite Forall_forall in IH.
      eapply (IH k ltac:(by eapply elem_of_list_lookup_2)); [by eapply TValid_child| | |exact Hl].
      + intros p' lab2 Hl2. apply (Hf (i :: p')). unfold label_at in *. rewrite subtree_at_cons. simpl. by rewrite Hk.
      + destruct (TValid_child_theta _ _ _ _ Hv Hk) as [->|(A2 & U2 & Θ & G & Ω & R0 & τa & e & t & Ω' & -> & ->)];
          [done|]. rewrite lookup_insert_ne; [done|]. intros ->. apply (Hf [] _ eq_refl). left. simpl. left. by left.
  Qed.

  (** The general form, at an expression or clause root. *)
  Theorem rename_reg_tree t :
    TValid DD FD t → IsExpOrPat (tconcl t) → DerivFresh (NRegion Rf) t → judg_theta (tconcl t) !! Rf = None →
    TValid DD FD (subst_reg_tree R Rf t) ∧
    (ClauseComplete (subst_reg_tree R Rf t) ↔ ClauseComplete t) ∧
    tconcl (subst_reg_tree R Rf t) = rg_judg (rrepl R Rf) (theta_ext R Rf (judg_theta (tconcl t))) (tconcl t).
  Proof.
    intros Hv Hep Hf HΘ. unfold subst_reg_tree. split_and!.
    - apply (TValid_proper (rg_tree (rswp R Rf) (theta_ext R Rf (judg_theta (tconcl t))) t)).
      + apply rg_tree_agree. intros p lab R' Hl HR. symmetry. apply rrepl_rswp.
        intros ->. by apply (proj1 (Hf p lab Hl)).
      + apply (TValid_rg (σ := rswp R Rf) DD FD good); [done|done|by apply fresh_nodes_good|].
        by apply theta_ext_rel.
    - apply ClauseComplete_rg.
    - apply tconcl_rg.
  Qed.

  (** lem:subst-reg, the source's statement: [R_f] fresh for the
      derivation (judgments, rule data, local region typing
      environments), for the declarations, and for [dom Θ]. The renamed
      tree derives the renamed judgment at
      [Θ' = theta_ext R R_f Θ]: [Θ[R_f ↦ τ_R]] where [R ∈ dom Θ], [Θ]
      otherwise. *)
  Theorem lem_subst_reg t Θ G Ω e τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    DerivFresh (NRegion Rf) t → NRegion Rf ∉ fundecls_names FD → Θ !! Rf = None →
    TValid DD FD (subst_reg_tree R Rf t) ∧
    tconcl (subst_reg_tree R Rf t) =
      JExp (MkEJ (theta_ext R Rf Θ) (rg_tyctx (rrepl R Rf) G) (rg_alctx (rrepl R Rf) Ω) (rg_expr (rrepl R Rf) e)
              (rg_lty (rrepl R Rf) τ̂) (rg_alctx (rrepl R Rf) Ω')).
  Proof.
    intros Hv Hc Hf _ HΘ. destruct (rename_reg_tree t Hv) as (H1 & _ & H3); [by rewrite Hc|done|by rewrite Hc|].
    split; [done|]. by rewrite H3, Hc.
  Qed.

  (** The same at a clause root (an extension, used by
      lem:mustagree-rename's clause case). *)
  Theorem subst_reg_pat t Θ s G Ω p τ̂ Ω' :
    TValid DD FD t → tconcl t = JPat (MkPJ Θ s G Ω p τ̂ Ω') →
    DerivFresh (NRegion Rf) t → NRegion Rf ∉ fundecls_names FD → Θ !! Rf = None →
    TValid DD FD (subst_reg_tree R Rf t) ∧
    tconcl (subst_reg_tree R Rf t) = JPat (rg_pj (rrepl R Rf) (theta_ext R Rf Θ) (MkPJ Θ s G Ω p τ̂ Ω')).
  Proof.
    intros Hv Hc Hf _ HΘ. destruct (rename_reg_tree t Hv) as (H1 & _ & H3); [by rewrite Hc|done|by rewrite Hc|].
    split; [done|]. by rewrite H3, Hc.
  Qed.

  (** Every node of the renamed tree: the same rule, the same address,
      child order and role, at some target environment. That the target
      is related to the original node's environment is the invariant
      [TValid_rg] carries ([Inv_child], [Inv_root] in
      [SoCal.Results.TraceRegion], at the swap). *)
  Lemma subst_reg_shape t p :
    (IsNode (subst_reg_tree R Rf t) p ↔ IsNode t p) ∧ role_at (subst_reg_tree R Rf t) p = role_at t p ∧
    ∀ lab, label_at t p = Some lab →
      ∃ Θp, label_at (subst_reg_tree R Rf t) p = Some (rg_lab (rrepl R Rf) Θp lab) ∧
            rule_name (lrule (rg_lab (rrepl R Rf) Θp lab)) = rule_name (lrule lab).
  Proof.
    unfold subst_reg_tree. split_and!; [apply IsNode_rg|apply role_at_rg|].
    intros lab Hl. destruct (label_at_rg (rrepl R Rf) t (theta_ext R Rf (judg_theta (tconcl t))) p lab Hl) as [Θp HΘp]. exists Θp. split; [done|]. apply rule_name_rg.
  Qed.
End subst_reg.
