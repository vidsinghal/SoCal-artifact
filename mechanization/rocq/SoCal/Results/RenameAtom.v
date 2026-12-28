(** * lem:rename-atom on typing trees

    Two steps.

    - At a bijection [f] on atoms (inverse [g]), the atom action on a valid
      tree whose root is an expression or clause judgment is again a valid
      tree ([TValid_am]). Every rule is checked: side conditions, outputs,
      rule data and premises. T-App's rule data (the declaration's scheme,
      parameters and body) is not renamed: the call's own locations are,
      and the premises read the scheme's argument types at the renamed
      call-site locations, so [Function(f)] is the same lookup.
    - lem:rename-atom's operation is [repl L L_f], not a bijection. Under
      the source hypothesis, [L_f] occurs in none of the subject and six
      inputs, so by [support_atoms] (output-atom containment, read at every
      node) [L_f] occurs at no node of the clause-complete tree, so
      [repl L L_f] and the bijection [swp L L_f] agree on every node
      ([repl_swp]), and the two renamed trees are equivalent node for node
      ([am_tree_agree]). Validity transports ([TValid_proper]).

    The binder hypothesis of the source ("no binder of e binds L") is not
    needed for the textual renaming, which renames binders too
    ([lem_rename_atom_textual]). It is what makes the lexical renaming of
    D-LetLoc-* agree with the textual one on the subject
    ([atom_rename_textual]); [lem_rename_atom] states the source theorem
    with both readings of the subject. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Deriv Results.Deriv Chains Typing Results.Typing Rename Admission Coherent
  Results.Coherent Results.AllocDomain Traversal Prepare AtomMap Results.AtomMap Results.OutputAtoms Results.AtomEquiv.

Lemma tconcl_am f t : tconcl (am_tree f t) = am_judg f (tconcl t).
Proof. by destruct t. Qed.

Lemma am_tree_node f lab ks : am_tree f (RNode lab ks) = RNode (am_lab f lab) (am_tree f <$> ks).
Proof. done. Qed.

Section helpers.
  Context {f g : Atom → Atom} `{!Cancel (=) f g, !Inj (=) (=) f}.

  Lemma forall_am_loc (P : Loc → Prop) : (∀ y, P (am_loc f y)) → ∀ x, P x.
  Proof. intros H x. rewrite <-(am_loc_fg x). apply H. Qed.

  Lemma am_loc_MkLoc_iff y a ρ : am_loc f y = MkLoc (f a) ρ ↔ y = MkLoc a ρ.
  Proof. split; [|by intros ->]. intros H. apply am_loc_inj. by rewrite H. Qed.

  Lemma am_loc_ne l1 l2 : l1 ≠ l2 → am_loc f l1 ≠ am_loc f l2.
  Proof. intros H Heq. by apply H, am_loc_inj. Qed.

  Lemma am_locset_nin l X : l ∉ X → am_loc f l ∉ am_locset f X.
  Proof. by rewrite am_locset_bij. Qed.

  Lemma MkLoc_am_locset a ρ X : MkLoc a ρ ∈ am_locset f X ↔ MkLoc (g a) ρ ∈ X.
  Proof. apply am_locset_iff. Qed.

  Lemma fmap_atoms_elem a (Ls : list Atom) : a ∈ f <$> Ls ↔ g a ∈ Ls.
  Proof.
    rewrite elem_of_list_fmap. split.
    - intros (b & -> & Hb). by rewrite am_gf.
    - intros H. exists (g a). by rewrite am_fg.
  Qed.

  Lemma am_loc_g_MkLoc a ρ : am_loc g (MkLoc (f a) ρ) = MkLoc a ρ.
  Proof. unfold am_loc. simpl. by rewrite am_gf. Qed.

  Lemma lookup_cons_fmap a (Ls : list Atom) i : (f a :: (f <$> Ls)) !! i = f <$> ((a :: Ls) !! i).
  Proof. rewrite <-fmap_cons. apply list_lookup_fmap. Qed.

  Lemma f_atom_eq a b : f a = f b ↔ a = b.
  Proof. split; [apply f_inj|by intros ->]. Qed.

  Lemma am_alctx_proper Ω1 Ω2 : AlCtxEq Ω1 Ω2 → AlCtxEq (am_alctx f Ω1) (am_alctx f Ω2).
  Proof.
    destruct Ω1 as [A1 N1 U1], Ω2 as [A2 N2 U2]. intros (HA & HN & HU). simpl in *. subst.
    refine (conj _ (conj eq_refl eq_refl)). by apply am_aenv_proper.
  Qed.

  Lemma ExpPrem_am Θ PG PA PN PU e t PO PG' PA' PN' PU' PO' c :
    (∀ G, PG G → PG' (am_tyctx f G)) → (∀ A, PA A → PA' (am_aenv f A)) → (∀ N, PN N → PN' (am_locset f N)) →
    (∀ U, PU U → PU' (am_locset f U)) → (∀ O, PO O → PO' (am_alctx f O)) →
    ExpPrem Θ PG PA PN PU e t PO c → ExpPrem Θ PG' PA' PN' PU' (am_expr f e) (am_lty f t) PO' (am_judg f c).
  Proof.
    intros HG HA HN HU HO (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%ExpPrem_inv.
    apply ExpPrem_intro; auto.
  Qed.

  Lemma PatPrem_am Θ s PG PA PN PU p t PO PG' PA' PN' PU' PO' c :
    (∀ G, PG G → PG' (am_tyctx f G)) → (∀ A, PA A → PA' (am_aenv f A)) → (∀ N, PN N → PN' (am_locset f N)) →
    (∀ U, PU U → PU' (am_locset f U)) → (∀ O, PO O → PO' (am_alctx f O)) →
    PatPrem Θ s PG PA PN PU p t PO c →
    PatPrem Θ (am_lty f s) PG' PA' PN' PU' (am_pat f p) (am_lty f t) PO' (am_judg f c).
  Proof.
    intros HG HA HN HU HO (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%PatPrem_inv.
    apply PatPrem_intro; auto.
  Qed.

  (** The premise predicates the rules use. *)
  Lemma eq_am_tyctx G : ∀ G', G = G' → am_tyctx f G = am_tyctx f G'.
  Proof. by intros ? <-. Qed.
  Lemma eq_am_locset X : ∀ X', X = X' → am_locset f X = am_locset f X'.
  Proof. by intros ? <-. Qed.
  Lemma AEnvEq_am A : ∀ A', AEnvEq A A' → AEnvEq (am_aenv f A) (am_aenv f A').
  Proof. intros ?. apply am_aenv_proper. Qed.
  Lemma AlCtxEq_am Ω : ∀ Ω', AlCtxEq Ω Ω' → AlCtxEq (am_alctx f Ω) (am_alctx f Ω').
  Proof. intros ?. apply am_alctx_proper. Qed.
End helpers.

Ltac conjs := repeat match goal with |- _ ∧ _ => split end.

Section rules.
  Context {f g : Atom → Atom} `{!Cancel (=) f g, !Inj (=) (=) f} (DD : Decls) (FD : list FunDecl).

  Lemma Rule_Var_am j : Rule_Var DD j → Rule_Var DD (am_ej f j).
  Proof.
    destruct j as [Θ [Γ Σ C] Ω e t Ω']. destruct e as [[x|l]| | | | | |]; simpl; try done.
    intros (Hx & HS & HT & HΩ). refine (conj _ (conj _ (conj _ _))).
    - by rewrite lookup_am_tenv, Hx.
    - by apply am_locset_bij.
    - done.
    - by apply am_alctx_proper.
  Qed.

  Lemma Rule_ConcLoc_am j : Rule_ConcLoc DD j → Rule_ConcLoc DD (am_ej f j).
  Proof.
    destruct j as [Θ [Γ Σ C] Ω e t Ω']. destruct e as [[x|l]| | | | | |]; simpl; try done.
    intros (Hl & HS & HT & HΩ). refine (conj _ (conj _ (conj _ _))).
    - by rewrite Hl.
    - by apply am_locset_bij.
    - done.
    - by apply am_alctx_proper.
  Qed.

  Lemma Rule_App_am ts xs ef j : Rule_App DD FD ts xs ef j → Rule_App DD FD ts xs ef (am_ej f j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. destruct e as [|fn locs args| | | | |]; simpl; try done.
    intros (Hlk & Hsf & Hla & Hll & Hreg & Hty & Hlast & HT & HN & HFL & HO & Hpath & HA & HN' & HU').
    refine (conj Hlk (conj Hsf (conj _ (conj _ (conj _ (conj Hty (conj _ (conj HT (conj _ (conj _ (conj _
      (conj _ (conj _ (conj _ _)))))))))))))).
    - by rewrite length_fmap.
    - by rewrite !length_fmap.
    - intros i k qi qk li lk Hqi Hqk Hli Hlk' Hq. rewrite list_lookup_fmap in Hli, Hlk'.
      apply fmap_Some in Hli as (li0 & Hli & ->). apply fmap_Some in Hlk' as (lk0 & Hlk' & ->). simpl.
      exact (Hreg i k qi qk li0 lk0 Hqi Hqk Hli Hlk' Hq).
    - by rewrite list_lookup_fmap, length_fmap, Hlast.
    - by apply am_locset_bij.
    - intros H. by apply HFL, (InFieldLinks_am_inv (f := f)).
    - exact (ObsAt_am (f := f) DD Θ A _ _ HO).
    - intros πc Hp Hne. destruct (Hpath πc Hp Hne) as (H1 & H2 & H3). refine (conj _ (conj _ _)).
      + intros H. apply H1. apply (InFieldLinks_am_inv (f := f)). exact H.
      + intros H. apply H2. apply (InSources_am_inv (f := f)). exact H.
      + intros Lx HLx. apply MkLoc_am_locset in HLx. rewrite <-(am_fg Lx), (H3 (g Lx) HLx). done.
    - by apply am_aenv_proper.
    - apply forall_am_loc. intros y. rewrite !am_locset_bij, HN'. simpl. split.
      + intros [Hy Hn]. split; [done|]. intros (π'' & Hp & Heq). apply Hn. exists π''. split; [done|].
        apply am_loc_inj. by rewrite Heq.
      + intros [Hy Hn]. split; [done|]. intros (π'' & Hp & ->). apply Hn. by exists π''.
    - by rewrite HU', am_locset_union, am_locset_singleton.
  Qed.
  Lemma Rule_Data_am τs Ls Ls' j : Rule_Data DD τs Ls Ls' j → Rule_Data DD τs (f <$> Ls) (f <$> Ls') (am_ej f j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. destruct e as [| |K l args| | | |]; simpl; try done.
    rewrite !length_fmap.
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20).
    conjs.
    - by rewrite H1.
    - done.
    - done.
    - done.
    - done.
    - done.
    - intros jj Hj1 Hj2. destruct (H7 jj Hj1 Hj2) as (aj & aj1 & τj & Ha & Ha1 & Hτ & HC).
      exists (f aj), (f aj1), τj. rewrite !lookup_cons_fmap, Ha, Ha1. conjs; [done|done|done|].
      rewrite am_cenv_bij', am_loc_g_MkLoc, HC. done.
    - intros Hp. destruct (H8 Hp) as (a0 & am & Ha0 & Ham & HC). exists (f a0), (f am).
      rewrite list_lookup_fmap, Ha0, lookup_cons_fmap, Ham. conjs; [done|done|].
      rewrite am_cenv_bij', am_loc_g_MkLoc, HC. done.
    - intros k Hk1 Hk2. destruct (H9 k Hk1 Hk2) as (ak & ak1 & Hak & Hak1 & HC). exists (f ak), (f ak1).
      rewrite !list_lookup_fmap, Hak, Hak1. conjs; [done|done|]. rewrite am_cenv_bij', am_loc_g_MkLoc, HC. done.
    - by apply am_locset_bij.
    - intros H. by apply H11, (InFieldLinks_am_inv (f := f)).
    - intros jj a Hj1 Hj2 Ha. rewrite list_lookup_fmap in Ha. apply fmap_Some in Ha as (a0 & Ha & ->).
      apply MkLoc_am_locset. rewrite am_gf. eauto.
    - intros π' Lx Hp Hne HLx. apply MkLoc_am_locset in HLx. destruct (H13 π' (g Lx) Hp Hne HLx) as [HL Hr].
      split; [by rewrite <-HL, am_fg|done].
    - intros Hp. destruct (H14 Hp) as (a & Ha & HO). exists (f a). rewrite list_lookup_fmap, Ha. split; [done|].
      exact (ObsAt_am (f := f) DD Θ A _ _ HO).
    - intros Hp. destruct (H15 Hp) as (a & Ha & HO & HN). exists (f a). rewrite lookup_cons_fmap, Ha. conjs.
      + done.
      + exact (ObsAt_am (f := f) DD Θ A _ _ HO).
      + apply MkLoc_am_locset. by rewrite am_gf.
    - intros jj Hj1 Hj2. apply MkLoc_am_locset. rewrite am_gf. eauto.
    - intros tt a Ha. rewrite list_lookup_fmap in Ha. apply fmap_Some in Ha as (a0 & Ha & ->).
      apply MkLoc_am_locset. rewrite am_gf. eauto.
    - exact (a_desc_am (f := f) DD Θ A _ _ _ _ H18).
    - apply forall_am_loc. intros y. rewrite !am_locset_bij, H19. split.
      + intros (Hy & Hne & Hall & Hnex). conjs.
        * done.
        * by apply am_loc_ne.
        * intros a Ha Heq. apply fmap_atoms_elem in Ha. apply (Hall (g a) Ha). apply am_loc_inj. rewrite Heq.
          unfold am_loc. simpl. by rewrite am_fg.
        * intros (K' & j' & π' & Hp & HK & Heq). apply Hnex. exists K', j', π'. conjs; [done|done|].
          apply am_loc_inj. by rewrite Heq.
      + intros (Hy & Hne & Hall & Hnex). conjs.
        * done.
        * intros Heq. apply Hne. by rewrite Heq.
        * intros a Ha Heq. apply (Hall (f a)); [by apply elem_of_list_fmap_1|by rewrite Heq].
        * intros (K' & j' & π' & Hp & HK & ->). apply Hnex. by exists K', j', π'.
    - apply forall_am_loc. intros y. rewrite !am_locset_bij, H20. split.
      + intros [(Hy & Hj & Hall)|Heq].
        * left. conjs.
          -- done.
          -- intros jj Hj1 Hj2 Heq. apply (Hj jj Hj1 Hj2). apply am_loc_inj. by rewrite Heq.
          -- intros a Ha Heq. apply fmap_atoms_elem in Ha. apply (Hall _ Ha). apply am_loc_inj. rewrite Heq.
             unfold am_loc. simpl. by rewrite am_fg.
        * right. by rewrite Heq.
      + intros [(Hy & Hj & Hall)|Heq].
        * left. conjs.
          -- done.
          -- intros jj Hj1 Hj2 Heq. apply (Hj jj Hj1 Hj2). by rewrite Heq.
          -- intros a Ha Heq. apply (Hall (f a)); [by apply elem_of_list_fmap_1|by rewrite Heq].
        * right. by apply am_loc_inj.
  Qed.

  Lemma Rule_Let_am j : Rule_Let j → Rule_Let (am_ej f j).
  Proof. destruct j as [Θ G Ω e t Ω']. by destruct e. Qed.

  Lemma binder_tys_am (bs : list (Var * LTy)) :
    (λ b : Var * LTy, lty_ty b.2) <$> (am_binder f <$> bs) = (λ b : Var * LTy, lty_ty b.2) <$> bs.
  Proof. rewrite <-list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma binder_atoms_am (bs : list (Var * LTy)) :
    (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> (am_binder f <$> bs) = f <$> ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs).
  Proof. rewrite <-!list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma binder_vars_am (bs : list (Var * LTy)) : fst <$> (am_binder f <$> bs) = fst <$> bs.
  Proof. rewrite <-list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma Rule_Pattern_am j : Rule_Pattern DD j → Rule_Pattern DD (am_pj f j).
  Proof.
    destruct j as [Θ s G Ω [K bs e] t Ω']. simpl. rewrite binder_tys_am, binder_atoms_am, binder_vars_am.
    intros (HC & HF & HND1 & HND2 & Hne & Hpos). conjs.
    - done.
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      exact (FreshCtx_am (f := f) _ _ _ (HF i b0 Hb)).
    - apply NoDup_fmap_2_strong; [|done]. intros a b _ _. apply f_inj.
    - done.
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      apply am_loc_ne. by apply (Hne i).
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      exact (Hpos i b0 Hb).
  Qed.

  Lemma pat_con_am pats : pat_con <$> List.map (am_pat f) pats = pat_con <$> pats.
  Proof. induction pats as [|[K bs e] pats IH]; [done|]. cbn [List.map]. by rewrite !fmap_cons, IH. Qed.

  Lemma Rule_Case_am s j : Rule_Case DD s j → Rule_Case DD (am_lty f s) (am_ej f j).
  Proof. destruct j as [Θ G Ω e t Ω']. destruct e; try done. unfold Rule_Case. simpl. by rewrite pat_con_am. Qed.

  Lemma Rule_Start_am j : Rule_Start DD j → Rule_Start DD (am_ej f j).
  Proof.
    destruct j as [Θ G Ω e t Ω']. destruct e as [| | | |l le e0| |]; try done. destruct le; try done. simpl.
    intros (Hpos & HO & HΘ & HF & HN & Hne). conjs.
    - done.
    - exact (ObsAt_am (f := f) DD Θ _ _ _ HO).
    - done.
    - exact (FreshCtx_am (f := f) _ _ _ HF).
    - by apply am_locset_nin.
    - by apply am_loc_ne.
  Qed.

  Lemma Rule_Tags_am τs L0 j : Rule_Tags DD τs L0 j → Rule_Tags DD τs (f L0) (am_ej f j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t Ω']. destruct e as [| | | |l le e0| |]; try done. destruct le; try done. simpl.
    intros (Hpos & HO & HN & (τρ & HT & HI & Hlen & HFC) & HCR & Hall & HF & HN' & Hne). conjs.
    - done.
    - exact (ObsAt_am (f := f) DD Θ _ _ _ HO).
    - by apply am_locset_bij.
    - exists τρ. conjs; [done|done|done|]. exact (FieldChain_am (f := f) DD C _ _ _ _ HFC).
    - exact (ChainRoot_am (f := f) C _ _ HCR).
    - intros κ π' Lx HP HLx. apply MkLoc_am_locset in HLx. destruct (Hall κ π' (g Lx) HP HLx) as [HL HK].
      split; [by rewrite <-HL, am_fg|done].
    - exact (FreshCtx_am (f := f) _ _ _ HF).
    - by apply am_locset_nin.
    - by apply am_loc_ne.
  Qed.

  Lemma Rule_Field_am j : Rule_Field DD j → Rule_Field DD (am_ej f j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t Ω']. destruct e as [| | | |l le e0| |]; try done. destruct le; try done. simpl.
    intros (Hpos & Hpos0 & HO & HN & HS & HU & HTF & HFC & HF & HN' & Hne). conjs.
    - done.
    - done.
    - exact (ObsAt_am (f := f) DD Θ _ _ _ HO).
    - by apply am_locset_bij.
    - by apply am_locset_bij.
    - by apply am_locset_bij.
    - done.
    - exact (FieldChain_am (f := f) DD C _ _ _ _ HFC).
    - exact (FreshCtx_am (f := f) _ _ _ HF).
    - by apply am_locset_nin.
    - by apply am_loc_ne.
  Qed.

  Lemma Rule_After_am j : Rule_After DD j → Rule_After DD (am_ej f j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t Ω']. destruct e as [| | | |l le e0| |]; try done. destruct le; try done. simpl.
    intros (Hpos & HO & HS & HT & HU & HNn & Hex & Hall & HF & HN' & Hne). conjs.
    - done.
    - exact (ObsAt_am (f := f) DD Θ _ _ _ HO).
    - by apply am_locset_bij.
    - done.
    - by apply am_locset_bij.
    - by apply am_locset_nin.
    - intros Hp. destruct (Hex Hp) as [Lx HLx]. exists (f Lx). apply MkLoc_am_locset. by rewrite am_gf.
    - intros πc Lx HP Hne' HLx. apply MkLoc_am_locset in HLx. exact (Hall πc (g Lx) HP Hne' HLx).
    - exact (FreshCtx_am (f := f) _ _ _ HF).
    - by apply am_locset_nin.
    - by apply am_loc_ne.
  Qed.

  Lemma Rule_LetRegion_am A2 U2 j :
    Rule_LetRegion A2 U2 j → Rule_LetRegion (am_aenv f A2) (am_locset f U2) (am_ej f j).
  Proof.
    destruct j as [Θ G Ω e t [A' N' U']]. destruct e; try done. simpl.
    intros (HΘ & HF & HR & HN & HU2 & HA & HU'). conjs.
    - done.
    - exact (FreshCtx_am (f := f) (NRegion R) G Ω HF).
    - done.
    - intros x Hx. apply am_locset_iff in Hx. exact (HN _ Hx).
    - intros x Hx. apply am_locset_iff in Hx. exact (HU2 _ Hx).
    - rewrite <-a_remove_am. by apply am_aenv_proper.
    - rewrite HU'. by apply am_locset_filter.
  Qed.
End rules.

(** ** Validity at a bijection *)

Section valid.
  Context {f g : Atom → Atom} `{!Cancel (=) f g, !Inj (=) (=) f} (DD : Decls) (FD : list FunDecl).

  Ltac prem H := rewrite tconcl_am; refine (ExpPrem_am (f := f) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H);
    try (intros ? <-; reflexivity); try apply AEnvEq_am; try apply AlCtxEq_am.

  Lemma IsExpOrPat_ExpPrem Θ PG PA PN PU e t PO c : ExpPrem Θ PG PA PN PU e t PO c → IsExpOrPat c.
  Proof. by intros (? & ? & ? & ? & ? & -> & _)%ExpPrem_inv. Qed.

  Lemma IsExpOrPat_PatPrem Θ s PG PA PN PU p t PO c : PatPrem Θ s PG PA PN PU p t PO c → IsExpOrPat c.
  Proof. by intros (? & ? & ? & ? & ? & -> & _)%PatPrem_inv. Qed.

  (** A seeded-set equation, renamed: [x ∈ N_c ↔ Φ(x)] at the image. *)
  Lemma seed_am (Nc : LocSet) (P : Loc → Prop) (Q : Loc → Prop) :
    (∀ x, x ∈ Nc ↔ P x) → (∀ y, P y ↔ Q (am_loc f y)) → ∀ x, x ∈ am_locset f Nc ↔ Q x.
  Proof. intros HN HPQ. apply forall_am_loc. intros y. by rewrite am_locset_bij, HN, HPQ. Qed.

  Theorem TValid_am t : TValid DD FD t → IsExpOrPat (tconcl t) → TValid DD FD (am_tree f t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hep.
    assert (IHk : ∀ k, k ∈ ks → TValid DD FD k → IsExpOrPat (tconcl k) → TValid DD FD (am_tree f k))
      by (rewrite Forall_forall in IH; eauto).
    rewrite am_tree_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      apply adequacy_Var in Hv as [Hr ->]. apply adequacy_Var. split; [by apply Rule_Var_am|done].
    - (* T-Concrete-Loc *)
      apply adequacy_ConcLoc in Hv as [Hr ->]. apply adequacy_ConcLoc. split; [by apply Rule_ConcLoc_am|done].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & G & Ω & fn & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). apply adequacy_App. conjs.
      + exact (Rule_App_am DD FD ts xs ef _ Hr).
      + by rewrite !length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hvi as (v0 & Hvi & ->). apply fmap_Some in Hk as (k0 & Hk & ->).
        destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|by eapply IsExpOrPat_ExpPrem].
        * exists a, (am_loc f l'). conjs; [done|by rewrite list_lookup_fmap, Hl'|]. prem Hp.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). apply adequacy_Data. conjs.
      + exact (Rule_Data_am DD τs Ls Ls' _ Hr).
      + by rewrite !length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hvi as (v0 & Hvi & ->). apply fmap_Some in Hk as (k0 & Hk & ->).
        destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & H1 & H2). conjs.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|].
          destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). by eapply IsExpOrPat_ExpPrem.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply IsExpOrPat_ExpPrem.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. prem Hp.
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists (f a). split; [rewrite list_lookup_fmap; cbn; by rewrite Ha|].
          prem Hp.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). apply adequacy_Let.
      exists (am_tree f k0), (am_tree f k1). conjs.
      + done.
      + apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem].
      + apply IHk; [by right; left|done|by eapply IsExpOrPat_ExpPrem].
      + prem H0.
      + prem H1. intros ? <-. unfold am_tyctx. cbn [ej_ty tc_G tc_S tc_C].
        by rewrite am_tenv_insert, am_locset_union, am_locset_singleton.
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Pattern. split.
      + exact (Rule_Pattern_am DD _ Hr).
      + exists (am_tree f k). conjs; [done|apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem]|].
        prem Hp. intros ? <-. unfold am_tyctx. cbn [pj_ty tc_G tc_S tc_C]. by rewrite am_bind_vars, am_bind_locs.
    - (* T-Case *)
      destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks). apply adequacy_Case. conjs.
      + exact (Rule_Case_am DD s _ Hr).
      + by rewrite length_fmap, length_map.
      + exists (am_tree f k0). rewrite list_lookup_fmap, Hk0. conjs; [done| |].
        * apply IHk; [by eapply elem_of_list_lookup_2|done|by eapply IsExpOrPat_ExpPrem].
        * prem H0.
      + intros i p k Hp Hk. rewrite list_lookup_map_std in Hp. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hp as (p0 & Hp & ->). apply fmap_Some in Hk as (k1 & Hk & ->).
        destruct (Hks i p0 k1 Hp Hk) as (Hv1 & H1). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|by eapply IsExpOrPat_PatPrem].
        * rewrite tconcl_am. refine (PatPrem_am (f := f) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1);
            try (intros ? <-; reflexivity); try apply AEnvEq_am; try apply AlCtxEq_am.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Start. split.
      + exact (Rule_Start_am DD _ Hr).
      + exists (am_tree f k). conjs; [done|apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem]|].
        prem Hp.
        * intros ? <-. unfold am_tyctx. cbn [ej_ty tc_G tc_S tc_C]. by rewrite am_cenv_insert.
        * intros Ac HA. exact (a_start_am (f := f) DD Θ A R _ _ HA).
        * intros Nc HN. apply (seed_am Nc _ _ HN). intros y. simpl. rewrite am_locset_bij.
          by setoid_rewrite am_loc_MkLoc_iff.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Tags. split.
      + exact (Rule_Tags_am DD τs L0 _ Hr).
      + exists (am_tree f k). conjs; [done|apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem]|].
        prem Hp.
        * intros ? <-. unfold am_tyctx. cbn [ej_ty tc_G tc_S tc_C]. by rewrite am_cenv_insert.
        * intros Ac HA. exact (a_desc_am (f := f) DD Θ A _ _ _ _ HA).
        * intros Nc HN. apply (seed_am Nc _ _ HN). intros y. simpl. rewrite am_locset_bij.
          by setoid_rewrite am_loc_MkLoc_iff.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Field. split.
      + exact (Rule_Field_am DD _ Hr).
      + exists (am_tree f k). conjs; [done|apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem]|].
        prem Hp.
        * intros ? <-. unfold am_tyctx. cbn [ej_ty tc_G tc_S tc_C]. by rewrite am_cenv_insert.
        * intros Ac HA. exact (a_point_am (f := f) DD Θ A _ _ _ _ HA).
        * intros ? <-. by rewrite am_locset_union, am_locset_singleton.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_After. split.
      + exact (Rule_After_am DD _ Hr).
      + exists (am_tree f k). conjs; [done|apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem]|].
        prem Hp.
        * intros ? <-. unfold am_tyctx. cbn [ej_ty tc_G tc_S tc_C]. by rewrite am_cenv_insert.
        * intros Ac HA. exact (a_desc_am (f := f) DD Θ A _ _ _ _ HA).
        * intros Nc HN. apply (seed_am Nc _ _ HN). intros y. simpl. rewrite am_locset_bij.
          by setoid_rewrite am_loc_MkLoc_iff.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_LetRegion. split.
      + exact (Rule_LetRegion_am A2 U2 _ Hr).
      + exists (am_tree f k). conjs; [done|apply IHk; [by left|done|by eapply IsExpOrPat_ExpPrem]|].
        prem Hp.
        * intros Ac HA. exact (a_insert_am (f := f) A R _ HA).
        * intros [Ao No Uo] (H1 & H2 & H3). simpl in *. subst. refine (conj _ (conj eq_refl eq_refl)).
          by apply am_aenv_proper.
    - (* T-FunctionDef: not an expression or clause judgment *)
      destruct Hs as (Nb & Θ & fd & ->). done.
    - (* T-Program *)
      destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End valid.

(** ** What the atom action keeps, at any atom map *)

Section shape.
  Context (f : Atom → Atom).

  Lemma label_at_am t p : label_at (am_tree f t) p = am_lab f <$> label_at t p.
  Proof. apply label_at_tmap. Qed.

  Lemma subtree_at_am t p : subtree_at (am_tree f t) p = am_tree f <$> subtree_at t p.
  Proof. apply subtree_at_tmap. Qed.

  (** Node addresses, hence child order: the same addresses. *)
  Lemma IsNode_am t p : IsNode (am_tree f t) p ↔ IsNode t p.
  Proof. unfold IsNode. rewrite subtree_at_am. destruct (subtree_at t p); simpl; split; by intros []; eexists. Qed.

  Lemma rule_name_am r : rule_name (am_rule f r) = rule_name r.
  Proof. by destruct r. Qed.

  Lemma judg_theta_am J : judg_theta (am_judg f J) = judg_theta J.
  Proof. by destruct J. Qed.

  Lemma child_role_am lab i : child_role (am_lab f lab) i = child_role lab i.
  Proof. destruct lab as [r J]. unfold child_role. destruct r; simpl; try done. by destruct J. Qed.

  Lemma role_at_am t p : role_at (am_tree f t) p = role_at t p.
  Proof.
    unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [j|]; [|done].
    rewrite label_at_am. destruct (label_at t _); simpl; [|done]. by rewrite child_role_am.
  Qed.

  Lemma case_clauses_am lab : case_clauses (am_lab f lab) = case_clauses lab.
  Proof.
    destruct lab as [r J]. unfold case_clauses. destruct r; simpl; try done.
    destruct J as [[Θ G Ω e t Ω']| | |]; simpl; try done. destruct e; simpl; try done. by rewrite length_map.
  Qed.

  Lemma ClauseComplete_am t : ClauseComplete (am_tree f t) ↔ ClauseComplete t.
  Proof.
    unfold ClauseComplete. split.
    - intros H p lab n Hl Hn. apply (H p (am_lab f lab) n); [by rewrite label_at_am, Hl|by rewrite case_clauses_am].
    - intros H p lab n Hl Hn. rewrite label_at_am in Hl. apply fmap_Some in Hl as (lab0 & Hl & ->).
      rewrite case_clauses_am in Hn. by apply (H p lab0 n).
  Qed.

  (** At every address: the same rule, the same [Θ], and the renamed
      label. *)
  Lemma node_am t p lab :
    label_at t p = Some lab →
    label_at (am_tree f t) p = Some (am_lab f lab) ∧
    rule_name (lrule (am_lab f lab)) = rule_name (lrule lab) ∧
    judg_theta (lconcl (am_lab f lab)) = judg_theta (lconcl lab).
  Proof. intros Hl. rewrite label_at_am, Hl. split; [done|]. split; [apply rule_name_am|apply judg_theta_am]. Qed.
End shape.

(** ** lem:rename-atom *)

Section rename.
  Context (DD : Decls) (FD : list FunDecl) (L Lf : Atom).

  (** [L_f] occurs at no node: every node's atoms are the root's
      (output-atom containment through the tree), and the root names no
      [L_f]. *)
  Lemma tree_fresh t :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → ¬ JIn (tconcl t) Lf →
    ∀ p lab a, label_at t p = Some lab → LabelOcc lab a → a ≠ Lf.
  Proof.
    intros Hv Hcc Hep Hf p lab a Hl Ha ->. destruct (tree_atoms t Hv Hcc Hep) as (_ & _ & Hs).
    exact (Hf (Hs p lab Lf Hl Ha)).
  Qed.

  (** Injectivity of the replacement on the derivation's support: it is
      not injective globally ([repl_not_injective]). *)
  Lemma repl_inj_support t :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → ¬ JIn (tconcl t) Lf →
    ∀ p1 p2 lab1 lab2 a b, label_at t p1 = Some lab1 → label_at t p2 = Some lab2 →
      LabelOcc lab1 a → LabelOcc lab2 b → repl L Lf a = repl L Lf b → a = b.
  Proof.
    intros Hv Hcc Hep Hf p1 p2 lab1 lab2 a b H1 H2 Ha Hb.
    apply repl_inj_off; [exact (tree_fresh t Hv Hcc Hep Hf p1 lab1 a H1 Ha)|exact (tree_fresh t Hv Hcc Hep Hf p2 lab2 b H2 Hb)].
  Qed.

  (** The replacement and the swap agree node for node. *)
  Lemma repl_swp_tree t :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → ¬ JIn (tconcl t) Lf →
    rtree_rel LabelEq (am_tree (swp L Lf) t) (am_tree (repl L Lf) t).
  Proof.
    intros Hv Hcc Hep Hf. apply am_tree_agree. intros p lab a Hl Ha. symmetry. apply repl_swp.
    exact (tree_fresh t Hv Hcc Hep Hf p lab a Hl Ha).
  Qed.

  (** A constraint environment none of whose keys names [L_f]: no key
      collides, and every key not naming [L_f] has its image looked up
      exactly. *)
  Lemma cenv_nocollide C : (∀ k le, C !! k = Some le → loc_atom k ≠ Lf) →
    ∀ k, is_Some (C !! k) → collides (repl L Lf) C k = false.
  Proof.
    intros HC k [le Hk]. destruct (collides _ C k) eqn:E; [|done]. exfalso.
    apply collides_spec in E as (k2 & v2 & Hk2 & Hne & Heq). apply Hne.
    destruct k as [a ρ], k2 as [a2 ρ2]. unfold am_loc in Heq. simpl in *. injection Heq as Ha ->.
    f_equal. apply repl_inj_off in Ha; [done|exact (HC _ _ Hk2)|exact (HC _ _ Hk)].
  Qed.

  Lemma cenv_exact C k : (∀ k le, C !! k = Some le → loc_atom k ≠ Lf) → loc_atom k ≠ Lf →
    am_cenv (repl L Lf) C !! am_loc (repl L Lf) k = am_le (repl L Lf) <$> C !! k.
  Proof.
    intros HC Hk. apply am_cenv_inj. intros k2 [le Hk2] Heq.
    destruct k as [a ρ], k2 as [a2 ρ2]. unfold am_loc in Heq. simpl in *. injection Heq as Ha ->.
    f_equal. apply repl_inj_off in Ha; [done|exact (HC _ _ Hk2)|done].
  Qed.

  (** The constraint environment of an expression or clause node. *)
  Definition node_cenv (lab : TLabel) : option CEnv :=
    match lconcl lab with JExp j => Some (tc_C (ej_ty j)) | JPat j => Some (tc_C (pj_ty j)) | _ => None end.

  (** At every node, expression or clause: no key names [L_f], so no key
      collides and lookup is exact at every key not naming [L_f]. *)
  Lemma node_cenv_exact t p lab C :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → ¬ JIn (tconcl t) Lf →
    label_at t p = Some lab → node_cenv lab = Some C →
    (∀ k, is_Some (C !! k) → collides (repl L Lf) C k = false) ∧
    (∀ k, loc_atom k ≠ Lf → am_cenv (repl L Lf) C !! am_loc (repl L Lf) k = am_le (repl L Lf) <$> C !! k).
  Proof.
    intros Hv Hcc Hep Hf Hl HC.
    assert (Hkeys : ∀ k le, C !! k = Some le → loc_atom k ≠ Lf).
    { intros k le Hk. apply (tree_fresh t Hv Hcc Hep Hf p lab); [done|]. left. unfold node_cenv in HC.
      destruct (lconcl lab) as [j|j| |]; try discriminate; injection HC as <-; simpl.
      - right. right. right. left. by eapply cenv_key_atom.
      - right. left. right. right. left. by eapply cenv_key_atom. }
    split; [by apply cenv_nocollide|]. intros k Hk. by apply cenv_exact.
  Qed.

  (** The general form: an expression or clause root. *)
  Theorem rename_tree t :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → ¬ JIn (tconcl t) Lf →
    TValid DD FD (am_tree (repl L Lf) t) ∧ ClauseComplete (am_tree (repl L Lf) t) ∧
    tconcl (am_tree (repl L Lf) t) = am_judg (repl L Lf) (tconcl t).
  Proof.
    intros Hv Hcc Hep Hf. split_and!.
    - eapply TValid_proper; [by apply repl_swp_tree|]. apply (TValid_am (f := swp L Lf) (g := swp L Lf)); done.
    - by apply ClauseComplete_am.
    - apply tconcl_am.
  Qed.

  (** lem:rename-atom with the textual renaming of the subject: [L_f]
      occurs in none of [e, Γ, Σ, C, A, N, U]. The binder hypothesis is
      not needed here. *)
  Theorem lem_rename_atom_textual t Θ G Ω e τ̂ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    NAtom Lf ∉ expr_names e → ¬ StaticOcc G Ω (NAtom Lf) →
    TValid DD FD (am_tree (repl L Lf) t) ∧ ClauseComplete (am_tree (repl L Lf) t) ∧
    tconcl (am_tree (repl L Lf) t) =
      JExp (MkEJ Θ (am_tyctx (repl L Lf) G) (am_alctx (repl L Lf) Ω) (am_expr (repl L Lf) e)
              (am_lty (repl L Lf) τ̂) (am_alctx (repl L Lf) Ω')).
  Proof.
    intros Hv Hcc Hc He HS. destruct (rename_tree t Hv Hcc) as (H1 & H2 & H3).
    - by rewrite Hc.
    - rewrite Hc. simpl. by intros [?|?].
    - split_and!; [done|done|]. by rewrite H3, Hc.
  Qed.

  (** lem:rename-atom as the source states it: [L_f] occurs in none of
      [e, Γ, Σ, C, A, N, U], and no binder of [e] binds [L]. Occurrence in
      [A] is [AEnvOcc], the reading the rules' own freshness premises use:
      it counts every entry of a family representative, including entries
      off [paths(τ_R)]. Under the
      binder hypothesis the subject's renaming is the lexical one of
      D-LetLoc-* and the textual one alike. *)
  Theorem lem_rename_atom t Θ G Ω e τ̂ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    NAtom Lf ∉ expr_names e → ¬ StaticOcc G Ω (NAtom Lf) → NAtom L ∉ expr_binders e →
    TValid DD FD (am_tree (repl L Lf) t) ∧ ClauseComplete (am_tree (repl L Lf) t) ∧
    tconcl (am_tree (repl L Lf) t) =
      JExp (MkEJ Θ (am_tyctx (repl L Lf) G) (am_alctx (repl L Lf) Ω) (atom_rename L Lf e)
              (am_lty (repl L Lf) τ̂) (am_alctx (repl L Lf) Ω')) ∧
    atom_rename L Lf e = am_expr (repl L Lf) e.
  Proof.
    intros Hv Hcc Hc He HS Hb. pose proof (atom_rename_textual L Lf e Hb) as Hlex.
    destruct (lem_rename_atom_textual t Θ G Ω e τ̂ Ω' Hv Hcc Hc He HS) as (H1 & H2 & H3).
    split_and!; [done|done| |done]. by rewrite H3, Hlex.
  Qed.

  (** The clause judgment (T-Pattern's), used by lem:mustagree-rename:
      [L_f] occurs in none of the clause, its inputs, and the scrutinee's
      located type. *)
  Theorem rename_atom_pat t Θ s G Ω p τ̂ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JPat (MkPJ Θ s G Ω p τ̂ Ω') →
    NAtom Lf ∉ pat_names p → ¬ StaticOcc G Ω (NAtom Lf) → NAtom Lf ∉ lty_names s →
    TValid DD FD (am_tree (repl L Lf) t) ∧ ClauseComplete (am_tree (repl L Lf) t) ∧
    tconcl (am_tree (repl L Lf) t) = JPat (am_pj (repl L Lf) (MkPJ Θ s G Ω p τ̂ Ω')).
  Proof.
    intros Hv Hcc Hc Hp HS Hs. destruct (rename_tree t Hv Hcc) as (H1 & H2 & H3).
    - by rewrite Hc.
    - rewrite Hc. simpl. by intros [?|[?|?]].
    - split_and!; [done|done|]. by rewrite H3, Hc.
  Qed.

  (** The identity case [L = L_f] is permitted: the hypotheses then say
      [L] occurs nowhere at the root, and the replacement fixes every
      atom. *)
  Lemma repl_identity_case a : repl L L a = a.
  Proof. apply repl_id. Qed.
End rename.
