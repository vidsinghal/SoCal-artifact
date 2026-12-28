(** * lem:subst-loc on typing trees

    The single-root substitution [σ = L^R ↦ L'^{R'.π'}] acts on a typing
    tree node by node ([sl_tree]): every judgment rewritten, each node at
    its own [Θ], the rule data rewritten with it. Each rule is checked
    against its premises read through [σ] ([Rule_X_sl], [TValid_sl]).

    [σ] is not injective. At a node whose judgment names neither [R'] nor,
    unless [L' = L], the atom [L'] ([FreeJ]), every location the node
    reads is supported ([Sp]), and [σ] is injective there: the
    memberships, non-memberships and set differences the rules form carry
    over, and the constraint environment's image has no collision.
    [FreeJ] at every node is derived from the root's hypotheses
    ([tree_regions_j], [tree_atoms]); it is not assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Results.OutputAtoms RegionMap Results.RegionMap Subst Results.Subst
  KeyImage Results.KeyImage Decide LocAction Results.LocAction Results.RegionSupport Results.RegionSupportJ.

Section one.
  Context (L : Atom) (R : Region) (L' : Atom) (R' : Region) (π' : Path).

  Local Notation σ := (sl_sigma L R L' R' π').
  Local Notation lsl := (ls_loc σ).
  Local Notation sa := (sl_atom L R L').
  Local Notation sp := (sl_pos R R' π').
  Local Notation slS := (sl_locset L R L' R' π').
  Local Notation slA := (sl_aenv L R L' R' π').
  Local Notation slC := (sl_cenv L R L' R' π').
  Local Notation slT := (sl_tenv L R L' R' π').
  Local Notation slG := (sl_tyctx L R L' R' π').
  Local Notation slO := (sl_alctx L R L' R' π').
  Local Notation Sp := (Sp L R L' R').

  (** ** Supported judgments *)

  (** A judgment that names neither [R'] nor, unless [L' = L], the atom
      [L']. *)
  Definition FreeJ (J : Judg) : Prop := ¬ JNOcc J (NRegion R') ∧ (L' = L ∨ ¬ JNOcc J (NAtom L')).

  Lemma FreeJ_loc J l : FreeJ J → (∀ n, n ∈ loc_names l → JNOcc J n) → Sp l.
  Proof. intros [HR HL] Hl. by apply (Sp_from L R L' R' (JNOcc J)). Qed.

  Section exp.
    Context (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (e : Expr) (t : LTy) (Ω' : AlCtx).
    Context (HF : FreeJ (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω'))).

    Lemma FJ_e l : (∀ n, n ∈ loc_names l → n ∈ expr_names e) → Sp l.
    Proof. intros H. apply (FreeJ_loc _ _ HF). intros n Hn. left. by apply H. Qed.

    Lemma FJ_static l : (∀ n, n ∈ loc_names l → StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n) → Sp l.
    Proof. intros H. apply (FreeJ_loc _ _ HF). intros n Hn. right; left. by apply H. Qed.

    Lemma FJ_Σ x : x ∈ Σ → Sp x.
    Proof. intros Hx. apply FJ_static. intros n Hn. right; left. simpl. apply elem_of_locset_names. by exists x. Qed.
    Lemma FJ_N x : x ∈ N → Sp x.
    Proof. intros Hx. apply FJ_static. intros n Hn. do 4 right. left. simpl. apply elem_of_locset_names. by exists x. Qed.
    Lemma FJ_U x : x ∈ U → Sp x.
    Proof. intros Hx. apply FJ_static. intros n Hn. do 5 right. simpl. apply elem_of_locset_names. by exists x. Qed.
    Lemma FJ_Γ x s : Γ !! x = Some s → Sp (lty_loc s).
    Proof.
      intros Hx. apply FJ_static. intros n Hn. left. simpl. apply elem_of_tenv_names. exists x, s. by split; [|right].
    Qed.
    Lemma FJ_C : CSp L R L' R' C.
    Proof.
      intros k v Hk. split.
      - apply FJ_static. intros n Hn. right; right; left. simpl. apply elem_of_cenv_names. exists k, v. by split; [|left].
      - intros s0 Hs0. apply FJ_static. intros n Hn. right; right; left. simpl. apply elem_of_cenv_names.
        exists k, v. split; [done|right]. eapply locexpr_locs; [by left|done].
    Qed.
    Lemma FJ_t : Sp (lty_loc t).
    Proof. apply (FreeJ_loc _ _ HF). intros n Hn. right; right; left. done. Qed.
    Lemma FJ_N' x : x ∈ ac_N Ω' → Sp x.
    Proof. intros Hx. apply (FreeJ_loc _ _ HF). intros n Hn. do 3 right. right; left. apply elem_of_locset_names. by exists x. Qed.
    Lemma FJ_U' x : x ∈ ac_U Ω' → Sp x.
    Proof. intros Hx. apply (FreeJ_loc _ _ HF). intros n Hn. do 3 right. right; right. apply elem_of_locset_names. by exists x. Qed.
    Lemma FJ_R' : ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion R').
    Proof. intros H. apply (proj1 HF). by right; left. Qed.
    Lemma FJ_L' : L' = L ∨ ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom L').
    Proof. destruct (proj2 HF) as [H|H]; [by left|right]. intros Hs. apply H. by right; left. Qed.
    Lemma FJ_AR' : A !! R' = None.
    Proof.
      destruct (A !! R') as [s|] eqn:E; [|done]. exfalso. apply FJ_R'. do 3 right. left. exists R', s. split; [done|by left].
    Qed.
  End exp.

  Section pat.
    Context (Θ : Theta) (s : LTy) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (p : Pat) (t : LTy) (Ω' : AlCtx).
    Context (HF : FreeJ (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) p t Ω'))).

    Lemma FJp_p l : (∀ n, n ∈ loc_names l → n ∈ pat_names p) → Sp l.
    Proof. intros H. apply (FreeJ_loc _ _ HF). intros n Hn. left. by apply H. Qed.
    Lemma FJp_t : Sp (lty_loc t).
    Proof. apply (FreeJ_loc _ _ HF). intros n Hn. do 3 right. by left. Qed.
    Lemma FJp_R' : ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion R').
    Proof. intros H. apply (proj1 HF). by right; left. Qed.
    Lemma FJp_L' : L' = L ∨ ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom L').
    Proof. destruct (proj2 HF) as [H|H]; [by left|right]. intros Hs. apply H. by right; left. Qed.
  End pat.

  (** ** Premises *)

  Lemma ExpPrem_sl Θ PG PA PN PU e t PO PG' PA' PN' PU' PO' c :
    ExpPrem Θ PG PA PN PU e t PO c →
    (∀ G A N U O, c = JExp (MkEJ Θ G (MkAlCtx A N U) e t O) → PG G → PA A → PN N → PU U → PO O →
       PG' (slG G) ∧ PA' (slA A) ∧ PN' (slS N) ∧ PU' (slS U) ∧ PO' (slO O)) →
    ExpPrem Θ PG' PA' PN' PU' (ls_expr σ e) (ls_lty σ t) PO' (sl_judg L R L' R' π' c).
  Proof.
    intros (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%ExpPrem_inv H.
    destruct (H G A N U O eq_refl H1 H2 H3 H4 H5) as (? & ? & ? & ? & ?). by apply ExpPrem_intro.
  Qed.

  Lemma PatPrem_sl Θ s PG PA PN PU p t PO PG' PA' PN' PU' PO' c :
    PatPrem Θ s PG PA PN PU p t PO c →
    (∀ G A N U O, c = JPat (MkPJ Θ s G (MkAlCtx A N U) p t O) → PG G → PA A → PN N → PU U → PO O →
       PG' (slG G) ∧ PA' (slA A) ∧ PN' (slS N) ∧ PU' (slS U) ∧ PO' (slO O)) →
    PatPrem Θ (ls_lty σ s) PG' PA' PN' PU' (ls_pat σ p) (ls_lty σ t) PO' (sl_judg L R L' R' π' c).
  Proof.
    intros (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%PatPrem_inv H.
    destruct (H G A N U O eq_refl H1 H2 H3 H4 H5) as (? & ? & ? & ? & ?). by apply PatPrem_intro.
  Qed.

  (** ** The rules *)

  Context (HRR : R ≠ R').

  Section rules.
    Context (DD : Decls) (FD : list FunDecl) (Θ : Theta) (τR τR' : Ty).
    Context (HΘR : Θ !! R = Some τR) (HΘR' : Θ !! R' = Some τR') (HTA : TypeAt DD τR' π' τR).

    Local Notation TyAt_sl := (TyAt_sl R R' π' DD Θ τR τR' HΘR HΘR' HTA).
    Local Notation PathsAt_sl := (PathsAt_sl R R' π' DD Θ τR τR' HΘR HΘR' HTA).

    Lemma lty_loc_sl t : lty_loc (ls_lty σ t) = lsl (lty_loc t).
    Proof. done. Qed.

    Lemma Rule_Var_sl G Ω e t Ω' : Rule_Var DD (MkEJ Θ G Ω e t Ω') → Rule_Var DD (sl_ej L R L' R' π' (MkEJ Θ G Ω e t Ω')).
    Proof.
      destruct G as [Γ Σ C]. destruct e as [[x|l]| | | | | |]; try done. simpl.
      intros (Hx & HS & HT & HΩ). split_and!.
      - unfold sl_tenv. by rewrite lookup_fmap, Hx.
      - by apply sl_locset_elem.
      - rewrite lsl_pos. by apply TyAt_sl.
      - by apply sl_alctx_proper.
    Qed.

    Lemma Rule_ConcLoc_sl G Ω e t Ω' :
      Rule_ConcLoc DD (MkEJ Θ G Ω e t Ω') → Rule_ConcLoc DD (sl_ej L R L' R' π' (MkEJ Θ G Ω e t Ω')).
    Proof.
      destruct G as [Γ Σ C]. destruct e as [[x|l]| | | | | |]; try done. simpl.
      intros (Hl & HS & HT & HΩ). split_and!.
      - by rewrite Hl.
      - by apply sl_locset_elem.
      - rewrite lsl_pos. by apply TyAt_sl.
      - by apply sl_alctx_proper.
    Qed.

    Lemma Rule_App_sl ts xs ef Γ Σ C A N U e t Ω' f :
      FreeJ (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')) → A !! R = Some (Started f) →
      Rule_App DD FD ts xs ef (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') →
      Rule_App DD FD ts xs ef (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')).
    Proof.
      intros HF HA. destruct Ω' as [A' N' U']. destruct e as [|fn locs args| | | | |]; try done. simpl.
      pose proof (FJ_t _ _ _ _ _ _ _ _ _ _ HF) as Hspt. pose proof (FJ_AR' _ _ _ _ _ _ _ _ _ _ HF) as HAR'.
      pose proof (FJ_C _ _ _ _ _ _ _ _ _ _ HF) as HC.
      intros (HFL & HSF & Hla & Hll & Hcons & Hty & Hout & HT & HN & HFl & HO & Hall & HA' & HN' & HU').
      set (o := lty_loc t). set (ρ := loc_pos o). set (a := loc_atom o).
      assert (Hreg : pos_region ρ ≠ R') by apply Hspt.
      assert (Hext : ∀ πc, lsl (MkLoc a (pos_extend ρ πc)) = MkLoc (loc_atom (lsl o)) (pos_extend (loc_pos (lsl o)) πc)).
      { intros πc. by rewrite lsl_extend, lsl_atom, lsl_pos. }
      assert (Hspe : ∀ πc, Sp (MkLoc a (pos_extend ρ πc))) by (intros πc; split; apply Hspt).
      split_and!.
      - done.
      - done.
      - by rewrite length_fmap.
      - by rewrite !length_fmap.
      - intros i k qi qk li lk Hqi Hqk Hli Hlk Hq. rewrite list_lookup_fmap in Hli, Hlk.
        apply fmap_Some in Hli as (li0 & Hli & ->). apply fmap_Some in Hlk as (lk0 & Hlk & ->).
        rewrite !lsl_pos. f_equal. by apply (Hcons i k qi qk).
      - done.
      - rewrite list_lookup_fmap, length_fmap, Hout. done.
      - rewrite lsl_pos. by apply TyAt_sl.
      - by apply sl_locset_elem.
      - rewrite InFieldLinks_sl; [done|done|done|done].
      - rewrite lsl_pos. exact (ObsAt_sl L R L' R' π' DD Θ τR τR' HΘR HΘR' HTA A f HA ρ (OLoc o) Hreg HO).
      - intros πc Hp Hne. destruct (Hall πc Hp Hne) as (H1 & H2 & H3). split_and!.
        + rewrite <-Hext, InFieldLinks_sl; [done|done|done|done].
        + rewrite <-Hext, InSources_sl; [done|done|done|done].
        + intros Lx HLx. apply sl_locset_inv in HLx as (y & Hy & HyN).
          pose proof (FJ_N _ _ _ _ _ _ _ _ _ _ HF y HyN) as Hspy.
          assert (Hpy : loc_pos y = pos_extend ρ πc).
          { apply (sp_inj R R' π' HRR); [apply Hspy|apply Hspe|]. rewrite <-(lsl_pos L R L' R' π' y), <-Hy. simpl.
            rewrite sp_extend. by rewrite lsl_pos. }
          assert (Hay : loc_atom y = a) by (apply (H3 (loc_atom y)); destruct y; simpl in *; by subst).
          assert (Hlx : Lx = loc_atom (lsl y)) by (by rewrite <-Hy).
          rewrite Hlx, !lsl_atom, Hpy, Hay. done.
      - by apply sl_aenv_proper.
      - intros x. split.
        + intros (y & -> & Hy)%sl_locset_inv. apply HN' in Hy as [HyN Hny]. split; [by apply sl_locset_elem|].
          intros (π'' & Hp & Heq). apply Hny. exists π''. split; [done|]. apply (lsl_inj L R L' R' π' HRR); [exact (FJ_N _ _ _ _ _ _ _ _ _ _ HF y HyN)|apply Hspe|].
          by rewrite Heq, <-Hext.
        + intros [(y & -> & HyN)%sl_locset_inv Hny]. apply sl_locset_elem, HN'. split; [done|].
          intros (π'' & Hp & ->). apply Hny. exists π''. split; [done|]. by rewrite Hext.
      - by rewrite HU', sl_locset_union, sl_locset_singleton.
    Qed.

    (** Support depends only on a location's region and atom. *)
    Lemma Sp_pos a ρ1 ρ2 : Sp (MkLoc a ρ1) → pos_region ρ1 = pos_region ρ2 → Sp (MkLoc a ρ2).
    Proof. intros [H1 H2] He. split; simpl in *; by rewrite <-He. Qed.

    (** The update at a node's own position, at [R] or at another region
        off [R']. *)
    Lemma a_desc_sl_at A f ρ L0 A1 :
      A !! R = Some (Started f) → A !! R' = None → pos_region ρ ≠ R' →
      opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L0) (Some A1) →
      opt_rel AEnvEq (a_desc DD Θ (slA A) (pos_region (sp ρ)) (pos_path (sp ρ)) (sa (pos_region ρ) L0)) (Some (slA A1)).
    Proof.
      intros HA HA' Hr. destruct ρ as [R0 π]. simpl. destruct (decide (R0 = R)) as [->|Hne].
      - rewrite sp_R. simpl. by apply (a_desc_sl_R L R L' R' π' HRR DD Θ τR τR' HΘR HΘR' HTA A f HA HA').
      - rewrite sp_other by done. simpl. rewrite sa_other by done. by apply a_desc_sl_other.
    Qed.

    Lemma a_point_sl_at A f ρ L0 A1 :
      A !! R = Some (Started f) → A !! R' = None → pos_region ρ ≠ R' →
      opt_rel AEnvEq (a_point DD Θ A (pos_region ρ) (pos_path ρ) L0) (Some A1) →
      opt_rel AEnvEq (a_point DD Θ (slA A) (pos_region (sp ρ)) (pos_path (sp ρ)) (sa (pos_region ρ) L0)) (Some (slA A1)).
    Proof.
      intros HA HA' Hr. destruct ρ as [R0 π]. simpl. destruct (decide (R0 = R)) as [->|Hne].
      - rewrite sp_R. simpl. by apply (a_point_sl_R L R L' R' π' HRR DD Θ τR τR' HΘR HΘR' HTA A f HA HA').
      - rewrite sp_other by done. simpl. rewrite sa_other by done. by apply a_point_sl_other.
    Qed.

    Lemma ObsAt_loc A f a ρ : A !! R = Some (Started f) → pos_region ρ ≠ R' →
      ObsAt DD Θ A ρ (OLoc (MkLoc a ρ)) → ObsAt DD Θ (slA A) (sp ρ) (OLoc (MkLoc (sa (pos_region ρ) a) (sp ρ))).
    Proof.
      intros HA Hr H. rewrite <-lsl_MkLoc. exact (ObsAt_sl L R L' R' π' DD Θ τR τR' HΘR HΘR' HTA A f HA ρ _ Hr H).
    Qed.

    Lemma Rule_Data_sl τs Ls Ls' Γ Σ C A N U e t Ω' f :
      FreeJ (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')) → A !! R = Some (Started f) →
      Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') →
      Rule_Data DD τs (sl_atom_o L R L' (data_region (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω'))) <$> Ls)
        (sl_atom_o L R L' (data_region (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω'))) <$> Ls')
        (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')).
    Proof.
      intros HF HA. destruct Ω' as [A' N' U']. destruct e as [| |K l args| | | |]; try done. simpl.
      pose proof (FJ_AR' _ _ _ _ _ _ _ _ _ _ HF) as HAR'. pose proof (FJ_C _ _ _ _ _ _ _ _ _ _ HF) as HC.
      set (ρ := loc_pos l). set (r := pos_region ρ). set (L0 := loc_atom l).
      assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ HF); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
      assert (Hr : r ≠ R') by apply Hspl.
      assert (HM : ∀ a ρ1, pos_region ρ1 = r → lsl (MkLoc a ρ1) = MkLoc (sa r a) (sp ρ1)).
      { intros a ρ1 H1. rewrite lsl_MkLoc. by rewrite H1. }
      assert (Hl' : lsl l = MkLoc (sa r L0) (sp ρ)) by (destruct l; apply HM; done).
      assert (HMe : ∀ a π, lsl (MkLoc a (pos_extend ρ π)) = MkLoc (sa r a) (pos_extend (sp ρ) π)) by (intros; apply lsl_extend).
      assert (HspL0 : ∀ ρ1, pos_region ρ1 = r → Sp (MkLoc L0 ρ1)) by (intros ρ1 H1; destruct l; by eapply Sp_pos).
      intros (Hl & HIn & HT & Hla & HLs & HLs' & Hfld & Htag & Haft & HN & HFl & HLsN & Hpth & HO1 & HO2 & HLU & HLsU &
        HA' & HN' & HU').
      rewrite Hl'. cbn [loc_pos loc_atom]. change (sl_atom_o L R L' (Some r)) with (sa r).
      set (m := num_factored τs (lty_ty t)) in *.
      assert (HspN : ∀ x, x ∈ N → Sp x) by (intros x; apply (FJ_N _ _ _ _ _ _ _ _ _ _ HF)).
      assert (HspU : ∀ x, x ∈ U → Sp x) by (intros x; apply (FJ_U _ _ _ _ _ _ _ _ _ _ HF)).
      assert (HLsSp : ∀ a, a ∈ Ls → Sp (MkLoc a ρ)).
      { intros a (k & Hk)%elem_of_list_lookup. apply HspN, (HLsN (S k) a); [lia| |by rewrite Nat.sub_1_r].
        rewrite <-HLs. apply lookup_lt_Some in Hk. lia. }
      assert (HLs'Sp : ∀ a, a ∈ Ls' → Sp (MkLoc a ρ)) by (intros a (k & Hk)%elem_of_list_lookup; by eapply HspU, HLsU).
      assert (Hcons : sa r L0 :: (sa r <$> Ls) = sa r <$> (L0 :: Ls)) by done.
      split_and!.
      - by rewrite Hl, Hl'.
      - done.
      - by apply TyAt_sl.
      - by rewrite length_fmap.
      - by rewrite length_fmap.
      - by rewrite !length_fmap.
      - intros jj H1 H2. destruct (Hfld jj H1 H2) as (aj & aj1 & τj & Haj & Haj1 & Hτj & Hc).
        exists (sa r aj), (sa r aj1), τj. rewrite Hcons, !list_lookup_fmap, Haj, Haj1. split_and!; [done|done|done|].
        rewrite <-(HM aj ρ eq_refl), sl_cenv_lookup; [|done|done|by eapply CSp_key]. rewrite Hc. simpl. unfold ls_lty. simpl.
        by rewrite (HM aj1 ρ eq_refl), HMe.
      - intros Hp. rewrite length_fmap in Hp. destruct (Htag Hp) as (a0 & am & Ha0 & Ham & Hc).
        exists (sa r a0), (sa r am). rewrite Hcons, !list_lookup_fmap, Ha0, Ham. split_and!; [done|done|].
        rewrite <-(HM a0 ρ eq_refl), sl_cenv_lookup; [|done|done|by eapply CSp_key]. rewrite Hc. simpl.
        by rewrite (HM am ρ eq_refl).
      - intros k H1 H2. rewrite length_fmap in H2. destruct (Haft k H1 H2) as (ak & ak1 & Hak & Hak1 & Hc).
        exists (sa r ak), (sa r ak1). rewrite !list_lookup_fmap, Hak, Hak1. split_and!; [done|done|].
        rewrite <-(HM ak ρ eq_refl), sl_cenv_lookup; [|done|done|by eapply CSp_key]. rewrite Hc. simpl. unfold ls_lty. simpl.
        by rewrite (HM ak1 ρ eq_refl).
      - rewrite <-Hl'. by apply sl_locset_elem.
      - rewrite <-Hl', InFieldLinks_sl; [done|done|done|done].
      - intros jj a H1 H2 Ha. rewrite list_lookup_fmap in Ha. apply fmap_Some in Ha as (a0 & Ha0 & ->).
        rewrite <-(HM a0 ρ eq_refl). apply sl_locset_elem. by apply (HLsN jj a0).
      - intros π1 Lx Hp Hne HLx. apply sl_locset_inv in HLx as (y & Hy & HyN).
        assert (Hpy : loc_pos y = pos_extend ρ π1).
        { apply (sp_inj R R' π' HRR); [apply (HspN y HyN)|apply Hr|]. rewrite <-(lsl_pos L R L' R' π' y), <-Hy. simpl.
          by rewrite sp_extend. }
        destruct (Hpth π1 (loc_atom y) Hp Hne) as [Hay Hk]; [destruct y; simpl in *; by subst|].
        split; [|done]. assert (Hlx : Lx = loc_atom (lsl y)) by (by rewrite <-Hy). by rewrite Hlx, lsl_atom, Hpy, Hay.
      - intros Hp. rewrite length_fmap in Hp. destruct (HO1 Hp) as (a & Ha & HO). exists (sa r a).
        rewrite length_fmap, list_lookup_fmap, Ha. split; [done|]. by apply (ObsAt_loc A f).
      - intros Hp. rewrite length_fmap in Hp. destruct (HO2 Hp) as (a & Ha & HO & HaN). exists (sa r a).
        rewrite Hcons, list_lookup_fmap, Ha. split_and!; [done|by apply (ObsAt_loc A f)|].
        rewrite <-(HM a ρ eq_refl). by apply sl_locset_elem.
      - intros jj H1 H2. rewrite <-HMe. apply sl_locset_elem. by apply HLU.
      - intros tt a Ha. rewrite list_lookup_fmap in Ha. apply fmap_Some in Ha as (a0 & Ha0 & ->).
        rewrite <-(HM a0 ρ eq_refl). apply sl_locset_elem. by apply (HLsU tt).
      - exact (a_desc_sl_at A f ρ L0 A' HA HAR' Hr HA').
      - intros x. split.
        + intros (y & -> & Hy)%sl_locset_inv. apply HN' in Hy as (HyN & Hyl & HyLs & Hyp).
          assert (Hspy : Sp y) by by apply HspN.
          split_and!.
          * by apply sl_locset_elem.
          * rewrite <-Hl'. intros Heq. by apply Hyl, (lsl_inj L R L' R' π' HRR).
          * intros a' (a & -> & Ha)%elem_of_list_fmap Heq. rewrite <-(HM a ρ eq_refl) in Heq.
            apply (HyLs a Ha). apply (lsl_inj L R L' R' π' HRR); [done|by apply HLsSp|done].
          * intros (K' & j' & π1 & Hp & HK & Heq). apply Hyp. exists K', j', π1. split_and!; [done|done|].
            apply (lsl_inj L R L' R' π' HRR); [done|by apply HspL0|]. by rewrite Heq, HMe.
        + intros (Hx & Hxl & HxLs & Hxp). apply sl_locset_inv in Hx as (y & -> & HyN). apply sl_locset_elem, HN'.
          split_and!.
          * done.
          * intros ->. by apply Hxl.
          * intros a Ha ->. apply (HxLs (sa r a)); [apply elem_of_list_fmap; by exists a|]. by rewrite HM.
          * intros (K' & j' & π1 & Hp & HK & ->). apply Hxp. exists K', j', π1. split_and!; [done|done|].
            by rewrite HMe.
      - intros x. split.
        + intros (y & -> & Hy)%sl_locset_inv. apply HU' in Hy as [(HyU & Hyj & HyLs)| ->]; [left|by right].
          assert (Hspy : Sp y) by by apply HspU.
          split_and!.
          * by apply sl_locset_elem.
          * intros jj H1 H2 Heq. apply (Hyj jj H1 H2). apply (lsl_inj L R L' R' π' HRR); [done|by apply HspL0|].
            by rewrite Heq, HMe.
          * intros a' (a & -> & Ha)%elem_of_list_fmap Heq. rewrite <-(HM a ρ eq_refl) in Heq.
            apply (HyLs a Ha). apply (lsl_inj L R L' R' π' HRR); [done|by apply HLs'Sp|done].
        + intros [(Hx & Hxj & HxLs)| ->].
          * apply sl_locset_inv in Hx as (y & -> & HyU). apply sl_locset_elem, HU'. left. split_and!.
            -- done.
            -- intros jj H1 H2 ->. apply (Hxj jj H1 H2). by rewrite HMe.
            -- intros a Ha ->. apply (HxLs (sa r a)); [apply elem_of_list_fmap; by exists a|]. by rewrite HM.
          * rewrite <-Hl'. apply sl_locset_elem, HU'. by right.
    Qed.

    Lemma ChainRoot_Sp C l r : CSp L R L' R' C → Sp l → ChainRoot C l r → Sp r.
    Proof.
      intros HC Hl H. induction H as [l Hn|l l' K k t r Hc Hp _ IH]; [done|]. apply IH. by apply (proj2 (HC _ _ Hc) l').
    Qed.

    Lemma Rule_Pattern_sl s Γ Σ C A N U p t Ω' :
      FreeJ (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) p t Ω')) →
      NAtom L' ∉ pat_binders_names p →
      Rule_Pattern DD (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) p t Ω') →
      Rule_Pattern DD (sl_pj L R L' R' π' (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) p t Ω')).
    Proof.
      intros HF HbL. destruct p as [K bs e]. simpl. intros (HIn & HFr & HNd & HNdv & Hne & Hpos).
      assert (Hτ : (λ b : Var * LTy, lty_ty b.2) <$> ((λ b : Var * LTy, (b.1, ls_lty σ b.2)) <$> bs) =
                   (λ b : Var * LTy, lty_ty b.2) <$> bs) by (rewrite <-list_fmap_compose; by apply list_fmap_ext).
      rewrite Hτ. set (ρs := loc_pos (lty_loc s)).
      assert (Hreg : ∀ i b, bs !! i = Some b → pos_region (loc_pos (lty_loc b.2)) = pos_region ρs).
      { intros i b Hb. rewrite (Hpos i b Hb). by case_decide. }
      assert (Hbn : ∀ b, b ∈ bs → ∀ n, n ∈ loc_names (lty_loc b.2) → n ∈ pat_names (PClause K bs e)).
      { intros b Hb n Hn. simpl. apply elem_of_app. left. apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2).
        split; [by right|]. apply elem_of_list_fmap. by exists b. }
      assert (Hba : ∀ b, b ∈ bs → loc_atom (lty_loc b.2) ≠ L').
      { intros b Hb Heq. apply HbL. simpl. apply elem_of_app. left. apply elem_of_list_join.
        exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))]. split; [rewrite Heq; by right; left|]. apply elem_of_list_fmap.
        by exists b. }
      split_and!.
      - done.
      - intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hb0 & ->). simpl.
        rewrite lsl_atom. apply FreshCtx_sl_atom; [done|exact (HFr i b0 Hb0)|by apply Hba, (elem_of_list_lookup_2 _ i)|
          exact (FJp_L' _ _ _ _ _ _ _ _ _ _ _ HF)|exact (FJp_R' _ _ _ _ _ _ _ _ _ _ _ HF)].
      - rewrite <-list_fmap_compose.
        assert (Heq : ((λ b : Var * LTy, loc_atom (lty_loc b.2)) ∘ (λ b : Var * LTy, (b.1, ls_lty σ b.2))) <$> bs =
                      sa (pos_region ρs) <$> ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs)).
        { rewrite <-list_fmap_compose. apply list_fmap_ext. intros i b Hb. simpl. rewrite lsl_atom. by rewrite (Hreg i b Hb). }
        rewrite Heq. apply NoDup_fmap_2_strong; [|done].
        intros a1 a2 (b1 & -> & Hb1)%elem_of_list_fmap (b2 & -> & Hb2)%elem_of_list_fmap Hs.
        destruct (decide (pos_region ρs = R)) as [He|He].
        + rewrite He in Hs. apply (sa_inj_R L R L'); [intros Ha; exfalso; exact (Hba b1 Hb1 Ha)|intros Ha; exfalso; exact (Hba b2 Hb2 Ha)|done].
        + by rewrite !sa_other in Hs.
      - rewrite <-list_fmap_compose. assert (Hf : (fst ∘ (λ b : Var * LTy, (b.1, ls_lty σ b.2))) <$> bs = fst <$> bs)
          by (by apply list_fmap_ext). by rewrite Hf.
      - intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hb0 & ->). simpl. intros Heq.
        apply (Hne i b0 Hb0). apply (lsl_inj L R L' R' π' HRR); [exact (FJp_t _ _ _ _ _ _ _ _ _ _ _ HF)| |done].
        apply (FJp_p _ _ _ _ _ _ _ _ _ _ _ HF). apply Hbn. by eapply elem_of_list_lookup_2.
      - intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hb0 & ->). simpl.
        rewrite !lsl_pos, (Hpos i b0 Hb0). by case_decide; [rewrite sp_extend|].
    Qed.

    Lemma Rule_Case_sl s G Ω e t Ω' : Rule_Case DD s (MkEJ Θ G Ω e t Ω') →
      Rule_Case DD (ls_lty σ s) (sl_ej L R L' R' π' (MkEJ Θ G Ω e t Ω')).
    Proof.
      destruct e as [| | | | | |v pats]; try done. unfold Rule_Case. simpl.
      assert (Hc : pat_con <$> List.map (ls_pat σ) pats = pat_con <$> pats).
      { induction pats as [|[K bs e] ps IH]; [done|]. cbn [List.map]. by rewrite !fmap_cons, IH. }
      by rewrite Hc.
    Qed.

    Lemma FreshCtx_letloc G Ω l : FreshCtx (NAtom (loc_atom l)) G Ω → loc_atom l ≠ L' →
      (L' = L ∨ ¬ StaticOcc G Ω (NAtom L')) → ¬ StaticOcc G Ω (NRegion R') →
      FreshCtx (NAtom (loc_atom (lsl l))) (slG G) (slO Ω).
    Proof. intros. rewrite lsl_atom. by apply FreshCtx_sl_atom. Qed.

    Lemma nin_sl X x : (∀ y, y ∈ X → Sp y) → Sp x → x ∉ X → lsl x ∉ slS X.
    Proof. intros HX Hx Hn Hin. apply Hn. by apply (sl_locset_iff L R L' R' π' HRR X x). Qed.

    Lemma ne_sl x y : Sp x → Sp y → x ≠ y → lsl x ≠ lsl y.
    Proof. intros Hx Hy Hne Heq. by apply Hne, (lsl_inj L R L' R' π' HRR). Qed.

    Lemma Rule_Start_sl Γ Σ C A N U e t Ω' f :
      FreeJ (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')) → A !! R = Some (Started f) →
      R ∉ start_regions e → NAtom L' ∉ expr_binders e →
      Rule_Start DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') →
      Rule_Start DD (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')).
    Proof.
      intros HF HA HnR HbL. destruct e as [| | | |l le e0| |]; try done. destruct le as [R0 τ| | |]; try done. simpl.
      intros (Hpos & HO & HΘ0 & HFr & HnN & Hne).
      assert (HR0 : R0 ≠ R) by (intros ->; apply HnR; simpl; by left).
      assert (HR0' : R0 ≠ R') by (intros ->; apply (proj1 HF); left; simpl; set_solver).
      assert (Hl : lsl l = l) by (apply lsl_other; by rewrite Hpos).
      assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ HF); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
      rewrite Hl. split_and!.
      - done.
      - assert (Hs : sp (MkPos R0 []) = MkPos R0 []) by by apply sp_other.
        rewrite <-Hs. exact (ObsAt_sl L R L' R' π' DD Θ τR τR' HΘR HΘR' HTA A f HA (MkPos R0 []) OPhi HR0' HO).
      - done.
      - rewrite <-Hl at 1. apply FreshCtx_letloc; [done| |exact (FJ_L' _ _ _ _ _ _ _ _ _ _ HF)|exact (FJ_R' _ _ _ _ _ _ _ _ _ _ HF)].
        intros Heq. apply HbL. simpl. apply elem_of_cons. left. by rewrite Heq.
      - rewrite <-Hl. apply nin_sl; [intros y; apply (FJ_N' _ _ _ _ _ _ _ _ _ _ HF)|done|done].
      - rewrite <-Hl. apply ne_sl; [exact (FJ_t _ _ _ _ _ _ _ _ _ _ HF)|done|done].
    Qed.

    (** A location at the image of a position extending [ρ], read in
        [N]'s image, comes from a location of [N] at that position. *)
    Lemma image_at X ρ π Lx : (∀ y, y ∈ X → Sp y) → pos_region ρ ≠ R' →
      MkLoc Lx (pos_extend (sp ρ) π) ∈ slS X →
      ∃ y, y ∈ X ∧ loc_pos y = pos_extend ρ π ∧ Lx = sa (pos_region ρ) (loc_atom y).
    Proof.
      intros HX Hr (y & Hy & HyX)%sl_locset_inv. exists y. split; [done|].
      assert (Hpy : loc_pos y = pos_extend ρ π).
      { apply (sp_inj R R' π' HRR); [apply (HX y HyX)|done|]. rewrite <-(lsl_pos L R L' R' π' y), <-Hy. simpl.
        by rewrite sp_extend. }
      split; [done|]. assert (Hlx : Lx = loc_atom (lsl y)) by (by rewrite <-Hy). by rewrite Hlx, lsl_atom, Hpy.
    Qed.

    Lemma Rule_Tags_sl τs L0 Γ Σ C A N U e t Ω' f :
      FreeJ (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')) → A !! R = Some (Started f) →
      NAtom L' ∉ expr_binders e →
      Rule_Tags DD τs L0 (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') →
      Rule_Tags DD τs (sl_atom_o L R L' (data_region (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω'))) L0)
        (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')).
    Proof.
      intros HF HA HbL. destruct e as [| | | |l le e0| |]; try done. destruct le as [|l' K| |]; try done. simpl.
      set (ρ := loc_pos l). set (r := pos_region ρ). change (sl_atom_o L R L' (Some r)) with (sa r).
      pose proof (FJ_C _ _ _ _ _ _ _ _ _ _ HF) as HC.
      assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ HF); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
      assert (Hr : r ≠ R') by apply Hspl.
      assert (HspN : ∀ x, x ∈ N → Sp x) by (intros x; apply (FJ_N _ _ _ _ _ _ _ _ _ _ HF)).
      intros (Hpos & HO & Hl'N & (τρ & HT & HIn & Hlen & HFC) & HCR & Hall & HFr & HnN & Hne).
      assert (HL0 : lsl (MkLoc L0 ρ) = MkLoc (sa r L0) (sp ρ)) by apply lsl_MkLoc.
      rewrite (lsl_pos L R L' R' π' l). fold ρ. split_and!.
      - by rewrite lsl_pos, Hpos.
      - exact (ObsAt_sl L R L' R' π' DD Θ τR τR' HΘR HΘR' HTA A f HA ρ (OLoc l') Hr HO).
      - by apply sl_locset_elem.
      - exists τρ. split_and!; [by apply TyAt_sl|done|done|]. rewrite <-HL0. by apply FieldChain_sl.
      - rewrite <-HL0. apply ChainRoot_sl; [done|done|by apply HspN|done].
      - intros κ π1 Lx Hp HLx. apply (proj1 (PathsAt_sl ρ (κ :: π1))) in Hp.
        destruct (image_at N ρ (κ :: π1) Lx HspN Hr HLx) as (y & HyN & Hpy & ->).
        destruct (Hall κ π1 (loc_atom y) Hp) as [-> HK]; [destruct y; simpl in *; by subst|done].
      - assert (Hb' : loc_atom l ≠ L') by (intros Heq; apply HbL; simpl; apply elem_of_cons; left; by rewrite Heq).
        exact (FreshCtx_letloc (MkTyCtx Γ Σ C) (MkAlCtx A N U) l HFr Hb' (FJ_L' _ _ _ _ _ _ _ _ _ _ HF)
          (FJ_R' _ _ _ _ _ _ _ _ _ _ HF)).
      - apply nin_sl; [intros y; apply (FJ_N' _ _ _ _ _ _ _ _ _ _ HF)|done|done].
      - apply ne_sl; [done|exact (FJ_t _ _ _ _ _ _ _ _ _ _ HF)|done].
    Qed.

    Lemma Rule_Field_sl Γ Σ C A N U e t Ω' f :
      FreeJ (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')) → A !! R = Some (Started f) →
      NAtom L' ∉ expr_binders e →
      Rule_Field DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') →
      Rule_Field DD (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')).
    Proof.
      intros HF HA HbL. destruct e as [| | | |l le e0| |]; try done. destruct le as [| | |l' K jj t0]; try done. simpl.
      set (ρ := loc_pos l). set (r := pos_region ρ).
      pose proof (FJ_C _ _ _ _ _ _ _ _ _ _ HF) as HC.
      assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ HF); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
      assert (Hr : r ≠ R') by apply Hspl.
      intros (Hpos & Hpos0 & HO & Hl'N & HS & HU & HTF & HFC & HFr & HnN & Hne).
      rewrite (lsl_pos L R L' R' π' l). fold ρ. split_and!.
      - by rewrite lsl_pos, Hpos.
      - by rewrite lsl_pos, Hpos0, sp_extend.
      - exact (ObsAt_sl L R L' R' π' DD Θ τR τR' HΘR HΘR' HTA A f HA ρ (OLoc l') Hr HO).
      - by apply sl_locset_elem.
      - by apply sl_locset_elem.
      - by apply sl_locset_elem.
      - done.
      - assert (Hk : MkLoc (loc_atom (lsl (lty_loc t0))) (sp ρ) = lsl (MkLoc (loc_atom (lty_loc t0)) ρ)).
        { rewrite lsl_atom, lsl_MkLoc, Hpos0. done. }
        rewrite Hk. by apply FieldChain_sl.
      - assert (Hb' : loc_atom l ≠ L') by (intros Heq; apply HbL; simpl; apply elem_of_cons; left; by rewrite Heq).
        exact (FreshCtx_letloc (MkTyCtx Γ Σ C) (MkAlCtx A N U) l HFr Hb' (FJ_L' _ _ _ _ _ _ _ _ _ _ HF)
          (FJ_R' _ _ _ _ _ _ _ _ _ _ HF)).
      - apply nin_sl; [intros y; apply (FJ_N' _ _ _ _ _ _ _ _ _ _ HF)|done|done].
      - apply ne_sl; [done|exact (FJ_t _ _ _ _ _ _ _ _ _ _ HF)|done].
    Qed.

    (** T-LetLoc-After. At [R]'s own root its guard, off at the empty path,
        is on at the image path [π'] when [π'] is not empty: the root-case
        hypothesis supplies the pending location there. *)
    Lemma Rule_After_sl Γ Σ C A N U e t Ω' f :
      FreeJ (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')) → A !! R = Some (Started f) →
      NAtom L' ∉ expr_binders e →
      (∀ l t' e0, e = ELetLoc l (LAfter t') e0 → loc_pos l = MkPos R [] → ∃ Lx, MkLoc Lx (MkPos R []) ∈ N) →
      Rule_After DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') →
      Rule_After DD (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω')).
    Proof.
      intros HF HA HbL HRoot. destruct e as [| | | |l le e0| |]; try done. destruct le as [| |t'|]; try done. simpl.
      set (ρ := loc_pos l). set (r := pos_region ρ).
      assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ HF); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
      assert (Hr : r ≠ R') by apply Hspl.
      assert (HspN : ∀ x, x ∈ N → Sp x) by (intros x; apply (FJ_N _ _ _ _ _ _ _ _ _ _ HF)).
      intros (Hpos & HO & HS & HT & HU & HnN' & Hguard & Hclear & HFr & HnN & Hne).
      assert (Hspl' : Sp (lty_loc t')) by (by apply (FJ_Σ _ _ _ _ _ _ _ _ _ _ HF)).
      rewrite (lsl_pos L R L' R' π' l). fold ρ. split_and!.
      - by rewrite lsl_pos, Hpos.
      - exact (ObsAt_sl L R L' R' π' DD Θ τR τR' HΘR HΘR' HTA A f HA ρ (OLoc (lty_loc t')) Hr HO).
      - by apply sl_locset_elem.
      - by apply TyAt_sl.
      - by apply sl_locset_elem.
      - by apply nin_sl.
      - intros Hne0. destruct ρ as [R0 π] eqn:Eρ. destruct (decide (R0 = R)) as [->|HR0].
        + destruct π as [|κ π].
          * destruct (HRoot l t' e0 eq_refl Eρ) as [Lx HLx]. exists (sa R Lx).
            assert (He : MkLoc (sa R Lx) (sp (MkPos R [])) = lsl (MkLoc Lx (MkPos R []))) by (by rewrite lsl_MkLoc).
            rewrite He. by apply sl_locset_elem.
          * destruct (Hguard ltac:(done)) as [Lx HLx]. exists (sa R Lx).
            assert (He : MkLoc (sa R Lx) (sp (MkPos R (κ :: π))) = lsl (MkLoc Lx (MkPos R (κ :: π)))) by (by rewrite lsl_MkLoc).
            rewrite He. by apply sl_locset_elem.
        + rewrite sp_other in Hne0 |- * by done. destruct (Hguard Hne0) as [Lx HLx]. exists Lx.
          rewrite <-(lsl_other L R L' R' π' (MkLoc Lx (MkPos R0 π))) by done. by apply sl_locset_elem.
      - intros πc Lx Hp Hne0 HLx. apply (proj1 (PathsAt_sl ρ πc)) in Hp.
        destruct (image_at N ρ πc Lx HspN Hr HLx) as (y & HyN & Hpy & _).
        apply (Hclear πc (loc_atom y) Hp Hne0). destruct y; simpl in *. by subst.
      - assert (Hb' : loc_atom l ≠ L') by (intros Heq; apply HbL; simpl; apply elem_of_cons; left; by rewrite Heq).
        exact (FreshCtx_letloc (MkTyCtx Γ Σ C) (MkAlCtx A N U) l HFr Hb' (FJ_L' _ _ _ _ _ _ _ _ _ _ HF)
          (FJ_R' _ _ _ _ _ _ _ _ _ _ HF)).
      - apply nin_sl; [intros y; apply (FJ_N' _ _ _ _ _ _ _ _ _ _ HF)|done|done].
      - apply ne_sl; [done|exact (FJ_t _ _ _ _ _ _ _ _ _ _ HF)|done].
    Qed.

    Lemma Rule_LetRegion_sl A2 U2 G Ω e t Ω' :
      FreeJ (JExp (MkEJ Θ G Ω e t Ω')) → NRegion R ∉ expr_binders e →
      Rule_LetRegion A2 U2 (MkEJ Θ G Ω e t Ω') →
      Rule_LetRegion (slA A2) (slS U2) (sl_ej L R L' R' π' (MkEJ Θ G Ω e t Ω')).
    Proof.
      intros HF HnR. destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
      destruct e as [| | | | |R0 τa e0|]; try done. simpl.
      assert (HR0 : R0 ≠ R) by (intros ->; apply HnR; simpl; by left).
      assert (HR0' : R0 ≠ R') by (intros ->; apply (proj1 HF); left; simpl; by left).
      intros (HΘ0 & HFr & Hne & HN' & HU2 & HA' & HU').
      split_and!.
      - done.
      - by apply FreshCtx_sl_region.
      - intros Heq. apply Hne. destruct (decide (pos_region (loc_pos (lty_loc t)) = R0)) as [E|E]; [by rewrite E|].
        exfalso. apply (proj2 (lsl_region_ne L R L' R' π' (lty_loc t) R0 HR0 HR0') E). by rewrite Heq.
      - intros x (y & -> & Hy)%sl_locset_inv. rewrite lsl_region_ne; [by apply HN'|done|done].
      - intros x (y & -> & Hy)%sl_locset_inv Hreg. assert (pos_region (loc_pos y) = R0) as Hy0.
        { destruct (decide (pos_region (loc_pos y) = R0)) as [?|Hn]; [done|]. exfalso.
          by apply (proj2 (lsl_region_ne L R L' R' π' y R0 HR0 HR0') Hn). }
        rewrite lsl_other by congruence. by apply HU2.
      - rewrite <-a_remove_sl_other by done. by apply sl_aenv_proper.
      - by rewrite HU', sl_locset_filter.
    Qed.

    Local Notation DescAt_sl := (DescAt_sl R R' π' DD Θ τR τR' HΘR HΘR' HTA).

    Lemma desc_img ρ a q' : DescAt DD Θ (sp ρ) q' →
      ∃ q0, DescAt DD Θ ρ q0 ∧ MkLoc (sa (pos_region ρ) a) (MkPos (pos_region (sp ρ)) q') = lsl (MkLoc a (MkPos (pos_region ρ) q0)).
    Proof.
      intros (q0 & Hq & Hd)%DescAt_sl. exists q0. split; [done|]. rewrite lsl_MkLoc. simpl. by rewrite Hq.
    Qed.

    Lemma desc_img_inv ρ a q0 : DescAt DD Θ ρ q0 →
      ∃ q', DescAt DD Θ (sp ρ) q' ∧ lsl (MkLoc a (MkPos (pos_region ρ) q0)) = MkLoc (sa (pos_region ρ) a) (MkPos (pos_region (sp ρ)) q').
    Proof.
      intros Hd. exists (pos_path (sp (MkPos (pos_region ρ) q0))). split.
      - apply DescAt_sl. exists q0. split; [|done]. destruct ρ as [R0 π]. simpl. unfold sl_pos. simpl. by case_decide.
      - rewrite lsl_MkLoc. simpl. f_equal. destruct ρ as [R0 π]. unfold sl_pos. simpl. by case_decide.
    Qed.

    (** T-LetLoc-After's and T-LetLoc-Advance-Tags' seeded input pending
        sets, read through [σ]. *)
    Lemma after_N_sl N N0 ρ a :
      (∀ x, x ∈ N0 ↔ x ∈ N ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc a (MkPos (pos_region ρ) q)) →
      ∀ x, x ∈ slS N0 ↔ x ∈ slS N ∨
        ∃ q, DescAt DD Θ (sp ρ) q ∧ x = MkLoc (sa (pos_region ρ) a) (MkPos (pos_region (sp ρ)) q).
    Proof.
      intros HN0 x. split.
      - intros (y & -> & Hy)%sl_locset_inv. apply HN0 in Hy as [Hy|(q0 & Hd & ->)]; [left; by apply sl_locset_elem|].
        right. destruct (desc_img_inv ρ a q0 Hd) as (q' & Hd' & ->). by exists q'.
      - intros [(y & -> & Hy)%sl_locset_inv|(q' & Hd & ->)]; [apply sl_locset_elem, HN0; by left|].
        destruct (desc_img ρ a q' Hd) as (q0 & Hd0 & ->). apply sl_locset_elem, HN0. right. by exists q0.
    Qed.

    Lemma tags_N_sl N N0 ρ a L0 K :
      (∀ y, y ∈ N0 → Sp y) → (∀ π, Sp (MkLoc L0 (pos_extend ρ π))) →
      (∀ x, x ∈ N0 ↔ (x ∈ N ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc a (MkPos (pos_region ρ) q)) ∧
         ¬ ∃ κ π1, PathsAt DD Θ ρ (κ :: π1) ∧ kcon κ ≠ K ∧ x = MkLoc L0 (pos_extend ρ (κ :: π1))) →
      ∀ x, x ∈ slS N0 ↔
        (x ∈ slS N ∨ ∃ q, DescAt DD Θ (sp ρ) q ∧ x = MkLoc (sa (pos_region ρ) a) (MkPos (pos_region (sp ρ)) q)) ∧
        ¬ ∃ κ π1, PathsAt DD Θ (sp ρ) (κ :: π1) ∧ kcon κ ≠ K ∧
          x = MkLoc (sa (pos_region ρ) L0) (pos_extend (sp ρ) (κ :: π1)).
    Proof.
      intros HspN0 HspL0 HN0 x. split.
      - intros (y & -> & Hy)%sl_locset_inv. pose proof (HspN0 y Hy) as Hspy. apply HN0 in Hy as [Hy Hny]. split.
        + destruct Hy as [Hy|(q0 & Hd & ->)]; [left; by apply sl_locset_elem|].
          right. destruct (desc_img_inv ρ a q0 Hd) as (q' & Hd' & ->). by exists q'.
        + intros (κ & π1 & Hp & HK & Heq). apply Hny. exists κ, π1. split_and!; [by apply PathsAt_sl|done|].
          apply (lsl_inj L R L' R' π' HRR); [done|apply HspL0|]. by rewrite Heq, lsl_extend.
      - intros [[(y & -> & Hy)%sl_locset_inv|(q' & Hd & ->)] Hn].
        + apply sl_locset_elem, HN0. split; [by left|]. intros (κ & π1 & Hp & HK & ->). apply Hn. exists κ, π1.
          split_and!; [by apply PathsAt_sl|done|by rewrite lsl_extend].
        + destruct (desc_img ρ a q' Hd) as (q0 & Hd0 & Heq). rewrite Heq in Hn |- *. apply sl_locset_elem, HN0.
          split; [right; by exists q0|]. intros (κ & π1 & Hp & HK & Hy). apply Hn. exists κ, π1.
          split_and!; [by apply PathsAt_sl|done|by rewrite Hy, lsl_extend].
    Qed.
  End rules.

  (** ** Variable environments under clause binders *)

  Lemma sl_bind_vars Γ bs : slT (bind_vars Γ bs) = bind_vars (slT Γ) ((λ b : Var * LTy, (b.1, ls_lty σ b.2)) <$> bs).
  Proof.
    revert Γ. induction bs as [|[x t] bs IH]; intros Γ; [done|]. simpl.
    change (slT (bind_vars (<[x := t]> Γ) bs) = bind_vars (<[x := ls_lty σ t]> (slT Γ)) ((λ b : Var * LTy, (b.1, ls_lty σ b.2)) <$> bs)).
    by rewrite IH, sl_tenv_insert.
  Qed.

  Lemma sl_bind_locs Σ bs : slS (bind_locs Σ bs) = bind_locs (slS Σ) ((λ b : Var * LTy, (b.1, ls_lty σ b.2)) <$> bs).
  Proof.
    unfold bind_locs. rewrite sl_locset_union. f_equal. apply set_eq. intros x. split.
    - intros (y & -> & (b & -> & Hb)%elem_of_list_to_set%elem_of_list_fmap)%sl_locset_inv.
      apply elem_of_list_to_set, elem_of_list_fmap. exists (b.1, ls_lty σ b.2). split; [done|].
      apply elem_of_list_fmap. by exists b.
    - intros (b' & -> & (b & -> & Hb)%elem_of_list_fmap)%elem_of_list_to_set%elem_of_list_fmap.
      apply sl_locset_elem, elem_of_list_to_set, elem_of_list_fmap. by exists b.
  Qed.

  (** ** The tree *)

  Lemma sl_tree_node lab ks : sl_tree L R L' R' π' (RNode lab ks) = RNode (sl_lab L R L' R' π' lab) (sl_tree L R L' R' π' <$> ks).
  Proof. done. Qed.

  Lemma tconcl_sl t : tconcl (sl_tree L R L' R' π' t) = sl_judg L R L' R' π' (tconcl t).
  Proof. by destruct t. Qed.

  Section tree.
    Context (DD : Decls) (FD : list FunDecl).

    (** The root case for T-LetLoc-After at a node. *)
    Definition AfterOK (lab : TLabel) : Prop :=
      ∀ Θ G A N U l t' e0 τ Ω', lrule lab = RAfter →
        lconcl lab = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetLoc l (LAfter t') e0) τ Ω') →
        loc_pos l = MkPos R [] → ∃ Lx, MkLoc Lx (MkPos R []) ∈ N.

    (** The subject's own conditions: no binder at [L'], no [letregion]
        binding [R], no [start] at [R]. *)
    Definition SubjOK (J : Judg) : Prop :=
      match J with
      | JExp j => NAtom L' ∉ expr_binders (ej_e j) ∧ NRegion R ∉ expr_binders (ej_e j) ∧ R ∉ start_regions (ej_e j)
      | JPat j => NAtom L' ∉ pat_binders_names (pj_pat j) ∧ NRegion R ∉ pat_binders_names (pj_pat j) ∧
                  R ∉ start_regions_pat (pj_pat j)
      | _ => False
      end.

    (** Type agreement at a region typing environment. *)
    Definition TAgree (Θ : Theta) : Prop := ∃ τR τR', Θ !! R = Some τR ∧ Θ !! R' = Some τR' ∧ TypeAt DD τR' π' τR.

    Definition StartedIn (J : Judg) : Prop :=
      match J with
      | JExp j => ∃ f, ac_A (ej_in j) !! R = Some (Started f)
      | JPat j => ∃ f, ac_A (pj_in j) !! R = Some (Started f)
      | _ => False
      end.

    Definition NodeInv (J : Judg) : Prop := TAgree (judg_theta J) ∧ StartedIn J ∧ SubjOK J.

    Lemma started_eq A1 A2 : AEnvEq A1 A2 → (∃ f, A2 !! R = Some (Started f)) → ∃ f, A1 !! R = Some (Started f).
    Proof. intros H (f & Hf). destruct (AEnvEq_started A2 A1 R f (symmetry H) Hf) as (g & Hg & _). by exists g. Qed.

    Lemma started_insert_ne R0 (s : AState) (A : AEnv) : R0 ≠ R → (∃ f, A !! R = Some (Started f)) → ∃ f, <[R0 := s]> A !! R = Some (Started f).
    Proof. intros H (f & Hf). exists f. by rewrite lookup_insert_ne. Qed.

    Lemma started_desc Θ A r π L0 A1 : (∃ f, A !! R = Some (Started f)) →
      opt_rel AEnvEq (a_desc DD Θ A r π L0) (Some A1) → ∃ f, A1 !! R = Some (Started f).
    Proof.
      intros HA H. destruct (a_desc DD Θ A r π L0) as [A0|] eqn:E; [|done]. simpl in H. apply (started_eq _ _ (symmetry H)).
      apply a_desc_Some in E as (τ0 & f0 & _ & _ & Hf & ->). destruct (decide (r = R)) as [->|Hne].
      - rewrite lookup_insert. by eexists.
      - by apply started_insert_ne.
    Qed.

    Lemma started_point Θ A r π L0 A1 : (∃ f, A !! R = Some (Started f)) →
      opt_rel AEnvEq (a_point DD Θ A r π L0) (Some A1) → ∃ f, A1 !! R = Some (Started f).
    Proof.
      intros HA H. destruct (a_point DD Θ A r π L0) as [A0|] eqn:E; [|done]. simpl in H. apply (started_eq _ _ (symmetry H)).
      apply a_point_Some in E as (τ0 & f0 & _ & _ & Hf & ->). destruct (decide (r = R)) as [->|Hne].
      - rewrite lookup_insert. by eexists.
      - by apply started_insert_ne.
    Qed.

    Local Notation FreeL := (λ lab : TLabel, FreeJ (lconcl lab)).

    Ltac slab := unfold sl_lab; cbn [lrule lconcl sl_rule data_region sl_judg sl_ej sl_pj sl_tyctx sl_alctx ej_theta ej_ty
      ej_in ej_e ej_t ej_out pj_theta pj_scrut pj_ty pj_in pj_pat pj_t pj_out tc_G tc_S tc_C ac_A ac_N ac_U ls_expr ls_le
      ls_pat sl_atom_o].

    Theorem TValid_sl t :
      TValid DD FD t → ClauseComplete t → AllNodes FreeL t → AllNodes AfterOK t → NodeInv (tconcl t) →
      TValid DD FD (sl_tree L R L' R' π' t).
    Proof.
      induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hfr Haf HI.
      apply AllNodes_node in Hfr as [Hfr0 Hfrk]. apply AllNodes_node in Haf as [Haf0 Hafk].
      assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → NodeInv (tconcl k) → TValid DD FD (sl_tree L R L' R' π' k)).
      { intros i k Hk Hvk HIk. rewrite Forall_forall in IH, Hfrk, Hafk.
        assert (Hin : k ∈ ks) by (by eapply elem_of_list_lookup_2).
        apply IH; [done|done|by eapply ClauseComplete_child|by apply Hfrk|by apply Hafk|done]. }
      rewrite sl_tree_node. unfold tconcl in HI.
      destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
      - (* T-Var *)
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & _ & _). destruct j as [Θ G Ω e t Ω']. simpl in HΘR, HΘR'.
        apply adequacy_Var in Hv as [Hr ->]. slab. apply adequacy_Var. split; [|done].
        by apply (Rule_Var_sl DD Θ τR τR' HΘR HΘR' HTA).
      - (* T-Concrete-Loc *)
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & _ & _). destruct j as [Θ G Ω e t Ω']. simpl in HΘR, HΘR'.
        apply adequacy_ConcLoc in Hv as [Hr ->]. slab. apply adequacy_ConcLoc. split; [|done].
        by apply (Rule_ConcLoc_sl DD Θ τR τR' HΘR HΘR' HTA).
      - (* T-App *)
        destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & HS). simpl in HΘR, HΘR', HA, HS.
        apply adequacy_App in Hv as (Hr & Hlen & Hks). slab. apply adequacy_App. split_and!.
        + exact (Rule_App_sl DD FD Θ τR τR' HΘR HΘR' HTA ts xs ef Γ Σ C A N U (EApp fn locs args) t Ω' f Hfr0 HA Hr).
        + by rewrite !length_fmap.
        + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite ?list_lookup_fmap, ?list_lookup_map_std in Hk. apply fmap_Some in Hvi as (v0 & Hvi & ->).
          apply fmap_Some in Hk as (k0 & Hk & ->). destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
          * apply (IHk i k0 Hk Hv0). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & _).
            rewrite Hc. split_and!; [by exists τR, τR'|by simpl; apply (started_eq _ _ (symmetry HA0)); exists f|simpl; set_solver..].
          * exists a, (lsl l'). split_and!; [done|by rewrite list_lookup_fmap, Hl'|]. rewrite tconcl_sl.
            apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 _ <- HA0 <- <- HO0. split_and!; [done| |done|done|].
            -- by apply sl_aenv_proper.
            -- by apply sl_alctx_proper.
      - (* T-DataConstructor *)
        destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & HS). simpl in HΘR, HΘR', HA, HS.
        apply adequacy_Data in Hv as (Hr & Hlen & Hks).
        pose proof (Rule_Data_sl DD Θ τR τR' HΘR HΘR' HTA τs Ls Ls' Γ Σ C A N U (EData K l args) t Ω' f Hfr0 HA Hr) as Hr'.
        slab. simpl in Hr'. apply adequacy_Data. split_and!.
        + exact Hr'.
        + by rewrite !length_fmap.
        + set (r := pos_region (loc_pos l)).
          assert (HMe : ∀ a π, lsl (MkLoc a (pos_extend (loc_pos l) π)) = MkLoc (sa r a) (pos_extend (sp (loc_pos l)) π))
            by (intros; apply lsl_extend).
          intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite ?list_lookup_fmap, ?list_lookup_map_std in Hk. apply fmap_Some in Hvi as (v0 & Hvi & ->).
          apply fmap_Some in Hk as (k0 & Hk & ->). destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & H1 & H2).
          assert (HIk : NodeInv (tconcl k0)).
          { destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
            - destruct (H1 Hi) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & _).
              rewrite Hc. split_and!; [by exists τR, τR'|by simpl; apply (started_eq _ _ (symmetry HA0)); exists f|simpl; set_solver..].
            - destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & _).
              rewrite Hc. split_and!; [by exists τR, τR'|by simpl; apply (started_eq _ _ (symmetry HA0)); exists f|simpl; set_solver..]. }
          split_and!.
          * by apply (IHk i k0 Hk Hv0).
          * intros Hi. destruct (H1 Hi) as (τj & Hτj & Hp). exists τj. split; [done|]. rewrite tconcl_sl.
            assert (Hty : MkLTy τj (MkLoc (loc_atom (lsl l)) (pos_extend (loc_pos (lsl l)) [MkKey K (S i)])) =
              ls_lty σ (MkLTy τj (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K (S i)]))))
              by (unfold ls_lty; simpl; by rewrite HMe, lsl_atom, lsl_pos).
            rewrite Hty. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 _ <- HA0 <- <- HO0.
            split_and!; [done|by apply sl_aenv_proper|done|done|by apply sl_alctx_proper].
          * cbn [ej_theta ej_ty ej_in ej_e ej_t ej_out sl_tyctx sl_alctx tc_G tc_S tc_C ac_A ac_N ac_U ls_lty lty_ty
              sl_atom_o]. intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists (sa r a).
            split; [by rewrite list_lookup_fmap, Ha|].
            rewrite tconcl_sl. rewrite lsl_pos. assert (Hty : MkLTy (lty_ty t) (MkLoc (sa r a) (sp (loc_pos l))) =
              ls_lty σ (MkLTy (lty_ty t) (MkLoc a (loc_pos l)))) by (unfold ls_lty; simpl; by rewrite lsl_MkLoc).
            rewrite Hty. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 _ <- HA0 <- <- HO0.
            split_and!; [done|by apply sl_aenv_proper|done|done|by apply sl_alctx_proper].
      - (* T-Let *)
        destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & (HbL & HbR & HsR)). simpl in HΘR, HΘR', HA, HbL, HbR, HsR.
        apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). slab. apply adequacy_Let.
        exists (sl_tree L R L' R' π' k0), (sl_tree L R L' R' π' k1). split_and!.
        + done.
        + apply (IHk 0 k0 eq_refl Hv0). apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & _).
          rewrite Hc. split_and!; [by exists τR, τR'|by simpl; apply (started_eq _ _ (symmetry HA0)); exists f|simpl; set_solver..].
        + apply (IHk 1 k1 eq_refl Hv1). apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc & <- & HA1 & <- & <- & _).
          rewrite Hc. split_and!; [by exists τR, τR'| |simpl; set_solver..].
          apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _ & HA0 & _ & _ & HO0).
          assert (Hk0 : StartedIncl A0 (ac_A O0)).
          { apply (phi_monotone_out (DD := DD) (FD := FD) k0); [done|by eapply (ClauseComplete_child _ _ 0)|by rewrite Hc0|by rewrite Hc0]. }
          destruct (started_eq _ _ (symmetry HA0) ltac:(by exists f)) as (f0 & Hf0). destruct (Hk0 R f0 Hf0) as (g & Hg).
          simpl. apply (started_eq _ _ (symmetry HA1)). apply (started_eq _ _ (proj1 HO0)). by exists g.
        + rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0). intros G0 A0 N0 U0 O0 _ <- HA0 <- <- HO0.
          split_and!; [done|by apply sl_aenv_proper|done|done|by apply sl_alctx_proper].
        + rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1). intros G1 A1 N1 U1 O1 _ <- HA1 <- <- HO1.
          split_and!; [|by apply sl_aenv_proper|done|done|by apply sl_alctx_proper].
          unfold sl_tyctx. simpl. by rewrite sl_tenv_insert, sl_locset_union, sl_locset_singleton.
      - (* T-Pattern *)
        destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & (HbL & HbR & HsR)). simpl in HΘR, HΘR', HA, HbL, HbR, HsR.
        apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp). destruct Ω as [A N U].
        pose proof (Rule_Pattern_sl DD Θ s0 Γ Σ C A N U (PClause K bs e) t Ω' Hfr0 HbL Hr) as Hr'.
        slab. simpl in Hr'. apply adequacy_Pattern. split; [exact Hr'|].
        exists (sl_tree L R L' R' π' k). split_and!; [done| |].
        + apply (IHk 0 k eq_refl Hvk). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & _).
          rewrite Hc. split_and!; [by exists τR, τR'|by simpl; apply (started_eq _ _ (symmetry HA0)); exists f|simpl in *; set_solver..].
        + rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 _ <- HA0 <- <- HO0.
          split_and!; [|by apply sl_aenv_proper|done|done|by apply sl_alctx_proper].
          unfold sl_tyctx. simpl. by rewrite sl_bind_vars, sl_bind_locs.
      - (* T-Case *)
        destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & (HbL & HbR & HsR)). simpl in HΘR, HΘR', HA, HbL, HbR, HsR.
        apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks). slab. apply adequacy_Case. split_and!.
        + exact (Rule_Case_sl DD Θ s0 G Ω (ECase v pats) t Ω' Hr).
        + by rewrite length_fmap, length_map.
        + exists (sl_tree L R L' R' π' k0). split_and!; [by rewrite list_lookup_fmap, Hk0| |].
          * apply (IHk 0 k0 Hk0 Hv0). apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & _).
            rewrite Hc. split_and!; [by exists τR, τR'|by simpl; apply (started_eq _ _ (symmetry HA0)); exists f|simpl; set_solver..].
          * rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0). intros G0 A0 N0 U0 O0 _ <- HA0 <- <- HO0.
            split_and!; [done|by apply sl_aenv_proper|done|done|by apply sl_alctx_proper].
        + intros i p k Hp Hk. rewrite list_lookup_map_std in Hp. rewrite list_lookup_fmap in Hk.
          apply fmap_Some in Hp as (p0 & Hp & ->). apply fmap_Some in Hk as (k1 & Hk & ->).
          destruct (Hks i p0 k1 Hp Hk) as (Hv1 & H1). split.
          * apply (IHk (S i) k1 Hk Hv1). apply PatPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc & <- & HA1 & <- & <- & _).
            assert (Hsub : ∀ n, n ∈ pat_binders_names p0 → n ∈ mjoin (List.map pat_binders_names pats)).
            { intros n Hn. apply elem_of_list_join. exists (pat_binders_names p0). split; [done|].
              apply elem_of_list_In, in_map_iff. exists p0. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2. }
            assert (Hsub' : ∀ r0, r0 ∈ start_regions_pat p0 → r0 ∈ mjoin (List.map start_regions_pat pats)).
            { intros r0 Hn. apply elem_of_list_join. exists (start_regions_pat p0). split; [done|].
              apply elem_of_list_In, in_map_iff. exists p0. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2. }
            rewrite Hc. split_and!; [by exists τR, τR'|by simpl; apply (started_eq _ _ (symmetry HA1)); exists f|].
            simpl. split_and!; [intros Hn; by apply HbL, Hsub|intros Hn; by apply HbR, Hsub|intros Hn; by apply HsR, Hsub'].
          * rewrite tconcl_sl. apply (PatPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1). intros G1 A1 N1 U1 O1 _ <- HA1 <- <- HO1.
            split_and!; [done|by apply sl_aenv_proper|done|done|by apply sl_alctx_proper].
      - (* T-LetLoc-Start *)
        destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R0 & τ & e & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & (HbL & HbR & HsR)). simpl in HΘR, HΘR', HA, HbL, HbR, HsR.
        apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp).
        pose proof Hr as (Hpos & _).
        assert (HR0 : R0 ≠ R) by (intros ->; apply HsR; simpl; by left).
        assert (HR0' : R0 ≠ R') by (intros ->; apply (proj1 Hfr0); left; simpl; set_solver).
        assert (Hl : lsl l = l) by (apply lsl_other; by rewrite Hpos).
        assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ Hfr0); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
        pose proof (FJ_C _ _ _ _ _ _ _ _ _ _ Hfr0) as HC.
        pose proof (Rule_Start_sl DD Θ τR τR' HΘR HΘR' HTA Γ Σ C A N U (ELetLoc l (LStart R0 τ) e) t Ω' f Hfr0 HA HsR HbL Hr)
          as Hr'.
        slab. apply adequacy_Start. split; [exact Hr'|]. exists (sl_tree L R L' R' π' k). split_and!; [done| |].
        + apply (IHk 0 k eq_refl Hvk). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & HN0 & <- & _).
          rewrite Hc. split_and!; [by exists τR, τR'| |simpl in *; set_solver..].
          destruct (a_start DD Θ A R0 (loc_atom l)) as [A1|] eqn:Es; [|done]. simpl in HA0. apply (started_eq _ _ (symmetry HA0)).
          apply a_start_Some in Es as (τ0 & _ & ->). by apply started_insert_ne; [|exists f].
        + rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 _ <- HA0 HN0 <- HO0. split_and!.
          * unfold sl_tyctx. simpl. by rewrite sl_cenv_insert.
          * rewrite Hl. apply (a_start_sl_other L R L' R' π' DD Θ A R0 (loc_atom l) A0 HR0 HR0' HA0).
          * intros x. rewrite Hl. split.
            -- intros (y & -> & Hy)%sl_locset_inv. apply HN0 in Hy as [Hy|(π & Hp' & ->)]; [left; by apply sl_locset_elem|].
               right. exists π. split; [done|]. by apply lsl_other.
            -- intros [(y & -> & Hy)%sl_locset_inv|(π & Hp' & ->)]; [apply sl_locset_elem, HN0; by left|].
               rewrite <-(lsl_other L R L' R' π' (MkLoc (loc_atom l) (MkPos R0 π))) by done.
               apply sl_locset_elem, HN0. right. by exists π.
          * done.
          * by apply sl_alctx_proper.
      - (* T-LetLoc-Advance-Tags *)
        destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & (HbL & HbR & HsR)). simpl in HΘR, HΘR', HA, HbL, HbR, HsR.
        apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp).
        assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ Hfr0); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
        pose proof (FJ_C _ _ _ _ _ _ _ _ _ _ Hfr0) as HC. pose proof (FJ_AR' _ _ _ _ _ _ _ _ _ _ Hfr0) as HAR'.
        pose proof Hr as (Hpos & _ & Hl'N & _ & HCR & _).
        assert (HspL0 : ∀ π, Sp (MkLoc L0 (pos_extend (loc_pos l) π))).
        { intros π. apply (Sp_pos L0 (loc_pos l)); [|done]. eapply (ChainRoot_Sp _ l'); [done| |exact HCR].
          by apply (FJ_N _ _ _ _ _ _ _ _ _ _ Hfr0). }
        pose proof (Rule_Tags_sl DD Θ τR τR' HΘR HΘR' HTA τs L0 Γ Σ C A N U (ELetLoc l (LAdvTags l' K) e) t Ω' f
          Hfr0 HA HbL Hr) as Hr'.
        slab. apply adequacy_Tags. split; [exact Hr'|]. exists (sl_tree L R L' R' π' k). split_and!; [done| |].
        + apply (IHk 0 k eq_refl Hvk). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & HN0 & <- & _).
          rewrite Hc. split_and!; [by exists τR, τR'|simpl; by apply (started_desc Θ A _ _ _ _ ltac:(by exists f) HA0)|
            simpl in *; set_solver..].
        + rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 Hc <- HA0 HN0 <- HO0.
          rewrite Forall_forall in Hfrk.
          assert (Hfk : FreeJ (tconcl k)) by (destruct k as [lk ksk]; exact (proj1 (proj1 (AllNodes_node _ _ _) (Hfrk _ ltac:(by left))))).
          rewrite Hc in Hfk. split_and!.
          * unfold sl_tyctx. simpl. by rewrite sl_cenv_insert.
          * rewrite lsl_pos, lsl_atom. exact (a_desc_sl_at DD Θ τR τR' HΘR HΘR' HTA A f (loc_pos l) (loc_atom l) A0 HA HAR'
              (proj1 Hspl) HA0).
          * rewrite lsl_pos, lsl_atom.
            exact (tags_N_sl DD Θ τR τR' HΘR HΘR' HTA N N0 (loc_pos l) (loc_atom l) L0 K
              (FJ_N _ _ _ _ _ _ _ _ _ _ Hfk) HspL0 HN0).
          * done.
          * by apply sl_alctx_proper.
      - (* T-LetLoc-Advance-Field *)
        destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & (HbL & HbR & HsR)). simpl in HΘR, HΘR', HA, HbL, HbR, HsR.
        apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp).
        assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ Hfr0); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
        pose proof (FJ_C _ _ _ _ _ _ _ _ _ _ Hfr0) as HC. pose proof (FJ_AR' _ _ _ _ _ _ _ _ _ _ Hfr0) as HAR'.
        pose proof (Rule_Field_sl DD Θ τR τR' HΘR HΘR' HTA Γ Σ C A N U (ELetLoc l (LAdvField l' K jj t0) e) t Ω' f
          Hfr0 HA HbL Hr) as Hr'.
        slab. apply adequacy_Field. split; [exact Hr'|]. exists (sl_tree L R L' R' π' k). split_and!; [done| |].
        + apply (IHk 0 k eq_refl Hvk). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & _).
          rewrite Hc. split_and!; [by exists τR, τR'|simpl; by apply (started_point Θ A _ _ _ _ ltac:(by exists f) HA0)|
            simpl in *; set_solver..].
        + rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 Hc <- HA0 <- <- HO0.
          split_and!.
          * unfold sl_tyctx. simpl. by rewrite sl_cenv_insert.
          * rewrite lsl_pos, lsl_atom. exact (a_point_sl_at DD Θ τR τR' HΘR HΘR' HTA A f (loc_pos l) (loc_atom l) A0 HA HAR'
              (proj1 Hspl) HA0).
          * by rewrite sl_locset_union, sl_locset_singleton.
          * done.
          * by apply sl_alctx_proper.
      - (* T-LetLoc-After *)
        destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & (HbL & HbR & HsR)). simpl in HΘR, HΘR', HA, HbL, HbR, HsR.
        apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp).
        assert (Hspl : Sp l) by (apply (FJ_e _ _ _ _ _ _ _ _ _ _ Hfr0); intros n Hn; cbn [expr_names]; apply elem_of_app; by left).
        pose proof (FJ_C _ _ _ _ _ _ _ _ _ _ Hfr0) as HC. pose proof (FJ_AR' _ _ _ _ _ _ _ _ _ _ Hfr0) as HAR'.
        assert (HRoot : ∀ l0 t0 e0, ELetLoc l (LAfter t') e = ELetLoc l0 (LAfter t0) e0 → loc_pos l0 = MkPos R [] →
                  ∃ Lx, MkLoc Lx (MkPos R []) ∈ N).
        { intros l0 t0 e0 [= <- <- <-] Hp0. by apply (Haf0 Θ (MkTyCtx Γ Σ C) A N U l t' e t Ω' eq_refl). }
        pose proof (Rule_After_sl DD Θ τR τR' HΘR HΘR' HTA Γ Σ C A N U (ELetLoc l (LAfter t') e) t Ω' f
          Hfr0 HA HbL HRoot Hr) as Hr'.
        slab. apply adequacy_After. split; [exact Hr'|]. exists (sl_tree L R L' R' π' k). split_and!; [done| |].
        + apply (IHk 0 k eq_refl Hvk). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & HN0 & <- & _).
          rewrite Hc. split_and!; [by exists τR, τR'|simpl; by apply (started_desc Θ A _ _ _ _ ltac:(by exists f) HA0)|
            simpl in *; set_solver..].
        + rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 Hc <- HA0 HN0 <- HO0.
          split_and!.
          * unfold sl_tyctx. simpl. by rewrite sl_cenv_insert.
          * rewrite lsl_pos, lsl_atom. exact (a_desc_sl_at DD Θ τR τR' HΘR HΘR' HTA A f (loc_pos l) (loc_atom l) A0 HA HAR'
              (proj1 Hspl) HA0).
          * rewrite lsl_pos, lsl_atom. exact (after_N_sl DD Θ τR τR' HΘR HΘR' HTA N N0 (loc_pos l) (loc_atom l) HN0).
          * done.
          * by apply sl_alctx_proper.
      - (* T-LetRegion *)
        destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & Ω' & ->).
        destruct HI as ((τR & τR' & HΘR & HΘR' & HTA) & (f & HA) & (HbL & HbR & HsR)). simpl in HΘR, HΘR', HA, HbL, HbR, HsR.
        apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp).
        assert (HR0 : R0 ≠ R) by (intros ->; apply HbR; simpl; by left).
        assert (HR0' : R0 ≠ R') by (intros ->; apply (proj1 Hfr0); left; simpl; by left).
        pose proof (Rule_LetRegion_sl Θ τR HΘR A2 U2 G (MkAlCtx A N U) (ELetRegion R0 τa e) t Ω' Hfr0 HbR Hr) as Hr'.
        slab. apply adequacy_LetRegion. split; [exact Hr'|]. exists (sl_tree L R L' R' π' k). split_and!; [done| |].
        + apply (IHk 0 k eq_refl Hvk). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & _).
          rewrite Hc. split_and!.
          * exists τR, τR'. simpl. rewrite !lookup_insert_ne by done. done.
          * simpl. destruct (a_insert A R0) as [A1|] eqn:Ei; [|done]. simpl in HA0. apply (started_eq _ _ (symmetry HA0)).
            unfold a_insert in Ei. destruct (A !! R0); [done|]. injection Ei as <-. by apply started_insert_ne; [|exists f].
          * simpl in *. set_solver.
        + rewrite tconcl_sl. apply (ExpPrem_sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp). intros G0 A0 N0 U0 O0 Hc <- HA0 <- <- (HO1 & HO2 & HO3).
          split_and!; [done|by apply a_insert_sl_other|done|done|simpl; by apply sl_aenv_proper|simpl; by rewrite HO2|
            simpl; by rewrite HO3].
      - destruct Hs as (Nb & Θ & fd & ->). by destruct HI as (_ & [] & _).
      - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). by destruct HI as (_ & [] & _).
    Qed.

    (** ** Support at every node, from the root *)

    Lemma JNOcc_LabelOcc lab a : JNOcc (lconcl lab) (NAtom a) → LabelOcc lab a.
    Proof.
      destruct lab as [r J]. unfold LabelOcc. simpl. destruct J as [j|j| |]; simpl; try done.
      - intros [H|[H|[H|H]]]; [left; by left|left; by right|right; right; by left|right; by left].
      - intros [H|[H|[H|[H|H]]]]; [left; by left|left; by right; left|left; by right; right|right; right; by left|right; by left].
    Qed.

    Theorem free_nodes t Θ G Ω e τ Ω' :
      TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
      ¬ (NRegion R' ∈ expr_names e ∨ StaticOcc G Ω (NRegion R')) →
      (L' = L ∨ ¬ (NAtom L' ∈ expr_names e ∨ StaticOcc G Ω (NAtom L'))) →
      AllNodes FreeL t.
    Proof.
      intros Hv Hcc Hc HR HL p lab Hl. split.
      - intros HJ. pose proof (tree_regions_j (DD := DD) (FD := FD) t Hv Hcc ltac:(by rewrite Hc) p lab R' Hl HJ) as Hi.
        rewrite Hc in Hi. destruct Hi as [Hi|[Hi|Hi]]; [by apply HR; left|by apply HR; right|simpl in Hi; by apply elem_of_nil in Hi].
      - destruct HL as [HL|HL]; [by left|right]. intros HJ.
        destruct (tree_atoms (DD := DD) (FD := FD) t Hv Hcc ltac:(by rewrite Hc)) as (_ & _ & Hs).
        pose proof (Hs p lab L' Hl (JNOcc_LabelOcc lab L' HJ)) as Hi. rewrite Hc in Hi. by apply HL.
    Qed.
  End tree.

  (** ** Shape *)

  Lemma rule_name_sl lab : rule_name (lrule (sl_lab L R L' R' π' lab)) = rule_name (lrule lab).
  Proof. destruct lab as [[] J]; done. Qed.

  Lemma child_role_sl lab i : child_role (sl_lab L R L' R' π' lab) i = child_role lab i.
  Proof. destruct lab as [r J]. unfold child_role, sl_lab. destruct r; simpl; try done. by destruct J. Qed.

  (** Every node keeps its region typing environment. *)
  Lemma judg_theta_sl lab : judg_theta (lconcl (sl_lab L R L' R' π' lab)) = judg_theta (lconcl lab).
  Proof. destruct lab as [r [[]|[]| |]]; done. Qed.

  Lemma role_at_sl t p : role_at (sl_tree L R L' R' π' t) p = role_at t p.
  Proof.
    unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [j|]; [|done].
    unfold sl_tree. rewrite label_at_tmap. destruct (label_at t _) as [lab|]; simpl; [|done]. by rewrite child_role_sl.
  Qed.

  Lemma case_clauses_sl lab : case_clauses (sl_lab L R L' R' π' lab) = case_clauses lab.
  Proof.
    destruct lab as [r J]. unfold case_clauses, sl_lab. destruct r; simpl; try done.
    destruct J as [[Θ G Ω e t Ω']|[]| |]; simpl; try done. destruct e; simpl; try done. by rewrite length_map.
  Qed.

  Lemma ClauseComplete_sl t : ClauseComplete (sl_tree L R L' R' π' t) ↔ ClauseComplete t.
  Proof.
    unfold ClauseComplete, sl_tree. split.
    - intros H p lab n Hl Hn. apply (H p (sl_lab L R L' R' π' lab) n); [by rewrite label_at_tmap, Hl|by rewrite case_clauses_sl].
    - intros H p lab' n Hl Hn. rewrite label_at_tmap in Hl. destruct (label_at t p) as [lab|] eqn:E; [|done].
      simpl in Hl. injection Hl as <-. rewrite case_clauses_sl in Hn. by apply (H p lab n).
  Qed.
End one.

(** ** lem:subst-loc *)

(** def:avoids: no atom or region of the target is bound in [e]. *)
Definition TargetAvoids (t : Loc) (e : Expr) : Prop := ∀ n, n ∈ loc_names t → n ∉ expr_binders e.

(** lem:subst-loc for the one root [L^R] and the one target [L'^{R'.π'}],
    with the source's seven conditions:
    - a fresh target region: [R'] occurs in none of [e, Γ, Σ, C, A, N, U];
    - the target atom: [L' = L], or [L'] occurs in none of them;
    - avoidance: the target avoids [e];
    - no region-starting forms at [R]: no [letregion] binding [R], no
      [start] at [R];
    - the root case for T-LetLoc-After: every T-LetLoc-After node at
      [R]'s root position has a location of its own input pending set
      there;
    - type agreement: [typeAt(τ_{R'}, π') = τ_R], both regions in [Θ];
    - a family at [R]: [A] holds a started family there.
    The derivation is clause-complete. Nothing is assumed of the
    declarations ([WfDecl] is not used). The substituted derivation
    [sl_tree] derives exactly the substituted judgment, at the same [Θ]. *)
Theorem lem_subst_loc DD FD t Θ Γ Σ C A N U e τ Ω' L R L' R' π' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ Ω') →
  ¬ (NRegion R' ∈ expr_names e ∨ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion R')) →
  (L' = L ∨ ¬ (NAtom L' ∈ expr_names e ∨ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom L'))) →
  TargetAvoids (MkLoc L' (MkPos R' π')) e →
  NRegion R ∉ expr_binders e → R ∉ start_regions e →
  AllNodes (AfterOK R) t →
  (∃ τR τR', Θ !! R = Some τR ∧ Θ !! R' = Some τR' ∧ TypeAt DD τR' π' τR) →
  (∃ f, A !! R = Some (Started f)) →
  TValid DD FD (sl_tree L R L' R' π' t) ∧ ClauseComplete (sl_tree L R L' R' π' t) ∧
  tconcl (sl_tree L R L' R' π' t) = JExp (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ Ω')).
Proof.
  intros Hv Hcc Hc HR HL Hav HnR HnS Haf HTA (f & HA).
  assert (HRR : R ≠ R').
  { intros <-. apply HR. right. do 3 right. left. exists R, (Started f). split; [done|by left]. }
  split_and!.
  - apply (TValid_sl L R L' R' π' HRR DD FD); [done|done|by eapply free_nodes|done|].
    rewrite Hc. split_and!; [done|by exists f|]. simpl. split_and!; [|done|done].
    apply Hav. by left.
  - by apply ClauseComplete_sl.
  - by rewrite tconcl_sl, Hc.
Qed.

(** The node correspondence: the same nodes, roles and rules; each node's
    label is its original's substituted, at the original's own [Θ]. *)
Theorem lem_subst_loc_nodes L R L' R' π' t p :
  (IsNode (sl_tree L R L' R' π' t) p ↔ IsNode t p) ∧ role_at (sl_tree L R L' R' π' t) p = role_at t p ∧
  label_at (sl_tree L R L' R' π' t) p = sl_lab L R L' R' π' <$> label_at t p ∧
  ∀ lab, label_at t p = Some lab →
    rule_name (lrule (sl_lab L R L' R' π' lab)) = rule_name (lrule lab) ∧
    judg_theta (lconcl (sl_lab L R L' R' π' lab)) = judg_theta (lconcl lab).
Proof.
  split_and!; [apply IsNode_tmap|apply role_at_sl|apply label_at_tmap|].
  intros lab _. split; [apply rule_name_sl|apply judg_theta_sl].
Qed.

(** ** The result-region component of D-App's substitution *)

(** [sigma_out ts locs] is the single-root substitution of lem:subst-loc:
    the scheme's result quantifier [L^R] to the call's output location. *)
Lemma sigma_out_single ts locs σo :
  sigma_out ts locs = Some σo →
  ∃ L R L' R' π', sch_quant ts !! length (sch_args ts) = Some (L, R) ∧
    locs !! length (sch_args ts) = Some (MkLoc L' (MkPos R' π')) ∧ σo = sl_sigma L R L' R' π'.
Proof.
  unfold sigma_out. destruct (sch_quant ts !! _) as [[L R]|] eqn:Eq; [|done].
  destruct (locs !! _) as [[L' [R' π']]|] eqn:El; [|done]. intros [= <-]. by exists L, R, L', R', π'.
Qed.

(** The singleton result-location substitution of the future σ_out stage,
    on a clause-complete body derivation. The obligations are lem:subst-loc's
    seven conditions at the scheme's result root and the call's output
    target. None is derived here: in particular the root case for
    T-LetLoc-After is an obligation, not a consequence of typing, and no
    call-preservation result is assumed. *)
Corollary sigma_out_typed DD FD t Θ Γ Σ C A N U e τ Ω' ts locs σo L R L' R' π' :
  sigma_out ts locs = Some σo →
  sch_quant ts !! length (sch_args ts) = Some (L, R) → locs !! length (sch_args ts) = Some (MkLoc L' (MkPos R' π')) →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ Ω') →
  ¬ (NRegion R' ∈ expr_names e ∨ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion R')) →
  (L' = L ∨ ¬ (NAtom L' ∈ expr_names e ∨ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NAtom L'))) →
  TargetAvoids (MkLoc L' (MkPos R' π')) e →
  NRegion R ∉ expr_binders e → R ∉ start_regions e →
  AllNodes (AfterOK R) t →
  (∃ τR τR', Θ !! R = Some τR ∧ Θ !! R' = Some τR' ∧ TypeAt DD τR' π' τR) →
  (∃ f, A !! R = Some (Started f)) →
  ls_expr σo e = ls_expr (sl_sigma L R L' R' π') e ∧
  TValid DD FD (sl_tree L R L' R' π' t) ∧ ClauseComplete (sl_tree L R L' R' π' t) ∧
  tconcl (sl_tree L R L' R' π' t) = JExp (sl_ej L R L' R' π' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ Ω')).
Proof.
  intros Hs Hq Hl. unfold sigma_out in Hs. rewrite Hq, Hl in Hs. injection Hs as <-. intros.
  split; [done|]. by apply lem_subst_loc.
Qed.
