(** * The atom action: laws, agreement, and the lexical/textual agreement

    - **The two atom maps.** [repl L L_f] is not globally injective
      ([repl_not_injective]); it is injective off [L_f]
      ([repl_inj_off]); it agrees with [swp L L_f] off [L_f]
      ([repl_swp]); [swp] is an involution ([swp_invol]). When [L = L_f],
      [repl] is the identity ([repl_id]).
    - **Exact laws.** Lookup in a renamed type environment and allocation
      environment; membership in a renamed set; and the constraint
      environment's lookup law [lookup_am_cenv], exact with collisions: an
      image key is defined exactly when it has a non-colliding preimage. On
      a domain where the map is injective on keys nothing collides
      ([am_cenv_inj]).
    - **Agreement** ([am_*_agree]): two atom maps that agree on every atom
      an object names act equally on it, up to [AEnvEq] at allocation
      environments and [rtree_rel LabelEq] at trees. No functional
      extensionality is used: families are compared pointwise.
    - **Lexical and textual atom replacement** ([atom_rename_textual]): when
      no binder of [e] binds [L], the lexical [atom_rename L L_f e] is
      [am_expr (repl L L_f) e]. This settles nothing of the pending general
      decision (lexical vs textual), which concerns terms with such
      binders. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Rename Prepare Admission Coherent Results.Coherent AtomMap Results.OutputAtoms.

(** ** The atom maps *)

Lemma repl_not_injective L Lf : L ≠ Lf → repl L Lf L = repl L Lf Lf.
Proof. intros Hne. unfold repl. rewrite decide_True, decide_False; done. Qed.

Lemma repl_inj_off L Lf a b : a ≠ Lf → b ≠ Lf → repl L Lf a = repl L Lf b → a = b.
Proof. unfold repl. intros Ha Hb. repeat case_decide; congruence. Qed.

Lemma repl_swp L Lf a : a ≠ Lf → repl L Lf a = swp L Lf a.
Proof. unfold repl, swp. intros Ha. repeat case_decide; congruence. Qed.

Lemma swp_invol L Lf a : swp L Lf (swp L Lf a) = a.
Proof. unfold swp. repeat case_decide; congruence. Qed.

Lemma repl_id L a : repl L L a = a.
Proof. unfold repl. case_decide; congruence. Qed.

Lemma repl_other L Lf a : a ≠ L → repl L Lf a = a.
Proof. unfold repl. intros. by rewrite decide_False. Qed.

(** ** Exact laws *)

Section laws.
  Context (f : Atom → Atom).

  Lemma am_loc_pos l : loc_pos (am_loc f l) = loc_pos l.
  Proof. done. Qed.

  Lemma lookup_am_tenv Γ x : am_tenv f Γ !! x = am_lty f <$> Γ !! x.
  Proof. apply lookup_fmap. Qed.

  Lemma lookup_am_aenv A R : am_aenv f A !! R = am_state f <$> A !! R.
  Proof. apply lookup_fmap. Qed.

  Lemma elem_of_am_locset X x : x ∈ am_locset f X ↔ ∃ y, x = am_loc f y ∧ y ∈ X.
  Proof. apply elem_of_map. Qed.

  Lemma am_locset_elem X y : y ∈ X → am_loc f y ∈ am_locset f X.
  Proof. intros. apply elem_of_am_locset. by exists y. Qed.

  Lemma collides_spec C k :
    collides f C k = true ↔ ∃ k2 v2, C !! k2 = Some v2 ∧ k2 ≠ k ∧ am_loc f k2 = am_loc f k.
  Proof.
    unfold collides. rewrite existsb_exists. split.
    - intros (k2 & Hk2 & Hb). apply bool_decide_eq_true in Hb as [Hne Heq].
      apply elem_of_list_In, elem_of_list_fmap in Hk2 as ([k2' v2] & -> & Hkv). apply elem_of_map_to_list in Hkv.
      by exists k2', v2.
    - intros (k2 & v2 & Hk2 & Hne & Heq). exists k2. split; [|by apply bool_decide_eq_true].
      apply elem_of_list_In, elem_of_list_fmap. exists (k2, v2). split; [done|]. by apply elem_of_map_to_list.
  Qed.

  Local Lemma omap_keys_nodup (C : CEnv) (l : list (Loc * LocExpr)) :
    NoDup l.*1 → (∀ kv, kv ∈ l → C !! kv.1 = Some kv.2) →
    NoDup (omap (λ kv : Loc * LocExpr, if collides f C kv.1 then None else Some (am_loc f kv.1, am_le f kv.2)) l).*1.
  Proof.
    induction l as [|[k v] l IH]; intros Hnd Hin; simpl; [constructor|].
    apply NoDup_cons in Hnd as [Hk Hnd].
    assert (IH' := IH Hnd ltac:(intros kv Hkv; apply Hin; by right)).
    destruct (collides f C k) eqn:Hc; simpl; [done|]. constructor; [|done].
    intros ([k' v'] & Heq & Hkv)%elem_of_list_fmap. simpl in Heq.
    apply elem_of_list_omap in Hkv as ([k2 v2] & Hkv2 & Hom). simpl in Hom.
    destruct (collides f C k2) eqn:Hc2; [done|]. injection Hom as <- <-.
    assert (Hne : k2 ≠ k) by (intros ->; apply Hk; apply elem_of_list_fmap; by exists (k, v2)).
    pose proof (Hin (k2, v2) ltac:(by right)) as Hl2. simpl in Hl2.
    assert (collides f C k = true) as Hcc; [|by rewrite Hcc in Hc].
    apply collides_spec. by exists k2, v2.
  Qed.

  (** The constraint environment's image, exactly: a key [k'] of the
      image holds [v'] iff some non-colliding key of [C] maps to it, its
      entry to [v']. A colliding key is in no entry of the image. *)
  Theorem lookup_am_cenv C k' v' :
    am_cenv f C !! k' = Some v' ↔
    ∃ k v, C !! k = Some v ∧ collides f C k = false ∧ k' = am_loc f k ∧ v' = am_le f v.
  Proof.
    unfold am_cenv. rewrite <-elem_of_list_to_map.
    2:{ apply omap_keys_nodup; [apply NoDup_fst_map_to_list|]. intros [k v] Hkv. by apply elem_of_map_to_list. }
    rewrite elem_of_list_omap. split.
    - intros ([k v] & Hkv & Hom). simpl in Hom. destruct (collides f C k) eqn:Hc; [done|].
      injection Hom as <- <-. apply elem_of_map_to_list in Hkv. by exists k, v.
    - intros (k & v & Hk & Hc & -> & ->). exists (k, v). split; [by apply elem_of_map_to_list|]. simpl. by rewrite Hc.
  Qed.

  (** Where the map is injective on the keys of [C], nothing collides and
      the image is the pointwise image. *)
  Definition KeyInj (C : CEnv) : Prop := ∀ k1 k2, is_Some (C !! k1) → is_Some (C !! k2) → am_loc f k1 = am_loc f k2 → k1 = k2.

  Lemma collides_inj C k : KeyInj C → is_Some (C !! k) → collides f C k = false.
  Proof.
    intros Hinj Hk. destruct (collides f C k) eqn:Hc; [|done].
    apply collides_spec in Hc as (k2 & v2 & Hk2 & Hne & Heq). exfalso. apply Hne. apply Hinj; [by eexists|done|done].
  Qed.

  (** At a key [k] no other key of [C] shares an image with, the image
      holds [k]'s entry's image there. *)
  Theorem am_cenv_inj C k :
    (∀ k2, is_Some (C !! k2) → am_loc f k2 = am_loc f k → k2 = k) → am_cenv f C !! am_loc f k = am_le f <$> C !! k.
  Proof.
    intros Hk. destruct (C !! k) as [v|] eqn:HCk; simpl.
    - apply lookup_am_cenv. exists k, v. split_and!; [done| |done|done].
      destruct (collides f C k) eqn:Hc; [|done]. apply collides_spec in Hc as (k2 & v2 & Hk2 & Hne & Heq).
      exfalso. apply Hne. apply Hk; [by eexists|done].
    - destruct (am_cenv f C !! am_loc f k) as [v'|] eqn:H; [|done].
      apply lookup_am_cenv in H as (k2 & v2 & Hk2 & _ & Heq & _).
      assert (k2 = k) as -> by (apply Hk; [by eexists|done]). congruence.
  Qed.
End laws.

(** ** Agreement of two atom maps *)

Section agree.
  Context (f g : Atom → Atom).

  Lemma am_loc_agree l : f (loc_atom l) = g (loc_atom l) → am_loc f l = am_loc g l.
  Proof. unfold am_loc. by intros ->. Qed.

  Lemma am_lty_agree t : (∀ L, NAtom L ∈ lty_names t → f L = g L) → am_lty f t = am_lty g t.
  Proof. intros H. unfold am_lty. rewrite am_loc_agree; [done|]. apply H. unfold lty_names, loc_names. by left. Qed.

  Lemma am_le_agree le : (∀ L, NAtom L ∈ locexpr_names le → f L = g L) → am_le f le = am_le g le.
  Proof.
    destruct le; simpl; intros H; [done| | |].
    - rewrite am_loc_agree; [done|]. apply H. by left.
    - rewrite am_lty_agree; [done|]. intros L HL. by apply H.
    - rewrite am_loc_agree, am_lty_agree; [done| |]; intros; apply H; set_solver.
  Qed.

  Lemma am_val_agree v : (∀ L, NAtom L ∈ val_names v → f L = g L) → am_val f v = am_val g v.
  Proof. destruct v; simpl; intros H; [done|]. rewrite am_loc_agree; [done|]. apply H. by left. Qed.

  Local Lemma fmap_agree {A} (h1 h2 : A → A) (l : list A) : (∀ x, x ∈ l → h1 x = h2 x) → h1 <$> l = h2 <$> l.
  Proof. intros H. apply list_fmap_ext. intros i x Hx. apply H. by eapply elem_of_list_lookup_2. Qed.

  Lemma am_expr_agree e : (∀ L, NAtom L ∈ expr_names e → f L = g L) → am_expr f e = am_expr g e.
  Proof.
    induction e using Expr_ind' with
      (Q := λ p, (∀ L, NAtom L ∈ pat_names p → f L = g L) → am_pat f p = am_pat g p); simpl; intros Hn.
    - by rewrite am_val_agree.
    - f_equal.
      + apply fmap_agree. intros l Hl. apply am_loc_agree, Hn. apply elem_of_cons. right. apply elem_of_app. left.
        apply elem_of_list_join. exists (loc_names l). split; [by left|]. by apply elem_of_list_fmap_1.
      + apply fmap_agree. intros v Hv. apply am_val_agree. intros L HL. apply Hn. apply elem_of_cons. right.
        apply elem_of_app. right. by apply (val_names_args v).
    - f_equal.
      + apply am_loc_agree, Hn. by left.
      + apply fmap_agree. intros v Hv. apply am_val_agree. intros L HL. apply Hn. do 2 apply elem_of_list_further.
        by apply (val_names_args v).
    - rewrite am_lty_agree, IHe1, IHe2; [done| | |]; intros L HL; apply Hn; set_solver.
    - rewrite am_loc_agree, am_le_agree, IHe; [done| | |]; intros; apply Hn; set_solver.
    - rewrite IHe; [done|]. intros L HL. apply Hn. set_solver.
    - rewrite am_val_agree; [|intros L HL; apply Hn; set_solver]. f_equal.
      induction H as [|p pats Hp _ IHp]; simpl; [done|]. f_equal.
      + apply Hp. intros L HL. apply Hn. simpl. set_solver.
      + apply IHp. intros L HL. apply Hn. simpl in *. set_solver.
    - f_equal; [|apply IHe; intros L HL; apply Hn; set_solver].
      apply fmap_agree. intros [x t] Hb. unfold am_binder. simpl. rewrite am_lty_agree; [done|].
      intros L HL. apply Hn. apply elem_of_app. left. apply elem_of_list_join. exists (NVar x :: lty_names t).
      split; [by right|]. by apply elem_of_list_fmap_1 with (f := λ b : Var * LTy, NVar b.1 :: lty_names b.2) (x := (x, t)).
  Qed.

  Lemma am_tenv_agree Γ : (∀ L, NAtom L ∈ tenv_names Γ → f L = g L) → am_tenv f Γ = am_tenv g Γ.
  Proof.
    intros H. apply map_eq. intros x. rewrite !lookup_am_tenv. destruct (Γ !! x) as [t|] eqn:Hx; simpl; [|done].
    f_equal. apply am_lty_agree. intros L HL. apply H. apply elem_of_tenv_names. exists x, t. by split; [|right].
  Qed.

  Lemma am_locset_agree X : (∀ L, NAtom L ∈ locset_names X → f L = g L) → am_locset f X = am_locset g X.
  Proof.
    intros H. apply set_eq. intros x. rewrite !elem_of_am_locset. split; intros (y & -> & Hy); exists y;
      (split; [|done]); [|symmetry]; apply am_loc_agree, H, atom_locset; by exists y.
  Qed.

  Local Lemma omap_agree {A B} (h1 h2 : A → option B) (l : list A) : (∀ x, x ∈ l → h1 x = h2 x) → omap h1 l = omap h2 l.
  Proof.
    intros H. apply list_omap_ext. apply Forall2_same_length_lookup. split; [done|].
    intros i x y Hx Hy. rewrite Hx in Hy. injection Hy as <-. apply H. by eapply elem_of_list_lookup_2.
  Qed.

  Local Lemma existsb_agree {A} (p q : A → bool) (l : list A) : (∀ x, x ∈ l → p x = q x) → existsb p l = existsb q l.
  Proof.
    induction l as [|x l IH]; intros H; simpl; [done|].
    assert (IH' : existsb p l = existsb q l) by (apply IH; intros y Hy; apply H; by right).
    rewrite (H x ltac:(by left)), IH'. done.
  Qed.

  Lemma am_cenv_agree C : (∀ L, NAtom L ∈ cenv_names C → f L = g L) → am_cenv f C = am_cenv g C.
  Proof.
    intros H. assert (Hk : ∀ k v, C !! k = Some v → am_loc f k = am_loc g k).
    { intros k v Hkv. apply am_loc_agree, H, elem_of_cenv_names. exists k, v. split; [done|]. left. by left. }
    assert (Hv : ∀ k v, C !! k = Some v → am_le f v = am_le g v).
    { intros k v Hkv. apply am_le_agree. intros L HL. apply H, elem_of_cenv_names. exists k, v. by split; [|right]. }
    unfold am_cenv. f_equal. apply omap_agree. intros [k v] Hkv%elem_of_map_to_list. simpl.
    assert (Hc : collides f C k = collides g C k).
    { unfold collides. apply existsb_agree. intros k2 ([k2' v2] & -> & Hk2)%elem_of_list_fmap.
      apply elem_of_map_to_list in Hk2. simpl. by rewrite (Hk _ _ Hk2), (Hk _ _ Hkv). }
    rewrite Hc. destruct (collides g C k); [done|]. by rewrite (Hk _ _ Hkv), (Hv _ _ Hkv).
  Qed.

  Lemma am_aenv_agree A : (∀ L, AEnvOcc A (NAtom L) → f L = g L) → AEnvEq (am_aenv f A) (am_aenv g A).
  Proof.
    intros H R. rewrite !lookup_am_aenv. destruct (A !! R) as [[|F]|] eqn:HR; simpl; [done| |done].
    intros π. unfold am_fam. destruct (F π) as [L|] eqn:HF; simpl; [|done]. f_equal. apply H.
    exists R, (Started F). split; [done|]. right. simpl. by exists π, L.
  Qed.

  Lemma am_alctx_agree Ω : (∀ L, OutOcc Ω (NAtom L) → f L = g L) → AlCtxEq (am_alctx f Ω) (am_alctx g Ω).
  Proof.
    intros H. split_and!; simpl.
    - apply am_aenv_agree. intros L HL. apply H. by left.
    - apply am_locset_agree. intros L HL. apply H. by right; left.
    - apply am_locset_agree. intros L HL. apply H. by right; right.
  Qed.

  Lemma am_tyctx_agree G : (∀ L, NAtom L ∈ tenv_names (tc_G G) ∨ NAtom L ∈ locset_names (tc_S G) ∨
      NAtom L ∈ cenv_names (tc_C G) → f L = g L) → am_tyctx f G = am_tyctx g G.
  Proof.
    intros H. unfold am_tyctx. rewrite am_tenv_agree, am_locset_agree, am_cenv_agree; [done| | |];
      intros L HL; apply H; tauto.
  Qed.

  Lemma am_static_agree G Ω :
    (∀ L, StaticOcc G Ω (NAtom L) → f L = g L) → am_tyctx f G = am_tyctx g G ∧ AlCtxEq (am_alctx f Ω) (am_alctx g Ω).
  Proof.
    intros H. split.
    - apply am_tyctx_agree. intros L HL. apply H. unfold StaticOcc. tauto.
    - apply am_alctx_agree. intros L HL. apply H. unfold StaticOcc, OutOcc in *. tauto.
  Qed.

  Lemma am_pat_agree p : (∀ L, NAtom L ∈ pat_names p → f L = g L) → am_pat f p = am_pat g p.
  Proof.
    intros H. assert (He := am_expr_agree (ECase (VVar (MkVar 0)) [p])). simpl in He.
    assert (am_expr f (ECase (VVar (MkVar 0)) [p]) = am_expr g (ECase (VVar (MkVar 0)) [p])) as E.
    { apply am_expr_agree. intros L HL. simpl in HL. apply H. set_solver. }
    simpl in E. by injection E.
  Qed.

  (** A label's every atom ([LabelOcc]) mapped alike gives equivalent
      labels. *)
  Lemma am_lab_agree lab : (∀ L, LabelOcc lab L → f L = g L) → LabelEq (am_lab f lab) (am_lab g lab).
  Proof.
    destruct lab as [r J]. intros H. split.
    - simpl. destruct r; simpl; try done.
      + f_equal; apply list_fmap_ext; intros i x Hx; apply H; do 3 right; simpl;
          [left|right]; by eapply elem_of_list_lookup_2.
      + apply am_alctx_agree. intros L HL. apply H. by do 3 right.
      + f_equal. apply am_lty_agree. intros L HL. apply H. by do 3 right.
      + f_equal. apply H. by do 3 right.
      + split; [apply am_aenv_agree|apply am_locset_agree]; intros L HL; apply H; do 3 right; simpl; tauto.
    - simpl. destruct J as [[Θ G Ω e t Ω']|[Θ s G Ω p t Ω']| |]; simpl; try done.
      + destruct (am_static_agree G Ω) as [HG HΩ]; [intros L HL; apply H; left; simpl; by right|].
        split_and!; [done|done|done| | |].
        * apply am_expr_agree. intros L HL. apply H. left. by left.
        * apply am_lty_agree. intros L HL. apply H. by right; right; left.
        * apply am_alctx_agree. intros L HL. apply H. by right; left.
      + destruct (am_static_agree G Ω) as [HG HΩ]; [intros L HL; apply H; left; simpl; by right; left|].
        split_and!; [done| |done|done| | |].
        * apply am_lty_agree. intros L HL. apply H. left. by right; right.
        * apply am_pat_agree. intros L HL. apply H. left. by left.
        * apply am_lty_agree. intros L HL. apply H. by right; right; left.
        * apply am_alctx_agree. intros L HL. apply H. by right; left.
  Qed.

  (** At every node: equivalent trees, node for node. *)
  Theorem am_tree_agree t :
    (∀ p lab L, label_at t p = Some lab → LabelOcc lab L → f L = g L) →
    rtree_rel LabelEq (am_tree f t) (am_tree g t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros H. unfold am_tree. cbn [tmap].
    rewrite rtree_rel_node. split.
    - apply am_lab_agree. intros L HL. by apply (H [] lab).
    - apply Forall2_same_length_lookup. split; [by rewrite !length_map|].
      intros i k1 k2 Hk1 Hk2. rewrite list_lookup_map_std in Hk1, Hk2.
      destruct (ks !! i) as [k|] eqn:Hk; simpl in Hk1, Hk2; [|done]. injection Hk1 as <-. injection Hk2 as <-.
      rewrite Forall_forall in IH. apply (IH k ltac:(by eapply elem_of_list_lookup_2)).
      intros p lab' L Hl HL. apply (H (i :: p) lab'); [|done]. unfold label_at in *. rewrite subtree_at_cons. simpl.
      by rewrite Hk.
  Qed.
End agree.

(** ** Lexical and textual atom replacement *)

Section lexical.
  Context (L Lf : Atom).
  Local Notation Γ1 := [(NAtom L, NAtom Lf)].

  Lemma ren_atom_one a : ren_atom Γ1 a = repl L Lf a.
  Proof. unfold ren_atom, repl. simpl. destruct (decide (NAtom L = NAtom a)) as [[= ->]|Hne]; simpl.
    - by rewrite decide_True.
    - rewrite decide_False; [done|]. intros ->. by apply Hne. Qed.

  Lemma ren_pos_one ρ : ren_pos Γ1 ρ = ρ.
  Proof. destruct ρ. unfold ren_pos, ren_region. simpl. done. Qed.

  Lemma ren_loc_one l : ren_loc Γ1 l = am_loc (repl L Lf) l.
  Proof. unfold ren_loc, am_loc. by rewrite ren_atom_one, ren_pos_one. Qed.

  Lemma ren_lty_one t : ren_lty Γ1 t = am_lty (repl L Lf) t.
  Proof. unfold ren_lty, am_lty. by rewrite ren_loc_one. Qed.

  Lemma ren_le_one le : ren_le Γ1 le = am_le (repl L Lf) le.
  Proof.
    destruct le; simpl; rewrite ?ren_loc_one, ?ren_lty_one; try done.
  Qed.

  Lemma ren_val_one v : ren_val Γ1 v = am_val (repl L Lf) v.
  Proof. destruct v; simpl; [|by rewrite ren_loc_one]. done. Qed.

  Lemma shadow_one ns : NAtom L ∉ ns → shadow ns Γ1 = Γ1.
  Proof. intros H. unfold shadow. rewrite filter_cons_True; [done|done]. Qed.

  (** Where no binder of [e] binds [L], the lexical renaming of D-LetLoc-*
      is the textual replacement: no shadowing ever applies, and every
      binder, being distinct from [L], is fixed by both. *)
  Theorem atom_rename_textual e : NAtom L ∉ expr_binders e → atom_rename L Lf e = am_expr (repl L Lf) e.
  Proof.
    unfold atom_rename.
    induction e using Expr_ind' with
      (Q := λ p, NAtom L ∉ pat_binders_names p → rn_pat Γ1 p = am_pat (repl L Lf) p); simpl; intros Hb.
    - by rewrite ren_val_one.
    - f_equal; apply list_fmap_ext; intros; [apply ren_loc_one|apply ren_val_one].
    - rewrite ren_loc_one. f_equal. apply list_fmap_ext. intros. apply ren_val_one.
    - rewrite ren_lty_one, shadow_one, IHe1, IHe2; [done|set_solver|set_solver|set_solver].
    - rewrite shadow_one, IHe, ren_le_one; [|set_solver|set_solver].
      f_equal. unfold am_loc. rewrite ren_pos_one. f_equal. rewrite repl_other; [done|]. intros <-. apply Hb. by left.
    - rewrite shadow_one, IHe; [done|set_solver|set_solver].
    - rewrite ren_val_one. f_equal. induction H as [|p pats Hp _ IHp]; simpl; [done|].
      simpl in Hb. f_equal; [apply Hp; set_solver|apply IHp; set_solver].
    - rewrite shadow_one, IHe; [|set_solver|].
      2:{ intros Hin. apply Hb. unfold binder_names in Hin. apply elem_of_app. left. done. }
      f_equal. apply list_fmap_ext. intros i [x t] Hi. unfold rn_binder, am_binder, am_lty, am_loc. simpl.
      rewrite ren_pos_one, repl_other; [done|]. intros <-. apply Hb. apply elem_of_app. left.
      apply elem_of_list_join. exists [NVar x; NAtom (loc_atom (lty_loc t))]. split; [by right; left|].
      apply elem_of_list_fmap. exists (x, t). split; [done|]. by eapply elem_of_list_lookup_2.
  Qed.
End lexical.
