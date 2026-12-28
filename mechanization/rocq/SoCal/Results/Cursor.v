(** * Paths, types at paths, and the projection laws

    def:pathsof and def:typeat (functionality, domain, composition),
    lem:cursor-proj, the cursor sorts the operations of def:cursor-ops
    preserve, and the characterization of def:zerocursor. No hypothesis on
    the declarations is needed here: [TypeOfField]'s own uniqueness clause
    makes it functional. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors.

Section results.
  Context {DD : Decls}.

  (** ** Paths and [typeAt] *)

  (** [typeAt] is a partial function. *)
  Lemma TypeAt_functional τ π τ1 τ2 :
    TypeAt DD τ π τ1 → TypeAt DD τ π τ2 → τ1 = τ2.
  Proof.
    intros H1. revert τ2. induction H1 as [τ|τ τj τ' κ π _ Htf _ IH]; intros τ2 H2;
      inversion H2; subst; [done|].
    apply IH. by rewrite (TypeOfField_functional _ _ _ _ Htf ltac:(eassumption)).
  Qed.

  (** [typeAt(τ, π)] is defined exactly at the paths of [τ] (def:typeat):
      where defined, [π ∈ paths(τ)] ... *)
  Lemma TypeAt_PathOf τ π τ' : TypeAt DD τ π τ' → PathOf DD τ π.
  Proof. induction 1; econstructor; eauto. Qed.

  (** ... and at every path of [τ] it is defined. *)
  Lemma PathOf_TypeAt τ π : PathOf DD τ π → ∃ τ', TypeAt DD τ π τ'.
  Proof.
    induction 1 as [τ|τ τj κ π Hf Htf _ [τ' IH]]; [by eexists; constructor|].
    exists τ'. econstructor; eauto.
  Qed.

  Lemma PathOf_iff_TypeAt τ π : PathOf DD τ π ↔ ∃ τ', TypeAt DD τ π τ'.
  Proof. split; [apply PathOf_TypeAt|intros [? ?]; by eapply TypeAt_PathOf]. Qed.

  Lemma PathOf_cons_inv τ κ π :
    PathOf DD τ (κ :: π) →
    InFac DD τ κ ∧ ∃ τj, TypeOfField DD (kcon κ) (kidx κ) τj ∧ PathOf DD τj π.
  Proof. inversion 1; subst. eauto. Qed.

  Lemma TypeAt_cons_inv τ κ π τ' :
    TypeAt DD τ (κ :: π) τ' →
    InFac DD τ κ ∧ ∃ τj, TypeOfField DD (kcon κ) (kidx κ) τj ∧ TypeAt DD τj π τ'.
  Proof. inversion 1; subst. eauto. Qed.

  Lemma TypeAt_nil_inv τ τ' : TypeAt DD τ [] τ' → τ' = τ.
  Proof. by inversion 1. Qed.

  (** [typeAt] composes along a concatenation of paths. *)
  Lemma TypeAt_app τ π0 τ0 π1 τ1 :
    TypeAt DD τ π0 τ0 → TypeAt DD τ0 π1 τ1 → TypeAt DD τ (π0 ++ π1) τ1.
  Proof. induction 1; simpl; [done|]. intros. econstructor; eauto. Qed.

  Lemma TypeAt_app_inv τ π0 π1 τ1 :
    TypeAt DD τ (π0 ++ π1) τ1 → ∃ τ0, TypeAt DD τ π0 τ0 ∧ TypeAt DD τ0 π1 τ1.
  Proof.
    revert τ. induction π0 as [|κ π0 IH]; intros τ H; simpl in *.
    - exists τ. split; [constructor|done].
    - apply TypeAt_cons_inv in H as (Hf & τj & Htf & H).
      destruct (IH _ H) as (τ0 & H0 & H1). exists τ0. split; [econstructor; eauto|done].
  Qed.

  (** A path of [typeAt(τ, π₀)] extends [π₀] to a path of [τ]. *)
  Lemma PathOf_app τ π0 τ0 π1 :
    TypeAt DD τ π0 τ0 → PathOf DD τ0 π1 → PathOf DD τ (π0 ++ π1).
  Proof. induction 1; simpl; [done|]. intros. econstructor; eauto. Qed.

  (** Splitting a path of [τ]: its prefix is a path of [τ] and its suffix a
      path of the type the prefix reaches. *)
  Lemma PathOf_app_inv τ π0 π1 :
    PathOf DD τ (π0 ++ π1) → ∃ τ0, TypeAt DD τ π0 τ0 ∧ PathOf DD τ0 π1.
  Proof.
    revert τ. induction π0 as [|κ π0 IH]; intros τ H; simpl in *.
    - exists τ. split; [constructor|done].
    - apply PathOf_cons_inv in H as (Hf & τj & Htf & H).
      destruct (IH _ H) as (τ0 & H0 & H1). exists τ0. split; [econstructor; eauto|done].
  Qed.

  (** ** Cursor formation *)

  Lemma IsCursor_dom τ c κ : IsCursor DD τ c → is_Some (cur_sub c !! κ) ↔ InFac DD τ κ.
  Proof. by inversion 1. Qed.

  (** The entry of a cursor of [τ] at a factored position is a cursor of the
      field type there. *)
  Lemma IsCursor_sub τ c κ τj :
    IsCursor DD τ c → InFac DD τ κ → TypeOfField DD (kcon κ) (kidx κ) τj →
    ∃ c', cur_sub c !! κ = Some c' ∧ IsCursor DD τj c'.
  Proof.
    intros Hc Hf Htf. inversion Hc as [τ' i s fty Hdom Hty Hsub]; subst; simpl.
    destruct (proj2 (Hdom κ) Hf) as [c' Hc']. exists c'. split; [done|].
    rewrite <-(TypeOfField_functional _ _ _ _ (Hty _ _ Hc') Htf). by eapply Hsub.
  Qed.

  (** Projection preserves cursor sorts: a cursor of [τ] projects, at every
      path [π] of [τ], to a cursor of [typeAt(τ, π)]; in particular [c↓π] is
      defined there. *)
  Lemma IsCursor_proj τ c π τ' :
    IsCursor DD τ c → TypeAt DD τ π τ' → ∃ c', proj c π = Some c' ∧ IsCursor DD τ' c'.
  Proof.
    intros Hc Ht. revert c Hc. induction Ht as [τ|τ τj τ' κ π Hf Htf _ IH]; intros c Hc.
    - by exists c.
    - destruct (IsCursor_sub _ _ _ _ Hc Hf Htf) as (c1 & Hc1 & Hcur1).
      rewrite proj_cons, Hc1. simpl. by apply IH.
  Qed.

  (** For a cursor of [τ], [c↓π] is defined exactly at the paths of [τ]. *)
  Lemma proj_defined_iff τ c π :
    IsCursor DD τ c → is_Some (proj c π) ↔ PathOf DD τ π.
  Proof.
    intros Hc. split.
    - revert τ c Hc. induction π as [|κ π IH]; intros τ c Hc Hd; [constructor|].
      rewrite proj_cons in Hd.
      destruct (cur_sub c !! κ) as [c1|] eqn:Hc1; simpl in Hd; [|by destruct Hd].
      inversion Hc as [τ' i s fty Hdom Hty Hsub]; subst; simpl in Hc1.
      econstructor; [apply Hdom; by eexists|by eapply Hty|].
      eapply IH; [by eapply Hsub|done].
    - intros Hp. destruct (PathOf_TypeAt _ _ Hp) as [τ' Ht].
      destruct (IsCursor_proj _ _ _ _ Hc Ht) as (c' & -> & _). by eexists.
  Qed.

  (** [c[(K,j) := g]] is a cursor of [τ] when [c] is, [(K,j) ∈ Fac(τ)], and
      [g] is a cursor of [TypeOfField(K,j)]: the signature of
      def:cursor-ops. *)
  Lemma replace_IsCursor τ c κ τj g :
    IsCursor DD τ c → InFac DD τ κ → TypeOfField DD (kcon κ) (kidx κ) τj →
    IsCursor DD τj g → IsCursor DD τ (replace c κ g).
  Proof.
    intros Hc Hf Htf Hg. inversion Hc as [τ' i s fty Hdom Hty Hsub]; subst.
    unfold replace; simpl.
    apply (IsCursor_mk _ _ _ _ (λ k, if decide (k = κ) then τj else fty k)).
    - intros k. destruct (decide (k = κ)) as [->|Hne].
      + rewrite lookup_insert. split; [done|by eexists].
      + rewrite lookup_insert_ne by done. apply Hdom.
    - intros k c'. destruct (decide (k = κ)) as [->|Hne].
      + done.
      + rewrite lookup_insert_ne by done. apply Hty.
    - intros k c'. destruct (decide (k = κ)) as [->|Hne].
      + rewrite lookup_insert. by intros [= <-].
      + rewrite lookup_insert_ne by done. apply Hsub.
  Qed.

  (** [tagNext(c)] is a cursor of [τ] when [c] is. *)
  Lemma tag_next_IsCursor τ c : IsCursor DD τ c → IsCursor DD τ (tag_next c).
  Proof. inversion 1; subst. unfold tag_next; simpl. econstructor; eauto. Qed.

  (** ** lem:cursor-proj (Projection laws) *)

  (** Item 1, composition. For [c : LayoutCursor(τ)], [π₀ ∈ paths(τ)] with
      [typeAt(τ, π₀) = τ₀], and [π₁ ∈ paths(τ₀)]: [π₀.π₁ ∈ paths(τ)];
      [typeAt(τ, π₀.π₁) = typeAt(τ₀, π₁)], both defined; [c↓π₀] is a cursor
      [c₀] of [τ₀], and [c↓(π₀.π₁) = c₀↓π₁], both defined and a cursor of
      that common type; and so [c(π₀.π₁) = c₀(π₁)]. *)
  Theorem lem_cursor_proj_compose τ c π0 τ0 π1 :
    IsCursor DD τ c → PathOf DD τ π0 → TypeAt DD τ π0 τ0 → PathOf DD τ0 π1 →
    PathOf DD τ (π0 ++ π1) ∧
    (∀ τ1, TypeAt DD τ (π0 ++ π1) τ1 ↔ TypeAt DD τ0 π1 τ1) ∧
    ∃ c0, proj c π0 = Some c0 ∧ IsCursor DD τ0 c0 ∧
    ∃ c1 τ1, proj c0 π1 = Some c1 ∧ proj c (π0 ++ π1) = Some c1 ∧
      TypeAt DD τ (π0 ++ π1) τ1 ∧ TypeAt DD τ0 π1 τ1 ∧ IsCursor DD τ1 c1 ∧
      root_at c (π0 ++ π1) = Some (cur_idx c1) ∧ root_at c0 π1 = Some (cur_idx c1).
  Proof.
    intros Hc _ H0 H1. split; [by eapply PathOf_app|]. split.
    { intros τ1. split.
      - intros Ht. destruct (TypeAt_app_inv _ _ _ _ Ht) as (τ0' & H0' & H1').
        by rewrite (TypeAt_functional _ _ _ _ H0 H0').
      - intros Ht. by eapply TypeAt_app. }
    destruct (IsCursor_proj _ _ _ _ Hc H0) as (c0 & Hp0 & Hc0).
    exists c0. split_and!; [done|done|].
    destruct (PathOf_TypeAt _ _ H1) as [τ1 Ht1].
    destruct (IsCursor_proj _ _ _ _ Hc0 Ht1) as (c1 & Hp1 & Hc1).
    exists c1, τ1. split_and!; [done| |by eapply TypeAt_app|done|done| |].
    - by rewrite proj_app, Hp0.
    - by rewrite root_at_app, Hp0; simpl; unfold root_at; rewrite Hp1.
    - by unfold root_at; rewrite Hp1.
  Qed.

  (** Item 2, replacement. For [κ = (K,j) ∈ Fac(τ)] with
      [TypeOfField(K,j) = τj] and [g : LayoutCursor(τj)], [c* = c[κ := g]]
      is a cursor of [τ]; [c*(ε) = c(ε)] (the root index; [c*↓ε = c*] is the
      whole cursor, which the operation changes); [c*↓π = c↓π] at every
      non-empty [π ∈ paths(τ)] whose first key is not [κ]; and
      [c*↓(κ.π₁) = g↓π₁] at every [π₁ ∈ paths(τj)]. Each projection named
      is defined. *)
  Theorem lem_cursor_proj_replace τ c κ τj g :
    IsCursor DD τ c → InFac DD τ κ → TypeOfField DD (kcon κ) (kidx κ) τj →
    IsCursor DD τj g →
    IsCursor DD τ (replace c κ g) ∧
    root_at (replace c κ g) [] = root_at c [] ∧
    (∀ κ' π, PathOf DD τ (κ' :: π) → κ' ≠ κ →
      is_Some (proj c (κ' :: π)) ∧ proj (replace c κ g) (κ' :: π) = proj c (κ' :: π)) ∧
    (∀ π1, PathOf DD τj π1 →
      is_Some (proj g π1) ∧ proj (replace c κ g) (κ :: π1) = proj g π1).
  Proof.
    intros Hc Hf Htf Hg. split_and!.
    - by eapply replace_IsCursor.
    - done.
    - intros κ' π Hp Hne. split; [by apply (proj_defined_iff τ)|].
      rewrite !proj_cons. by rewrite replace_lookup_ne.
    - intros π1 Hp. split; [by apply (proj_defined_iff τj)|].
      rewrite proj_cons, replace_lookup_eq. done.
  Qed.

  (** Item 3, tag advance. [tagNext(c)] is a cursor of [τ];
      [tagNext(c)(ε) = c(ε) + 1] (the root index; [tagNext(c)↓ε] is the
      whole cursor, which the operation changes); and
      [tagNext(c)↓π = c↓π] at every non-empty [π ∈ paths(τ)], both
      defined. *)
  Theorem lem_cursor_proj_tag_next τ c :
    IsCursor DD τ c →
    IsCursor DD τ (tag_next c) ∧
    (∃ i, root_at c [] = Some i ∧ root_at (tag_next c) [] = Some (i + 1)) ∧
    (∀ κ π, PathOf DD τ (κ :: π) →
      is_Some (proj c (κ :: π)) ∧ proj (tag_next c) (κ :: π) = proj c (κ :: π)).
  Proof.
    intros Hc. split_and!.
    - by apply tag_next_IsCursor.
    - exists (cur_idx c). split; [done|]. rewrite root_at_nil, tag_next_idx. done.
    - intros κ π Hp. split; [by apply (proj_defined_iff τ)|]. done.
  Qed.

  (** lem:cursor-proj, the three items together, for [c : LayoutCursor(τ)]. *)
  Theorem lem_cursor_proj τ c :
    IsCursor DD τ c →
    (∀ π0 τ0 π1, PathOf DD τ π0 → TypeAt DD τ π0 τ0 → PathOf DD τ0 π1 →
      PathOf DD τ (π0 ++ π1) ∧
      (∀ τ1, TypeAt DD τ (π0 ++ π1) τ1 ↔ TypeAt DD τ0 π1 τ1) ∧
      ∃ c0, proj c π0 = Some c0 ∧ IsCursor DD τ0 c0 ∧
      ∃ c1 τ1, proj c0 π1 = Some c1 ∧ proj c (π0 ++ π1) = Some c1 ∧
        TypeAt DD τ (π0 ++ π1) τ1 ∧ TypeAt DD τ0 π1 τ1 ∧ IsCursor DD τ1 c1 ∧
        root_at c (π0 ++ π1) = Some (cur_idx c1) ∧ root_at c0 π1 = Some (cur_idx c1)) ∧
    (∀ κ τj g, InFac DD τ κ → TypeOfField DD (kcon κ) (kidx κ) τj → IsCursor DD τj g →
      IsCursor DD τ (replace c κ g) ∧
      root_at (replace c κ g) [] = root_at c [] ∧
      (∀ κ' π, PathOf DD τ (κ' :: π) → κ' ≠ κ →
        is_Some (proj c (κ' :: π)) ∧ proj (replace c κ g) (κ' :: π) = proj c (κ' :: π)) ∧
      (∀ π1, PathOf DD τj π1 →
        is_Some (proj g π1) ∧ proj (replace c κ g) (κ :: π1) = proj g π1)) ∧
    (IsCursor DD τ (tag_next c) ∧
      (∃ i, root_at c [] = Some i ∧ root_at (tag_next c) [] = Some (i + 1)) ∧
      (∀ κ π, PathOf DD τ (κ :: π) →
        is_Some (proj c (κ :: π)) ∧ proj (tag_next c) (κ :: π) = proj c (κ :: π))).
  Proof.
    intros Hc. split; [|split].
    - intros. by apply lem_cursor_proj_compose.
    - intros. by apply lem_cursor_proj_replace.
    - by apply lem_cursor_proj_tag_next.
  Qed.

  (** ** Equality of cursors read through their paths *)

  (** A cursor of [τ] is determined by its root index at every path of [τ]:
      the observation [c(π)] of def:cursor-ops separates cursors of one
      sort. *)
  Lemma IsCursor_ext τ c1 c2 :
    IsCursor DD τ c1 → IsCursor DD τ c2 →
    (∀ π, PathOf DD τ π → root_at c1 π = root_at c2 π) → c1 = c2.
  Proof.
    intros H1. revert c2.
    induction H1 as [τ i s fty Hdom Hty Hsub IH]; intros c2 H2 Hroot.
    inversion H2 as [τ' i2 s2 fty2 Hdom2 Hty2 Hsub2]; subst.
    apply cursor_eq_iff; simpl. split.
    { specialize (Hroot [] (PathOf_nil _ _)). by injection Hroot. }
    intros κ. destruct (s !! κ) as [c'|] eqn:Hc'.
    - assert (Hf : InFac DD τ κ) by (apply Hdom; by eexists).
      destruct (proj2 (Hdom2 κ) Hf) as [c2' Hc2']. rewrite Hc2'. f_equal.
      pose proof (TypeOfField_functional _ _ _ _ (Hty _ _ Hc') (Hty2 _ _ Hc2')) as Hfty.
      apply (IH _ _ Hc'); [rewrite Hfty; by eapply Hsub2|].
      intros π Hp. specialize (Hroot (κ :: π) (PathOf_cons _ _ _ _ _ Hf (Hty _ _ Hc') Hp)).
      unfold root_at in Hroot |- *. rewrite !proj_cons in Hroot; simpl in Hroot.
      by rewrite Hc', Hc2' in Hroot.
    - destruct (s2 !! κ) as [c2'|] eqn:Hc2'; [|done].
      exfalso. assert (Hf : InFac DD τ κ) by (apply Hdom2; by eexists).
      destruct (proj2 (Hdom κ) Hf) as [? Hs]. congruence.
  Qed.

  (** ** The zero cursor (def:zerocursor) *)

  Lemma IsZeroCursor_IsCursor τ c : IsZeroCursor DD τ c → IsCursor DD τ c.
  Proof. induction 1; econstructor; eauto. Qed.

  (** [zeroCursor(τ)↓π] has root index [0] at every [π ∈ paths(τ)]. *)
  Lemma IsZeroCursor_root_at τ c π :
    IsZeroCursor DD τ c → PathOf DD τ π → root_at c π = Some 0.
  Proof.
    intros Hz Hp. revert c Hz. induction Hp as [τ|τ τj κ π Hf Htf _ IH]; intros c Hz.
    - by inversion Hz.
    - inversion Hz as [τ' s fty Hdom Hty Hsub]; subst.
      destruct (proj2 (Hdom κ) Hf) as [c' Hc'].
      unfold root_at. rewrite proj_cons; simpl. rewrite Hc'; simpl.
      apply IH. rewrite <-(TypeOfField_functional _ _ _ _ (Hty _ _ Hc') Htf).
      by eapply Hsub.
  Qed.

  Lemma IsZeroCursor_of_root_at τ c :
    IsCursor DD τ c → (∀ π, PathOf DD τ π → root_at c π = Some 0) → IsZeroCursor DD τ c.
  Proof.
    induction 1 as [τ i s fty Hdom Hty Hsub IH]; intros Hroot.
    pose proof (Hroot [] (PathOf_nil _ _)) as H0. injection H0 as ->.
    apply (IsZeroCursor_mk _ _ _ fty); [done|done|].
    intros κ c' Hc'. apply (IH _ _ Hc'). intros π Hp.
    assert (Hf : InFac DD τ κ) by (apply Hdom; by eexists).
    specialize (Hroot (κ :: π) (PathOf_cons _ _ _ _ _ Hf (Hty _ _ Hc') Hp)).
    unfold root_at in Hroot |- *. rewrite proj_cons in Hroot; simpl in Hroot.
    by rewrite Hc' in Hroot.
  Qed.

  (** def:zerocursor's characterization: [c] is [zeroCursor(τ)] iff it is a
      cursor of [τ] with root index [0] at every path of [τ]. *)
  Theorem IsZeroCursor_iff τ c :
    IsZeroCursor DD τ c ↔ IsCursor DD τ c ∧ ∀ π, PathOf DD τ π → root_at c π = Some 0.
  Proof.
    split.
    - intros Hz. split; [by apply IsZeroCursor_IsCursor|]. intros. by eapply IsZeroCursor_root_at.
    - intros [Hc Hroot]. by apply IsZeroCursor_of_root_at.
  Qed.

  (** The zero cursor of a type is unique where it exists. *)
  Lemma IsZeroCursor_unique τ c1 c2 :
    IsZeroCursor DD τ c1 → IsZeroCursor DD τ c2 → c1 = c2.
  Proof.
    intros H1 H2. apply (IsCursor_ext τ); [by apply IsZeroCursor_IsCursor..|].
    intros π Hp. by rewrite (IsZeroCursor_root_at _ _ _ H1 Hp), (IsZeroCursor_root_at _ _ _ H2 Hp).
  Qed.
End results.
