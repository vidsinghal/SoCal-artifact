(** * Allocated positions are the descendant sets below the keys (lem:allocpos-cone)

    [KeyCone l] is the descendant-position set below a key [L^{R.π₀}]: the
    positions [R.π₀.π₁], [π₁ ∈ paths(typeAt(τ_R, π₀))]. lem:allocpos-cone's
    four claims:
    - the union characterization ([lem_allocpos_cone]). Its [⊆] half holds of
      any map ([allocpos_cone_sub]). Its [⊇] half needs the location map's
      formation condition (gr:environments-menv, [MKeysTyped]): the
      projection the resolution names exists because the key's cursor is a
      layout cursor of the type at its position. The source's proof uses
      that condition; it is a hypothesis here, never a definition;
    - monotonicity under map extension: unconditional for an extension of
      the map itself ([allocpos_mono_map]), and under the larger map's
      formation for an extension of its key set only ([allocpos_mono_keys]);
    - independence from cursor values: two well-formed maps whose keys stand
      at the same positions have the same allocated positions
      ([allocpos_cursor_indep]). Without formation the claim is false: a
      key whose cursor does not project allocates nothing below it;
    - containment of descendant cones ([keycone_nested]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Envs Resolve Results.Resolve.

Section cone.
  Context {DD : Decls} {Θ : Theta}.

  (** The descendant-position set below [l]'s position. *)
  Definition KeyCone (l : Loc) (ρ : Pos) : Prop :=
    pos_region ρ = pos_region (loc_pos l) ∧
    ∃ τR τ0 π1, Θ !! pos_region (loc_pos l) = Some τR ∧ TypeAt DD τR (pos_path (loc_pos l)) τ0 ∧
      PathOf DD τ0 π1 ∧ pos_path ρ = pos_path (loc_pos l) ++ π1.

  (** The union over [M]'s explicit keys. *)
  Definition ConeUnion (M : MEnv) (ρ : Pos) : Prop := ∃ l c, M !! l = Some c ∧ KeyCone l ρ.

  (** [⊆]: every allocated position is below a key. No formation. *)
  Lemma allocpos_cone_sub M ρ : AllocPos DD Θ M ρ → ConeUnion M ρ.
  Proof.
    intros (Lx & c & π0 & π1 & τR & τ0 & c0 & Hd & Hp & HΘ & Ht & Hpo & _). simpl in *.
    exists (MkLoc Lx (MkPos (pos_region ρ) π0)), c0. split; [done|]. simpl.
    split; [done|]. by exists τR, τ0, π1.
  Qed.

  (** [⊇], at a well-formed map: the key's cursor projects along every path
      of the type at its position. *)
  Lemma allocpos_cone_sup M ρ : MKeysTyped DD Θ M → ConeUnion M ρ → AllocPos DD Θ M ρ.
  Proof.
    intros Hty (l & c & Hl & Hreg & τR & τ0 & π1 & HΘ & Ht & Hpo & Hp).
    apply AllocPos_iff_binding; [done|]. exists (loc_atom l), (pos_path (loc_pos l)), π1, c, τR, τ0.
    rewrite Hreg. destruct l as [La [R π0]]. simpl in *. split_and!; done.
  Qed.

  (** lem:allocpos-cone's display. *)
  Theorem lem_allocpos_cone M ρ : MKeysTyped DD Θ M → AllocPos DD Θ M ρ ↔ ConeUnion M ρ.
  Proof. intros Hty. split; [apply allocpos_cone_sub|by apply allocpos_cone_sup]. Qed.

  (** Monotone under an extension of the map: no formation needed. *)
  Lemma allocpos_mono_map M M' ρ :
    (∀ l c, M !! l = Some c → M' !! l = Some c) → AllocPos DD Θ M ρ → AllocPos DD Θ M' ρ.
  Proof.
    intros Hsub (Lx & c & π0 & π1 & τR & τ0 & c0 & Hd & Hrest).
    exists Lx, c, π0, π1, τR, τ0, c0. split; [by apply Hsub|done].
  Qed.

  (** Monotone under an extension of the key set, the larger map well-formed:
      the summand at a key does not depend on its cursor. *)
  Lemma allocpos_mono_keys M M' ρ :
    MKeysTyped DD Θ M' → (∀ l, is_Some (M !! l) → is_Some (M' !! l)) →
    AllocPos DD Θ M ρ → AllocPos DD Θ M' ρ.
  Proof.
    intros Hty' Hsub Hp. apply allocpos_cone_sup; [done|].
    destruct (allocpos_cone_sub _ _ Hp) as (l & c & Hl & Hc).
    destruct (Hsub l (ex_intro _ c Hl)) as [c' Hl']. by exists l, c'.
  Qed.

  (** Independence from cursor values: well-formed maps with keys at the
      same positions allocate the same positions. *)
  Theorem allocpos_cursor_indep M M' ρ :
    MKeysTyped DD Θ M → MKeysTyped DD Θ M' →
    (∀ ρ0, (∃ l c, M !! l = Some c ∧ loc_pos l = ρ0) ↔ (∃ l c, M' !! l = Some c ∧ loc_pos l = ρ0)) →
    AllocPos DD Θ M ρ ↔ AllocPos DD Θ M' ρ.
  Proof.
    intros Hty Hty' Hpos.
    assert (Hpos_cone : ∀ l l' ρ', loc_pos l = loc_pos l' → KeyCone l ρ' → KeyCone l' ρ').
    { intros l l' ρ' Heq (Hr & τR & τ0 & π1 & H1 & H2 & H3 & H4). unfold KeyCone. rewrite <-Heq. split; [done|]. by exists τR, τ0, π1. }
    rewrite !lem_allocpos_cone by done. split.
    - intros (l & c & Hl & Hk). destruct (proj1 (Hpos (loc_pos l)) (ex_intro _ l (ex_intro _ c (conj Hl eq_refl))))
        as (l' & c' & Hl' & Heq). exists l', c'. split; [done|]. by apply (Hpos_cone l).
    - intros (l & c & Hl & Hk). destruct (proj2 (Hpos (loc_pos l)) (ex_intro _ l (ex_intro _ c (conj Hl eq_refl))))
        as (l' & c' & Hl' & Heq). exists l', c'. split; [done|]. by apply (Hpos_cone l).
  Qed.

  (** Containment: the descendant-position set below a position of [l]'s
      set lies in [l]'s. *)
  Theorem keycone_nested l ρ ρ' : KeyCone l ρ → KeyCone (MkLoc (loc_atom l) ρ) ρ' → KeyCone l ρ'.
  Proof.
    intros (Hr & τR & τ0 & π' & HΘ & Ht & Hpo & Hp) (Hr' & τR' & τ1 & π1 & HΘ' & Ht' & Hpo' & Hp'). simpl in *.
    split; [by rewrite Hr', Hr|]. rewrite Hr in HΘ'. rewrite HΘ in HΘ'. injection HΘ' as <-.
    rewrite Hp in Ht'. destruct (TypeAt_app_inv _ _ _ _ Ht') as (τ0' & H0 & H1).
    rewrite (TypeAt_functional _ _ _ _ H0 Ht) in H1.
    exists τR, τ0, (π' ++ π1). split_and!; [done|done| |].
    - by eapply PathOf_app.
    - by rewrite Hp', Hp, app_assoc.
  Qed.

  (** The same, read on allocated positions: a key at an allocated position
      allocates nothing new below it. *)
  Corollary allocpos_nested M l c ρ ρ' :
    MKeysTyped DD Θ M → M !! l = Some c → KeyCone l ρ → KeyCone (MkLoc (loc_atom l) ρ) ρ' → AllocPos DD Θ M ρ'.
  Proof. intros Hty Hl Hk Hk'. apply allocpos_cone_sup; [done|]. exists l, c. split; [done|]. by eapply keycone_nested. Qed.
End cone.
