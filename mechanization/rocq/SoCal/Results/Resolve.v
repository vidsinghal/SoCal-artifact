(** * Location resolution: facts

    def:mresolve and def:allocpos under the formation conditions of
    gr:environments-menv: exact bindings resolve to themselves, resolution
    is functional (by atom uniqueness), a resolved cursor has the type of its
    position, projection agrees with descendant resolution, allocated
    positions are enumerated, and extension by a fresh atom keeps
    formation and every resolution. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Envs Resolve.

Section resolve.
  Context {DD : Decls} {Θ : Theta}.

  (** Two keys at different positions with one atom violate formation. *)
  Lemma MAtomsUnique_violation M l1 l2 c1 c2 :
    M !! l1 = Some c1 → M !! l2 = Some c2 → l1 ≠ l2 → loc_atom l1 = loc_atom l2 →
    ¬ MAtomsUnique M.
  Proof. intros H1 H2 Hne Ha Hu. apply Hne. by eapply Hu. Qed.

  (** An exact binding resolves to its own cursor. *)
  Lemma MRes_exact M l c : MKeysTyped DD Θ M → M !! l = Some c → MRes DD Θ M l c.
  Proof.
    intros Ht Hl. destruct (Ht l c Hl) as (τR & τ & HΘ & Hty & _).
    destruct l as [L [R π]]. exists π, [], τR, τ, c. simpl in *.
    split_and!; try done; [by rewrite app_nil_r|constructor].
  Qed.

  (** Resolution is functional: atom uniqueness leaves one stored prefix. *)
  Theorem MRes_functional M l c1 c2 : MAtomsUnique M → MRes DD Θ M l c1 → MRes DD Θ M l c2 → c1 = c2.
  Proof.
    intros Hu (π0 & π1 & τR & τ0 & d & Hd & Hp & HΘ & Ht & Hpo & Hc1)
              (π0' & π1' & τR' & τ0' & d' & Hd' & Hp' & HΘ' & Ht' & Hpo' & Hc2).
    assert (Hk : MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0) =
                 MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0')) by (by eapply Hu).
    injection Hk as <-. rewrite Hd in Hd'. injection Hd' as <-.
    rewrite Hp in Hp'. apply app_inv_head in Hp' as <-. congruence.
  Qed.

  (** A resolved cursor is a cursor of the type at its requested position. *)
  Theorem MRes_typed M l c :
    MKeysTyped DD Θ M → MRes DD Θ M l c →
    ∃ τR τ, Θ !! pos_region (loc_pos l) = Some τR ∧ TypeAt DD τR (pos_path (loc_pos l)) τ ∧
      IsCursor DD τ c.
  Proof.
    intros Hty (π0 & π1 & τR & τ0 & d & Hd & Hp & HΘ & Ht & Hpo & Hc).
    destruct (Hty _ _ Hd) as (τR' & τ0' & HΘ' & Ht' & Hd_c). simpl in *.
    rewrite HΘ in HΘ'. injection HΘ' as <-. rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hd_c.
    destruct (PathOf_TypeAt _ _ Hpo) as [τ Ht1].
    destruct (IsCursor_proj _ _ _ _ Hd_c Ht1) as (c' & Hc' & Hcur). rewrite Hc in Hc'. injection Hc' as <-.
    exists τR, τ. split_and!; [done| |done]. rewrite Hp. by apply (TypeAt_app _ _ τ0).
  Qed.

  (** Projecting a resolved cursor further, along a path of its type, is
      resolving the descendant position directly. *)
  Theorem MRes_proj M L R π c τR τ π2 :
    MKeysTyped DD Θ M → MRes DD Θ M (MkLoc L (MkPos R π)) c →
    Θ !! R = Some τR → TypeAt DD τR π τ → PathOf DD τ π2 →
    ∃ c2, proj c π2 = Some c2 ∧ MRes DD Θ M (MkLoc L (MkPos R (π ++ π2))) c2.
  Proof.
    intros Hty Hr HΘ Ht Hp2.
    destruct (MRes_typed M _ c Hty Hr) as (τR' & τ' & HΘ' & Ht' & Hcur). simpl in *.
    rewrite HΘ in HΘ'. injection HΘ' as <-. rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hcur.
    destruct (proj2 (proj_defined_iff _ _ π2 Hcur) Hp2) as [c2 Hc2].
    exists c2. split; [done|].
    destruct Hr as (π0 & π1 & τR' & τ0 & d & Hd & Hp & HΘ' & Ht0 & Hpo & Hc). simpl in *.
    rewrite HΘ in HΘ'. injection HΘ' as <-.
    exists π0, (π1 ++ π2), τR, τ0, d. simpl. split_and!; try done.
    - by rewrite Hp, app_assoc.
    - rewrite Hp in Ht. destruct (TypeAt_app_inv _ _ _ _ Ht) as (τ0' & Ht0' & Ht1).
      rewrite (TypeAt_functional _ _ _ _ Ht0 Ht0') in *. by eapply PathOf_app.
    - by rewrite proj_app, Hc.
  Qed.

  (** Every allocated position has a resolution witness (by definition), and
      allocated positions are exactly the paths below stored bindings. *)
  Lemma AllocPos_witness M ρ : AllocPos DD Θ M ρ → ∃ Lx c, MRes DD Θ M (MkLoc Lx ρ) c.
  Proof. done. Qed.

  Lemma AllocPos_iff_binding M ρ :
    MKeysTyped DD Θ M →
    AllocPos DD Θ M ρ ↔
    ∃ Lx π0 π1 c0 τR τ0, M !! MkLoc Lx (MkPos (pos_region ρ) π0) = Some c0 ∧
      pos_path ρ = π0 ++ π1 ∧ Θ !! pos_region ρ = Some τR ∧ TypeAt DD τR π0 τ0 ∧ PathOf DD τ0 π1.
  Proof.
    intros Hty. split.
    - intros (Lx & c & π0 & π1 & τR & τ0 & c0 & Hd & Hp & HΘ & Ht & Hpo & _). simpl in *.
      exists Lx, π0, π1, c0, τR, τ0. done.
    - intros (Lx & π0 & π1 & c0 & τR & τ0 & Hd & Hp & HΘ & Ht & Hpo).
      destruct (Hty _ _ Hd) as (τR' & τ0' & HΘ' & Ht' & Hcur). simpl in *.
      rewrite HΘ in HΘ'. injection HΘ' as <-. rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hcur.
      destruct (proj2 (proj_defined_iff _ _ π1 Hcur) Hpo) as [c Hc].
      exists Lx, c, π0, π1, τR, τ0, c0. simpl. done.
  Qed.

  (** Under [⊢data] and the typing condition, [alloc_positions] lists
      exactly the allocated positions ... *)
  Theorem alloc_positions_spec M ρ :
    WfDecl DD → MKeysTyped DD Θ M → ρ ∈ alloc_positions DD Θ M ↔ AllocPos DD Θ M ρ.
  Proof.
    intros Hwf Hty. pose proof (wf_names_unique _ Hwf) as Hnu. rewrite AllocPos_iff_binding by done.
    unfold alloc_positions. rewrite elem_of_list_bind. split.
    - intros ([[Lx [R π0]] c0] & Hin & Hl). apply elem_of_map_to_list in Hl. simpl in *.
      destruct (Θ !! R) as [τR|] eqn:HΘ; [|by apply not_elem_of_nil in Hin]. simpl in Hin.
      destruct (type_at DD τR π0) as [τ0|] eqn:Ht; [|by apply not_elem_of_nil in Hin].
      apply elem_of_list_fmap in Hin as (π1 & -> & Hπ1). apply type_at_spec in Ht; [|done].
      apply (paths_of_spec _ _ Hwf) in Hπ1. exists Lx, π0, π1, c0, τR, τ0. simpl. done.
    - intros (Lx & π0 & π1 & c0 & τR & τ0 & Hd & Hp & HΘ & Ht & Hpo).
      exists (MkLoc Lx (MkPos (pos_region ρ) π0), c0). split; [|by apply elem_of_map_to_list].
      simpl. rewrite HΘ. simpl. rewrite (type_at_complete _ _ _ Ht).
      apply elem_of_list_fmap. exists π1. split; [|by apply (paths_of_spec _ _ Hwf)].
      destruct ρ; simpl in *. by rewrite Hp.
  Qed.

  (** ... so the allocated positions are finite. *)
  Corollary AllocPos_finite M :
    WfDecl DD → MKeysTyped DD Θ M → ∃ l : list Pos, ∀ ρ, ρ ∈ l ↔ AllocPos DD Θ M ρ.
  Proof. intros Hwf Hty. exists (alloc_positions DD Θ M). intros ρ. by apply alloc_positions_spec. Qed.

  (** ** Extension by a fresh atom *)

  (** Binding a location whose atom no key carries, at a position of
      [paths(τ_R)], with a cursor of the type there, keeps [M] well formed ... *)
  Theorem MWF_extend M L R π c τR τ :
    MWF DD Θ M → (∀ l c', M !! l = Some c' → loc_atom l ≠ L) →
    Θ !! R = Some τR → TypeAt DD τR π τ → IsCursor DD τ c →
    MWF DD Θ (<[MkLoc L (MkPos R π) := c]> M).
  Proof.
    intros [Hty Hu] Hfresh HΘ Ht Hc. split.
    - intros l c' Hl. destruct (decide (l = MkLoc L (MkPos R π))) as [->|Hne].
      + rewrite lookup_insert in Hl. injection Hl as <-. exists τR, τ. done.
      + rewrite lookup_insert_ne in Hl by done. by apply Hty.
    - intros l1 l2 c1 c2 H1 H2 Ha.
      destruct (decide (l1 = MkLoc L (MkPos R π))) as [->|Hne1];
        destruct (decide (l2 = MkLoc L (MkPos R π))) as [->|Hne2]; try done.
      + rewrite lookup_insert_ne in H2 by done. exfalso. by apply (Hfresh l2 c2 H2).
      + rewrite lookup_insert_ne in H1 by done. exfalso. by apply (Hfresh l1 c1 H1).
      + rewrite lookup_insert_ne in H1, H2 by done. by eapply Hu.
  Qed.

  (** ... and keeps every existing resolution. *)
  Theorem MRes_extend M L R π c l c' :
    (∀ l c', M !! l = Some c' → loc_atom l ≠ L) →
    MRes DD Θ M l c' → MRes DD Θ (<[MkLoc L (MkPos R π) := c]> M) l c'.
  Proof.
    intros Hfresh (π0 & π1 & τR & τ0 & d & Hd & Hp & HΘ & Ht & Hpo & Hc).
    exists π0, π1, τR, τ0, d. split_and!; try done.
    rewrite lookup_insert_ne; [done|]. intros Heq.
    apply (Hfresh _ _ Hd). apply (f_equal loc_atom) in Heq. simpl in *. by symmetry.
  Qed.
End resolve.
