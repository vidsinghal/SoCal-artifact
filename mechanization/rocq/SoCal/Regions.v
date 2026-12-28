(** * Regions, paths, positions and located names

    Section "Regions, Paths, Positions, and Located Names" of
    [socal-design.tex]: def:region-location-sorts (the name sorts are in
    [Base]), def:factored, gr:paths-positions, def:cell-address. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base.

(** ** Keys, paths, positions, locations, cell addresses *)

(** A field key [(K, j)]: the [j]-th field of constructor [K], one-based. *)
Record Key := MkKey { kcon : Con; kidx : nat }.

(** Field paths [π ::= ε | (K,j).π] (gr:paths-positions): [[]] is [ε] and
    [κ :: π] is [κ.π]. *)
Notation Path := (list Key).

(** Positions [ρ ::= R.π] (gr:paths-positions). *)
Record Pos := MkPos { pos_region : Region; pos_path : Path }.

(** Locations [loc ::= L^ρ] (gr:paths-positions): a location atom paired
    with a position. *)
Record Loc := MkLoc { loc_atom : Atom; loc_pos : Pos }.

(** The root location [L^R], abbreviating [L^{R.ε}]. *)
Definition loc_root (L : Atom) (R : Region) : Loc := MkLoc L (MkPos R []).

(** [ρ.π']: the position [π'] below [ρ]. *)
Definition pos_extend (ρ : Pos) (π' : Path) : Pos :=
  MkPos (pos_region ρ) (pos_path ρ ++ π').

(** Cell addresses [ρ[i]] (def:cell-address): the [i]-th cell of the array
    at position [ρ]. *)
Record Addr := MkAddr { addr_pos : Pos; addr_idx : nat }.

#[global] Instance Key_eq_dec : EqDecision Key.
Proof. solve_decision. Defined.
#[global] Instance Pos_eq_dec : EqDecision Pos.
Proof. solve_decision. Defined.
#[global] Instance Loc_eq_dec : EqDecision Loc.
Proof. solve_decision. Defined.
#[global] Instance Addr_eq_dec : EqDecision Addr.
Proof. solve_decision. Defined.

#[global] Instance Key_countable : Countable Key :=
  inj_countable' (λ κ, (kcon κ, kidx κ)) (λ p, MkKey p.1 p.2)
    (λ κ, match κ with MkKey _ _ => eq_refl end).
#[global] Instance Pos_countable : Countable Pos :=
  inj_countable' (λ ρ, (pos_region ρ, pos_path ρ)) (λ p, MkPos p.1 p.2)
    (λ ρ, match ρ with MkPos _ _ => eq_refl end).
#[global] Instance Loc_countable : Countable Loc :=
  inj_countable' (λ l, (loc_atom l, loc_pos l)) (λ p, MkLoc p.1 p.2)
    (λ l, match l with MkLoc _ _ => eq_refl end).
#[global] Instance Addr_countable : Countable Addr :=
  inj_countable' (λ a, (addr_pos a, addr_idx a)) (λ p, MkAddr p.1 p.2)
    (λ a, match a with MkAddr _ _ => eq_refl end).

Lemma pos_extend_nil ρ : pos_extend ρ [] = ρ.
Proof. destruct ρ; unfold pos_extend; simpl. by rewrite app_nil_r. Qed.

Lemma pos_extend_app ρ π1 π2 :
  pos_extend (pos_extend ρ π1) π2 = pos_extend ρ (π1 ++ π2).
Proof. unfold pos_extend; simpl. by rewrite app_assoc. Qed.

(** ** Factored and self-recursive field positions (def:factored) *)

Section fields.
  Context (DD : Decls).

  (** [(K, j) ∈ Fac(τ)] (def:factored): [(K τs) ∈ Ctors(τ)] and the
      one-based [j]-th field type [τs_j] is not [τ]. *)
  Definition InFac (τ : Ty) (κ : Key) : Prop :=
    ∃ τs τj, InCtors DD τ (kcon κ) τs ∧ 1 ≤ kidx κ ∧
      τs !! (kidx κ - 1) = Some τj ∧ τj ≠ τ.

  (** [(K, j)] is a self-recursive field of [τ]: [(K τs) ∈ Ctors(τ)] and
      [τs_j = τ]. Such a field stays in its parent's array; it is not a key
      of [Fac(τ)], contributes no path, and is not an edge of [▷]. *)
  Definition InSelf (τ : Ty) (κ : Key) : Prop :=
    ∃ τs, InCtors DD τ (kcon κ) τs ∧ 1 ≤ kidx κ ∧ τs !! (kidx κ - 1) = Some τ.
End fields.

Section field_facts.
  Context {DD : Decls}.

  (** Every declared field index is factored or self-recursive. *)
  Lemma field_factored_or_self τ K τs j :
    InCtors DD τ K τs → 1 ≤ j → j ≤ length τs →
    InFac DD τ (MkKey K j) ∨ InSelf DD τ (MkKey K j).
  Proof.
    intros Hc Hj Hlen. destruct (lookup_lt_is_Some_2 τs (j - 1)) as [τj Hl]; [lia|].
    destruct (decide (τj = τ)) as [->|Hne].
    - right. exists τs. done.
    - left. exists τs, τj. done.
  Qed.

  (** Under name uniqueness no field is both. *)
  Lemma InFac_InSelf_disjoint τ κ :
    NamesUnique DD → InFac DD τ κ → InSelf DD τ κ → False.
  Proof.
    intros Hnu (τs & τj & Hc & _ & Hl & Hne) (τs' & Hc' & _ & Hl').
    destruct (InCtors_unique _ _ _ _ _ Hnu Hc Hc') as [_ <-]. congruence.
  Qed.

  (** A factored position names its field type through [TypeOfField], under
      name uniqueness, and that type is a [▷]-successor of [τ]. *)
  Lemma InFac_TypeOfField τ κ :
    NamesUnique DD → InFac DD τ κ →
    ∃ τj, TypeOfField DD (kcon κ) (kidx κ) τj ∧ τj ≠ τ.
  Proof.
    intros Hnu (τs & τj & Hc & Hj & Hl & Hne). exists τj. split; [|done].
    by eapply TypeOfField_of_InCtors.
  Qed.

  (** The field type at a factored position is a [▷]-successor of [τ]
      (no hypothesis on [dd⃗]: [TypeOfField]'s uniqueness clause suffices). *)
  Lemma InFac_Packs τ κ τj :
    InFac DD τ κ → TypeOfField DD (kcon κ) (kidx κ) τj → Packs DD τ τj.
  Proof.
    intros (τs & τj' & Hc & Hj & Hl & Hne) Htf.
    destruct (TypeOfField_inv _ _ _ _ _ Htf Hc) as [_ Hl'].
    rewrite Hl in Hl'. injection Hl' as <-.
    exists (kcon κ), τs. split_and!; [done| |done]. by eapply elem_of_list_lookup_2.
  Qed.

  (** A factored position is a valid declared field index: never [0] (field
      indices are one-based) and never past the constructor's arity. *)
  Lemma InFac_index_valid τ κ :
    InFac DD τ κ → ∃ τs, InCtors DD τ (kcon κ) τs ∧ 1 ≤ kidx κ ∧ kidx κ ≤ length τs.
  Proof.
    intros (τs & τj & Hc & Hj & Hl & _). exists τs. split_and!; [done|done|].
    apply lookup_lt_Some in Hl. lia.
  Qed.
End field_facts.
