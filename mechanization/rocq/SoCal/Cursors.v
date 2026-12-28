(** * Layout cursors and primitive cursor operations

    Section "Layout Cursors and Primitive Cursor Operations" of
    [socal-design.tex]: gr:concrete-locations, def:pathsof, def:typeat,
    def:cursor-ops, def:zerocursor. lem:cursor-proj and the facts about these
    definitions are in [SoCal.Results.Cursor].

    Representation. The document's family [LayoutCursor(τ)] is indexed by
    [τ]. Here a cursor is a plain tree, a root index and a finite map from
    keys to sub-cursors ([gmap Key cursor], a nested inductive), and
    [IsCursor DD τ c] is the membership [c ∈ LayoutCursor(τ)]: the
    sub-cursors stand exactly at the keys of [Fac(τ)], each in
    [LayoutCursor(TypeOfField(K, j))].

    std++'s [gmap] is canonical: two maps with the same entries are equal
    ([map_eq]), with no axiom. So a cursor has no entry order and no
    duplicate keys to observe, and Leibniz equality of cursors is the
    document's equality: same root index, same entry at every key
    ([cursor_eq_iff]). Under [IsCursor] it is also equality of the root index
    at every path ([IsCursor_ext] in [SoCal.Results.Cursor]).

    The recursions the document grounds in the acyclicity of [▷] ([paths],
    [typeAt], [LayoutCursor], [zeroCursor]) are inductive predicates: the
    least relations satisfying the defining equations, which need no
    termination argument. That [paths(τ)] is finite and that a zero cursor
    exists at every declared type are consequences of [⊢data], proved in
    [SoCal.Results.Layout] ([PathOf_length_bound], [paths_of_spec],
    [zero_cursor_spec], [zero_cursor_exists]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions.

(** ** Paths and the type at a path (def:pathsof, def:typeat) *)

Section paths.
  Context (DD : Decls).

  (** [π ∈ paths(τ)] (def:pathsof): [ε], and [(K,j).π] for each factored
      position [(K,j)] of [τ] and each [π ∈ paths(TypeOfField(K,j))]. *)
  Inductive PathOf : Ty → Path → Prop :=
    | PathOf_nil τ : PathOf τ []
    | PathOf_cons τ τj κ π :
        InFac DD τ κ → TypeOfField DD (kcon κ) (kidx κ) τj → PathOf τj π →
        PathOf τ (κ :: π).

  (** [typeAt(τ, π) = τ'] (def:typeat): [typeAt(τ, ε) = τ], and
      [typeAt(τ, (K,j).π) = typeAt(TypeOfField(K,j), π)] where [(K,j)] is a
      factored position of [τ], the side condition being part of the
      equation. *)
  Inductive TypeAt : Ty → Path → Ty → Prop :=
    | TypeAt_nil τ : TypeAt τ [] τ
    | TypeAt_cons τ τj τ' κ π :
        InFac DD τ κ → TypeOfField DD (kcon κ) (kidx κ) τj → TypeAt τj π τ' →
        TypeAt τ (κ :: π) τ'.
End paths.

(** ** Cursors (gr:concrete-locations) *)

(** A layout cursor [⟨i⟩ (K, j, c_{K,j})⃗]: a root index and its entries,
    one sub-cursor per key present. *)
Inductive cursor := CMk (i : nat) (sub : gmap Key cursor).

(** The root index a cursor carries, [c(ε)]. *)
Definition cur_idx (c : cursor) : nat := match c with CMk i _ => i end.
(** The entries of a cursor. *)
Definition cur_sub (c : cursor) : gmap Key cursor := match c with CMk _ s => s end.

(** Equality of cursors is equality of their root indices and of their
    entries key by key: no entry order or multiplicity is observable. *)
Lemma cursor_eq_iff c1 c2 :
  c1 = c2 ↔ cur_idx c1 = cur_idx c2 ∧ ∀ κ, cur_sub c1 !! κ = cur_sub c2 !! κ.
Proof.
  split; [by intros ->|]. destruct c1 as [i1 s1], c2 as [i2 s2]; simpl.
  intros [-> Hs]. f_equal. by apply map_eq.
Qed.

(** ** Cursor operations (def:cursor-ops) *)

(** [tagNext(c)]: the root index raised by one, every other entry carried
    across. *)
Definition tag_next (c : cursor) : cursor := CMk (S (cur_idx c)) (cur_sub c).

(** [c[(K,j) := g]]: the entry at key [(K,j)] replaced by [g]. The
    representation operation is total; the document's signature asks
    [c : LayoutCursor(τ)], [(K,j) ∈ Fac(τ)] and
    [g : LayoutCursor(TypeOfField(K,j))], under which the key is present
    in [c] ([IsCursor_dom]) and the result is again in [LayoutCursor(τ)]
    ([replace_IsCursor]). *)
Definition replace (c : cursor) (κ : Key) (g : cursor) : cursor :=
  CMk (cur_idx c) (<[κ := g]> (cur_sub c)).

(** [c↓π]: the entry [c] reaches by following [π] key by key. Partial: [None]
    where some key is not present; for [c ∈ LayoutCursor(τ)] it is defined
    exactly at the paths of [τ] ([proj_defined_iff] in
    [SoCal.Results.Cursor]). *)
Fixpoint proj (c : cursor) (π : Path) : option cursor :=
  match π with
  | [] => Some c
  | κ :: π' => cur_sub c !! κ ≫= λ c', proj c' π'
  end.

(** [c(π)]: the root index [c↓π] carries, a natural number, defined where
    [c↓π] is. *)
Definition root_at (c : cursor) (π : Path) : option nat := cur_idx <$> proj c π.

(** [ρ[c]]: the cell a cursor names when read at position [ρ], the address
    at [c]'s root index, [ρ[c(ε)]] (def:cursor-ops, def:cell-address). *)
Definition cell (ρ : Pos) (c : cursor) : Addr := MkAddr ρ (cur_idx c).

(** ** Formation and the zero cursor *)

Section formation.
  Context (DD : Decls).

  (** [c ∈ LayoutCursor(τ)] (gr:concrete-locations): one entry
      [c_{K,j} ∈ LayoutCursor(TypeOfField(K,j))] at each [(K,j) ∈ Fac(τ)]
      and no other key. [fty] names the field type at each key; since
      [TypeOfField] is functional it is determined at every key present. *)
  Inductive IsCursor : Ty → cursor → Prop :=
    | IsCursor_mk τ i (s : gmap Key cursor) (fty : Key → Ty) :
        (∀ κ, is_Some (s !! κ) ↔ InFac DD τ κ) →
        (∀ κ c', s !! κ = Some c' → TypeOfField DD (kcon κ) (kidx κ) (fty κ)) →
        (∀ κ c', s !! κ = Some c' → IsCursor (fty κ) c') →
        IsCursor τ (CMk i s).

  (** [c = zeroCursor(τ)] (def:zerocursor):
      [zeroCursor(τ) = ⟨0⟩ (K, j, zeroCursor(TypeOfField(K,j)))⃗], the
      vector sending every [(K,j) ∈ Fac(τ)] to the zero cursor of its field
      type. *)
  Inductive IsZeroCursor : Ty → cursor → Prop :=
    | IsZeroCursor_mk τ (s : gmap Key cursor) (fty : Key → Ty) :
        (∀ κ, is_Some (s !! κ) ↔ InFac DD τ κ) →
        (∀ κ c', s !! κ = Some c' → TypeOfField DD (kcon κ) (kidx κ) (fty κ)) →
        (∀ κ c', s !! κ = Some c' → IsZeroCursor (fty κ) c') →
        IsZeroCursor τ (CMk 0 s).
End formation.

(** ** Computation rules *)

Lemma proj_nil c : proj c [] = Some c.
Proof. done. Qed.

Lemma proj_cons c κ π : proj c (κ :: π) = cur_sub c !! κ ≫= λ c', proj c' π.
Proof. done. Qed.

(** Projection follows a path key by key: [c↓(π₀.π₁) = (c↓π₀)↓π₁], as
    partial values. *)
Lemma proj_app c π0 π1 : proj c (π0 ++ π1) = proj c π0 ≫= λ c0, proj c0 π1.
Proof.
  revert c. induction π0 as [|κ π0 IH]; intros c; simpl; [done|].
  destruct (cur_sub c !! κ); simpl; [apply IH|done].
Qed.

Lemma root_at_nil c : root_at c [] = Some (cur_idx c).
Proof. done. Qed.

Lemma root_at_app c π0 π1 : root_at c (π0 ++ π1) = proj c π0 ≫= λ c0, root_at c0 π1.
Proof.
  unfold root_at. rewrite proj_app. by destruct (proj c π0).
Qed.

(** The cell a cursor names is read at its root index. *)
Lemma cell_root_at ρ c : root_at c [] = Some (addr_idx (cell ρ c)).
Proof. done. Qed.

Lemma tag_next_idx c : cur_idx (tag_next c) = cur_idx c + 1.
Proof. simpl. lia. Qed.

Lemma tag_next_sub c : cur_sub (tag_next c) = cur_sub c.
Proof. done. Qed.

Lemma replace_idx c κ g : cur_idx (replace c κ g) = cur_idx c.
Proof. done. Qed.

Lemma replace_lookup_eq c κ g : cur_sub (replace c κ g) !! κ = Some g.
Proof. simpl. by rewrite lookup_insert. Qed.

Lemma replace_lookup_ne c κ κ' g : κ' ≠ κ → cur_sub (replace c κ g) !! κ' = cur_sub c !! κ'.
Proof. intros. simpl. by rewrite lookup_insert_ne. Qed.

(** [tagNext] changes the whole cursor: it is never the identity. *)
Lemma tag_next_neq c : tag_next c ≠ c.
Proof. intros Heq. apply (f_equal cur_idx) in Heq. simpl in Heq. lia. Qed.
