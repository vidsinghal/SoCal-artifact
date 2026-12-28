(** * Computable constructions over the declarations

    Computable counterparts of the relational definitions of [Base],
    [Regions] and [Cursors]: the factored positions of a type with their
    field types, field lookup, [typeAt], the paths of a type, and the zero
    cursor. Their correspondence with the relations, and the bounds that make
    their fuel sufficient, are proved in [SoCal.Results.Layout].

    Two kinds of recursion occur, and they are kept apart:
    - [type_at] recurses on the path, a finite list, structurally; no
      hypothesis on the declarations is needed for it to be defined.
    - [paths_fuel] and [zero_fuel] recurse through the factoring relation
      [▷], from a type to the field types of its factored positions. They are
      defined with an explicit fuel. The public operations [paths_of] and
      [zero_cursor] use the fuel [length DD]; [SoCal.Results.Layout] proves
      under [⊢data] that every path of every type is no longer than that, so
      the fuel is never exhausted where it matters: the results are the
      document's [paths(τ)] and [zeroCursor(τ)] exactly ([paths_of_spec],
      [zero_cursor_spec]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors.

Section layout.
  Context (DD : Decls).

  (** The factored positions of [τ], each with the field type declared
      there: [((K, j), τ'_j)] for every [(K τs) ∈ Ctors(τ)] and one-based
      [j] with [τ'_j ≠ τ], in declaration order. *)
  Definition fac_keys (τ : Ty) : list (Key * Ty) :=
    DD ≫= λ d,
      if decide (dname d = τ) then
        dctors d ≫= λ e,
          omap (λ jt : nat * Ty,
                  if decide (jt.2 = τ) then None else Some (MkKey e.1 (S jt.1), jt.2))
               (imap pair e.2)
      else [].

  (** The first declared entry of constructor [K]: its datatype and field
      vector. Under name uniqueness it is the only one. *)
  Definition ctor_lookup (K : Con) : option (Ty * list Ty) :=
    (λ e, (e.1, e.2.2)) <$> head (filter (λ e : Ty * (Con * list Ty), e.2.1 = K) (ctor_entries DD)).

  (** [TypeOfField(K, j)], computed: the one-based [j]-th field type of the
      first declared entry of [K]. *)
  Definition type_of_field (K : Con) (j : nat) : option Ty :=
    if decide (j = 0) then None else ctor_lookup K ≫= λ e, e.2 !! (j - 1).

  (** [typeAt(τ, π)], by recursion on the path. *)
  Fixpoint type_at (τ : Ty) (π : Path) : option Ty :=
    match π with
    | [] => Some τ
    | κ :: π' =>
        if decide (κ ∈ (fac_keys τ).*1) then
          type_of_field (kcon κ) (kidx κ) ≫= λ τj, type_at τj π'
        else None
    end.

  (** The paths of [τ] of length at most [fuel]. *)
  Fixpoint paths_fuel (fuel : nat) (τ : Ty) : list Path :=
    [] :: match fuel with
          | 0 => []
          | S f => fac_keys τ ≫= λ kt, cons kt.1 <$> paths_fuel f kt.2
          end.

  (** [paths(τ)], enumerated: [paths_fuel] at the fuel [length DD], which
      [paths_of_spec] shows sufficient under [⊢data]. *)
  Definition paths_of (τ : Ty) : list Path := paths_fuel (length DD) τ.

  (** The zero cursor built to depth [fuel]: root index [0], and at each
      factored position the zero cursor of its field type. At fuel [0] the
      entries are omitted; [zero_fuel_spec] shows this never happens below a
      sufficient fuel. *)
  Fixpoint zero_fuel (fuel : nat) (τ : Ty) : cursor :=
    CMk 0 (match fuel with
           | 0 => ∅
           | S f => list_to_map ((λ kt : Key * Ty, (kt.1, zero_fuel f kt.2)) <$> fac_keys τ)
           end).

  (** [zeroCursor(τ)] (def:zerocursor), at the fuel [length DD]. *)
  Definition zero_cursor (τ : Ty) : cursor := zero_fuel (length DD) τ.
End layout.
