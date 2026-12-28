(** * The store: an append-only write log

    gr:writelog (the productions, [addrs], the abstract formation judgment
    [S : WLog(W)]) and the parts of def:storeview that read the events
    alone: the lookup [S(ρ)(i) = K], the written indices [dom(S(ρ))], and
    stamps. The notation of def:storeview that is defined from the runtime
    allocation environment [M] ([dom S = AllocatedPositions(M)] and the
    runtime formation [S : WLog(AllocatedPositions M)]) is in
    [SoCal.StoreView]; [Cells] and [MaxIdx], which compute from [S] alone,
    are here. [dom S] is not the set of written positions.

    Representation. A store is the list of its events in the order they
    occur, [ε] being [[]] and [S · w] being [S ++ [w]]. The list keeps every
    event, its order and its multiplicity: two events at one address are two
    entries, whatever their tags. Formation conditions are separate
    predicates on the list. The finite-map view [store_map] is a derived
    operation, related to the list only under [WriteOnce]
    ([store_map_spec]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions.

(** Write events [(ρ[i], K)]. *)
Notation Event := (Addr * Con)%type.

(** Stores, [S ::= ε | S · w]: the events in order. *)
Notation Store := (list Event).

(** [S · (a, K)], appending one event at the end. *)
Definition snoc (S : Store) (a : Addr) (K : Con) : Store := S ++ [(a, K)].

(** [addrs(S)], the addresses events of [S] name, as a list in event order
    (with repetitions where addresses repeat). Membership is the
    document's [a ∈ addrs(S)]. *)
Definition addrs (S : Store) : list Addr := fst <$> S.

(** [addrs(S)] as a finite set, derived. *)
Definition addrs_set (S : Store) : gset Addr := list_to_set (addrs S).

(** Condition 2 of the write-log judgment: no address occurs in two events
    of [S]. Two events at one address with the same tag violate it too. *)
Definition WriteOnce (S : Store) : Prop := NoDup (addrs S).

(** [S : WLog(W)] (gr:writelog), for a set [W] of permitted positions given
    as a predicate: every event names an address at a position in [W]
    (condition 1), and no address is written twice (condition 2). *)
Definition WLog (W : Pos → Prop) (S : Store) : Prop :=
  (∀ e, e ∈ S → W (addr_pos e.1)) ∧ WriteOnce S.

(** [∃ n. S_n = (ρ[i], K)], the right-hand side of def:storeview's lookup,
    for any store. *)
Definition Lookup (S : Store) (ρ : Pos) (i : nat) (K : Con) : Prop :=
  ∃ n, S !! n = Some (MkAddr ρ i, K).

(** [S(ρ)(i) = K] (def:storeview). The document defines this notation only
    where [S] satisfies condition 2 of the write-log judgment ("Where [S]
    satisfies condition 2 ... write [S(ρ)(i) = K ⟺ ∃n. S_n = (ρ[i], K)]"),
    and so does this definition: it is [Lookup] at a write-once store. *)
Definition TagAt (S : Store) (ρ : Pos) (i : nat) (K : Con) : Prop :=
  WriteOnce S ∧ Lookup S ρ i K.

(** [dom(S(ρ)) = {i | ρ[i] ∈ addrs(S)}], the indices written at [ρ], for any
    store. *)
Definition written_at (S : Store) (ρ : Pos) : gset nat :=
  list_to_set (omap (λ a, if decide (addr_pos a = ρ) then Some (addr_idx a) else None) (addrs S)).

(** [stamp_S(a) = n ⟺ ∃ K. S_n = (a, K)] (def:storeview): an event's index
    in the sequence. *)
Definition Stamp (S : Store) (a : Addr) (n : nat) : Prop := ∃ K, S !! n = Some (a, K).

(** [S'] extends [S] only at addresses [S] leaves unwritten (lem:vwf-fun
    (2)): events are added after the last and none is rewritten, so [S] is a
    prefix of [S'], and every added event names an address [S] does not. *)
Definition Extends (S S' : Store) : Prop :=
  ∃ T, S' = S ++ T ∧ ∀ e, e ∈ T → e.1 ∉ addrs S.

(** The finite-map view, derived: one tag at each written address (std++'s
    [list_to_map] keeps the first event's). It forgets order, multiplicity
    and stamps, so it says what the store says only where the store is
    write-once ([store_map_spec]); it is never the production store. *)
Definition store_map (S : Store) : gmap Addr Con := list_to_map S.

(** [Cells(S) = |S|], the number of events. *)
Definition cells (S : Store) : nat := length S.

(** [MaxIdx(ρ, S) = max({-1} ∪ dom(S(ρ)))], an integer: [-1] at a position
    with no written index, which natural-number arithmetic could not
    represent. It reads the events alone. *)
Definition max_idx (S : Store) (ρ : Pos) : Z :=
  foldr (λ e acc, if decide (addr_pos e.1 = ρ) then Z.max (Z.of_nat (addr_idx e.1)) acc else acc)
    (-1)%Z S.
