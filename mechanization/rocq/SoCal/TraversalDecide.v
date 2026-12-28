(** * Deciding traversal existence: the procedure

    A computable enumeration of the traversals rule:vwfdata derives from a
    position, an input cursor and a datatype at a store, and the frontier
    cursor of def:front computed from it. [SoCal.Results.TraversalDecide]
    proves the enumeration sound and complete and derives the decision of
    traversal existence and def:front's totality.

    The procedure reads the rule's premises in the rule's order and nothing
    else: the sort of the input cursor, the tag at the cursor's cell, a
    constructor entry of the datatype with that tag, the factored premises
    at the projected entries (each replacing its entry), [tagNext], the
    self-recursive premises threaded one after another, and the sort of the
    end cursor. No hypothesis on the declarations is used, so one tag may
    have several constructor entries and one premise several end cursors:
    the procedure follows every entry and every premise result, so it
    returns a traversal for each end cursor the rule derives, not a chosen
    one (and, outside [⊢data], possibly one tree more than once).

    Recursion is on a fuel. [trav] at fuel [0] returns no traversal, which
    is not a statement that none exists; [traversals] runs it at the fuel
    [length S], which [SoCal.Results.TraversalDecide] proves sufficient
    ([trav_complete], [cone_size_le]): a traversal reads its root cell, and
    every premise is read at a position strictly below (in the same
    region) or at the same position and a larger index. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Envs Traversal.

Section decide.
  Context (DD : Decls).

  (** [TypeOfField(K, j)], computed exactly: defined only where every
      constructor entry named [K] is the same entry
      ([SoCal.Layout.type_of_field] reads the first one). *)
  Definition tof (K : Con) (j : nat) : option Ty :=
    match filter (λ e : Ty * (Con * list Ty), e.2.1 = K) (ctor_entries DD) with
    | e :: es =>
        if decide (Forall (λ e', e' = e) es) then
          if decide (j = 0) then None else e.2.2 !! (j - 1)
        else None
    | [] => None
    end.

  (** [typeAt(τ, π)], computed exactly, by recursion on the path. *)
  Fixpoint tyat (τ : Ty) (π : Path) : option Ty :=
    match π with
    | [] => Some τ
    | κ :: π' =>
        if decide (κ ∈ (fac_keys DD τ).*1) then tof (kcon κ) (kidx κ) ≫= λ τj, tyat τj π' else None
    end.

  (** [c ∈ LayoutCursor(τ)], computed by recursion on the cursor: an entry at
      every factored position, and every entry at a factored position and a
      cursor of its field type. *)
  Fixpoint is_cursor (c : cursor) (τ : Ty) {struct c} : bool :=
    match c with
    | CMk _ s =>
        forallb (λ κ, bool_decide (is_Some (s !! κ))) (fac_keys DD τ).*1 &&
        map_fold (λ κ c' b,
                    b && (bool_decide (κ ∈ (fac_keys DD τ).*1) &&
                          match tof (kcon κ) (kidx κ) with Some τj => is_cursor c' τj | None => false end))
                 true s
    end.

  (** The field vectors [τs] with [(K τs) ∈ Ctors(τ)], one per entry. *)
  Definition ctor_cands (τ : Ty) (K : Con) : list (list Ty) :=
    omap (λ e : Ty * (Con * list Ty), if decide (e.1 = τ ∧ e.2.1 = K) then Some e.2.2 else None)
      (ctor_entries DD).

  Context (St : Store).

  (** The tag of the first event at [ρ[i]]; at a write-once store, the tag
      [S(ρ)(i)]. *)
  Definition tag_at (ρ : Pos) (i : nat) : option Con :=
    snd <$> head (filter (λ e : Event, e.1 = MkAddr ρ i) St).

  (** The factored premises [j + 1 .. j + cnt] (one-based) of constructor
      [K] with fields [τs] at [ρ], from the cursor [d = d_j], each premise
      read by [rec]. Every way of deriving them, as the cursors
      [d_{j+1} ..], the end cursors [g_{j+1} ..] and the derivations. A
      missing field type or an undefined projection gives none. *)
  Fixpoint fac_phase (rec : Pos → cursor → Ty → list vtree) (ρ : Pos) (K : Con) (τs : list Ty)
      (j cnt : nat) (d : cursor) : list (list cursor * list cursor * list vtree) :=
    match cnt with
    | 0 => [([], [], [])]
    | S cnt' =>
        match τs !! j, cur_sub d !! MkKey K (S j) with
        | Some τj, Some cj =>
            t ← rec (pos_child ρ (MkKey K (S j))) cj τj;
            r ← fac_phase rec ρ K τs (S j) cnt' (replace d (MkKey K (S j)) (vj_out (vconcl t)));
            [(replace d (MkKey K (S j)) (vj_out (vconcl t)) :: r.1.1, vj_out (vconcl t) :: r.1.2, t :: r.2)]
        | _, _ => []
        end
    end.

  (** [cnt] self-recursive premises from the cursor [f], each starting where
      the one before ended: the end cursors and the derivations. *)
  Fixpoint self_phase (rec : cursor → list vtree) (cnt : nat) (f : cursor) : list (list cursor * list vtree) :=
    match cnt with
    | 0 => [([], [])]
    | S cnt' =>
        t ← rec f;
        r ← self_phase rec cnt' (vj_out (vconcl t));
        [(vj_out (vconcl t) :: r.1, t :: r.2)]
    end.

  (** The rule instance the data determine. *)
  Definition mk_inst (ρ : Pos) (c : cursor) (τ : Ty) (K : Con) (τs : list Ty)
      (ds gs fs : list cursor) : vinst :=
    VInst ρ (cur_idx c) (cur_sub c) τ K τs (length τs) (num_factored τs τ)
      (length τs - num_factored τs τ) (c :: ds) gs (tag_next (default c (last ds)) :: fs).

  (** The traversals from [c] at [ρ] and [τ] found within [fuel] nested rule
      instances. *)
  Fixpoint trav (fuel : nat) (ρ : Pos) (c : cursor) (τ : Ty) : list vtree :=
    match fuel with
    | 0 => []
    | S fuel' =>
        if is_cursor c τ then
          match tag_at ρ (cur_idx c) with
          | Some K =>
              τs ← ctor_cands τ K;
              a ← fac_phase (trav fuel') ρ K τs 0 (num_factored τs τ) c;
              b ← self_phase (λ f, trav fuel' ρ f τ) (length τs - num_factored τs τ)
                     (tag_next (default c (last a.1.1)));
              if is_cursor (vi_out (mk_inst ρ c τ K τs a.1.1 a.1.2 b.1)) τ
              then [VNode (mk_inst ρ c τ K τs a.1.1 a.1.2 b.1) (a.2 ++ b.2)] else []
          | None => []
          end
        else []
    end.

  (** The traversals from [c] at [ρ] and [τ]: none at a store that is not
      write-once (the judgment reads tags only there), and otherwise those
      found at the fuel [length S]. *)
  Definition traversals (ρ : Pos) (c : cursor) (τ : Ty) : list vtree :=
    if decide (WriteOnce St) then trav (length St) ρ c τ else [].

  (** The type [Θ] and the declarations give a position. *)
  Definition ty_at (Θ : Theta) (ρ : Pos) : option Ty :=
    Θ !! pos_region ρ ≫= λ τR, tyat τR (pos_path ρ).

  (** def:front computed from a resolved cursor [c = M(l)]: [c] at a pending
      location; the end cursor of a traversal at a nonpending one that has
      one; [c] otherwise. Resolution is not computed here: the function is
      read only at a cursor [M] resolves [l] to. *)
  Definition front_of (Θ : Theta) (N : LocSet) (l : Loc) (c : cursor) : cursor :=
    if decide (l ∈ N) then c
    else match ty_at Θ (loc_pos l) with
         | Some τ => match traversals (loc_pos l) c τ with t :: _ => vj_out (vconcl t) | [] => c end
         | None => c
         end.
End decide.
