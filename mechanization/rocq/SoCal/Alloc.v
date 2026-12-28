(** * Allocation well-formedness, constraint realization, members and frontiers

    The constituent predicates of def:storewf that this module encodes, each
    defined at any store, map, environments and declarations. No
    write-log, [⊢data] or runtime-map formation condition is part of a
    definition; those are hypotheses of the results that need them
    ([SoCal.Results.Alloc]). Write-once is different: the traversal
    judgment [VWF] reads tags through [TagAt], which includes it, so every
    predicate that reads a traversal holds of one only at a write-once
    store ([VWF_WO]). [Front]'s failure fallback asks write-once
    explicitly, so that a store outside the source's domain is no
    evidence of traversal failure.

    - def:creal: [Realizes] (one constructor per branch) and [CReal].
    - def:poschain: [Pred] (same-position predecessor), [PosChain] (finite,
      the singleton included), and the field-only specialization
      [FieldPosChain] with [FieldJoined], the endpoint convention of
      swf:chains.
    - def:allocwf: [AllocWF], its items awf:unstarted, awf:entry,
      awf:entry-written and awf:above-mark, at every path.
    - swf:nursery and swf:claims-walk: [Nursery], [ClaimsWalk].
    - def:endof, def:memberreadset, def:memberboundary, def:front: the
      relations [EndOf], [MemberReads], [MemBoundary], [Front].

    [M(l)] is resolution ([MRes], def:mresolve) throughout, a relation:
    each predicate reads one resolved cursor; under distinct key atoms the
    reading is unique ([SoCal.Results.Alloc]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Envs Resolve Traversal Typing.

Section alloc.
  Context (DD : Decls) (Θ : Theta).

  (** [M] is defined at [l] (by resolution). *)
  Definition MDef (M : MEnv) (l : Loc) : Prop := ∃ c, MRes DD Θ M l c.

  (** Every cursor of [c] is at index 0: the root and every entry, at any
      depth. *)
  Definition AllZero (c : cursor) : Prop := ∀ π c', proj c π = Some c' → cur_idx c' = 0.

  (** ** Constraint realization (def:creal) *)

  (** The entry [C(l)] and the binding [M(l)] agree, [M] resolving [l] and
      the predecessor the entry names. The predecessor stands at [l]'s
      position, as the entry forms are written. A [start] entry stands at
      its own region: def:creal's pattern [C(L^{R.π}) = start(R, τ)] reads
      the key's region as the entry's (Lean's [CReal]: [l.pos.region = R]).
      At [advanceField] the annotation contributes its type only: its
      location is not resolved, and its position is not constrained. *)
  Inductive Realizes (S : Store) (M : MEnv) (l : Loc) : LocExpr → Prop :=
    | Real_Start R τ c :
        MRes DD Θ M l c → AllZero c → pos_region (loc_pos l) = R → Realizes S M l (LStart R τ)
    | Real_Tags l' K c c' :
        loc_pos l' = loc_pos l → MRes DD Θ M l c → MRes DD Θ M l' c' → c = tag_next c' →
        Realizes S M l (LAdvTags l' K)
    | Real_After τ' l' c c' :
        loc_pos l' = loc_pos l → MRes DD Θ M l c → MRes DD Θ M l' c' → VWF DD S (loc_pos l) c' τ' c →
        Realizes S M l (LAfter (MkLTy τ' l'))
    | Real_Field l' K j t0 c c' cj g :
        loc_pos l' = loc_pos l → MRes DD Θ M l c → MRes DD Θ M l' c' →
        proj c' [MkKey K j] = Some cj → VWF DD S (pos_extend (loc_pos l) [MkKey K j]) cj (lty_ty t0) g →
        c = replace c' (MkKey K j) g →
        Realizes S M l (LAdvField l' K j t0).

  Definition CReal (S : Store) (C : CEnv) (M : MEnv) : Prop :=
    ∀ l le, C !! l = Some le → Realizes S M l le.

  (** ** Allocation well-formedness (def:allocwf) *)

  (** awf:entry-written: a traversal from [c] at [τ] exists, or [c]'s root
      cell is unwritten. *)
  Definition EntryWritten (S : Store) (ρ : Pos) (c : cursor) (τ : Ty) : Prop :=
    (∃ c', VWF DD S ρ c τ c') ∨ cur_idx c ∉ written_at S ρ.

  (** awf:above-mark: [c]'s root index exceeds [MaxIdx(ρ, S)], an integer. *)
  Definition EntryPending (S : Store) (ρ : Pos) (c : cursor) : Prop := (Z.of_nat (cur_idx c) > max_idx S ρ)%Z.

  Definition AllocWF (S : Store) (M : MEnv) (A : AEnv) (N : LocSet) : Prop :=
    (** awf:unstarted, at every region of [A]. *)
    (∀ R, A !! R = Some Unstarted →
       ¬ ∃ Lx π c, PathsReg DD Θ R π ∧ MRes DD Θ M (MkLoc Lx (MkPos R π)) c) ∧
    (** awf:entry, at every position of [A] whose observation is a location
        [E], with (a) and (b) at [M(E)] and the position's own type. *)
    (∀ R π E, Observe DD Θ A R π (OLoc E) →
       ∃ c τ, MRes DD Θ M E c ∧ TyAt DD Θ (MkPos R π) τ ∧
         (E ∉ N → EntryWritten S (MkPos R π) c τ) ∧
         (E ∈ N → EntryPending S (MkPos R π) c)).

  (** ** Nursery and consumable walks (swf:nursery, swf:claims-walk) *)

  Definition Nursery (S : Store) (M : MEnv) (N : LocSet) : Prop :=
    ∀ l, l ∈ N → ∃ c, MRes DD Θ M l c ∧ cur_idx c ∉ written_at S (loc_pos l).

  Definition ClaimsWalk (S : Store) (M : MEnv) (U : LocSet) : Prop :=
    ∀ l, l ∈ U → ∃ c, MRes DD Θ M l c ∧ cur_idx c ∈ written_at S (loc_pos l) ∧
      ∃ τ c', TyAt DD Θ (loc_pos l) τ ∧ VWF DD S (loc_pos l) c τ c'.

  (** ** Ends, read sets, boundaries, frontiers *)

  (** def:endof: the end cursor of the traversal from [M(l)] at the type
      [l]'s position determines. *)
  Definition EndOf (S : Store) (M : MEnv) (l : Loc) (c' : cursor) : Prop :=
    ∃ c τ, MRes DD Θ M l c ∧ TyAt DD Θ (loc_pos l) τ ∧ VWF DD S (loc_pos l) c τ c'.

  (** def:memberreadset: the read set of a valid traversal tree from [M(l)]. *)
  Definition MemberReads (S : Store) (M : MEnv) (l : Loc) (X : gset Addr) : Prop :=
    ∃ c τ c' t, MRes DD Θ M l c ∧ TyAt DD Θ (loc_pos l) τ ∧ Valid DD S t ∧
      vconcl t = VJ (loc_pos l) c τ c' ∧ X = reads t.

  (** def:memberboundary: [M(l)] for a pending member, [EndOf(l)] for a
      consumable one. *)
  Definition MemBoundary (S : Store) (M : MEnv) (N U : LocSet) (l : Loc) (c : cursor) : Prop :=
    (l ∈ N ∧ MRes DD Θ M l c) ∨ (l ∈ U ∧ EndOf S M l c).

  (** def:front: the traversal's end cursor when [l ∉ N] and a traversal at
      the position's type exists; [M(l)] otherwise. "Otherwise" is [l ∈ N]
      or, at a write-once store (where the source reads the definition), a
      proof that no traversal exists: missing evidence is not evidence of
      failure. *)
  Definition Front (S : Store) (M : MEnv) (N : LocSet) (l : Loc) (c : cursor) : Prop :=
    ∃ c0, MRes DD Θ M l c0 ∧
      ((l ∉ N ∧ ∃ τ, TyAt DD Θ (loc_pos l) τ ∧ VWF DD S (loc_pos l) c0 τ c) ∨
       ((l ∈ N ∨ (WriteOnce S ∧ ¬ ∃ τ c1, TyAt DD Θ (loc_pos l) τ ∧ VWF DD S (loc_pos l) c0 τ c1)) ∧ c = c0)).
End alloc.

(** ** Predecessors and position chains (def:poschain) *)

(** [l] is a predecessor of [l'] at [C]: [C(l')] is [advanceTags], [after]
    or [advanceField] naming [l], both at one position. *)
Definition Pred (C : CEnv) (l l' : Loc) : Prop :=
  loc_pos l = loc_pos l' ∧
  ((∃ K, C !! l' = Some (LAdvTags l K)) ∨ (∃ τ, C !! l' = Some (LAfter (MkLTy τ l))) ∨
   (∃ K k t, C !! l' = Some (LAdvField l K k t))).

(** An [advanceField] predecessor link. *)
Definition FieldPred (C : CEnv) (l l' : Loc) : Prop :=
  loc_pos l = loc_pos l' ∧ ∃ K k t, C !! l' = Some (LAdvField l K k t).

(** A position chain at [ρ]: a non-empty sequence at [ρ], each entry a
    successor of the one before. The singleton has no adjacent pair. *)
Definition PosChain (C : CEnv) (ρ : Pos) (ls : list Loc) : Prop :=
  ls ≠ [] ∧ Forall (λ l, loc_pos l = ρ) ls ∧ ∀ i a b, ls !! i = Some a → ls !! S i = Some b → Pred C a b.

(** A position chain whose every link is an [advanceField] link. *)
Definition FieldPosChain (C : CEnv) (ρ : Pos) (ls : list Loc) : Prop :=
  PosChain C ρ ls ∧ ∀ i a b, ls !! i = Some a → ls !! S i = Some b → FieldPred C a b.

(** swf:chains' joining relation: some field-only chain at [ρ] has
    [{L_0, L_k} = {x, y}]. *)
Definition FieldJoined (C : CEnv) (ρ : Pos) (x y : Loc) : Prop :=
  ∃ ls l0 lk, FieldPosChain C ρ ls ∧ head ls = Some l0 ∧ last ls = Some lk ∧
    ((l0 = x ∧ lk = y) ∨ (l0 = y ∧ lk = x)).
