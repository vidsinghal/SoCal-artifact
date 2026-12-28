(** * Store well-formedness, the static/runtime invariant, configuration well-formedness

    - def:storewf: ten clauses here, each a standalone predicate (the
      other four, [CReal], [AllocWF], [Nursery], [ClaimsWalk], are in
      [SoCal.Alloc]), and [StoreWF], all fourteen. [M(x)(π)] is [root_at c π] at
      a resolution [c] of [x]; a clause guarded by "resolved by [M]"
      quantifies over resolutions. Where the source names a cursor or a
      stamp (claims-cover's member and end, member-front's boundary and
      frontier, node-order's stamps), the clause asserts it exists. The
      preamble's reading conditions (write-once or a write log at the
      allocated positions; [⊢data]) are [StoreWFDomain], kept apart from the
      clauses.
    - def:wfinv: [WfInv], its four items, adequacy at the invariant's frame
      (no result).
    - def:cfgwf: [CfgWFAt] names the witness (its derivation, components,
      result location and outputs) and states the items read at it;
      [CfgWF] adds cfgwf:wfdecl and cfgwf:tcfun and hides the witness. The formation
      paragraph is [CfgFormation]: the location map's typed keys and
      distinct key atoms, and the input and output allocation environments
      of their sort ([AOfSort]: every family at a region of [dom Θ], total
      on the paths of its type). The other components are finite by representation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Envs Resolve StoreView Traversal Deriv Chains
  Typing Admission Coherent Alloc.

Section storewf.
  Context (DD : Decls) (Θ : Theta).

  (** [ρ'] extends [ρ] by [π']. *)
  Definition Below (ρ : Pos) (π' : Path) : Pos := pos_extend ρ π'.

  (** swf:complete: every complete location resolves and traverses at its
      position's type. *)
  Definition Complete (S : Store) (M : MEnv) (Σ : LocSet) : Prop :=
    ∀ l, l ∈ Σ → ∃ c, MRes DD Θ M l c ∧ ∃ τ c', TyAt DD Θ (loc_pos l) τ ∧ VWF DD S (loc_pos l) c τ c'.

  (** swf:claims-cover: every written cell at an allocated position lies
      in some consumable member's interval [M(L_u)(π') ≤ i < EndOf(L_u)(π')],
      at a path [π'] of the member's type. *)
  Definition ClaimsCover (S : Store) (M : MEnv) (U : LocSet) : Prop :=
    ∀ ρ i, AllocPos DD Θ M ρ → i ∈ written_at S ρ →
      ∃ lu π' τ c ce k1 k2, lu ∈ U ∧ TyAt DD Θ (loc_pos lu) τ ∧ PathOf DD τ π' ∧ ρ = Below (loc_pos lu) π' ∧
        MRes DD Θ M lu c ∧ EndOf DD Θ S M lu ce ∧ root_at c π' = Some k1 ∧ root_at ce π' = Some k2 ∧
        k1 ≤ i < k2.

  (** swf:claims-disjoint: distinct consumable members (as located
      locations) read disjoint cells. *)
  Definition ClaimsDisjoint (S : Store) (M : MEnv) (U : LocSet) : Prop :=
    ∀ l1 l2 X1 X2, l1 ∈ U → l2 ∈ U → l1 ≠ l2 → MemberReads DD Θ S M l1 X1 → MemberReads DD Θ S M l2 X2 →
      X1 ∩ X2 = ∅.

  (** swf:chains, its three conjuncts. *)
  Definition ChainsRoots (C : CEnv) (M : MEnv) (N : LocSet) : Prop :=
    ∀ x y cx cy, x ∈ N → y ∈ N → loc_pos x = loc_pos y → MRes DD Θ M x cx → MRes DD Θ M y cy →
      (cur_idx cx = cur_idx cy ↔ FieldJoined C (loc_pos x) x y).

  (** At most one entry of [C], over all of [dom C], names a pending
      location as its argument. *)
  Definition ChainsUses (C : CEnv) (N : LocSet) : Prop :=
    ∀ x l1 l2 le1 le2, x ∈ N → C !! l1 = Some le1 → C !! l2 = Some le2 →
      le_source le1 = Some x → le_source le2 = Some x → l1 = l2.

  Definition ChainsEntry (C : CEnv) (A : AEnv) (N : LocSet) : Prop :=
    ∀ R π E, Observe DD Θ A R π (OLoc E) → E ∈ N → ¬ InSources C E.

  Definition Chains (C : CEnv) (A : AEnv) (M : MEnv) (N : LocSet) : Prop :=
    ChainsRoots C M N ∧ ChainsUses C N ∧ ChainsEntry C A N.

  (** swf:entry-max: every pending member at an entry's position has root
      index at most the entry's. *)
  Definition EntryMax (A : AEnv) (M : MEnv) (N : LocSet) : Prop :=
    ∀ R π E x cx cE, Observe DD Θ A R π (OLoc E) → x ∈ N → loc_pos x = MkPos R π →
      MRes DD Θ M x cx → MRes DD Θ M E cE → cur_idx cx ≤ cur_idx cE.

  (** swf:node-order: at every node of a consumable member's traversal,
      its root cell was written after every other cell it reads. *)
  Definition NodeOrder (S : Store) (M : MEnv) (U : LocSet) : Prop :=
    ∀ lu c τ c' t t', lu ∈ U → MRes DD Θ M lu c → TyAt DD Θ (loc_pos lu) τ → Valid DD S t →
      vconcl t = VJ (loc_pos lu) c τ c' → t' ∈ subtrees t →
      ∀ a, a ∈ reads t' → a ≠ MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')) →
        ∃ n0 n, Stamp S (MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t'))) n0 ∧ Stamp S a n ∧ n < n0.

  (** swf:cursor-cut: below the boundary cursor at [π₁], before everything
      at or above it at any extension [π₂] of [π₁] (non-strict prefix). *)
  Definition CursorCut (S : Store) (M : MEnv) (N U : LocSet) : Prop :=
    ∀ lx c τ π1 π3 k1 k2 i1 i2, lx ∈ N ∪ U → MemBoundary DD Θ S M N U lx c →
      TyAt DD Θ (loc_pos lx) τ → PathOf DD τ π1 → PathOf DD τ (π1 ++ π3) →
      root_at c π1 = Some k1 → root_at c (π1 ++ π3) = Some k2 →
      i1 ∈ written_at S (Below (loc_pos lx) π1) → i1 < k1 →
      i2 ∈ written_at S (Below (loc_pos lx) (π1 ++ π3)) → k2 ≤ i2 →
      ∃ n1 n2, Stamp S (MkAddr (Below (loc_pos lx) π1) i1) n1 ∧
        Stamp S (MkAddr (Below (loc_pos lx) (π1 ++ π3)) i2) n2 ∧ n1 < n2.

  (** [Spans_N(L_x, ρ)]: [L_x]'s own atom is pending again at a strict
      descendant [ρ.π'], [π' ≠ ε] a path of [ρ]'s type. *)
  Definition Spans (N : LocSet) (L : Atom) (ρ : Pos) : Prop :=
    ∃ π' τ, π' ≠ [] ∧ TyAt DD Θ ρ τ ∧ PathOf DD τ π' ∧ MkLoc L (Below ρ π') ∈ N.

  (** swf:straddler: a spanning pending member at an entry's position is
      the entry's chain root, which is therefore defined. *)
  Definition Straddler (C : CEnv) (A : AEnv) (N : LocSet) : Prop :=
    ∀ R π E x, Observe DD Θ A R π (OLoc E) → x ∈ N → loc_pos x = MkPos R π →
      Spans N (loc_atom x) (MkPos R π) → ChainRoot C E x.

  (** swf:member-front: a resolved member standing at an entry's position
      has a boundary and the entry a frontier, and every boundary and every
      frontier is defined at every path of the position's type, the
      boundary's index at most the frontier's. The source's boundary and
      frontier are functions; the relations here are read at every
      witness, and their existence is asserted, so no case is vacuous. *)
  Definition MemberFront (S : Store) (A : AEnv) (M : MEnv) (N U : LocSet) : Prop :=
    ∀ R π E lx, Observe DD Θ A R π (OLoc E) → lx ∈ N ∪ U → loc_pos lx = MkPos R π → MDef DD Θ M lx →
      (∃ cb cf, MemBoundary DD Θ S M N U lx cb ∧ Front DD Θ S M N E cf) ∧
      ∀ cb cf τ π', MemBoundary DD Θ S M N U lx cb → Front DD Θ S M N E cf →
        TyAt DD Θ (MkPos R π) τ → PathOf DD τ π' →
        ∃ kb kf, root_at cb π' = Some kb ∧ root_at cf π' = Some kf ∧ kb ≤ kf.

  (** The same inequality at some boundary and some frontier only. Weaker
      than [MemberFront] where the boundary is not unique (a member in
      [N ∩ U]); the same given swf:nursery, swf:claims-walk, ⊢data and
      the location map's formation ([MemberFront_iff]). *)
  Definition MemberFrontSome (S : Store) (A : AEnv) (M : MEnv) (N U : LocSet) : Prop :=
    ∀ R π E lx, Observe DD Θ A R π (OLoc E) → lx ∈ N ∪ U → loc_pos lx = MkPos R π → MDef DD Θ M lx →
      ∃ cb cf, MemBoundary DD Θ S M N U lx cb ∧ Front DD Θ S M N E cf ∧
        ∀ τ π', TyAt DD Θ (MkPos R π) τ → PathOf DD τ π' →
          ∃ kb kf, root_at cb π' = Some kb ∧ root_at cf π' = Some kf ∧ kb ≤ kf.

  (** swf:nursery-cross: a strict lead at [π₁] gives a non-strict one at any
      extension; equality at [π₁] gives nothing. *)
  Definition NurseryCross (M : MEnv) (N : LocSet) : Prop :=
    ∀ x y cx cy τ π1 π3 kx1 ky1 kx2 ky2, x ∈ N → y ∈ N → loc_pos x = loc_pos y →
      MRes DD Θ M x cx → MRes DD Θ M y cy → TyAt DD Θ (loc_pos x) τ → PathOf DD τ π1 → PathOf DD τ (π1 ++ π3) →
      root_at cx π1 = Some kx1 → root_at cy π1 = Some ky1 → root_at cx (π1 ++ π3) = Some kx2 →
      root_at cy (π1 ++ π3) = Some ky2 → kx1 < ky1 → kx2 ≤ ky2.

  (** def:storewf: all fourteen clauses. *)
  Definition StoreWF (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) : Prop :=
    Complete S M Σ ∧ CReal DD Θ S C M ∧ AllocWF DD Θ S M A N ∧ Nursery DD Θ S M N ∧
    ClaimsWalk DD Θ S M U ∧ ClaimsCover S M U ∧ ClaimsDisjoint S M U ∧
    Chains C A M N ∧ EntryMax A M N ∧ NodeOrder S M U ∧ CursorCut S M N U ∧
    Straddler C A N ∧ MemberFront S A M N U ∧ NurseryCross M N.

  (** The preamble's reading conditions for the judgment as a whole. *)
  Definition StoreWFDomain (M : MEnv) (S : Store) : Prop := WLog (AllocPos DD Θ M) S ∧ WfDecl DD.
End storewf.

(** ** The static/runtime invariant (def:wfinv) *)

(** [Θ; Γ;Σ;C;A;N;U ⊢_inv M;S;e]: a write log at the allocated positions,
    [⊢data], store well-formedness, and adequacy of [Θ] for the components,
    the runtime state, the declarations and the bootstrap data (the frame
    without a result). *)
Definition WfInv (DD : Decls) (FD : list FunDecl) (b : Boot) (Θ : Theta) (G : TyCtx) (Ω : AlCtx)
    (M : MEnv) (S : Store) (e : Expr) : Prop :=
  WLog (AllocPos DD Θ M) S ∧ WfDecl DD ∧
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S ∧
  Adequate DD Θ (judg_frame G Ω None (Some e) S M FD (Some b)).

(** ** Configuration well-formedness (def:cfgwf) *)

(** The formation paragraph: [M]'s cursors at their keys' types, its key
    atoms distinct, and the witness's input and output allocation
    environments of their sort. *)
Definition CfgFormation (DD : Decls) (Θ : Theta) (M : MEnv) (A A' : AEnv) : Prop :=
  MKeysTyped DD Θ M ∧ MAtomsUnique M ∧ AOfSort DD Θ A ∧ AOfSort DD Θ A'.

(** [⊢ ⟨Θ;S;M;e⟩ : τ] at the witness: the derivation [t] of
    [Θ; ∅;Σ;C; A;N;U ⊢ e : τ@l ⊣ Ω'], discharged outright, with binder
    uniqueness, containment, the invariant, the bootstrap binding and
    formation. The result location [l] need not be the bootstrap's. *)
Definition CfgWFAt (DD : Decls) (FD : list FunDecl) (b : Boot) (Θ : Theta) (S : Store) (M : MEnv) (e : Expr)
    (τ : Ty) (t : rtree TLabel) (G : TyCtx) (Ω : AlCtx) (l : Loc) (Ω' : AlCtx) : Prop :=
  tc_G G = ∅ ∧ TValid DD FD t ∧ tconcl t = JExp (MkEJ Θ G Ω e (MkLTy τ l) Ω') ∧
  DischargedOutright (MkEJ Θ G Ω e (MkLTy τ l) Ω') ∧
  SinglyBoundAgainst e FD (b_atom b) (b_reg b) ∧
  Grounded G Ω M e FD ∧
  WfInv DD FD b Θ G Ω M S e ∧
  MDef DD Θ M (loc_root (b_atom b) (b_reg b)) ∧
  CfgFormation DD Θ M (ac_A Ω) (ac_A Ω').

Definition CfgWF (DD : Decls) (FD : list FunDecl) (b : Boot) (Θ : Theta) (S : Store) (M : MEnv) (e : Expr)
    (τ : Ty) : Prop :=
  WfDecl DD ∧ (∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ fd))) ∧
  ∃ t G Ω l Ω', CfgWFAt DD FD b Θ S M e τ t G Ω l Ω'.
