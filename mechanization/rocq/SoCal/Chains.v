(** * Chains, predecessors and roots

    Section "Chains, Predecessors, and Roots" of [socal-design.tex]:
    def:sources, def:fieldchain, def:fieldlinks, def:chainroot.

    - [InFieldLinks C l] is membership in [FieldLinks(C)], and [InSources C l]
      membership in [Sources(C)]; both are sets read off the finite map [C],
      so membership is the faithful reading.
    - [FieldChain] is the definition's existential over the location
      sequence [L_0 … L_{j-1}]. The sequence is internal to the predicate: it
      is never data of a typing instance. At [j = 1] the range of [C]
      equations is empty ([FieldChain_one]).
    - [ChainRoot] is a relation, inductively: a finite chain of
      [advanceField] predecessor edges, all at one position, ending at a
      location outside [FieldLinks(C)]. Its finite-sequence presentation
      [ChainRootSeq] is the definition's text; the two are equivalent
      ([ChainRoot_iff_seq], [SoCal.Results.Chains]). No acyclicity of [C] is
      assumed: on a cycle of [advanceField] edges the root is undefined
      ([Examples.TypingReject], [ex_chainroot_cycle]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Envs.

(** The location a location expression is defined from (def:sources): a
    [start] form names none; [advanceTags], [after] and [advanceField] each
    name one. *)
Definition le_source (le : LocExpr) : option Loc :=
  match le with
  | LStart _ _ => None
  | LAdvTags l _ => Some l
  | LAfter t => Some (lty_loc t)
  | LAdvField l _ _ _ => Some l
  end.

(** [l ∈ Sources(C)] (def:sources). *)
Definition InSources (C : CEnv) (l : Loc) : Prop :=
  ∃ l1 le, C !! l1 = Some le ∧ le_source le = Some l.

(** [l ∈ FieldLinks(C)] (def:fieldlinks): [l ∈ dom C] and [C(l)] is an
    [advanceField] form. *)
Definition InFieldLinks (C : CEnv) (l : Loc) : Prop :=
  ∃ l' K j t, C !! l = Some (LAdvField l' K j t).

Section chains.
  Context (DD : Decls).

  (** [FieldChain(C, L_0^{R.π}, K, j, L'^{R.π})] (def:fieldchain): there are
      [L_0^{R.π}, …, L_{j-1}^{R.π}] with [L' = L_{j-1}] and, for every
      [1 ≤ k ≤ j-1],
      [C(L_k^{R.π}) = advanceField(L_{k-1}^{R.π}, K, k,
         typeoffield(K,k)@L_0^{R.π.(K,k)})].
      The sequence is the list [Ls] of atoms, all at the one position of
      [L_0]; [L'] stands there too. [j ≥ 1] for [L_{j-1}] to exist. The
      equation on [typeoffield(K,k)] asserts that it is defined. *)
  Definition FieldChain (C : CEnv) (l0 : Loc) (K : Con) (j : nat) (l' : Loc) : Prop :=
    1 ≤ j ∧ loc_pos l' = loc_pos l0 ∧
    ∃ Ls : list Atom,
      length Ls = j ∧ Ls !! 0 = Some (loc_atom l0) ∧ Ls !! (j - 1) = Some (loc_atom l') ∧
      ∀ k, 1 ≤ k → k ≤ j - 1 →
        ∃ ak ak1 τk, Ls !! k = Some ak ∧ Ls !! (k - 1) = Some ak1 ∧ TypeOfField DD K k τk ∧
          C !! MkLoc ak (loc_pos l0) =
            Some (LAdvField (MkLoc ak1 (loc_pos l0)) K k
                    (MkLTy τk (MkLoc (loc_atom l0) (pos_extend (loc_pos l0) [MkKey K k])))).
End chains.

(** [ChainRoot(C, l) = r] (def:chainroot), inductively: [l] is its own root
    when it is outside [FieldLinks(C)]; otherwise, when [C(l)] is an
    [advanceField] form from a location at [l]'s own position, the root of
    that location. A derivation is a finite chain, so the root is defined
    exactly where following the edges backward reaches an end. *)
Inductive ChainRoot (C : CEnv) : Loc → Loc → Prop :=
  | CR_base l : ¬ InFieldLinks C l → ChainRoot C l l
  | CR_step l l' K k t r :
      C !! l = Some (LAdvField l' K k t) → loc_pos l' = loc_pos l → ChainRoot C l' r → ChainRoot C l r.

(** The definition's text: a finite sequence [L_0, …, L_k = L], all at [L]'s
    position, with [L_0 ∉ FieldLinks(C)] and
    [C(L_i) = advanceField(L_{i-1}, K_i, k_i, τ̂_i)] for [1 ≤ i ≤ k]; the
    value is [L_0]. [Ls] lists the atoms [L_0 … L_k]. *)
Definition ChainRootSeq (C : CEnv) (l r : Loc) : Prop :=
  ∃ Ls : list Atom,
    length Ls ≥ 1 ∧ Ls !! (length Ls - 1) = Some (loc_atom l) ∧
    (∃ a0, Ls !! 0 = Some a0 ∧ r = MkLoc a0 (loc_pos l) ∧ ¬ InFieldLinks C r) ∧
    ∀ i, 1 ≤ i → i ≤ length Ls - 1 →
      ∃ ai ai1 K k t, Ls !! i = Some ai ∧ Ls !! (i - 1) = Some ai1 ∧
        C !! MkLoc ai (loc_pos l) = Some (LAdvField (MkLoc ai1 (loc_pos l)) K k t).
