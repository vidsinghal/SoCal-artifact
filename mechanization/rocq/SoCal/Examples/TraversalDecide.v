(** * Traversal decision and frontier totality: examples

    Predicate examples (no derivation of a term, no execution), over the
    declarations and stores of [Examples.Foundations] and
    [Examples.Traversal]. Each enumeration is evaluated in the kernel by
    conversion. Negative facts are proved: an empty enumeration at the
    fuel [length S] is turned into a proof that no traversal exists by
    [traversals_nil_iff].

    Three different things are kept apart:
    - a *rejected traversal*: the location resolves, the store is
      write-once, and the rule derives nothing; the frontier is the
      resolving cursor ([extd_front_unwritten], [extd_front_missing_cell]);
    - an *unresolved location*: [M] gives no cursor, and there is no
      frontier ([extd_unresolved]);
    - a store that is *not write-once*: the judgment is not read there,
      and a nonpending location has no frontier ([extd_dup]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Typing Chains Dynamic Results.Dynamic
  Alloc Results.Alloc Results.VWFMeta TraversalDecide Results.TraversalDecide
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Dynamic Examples.Alloc Examples.StoreWF.

(** ** The enumeration *)

(** Mixed factored and self-recursive fields, [Node(MkP, Leaf, Leaf)]: the
    one derivation, [Examples.Traversal]'s tree. *)
Example extd_node : traversals DD St_node ρ0 (cTree 0 0) Tree = [node ρ0 0 0].
Proof. reflexivity. Qed.

(** A factored field whose own value has factored and self-recursive
    fields, [MkBox(Node(MkP, Leaf, Leaf), MkP)]. *)
Example extd_box : traversals DD St_box ρ0 (cBox 0 0 0 0) Box = [box_t].
Proof. reflexivity. Qed.

(** Successive self-recursive children, each starting where the one before
    ended, with a nested node: [Node(MkP, Node(MkP, Leaf, Leaf), Leaf)].
    The root's second child is read at index [4], the end of the first;
    the payload cursor is threaded [0 → 1 → 2] through both nodes. *)
Definition St_deep : Store :=
  [(MkAddr ρ0 0, Node); (MkAddr ρ1 0, MkP); (MkAddr ρ0 1, Node); (MkAddr ρ1 1, MkP);
   (MkAddr ρ0 2, Leaf); (MkAddr ρ0 3, Leaf); (MkAddr ρ0 4, Leaf)].

Example extd_deep :
  (λ t, vj_out (vconcl t)) <$> traversals DD St_deep ρ0 (cTree 0 0) Tree = [cTree 5 2] ∧
  (λ t, (λ k, vj_in (vconcl k)) <$> vt_kids t) <$> traversals DD St_deep ρ0 (cTree 0 0) Tree
    = [[cP 0; cTree 1 1; cTree 4 2]].
Proof. split; reflexivity. Qed.

(** ** Rejections, each with its proof of nonexistence *)

Lemma no_traversal St ρ c τ : traversals DD St ρ c τ = [] → ¬ ∃ c', VWF DD St ρ c τ c'.
Proof. apply traversals_nil_iff. Qed.

(** An unwritten root: [St_node] writes no cell [ρ0[3]]. *)
Example extd_unwritten : ¬ ∃ c', VWF DD St_node ρ0 (cTree 3 1) Tree c'.
Proof. apply no_traversal. reflexivity. Qed.

(** A written root with a missing descendant: the [Node] tag and the first
    subtree are there, the second subtree's cell [ρ0[2]] is not. *)
Example extd_missing_self_child :
  TagAt St_missing ρ0 0 Node ∧ ¬ ∃ c', VWF DD St_missing ρ0 (cTree 0 0) Tree c'.
Proof. split; [split; [by_decide|by exists 2]|]. apply no_traversal. reflexivity. Qed.

(** A written root whose factored field's cell [ρ1[0]] is missing. *)
Definition St_nopayload : Store := [(MkAddr ρ0 0, Node); (MkAddr ρ0 1, Leaf); (MkAddr ρ0 2, Leaf)].

Example extd_missing_factored_child :
  TagAt St_nopayload ρ0 0 Node ∧ ¬ ∃ c', VWF DD St_nopayload ρ0 (cTree 0 0) Tree c'.
Proof. split; [split; [by_decide|by exists 0]|]. apply no_traversal. reflexivity. Qed.

(** An incompatible tag: the cell holds [Zero], which is no constructor of
    [Tree]. *)
Definition St_zero : Store := [(MkAddr ρ0 0, Zero)].

Example extd_bad_tag : TagAt St_zero ρ0 0 Zero ∧ ¬ ∃ c', VWF DD St_zero ρ0 (cTree 0 0) Tree c'.
Proof. split; [split; [by_decide|by exists 0]|]. apply no_traversal. reflexivity. Qed.

(** A cursor that is not of the datatype's sort (no entry at the factored
    position): rejected by the sort convention, before any read. *)
Example extd_bad_sort : ¬ IsCursor DD Tree (CMk 0 ∅) ∧ ¬ ∃ c', VWF DD St_node ρ0 (CMk 0 ∅) Tree c'.
Proof. split; [apply not_IsCursor_missing|]. apply no_traversal. reflexivity. Qed.

(** An undefined required projection. At the rejected declaration
    [Node Tree P Tree] ([DD_interleaved], outside [⊢data]) the rule's one
    factored premise reads field 1 at the key [(Node, 1)], which is not a
    factored position of [Tree]: a cursor of the sort has no entry there.
    Every cell a value would need is written; the projection alone is
    missing. *)
Definition cTree2 (i j : nat) : cursor := CMk i {[MkKey Node 2 := cP j]}.
Definition St_inter : Store :=
  [(MkAddr ρ0 0, Node); (MkAddr ρ0 1, Leaf); (MkAddr ρ0 2, Leaf);
   (MkAddr (pos_child ρ0 (MkKey Node 1)) 0, Leaf); (MkAddr (pos_child ρ0 (MkKey Node 2)) 0, MkP)].

Example extd_missing_projection :
  is_cursor DD_interleaved (cTree2 0 0) Tree = true ∧
  proj (cTree2 0 0) [MkKey Node 1] = None ∧
  (λ t, vj_out (vconcl t)) <$> traversals DD_interleaved St_inter ρ0 (cTree2 1 0) Tree = [cTree2 2 0] ∧
  ¬ ∃ c', VWF DD_interleaved St_inter ρ0 (cTree2 0 0) Tree c'.
Proof. split_and!; [reflexivity..|]. apply traversals_nil_iff. reflexivity. Qed.

(** ** The fuel bound

    [Succ (Succ Zero)] is a chain of three nested rule instances over a
    store of three events: the fuel [length S = 3] finds it, and the fuel
    [2] does not, although the traversal exists. An empty result at a
    fuel below the measure is therefore no proof of nonexistence, and the
    fuel [length S - 1] is not sufficient in general. *)
Example extd_fuel :
  length St_nat = 3 ∧ trav DD St_nat 3 ρ0 (CMk 0 ∅) Nat = [nat_t] ∧
  traversals DD St_nat ρ0 (CMk 0 ∅) Nat = [nat_t] ∧
  trav DD St_nat 2 ρ0 (CMk 0 ∅) Nat = [] ∧ (∃ c', VWF DD St_nat ρ0 (CMk 0 ∅) Nat c').
Proof.
  split_and!; [reflexivity..|]. exists (CMk 3 ∅). apply VWF_iff_tree. exists nat_t.
  by destruct ex_nat as (? & ? & _).
Qed.

(** The measure, not the store's length, is what a call needs: from index
    [2] one instance is read, and the fuel [1] is enough. *)
Example extd_fuel_cone : cone_size St_nat ρ0 2 = 1 ∧ trav DD St_nat 1 ρ0 (CMk 2 ∅) Nat = [zero_t ρ0 2].
Proof. split; reflexivity. Qed.

(** ** Frontiers *)

Lemma St_node_WO : WriteOnce St_node.
Proof. by_decide. Qed.

(** A pending location with an existing traversal: the frontier is the
    resolving cursor, not the traversal's end. *)
Example extd_front_pending :
  (∃ c', VWF DD St_node ρ0 (cTree 0 0) Tree c') ∧
  front_of DD St_node Θ_n {[ls0]} ls0 (cTree 0 0) = cTree 0 0 ∧
  Front DD Θ_n St_node M_n {[ls0]} ls0 (cTree 0 0) ∧
  ¬ Front DD Θ_n St_node M_n {[ls0]} ls0 (cTree 3 1).
Proof.
  assert (HN : ls0 ∈ ({[ls0]} : LocSet)) by set_solver.
  assert (F : Front DD Θ_n St_node M_n {[ls0]} ls0 (cTree 0 0)).
  { pose proof (Front_front_of St_node M_n _ ls0 (cTree 0 0) (or_introl HN) ls0_res) as F.
    by rewrite (front_of_pending St_node _ ls0 (cTree 0 0) HN) in F. }
  split_and!.
  - exists (cTree 3 1). apply (traversals_VWF St_node ρ0 (cTree 0 0) Tree (node ρ0 0 0)). left.
  - by apply front_of_pending.
  - done.
  - intros F'. by pose proof (Front_functional _ _ _ _ _ _ DD_wf M_n_unique F' F).
Qed.

(** A nonpending location with a traversal: its end, and the only
    frontier. *)
Example extd_front_traversal :
  front_of DD St_node Θ_n ∅ ls0 (cTree 0 0) = cTree 3 1 ∧
  Front DD Θ_n St_node M_n ∅ ls0 (cTree 3 1) ∧
  ∀ c, Front DD Θ_n St_node M_n ∅ ls0 c → c = cTree 3 1.
Proof.
  assert (E : front_of DD St_node Θ_n ∅ ls0 (cTree 0 0) = cTree 3 1).
  { rewrite (front_of_resolved _ _ _ _ Tree); [reflexivity|set_solver|tyat]. }
  assert (F : Front DD Θ_n St_node M_n ∅ ls0 (cTree 3 1)).
  { rewrite <-E. apply Front_front_of; [right; apply St_node_WO|apply ls0_res]. }
  split_and!; [done..|]. intros c Hc.
  exact (Front_functional _ _ _ _ _ _ DD_wf M_n_unique Hc F).
Qed.

(** A nonpending location whose root cell is unwritten: the resolving
    cursor, on the proof that no traversal exists. *)
Example extd_front_unwritten :
  front_of DD St_node Θ_n ∅ ls0 (cTree 3 1) = cTree 3 1 ∧ Front DD Θ_n St_node M_f ∅ ls0 (cTree 3 1).
Proof.
  assert (E : front_of DD St_node Θ_n ∅ ls0 (cTree 3 1) = cTree 3 1).
  { rewrite (front_of_resolved _ _ _ _ Tree); [reflexivity|set_solver|tyat]. }
  split; [done|].
  assert (Hr : MRes DD Θ_n M_f ls0 (cTree 3 1))
    by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  pose proof (Front_front_of St_node M_f ∅ ls0 (cTree 3 1) (or_intror St_node_WO) Hr) as F.
  by rewrite E in F.
Qed.

(** A nonpending location whose root is written and whose second subtree
    is not: the resolving cursor again. *)
Example extd_front_missing_cell :
  front_of DD St_missing Θ_n ∅ ls0 (cTree 0 0) = cTree 0 0 ∧ Front DD Θ_n St_missing M_n ∅ ls0 (cTree 0 0).
Proof.
  assert (E : front_of DD St_missing Θ_n ∅ ls0 (cTree 0 0) = cTree 0 0).
  { rewrite (front_of_resolved _ _ _ _ Tree); [reflexivity|set_solver|tyat]. }
  split; [done|]. assert (Hwo : WriteOnce St_missing) by by_decide.
  pose proof (Front_front_of St_missing M_n ∅ ls0 (cTree 0 0) (or_intror Hwo) ls0_res) as F.
  by rewrite E in F.
Qed.

(** A resolved location that is no allocation entry: [Ls0] at the payload
    position [ρ0.(Node,1)], which [M_n] binds at the root only. No
    allocation environment is mentioned; the frontier is the end of the
    payload's own traversal, uniquely. *)
Definition ls0_deep : Loc := MkLoc Ls0 ρ1.

Example extd_front_deep :
  MRes DD Θ_n M_n ls0_deep (cP 0) ∧ M_n !! ls0_deep = None ∧
  Front DD Θ_n St_node M_n ∅ ls0_deep (cP 1) ∧
  ∃ c', Front DD Θ_n St_node M_n ∅ ls0_deep c' ∧ ∀ c'', Front DD Θ_n St_node M_n ∅ ls0_deep c'' → c'' = c'.
Proof.
  assert (Hr : MRes DD Θ_n M_n ls0_deep (cP 0)).
  { apply (MRes_below _ _ _ _ _ (cTree 0 0) Tree); [reflexivity|reflexivity|by apply paths_Tree; right|reflexivity]. }
  assert (E : front_of DD St_node Θ_n ∅ ls0_deep (cP 0) = cP 1).
  { rewrite (front_of_resolved _ _ _ _ P); [reflexivity|set_solver|tyat]. }
  split_and!; [done|reflexivity| |].
  - rewrite <-E. apply Front_front_of; [right; apply St_node_WO|done].
  - exact (Front_exists_unique _ _ _ _ _ DD_wf M_n_unique St_node_WO Hr).
Qed.

Notation Lun := (MkAtom 190).

(** An unresolved location: [M_n] has no binding of the atom [Lun]. There
    is no frontier, and no cursor stands in for one. *)
Example extd_unresolved :
  ¬ MDef DD Θ_n M_n (MkLoc Lun ρ0) ∧ ¬ ∃ c, Front DD Θ_n St_node M_n ∅ (MkLoc Lun ρ0) c.
Proof.
  assert (Hn : ¬ MDef DD Θ_n M_n (MkLoc Lun ρ0)).
  { intros (c & π0 & π1 & τR & τ0 & c0 & HM & _). simpl in HM. unfold M_n in HM.
    apply lookup_singleton_Some in HM as [[=] _]. }
  split; [done|]. by apply Front_unresolved.
Qed.

(** A store that is not write-once: a pending location has its frontier,
    a nonpending one has none. This is not a failed traversal. *)
Example extd_dup :
  traversals DD St_dup ρ0 (cTree 0 0) Tree = [] ∧
  Front DD Θ_n St_dup M_n {[ls0]} ls0 (cTree 0 0) ∧ ¬ ∃ c, Front DD Θ_n St_dup M_n ∅ ls0 c.
Proof.
  split_and!; [reflexivity|apply Front_pending; [set_solver|apply ls0_res]|].
  intros [_ [H|H]]%Front_defined_iff; [set_solver|]. by destruct ex_dup_rejected as [Hn _].
Qed.

(** ** Existence without uniqueness

    Outside [⊢data] one tag can have two constructor entries. The
    enumeration returns a traversal for each end cursor, and a nonpending
    location then has a frontier for each end: existence does not need [⊢data];
    uniqueness does. *)
Definition DD_two : Decls := [MkDataDecl Nat [(Succ, []); (Succ, [Nat])]].
Definition St_two : Store := [(MkAddr ρ0 0, Succ); (MkAddr ρ0 1, Succ)].
Definition Θ_two : Theta := {[MkRegion 0 := Nat]}.
Definition M_two : MEnv := {[ls0 := CMk 0 ∅]}.

Example extd_two :
  (λ t, vj_out (vconcl t)) <$> traversals DD_two St_two ρ0 (CMk 0 ∅) Nat = [CMk 1 ∅; CMk 2 ∅] ∧
  Front DD_two Θ_two St_two M_two ∅ ls0 (CMk 1 ∅) ∧ Front DD_two Θ_two St_two M_two ∅ ls0 (CMk 2 ∅) ∧
  ¬ WfDecl DD_two.
Proof.
  assert (Hr : MRes DD_two Θ_two M_two ls0 (CMk 0 ∅)).
  { apply (MRes_at _ _ _ _ _ Nat Nat); [reflexivity|reflexivity|constructor]. }
  assert (HT : TyAt DD_two Θ_two (loc_pos ls0) Nat) by (exists Nat; split; [reflexivity|constructor]).
  assert (Hv : ∀ t, t ∈ traversals DD_two St_two ρ0 (CMk 0 ∅) Nat →
               Front DD_two Θ_two St_two M_two ∅ ls0 (vj_out (vconcl t))).
  { intros t Ht. eapply Front_traversal; [set_solver|done|done|by apply traversals_VWF]. }
  split_and!; [reflexivity| | |].
  - apply (Hv (VNode (mk_inst ρ0 (CMk 0 ∅) Nat Succ [] [] [] []) [])). left.
  - eapply (Hv (VNode (mk_inst ρ0 (CMk 0 ∅) Nat Succ [Nat] [] [] [CMk 2 ∅])
                  [VNode (mk_inst ρ0 (CMk 1 ∅) Nat Succ [] [] [] []) []])). right. left.
  - intros [[_ Hnd] _ _ _ _]. cbn in Hnd. apply NoDup_cons in Hnd as [Hn _]. set_solver.
Qed.
