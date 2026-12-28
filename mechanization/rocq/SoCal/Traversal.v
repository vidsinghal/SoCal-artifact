(** * Value traversal (VWF-Data) and its derivations

    rule:vwfdata, the judgment [S ⊢^ρ_val c : τ ⇝ c'] with its conventions
    (sec-vwf-derived-views-intro), def:derivation for traversals, and
    def:readset.

    Representation of derivations. A traversal is a finite tree of rule
    instances (def:derivation). It is represented by explicit, proof-free
    data:
    - [vinst]: one VWF-Data rule instance, with every piece of data the rule
      names: the position [ρ], the root index [i] and entries [CF] of the
      input cursor [⟨i⟩ CF], the datatype [τ], the constructor [K] read, the
      declared field vector [τ⃗'], [n], [m], [p], and the three cursor
      sequences [d_0..d_m], [g_1..g_m], [f_0..f_p];
    - [vtree]: a node, one rule instance, with its children, the [m]
      factored premise derivations followed by the [p] self-recursive ones,
      in the rule's order. There are no other nodes.
    A [vtree] carries no proof: [Valid DD S t] says that every node's
    instance satisfies the rule's premises at the store [S], and that its
    children conclude exactly those premises, in order. Two derivations are
    the same derivation iff they are equal [vtree]s: the same rule instance
    at every node, the same children in the same order. The store is the
    judgment's ambient parameter, not node data: a [vtree] is read at a store
    by [Valid], and the same [vtree] can be valid at two stores
    ([lem_vwf_fun_extend]).

    The rule as the document writes it, with its premises over index ranges,
    is the inductive [VWF]; [SoCal.Results.Traversal] proves that
    [VWF DD S ρ c τ c'] holds iff some valid tree concludes it. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store.

(** [ρ.κ], the position one key below [ρ]. *)
Definition pos_child (ρ : Pos) (κ : Key) : Pos := pos_extend ρ [κ].

(** [m = |{j | τ'_j ≠ τ}|], the number of factored fields of a field vector
    of [τ]. *)
Definition num_factored (τs : list Ty) (τ : Ty) : nat := length (filter (λ τ', τ' ≠ τ) τs).

(** The judgment [S ⊢^ρ_val c : τ ⇝ c'], without its ambient store: the
    position, the input cursor, the datatype, the end cursor. *)
Record vjudg := VJ { vj_pos : Pos; vj_in : cursor; vj_ty : Ty; vj_out : cursor }.

(** One VWF-Data rule instance: every datum rule:vwfdata names. Sequences
    are lists in index order: [vi_d] is [d_0..d_m], [vi_g] is [g_1..g_m]
    (so [g_j] is at list index [j - 1]), [vi_f] is [f_0..f_p]. *)
Record vinst := VInst {
  vi_pos : Pos; vi_i : nat; vi_CF : gmap Key cursor; vi_ty : Ty;
  vi_con : Con; vi_fields : list Ty;
  vi_n : nat; vi_m : nat; vi_p : nat;
  vi_d : list cursor; vi_g : list cursor; vi_f : list cursor
}.

(** The instance's input cursor [⟨i⟩ CF] and end cursor [f_p]. *)
Definition vi_in (r : vinst) : cursor := CMk (vi_i r) (vi_CF r).
Definition vi_out (r : vinst) : cursor := default (CMk 0 ∅) (vi_f r !! vi_p r).

(** The judgment the instance concludes. *)
Definition vi_concl (r : vinst) : vjudg := VJ (vi_pos r) (vi_in r) (vi_ty r) (vi_out r).

(** The [j]-th factored premise, [j] counted from [0] for field [j + 1]:
    [S ⊢^{ρ.(K,j+1)}_val d_j↓(K,j+1) : τ'_{j+1} ⇝ g_{j+1}]. [None] where a
    datum is missing or the projection is undefined: no derivation concludes
    an undefined premise. *)
Definition fac_premise (r : vinst) (j : nat) : option vjudg :=
  dj ← vi_d r !! j; gj ← vi_g r !! j; τj ← vi_fields r !! j;
  cj ← cur_sub dj !! MkKey (vi_con r) (S j);
  Some (VJ (pos_child (vi_pos r) (MkKey (vi_con r) (S j))) cj τj gj).

(** The [k]-th self-recursive premise, [k] from [0]:
    [S ⊢^ρ_val f_k : τ ⇝ f_{k+1}]. *)
Definition self_premise (r : vinst) (k : nat) : option vjudg :=
  fk ← vi_f r !! k; fk1 ← vi_f r !! S k; Some (VJ (vi_pos r) fk (vi_ty r) fk1).

(** The rule's judgment premises in order: the [m] factored ones, then the
    [p] self-recursive ones. *)
Definition premises (r : vinst) : list (option vjudg) :=
  (fac_premise r <$> seq 0 (vi_m r)) ++ (self_premise r <$> seq 0 (vi_p r)).

(** Traversal derivations: a node is a rule instance and its ordered
    children. *)
Inductive vtree := VNode (r : vinst) (kids : list vtree).

Definition vt_inst (t : vtree) : vinst := match t with VNode r _ => r end.
Definition vt_kids (t : vtree) : list vtree := match t with VNode _ kids => kids end.
Definition vconcl (t : vtree) : vjudg := vi_concl (vt_inst t).

(** Induction over derivations, with a hypothesis for every child. *)
Section vtree_ind.
  Context (P : vtree → Prop) (Hnode : ∀ r kids, Forall P kids → P (VNode r kids)).
  Fixpoint vtree_ind' (t : vtree) : P t :=
    match t with
    | VNode r kids =>
        Hnode r kids
          ((fix go (l : list vtree) : Forall P l :=
              match l with [] => Forall_nil_2 _ | t' :: l' => Forall_cons_2 _ _ _ (vtree_ind' t') (go l') end) kids)
    end.
End vtree_ind.

(** The subderivations of [t] (def:derivation's nodes, each as the
    subderivation rooted at it), in preorder: [t] itself, then those of its
    children in order. *)
Fixpoint subtrees (t : vtree) : list vtree :=
  t :: match t with VNode _ kids => mjoin (List.map subtrees kids) end.

(** [reads(D)] (def:readset): the cell the root's tag read names,
    [ρ[i]], together with the union of the children's read sets. Nothing
    else is added: an entry of a cursor that a node only carries across
    contributes no address. It is a function of the tree alone. *)
Fixpoint reads (t : vtree) : gset Addr :=
  match t with
  | VNode r kids => {[ MkAddr (vi_pos r) (vi_i r) ]} ∪ ⋃ (List.map reads kids)
  end.

Section rule.
  Context (DD : Decls).

  (** The premises of VWF-Data that are not judgments, at the store [St],
      for one instance; with the convention that the judgment's cursors are
      members of [LayoutCursor(τ)] (both [c] and [c'],
      sec-vwf-derived-views-intro). *)
  Record InstOK (St : Store) (r : vinst) : Prop := {
    io_tag : TagAt St (vi_pos r) (vi_i r) (vi_con r);          (* S(ρ)(i) = K *)
    io_ctor : InCtors DD (vi_ty r) (vi_con r) (vi_fields r);   (* (K τ⃗') ∈ Ctors(τ) *)
    io_n : vi_n r = length (vi_fields r);                      (* n = |τ⃗'| *)
    io_m : vi_m r = num_factored (vi_fields r) (vi_ty r);      (* m = |{j | τ'_j ≠ τ}| *)
    io_p : vi_p r = vi_n r - vi_m r;                           (* p = n - m *)
    io_len_d : length (vi_d r) = S (vi_m r);
    io_len_g : length (vi_g r) = vi_m r;
    io_len_f : length (vi_f r) = S (vi_p r);
    io_d0 : vi_d r !! 0 = Some (vi_in r);                      (* d_0 = ⟨i⟩ CF *)
    io_dstep : ∀ j dj gj, vi_d r !! j = Some dj → vi_g r !! j = Some gj →
      vi_d r !! S j = Some (replace dj (MkKey (vi_con r) (S j)) gj);   (* d_j = d_{j-1}[(K,j) := g_j] *)
    io_f0 : ∀ dm, vi_d r !! vi_m r = Some dm → vi_f r !! 0 = Some (tag_next dm);  (* f_0 = tagNext(d_m) *)
    io_in_sort : IsCursor DD (vi_ty r) (vi_in r);              (* c ∈ LayoutCursor(τ) *)
    io_out_sort : IsCursor DD (vi_ty r) (vi_out r);            (* c' ∈ LayoutCursor(τ) *)
  }.

  (** A derivation is valid at [S]: every node's instance satisfies the
      rule at [S], and its children conclude its judgment premises exactly,
      in order (so there are [m + p] of them, and every projection a premise
      names is defined). *)
  Inductive Valid (St : Store) : vtree → Prop :=
    | Valid_node r kids :
        InstOK St r →
        ((λ t, Some (vconcl t)) <$> kids) = premises r →
        (∀ t, t ∈ kids → Valid St t) →
        Valid St (VNode r kids).

  (** VWF-Data as the document states it, as an inductive judgment. The
      functions [d], [g], [f] are the cursor sequences, [τf j] names [τ'_j]
      and [cj j] names [d_{j-1}↓(K,j)]; only their values in the index
      ranges matter. *)
  Inductive VWF (St : Store) : Pos → cursor → Ty → cursor → Prop :=
    | VWF_data ρ i CF τ K τs n m p (d g f : nat → cursor) (τf : nat → Ty) (cj : nat → cursor) :
        TagAt St ρ i K →
        InCtors DD τ K τs →
        n = length τs → m = num_factored τs τ → p = n - m →
        d 0 = CMk i CF →
        (∀ j, 1 ≤ j → j ≤ m → τs !! (j - 1) = Some (τf j)) →
        (∀ j, 1 ≤ j → j ≤ m → proj (d (j - 1)) [MkKey K j] = Some (cj j)) →
        (∀ j, 1 ≤ j → j ≤ m → VWF St (pos_child ρ (MkKey K j)) (cj j) (τf j) (g j)) →
        (∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)) →
        f 0 = tag_next (d m) →
        (∀ k, 1 ≤ k → k ≤ p → VWF St ρ (f (k - 1)) τ (f k)) →
        IsCursor DD τ (CMk i CF) →
        IsCursor DD τ (f p) →
        VWF St ρ (CMk i CF) τ (f p).
End rule.
