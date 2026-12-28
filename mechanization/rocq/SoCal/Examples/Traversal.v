(** * Traversal examples

    Kernel-checked traversal derivations over the declarations of
    [SoCal.Examples.Foundations] ([P], [Tree = Leaf | Node P Tree Tree],
    [Box = MkBox Tree P], [Nat = Zero | Succ Nat]), with their end cursors and
    read sets, and rejections. Each positive example is an actual derivation
    tree, checked by [Valid]. They are examples of the traversal judgment
    only: no typing, reduction or program safety is claimed, and nothing
    about termination in general. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Traversal Results.Cursor Results.Store
  Results.Traversal Examples.Foundations.

(** ** Derivation builders *)

Definition ρ0 : Pos := MkPos (MkRegion 0) [].

(** [Leaf] at [ρ], from the cursor [⟨i⟩ (Node, 1, ⟨j⟩)]: no field, so the
    end cursor is the tag advanced, and the [(Node, 1)] entry is carried
    across without a read. *)
Definition leaf (ρ : Pos) (i j : nat) : vtree :=
  VNode (VInst ρ i {[MkKey Node 1 := cP j]} Tree Leaf [] 0 0 0 [cTree i j] [] [cTree (S i) j]) [].

(** [MkP] at [ρ], from [⟨i⟩]. *)
Definition mkp (ρ : Pos) (i : nat) : vtree :=
  VNode (VInst ρ i ∅ P MkP [] 0 0 0 [cP i] [] [cP (S i)]) [].

(** [Node(MkP, Leaf, Leaf)] at [ρ], from [⟨i⟩ (Node, 1, ⟨j⟩)]: the payload at
    [ρ.(Node,1)] index [j], then the two leaves at [ρ], indices [i + 1] and
    [i + 2]. *)
Definition node (ρ : Pos) (i j : nat) : vtree :=
  VNode (VInst ρ i {[MkKey Node 1 := cP j]} Tree Node [P; Tree; Tree] 3 1 2
           [cTree i j; cTree i (S j)] [cP (S j)]
           [cTree (S i) (S j); cTree (S (S i)) (S j); cTree (S (S (S i))) (S j)])
    [mkp (pos_child ρ (MkKey Node 1)) j; leaf ρ (S i) (S j); leaf ρ (S (S i)) (S j)].

Definition zero_t (ρ : Pos) (i : nat) : vtree :=
  VNode (VInst ρ i ∅ Nat Zero [] 0 0 0 [CMk i ∅] [] [CMk (S i) ∅]) [].

(** [Succ] at [ρ] from [⟨i⟩], with its self-recursive child. *)
Definition succ_t (ρ : Pos) (i : nat) (kid : vtree) : vtree :=
  VNode (VInst ρ i ∅ Nat Succ [Nat] 1 0 1 [CMk i ∅] [] [CMk (S i) ∅; vj_out (vconcl kid)]) [kid].

(** [MkBox(Node(MkP, Leaf, Leaf), MkP)] at [ρ0] from [⟨0⟩ (MkBox,1, ⟨0⟩ (Node,1, ⟨0⟩)) (MkBox,2, ⟨0⟩)]:
    a factored field whose own value has a factored field. *)
Definition box_t : vtree :=
  VNode (VInst ρ0 0 {[MkKey MkBox 1 := cTree 0 0; MkKey MkBox 2 := cP 0]} Box MkBox [Tree; P] 2 2 0
           [cBox 0 0 0 0; cBox 0 3 1 0; cBox 0 3 1 1] [cTree 3 1; cP 1] [cBox 1 3 1 1])
    [node (pos_child ρ0 (MkKey MkBox 1)) 0 0; mkp (pos_child ρ0 (MkKey MkBox 2)) 0].

(** ** Validity of the builders *)

Lemma nat_IsCursor i : IsCursor DD Nat (CMk i ∅).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, Nat)).
  - intros κ. rewrite lookup_empty. split; [by intros []|by intros ?%Fac_Nat].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

(** The judgment-premise lists of these instances compute. *)
Ltac solve_instok :=
  split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
  first
    [ assumption
    | by_decide
    | reflexivity
    | (intros j0 dj gj Hd Hg; destruct j0 as [|[|[|j0]]]; cbn in Hd, Hg; simplify_eq; reflexivity)
    | (intros dm Hd; cbn in Hd; simplify_eq; reflexivity)
    | apply cP_IsCursor | apply cTree_IsCursor | apply cBox_IsCursor | apply nat_IsCursor
    | idtac ].

Lemma leaf_valid St ρ i j : TagAt St ρ i Leaf → Valid DD St (leaf ρ i j).
Proof.
  intros Ht. constructor; [solve_instok|reflexivity|by intros ? ?%not_elem_of_nil].
Qed.

Lemma mkp_valid St ρ i : TagAt St ρ i MkP → Valid DD St (mkp ρ i).
Proof.
  intros Ht. constructor; [solve_instok|reflexivity|by intros ? ?%not_elem_of_nil].
Qed.

Lemma node_valid St ρ i j :
  TagAt St ρ i Node → TagAt St (pos_child ρ (MkKey Node 1)) j MkP →
  TagAt St ρ (S i) Leaf → TagAt St ρ (S (S i)) Leaf → Valid DD St (node ρ i j).
Proof.
  intros Hn Hp Hl1 Hl2. constructor; [solve_instok|reflexivity|].
  intros t Ht. list_mem Ht; subst; [by apply mkp_valid|by apply leaf_valid|by apply leaf_valid].
Qed.

Lemma zero_valid St ρ i : TagAt St ρ i Zero → Valid DD St (zero_t ρ i).
Proof.
  intros Ht. constructor; [solve_instok|reflexivity|by intros ? ?%not_elem_of_nil].
Qed.

Lemma succ_valid St ρ i kid c' :
  TagAt St ρ i Succ → Valid DD St kid → vconcl kid = VJ ρ (CMk (S i) ∅) Nat (CMk c' ∅) →
  Valid DD St (succ_t ρ i kid).
Proof.
  intros Ht Hk Hc. constructor.
  - split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out].
    + done.
    + by_decide.
    + done.
    + done.
    + done.
    + done.
    + done.
    + done.
    + done.
    + intros j0 dj gj Hd Hg. destruct j0; cbn in Hg; discriminate.
    + intros dm Hd. cbn in Hd. by injection Hd as <-.
    + apply nat_IsCursor.
    + change (IsCursor DD Nat (vj_out (vconcl kid))). rewrite Hc. apply nat_IsCursor.
  - change ([Some (vconcl kid)] = premises (vt_inst (succ_t ρ i kid))). unfold succ_t. cbn [vt_inst].
    rewrite Hc. reflexivity.
  - intros t Hin. list_mem Hin. by subst.
Qed.

(** ** Example 1: a nullary constructor *)

Definition St_leaf : Store := [(MkAddr ρ0 0, Leaf)].

Lemma ex_leaf :
  Valid DD St_leaf (leaf ρ0 0 0) ∧
  vconcl (leaf ρ0 0 0) = VJ ρ0 (cTree 0 0) Tree (cTree 1 0) ∧
  reads (leaf ρ0 0 0) = {[MkAddr ρ0 0]}.
Proof.
  split_and!; [|reflexivity|set_solver].
  apply leaf_valid. split; [by_decide|by exists 0].
Qed.

(** The cursor's [(Node, 1)] entry, [⟨0⟩] for the payload array, is carried
    across unchanged and is not read: the payload array's cell
    [ρ0.(Node,1)[0]] is not in the read set. *)
Lemma ex_leaf_carried_entry_not_read :
  MkAddr (pos_child ρ0 (MkKey Node 1)) 0 ∉ reads (leaf ρ0 0 0) ∧
  cur_sub (vj_out (vconcl (leaf ρ0 0 0))) !! MkKey Node 1 = Some (cP 0).
Proof. split; [|reflexivity]. simpl. set_solver. Qed.

(** ** Example 2: a self-recursive value, [Succ (Succ Zero)] *)

Definition St_nat : Store := [(MkAddr ρ0 0, Succ); (MkAddr ρ0 1, Succ); (MkAddr ρ0 2, Zero)].
Definition nat_t : vtree := succ_t ρ0 0 (succ_t ρ0 1 (zero_t ρ0 2)).

Lemma ex_nat :
  Valid DD St_nat nat_t ∧
  vconcl nat_t = VJ ρ0 (CMk 0 ∅) Nat (CMk 3 ∅) ∧
  reads nat_t = {[MkAddr ρ0 0; MkAddr ρ0 1; MkAddr ρ0 2]}.
Proof.
  split_and!; [|reflexivity|unfold nat_t; simpl; set_solver].
  apply (succ_valid _ _ _ _ 3); [split; [by_decide|by exists 0]| |reflexivity].
  apply (succ_valid _ _ _ _ 3); [split; [by_decide|by exists 1]| |reflexivity].
  apply zero_valid. split; [by_decide|by exists 2].
Qed.

(** ** Example 3: factored and self-recursive fields, [Node(MkP, Leaf, Leaf)] *)

(** The store in the document's order of writes: the payload first, at its
    own factored position, then the two subtrees, and the [Node] tag last. *)
Definition ρ1 : Pos := pos_child ρ0 (MkKey Node 1).
Definition St_node : Store :=
  [(MkAddr ρ1 0, MkP); (MkAddr ρ0 1, Leaf); (MkAddr ρ0 2, Leaf); (MkAddr ρ0 0, Node)].

Lemma ex_node :
  Valid DD St_node (node ρ0 0 0) ∧
  vconcl (node ρ0 0 0) = VJ ρ0 (cTree 0 0) Tree (cTree 3 1) ∧
  reads (node ρ0 0 0) = {[MkAddr ρ0 0; MkAddr ρ1 0; MkAddr ρ0 1; MkAddr ρ0 2]}.
Proof.
  split_and!; [|reflexivity|simpl; set_solver].
  apply node_valid; (split; [by_decide|]); [by exists 3|by exists 0|by exists 1|by exists 2].
Qed.

(** The rule instance at the root, read off the tree: the constructor and
    its fields, [n = 3], [m = 1], [p = 2], the cursor sequences, and the
    children in order, at their positions. *)
Lemma ex_node_instance :
  let r := vt_inst (node ρ0 0 0) in
  vi_con r = Node ∧ vi_fields r = [P; Tree; Tree] ∧ (vi_n r, vi_m r, vi_p r) = (3, 1, 2) ∧
  vi_d r = [cTree 0 0; cTree 0 1] ∧ vi_g r = [cP 1] ∧ vi_f r = [cTree 1 1; cTree 2 1; cTree 3 1] ∧
  (vj_pos ∘ vconcl) <$> vt_kids (node ρ0 0 0) = [ρ1; ρ0; ρ0].
Proof. split_and!; reflexivity. Qed.

(** By lem:vwf-fun (1), this is the only derivation of its judgment. *)
Lemma ex_node_unique t :
  Valid DD St_node t → vconcl t = VJ ρ0 (cTree 0 0) Tree (cTree 3 1) → t = node ρ0 0 0.
Proof.
  intros Hv Hc. destruct ex_node as (Hv0 & Hc0 & _).
  destruct (lem_vwf_fun_functional St_node ρ0 (cTree 0 0) Tree (cTree 3 1) (cTree 3 1) t (node ρ0 0 0)
    DD_wf ltac:(by_decide) Hv Hc Hv0 Hc0). done.
Qed.

(** ** Example 4: a nested factored traversal *)

Definition ρB1 : Pos := pos_child ρ0 (MkKey MkBox 1).
Definition ρB2 : Pos := pos_child ρ0 (MkKey MkBox 2).
Definition St_box : Store :=
  [(MkAddr (pos_child ρB1 (MkKey Node 1)) 0, MkP); (MkAddr ρB1 1, Leaf); (MkAddr ρB1 2, Leaf);
   (MkAddr ρB1 0, Node); (MkAddr ρB2 0, MkP); (MkAddr ρ0 0, MkBox)].

Lemma ex_box :
  Valid DD St_box box_t ∧
  vconcl box_t = VJ ρ0 (cBox 0 0 0 0) Box (cBox 1 3 1 1) ∧
  reads box_t = {[MkAddr ρ0 0; MkAddr ρB1 0; MkAddr (pos_child ρB1 (MkKey Node 1)) 0;
                  MkAddr ρB1 1; MkAddr ρB1 2; MkAddr ρB2 0]}.
Proof.
  split_and!; [|reflexivity|simpl; set_solver].
  constructor; [solve_instok; split; [by_decide|by exists 5]|reflexivity|].
  intros t Ht. list_mem Ht; subst.
  - apply node_valid; (split; [by_decide|]); [by exists 3|by exists 0|by exists 1|by exists 2].
  - apply mkp_valid. split; [by_decide|by exists 4].
Qed.

(** ** Example 5: extension by an event at a fresh address *)

Definition St_node' : Store := snoc St_node (MkAddr ρ0 7) Zero.

(** The same tree, with the same end cursor and read set, is a derivation at
    the extended store. *)
Lemma ex_extend :
  Valid DD St_node' (node ρ0 0 0) ∧
  vconcl (node ρ0 0 0) = VJ ρ0 (cTree 0 0) Tree (cTree 3 1) ∧
  reads (node ρ0 0 0) = {[MkAddr ρ0 0; MkAddr ρ1 0; MkAddr ρ0 1; MkAddr ρ0 2]}.
Proof.
  destruct ex_node as (Hv & Hc & Hr).
  destruct (lem_vwf_fun_extend St_node St_node' ρ0 (cTree 0 0) Tree (cTree 3 1) (node ρ0 0 0) DD_wf
    ltac:(apply Extends_snoc; by_decide) ltac:(by_decide) Hv Hc) as [Hv' _].
  done.
Qed.

(** ** Rejections *)

(** Duplicate writes: two events at one address, here even with the same
    tag. The store is not a write log at any [W], the lookup notation is
    undefined there, and no traversal reads it. The finite-map view would
    hide the duplicate: it is the view of the one-event store. *)
Definition St_dup : Store := [(MkAddr ρ0 0, Leaf); (MkAddr ρ0 0, Leaf)].

Lemma ex_dup_rejected :
  ¬ WriteOnce St_dup ∧ (∀ W, ¬ WLog W St_dup) ∧ (∀ K, ¬ TagAt St_dup ρ0 0 K) ∧
  (∀ t, ¬ Valid DD St_dup t) ∧
  Lookup St_dup ρ0 0 Leaf ∧ store_map St_dup = store_map St_leaf.
Proof.
  assert (Hwo : ¬ WriteOnce St_dup).
  { unfold WriteOnce. simpl. rewrite NoDup_cons. intros [Hn _]. apply Hn. left. }
  split_and!.
  - done.
  - intros W [_ ?]. done.
  - intros K [? _]. done.
  - intros t Hv. destruct Hv as [r kids Hok _ _]. by destruct (io_tag _ _ _ Hok).
  - by exists 0.
  - reflexivity.
Qed.

(** A missing read: [St_node] without the second [Leaf] tag has no traversal
    from [⟨0⟩ (Node,1, ⟨0⟩)] at [Tree]. Any such derivation would be valid,
    unchanged, at [St_node] reordered with the missing event appended
    (lem:vwf-fun (2)); there it would be the unique derivation
    [node ρ0 0 0] (lem:vwf-fun (1)), whose read set holds [ρ0[2]], an
    address the smaller store does not hold. *)
Definition St_missing : Store := [(MkAddr ρ1 0, MkP); (MkAddr ρ0 1, Leaf); (MkAddr ρ0 0, Node)].
Definition St_full : Store := snoc St_missing (MkAddr ρ0 2) Leaf.

Lemma ex_missing_read_rejected t :
  Valid DD St_missing t → vj_pos (vconcl t) = ρ0 → vj_in (vconcl t) = cTree 0 0 → vj_ty (vconcl t) = Tree →
  False.
Proof.
  intros Hv Hp Hi Hty.
  assert (Hext : Extends St_missing St_full) by (apply Extends_snoc; by_decide).
  assert (Hwo : WriteOnce St_full) by by_decide.
  pose proof (Valid_extend _ _ _ Hext Hwo Hv) as Hv'.
  assert (Hvn : Valid DD St_full (node ρ0 0 0)).
  { apply node_valid; (split; [by_decide|]); [by exists 2|by exists 0|by exists 1|by exists 3]. }
  assert (t = node ρ0 0 0) as ->.
  { apply (vtree_unique (DD := DD) St_full); [apply DD_wf|done|done|done|done|done|done]. }
  assert (Hr : MkAddr ρ0 2 ∈ reads (node ρ0 0 0)) by (simpl; set_solver).
  pose proof (reads_in_addrs _ _ _ Hv Hr) as Ha. revert Ha. by_decide.
Qed.

(** An incorrectly formed cursor: [⟨0⟩] with no entry is not a cursor of
    [Tree] (it lacks the [(Node, 1)] entry), so no traversal starts from it,
    even at a store where a [Leaf] would need no field read. *)
Lemma ex_bad_cursor_rejected t c' :
  Valid DD St_leaf t → vconcl t ≠ VJ ρ0 (CMk 0 ∅) Tree c'.
Proof.
  intros Hv Hc. destruct (Valid_sorts _ _ Hv) as [Hin _]. rewrite Hc in Hin.
  by apply (not_IsCursor_missing 0).
Qed.

(** Incorrect threading: the second [Leaf] restarted at [f_0] instead of
    [f_1]. The children no longer conclude the rule's premises. *)
Definition bad_thread : vtree :=
  VNode (vt_inst (node ρ0 0 0)) [mkp ρ1 0; leaf ρ0 1 1; leaf ρ0 1 1].

Lemma ex_bad_thread_rejected : ¬ Valid DD St_node bad_thread.
Proof. intros Hv. apply Valid_inv in Hv as (_ & Hk & _). discriminate Hk. Qed.

(** Incorrect field traversal: the payload traversed at the parent position
    [ρ0] instead of its own [ρ0.(Node,1)]. *)
Definition bad_field_pos : vtree :=
  VNode (vt_inst (node ρ0 0 0)) [mkp ρ0 0; leaf ρ0 1 1; leaf ρ0 2 1].

Lemma ex_bad_field_pos_rejected : ¬ Valid DD St_node bad_field_pos.
Proof. intros Hv. apply Valid_inv in Hv as (_ & Hk & _). discriminate Hk. Qed.

(** A missing child: the second self-recursive traversal left out. *)
Definition bad_count : vtree := VNode (vt_inst (node ρ0 0 0)) [mkp ρ1 0; leaf ρ0 1 1].

Lemma ex_bad_count_rejected : ¬ Valid DD St_node bad_count.
Proof. intros Hv. apply Valid_inv in Hv as (_ & Hk & _). discriminate Hk. Qed.

(** Incorrect replacement: [d_1] left equal to [d_0], the payload's end cursor
    not written back. The rule's equation [d_1 = d_0[(Node,1) := g_1]]
    fails. *)
Definition bad_replace : vtree :=
  VNode (VInst ρ0 0 {[MkKey Node 1 := cP 0]} Tree Node [P; Tree; Tree] 3 1 2
           [cTree 0 0; cTree 0 0] [cP 1] [cTree 1 0; cTree 2 0; cTree 3 0])
    [mkp ρ1 0; leaf ρ0 1 0; leaf ρ0 2 0].

Lemma ex_bad_replace_rejected : ¬ Valid DD St_node bad_replace.
Proof.
  intros Hv. apply Valid_inv in Hv as (Hok & _ & _).
  pose proof (io_dstep _ _ _ Hok 0 (cTree 0 0) (cP 1) eq_refl eq_refl) as H. discriminate H.
Qed.
