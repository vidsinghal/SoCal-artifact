(** * lem:read-address, lem:deep-extent, lem:max-stamp: examples

    Checked instances of [Results.ReadAddress], [Results.DeepExtent] and
    [Results.MaxStamp] on actual valid traversal trees and actual stores
    and location maps, every hypothesis proved.

    - **Traversal reads** (on [Examples.Traversal]'s trees):
      - [ex_read_factored], [ex_read_address_factored]: in
        [Node(MkP, Leaf, Leaf)] at [St_node], the payload cell
        [ρ0.(Node,1)[0]] is read at [(Node,1)] through the factored premise
        (address [[0]]); lem:read-address at [π_a = ε], [K = Node], [j = 1]
        returns the root use, its field-1 child reading the cell at [ε],
        and the cell is not the root's own cell.
      - [ex_read_self]: the root cell [ρ0[0]] and the two leaves' cells
        [ρ0[1]], [ρ0[2]], read at the same path [ε] from the successive
        self-recursive premises (addresses [[1]], [[2]]).
      - [ex_deep_node]: [deep_core] at [ε] ([[0,3)], reads exactly
        [ρ0[0..2]]) and at [(Node,1)] ([[0,1)], the payload only).
      - [ex_deep_leaf_empty]: a self-recursive leaf carries the [(Node,1)]
        entry unchanged ([⟨1⟩] to [⟨1⟩]); its interval there is empty and it
        reads nothing at [(Node,1)].
      - [ex_deep_extent_node]: lem:deep-extent's items at [(Node,1)].
      - [ex_read_address_nested]: in [box_t] the depth-two payload, read at
        [(MkBox,1).(Node,1)]; lem:read-address at [π_a = (MkBox,1)] finds the
        nested [Node] at [ρB1] (a nested node's root [ρB1[0]], distinct from
        the box's root [ρ0[0]]).
    - **Finite checks (helper-only lemmas)**: [cut_ok], [node_ok],
      [cover_ok], [disjoint_ok] with soundness ([clauses_of_checks],
      [disjoint_of_checks]), [alloc_region], [wlog_root]. Each derives the
      store clause from a computed check; none is itself an example.
    - **lem:max-stamp**, at a [Box] region, the member [lx = L_x^{ρ0}]
      consumable ([U]) with [MkBox(Leaf, MkP)], its boundary read as
      [EndOf(lx)] ([MemBoundary]'s [U] case), every clause the core reads
      proved (⊢data, write log, [MWF], claims-walk, claims-cover,
      node-order, cursor-cut) and the selected cell pinned down:
      - [ex_max_stamp_A] (items a, b, d; through the source wrapper
        [lem_max_stamp], with claims-disjoint and [MDef]): [π₀ = ε];
        violating cells at three paths [(MkBox,1)], [(MkBox,1).(Node,1)],
        [(MkBox,2)]; the greatest stamp (7) is [ρB1[1]], the root of the
        consumable [Node] [lw], index 1, while [ρB1[3]] at the same
        position has the greater index 3 and the smaller stamp 6.
      - [ex_max_stamp_B] (item c): [π₀ = (MkBox,1)], nonempty; the
        selected cell [qN[0]] at [(MkBox,1).(Node,1)] is the root of the
        consumable [ln]; a later-written cell at [(MkBox,2)], violating
        relative to [c] there, is not below [π₀] and is no candidate.
      - [ex_max_stamp_C] (items a across positions, b, d, e): [π₀ = ε];
        [qN] is never written, so the eligible path
        [(MkBox,1).(Node,1)] (where [c] is defined, [0]) contributes no
        candidate; the greatest stamp is [ρB2[1]] (index 1, the root of
        [lp]) and the greatest violating index 3 is at [ρB1].
      Within one position, cursor-cut at each consumable member forces
      members' root indices to be written in increasing order, so a
      greatest stamp below the greatest index at one position needs a
      self-recursive value (state A's [Node], whose root tag is written
      after its leaves); no helper-only test of [max_violating] is needed.

    lem:parta-shapes is not exercised. lem:parta refutes a failing
    written-index bound only under its stronger hypotheses (lem:claim-below's,
    on a derivation and its T-App node); that does not make
    lem:parta-shapes' own hypotheses (lem:call-safety's at a state, and a
    failing bound) inconsistent, and no instance of them is constructed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Decide Store Results.Store Syntax Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Alloc Results.Alloc Typing StoreWF
  Results.StoreWF LocAction Results.LocAction Results.ReadAddress Results.DeepExtent Results.MaxStamp
  Examples.Foundations Examples.Traversal Examples.TypingLib.

(** [Examples.TypingLib]'s [leaf] (a typing leaf) shadows the traversal builder. *)
Notation vleaf := Examples.Traversal.leaf.

Lemma Tree_N1 : PathOf DD Tree [MkKey Node 1].
Proof. apply paths_Tree. by right. Qed.

(** ** 1. Reads at paths, on actual traversal trees *)

(** [node ρ0 0 0] at [St_node]: [Node(MkP, Leaf, Leaf)], the payload at
    [ρ1 = ρ0.(Node,1)] index 0, the leaves at [ρ0[1]], [ρ0[2]]. *)

(** A factored descent: the payload's cell [ρ1[0]] is read at [(Node,1)],
    the use being the factored premise (child 0) at address [[0]]. *)
Example ex_read_factored :
  ReadAt (node ρ0 0 0) (MkAddr ρ1 0) [MkKey Node 1] ∧
  UseAt (node ρ0 0 0) [0] [MkKey Node 1] ∧ occ (node ρ0 0 0) [0] = Some (mkp ρ1 0).
Proof.
  assert (HU : UseAt (node ρ0 0 0) [0] [MkKey Node 1]).
  { change [MkKey Node 1] with [MkKey (vi_con (vt_inst (node ρ0 0 0))) (S 0)].
    eapply UA_fac; [simpl; lia|reflexivity|constructor]. }
  split_and!; [|done|reflexivity]. exists [0], (mkp ρ1 0). split_and!; [done|reflexivity|reflexivity].
Qed.

(** lem:read-address at that read, [π_a = ε], [K = Node], [j = 1],
    [π_b = ε]: the use at [ε] reading [Node] is the root, its factored
    child for field 1 reads the cell at [ε] (its own root cell), and the
    read is not the root's own read. *)
Example ex_read_address_factored :
  ∃ aN tN, UseAt (node ρ0 0 0) aN [] ∧ occ (node ρ0 0 0) aN = Some tN ∧ vi_con (vt_inst tN) = Node ∧
    (∃ tj, vt_kids tN !! 0 = Some tj ∧ ReadAt tj (MkAddr ρ1 0) []) ∧
    MkAddr ρ1 0 ∈ reads tN ∧ MkAddr ρ1 0 ≠ root_cell tN.
Proof.
  destruct ex_read_factored as (Hr & _ & _).
  destruct (lem_read_address (node ρ0 0 0) (MkAddr ρ1 0) [] Node 1 [] Hr)
    as (aN & tN & HU & Ho & HK & _ & _ & (tj & Htj & Hrj) & Hin & _).
  exists aN, tN. split_and!; [done|done|done|by exists tj|done|].
  (* the use at [ε] is the root: [UseAt] at [ε] from the root is the root or a self-recursive child *)
  pose proof (UseAt_pos St_node (node ρ0 0 0) aN [] tN (proj1 ex_node) HU Ho) as Hp.
  rewrite pos_extend_nil in Hp. unfold root_cell. change (vi_pos (vt_inst tN)) with (vj_pos (vconcl tN)). rewrite Hp. simpl. unfold ρ1, pos_child, pos_extend. simpl.
  intros [=].
Qed.

(** Successive self-recursive children: the leaves' cells [ρ0[1]] and
    [ρ0[2]] are read at [ε], from the self-recursive premises at addresses
    [[1]] and [[2]], together with the root's own cell [ρ0[0]]. *)
Example ex_read_self :
  ReadAt (node ρ0 0 0) (MkAddr ρ0 0) [] ∧ root_cell (node ρ0 0 0) = MkAddr ρ0 0 ∧
  UseAt (node ρ0 0 0) [1] [] ∧ occ (node ρ0 0 0) [1] = Some (vleaf ρ0 1 1) ∧
  ReadAt (node ρ0 0 0) (MkAddr ρ0 1) [] ∧
  UseAt (node ρ0 0 0) [2] [] ∧ occ (node ρ0 0 0) [2] = Some (vleaf ρ0 2 1) ∧
  ReadAt (node ρ0 0 0) (MkAddr ρ0 2) [].
Proof.
  assert (H1 : UseAt (node ρ0 0 0) [1] []) by (eapply UA_self; [simpl; lia|reflexivity|constructor]).
  assert (H2 : UseAt (node ρ0 0 0) [2] []) by (eapply UA_self; [simpl; lia|reflexivity|constructor]).
  split_and!; [apply root_read|reflexivity|done|reflexivity| |done|reflexivity|].
  - exists [1], (vleaf ρ0 1 1). split_and!; [done|reflexivity|reflexivity].
  - exists [2], (vleaf ρ0 2 1). split_and!; [done|reflexivity|reflexivity].
Qed.

(** deep_core at the root path [ε]: the interval [[0, 3)], every index of
    which is read there; at [(Node,1)]: [[0, 1)], the payload. *)
Example ex_deep_node :
  DeepS (node ρ0 0 0) [] ∧ DeepS (node ρ0 0 0) [MkKey Node 1] ∧
  (∀ x, ReadAt (node ρ0 0 0) x [] → x = MkAddr ρ0 0 ∨ x = MkAddr ρ0 1 ∨ x = MkAddr ρ0 2) ∧
  (∀ x, ReadAt (node ρ0 0 0) x [MkKey Node 1] → x = MkAddr ρ1 0).
Proof.
  destruct ex_node as (Hv & Hc & _).
  pose proof (deep_core St_node (node ρ0 0 0) Hv [] (PathOf_nil _ _)) as D0.
  pose proof (deep_core St_node (node ρ0 0 0) Hv [MkKey Node 1] Tree_N1) as D1.
  split_and!; [done|done| |].
  - destruct D0 as (i & e & Hi & He & _ & Hin & _). rewrite Hc in Hi, He, Hin. simpl in *.
    injection Hi as <-. injection He as <-. intros [p n] Hx. destruct (Hin _ Hx) as (Hp & H1 & H2).
    simpl in Hp, H1, H2. rewrite pos_extend_nil in Hp. subst p.
    destruct n as [|[|[|n]]]; [by left|by right; left|by right; right|lia].
  - destruct D1 as (i & e & Hi & He & _ & Hin & _). rewrite Hc in Hi, He, Hin. cbn [vj_in vj_out vj_pos] in *.
    change (root_at (cTree 0 0) [MkKey Node 1]) with (Some 0) in Hi.
    change (root_at (cTree 3 1) [MkKey Node 1]) with (Some 1) in He.
    injection Hi as <-. injection He as <-. intros [p n] Hx. destruct (Hin _ Hx) as (Hp & H1 & H2).
    simpl in Hp, H1, H2. subst p. assert (n = 0) as -> by lia. reflexivity.
Qed.

(** The projection unchanged and the interval empty: each self-recursive
    leaf carries the [(Node,1)] entry [⟨1⟩] across ([⟨1⟩ (Node,1, ⟨1⟩)] to
    [⟨2⟩ (Node,1, ⟨1⟩)]); at [(Node,1)] its interval is [[1, 1)] and it
    reads nothing there. *)
Example ex_deep_leaf_empty :
  Valid DD St_node (vleaf ρ0 1 1) ∧
  root_at (vj_in (vconcl (vleaf ρ0 1 1))) [MkKey Node 1] = Some 1 ∧
  root_at (vj_out (vconcl (vleaf ρ0 1 1))) [MkKey Node 1] = Some 1 ∧
  (∀ x, ¬ ReadAt (vleaf ρ0 1 1) x [MkKey Node 1]) ∧
  (∀ x, ReadAt (node ρ0 0 0) x [MkKey Node 1] → ¬ ReadAt (vleaf ρ0 1 1) x [MkKey Node 1]).
Proof.
  assert (Hv : Valid DD St_node (vleaf ρ0 1 1)) by (apply leaf_valid; split; [by_decide|by exists 1]).
  assert (Hno : ∀ x, ¬ ReadAt (vleaf ρ0 1 1) x [MkKey Node 1]).
  { intros x Hx. destruct (deep_core St_node (vleaf ρ0 1 1) Hv [MkKey Node 1] Tree_N1)
      as (i & e & Hi & He & _ & Hin & _).
    change (root_at (vj_in (vconcl (vleaf ρ0 1 1))) [MkKey Node 1]) with (Some 1) in Hi.
    change (root_at (vj_out (vconcl (vleaf ρ0 1 1))) [MkKey Node 1]) with (Some 1) in He.
    injection Hi as <-. injection He as <-. destruct (Hin x Hx) as (_ & ? & ?). lia. }
  split_and!; [done|reflexivity|reflexivity|done|intros x _; apply Hno].
Qed.

(** lem:deep-extent at [(Node,1)]: both projections defined, the interval
    [[0, 1)] written, its first index read (at [π ≠ ε]). *)
Example ex_deep_extent_node :
  ∃ i e, root_at (cTree 0 0) [MkKey Node 1] = Some i ∧ root_at (cTree 3 1) [MkKey Node 1] = Some e ∧
    i = 0 ∧ e = 1 ∧ 0 ∈ written_at St_node ρ1 ∧ ReadAt (node ρ0 0 0) (MkAddr ρ1 0) [MkKey Node 1].
Proof.
  destruct ex_node as (Hv & Hc & _).
  destruct (lem_deep_extent St_node (node ρ0 0 0) ρ0 (cTree 0 0) Tree (cTree 3 1) [MkKey Node 1]
    ltac:(by_decide) Hv Hc Tree_N1) as (i & e & Hi & He & _ & Hw & _ & Hfirst).
  change (root_at (cTree 0 0) [MkKey Node 1]) with (Some 0) in Hi.
  change (root_at (cTree 3 1) [MkKey Node 1]) with (Some 1) in He.
  injection Hi as <-. injection He as <-.
  exists 0, 1. split_and!; [done|done|done|done| |].
  - change ρ1 with (pos_extend ρ0 [MkKey Node 1]). apply Hw; lia.
  - change ρ1 with (pos_extend ρ0 [MkKey Node 1]). apply Hfirst; [done|lia].
Qed.

(** A nested node: in [box_t] at [St_box], the payload [ρB1.(Node,1)[0]] is
    read at [(MkBox,1).(Node,1)]; lem:read-address at
    [π_a = (MkBox,1)], [K = Node], [j = 1] finds the nested [Node] at
    [ρB1] (address [[0]], itself a factored premise), whose root
    [ρB1[0]] is distinct from both the box's root [ρ0[0]] and the read. *)
Example ex_read_address_nested :
  ReadAt box_t (MkAddr (pos_child ρB1 (MkKey Node 1)) 0) [MkKey MkBox 1; MkKey Node 1] ∧
  ∃ aN tN, UseAt box_t aN [MkKey MkBox 1] ∧ occ box_t aN = Some tN ∧ vi_con (vt_inst tN) = Node ∧
    vi_pos (vt_inst tN) = ρB1 ∧ root_cell tN = MkAddr ρB1 0 ∧ root_cell box_t = MkAddr ρ0 0 ∧
    MkAddr (pos_child ρB1 (MkKey Node 1)) 0 ∈ reads tN.
Proof.
  assert (Hr : ReadAt box_t (MkAddr (pos_child ρB1 (MkKey Node 1)) 0) [MkKey MkBox 1; MkKey Node 1]).
  { exists [0; 0], (mkp (pos_child ρB1 (MkKey Node 1)) 0). split_and!; [|reflexivity|reflexivity].
    change [MkKey MkBox 1; MkKey Node 1] with (MkKey (vi_con (vt_inst box_t)) (S 0) :: [MkKey Node 1]).
    eapply UA_fac; [simpl; lia|reflexivity|].
    change [MkKey Node 1] with [MkKey (vi_con (vt_inst (node ρB1 0 0))) (S 0)].
    eapply UA_fac; [simpl; lia|reflexivity|constructor]. }
  split; [done|].
  destruct (lem_read_address box_t _ [MkKey MkBox 1] Node 1 [] Hr) as (aN & tN & HU & Ho & HK & _ & _ & _ & Hin & _).
  pose proof (UseAt_pos St_box box_t aN [MkKey MkBox 1] tN (proj1 ex_box) HU Ho) as Hp.
  simpl in Hp.
  (* the occurrence at [ρB1] reading [Node]: by lem:vwf-decomp it is the only node there *)
  assert (Hv' : Valid DD St_box tN) by exact (occ_valid _ _ _ _ (proj1 ex_box) Ho).
  destruct tN as [rN kN]. simpl in HK, Hp |- *.
  exists aN, (VNode rN kN). split_and!; [done|done|done|exact Hp| |reflexivity|done].
  (* the root index: the tag read [S(ρB1)(i) = Node] is at [i = 0] in [St_box] *)
  unfold root_cell. simpl. rewrite Hp. f_equal.
  apply Valid_inv in Hv' as (Hok & _ & _). destruct (io_tag _ _ _ Hok) as (_ & n & Hn).
  rewrite Hp, HK in Hn. destruct n as [|[|[|[|[|[|n]]]]]]; simpl in Hn; try discriminate Hn;
    unfold ρB1, pos_child, pos_extend in Hn; simpl in Hn; congruence.
Qed.

(** ** 2. Finite checks for the store clauses (helper-only lemmas)

    Boolean checks, evaluated by conversion, for the store clauses at a
    finite list of consumable members, each given with its resolution, type,
    end cursor and traversal tree; their soundness is proved here, so each
    clause below is a proof, not an evaluation of the clause itself. *)

Record mem := Mem { m_loc : Loc; m_c : cursor; m_ty : Ty; m_end : cursor; m_tree : vtree }.

Definition stamp_of (S : Store) (a : Addr) : option nat := fst <$> list_find (λ e, e.1 = a) S.

Lemma stamp_of_Stamp S a n : stamp_of S a = Some n → Stamp S a n.
Proof.
  unfold stamp_of. destruct (list_find _ S) as [[n' e]|] eqn:Hf; [|done]. simpl. intros [= <-].
  apply list_find_Some in Hf as (Hl & He & _). destruct e as [a' K]. simpl in He. subst a'. by exists K.
Qed.

Definition stamp_ltb (S : Store) (a b : Addr) : bool :=
  match stamp_of S a, stamp_of S b with Some n1, Some n2 => bool_decide (n1 < n2) | _, _ => false end.

Lemma stamp_ltb_sound S a b : stamp_ltb S a b = true → ∃ n1 n2, Stamp S a n1 ∧ Stamp S b n2 ∧ n1 < n2.
Proof.
  unfold stamp_ltb. destruct (stamp_of S a) as [n1|] eqn:H1, (stamp_of S b) as [n2|] eqn:H2; try done.
  intros Hlt%bool_decide_eq_true_1. exists n1, n2. split_and!; [by apply stamp_of_Stamp|by apply stamp_of_Stamp|done].
Qed.

(** swf:cursor-cut at one boundary [c] at [ρ], over the paths [ps]. *)
Definition cut_ok (S : Store) (ρ : Pos) (c : cursor) (ps : list Path) : bool :=
  forallb (λ π1, forallb (λ π2,
    match strip_prefix π1 π2 with
    | None => true
    | Some _ =>
        forallb (λ i1, forallb (λ i2,
          match root_at c π1, root_at c π2 with
          | Some k1, Some k2 =>
              if bool_decide (i1 < k1) && bool_decide (k2 ≤ i2)
              then stamp_ltb S (MkAddr (pos_extend ρ π1) i1) (MkAddr (pos_extend ρ π2) i2) else true
          | _, _ => true
          end) (elements (written_at S (pos_extend ρ π2)))) (elements (written_at S (pos_extend ρ π1)))
    end) ps) ps.

Lemma forallb_elem {A} (f : A → bool) l x : forallb f l = true → x ∈ l → f x = true.
Proof. intros H Hx. rewrite forallb_forall in H. apply H. by apply elem_of_list_In. Qed.

Lemma cut_ok_sound S ρ c ps π1 π3 k1 k2 i1 i2 :
  cut_ok S ρ c ps = true → π1 ∈ ps → π1 ++ π3 ∈ ps → root_at c π1 = Some k1 → root_at c (π1 ++ π3) = Some k2 →
  i1 ∈ written_at S (pos_extend ρ π1) → i1 < k1 → i2 ∈ written_at S (pos_extend ρ (π1 ++ π3)) → k2 ≤ i2 →
  ∃ n1 n2, Stamp S (MkAddr (pos_extend ρ π1) i1) n1 ∧ Stamp S (MkAddr (pos_extend ρ (π1 ++ π3)) i2) n2 ∧ n1 < n2.
Proof.
  intros H Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  pose proof (forallb_elem _ _ _ H Hp1) as H'. pose proof (forallb_elem _ _ _ H' Hp2) as H''. simpl in H''.
  rewrite strip_prefix_app in H''.
  pose proof (forallb_elem _ _ _ H'' (proj2 (elem_of_elements _ _) Hi1)) as H3.
  pose proof (forallb_elem _ _ _ H3 (proj2 (elem_of_elements _ _) Hi2)) as H4. simpl in H4.
  rewrite Hk1, Hk2 in H4.
  assert (E1 : bool_decide (i1 < k1) = true) by (apply bool_decide_eq_true_2; lia).
  assert (E2 : bool_decide (k2 ≤ i2) = true) by (apply bool_decide_eq_true_2; lia).
  rewrite E1, E2 in H4. by apply stamp_ltb_sound.
Qed.

(** swf:node-order at one tree: every node's root cell after its other reads. *)
Definition root_of (t : vtree) : Addr := MkAddr (vi_pos (vt_inst t)) (vi_i (vt_inst t)).

Definition node_ok (S : Store) (t : vtree) : bool :=
  forallb (λ t', forallb (λ a, bool_decide (a = root_of t') || stamp_ltb S a (root_of t')) (elements (reads t')))
    (subtrees t).

Lemma node_ok_sound S t t' a :
  node_ok S t = true → t' ∈ subtrees t → a ∈ reads t' → a ≠ root_of t' →
  ∃ n0 n, Stamp S (root_of t') n0 ∧ Stamp S a n ∧ n < n0.
Proof.
  intros H Ht Ha Hne. pose proof (forallb_elem _ _ _ H Ht) as H'.
  pose proof (forallb_elem _ _ _ H' (proj2 (elem_of_elements _ _) Ha)) as H''. simpl in H''.
  rewrite bool_decide_eq_false_2 in H'' by done. simpl in H''.
  destruct (stamp_ltb_sound _ _ _ H'') as (n & n0 & Hn & Hn0 & Hlt). by exists n0, n.
Qed.

(** swf:claims-cover at the positions [aps]: every written index is in some
    member's interval at some path of its type. *)
Definition cover_ok (S : Store) (ms : list mem) (aps : list Pos) : bool :=
  forallb (λ ρ, forallb (λ i, existsb (λ m, existsb (λ π',
    bool_decide (ρ = pos_extend (loc_pos (m_loc m)) π') &&
    match root_at (m_c m) π', root_at (m_end m) π' with
    | Some k1, Some k2 => bool_decide (k1 ≤ i) && bool_decide (i < k2)
    | _, _ => false
    end) (paths_of DD (m_ty m))) ms) (elements (written_at S ρ))) aps.

(** swf:claims-disjoint: distinct members' trees read disjoint cells. *)
Definition disjoint_ok (ms : list mem) : bool :=
  forallb (λ m1, forallb (λ m2, bool_decide (m_loc m1 = m_loc m2) || bool_decide (reads (m_tree m1) ∩ reads (m_tree m2) = ∅))
    ms) ms.

Section checks.
  Context (Θ : Theta).

  Definition MemOK (S : Store) (M : MEnv) (m : mem) : Prop :=
    MRes DD Θ M (m_loc m) (m_c m) ∧ TyAt DD Θ (loc_pos (m_loc m)) (m_ty m) ∧ Valid DD S (m_tree m) ∧
    vconcl (m_tree m) = VJ (loc_pos (m_loc m)) (m_c m) (m_ty m) (m_end m).

  Definition mems_ok (S : Store) (ms : list mem) : bool :=
    forallb (λ m, cut_ok S (loc_pos (m_loc m)) (m_end m) (paths_of DD (m_ty m)) && node_ok S (m_tree m)) ms.

  Definition locs (ms : list mem) : LocSet := list_to_set (m_loc <$> ms).

  Lemma locs_elem ms l : l ∈ locs ms → ∃ m, m ∈ ms ∧ m_loc m = l.
  Proof.
    unfold locs. rewrite elem_of_list_to_set, elem_of_list_fmap. intros (m & -> & Hm). by exists m.
  Qed.

  Lemma MemOK_EndOf S M m : MemOK S M m → EndOf DD Θ S M (m_loc m) (m_end m).
  Proof. intros (Hc & HT & Hv & Hk). exists (m_c m), (m_ty m). split_and!; [done|done|]. apply VWF_iff_tree. by exists (m_tree m). Qed.

  Theorem clauses_of_checks S M ms :
    MWF DD Θ M → Forall (MemOK S M) ms → mems_ok S ms = true →
    ∀ aps, (∀ ρ, AllocPos DD Θ M ρ → ρ ∈ aps) → cover_ok S ms aps = true →
    ClaimsWalk DD Θ S M (locs ms) ∧ ClaimsCover DD Θ S M (locs ms) ∧
    NodeOrder DD Θ S M (locs ms) ∧ CursorCut DD Θ S M ∅ (locs ms).
  Proof.
    intros [Hty Hu] Hok Hms aps Haps Hcov.
    assert (Hm : ∀ l, l ∈ locs ms → ∃ m, m ∈ ms ∧ m_loc m = l ∧ MemOK S M m ∧
      cut_ok S (loc_pos l) (m_end m) (paths_of DD (m_ty m)) = true ∧ node_ok S (m_tree m) = true).
    { intros l Hl. destruct (locs_elem _ _ Hl) as (m & Hin & <-).
      pose proof (forallb_elem _ _ _ Hms Hin) as Hb. apply andb_prop in Hb as [Hb1 Hb2].
      exists m. split_and!; [done|done| |done|done]. by eapply Forall_forall in Hok. }
    split_and!.
    - intros l Hl. destruct (Hm l Hl) as (m & _ & <- & (Hc & HT & Hv & Hk) & _ & _).
      exists (m_c m). split_and!; [done| |].
      + apply written_at_spec. eapply reads_in_addrs; [exact Hv|].
        rewrite <-(root_cell_concl _ _ _ _ _ Hk). apply (ReadAt_reads _ _ _ (root_read _)).
      + exists (m_ty m), (m_end m). split; [done|]. apply VWF_iff_tree. by exists (m_tree m).
    - intros ρ i Hρ Hi. apply Haps in Hρ.
      pose proof (forallb_elem _ _ _ Hcov Hρ) as H1.
      pose proof (forallb_elem _ _ _ H1 (proj2 (elem_of_elements _ _) Hi)) as H2. cbv beta in H2.
      apply existsb_exists in H2 as (m & Hin%elem_of_list_In & H3).
      apply existsb_exists in H3 as (π' & Hπ'%elem_of_list_In & H4).
      apply andb_prop in H4 as [Hρ'%bool_decide_eq_true_1 H5].
      destruct (root_at (m_c m) π') as [k1|] eqn:Hk1; [|done].
      destruct (root_at (m_end m) π') as [k2|] eqn:Hk2; [|done].
      apply andb_prop in H5 as [H6%bool_decide_eq_true_1 H7%bool_decide_eq_true_1].
      assert (Hmo : MemOK S M m) by (by eapply Forall_forall in Hok).
      exists (m_loc m), π', (m_ty m), (m_c m), (m_end m), k1, k2. split_and!.
      + unfold locs. apply elem_of_list_to_set, elem_of_list_fmap. by exists m.
      + apply Hmo.
      + by apply (paths_of_spec _ _ DD_wf).
      + done.
      + apply Hmo.
      + by apply MemOK_EndOf.
      + done.
      + done.
      + lia.
      + lia.
    - apply NodeOrder_intro; [apply DD_wf|done|]. intros lu Hlu.
      destruct (Hm lu Hlu) as (m & _ & <- & (Hc & HT & Hv & Hk) & _ & Hn).
      exists (m_c m), (m_ty m), (m_end m), (m_tree m). split_and!; [done|done|done|done|].
      intros t' a Ht' Ha Hne. by apply (node_ok_sound _ _ _ _ Hn Ht' Ha).
    - intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
      destruct Hb as [[Hn _]|[Hlu He]]; [by apply not_elem_of_empty in Hn|].
      destruct (Hm lx Hlu) as (m & _ & <- & Hmo & Hcut & _).
      rewrite (EndOf_functional _ _ _ _ _ DD_wf Hu He (MemOK_EndOf _ _ _ Hmo)) in Hk1, Hk2.
      rewrite (TyAt_functional _ _ _ HT (proj1 (proj2 Hmo))) in Hp1, Hp2.
      exact (cut_ok_sound _ _ _ _ _ _ _ _ _ _ Hcut (proj2 (paths_of_spec _ _ DD_wf) Hp1)
        (proj2 (paths_of_spec _ _ DD_wf) Hp2) Hk1 Hk2 Hi1 Hlt Hi2 Hle).
  Qed.

  Theorem disjoint_of_checks S M ms :
    MWF DD Θ M → Forall (MemOK S M) ms → disjoint_ok ms = true → ClaimsDisjoint DD Θ S M (locs ms).
  Proof.
    intros [_ Hu] Hok Hd l1 l2 X1 X2 Hl1 Hl2 Hne HX1 HX2.
    destruct (locs_elem _ _ Hl1) as (m1 & Hin1 & <-). destruct (locs_elem _ _ Hl2) as (m2 & Hin2 & <-).
    assert (Hm1 : MemOK S M m1) by (by eapply Forall_forall in Hok).
    assert (Hm2 : MemOK S M m2) by (by eapply Forall_forall in Hok).
    assert (HR : ∀ m X, MemOK S M m → MemberReads DD Θ S M (m_loc m) X → X = reads (m_tree m)).
    { intros m X (Hc & HT & Hv & Hk) HX. apply (MemberReads_functional _ _ _ _ _ DD_wf Hu HX).
      by exists (m_c m), (m_ty m), (m_end m), (m_tree m). }
    rewrite (HR _ _ Hm1 HX1), (HR _ _ Hm2 HX2).
    pose proof (forallb_elem _ _ _ (forallb_elem _ _ _ Hd Hin1) Hin2) as H. simpl in H.
    apply orb_prop in H as [H|H]; apply bool_decide_eq_true_1 in H; done.
  Qed.

  (** All bindings in region [R]: the allocated positions are among
      [R]'s paths. *)
  Lemma alloc_region M R τR ρ :
    (∀ l c, M !! l = Some c → pos_region (loc_pos l) = R) → Θ !! R = Some τR →
    AllocPos DD Θ M ρ → ρ ∈ MkPos R <$> paths_of DD τR.
  Proof.
    intros HR HΘ (Lx & c & π0 & π1 & τR' & τ0 & c0 & HM & Hp & HΘ' & Ht & Hπ & _). cbn [loc_pos loc_atom] in *.
    pose proof (HR _ _ HM) as Hr. simpl in Hr. rewrite Hr, HΘ in HΘ'. injection HΘ' as <-.
    rewrite elem_of_list_fmap. exists (pos_path ρ). split; [destruct ρ; simpl in Hr |- *; by subst|].
    apply (paths_of_spec _ _ DD_wf). rewrite Hp. by eapply PathOf_app.
  Qed.

  (** A write log at the allocated positions, from a binding at the root
      of the region every event names. *)
  Lemma wlog_root M L R τR c S :
    M !! MkLoc L (MkPos R []) = Some c → Θ !! R = Some τR → IsCursor DD τR c →
    Forall (λ e, addr_pos e.1 ∈ MkPos R <$> paths_of DD τR) S → WriteOnce S → WLog (AllocPos DD Θ M) S.
  Proof.
    intros HM HΘ Hc Hf Hwo. split; [|done]. intros e He. eapply Forall_forall in Hf; [|exact He].
    apply elem_of_list_fmap in Hf as (π & Hπe & Hπ). apply (paths_of_spec _ _ DD_wf) in Hπ.
    destruct (proj2 (proj_defined_iff _ _ _ Hc) Hπ) as [c' Hc']. rewrite Hπe.
    exists L, c', [], π, τR, τR, c. simpl. split_and!; [done|done|done|constructor|done|done].
  Qed.
End checks.

(** ** 3. lem:max-stamp on actual stores at a [Box] region *)

(** The region [0] holds a [Box]: positions [ρ0], [ρB1 = ρ0.(MkBox,1)]
    ([Tree]), [qN = ρB1.(Node,1)] ([P]) and [ρB2 = ρ0.(MkBox,2)] ([P]). *)
Definition Θb : Theta := {[MkRegion 0 := Box]}.
Definition qN : Pos := pos_child ρB1 (MkKey Node 1).

Notation κB1 := (MkKey MkBox 1).
Notation κB2 := (MkKey MkBox 2).
Notation κN1 := (MkKey Node 1).

Notation Lx := (MkAtom 370).
Notation Lw := (MkAtom 371).
Notation Lp := (MkAtom 372).
Notation Ln := (MkAtom 373).
Definition lx : Loc := MkLoc Lx ρ0.
Definition lw : Loc := MkLoc Lw ρB1.
Definition lp : Loc := MkLoc Lp ρB2.
Definition ln : Loc := MkLoc Ln qN.

(** [MkBox(Leaf, MkP)] at [ρ0] from [⟨0⟩ ((MkBox,1) ↦ ⟨0⟩(⟨0⟩), (MkBox,2) ↦ ⟨0⟩)]:
    the [Leaf] at [ρB1[0]], the [MkP] at [ρB2[0]], ending at
    [⟨1⟩ ((MkBox,1) ↦ ⟨1⟩(⟨0⟩), (MkBox,2) ↦ ⟨1⟩)]. The [(Node,1)] entry
    [⟨0⟩] of the [Leaf] is carried, not read. *)
Definition box_lp : vtree :=
  VNode (VInst ρ0 0 {[MkKey MkBox 1 := cTree 0 0; MkKey MkBox 2 := cP 0]} Box MkBox [Tree; P] 2 2 0
           [cBox 0 0 0 0; cBox 0 1 0 0; cBox 0 1 0 1] [cTree 1 0; cP 1] [cBox 1 1 0 1])
    [vleaf ρB1 0 0; mkp ρB2 0].

Lemma box_lp_valid St :
  TagAt St ρ0 0 MkBox → TagAt St ρB1 0 Leaf → TagAt St ρB2 0 MkP → Valid DD St box_lp.
Proof.
  intros H0 H1 H2. constructor; [solve_instok|reflexivity|].
  intros t Ht. list_mem Ht; subst; [by apply leaf_valid|by apply mkp_valid].
Qed.

Ltac tag_at := split; [by_decide|first [by exists 0|by exists 1|by exists 2|by exists 3|by exists 4
  |by exists 5|by exists 6|by exists 7]].
Ltac path_of := apply (paths_of_spec _ _ DD_wf); by_decide.
Ltac keys_typed :=
  first [ exists Box, Box; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply cBox_IsCursor]
        | exists Box, Tree; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply cTree_IsCursor]
        | exists Box, P; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply cP_IsCursor] ].
Ltac atoms_unique M :=
  let l1 := fresh "l1" in let l2 := fresh "l2" in let c1 := fresh "c1" in let c2 := fresh "c2" in
  let H1 := fresh "H1" in let H2 := fresh "H2" in let Ha := fresh "Ha" in
  intros l1 l2 c1 c2 H1 H2 Ha; unfold M in H1, H2; map_cases H1; map_cases H2;
  first [reflexivity | (simpl in Ha; injection Ha as Ha; discriminate Ha)].
Ltac mem_ok Hty := split; [apply MRes_exact; [exact Hty|reflexivity]|split; [tyat|split; [|reflexivity]]].

(** The events of [lx]'s [MkBox(Leaf, MkP)], first in every store below:
    the fields, then the root tag (swf:node-order). *)
Definition ev_box : Store := [(MkAddr ρB1 0, Leaf); (MkAddr ρB2 0, MkP); (MkAddr ρ0 0, MkBox)].

(** [lx]'s boundary: the end of its traversal, [c(ε) = 1], [c(MkBox,1) = 1],
    [c((MkBox,1).(Node,1)) = 0] (the [Leaf] reads no payload), [c(MkBox,2) = 1]. *)
Definition c_end : cursor := cBox 1 1 0 1.

(** *** State A: greatest stamp below greatest index, three eligible paths

    After [lx]'s box: [MkP] at [ρB2[1]] (consumable [lp]), then the
    consumable [lw]'s [Node(MkP, Leaf, Leaf)] at [ρB1] from index 1: its
    payload [qN[0]], leaves [ρB1[2]], [ρB1[3]], and its root tag [ρB1[1]]
    last. Stamps: [ρB1[0] ↦ 0], [ρB2[0] ↦ 1], [ρ0[0] ↦ 2], [ρB2[1] ↦ 3],
    [qN[0] ↦ 4], [ρB1[2] ↦ 5], [ρB1[3] ↦ 6], [ρB1[1] ↦ 7]. *)
Definition St_A : Store :=
  ev_box ++ [(MkAddr ρB2 1, MkP); (MkAddr qN 0, MkP); (MkAddr ρB1 2, Leaf); (MkAddr ρB1 3, Leaf);
             (MkAddr ρB1 1, Node)].
Definition M_A : MEnv := {[lx := cBox 0 0 0 0; lw := cTree 1 0; lp := cP 1]}.
Definition ms_A : list mem :=
  [Mem lx (cBox 0 0 0 0) Box c_end box_lp; Mem lw (cTree 1 0) Tree (cTree 4 1) (node ρB1 1 0);
   Mem lp (cP 1) P (cP 2) (mkp ρB2 1)].
Definition U_A : LocSet := locs ms_A.

Lemma ty_A : MKeysTyped DD Θb M_A.
Proof. intros l c Hl. unfold M_A in Hl. map_cases Hl; keys_typed. Qed.

Lemma keys_A l c : M_A !! l = Some c → pos_region (loc_pos l) = MkRegion 0.
Proof. intros Hl. unfold M_A in Hl. map_cases Hl; reflexivity. Qed.

Lemma wf_A : MWF DD Θb M_A.
Proof. split; [apply ty_A|atoms_unique M_A]. Qed.

Lemma ok_A : Forall (MemOK Θb St_A M_A) ms_A.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]]].
  - mem_ok ty_A. apply box_lp_valid; tag_at.
  - mem_ok ty_A. apply node_valid; tag_at.
  - mem_ok ty_A. apply mkp_valid; tag_at.
Qed.

Lemma wlog_A : WLog (AllocPos DD Θb M_A) St_A.
Proof. apply (wlog_root _ M_A Lx (MkRegion 0) Box (cBox 0 0 0 0)); [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|by_decide]. Qed.

Lemma clauses_A :
  ClaimsWalk DD Θb St_A M_A U_A ∧ ClaimsCover DD Θb St_A M_A U_A ∧ NodeOrder DD Θb St_A M_A U_A ∧
  CursorCut DD Θb St_A M_A ∅ U_A ∧ ClaimsDisjoint DD Θb St_A M_A U_A.
Proof.
  destruct (clauses_of_checks Θb St_A M_A ms_A wf_A ok_A eq_refl _ (λ ρ, alloc_region Θb M_A (MkRegion 0) Box ρ keys_A eq_refl) eq_refl) as (? & ? & ? & ?).
  split_and!; try done. exact (disjoint_of_checks Θb St_A M_A ms_A wf_A ok_A eq_refl).
Qed.

Lemma U_A_cases l : l ∈ U_A → l = lx ∨ l = lw ∨ l = lp.
Proof. unfold U_A, locs. simpl. set_solver. Qed.

(** lem:max-stamp (the source wrapper, with swf:claims-disjoint and
    [MDef]) at [lx ∈ U_A], its member boundary read as [EndOf(lx)]
    ([MemBoundary]'s [U] alternative), [π₀ = ε]. The violating cells (at
    or above [c_end]) are [ρB1[1..3]] at [(MkBox,1)], [qN[0]] at
    [(MkBox,1).(Node,1)] and [ρB2[1]] at [(MkBox,2)]; none at [ε]. The
    selected cell is [ρB1[1]], of stamp 7, the root cell of [lw]
    ([M(lw) = ⟨1⟩(⟨0⟩)]): its index 1 is not the greatest violating index,
    which is 3 ([ρB1[3]], stamp 6), at the same position. *)
Example ex_max_stamp_A :
  ∃ πb kb nb lw0 cw,
    Violating (DD := DD) St_A ρ0 Box c_end [] πb kb ∧ Stamp St_A (MkAddr (pos_extend ρ0 πb) kb) nb ∧
    (∀ π' i n, Violating (DD := DD) St_A ρ0 Box c_end [] π' i → Stamp St_A (MkAddr (pos_extend ρ0 π') i) n → n ≤ nb) ∧
    lw0 ∈ U_A ∧ loc_pos lw0 = pos_extend ρ0 πb ∧ MRes DD Θb M_A lw0 cw ∧ cur_idx cw = kb ∧
    πb = [κB1] ∧ kb = 1 ∧ nb = 7 ∧ lw0 = lw ∧ cw = cTree 1 0 ∧
    Violating (DD := DD) St_A ρ0 Box c_end [] [κB1] 3 ∧ Stamp St_A (MkAddr ρB1 3) 6 ∧ 1 < 3 ∧
    Violating (DD := DD) St_A ρ0 Box c_end [] [κB1; κN1] 0 ∧
    Violating (DD := DD) St_A ρ0 Box c_end [] [κB2] 1.
Proof.
  destruct clauses_A as (Hw & Hc & Hn & Hcut & Hdis).
  assert (HU : lx ∈ U_A) by (unfold U_A, locs; simpl; set_solver).
  assert (Hok : MemOK Θb St_A M_A (Mem lx (cBox 0 0 0 0) Box c_end box_lp)) by (apply (Forall_inv ok_A)).
  assert (Hv1 : Violating (DD := DD) St_A ρ0 Box c_end [] [κB1] 1).
  { split_and!; [apply prefix_nil|path_of|by_decide|]. exists 1. split; [reflexivity|lia]. }
  destruct (lem_max_stamp (DD := DD) (Θ := Θb) St_A M_A ∅ U_A lx c_end Box [] DD_wf wlog_A wf_A Hw Hc Hdis Hn Hcut
    ltac:(set_solver) (ex_intro _ _ (proj1 Hok)) (or_intror (conj HU (MemOK_EndOf _ _ _ _ Hok))) ltac:(tyat)
    (PathOf_nil _ _)) as (πb & kb & nb & Hvb & Hsb & Hmax & lw0 & cw & Hlw & Hpw & Hcw & Hk).
  { intros i k Hi Hk. assert (Hw0 : written_at St_A (pos_extend (loc_pos lx) []) = {[0]}) by by_decide.
    rewrite Hw0 in Hi. apply elem_of_singleton in Hi as ->. change (root_at c_end []) with (Some 1) in Hk.
    injection Hk as <-. lia. }
  { by exists [κB1], 1. }
  (* the selected stamp is the last event's *)
  assert (Hs7 : Stamp St_A (MkAddr (pos_extend ρ0 [κB1]) 1) 7) by (by exists Node).
  pose proof (Hmax _ _ _ Hv1 Hs7) as H7. pose proof (Stamp_lt _ _ _ Hsb) as Hlt.
  assert (nb = 7) as -> by (unfold St_A in Hlt; simpl in Hlt; lia).
  destruct Hsb as (K & HK). simpl in HK.
  destruct πb as [|κ [|κ' πb]]; unfold pos_extend, ρB1, pos_child in HK; simpl in HK; try discriminate HK.
  injection HK; intros; subst.
  assert (lw0 = lw) as ->.
  { destruct (U_A_cases _ Hlw) as [->|[->| ->]]; [discriminate Hpw|done|discriminate Hpw]. }
  assert (cw = cTree 1 0) as ->.
  { eapply MRes_functional; [exact (proj2 wf_A)|exact Hcw|]. apply MRes_exact; [apply ty_A|reflexivity]. }
  exists [κB1], 1, 7, lw, (cTree 1 0). split_and!; try done; try lia.
  all: first [ by exists Leaf | by exists Node | by exists MkP
             | (split_and!; [apply prefix_nil|path_of|by_decide|]; eexists; split; [reflexivity|cbv; lia]) ].
Qed.

(** *** State B: a nonempty base path [π₀ = (MkBox,1)]

    After [lx]'s box: [MkP] at [qN[0]] (consumable [ln]), then [MkP] at
    [ρB2[1]] (consumable [lp]). Stamps: [ρB1[0] ↦ 0], [ρB2[0] ↦ 1],
    [ρ0[0] ↦ 2], [qN[0] ↦ 3], [ρB2[1] ↦ 4]. *)
Definition St_B : Store := ev_box ++ [(MkAddr qN 0, MkP); (MkAddr ρB2 1, MkP)].
Definition M_B : MEnv := {[lx := cBox 0 0 0 0; ln := cP 0; lp := cP 1]}.
Definition ms_B : list mem :=
  [Mem lx (cBox 0 0 0 0) Box c_end box_lp; Mem ln (cP 0) P (cP 1) (mkp qN 0); Mem lp (cP 1) P (cP 2) (mkp ρB2 1)].
Definition U_B : LocSet := locs ms_B.

Lemma ty_B : MKeysTyped DD Θb M_B.
Proof. intros l c Hl. unfold M_B in Hl. map_cases Hl; keys_typed. Qed.

Lemma keys_B l c : M_B !! l = Some c → pos_region (loc_pos l) = MkRegion 0.
Proof. intros Hl. unfold M_B in Hl. map_cases Hl; reflexivity. Qed.

Lemma wf_B : MWF DD Θb M_B.
Proof. split; [apply ty_B|atoms_unique M_B]. Qed.

Lemma ok_B : Forall (MemOK Θb St_B M_B) ms_B.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]]].
  - mem_ok ty_B. apply box_lp_valid; tag_at.
  - mem_ok ty_B. apply mkp_valid; tag_at.
  - mem_ok ty_B. apply mkp_valid; tag_at.
Qed.

Lemma wlog_B : WLog (AllocPos DD Θb M_B) St_B.
Proof. apply (wlog_root _ M_B Lx (MkRegion 0) Box (cBox 0 0 0 0)); [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|by_decide]. Qed.

Lemma clauses_B :
  ClaimsWalk DD Θb St_B M_B U_B ∧ ClaimsCover DD Θb St_B M_B U_B ∧ NodeOrder DD Θb St_B M_B U_B ∧
  CursorCut DD Θb St_B M_B ∅ U_B.
Proof. exact (clauses_of_checks Θb St_B M_B ms_B wf_B ok_B eq_refl _ (λ ρ, alloc_region Θb M_B (MkRegion 0) Box ρ keys_B eq_refl) eq_refl). Qed.

Lemma U_B_cases l : l ∈ U_B → l = lx ∨ l = ln ∨ l = lp.
Proof. unfold U_B, locs. simpl. set_solver. Qed.

(** [max_stamp_core] at [lx], boundary [EndOf(lx)], base path
    [π₀ = (MkBox,1)]: at [π₀] itself only [ρB1[0] < c_end((MkBox,1)) = 1]
    is written, so no violating cell is there; below it, [qN[0]] at
    [(MkBox,1).(Node,1)] is violating ([c_end] is [0] there). The later
    [ρB2[1]] (stamp 4) is at or above [c_end] at [(MkBox,2)] but not below
    [π₀], so it is no candidate. The selected cell is [qN[0]], stamp 3, the
    root cell of [ln]. *)
Example ex_max_stamp_B :
  ∃ πb kb nb lw0 cw,
    Violating (DD := DD) St_B ρ0 Box c_end [κB1] πb kb ∧ Stamp St_B (MkAddr (pos_extend ρ0 πb) kb) nb ∧
    (∀ π' i n, Violating (DD := DD) St_B ρ0 Box c_end [κB1] π' i → Stamp St_B (MkAddr (pos_extend ρ0 π') i) n → n ≤ nb) ∧
    lw0 ∈ U_B ∧ loc_pos lw0 = pos_extend ρ0 πb ∧ MRes DD Θb M_B lw0 cw ∧ cur_idx cw = kb ∧
    πb = [κB1; κN1] ∧ kb = 0 ∧ nb = 3 ∧ lw0 = ln ∧ cw = cP 0 ∧
    Violating (DD := DD) St_B ρ0 Box c_end [] [κB2] 1 ∧ Stamp St_B (MkAddr ρB2 1) 4 ∧
    ¬ Violating (DD := DD) St_B ρ0 Box c_end [κB1] [κB2] 1.
Proof.
  destruct clauses_B as (Hw & Hc & Hn & Hcut).
  assert (HU : lx ∈ U_B) by (unfold U_B, locs; simpl; set_solver).
  assert (Hok : MemOK Θb St_B M_B (Mem lx (cBox 0 0 0 0) Box c_end box_lp)) by (apply (Forall_inv ok_B)).
  assert (Hv1 : Violating (DD := DD) St_B ρ0 Box c_end [κB1] [κB1; κN1] 0).
  { split_and!; [by exists [κN1]|path_of|by_decide|]. exists 0. split; [reflexivity|lia]. }
  destruct (max_stamp_core (DD := DD) (Θ := Θb) St_B M_B ∅ U_B lx c_end Box [κB1] DD_wf wlog_B wf_B Hw Hc Hn Hcut
    ltac:(set_solver) (or_intror (conj HU (MemOK_EndOf _ _ _ _ Hok))) ltac:(tyat) ltac:(path_of))
    as (πb & kb & nb & Hvb & Hsb & Hmax & lw0 & cw & Hlw & Hpw & Hcw & Hk).
  { intros i k Hi Hk. assert (Hw0 : written_at St_B (pos_extend (loc_pos lx) [κB1]) = {[0]}) by by_decide.
    rewrite Hw0 in Hi. apply elem_of_singleton in Hi as ->.
    change (root_at c_end [κB1]) with (Some 1) in Hk. injection Hk as <-. lia. }
  { by exists [κB1; κN1], 0. }
  assert (Hs3 : Stamp St_B (MkAddr (pos_extend ρ0 [κB1; κN1]) 0) 3) by (by exists MkP).
  pose proof (Hmax _ _ _ Hv1 Hs3) as H3. pose proof (Stamp_lt _ _ _ Hsb) as Hlt.
  pose proof Hvb as ((r & Hr) & _).
  destruct Hsb as (K & HK).
  assert (nb = 3 ∨ nb = 4) as [->| ->] by (unfold St_B in Hlt; simpl in Hlt; lia); simpl in HK.
  2:{ exfalso. destruct πb as [|κ πb]; unfold pos_extend, ρB2, pos_child in HK; simpl in HK; [discriminate HK|].
      injection HK; intros; subst. simpl in Hr. discriminate Hr. }
  destruct πb as [|κ [|κ' [|κ'' πb]]]; unfold pos_extend, qN, ρB1, pos_child in HK; simpl in HK; try discriminate HK.
  injection HK; intros; subst.
  assert (lw0 = ln) as ->.
  { destruct (U_B_cases _ Hlw) as [->|[->| ->]]; [discriminate Hpw|done|discriminate Hpw]. }
  assert (cw = cP 0) as ->.
  { eapply MRes_functional; [exact (proj2 wf_B)|exact Hcw|]. apply MRes_exact; [apply ty_B|reflexivity]. }
  exists [κB1; κN1], 0, 3, ln, (cP 0). split_and!; try done; try lia.
  all: try first [ by exists Leaf | by exists Node | by exists MkP
             | (split_and!; [apply prefix_nil|path_of|by_decide|]; eexists; split; [reflexivity|cbv; lia]) ].
  intros ((r' & Hr') & _). discriminate Hr'.
Qed.

(** *** State C: an unwritten eligible position, greatest stamp at another position

    After [lx]'s box: a [Leaf] at [ρB1[3]] (consumable [lw], resolved to
    [⟨3⟩(⟨0⟩)]), then [MkP] at [ρB2[1]] (consumable [lp]); [qN] is never
    written. Stamps: [ρB1[0] ↦ 0], [ρB2[0] ↦ 1], [ρ0[0] ↦ 2], [ρB1[3] ↦ 3],
    [ρB2[1] ↦ 4]. *)
Definition St_C : Store := ev_box ++ [(MkAddr ρB1 3, Leaf); (MkAddr ρB2 1, MkP)].
Definition M_C : MEnv := {[lx := cBox 0 0 0 0; lw := cTree 3 0; lp := cP 1]}.
Definition ms_C : list mem :=
  [Mem lx (cBox 0 0 0 0) Box c_end box_lp; Mem lw (cTree 3 0) Tree (cTree 4 0) (vleaf ρB1 3 0);
   Mem lp (cP 1) P (cP 2) (mkp ρB2 1)].
Definition U_C : LocSet := locs ms_C.

Lemma ty_C : MKeysTyped DD Θb M_C.
Proof. intros l c Hl. unfold M_C in Hl. map_cases Hl; keys_typed. Qed.

Lemma keys_C l c : M_C !! l = Some c → pos_region (loc_pos l) = MkRegion 0.
Proof. intros Hl. unfold M_C in Hl. map_cases Hl; reflexivity. Qed.

Lemma wf_C : MWF DD Θb M_C.
Proof. split; [apply ty_C|atoms_unique M_C]. Qed.

Lemma ok_C : Forall (MemOK Θb St_C M_C) ms_C.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]]].
  - mem_ok ty_C. apply box_lp_valid; tag_at.
  - mem_ok ty_C. apply leaf_valid; tag_at.
  - mem_ok ty_C. apply mkp_valid; tag_at.
Qed.

Lemma wlog_C : WLog (AllocPos DD Θb M_C) St_C.
Proof. apply (wlog_root _ M_C Lx (MkRegion 0) Box (cBox 0 0 0 0)); [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|by_decide]. Qed.

Lemma clauses_C :
  ClaimsWalk DD Θb St_C M_C U_C ∧ ClaimsCover DD Θb St_C M_C U_C ∧ NodeOrder DD Θb St_C M_C U_C ∧
  CursorCut DD Θb St_C M_C ∅ U_C.
Proof. exact (clauses_of_checks Θb St_C M_C ms_C wf_C ok_C eq_refl _ (λ ρ, alloc_region Θb M_C (MkRegion 0) Box ρ keys_C eq_refl) eq_refl). Qed.

Lemma U_C_cases l : l ∈ U_C → l = lx ∨ l = lw ∨ l = lp.
Proof. unfold U_C, locs. simpl. set_solver. Qed.

(** [max_stamp_core] at [lx], boundary [EndOf(lx)], [π₀ = ε]. The
    violating cells are [ρB1[3]] (stamp 3) and [ρB2[1]] (stamp 4); the
    eligible path [(MkBox,1).(Node,1)], where [c_end] is defined ([0]),
    has no written cell and contributes no candidate. The selected cell is
    [ρB2[1]], index 1, the root cell of [lp]; the greatest violating index,
    3, is at the other position [ρB1]. *)
Example ex_max_stamp_C :
  ∃ πb kb nb lw0 cw,
    Violating (DD := DD) St_C ρ0 Box c_end [] πb kb ∧ Stamp St_C (MkAddr (pos_extend ρ0 πb) kb) nb ∧
    (∀ π' i n, Violating (DD := DD) St_C ρ0 Box c_end [] π' i → Stamp St_C (MkAddr (pos_extend ρ0 π') i) n → n ≤ nb) ∧
    lw0 ∈ U_C ∧ loc_pos lw0 = pos_extend ρ0 πb ∧ MRes DD Θb M_C lw0 cw ∧ cur_idx cw = kb ∧
    πb = [κB2] ∧ kb = 1 ∧ nb = 4 ∧ lw0 = lp ∧ cw = cP 1 ∧
    Violating (DD := DD) St_C ρ0 Box c_end [] [κB1] 3 ∧ Stamp St_C (MkAddr ρB1 3) 3 ∧ 1 < 3 ∧
    root_at c_end [κB1; κN1] = Some 0 ∧ written_at St_C qN = ∅ ∧
    (∀ i, ¬ Violating (DD := DD) St_C ρ0 Box c_end [] [κB1; κN1] i).
Proof.
  destruct clauses_C as (Hw & Hc & Hn & Hcut).
  assert (HU : lx ∈ U_C) by (unfold U_C, locs; simpl; set_solver).
  assert (Hok : MemOK Θb St_C M_C (Mem lx (cBox 0 0 0 0) Box c_end box_lp)) by (apply (Forall_inv ok_C)).
  assert (Hv1 : Violating (DD := DD) St_C ρ0 Box c_end [] [κB2] 1).
  { split_and!; [apply prefix_nil|path_of|by_decide|]. exists 1. split; [reflexivity|lia]. }
  destruct (max_stamp_core (DD := DD) (Θ := Θb) St_C M_C ∅ U_C lx c_end Box [] DD_wf wlog_C wf_C Hw Hc Hn Hcut
    ltac:(set_solver) (or_intror (conj HU (MemOK_EndOf _ _ _ _ Hok))) ltac:(tyat) (PathOf_nil _ _))
    as (πb & kb & nb & Hvb & Hsb & Hmax & lw0 & cw & Hlw & Hpw & Hcw & Hk).
  { intros i k Hi Hk. assert (Hw0 : written_at St_C (pos_extend (loc_pos lx) []) = {[0]}) by by_decide.
    rewrite Hw0 in Hi. apply elem_of_singleton in Hi as ->. change (root_at c_end []) with (Some 1) in Hk.
    injection Hk as <-. lia. }
  { by exists [κB2], 1. }
  assert (Hs4 : Stamp St_C (MkAddr (pos_extend ρ0 [κB2]) 1) 4) by (by exists MkP).
  pose proof (Hmax _ _ _ Hv1 Hs4) as H4. pose proof (Stamp_lt _ _ _ Hsb) as Hlt.
  assert (nb = 4) as -> by (unfold St_C in Hlt; simpl in Hlt; lia).
  destruct Hsb as (K & HK). simpl in HK.
  destruct πb as [|κ [|κ' πb]]; unfold pos_extend, ρB2, pos_child in HK; simpl in HK; try discriminate HK.
  injection HK; intros; subst.
  assert (lw0 = lp) as ->.
  { destruct (U_C_cases _ Hlw) as [->|[->| ->]]; [discriminate Hpw|discriminate Hpw|done]. }
  assert (cw = cP 1) as ->.
  { eapply MRes_functional; [exact (proj2 wf_C)|exact Hcw|]. apply MRes_exact; [apply ty_C|reflexivity]. }
  assert (Hq : written_at St_C qN = ∅) by by_decide.
  exists [κB2], 1, 4, lp, (cP 1). split_and!; try done; try lia.
  all: try first [ by exists Leaf | by exists Node | by exists MkP
             | (split_and!; [apply prefix_nil|path_of|by_decide|]; eexists; split; [reflexivity|cbv; lia]) ].
  intros i (_ & _ & Hi & _). change (pos_extend ρ0 [κB1; κN1]) with qN in Hi. rewrite Hq in Hi.
  by apply not_elem_of_empty in Hi.
Qed.
