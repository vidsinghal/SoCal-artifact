(** * Foundational examples

    Kernel-checked instances of the definitions of [SoCal.Base],
    [SoCal.Regions] and [SoCal.Cursors] and of lem:cursor-proj. They exercise
    datatype well-formedness (a well-formed declaration list, and one
    declaration list failing each of the five items), factored versus
    self-recursive fields, paths and [typeAt], cursor formation, a non-empty
    projection, replacement, tag advancement, the zero cursor, and the
    rejection of invalid field indices. They are not program examples: no
    typing or reduction is involved, and no claim of program admission is
    made. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor.

(** Membership in a concrete list, case by case. *)
Ltac list_mem H :=
  repeat match type of H with
  | _ ∈ [] => by apply not_elem_of_nil in H
  | _ ∈ _ :: _ => apply elem_of_cons in H as [H|H]
  end.

(** ** The declarations *)

Notation P := (MkTy 0).
Notation Tree := (MkTy 1).
Notation Box := (MkTy 2).
Notation Nat := (MkTy 3).

Notation MkP := (MkCon 0).
Notation Leaf := (MkCon 1).
Notation Node := (MkCon 2).
Notation MkBox := (MkCon 3).
Notation Zero := (MkCon 4).
Notation Succ := (MkCon 5).

(** The document's running example (Section "Datatype and Constructor
    Declarations"): [data P = MkP] and [data Tree = Leaf | Node P Tree Tree],
    whose [Node] has one factored field and two self-recursive ones; with
    [data Box = MkBox Tree P], which factors to [Tree] and so reaches [P] at
    depth two; and [data Nat = Zero | Succ Nat], whose only field is
    self-recursive. *)
Definition DD : Decls := [
  MkDataDecl P [(MkP, [])];
  MkDataDecl Tree [(Leaf, []); (Node, [P; Tree; Tree])];
  MkDataDecl Box [(MkBox, [Tree; P])];
  MkDataDecl Nat [(Zero, []); (Succ, [Nat])]
].

(** A decidable proposition proved by evaluating its decision procedure in
    the kernel (by conversion; no [vm_compute] or [native_compute]). *)
Ltac by_decide := apply (bool_decide_unpack _); reflexivity.

(** Case analysis on a [Ctors] membership in concrete declarations. *)
Ltac ctors_inv H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [DD] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Definition rank (τ : Ty) : nat :=
  match ty_id τ with 1 => 1 | 2 => 2 | _ => 0 end.

Lemma DD_Packs τ τ' : Packs DD τ τ' → rank τ' < rank τ.
Proof.
  intros (K & τs & Hc & Hin & Hne). ctors_inv Hc; list_mem Hin; simplify_eq/=;
    unfold rank; cbn; lia || by destruct Hne.
Qed.

(** Item 3 at one constructor, with boundary [m]: every field index is
    checked against the concrete field vector. *)
Ltac ordered m :=
  exists m; split_and!;
  [ simpl; lia
  | intros j τj Hj1 Hjm Hl; destruct j as [|[|[|[|j]]]]; simplify_eq/=; (lia || done)
  | intros j τj Hj Hl; destruct j as [|[|[|[|j]]]]; simplify_eq/=; (lia || done) ].

(** All five items of [⊢data] hold. *)
Theorem DD_wf : WfDecl DD.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [DD] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [DD] in Hd. list_mem Hd; simplify_eq/=;
      list_mem Hc; simplify_eq/=.
    (* MkP, Leaf, Zero: no fields; Node P Tree Tree: one factored field, then
       two self-recursive ones; MkBox Tree P: two factored fields; Succ Nat:
       one self-recursive field. *)
    + ordered 0.
    + ordered 0.
    + ordered 1.
    + ordered 2.
    + ordered 0.
    + ordered 0.
  - apply (Packs_acyclic_of_rank rank), DD_Packs.
  - intros d Hd. cbv delta [DD] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma DD_names_unique : NamesUnique DD.
Proof. apply wf_names_unique, DD_wf. Qed.

(** ** Field lookup, factored and self-recursive fields *)

(** [TypeOfField(Node, 1) = P], the document's example; [MkBox]'s fields. *)
Lemma tof_Node_1 : TypeOfField DD Node 1 P.
Proof. apply (TypeOfField_of_InCtors Tree _ [P; Tree; Tree]); [apply DD_names_unique| |lia|done].
  by_decide. Qed.

Lemma tof_Node_2 : TypeOfField DD Node 2 Tree.
Proof. apply (TypeOfField_of_InCtors Tree _ [P; Tree; Tree]); [apply DD_names_unique| |lia|done].
  by_decide. Qed.

Lemma tof_MkBox_1 : TypeOfField DD MkBox 1 Tree.
Proof. apply (TypeOfField_of_InCtors Box _ [Tree; P]); [apply DD_names_unique| |lia|done].
  by_decide. Qed.

Lemma tof_MkBox_2 : TypeOfField DD MkBox 2 P.
Proof. apply (TypeOfField_of_InCtors Box _ [Tree; P]); [apply DD_names_unique| |lia|done].
  by_decide. Qed.

Lemma InCtors_Node : InCtors DD Tree Node [P; Tree; Tree].
Proof. by_decide. Qed.

(** Invalid field indices are rejected: field indices are one-based, and
    [Node] has three fields. *)
Lemma tof_Node_0_invalid τ' : ¬ TypeOfField DD Node 0 τ'.
Proof. apply (TypeOfField_index_invalid _ _ _ _ _ InCtors_Node). by left. Qed.

Lemma tof_Node_4_invalid τ' : ¬ TypeOfField DD Node 4 τ'.
Proof. apply (TypeOfField_index_invalid _ _ _ _ _ InCtors_Node). right. simpl. lia. Qed.

(** [Fac(Tree) = {(Node, 1)}], as the document computes. *)
Lemma Fac_Tree κ : InFac DD Tree κ ↔ κ = MkKey Node 1.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    ctors_inv Hc; destruct j as [|[|[|[|j]]]]; simplify_eq/=; done || lia.
  - intros ->. exists [P; Tree; Tree], P. split_and!; [apply InCtors_Node|done|done|done].
Qed.

(** [Fac(Box) = {(MkBox, 1), (MkBox, 2)}]. *)
Lemma Fac_Box κ : InFac DD Box κ ↔ κ = MkKey MkBox 1 ∨ κ = MkKey MkBox 2.
Proof.
  assert (Hc : InCtors DD Box MkBox [Tree; P]).
  { by_decide. }
  split.
  - intros (τs & τj & Hc' & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    ctors_inv Hc'; destruct j as [|[|[|j]]]; simplify_eq/=; auto; lia.
  - intros [-> | ->]; [exists [Tree; P], Tree | exists [Tree; P], P];
      split_and!; simpl; done || lia.
Qed.

(** [Fac(P) = ∅] and [Fac(Nat) = ∅]: [Succ]'s one field is
    self-recursive. *)
Lemma Fac_P κ : ¬ InFac DD P κ.
Proof.
  intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
  ctors_inv Hc; destruct j as [|j]; simplify_eq/=; lia.
Qed.

Lemma Fac_Nat κ : ¬ InFac DD Nat κ.
Proof.
  intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
  ctors_inv Hc; destruct j as [|[|j]]; simplify_eq/=; lia.
Qed.

(** [Node]'s second and third fields and [Succ]'s field are self-recursive:
    not factored positions. *)
Lemma Self_Node_2 : InSelf DD Tree (MkKey Node 2) ∧ ¬ InFac DD Tree (MkKey Node 2).
Proof.
  split; [exists [P; Tree; Tree]; split_and!; [apply InCtors_Node|simpl; lia|done]|].
  rewrite Fac_Tree. done.
Qed.

Lemma Self_Succ_1 : InSelf DD Nat (MkKey Succ 1) ∧ ¬ InFac DD Nat (MkKey Succ 1).
Proof.
  split; [|apply Fac_Nat].
  exists [Nat]. split_and!; [|done|done]. by_decide.
Qed.

(** Neither an invalid index nor a self-recursive field is a factored
    position. *)
Lemma Fac_Tree_invalid : ¬ InFac DD Tree (MkKey Node 0) ∧ ¬ InFac DD Tree (MkKey Node 4).
Proof. rewrite !Fac_Tree. done. Qed.

(** ** Paths and types at paths *)

(** [paths(Tree) = {ε, (Node,1)}], as the document computes. *)
Lemma paths_Tree π : PathOf DD Tree π ↔ π = [] ∨ π = [MkKey Node 1].
Proof.
  split.
  - intros Hp. destruct π as [|κ π]; [by left|right].
    apply PathOf_cons_inv in Hp as (Hf & τj & Htf & Hp).
    apply Fac_Tree in Hf as ->. rewrite (TypeOfField_functional _ _ _ _ Htf tof_Node_1) in Hp.
    destruct π as [|κ' π']; [done|]. apply PathOf_cons_inv in Hp as (Hf' & _). by apply Fac_P in Hf'.
  - intros [-> | ->]; [constructor|]. econstructor; [by apply Fac_Tree|apply tof_Node_1|constructor].
Qed.

(** [paths(Nat) = {ε}]: self recursion contributes no path. *)
Lemma paths_Nat π : PathOf DD Nat π ↔ π = [].
Proof.
  split; [|intros ->; constructor].
  intros Hp. destruct π as [|κ π]; [done|]. apply PathOf_cons_inv in Hp as (Hf & _).
  by apply Fac_Nat in Hf.
Qed.

(** A self-recursive key does not start a path. *)
Lemma path_Node_2_invalid π : ¬ PathOf DD Tree (MkKey Node 2 :: π).
Proof. rewrite paths_Tree. by intros [?|?]. Qed.

Definition π_box_p : Path := [MkKey MkBox 1; MkKey Node 1].

(** A depth-two path through two factored fields, and the type there:
    [typeAt(Box, (MkBox,1).(Node,1)) = P]. *)
Lemma typeAt_box_p : TypeAt DD Box π_box_p P.
Proof.
  econstructor; [by apply Fac_Box; left|apply tof_MkBox_1|].
  econstructor; [by apply Fac_Tree|apply tof_Node_1|constructor].
Qed.

(** typeAt(Tree, (Node,1)) = P, the document's example. *)
Lemma typeAt_tree_p : TypeAt DD Tree [MkKey Node 1] P.
Proof. econstructor; [by apply Fac_Tree|apply tof_Node_1|constructor]. Qed.

(** ** Cursors *)

Definition cP (i : nat) : cursor := CMk i ∅.
Definition cTree (i j : nat) : cursor := CMk i {[MkKey Node 1 := cP j]}.
Definition cBox (i j k l : nat) : cursor :=
  CMk i {[MkKey MkBox 1 := cTree j k; MkKey MkBox 2 := cP l]}.

Lemma cP_IsCursor i : IsCursor DD P (cP i).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, P)).
  - intros κ. rewrite lookup_empty. split; [by intros []|by intros ?%Fac_P].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

Lemma cTree_IsCursor i j : IsCursor DD Tree (cTree i j).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, P)).
  - intros κ. rewrite Fac_Tree. destruct (decide (κ = MkKey Node 1)) as [->|Hne].
    + rewrite lookup_singleton. split; [done|by eexists].
    + rewrite lookup_singleton_ne by done. split; [by intros []|done].
  - intros κ c'. destruct (decide (κ = MkKey Node 1)) as [->|Hne]; [intros; apply tof_Node_1|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. destruct (decide (κ = MkKey Node 1)) as [->|Hne].
    + rewrite lookup_singleton. intros [= <-]. apply cP_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.

Lemma cBox_IsCursor i j k l : IsCursor DD Box (cBox i j k l).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ κ, if decide (κ = MkKey MkBox 1) then Tree else P)).
  - intros κ. rewrite Fac_Box. unfold cBox.
    destruct (decide (κ = MkKey MkBox 1)) as [->|Hne1].
    { rewrite lookup_insert. split; [by left|by eexists]. }
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = MkKey MkBox 2)) as [->|Hne2].
    { rewrite lookup_singleton. split; [by right|by eexists]. }
    rewrite lookup_singleton_ne by done. split; [by intros []|by intros [?|?]].
  - intros κ c'. unfold cBox. destruct (decide (κ = MkKey MkBox 1)) as [->|Hne1].
    { intros; apply tof_MkBox_1. }
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = MkKey MkBox 2)) as [->|Hne2]; [intros; apply tof_MkBox_2|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. unfold cBox. destruct (decide (κ = MkKey MkBox 1)) as [->|Hne1].
    { rewrite lookup_insert. intros [= <-]. apply cTree_IsCursor. }
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = MkKey MkBox 2)) as [->|Hne2].
    + rewrite lookup_singleton. intros [= <-]. apply cP_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.

(** Formation rejects a missing entry and an entry at a self-recursive key:
    a cursor of [Tree] has exactly one entry, at [(Node, 1)]. *)
Lemma not_IsCursor_missing i : ¬ IsCursor DD Tree (CMk i ∅).
Proof.
  intros Hc. pose proof (proj2 (IsCursor_dom _ _ (MkKey Node 1) Hc) (proj2 (Fac_Tree _) eq_refl))
    as [? Hl]. simpl in Hl. by rewrite lookup_empty in Hl.
Qed.

Lemma not_IsCursor_self_key i j : ¬ IsCursor DD Tree (CMk i {[MkKey Node 2 := cP j]}).
Proof.
  intros Hc. apply (proj2 Self_Node_2), (IsCursor_dom _ _ _ Hc). simpl.
  rewrite lookup_singleton. by eexists.
Qed.

(** A non-empty projection along two factored fields, and the root index
    there. *)
Lemma proj_box_p : proj (cBox 3 5 7 11) π_box_p = Some (cP 7) ∧ root_at (cBox 3 5 7 11) π_box_p = Some 7.
Proof. split; reflexivity. Qed.

(** lem:cursor-proj's composition at [π₀ = (MkBox,1)], [π₁ = (Node,1)]: the
    projection factors through the [Tree] entry. *)
Lemma proj_box_compose :
  proj (cBox 3 5 7 11) [MkKey MkBox 1] = Some (cTree 5 7) ∧
  proj (cTree 5 7) [MkKey Node 1] = Some (cP 7) ∧
  proj (cBox 3 5 7 11) ([MkKey MkBox 1] ++ [MkKey Node 1]) = Some (cP 7).
Proof.
  pose proof (lem_cursor_proj_compose Box (cBox 3 5 7 11) [MkKey MkBox 1] Tree [MkKey Node 1]
    (cBox_IsCursor 3 5 7 11)) as H.
  destruct H as (_ & _ & c0 & Hc0 & _ & c1 & τ1 & Hc1 & Happ & _).
  - econstructor; [by apply Fac_Box; left|apply tof_MkBox_1|constructor].
  - econstructor; [by apply Fac_Box; left|apply tof_MkBox_1|constructor].
  - by apply paths_Tree; right.
  - simpl in Hc0. injection Hc0 as <-. simpl in Hc1. injection Hc1 as <-. done.
Qed.

(** Replacement of the [Tree] entry of a [Box] cursor: the projection below
    the replaced key is the new entry's; the other key's projection and the
    root index are unchanged; the result is again a cursor of [Box]; and
    the whole cursor has changed. *)
Lemma replace_box :
  let c := cBox 3 5 7 11 in
  let c' := replace c (MkKey MkBox 1) (cTree 20 30) in
  IsCursor DD Box c' ∧
  proj c' π_box_p = Some (cP 30) ∧
  proj c' [MkKey MkBox 2] = proj c [MkKey MkBox 2] ∧
  root_at c' [] = Some 3 ∧ c' ≠ c.
Proof.
  intros c c'.
  destruct (lem_cursor_proj_replace Box c (MkKey MkBox 1) Tree (cTree 20 30)
    (cBox_IsCursor _ _ _ _) ltac:(by apply Fac_Box; left) tof_MkBox_1 (cTree_IsCursor _ _))
    as (Hc' & Hroot & Hother & Hhere).
  split_and!.
  - done.
  - unfold c', π_box_p. destruct (Hhere [MkKey Node 1]) as [_ ->]; [by apply paths_Tree; right|done].
  - unfold c'. destruct (Hother (MkKey MkBox 2) []) as [_ ->]; [|done|done].
    econstructor; [by apply Fac_Box; right|apply tof_MkBox_2|constructor].
  - unfold c'. rewrite Hroot. done.
  - intros Heq. apply (f_equal (λ c, proj c π_box_p)) in Heq. done.
Qed.

(** Tag advancement: the root index rises by one, projections at non-empty
    paths are unchanged, and the whole cursor has changed. *)
Lemma tag_next_box :
  let c := cBox 3 5 7 11 in
  root_at (tag_next c) [] = Some 4 ∧ proj (tag_next c) π_box_p = proj c π_box_p ∧ tag_next c ≠ c.
Proof.
  intros c. destruct (lem_cursor_proj_tag_next Box c (cBox_IsCursor _ _ _ _))
    as (_ & (i & Hi & Hi') & Hsub).
  split_and!.
  - simpl in Hi. injection Hi as <-. done.
  - apply Hsub. apply (TypeAt_PathOf _ _ _ typeAt_box_p).
  - apply tag_next_neq.
Qed.

(** ** The zero cursor *)

(** [zeroCursor(P) = ⟨0⟩] and [zeroCursor(Tree) = ⟨0⟩ (Node, 1, zeroCursor(P))],
    the document's example. *)
Lemma zero_P : IsZeroCursor DD P (cP 0).
Proof.
  apply IsZeroCursor_iff. split; [apply cP_IsCursor|]. intros π Hp.
  destruct π as [|κ π]; [done|]. apply PathOf_cons_inv in Hp as (Hf & _). by apply Fac_P in Hf.
Qed.

Lemma zero_Tree : IsZeroCursor DD Tree (cTree 0 0).
Proof.
  apply IsZeroCursor_iff. split; [apply cTree_IsCursor|].
  intros π Hp%paths_Tree. by destruct Hp as [-> | ->].
Qed.

(** A cursor of [Tree] with a non-zero entry is not the zero cursor. *)
Lemma not_zero_Tree : ¬ IsZeroCursor DD Tree (cTree 0 1).
Proof.
  intros Hz. pose proof (IsZeroCursor_root_at _ _ [MkKey Node 1] Hz) as H.
  discriminate (H ltac:(by apply paths_Tree; right)).
Qed.

(** ** Each item of [⊢data] can fail *)

(** Item 1: one constructor name in two declarations. *)
Definition DD_dup_con : Decls := [MkDataDecl P [(MkP, [])]; MkDataDecl Tree [(MkP, [])]].

Lemma DD_dup_con_not_wf : ¬ WfDecl DD_dup_con.
Proof.
  intros [[_ Hnd] _ _ _ _]. cbn in Hnd. apply NoDup_cons in Hnd as [Hn _]. set_solver.
Qed.

(** Item 2: a field type that is not declared. *)
Definition DD_incomplete : Decls := [MkDataDecl Tree [(Leaf, []); (Node, [P; Tree; Tree])]].

Lemma DD_incomplete_not_wf : ¬ WfDecl DD_incomplete.
Proof.
  intros Hwf. destruct (wf_complete _ Hwf (MkDataDecl Tree [(Leaf, []); (Node, [P; Tree; Tree])])
    Node [P; Tree; Tree] P) as (d & Hd & Hn); [set_solver..|].
  unfold DD_incomplete in Hd. list_mem Hd; simplify_eq/=.
Qed.

(** Item 3: the document's rejected declaration [Node Tree P Tree], which
    interleaves a factored field between self-recursive ones. *)
Definition DD_interleaved : Decls :=
  [MkDataDecl P [(MkP, [])]; MkDataDecl Tree [(Leaf, []); (Node, [Tree; P; Tree])]].

Lemma DD_interleaved_not_wf : ¬ WfDecl DD_interleaved.
Proof.
  intros Hwf. destruct (wf_ordered _ Hwf (MkDataDecl Tree [(Leaf, []); (Node, [Tree; P; Tree])])
    Node [Tree; P; Tree]) as (m & Hm & Hfac & Hself); [set_solver..|].
  simpl in *. destruct m as [|m].
  - by specialize (Hself 2 P ltac:(lia) eq_refl).
  - by specialize (Hfac 1 Tree ltac:(lia) ltac:(lia) eq_refl).
Qed.

(** Item 4: [A ▷ B ▷ A]. *)
Definition DD_cycle : Decls :=
  [MkDataDecl (MkTy 10) [(MkCon 10, [MkTy 11])]; MkDataDecl (MkTy 11) [(MkCon 11, [MkTy 10])]].

Lemma DD_cycle_not_wf : ¬ WfDecl DD_cycle.
Proof.
  intros Hwf. apply (wf_acyclic _ Hwf (MkTy 10)).
  apply (tc_l _ _ (MkTy 11)); [|apply tc_once].
  - exists (MkCon 10), [MkTy 11]. split_and!; [by_decide|set_solver|done].
  - exists (MkCon 11), [MkTy 10]. split_and!; [by_decide|set_solver|done].
Qed.

(** Item 5: a declaration with no constructor. *)
Definition DD_empty : Decls := [MkDataDecl (MkTy 12) []].

Lemma DD_empty_not_wf : ¬ WfDecl DD_empty.
Proof. intros Hwf. by apply (wf_inhabited _ Hwf (MkDataDecl (MkTy 12) [])); [set_solver|]. Qed.
