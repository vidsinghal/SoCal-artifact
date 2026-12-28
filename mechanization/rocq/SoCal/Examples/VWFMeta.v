(** * Traversal metatheory examples

    Isolated traversal examples: each is a derivation of the traversal
    judgment, checked by [Valid] or [VWF]; no configuration is claimed.
    - **At the declarations of [Examples.Foundations]:** inversion of
      [Node(MkP, Leaf, Leaf)] ([ex_inv_node]); a nullary traversal and its
      unchanged carried sub-cursor ([ex_forward_leaf],
      [ex_carried_unchanged]); self recursion ([ex_forward_nat],
      [ex_interval_nat]); interval coverage across two self-recursive
      children at one position ([ex_interval_node]); nested factoring,
      decomposition's witness two levels down ([ex_decomp_box_nested]); and
      the root-index caveat ([ex_root_index_not_enough]).
    - **At new declarations [DDx]**
      ([Tp = Cp], [Tq = Cq], [Tl = Cnil | Ccons Tp | Ctwo Tl Tl]): a change
      at [(Ccons,1)] first arising in the second self-recursive child of a
      [Ctwo] node ([ex_decomp_later_child]). [Tp] and [Tq] are distinct
      names with the same cursor layout; [Examples.CrealWF] uses them for
      the type-equality pitfall. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Traversal Results.Cursor Results.Store Layout Results.Layout
  Results.Traversal Results.VWFMeta Examples.Foundations Examples.Traversal.

(** ** At the declarations of [Examples.Foundations] *)

(** Inversion of [Node(MkP, Leaf, Leaf)] from [⟨0⟩ (Node,1, ⟨0⟩)]: the tag
    is [Node], its field vector [P Tree Tree]; the factored premise reads
    the cursor's own [(Node,1)] entry [⟨0⟩]; the two self-recursive premises
    thread [f_0 = tagNext(d_1)] to [f_2 = c']. *)
Example ex_inv_node :
  0 ∈ written_at St_node ρ0 ∧
  ∃ (d g f : nat → cursor),
    d 0 = cTree 0 0 ∧ cur_sub (d 0) !! MkKey Node 1 = Some (cP 0) ∧
    VWF DD St_node ρ1 (cP 0) P (g 1) ∧ d 1 = replace (d 0) (MkKey Node 1) (g 1) ∧
    f 0 = tag_next (d 1) ∧ VWF DD St_node ρ0 (f 0) Tree (f 1) ∧ VWF DD St_node ρ0 (f 1) Tree (f 2) ∧
    f 2 = cTree 3 1.
Proof.
  destruct ex_node as (Hv & Hc & _). pose proof (VWF_of_tree _ _ Hv) as H. rewrite Hc in H. simpl in H.
  destruct (lem_vwf_inv St_node ρ0 0 {[MkKey Node 1 := cP 0]} Tree (cTree 3 1) DD_wf ltac:(by_decide) H)
    as (Hw & K & τs & d & g & f & Htag & HK & Hctor & Hτs & Hd0 & Hfac & _ & Hf0 & Hself & Hend).
  assert (Node = K) as <- by (apply HK; split; [by_decide|by exists 3]).
  assert ([P; Tree; Tree] = τs) as <- by (apply Hτs, InCtors_Node).
  assert (Hm : num_factored [P; Tree; Tree] Tree = 1) by reflexivity. rewrite Hm in Hf0, Hfac, Hself, Hend.
  simpl in Hself, Hend.
  destruct (Hfac 1 ltac:(lia) ltac:(lia)) as (cj & τj & Hcf & Hcd & Hτj & Hw1 & Hd1).
  simpl in Hcf, Hτj. rewrite lookup_singleton in Hcf. injection Hcf as <-. injection Hτj as <-.
  simpl in Hd1, Hcd. split; [done|]. exists d, g, f. split_and!; try done.
  - apply (Hself 1); lia.
  - apply (Hself 2); lia.
Qed.

(** A nullary traversal moves its root index only: [⟨0⟩ (Node,1, ⟨0⟩)] to
    [⟨1⟩ (Node,1, ⟨0⟩)], forward in [CurLe], the [(Node,1)] index unchanged. *)
Example ex_forward_leaf :
  CurLe (cTree 0 0) (cTree 1 0) ∧ root_at (cTree 1 0) [MkKey Node 1] = root_at (cTree 0 0) [MkKey Node 1].
Proof.
  destruct ex_leaf as (Hv & Hc & _). pose proof (VWF_of_tree _ _ Hv) as H. rewrite Hc in H.
  split; [apply (vwf_curle _ _ _ _ _ H)|done].
Qed.

(** Decomposition's case 1 at the carried [(Node,1)] entry of the nullary
    [Leaf]: the whole sub-cursor is unchanged, and case 2 fails. *)
Example ex_carried_unchanged :
  proj (cTree 1 0) [MkKey Node 1] = proj (cTree 0 0) [MkKey Node 1] ∧
  ¬ DecUse (DD := DD) (leaf ρ0 0 0) ρ0 (cTree 0 0) Tree (cTree 1 0) [MkKey Node 1].
Proof.
  destruct ex_leaf as (Hv & Hc & _).
  destruct (lem_vwf_decomp St_leaf _ _ _ _ _ [MkKey Node 1] DD_wf ltac:(by_decide) Hv Hc
    ltac:(apply paths_Tree; by right)) as [_ Hx].
  split; [done|]. intros Hdu. by apply Hx.
Qed.

(** Self recursion, [Succ (Succ Zero)] from [⟨0⟩]: strictly forward at [ε],
    and every index of [[0, 3)] written at [ρ0]. *)
Example ex_forward_nat :
  ∃ i i', root_at (CMk 0 ∅) [] = Some i ∧ root_at (CMk 3 ∅) [] = Some i' ∧ i < i'.
Proof.
  destruct ex_nat as (Hv & Hc & _). pose proof (VWF_of_tree _ _ Hv) as H. rewrite Hc in H.
  apply (lem_vwf_forward St_nat _ _ _ _ ltac:(by_decide) H).
Qed.

Example ex_interval_nat : ∀ x, x < 3 → x ∈ written_at St_nat ρ0.
Proof.
  destruct ex_nat as (Hv & Hc & _). pose proof (VWF_of_tree _ _ Hv) as H. rewrite Hc in H.
  intros x Hx. apply (lem_vwf_interval St_nat _ _ _ _ ltac:(by_decide) H 0 3 eq_refl eq_refl); lia.
Qed.

(** Interval coverage across two self-recursive children at one position:
    [Node(MkP, Leaf, Leaf)] covers [ρ0[0]] (its own tag) and [ρ0[1]],
    [ρ0[2]] (the two [Leaf] children), not the payload at [ρ0.(Node,1)]. *)
Example ex_interval_node : ∀ x, x < 3 → x ∈ written_at St_node ρ0.
Proof.
  destruct ex_node as (Hv & Hc & _). pose proof (VWF_of_tree _ _ Hv) as H. rewrite Hc in H.
  intros x Hx. apply (lem_vwf_interval St_node _ _ _ _ ltac:(by_decide) H 0 3 eq_refl eq_refl); lia.
Qed.

(** Nested factoring: at [(MkBox,1).(Node,1)] of [MkBox(Node(MkP, Leaf,
    Leaf), MkP)], the witness is the [MkP] node at address [[0; 0]] (the
    box's first child, then the node's first), at [ρ0.(MkBox,1).(Node,1)],
    of type [P], starting at the original projection [⟨0⟩]. *)
Example ex_decomp_box_nested :
  DecUse (DD := DD) box_t ρ0 (cBox 0 0 0 0) Box (cBox 1 3 1 1) π_box_p ∧
  occ box_t [0; 0] = Some (mkp (pos_child ρB1 (MkKey Node 1)) 0) ∧
  proj (cBox 1 3 1 1) π_box_p ≠ proj (cBox 0 0 0 0) π_box_p.
Proof.
  assert (Hdu : DecUse (DD := DD) box_t ρ0 (cBox 0 0 0 0) Box (cBox 1 3 1 1) π_box_p).
  { exists [0; 0], (mkp (pos_child ρB1 (MkKey Node 1)) 0).
    split_and!; [reflexivity|reflexivity|exact typeAt_box_p|reflexivity|]. exists 0, 1; split_and!; [reflexivity|reflexivity|lia]. }
  split_and!; [done|reflexivity|]. by apply (DecUse_not_eq _ _ _ _ _ _ Hdu).
Qed.

(** The theorem at the same derivation and path: case 2, and only case 2. *)
Example ex_decomp_box_nested_thm :
  (proj (cBox 1 3 1 1) π_box_p = proj (cBox 0 0 0 0) π_box_p ∨
   DecUse (DD := DD) box_t ρ0 (cBox 0 0 0 0) Box (cBox 1 3 1 1) π_box_p) ∧
  proj (cBox 1 3 1 1) π_box_p ≠ proj (cBox 0 0 0 0) π_box_p.
Proof.
  destruct ex_box as (Hv & Hc & _).
  destruct (lem_vwf_decomp St_box box_t ρ0 _ _ _ π_box_p DD_wf ltac:(by_decide) Hv Hc
    ltac:(eapply TypeAt_PathOf; exact typeAt_box_p)) as [H _].
  split; [done|]. by destruct ex_decomp_box_nested as (_ & _ & ?).
Qed.

(** The caveat: two cursors may agree at a path's root index and differ
    below it. *)
Example ex_root_index_not_enough :
  root_at (cTree 3 0) [] = root_at (cTree 3 1) [] ∧ proj (cTree 3 0) [] ≠ proj (cTree 3 1) [].
Proof.
  split; [done|]. intros H.
  apply (f_equal (λ o, match o with Some c => cur_sub c !! MkKey Node 1 | None => None end)) in H.
  cbn [proj cTree cur_sub] in H. rewrite !lookup_singleton in H. unfold cP in H. congruence.
Qed.

(** ** A change first arising in a later self-recursive child *)

Notation Tp := (MkTy 20).
Notation Tq := (MkTy 21).
Notation Tl := (MkTy 22).
Notation Cp := (MkCon 20).
Notation Cq := (MkCon 21).
Notation Cnil := (MkCon 22).
Notation Ccons := (MkCon 23).
Notation Ctwo := (MkCon 24).

(** [data Tp = Cp], [data Tq = Cq], [data Tl = Cnil | Ccons Tp | Ctwo Tl Tl]. *)
Definition DDx : Decls := [
  MkDataDecl Tp [(Cp, [])];
  MkDataDecl Tq [(Cq, [])];
  MkDataDecl Tl [(Cnil, []); (Ccons, [Tp]); (Ctwo, [Tl; Tl])]
].

Ltac ctors_invx H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [DDx] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Definition rankx (τ : Ty) : nat := match ty_id τ with 22 => 1 | _ => 0 end.

Lemma DDx_Packs τ τ' : Packs DDx τ τ' → rankx τ' < rankx τ.
Proof.
  intros (K & τs & Hc & Hin & Hne). ctors_invx Hc; list_mem Hin; simplify_eq/=;
    unfold rankx; cbn; lia || by destruct Hne.
Qed.

Theorem DDx_wf : WfDecl DDx.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [DDx] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [DDx] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 0.
    + ordered 0.
    + ordered 1.
    + ordered 0.
  - apply (Packs_acyclic_of_rank rankx), DDx_Packs.
  - intros d Hd. cbv delta [DDx] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Definition κc : Key := MkKey Ccons 1.

Lemma tof_Ccons_1 : TypeOfField DDx Ccons 1 Tp.
Proof. apply (TypeOfField_of_InCtors Tl _ [Tp]); [apply DDx_wf| |lia|done]. by_decide. Qed.

Lemma Fac_Tl κ : InFac DDx Tl κ ↔ κ = κc.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    ctors_invx Hc; destruct j as [|[|[|j]]]; simplify_eq/=; done || lia.
  - intros ->. exists [Tp], Tp. split_and!; [by_decide|done|done|done].
Qed.

Lemma Fac_nullary τ K κ : InCtors DDx τ K [] → (∀ K' τs, InCtors DDx τ K' τs → K' = K) → ¬ InFac DDx τ κ.
Proof.
  intros Hc Hu (τs & τj & Hc' & Hj & Hl & Hne). pose proof (Hu _ _ Hc') as HK. rewrite HK in Hc'.
  destruct (InCtors_unique _ _ _ _ _ (wf_names_unique _ DDx_wf) Hc Hc') as [_ <-].
  by rewrite lookup_nil in Hl.
Qed.

Lemma Fac_Tp κ : ¬ InFac DDx Tp κ.
Proof.
  apply (Fac_nullary Tp Cp); [by_decide|]. intros K' τs Hc. ctors_invx Hc. done.
Qed.

Lemma Fac_Tq κ : ¬ InFac DDx Tq κ.
Proof.
  apply (Fac_nullary Tq Cq); [by_decide|]. intros K' τs Hc. ctors_invx Hc. done.
Qed.

Lemma leafx_IsCursor τ i : (∀ κ, ¬ InFac DDx τ κ) → IsCursor DDx τ (CMk i ∅).
Proof.
  intros Hf. apply (IsCursor_mk _ _ _ _ (λ _, τ)).
  - intros κ. rewrite lookup_empty. split; [by intros []|by intros ?%Hf].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

Lemma cp_IsCursor i : IsCursor DDx Tp (CMk i ∅).
Proof. apply leafx_IsCursor, Fac_Tp. Qed.
Lemma cq_IsCursor i : IsCursor DDx Tq (CMk i ∅).
Proof. apply leafx_IsCursor, Fac_Tq. Qed.

(** A cursor of [Tl]: the root index and the [(Ccons,1)] entry. *)
Definition cl (i j : nat) : cursor := CMk i {[κc := CMk j ∅]}.

Lemma cl_IsCursor i j : IsCursor DDx Tl (cl i j).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, Tp)).
  - intros κ. rewrite Fac_Tl. destruct (decide (κ = κc)) as [->|Hne].
    + rewrite lookup_singleton. split; [done|by eexists].
    + rewrite lookup_singleton_ne by done. split; [by intros []|done].
  - intros κ c'. destruct (decide (κ = κc)) as [->|Hne]; [intros; apply tof_Ccons_1|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. destruct (decide (κ = κc)) as [->|Hne].
    + rewrite lookup_singleton. intros [= <-]. apply cp_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.

Definition ρc : Pos := pos_child ρ0 κc.

Definition cp_t (ρ : Pos) (i : nat) : vtree := VNode (VInst ρ i ∅ Tp Cp [] 0 0 0 [CMk i ∅] [] [CMk (S i) ∅]) [].
Definition cq_t (ρ : Pos) (i : nat) : vtree := VNode (VInst ρ i ∅ Tq Cq [] 0 0 0 [CMk i ∅] [] [CMk (S i) ∅]) [].
Definition nil_t (ρ : Pos) (i j : nat) : vtree :=
  VNode (VInst ρ i {[κc := CMk j ∅]} Tl Cnil [] 0 0 0 [cl i j] [] [cl (S i) j]) [].
Definition cons_t (ρ : Pos) (i j : nat) : vtree :=
  VNode (VInst ρ i {[κc := CMk j ∅]} Tl Ccons [Tp] 1 1 0 [cl i j; cl i (S j)] [CMk (S j) ∅] [cl (S i) (S j)])
    [cp_t (pos_child ρ κc) j].

(** [Ctwo(Cnil, Ccons(Cp))] at [ρ0] from [⟨0⟩ (Ccons,1, ⟨0⟩)]: the first
    self-recursive child [Cnil] carries the [(Ccons,1)] entry; the second,
    [Ccons(Cp)], advances it. *)
Definition tx : vtree :=
  VNode (VInst ρ0 0 {[κc := CMk 0 ∅]} Tl Ctwo [Tl; Tl] 2 0 2 [cl 0 0] [] [cl 1 0; cl 2 0; cl 3 1])
    [nil_t ρ0 1 0; cons_t ρ0 2 0].

Definition St_x : Store := [(MkAddr ρc 0, Cp); (MkAddr ρ0 1, Cnil); (MkAddr ρ0 2, Ccons); (MkAddr ρ0 0, Ctwo)].

Ltac solve_instokx :=
  split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
  first
    [ assumption
    | by_decide
    | reflexivity
    | (intros j0 dj gj Hd Hg; destruct j0 as [|[|[|j0]]]; cbn in Hd, Hg; simplify_eq; reflexivity)
    | (intros dm Hd; cbn in Hd; simplify_eq; reflexivity)
    | apply cp_IsCursor | apply cq_IsCursor | apply cl_IsCursor
    | idtac ].

Lemma ex_tx :
  Valid DDx St_x tx ∧ vconcl tx = VJ ρ0 (cl 0 0) Tl (cl 3 1).
Proof.
  assert (T0 : TagAt St_x ρ0 0 Ctwo) by (split; [by_decide|by exists 3]).
  assert (T1 : TagAt St_x ρ0 1 Cnil) by (split; [by_decide|by exists 1]).
  assert (T2 : TagAt St_x ρ0 2 Ccons) by (split; [by_decide|by exists 2]).
  assert (Tc : TagAt St_x (pos_child ρ0 κc) 0 Cp) by (split; [by_decide|by exists 0]).
  split; [|reflexivity].
  constructor; [solve_instokx|reflexivity|]. intros t Ht. list_mem Ht; subst.
  - constructor; [solve_instokx|reflexivity|by intros ? ?%not_elem_of_nil].
  - constructor; [solve_instokx|reflexivity|]. intros t Ht. list_mem Ht; subst.
    constructor; [solve_instokx|reflexivity|by intros ? ?%not_elem_of_nil].
Qed.

(** The change at [(Ccons,1)] first arises in the second self-recursive
    child (address [1], the [Ccons] node, then its factored child [0]). The
    first child carries the projection unchanged and holds no node at
    [ρ0.(Ccons,1)]; the witness starts at the original projection [⟨0⟩]. *)
Example ex_decomp_later_child :
  DecUse (DD := DDx) tx ρ0 (cl 0 0) Tl (cl 3 1) [κc] ∧
  occ tx [1; 0] = Some (cp_t ρc 0) ∧
  vj_in (vconcl (cp_t ρc 0)) = CMk 0 ∅ ∧ proj (cl 0 0) [κc] = Some (CMk 0 ∅) ∧
  proj (vj_out (vconcl (nil_t ρ0 1 0))) [κc] = proj (cl 0 0) [κc] ∧
  (∀ a t', occ (nil_t ρ0 1 0) a = Some t' → vj_pos (vconcl t') ≠ ρc).
Proof.
  split_and!; [|reflexivity|reflexivity|reflexivity|reflexivity|].
  - exists [1; 0], (cp_t ρc 0). split_and!; [reflexivity|reflexivity| |reflexivity|exists 0, 1; split_and!; [reflexivity|reflexivity|lia]].
    econstructor; [by apply Fac_Tl|apply tof_Ccons_1|constructor].
  - intros [|i a] t' Ho; simpl in Ho; [|discriminate Ho].
    injection Ho as <-. simpl. unfold ρc, pos_child, pos_extend. simpl. intros [=].
Qed.

(** The theorem returns case 2 there, and only case 2. *)
Example ex_decomp_later_child_thm :
  (proj (cl 3 1) [κc] = proj (cl 0 0) [κc] ∨ DecUse (DD := DDx) tx ρ0 (cl 0 0) Tl (cl 3 1) [κc]) ∧
  proj (cl 3 1) [κc] ≠ proj (cl 0 0) [κc].
Proof.
  destruct ex_tx as [Hv Hc].
  destruct (lem_vwf_decomp St_x tx ρ0 (cl 0 0) Tl (cl 3 1) [κc] DDx_wf ltac:(by_decide) Hv Hc
    ltac:(econstructor; [by apply Fac_Tl|apply tof_Ccons_1|constructor])) as [H _].
  split; [done|]. simpl. intros [=].
Qed.
