(** * lem:creal-wellfounded examples

    Isolated predicate examples (no configuration is claimed well formed),
    each with realization ([CReal]) proved at its own store, location map
    and constraint environment.
    - **One region of type [Tree] at [St_node]:** a predecessor edge of each
      form, and the rank rising along it ([ex_rank_tags], [ex_rank_after],
      [ex_rank_field]); chain roots, which follow [advanceField] links only
      ([ex_chainroot_field], [ex_chainroot_tags]); and a resolved location
      outside [dom C], below a binding ([ex_chainroot_outside]).
    - **A mixed-form cycle** ([advanceTags] one way, [after] the other) is
      realized by no location map at any store ([ex_mixed_cycle_rejected]).
    - **The type pitfall**, at [Examples.VWFMeta.DDx]: an [advanceField]
      entry whose annotation type [Tq] is not [TypeOfField(Ccons, 1) = Tp],
      the two having one cursor layout; realization holds, and the rank
      still rises ([ex_field_type_pitfall]).
    - **Without [⊢data]:** at [DD_cycle] neither cyclic type has a cursor,
      so cursor formation, not [⊢data], keeps the rank's path set finite
      ([ex_cycle_no_cursor]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store
  Syntax Envs Resolve Results.Resolve Traversal Results.Traversal Typing Chains Results.Chains Alloc
  Results.Alloc Results.VWFMeta Rank Results.CrealWF Dynamic Results.Dynamic
  Examples.Foundations Examples.Traversal Examples.VWFMeta.

(** ** One region of type [Tree] *)

Definition Θr : Theta := {[MkRegion 0 := Tree]}.

Notation La0 := (MkAtom 60).
Notation La1 := (MkAtom 61).
Notation La2 := (MkAtom 62).
Notation La3 := (MkAtom 63).
Definition l0 : Loc := MkLoc La0 ρ0.
Definition l1 : Loc := MkLoc La1 ρ0.
Definition l2 : Loc := MkLoc La2 ρ0.
Definition l3 : Loc := MkLoc La3 ρ0.

(** [l0] starts the value; [l1] is [l0] past its tag, [l2] past the whole
    value [Node(MkP, Leaf, Leaf)], [l3] [l0] with its [(Node,1)] entry past
    the payload. *)
Definition M_r : MEnv := {[l0 := cTree 0 0; l1 := cTree 1 0; l2 := cTree 3 1; l3 := cTree 0 1]}.
Definition C_r : CEnv :=
  {[l1 := LAdvTags l0 Node; l2 := LAfter (MkLTy Tree l0);
    l3 := LAdvField l0 Node 1 (MkLTy P (MkLoc La3 ρ1))]}.

Lemma M_r_lookup l c : M_r !! l = Some c →
  (l = l0 ∧ c = cTree 0 0) ∨ (l = l1 ∧ c = cTree 1 0) ∨ (l = l2 ∧ c = cTree 3 1) ∨ (l = l3 ∧ c = cTree 0 1).
Proof.
  unfold M_r. intros H.
  repeat (apply lookup_insert_Some in H as [[<- <-]|[_ H]]; [by eauto 10|]).
  apply lookup_singleton_Some in H as [<- <-]. by eauto 10.
Qed.

Lemma M_r_wf : MWF DD Θr M_r.
Proof.
  split.
  - intros l c H. apply M_r_lookup in H as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
      exists Tree, Tree; (split; [reflexivity|split; [constructor|apply cTree_IsCursor]]).
  - intros la lb ca cb Ha Hb Hat. apply M_r_lookup in Ha as [[-> _]|[[-> _]|[[-> _]|[-> _]]]];
      apply M_r_lookup in Hb as [[-> _]|[[-> _]|[[-> _]|[-> _]]]]; done.
Qed.

Ltac mres := eapply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].

Lemma node_VWF : VWF DD St_node ρ0 (cTree 0 0) Tree (cTree 3 1).
Proof. destruct ex_node as (Hv & Hc & _). pose proof (VWF_of_tree _ _ Hv) as H. by rewrite Hc in H. Qed.

Lemma payload_VWF : VWF DD St_node (pos_extend ρ0 [MkKey Node 1]) (cP 0) P (cP 1).
Proof.
  assert (Hv : Valid DD St_node (mkp ρ1 0)) by (apply mkp_valid; split; [by_decide|by exists 0]).
  by apply VWF_of_tree in Hv.
Qed.

Lemma C_r_real : CReal DD Θr St_node C_r M_r.
Proof.
  intros l le H. unfold C_r in H.
  apply lookup_insert_Some in H as [[<- <-]|[_ H]].
  - eapply Real_Tags; [reflexivity|mres|mres|reflexivity].
  - apply lookup_insert_Some in H as [[<- <-]|[_ H]].
    + eapply Real_After; [reflexivity|mres|mres|apply node_VWF].
    + apply lookup_singleton_Some in H as [<- <-].
      eapply Real_Field; [reflexivity|mres|mres|reflexivity|apply payload_VWF|reflexivity].
Qed.

Lemma tyat_r : TyAt DD Θr ρ0 Tree.
Proof. exists Tree. split; [reflexivity|constructor]. Qed.

Lemma res0 : MRes DD Θr M_r l0 (cTree 0 0).
Proof. mres. Qed.

(** [advanceTags]: [⟨0⟩ (Node,1, ⟨0⟩)] to [⟨1⟩ (Node,1, ⟨0⟩)], rank [0] to [1]. *)
Example ex_rank_tags :
  Pred C_r l0 l1 ∧ path_rank DD Tree (cTree 0 0) < path_rank DD Tree (cTree 1 0) ∧
  path_rank DD Tree (cTree 0 0) = 0 ∧ path_rank DD Tree (cTree 1 0) = 1.
Proof.
  assert (Hp : Pred C_r l0 l1) by (split; [done|left; by exists Node]).
  split_and!; [done| |reflexivity|reflexivity].
  apply (creal_rank_lt (DD := DD) (Θ := Θr) St_node C_r M_r l0 l1); [apply DD_wf|apply M_r_wf|by_decide|apply C_r_real|done|apply tyat_r|apply res0|mres].
Qed.

(** [after]: the whole value, rank [0] to [4]. *)
Example ex_rank_after :
  Pred C_r l0 l2 ∧ path_rank DD Tree (cTree 0 0) < path_rank DD Tree (cTree 3 1) ∧ path_rank DD Tree (cTree 3 1) = 4.
Proof.
  assert (Hp : Pred C_r l0 l2) by (split; [done|right; left; by exists Tree]).
  split_and!; [done| |reflexivity].
  apply (creal_rank_lt (DD := DD) (Θ := Θr) St_node C_r M_r l0 l2); [apply DD_wf|apply M_r_wf|by_decide|apply C_r_real|done|apply tyat_r|apply res0|mres].
Qed.

(** [advanceField]: the root index stays, the [(Node,1)] entry advances;
    rank [0] to [1]. *)
Example ex_rank_field :
  Pred C_r l0 l3 ∧ path_rank DD Tree (cTree 0 0) < path_rank DD Tree (cTree 0 1) ∧ path_rank DD Tree (cTree 0 1) = 1.
Proof.
  assert (Hp : Pred C_r l0 l3) by (split; [done|right; right; by exists Node, 1, (MkLTy P (MkLoc La3 ρ1))]).
  split_and!; [done| |reflexivity].
  apply (creal_rank_lt (DD := DD) (Θ := Θr) St_node C_r M_r l0 l3); [apply DD_wf|apply M_r_wf|by_decide|apply C_r_real|done|apply tyat_r|apply res0|mres].
Qed.

(** Chain roots follow [advanceField] links only, from the key back to the
    location its entry names: [l3]'s root is [l0]; [l1], an [advanceTags]
    successor of [l0], is its own root. *)
Example ex_chainroot_field : ChainRoot C_r l3 l0 ∧ ∀ r, ChainRoot C_r l3 r → r = l0.
Proof.
  assert (H : ChainRoot C_r l3 l0).
  { eapply CR_step; [reflexivity|reflexivity|]. apply CR_base. intros (l' & K & j & t & Hl). discriminate Hl. }
  split; [done|]. intros r Hr. by apply (creal_chainroot_unique C_r l3).
Qed.

Example ex_chainroot_tags : Pred C_r l0 l1 ∧ ChainRoot C_r l1 l1 ∧ ∀ r, ChainRoot C_r l1 r → r = l1.
Proof.
  assert (H : ChainRoot C_r l1 l1) by (apply CR_base; intros (l' & K & j & t & Hl); discriminate Hl).
  split_and!; [by apply ex_rank_tags|done|]. intros r Hr. by apply (creal_chainroot_unique C_r l1).
Qed.

(** A location outside [dom C], resolved below [l0]'s binding at
    [ρ0.(Node,1)]: lem:creal-wellfounded gives it a chain root, itself. *)
Definition x_out : Loc := MkLoc La0 ρ1.

Example ex_chainroot_outside :
  MDef DD Θr M_r x_out ∧ C_r !! x_out = None ∧ (∃ r, ChainRoot C_r x_out r) ∧ ∀ r, ChainRoot C_r x_out r → r = x_out.
Proof.
  assert (Hd : MDef DD Θr M_r x_out).
  { exists (cP 0), [], [MkKey Node 1], Tree, Tree, (cTree 0 0).
    split_and!; [reflexivity|reflexivity|reflexivity|constructor|apply paths_Tree; by right|reflexivity]. }
  assert (HC : C_r !! x_out = None) by reflexivity.
  split_and!; [done|done| |].
  - apply (creal_chainroot_total (DD := DD) (Θ := Θr) St_node C_r M_r); [apply M_r_wf|by_decide|apply C_r_real|done].
  - intros r Hr. apply (creal_chainroot_unique C_r x_out); [done|]. apply CR_base. intros (l' & K & j & t & Hl).
    by rewrite HC in Hl.
Qed.

(** ** A mixed-form cycle *)

Definition la : Loc := MkLoc (MkAtom 70) ρ0.
Definition lb : Loc := MkLoc (MkAtom 71) ρ0.

(** [la] is [lb] past a tag, and [lb] is a whole value past [la]. *)
Definition C_cyc : CEnv := {[la := LAdvTags lb Node; lb := LAfter (MkLTy Tree la)]}.

(** The cycle exists as recorded edges, and no location map realizes it at
    any write-once store. *)
Example ex_mixed_cycle_rejected :
  tc (Pred C_cyc) la la ∧ ∀ S M, MWF DD Θr M → WriteOnce S → ¬ CReal DD Θr S C_cyc M.
Proof.
  assert (Hab : Pred C_cyc la lb) by (split; [done|right; left; by exists Tree]).
  assert (Hba : Pred C_cyc lb la) by (split; [done|left; by exists Node]).
  assert (Htc : tc (Pred C_cyc) la la) by (eapply tc_l; [exact Hab|by apply tc_once]).
  split; [done|]. intros S M HM Hwo Hcr. by apply (creal_acyclic (DD := DD) (Θ := Θr) S C_cyc M la HM Hwo Hcr).
Qed.

(** ** The type pitfall *)

Definition Θx : Theta := {[MkRegion 0 := Tl]}.
Definition lp : Loc := MkLoc (MkAtom 80) ρ0.
Definition lk : Loc := MkLoc (MkAtom 81) ρ0.
Definition l0q : Loc := MkLoc (MkAtom 82) ρc.

(** [lk] is [lp] with its [(Ccons, 1)] entry advanced past a value read at
    [Tq]: the cell [ρ0.(Ccons,1)[0]] holds [Cq]. The field's declared type is
    [Tp]. *)
Definition S_q : Store := [(MkAddr ρc 0, Cq)].
Definition M_q : MEnv := {[lp := cl 0 0; lk := cl 0 1]}.
Definition C_q : CEnv := {[lk := LAdvField lp Ccons 1 (MkLTy Tq l0q)]}.

Lemma M_q_lookup l c : M_q !! l = Some c → (l = lp ∧ c = cl 0 0) ∨ (l = lk ∧ c = cl 0 1).
Proof.
  unfold M_q. intros H. apply lookup_insert_Some in H as [[<- <-]|[_ H]]; [by left|].
  apply lookup_singleton_Some in H as [<- <-]. by right.
Qed.

Lemma M_q_wf : MWF DDx Θx M_q.
Proof.
  split.
  - intros l c H. apply M_q_lookup in H as [[-> ->]|[-> ->]];
      exists Tl, Tl; (split; [reflexivity|split; [constructor|apply cl_IsCursor]]).
  - intros l1' l2' c1 c2 H1 H2 Hat. apply M_q_lookup in H1 as [[-> _]|[-> _]];
      apply M_q_lookup in H2 as [[-> _]|[-> _]]; done.
Qed.

Lemma q_VWF : VWF DDx S_q (pos_extend ρ0 [κc]) (CMk 0 ∅) Tq (CMk 1 ∅).
Proof.
  assert (Hv : Valid DDx S_q (cq_t ρc 0)).
  { constructor; [|reflexivity|by intros ? ?%not_elem_of_nil].
    split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
      try reflexivity; try by_decide.
    - split; [by_decide|by exists 0].
    - intros [|j] dj gj Hd Hg; discriminate.
    - intros dm Hd. injection Hd as <-. reflexivity.
    - apply cq_IsCursor.
    - apply cq_IsCursor. }
  by apply VWF_of_tree in Hv.
Qed.

Ltac mresx := eapply (MRes_at _ _ _ _ _ Tl Tl); [reflexivity|reflexivity|constructor].

Lemma C_q_real : CReal DDx Θx S_q C_q M_q.
Proof.
  intros l le H. unfold C_q in H. apply lookup_singleton_Some in H as [<- <-].
  eapply Real_Field; [reflexivity|mresx|mresx|reflexivity|apply q_VWF|reflexivity].
Qed.

(** One cursor, [⟨1⟩], inhabits the layouts of both [Tp] and [Tq], which are
    distinct; the annotation is [Tq], not [TypeOfField(Ccons, 1) = Tp], and
    [Tq] is not the type at [(Ccons,1)]. Realization holds, and the rank
    rises all the same: the comparison is made on the entry's own paths. *)
Example ex_field_type_pitfall :
  TypeOfField DDx Ccons 1 Tp ∧ Tq ≠ Tp ∧ IsCursor DDx Tp (CMk 1 ∅) ∧ IsCursor DDx Tq (CMk 1 ∅) ∧
  ¬ TypeAt DDx Tl [κc] Tq ∧
  CReal DDx Θx S_q C_q M_q ∧ path_rank DDx Tl (cl 0 0) < path_rank DDx Tl (cl 0 1).
Proof.
  assert (Hp : Pred C_q lp lk) by (split; [done|right; right; by exists Ccons, 1, (MkLTy Tq l0q)]).
  split_and!; [apply tof_Ccons_1|done|apply cp_IsCursor|apply cq_IsCursor| |apply C_q_real|].
  - intros Ht. apply TypeAt_cons_inv in Ht as (_ & τj & Htf & Ht). apply TypeAt_nil_inv in Ht as <-.
    by pose proof (TypeOfField_functional _ _ _ _ Htf tof_Ccons_1).
  - apply (creal_rank_lt (DD := DDx) (Θ := Θx) S_q C_q M_q lp lk); [apply DDx_wf|apply M_q_wf|by_decide|apply C_q_real|done| |mresx|mresx].
    exists Tl. split; [reflexivity|constructor].
Qed.

(** ** Without [⊢data] *)

(** [Examples.Foundations.DD_cycle] ([A ▷ B ▷ A]) is not [⊢data]. Cursor
    formation alone excludes its cyclic types: neither has a cursor, so no
    well-formed [M] binds a location of either type, and
    lem:creal-wellfounded reads no acyclicity of [▷]
    ([IsCursor_paths_finite]). *)
Lemma cycle_no_cursor τ c : IsCursor DD_cycle τ c → τ ≠ MkTy 10 ∧ τ ≠ MkTy 11.
Proof.
  induction 1 as [τ i s fty Hdom Hty Hsub IH].
  assert (Hf10 : InFac DD_cycle (MkTy 10) (MkKey (MkCon 10) 1)).
  { exists [MkTy 11], (MkTy 11). split_and!; [|done|done|done].
    exists (MkDataDecl (MkTy 10) [(MkCon 10, [MkTy 11])]). split_and!; [set_solver|done|set_solver]. }
  assert (Hf11 : InFac DD_cycle (MkTy 11) (MkKey (MkCon 11) 1)).
  { exists [MkTy 10], (MkTy 10). split_and!; [|done|done|done].
    exists (MkDataDecl (MkTy 11) [(MkCon 11, [MkTy 10])]). split_and!; [set_solver|done|set_solver]. }
  assert (Ht10 : TypeOfField DD_cycle (MkCon 10) 1 (MkTy 11)) by by_decide.
  assert (Ht11 : TypeOfField DD_cycle (MkCon 11) 1 (MkTy 10)) by by_decide.
  split; intros ->.
  - destruct (proj2 (Hdom _) Hf10) as [c' Hs]. destruct (IH _ _ Hs) as [_ H]. apply H.
    exact (TypeOfField_functional _ _ _ _ (Hty _ _ Hs) Ht10).
  - destruct (proj2 (Hdom _) Hf11) as [c' Hs]. destruct (IH _ _ Hs) as [H _]. apply H.
    exact (TypeOfField_functional _ _ _ _ (Hty _ _ Hs) Ht11).
Qed.

Example ex_cycle_no_cursor :
  ¬ WfDecl DD_cycle ∧ ∀ c, ¬ IsCursor DD_cycle (MkTy 10) c ∧ ¬ IsCursor DD_cycle (MkTy 11) c.
Proof.
  split; [apply DD_cycle_not_wf|]. intros c. split; intros H; by apply cycle_no_cursor in H as [? ?].
Qed.
