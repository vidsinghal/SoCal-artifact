(** * Allocation, realization and frontier examples

    - **Admitted program:** [ex_boot_factored_path], at Examples.Admission's
      [prog_node] and its witness.
    - **Predicate examples** (no derivation, no execution), at the store
      [St_node] holding [Node(MkP, Leaf, Leaf)] at region 0 of type [Tree]
      (Examples.Traversal, Examples.Dynamic): everything else. Negative
      facts are proved. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv Chains Typing Results.Typing
  Dynamic Results.Dynamic Admission Results.Admission Coherent Results.InitPrereq Alloc Results.Alloc Results.AllocInit
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.Dynamic.

Notation κ1 := (MkKey Node 1).
Notation Lr := (MkAtom 80).
Notation L1' := (MkAtom 81).
Notation L2' := (MkAtom 82).

(** A binding at a root resolves at every path of the region's type below
    it, to the cursor's projection there. *)
Lemma MRes_below Θ M L R π c τR c' :
  M !! MkLoc L (MkPos R []) = Some c → Θ !! R = Some τR → PathOf DD τR π → proj c π = Some c' →
  MRes DD Θ M (MkLoc L (MkPos R π)) c'.
Proof. intros HM HΘ Hp Hc. exists [], π, τR, τR, c. simpl. split_and!; [done|done|done|constructor|done|done]. Qed.

Lemma no_traversal_unwritten S ρ c τ : cur_idx c ∉ written_at S ρ → ¬ ∃ c', VWF DD S ρ c τ c'.
Proof. intros Hn (c' & Hv). apply Hn. by eapply VWF_root_written. Qed.

(** ** An admitted program: the bootstrap's factored path *)

(** At [prog_node]'s witness, the factored path [(Node,1)] of [Tree] has its
    pending allocation entry [Lb^{Rb.(Node,1)}], whose frontier is the
    payload's zero cursor [⟨0⟩]. *)
Example ex_boot_factored_path :
  ∃ A0 N0, AllocWF DD Θb [] (init_menv DD bN) A0 N0 ∧ MkLoc Lb pRN ∈ N0 ∧
    Front DD Θb [] (init_menv DD bN) N0 (MkLoc Lb pRN) (cP 0) ∧
    Observe DD Θb A0 Rb [κ1] (OLoc (MkLoc Lb pRN)).
Proof.
  pose proof ex_admitted_node as Ha.
  destruct (init_main _ _ _ _ _ _ Ha) as (ks & k & A0 & N0 & Oc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & HN).
  exists A0, N0. split_and!.
  - exact (init_allocwf _ _ _ _ _ _ Ha A0 N0 HA HN).
  - by destruct (init_front_entry _ _ _ _ _ _ Ha N0 [κ1] HN PathOf_Tree_N1) as [? _].
  - destruct (init_front_entry _ _ _ _ _ _ Ha N0 [κ1] HN PathOf_Tree_N1) as (_ & c & Hc & Hf & _).
    change (zero_cursor DD Tree) with (cTree 0 0) in Hc. simpl in Hc. injection Hc as <-. exact Hf.
  - destruct HA as (τR & HL & HA). apply (Observe_proper _ _ _ _ _ HA). unfold Θb in HL. injection HL as <-.
    exists Tree. split_and!; [done|apply PathOf_Tree_N1|]. right. eexists _, Lb. split_and!; [done| |done].
    unfold fam_const. rewrite decide_True; [done|apply PathOf_Tree_N1].
Qed.

(** ** An allocated, unwritten position: [MaxIdx = -1] *)

(** A store holding a [Leaf] at [ρ0] only: [ρ1 = ρ0.(Node,1)] is allocated
    (the map's [Ls0^{ρ0}] reaches it), but nothing is written there. *)
Definition S_leaf : Store := [(MkAddr ρ0 0, Leaf)].

Example ex_unwritten_allocated :
  AllocPos DD Θ_n M_n ρ1 ∧ written_at S_leaf ρ1 = ∅ ∧ max_idx S_leaf ρ1 = (-1)%Z ∧ max_idx S_leaf ρ0 = 0%Z.
Proof.
  split_and!; [|reflexivity|reflexivity|reflexivity].
  exists Ls0, (cP 0). apply (MRes_below _ _ _ _ _ (cTree 0 0) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity].
Qed.

(** ** Frontier and boundary cases at [St_node] *)

(** Pending: the frontier is the resolved starting cursor. *)
Example ex_front_pending : Front DD Θ_n St_node M_n {[ls0]} ls0 (cTree 0 0).
Proof. apply Front_pending; [set_solver|apply ls0_res]. Qed.

(** Consumable: the boundary is the traversal's end. *)
Example ex_boundary_consumable :
  EndOf DD Θ_n St_node M_n ls0 (cTree 3 1) ∧ MemBoundary DD Θ_n St_node M_n ∅ {[ls0]} ls0 (cTree 3 1).
Proof.
  assert (H : EndOf DD Θ_n St_node M_n ls0 (cTree 3 1)).
  { exists (cTree 0 0), Tree. split_and!; [apply ls0_res|tyat|].
    destruct ex_node as (Hv & Hc & _). apply VWF_iff_tree. by exists (node ρ0 0 0). }
  split; [done|]. right. split; [set_solver|done].
Qed.

(** Nonpending with a traversal: the frontier is its end. *)
Example ex_front_traversal : Front DD Θ_n St_node M_n ∅ ls0 (cTree 3 1).
Proof.
  apply (Front_traversal _ _ _ _ (cTree 0 0) Tree); [set_solver|apply ls0_res|tyat|].
  destruct ex_node as (Hv & Hc & _). apply VWF_iff_tree. by exists (node ρ0 0 0).
Qed.

(** Nonpending, and no traversal: [⟨3⟩ (Node,1, ⟨1⟩)] names [ρ0[3]], which
    [St_node] does not write. The fallback is taken on a proof that no
    traversal exists. *)
Definition M_f : MEnv := {[ls0 := cTree 3 1]}.

Example ex_front_failed :
  (¬ ∃ τ c1, TyAt DD Θ_n ρ0 τ ∧ VWF DD St_node ρ0 (cTree 3 1) τ c1) ∧ Front DD Θ_n St_node M_f ∅ ls0 (cTree 3 1).
Proof.
  assert (Hno : ¬ ∃ τ c1, TyAt DD Θ_n ρ0 τ ∧ VWF DD St_node ρ0 (cTree 3 1) τ c1).
  { intros (τ & c1 & _ & Hv). eapply (no_traversal_unwritten St_node ρ0 (cTree 3 1) τ); [by_decide|by exists c1]. }
  split; [done|]. apply Front_failed; [by_decide| |done]. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
Qed.

(** ** A nonpending, unwritten allocation entry

    [A = {0 ↦ started(Lq)}] at [Tree], [M = {Lq^{ρ0} ↦ ⟨3⟩ (Node,1, ⟨1⟩)}], no
    pending location. At both paths of [Tree] the entry resolves at a cell
    [St_node] does not write: awf:entry-written holds by its second
    disjunct. *)
Definition A_u : AEnv := {[MkRegion 0 := Started (fam_const DD Tree Lq)]}.
Definition M_u : MEnv := {[MkLoc Lq ρ0 := cTree 3 1]}.

Example ex_nonpending_unwritten : AllocWF DD Θ_n St_node M_u A_u ∅.
Proof.
  split.
  - intros R HR. unfold A_u in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E (τR & HL & Hp & [(HR & _)|(f & L & HR & Hf & HE)]).
    + unfold A_u in HR. apply lookup_singleton_Some in HR as [_ [=]].
    + unfold A_u in HR. apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _].
      injection HE as ->. unfold Θ_n in HL. rewrite lookup_singleton in HL. injection HL as <-.
      apply paths_Tree in Hp as [->| ->].
      * exists (cTree 3 1), Tree. split_and!.
        -- apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
        -- tyat.
        -- intros _. right. by_decide.
        -- intros H. by apply not_elem_of_empty in H.
      * exists (cP 1), P. split_and!.
        -- apply (MRes_below _ _ _ _ _ (cTree 3 1) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity].
        -- tyat.
        -- intros _. right. by_decide.
        -- intros H. by apply not_elem_of_empty in H.
Qed.

(** ** Advance-Field realized with an unresolved annotation location

    [C(Lf0^{ρ0}) = advanceField(Ls0^{ρ0}, Node, 1, P@L0^{ρ1})]: the payload's
    traversal from [⟨0⟩] ends at [⟨1⟩], and [M(Lf0^{ρ0}) = ⟨0⟩ (Node,1, ⟨1⟩)].
    The annotation's location [L0^{ρ1}] is not resolved by [M]. *)
Definition C_f : CEnv := {[MkLoc Lf0 ρ0 := LAdvField ls0 Node 1 (MkLTy P (MkLoc L0 ρ1))]}.
Definition M_fd : MEnv := {[ls0 := cTree 0 0; MkLoc Lf0 ρ0 := cTree 0 1]}.

Example ex_field_unresolved_annotation :
  CReal DD Θ_n St_node C_f M_fd ∧ ¬ MDef DD Θ_n M_fd (MkLoc L0 ρ1).
Proof.
  split.
  - intros l le Hl. unfold C_f in Hl. apply lookup_singleton_Some in Hl as [<- <-].
    apply Realizes_Field_iff. split; [done|]. exists (cTree 0 1), (cTree 0 0), (cP 0), (cP 1). split_and!.
    + apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
    + apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
    + reflexivity.
    + apply VWF_iff_tree. exists (mkp ρ1 0). split; [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
    + reflexivity.
  - intros (c & π0 & π1 & τR & τ0 & c0 & HM & _). unfold M_fd in HM. simpl in HM.
    apply lookup_insert_Some in HM as [[[=] _]|[_ HM]]. apply lookup_singleton_Some in HM as [[=] _].
Qed.

(** ** Position chains *)

Definition l0' : Loc := MkLoc Lr ρ0.
Definition l1' : Loc := MkLoc L1' ρ0.
Definition l2' : Loc := MkLoc L2' ρ0.
Definition C_ch : CEnv := {[l1' := LAdvTags l0' Node; l2' := LAfter (MkLTy Tree l1')]}.

Example ex_chains :
  PosChain C_ch ρ0 [l0'] ∧ PosChain C_ch ρ0 [l0'; l1'; l2'] ∧ ¬ FieldPosChain C_ch ρ0 [l0'; l1'; l2'] ∧
  FieldJoined C_ch ρ0 l0' l0'.
Proof.
  split_and!.
  - by apply PosChain_singleton.
  - split_and!; [done|repeat constructor|].
    intros [|[|[|i]]] a b Ha Hb; simpl in Ha, Hb; simplify_eq.
    + split; [done|]. left. by exists Node.
    + split; [done|]. right; left. by exists Tree.
  - intros [_ H]. destruct (H 0 l0' l1' eq_refl eq_refl) as (_ & K & k & t0 & Hl). unfold C_ch in Hl.
    rewrite lookup_insert in Hl. discriminate.
  - by apply FieldJoined_refl.
Qed.

(** ** Rejections *)

(** A missing predecessor: [C(l1') = advanceTags(l0', Node)] but [M] binds
    only [l1']. *)
Definition C_t : CEnv := {[l1' := LAdvTags l0' Node]}.
Definition M_t : MEnv := {[l1' := cTree 1 0]}.

Example ex_missing_predecessor : ¬ CReal DD Θ_n St_node C_t M_t.
Proof.
  intros H. specialize (H l1' (LAdvTags l0' Node) ltac:(reflexivity)).
  apply Realizes_Tags_iff in H as (_ & c & c' & _ & (π0 & π1 & τR & τ0 & c0 & HM & _) & _).
  unfold M_t in HM. apply lookup_singleton_Some in HM as [[=] _].
Qed.

(** A pending entry at an already-written index: [P]'s single path [ε], the
    entry [Lq^{ρ0}] at [⟨0⟩], with [ρ0[0]] written, so [MaxIdx = 0] and
    [0 > 0] fails. *)
Definition Θ_P : Theta := {[MkRegion 0 := P]}.
Definition A_p : AEnv := {[MkRegion 0 := Started (fam_const DD P Lq)]}.
Definition M_p : MEnv := {[MkLoc Lq ρ0 := cP 0]}.
Definition S_p : Store := [(MkAddr ρ0 0, MkP)].

Example ex_pending_not_above : max_idx S_p ρ0 = 0%Z ∧ ¬ AllocWF DD Θ_P S_p M_p A_p {[MkLoc Lq ρ0]}.
Proof.
  split; [reflexivity|]. intros [_ H].
  assert (Ho : Observe DD Θ_P A_p (MkRegion 0) [] (OLoc (MkLoc Lq ρ0))).
  { exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P Lq), Lq. split_and!; [done| |done].
    unfold fam_const. rewrite decide_True; [done|constructor]. }
  destruct (H _ _ _ Ho) as (c & τ & Hc & _ & _ & Hp).
  assert (c = cP 0) as ->.
  { apply (MRes_functional (DD := DD) (Θ := Θ_P) M_p (MkLoc Lq ρ0)); [|done|].
    - intros l1 l2 c1 c2 H1 H2 _. unfold M_p in H1, H2.
      apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _].
    - apply (MRes_at _ _ _ _ _ P P); [reflexivity|reflexivity|constructor]. }
  specialize (Hp ltac:(set_solver)). unfold EntryPending in Hp. simpl in Hp. lia.
Qed.

(** ** Further discriminating cases (predicate examples) *)

(** A pending location's frontier is not its traversal's end, even when a
    traversal exists. *)
Example ex_front_pending_not_end : ¬ Front DD Θ_n St_node M_n {[ls0]} ls0 (cTree 3 1).
Proof.
  intros (c0 & Hc0 & [(Hn & _)|(_ & Heq)]); [set_solver|]. rewrite <-Heq in Hc0.
  assert (cTree 3 1 = cTree 0 0) as Hx.
  { apply (MRes_functional (DD := DD) (Θ := Θ_n) M_n ls0); [|done|apply ls0_res].
    intros l1 l2 c1 c2 H1 H2 _. unfold M_n in H1, H2.
    apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _]. }
  discriminate.
Qed.

(** A nontrivial field-only chain, joining its endpoints in either order. *)
Definition C_fj : CEnv := {[l1' := LAdvField l0' Node 1 (MkLTy P (MkLoc L0 ρ1))]}.

Example ex_field_joined : FieldPosChain C_fj ρ0 [l0'; l1'] ∧ FieldJoined C_fj ρ0 l1' l0' ∧ FieldJoined C_fj ρ0 l0' l1'.
Proof.
  assert (Hc : FieldPosChain C_fj ρ0 [l0'; l1']).
  { split.
    - split_and!; [done|repeat constructor|]. intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; simplify_eq.
      split; [done|]. right; right. by exists Node, 1, (MkLTy P (MkLoc L0 ρ1)).
    - intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; simplify_eq. split; [done|]. by exists Node, 1, (MkLTy P (MkLoc L0 ρ1)). }
  split_and!; [done|exists [l0'; l1'], l0', l1'; split_and!; [done|done|done|by right]
                   |exists [l0'; l1'], l0', l1'; split_and!; [done|done|done|by left]].
Qed.

(** A predecessor at another position: no predecessor link, and no
    realization, whatever the map. *)
Definition C_off : CEnv := {[l1' := LAdvTags (MkLoc Lr ρ1) Node]}.

Example ex_predecessor_elsewhere M : ¬ Pred C_off (MkLoc Lr ρ1) l1' ∧ ¬ CReal DD Θ_n St_node C_off M.
Proof.
  split.
  - intros [Hp _]. discriminate Hp.
  - intros H. specialize (H l1' _ ltac:(reflexivity)). apply Realizes_Tags_iff in H as [Hp _]. discriminate Hp.
Qed.

(** Start at depth: root index 0 but the [(Node,1)] entry at index 1. *)
Definition C_s : CEnv := {[ls0 := LStart (MkRegion 0) Tree]}.
Definition M_s : MEnv := {[ls0 := cTree 0 1]}.

Example ex_start_depth : cur_idx (cTree 0 1) = 0 ∧ ¬ AllZero (cTree 0 1) ∧ ¬ CReal DD Θ_n St_node C_s M_s.
Proof.
  assert (Hnz : ¬ AllZero (cTree 0 1)) by (intros H; specialize (H [κ1] (cP 1) eq_refl); discriminate).
  split_and!; [done|done|]. intros H. specialize (H ls0 _ ltac:(reflexivity)).
  apply Realizes_Start_iff in H as ((c & Hc & Hz) & _). apply Hnz.
  assert (c = cTree 0 1) as <-; [|done].
  apply (MRes_functional (DD := DD) (Θ := Θ_n) M_s ls0); [|done|].
  - intros l1 l2 c1 c2 H1 H2 _. unfold M_s in H1, H2.
    apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _].
  - apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
Qed.

(** Start at another region: the key [ls0] stands in region 0 and the entry
    names region 1. [M_n] resolves [ls0] to the zero cursor, so the two
    conditions [Real_Start] asked before
    CORRESPONDENCE-HISTORY.md#reading-568 (a resolution, every cursor of it
    at index 0) hold; the entry is not realized, since def:creal's pattern
    [C(L^{R.π}) = start(R, τ)] reads the key's region as the entry's
    (Lean's [CReal]: [l.pos.region = R]). Under the earlier reading an
    unstarted region could be named by such an entry while no key stands in
    it, and def:inert-restriction's [start] clause was not derivable from
    the invariant. *)
Definition C_se : CEnv := {[ls0 := LStart (MkRegion 1) Tree]}.

Example ex_start_elsewhere :
  (∃ c, MRes DD Θ_n M_n ls0 c ∧ AllZero c) ∧ pos_region (loc_pos ls0) ≠ MkRegion 1 ∧
  ¬ CReal DD Θ_n St_node C_se M_n.
Proof.
  assert (Hzc : IsZeroCursor DD Tree (cTree 0 0)).
  { change (cTree 0 0) with (zero_cursor DD Tree). exact (zero_cursor_spec Tree DD_wf). }
  assert (Hz : AllZero (cTree 0 0)).
  { apply (AllZero_iff_IsZeroCursor (DD := DD) Tree); [by apply IsZeroCursor_IsCursor|exact Hzc]. }
  assert (Hr : pos_region (loc_pos ls0) ≠ MkRegion 1) by discriminate.
  split_and!; [exists (cTree 0 0); split; [apply ls0_res|exact Hz]|exact Hr|].
  intros H. specialize (H ls0 _ ltac:(reflexivity)).
  apply Realizes_Start_iff in H as [_ Hreg]. exact (Hr Hreg).
Qed.

(** The nonpending condition rejected: the entry's root cell [ρ0[0]] is
    written, with [Leaf], which is no constructor of [P], so no traversal
    exists at [P]. *)
Definition S_bad : Store := [(MkAddr ρ0 0, Leaf)].
Definition M_bad : MEnv := {[MkLoc Lq ρ0 := cP 0]}.

Lemma no_traversal_P_leaf c' : ¬ VWF DD S_bad ρ0 (cP 0) P c'.
Proof.
  intros ([r kids] & Hv & Hc)%VWF_iff_tree. apply Valid_inv in Hv as (Hok & _ & _).
  simpl in Hc. unfold vi_concl in Hc. injection Hc as Hp Hi HCF Hty _.
  destruct Hok as [[_ ([|n] & Hn)] Hctor]; simpl in Hn; [|by destruct n].
  injection Hn as _ _ Hkc. rewrite <-Hkc, Hty in Hctor. destruct Hctor as (d & Hd & Hdn & Hk). cbv delta [DD] in Hd.
  list_mem Hd; subst; simpl in *; try discriminate; list_mem Hk; discriminate.
Qed.

Example ex_nonpending_rejected : ¬ AllocWF DD Θ_P S_bad M_bad A_p ∅.
Proof.
  intros [_ H].
  assert (Ho : Observe DD Θ_P A_p (MkRegion 0) [] (OLoc (MkLoc Lq ρ0))).
  { exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P Lq), Lq. split_and!; [done| |done].
    unfold fam_const. rewrite decide_True; [done|constructor]. }
  destruct (H _ _ _ Ho) as (c & τ & Hc & HT & Hw & _).
  assert (c = cP 0) as ->.
  { apply (MRes_functional (DD := DD) (Θ := Θ_P) M_bad (MkLoc Lq ρ0)); [|done|].
    - intros l1 l2 c1 c2 H1 H2 _. unfold M_bad in H1, H2.
      apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _].
    - apply (MRes_at _ _ _ _ _ P P); [reflexivity|reflexivity|constructor]. }
  assert (τ = P) as ->.
  { destruct HT as (τR & HL & Ht). unfold Θ_P in HL. simpl in HL. rewrite lookup_singleton in HL.
    injection HL as <-. by apply TypeAt_nil_inv in Ht. }
  destruct (Hw ltac:(set_solver)) as [(c' & Hv)|Hn].
  - by apply (no_traversal_P_leaf c').
  - apply Hn. by_decide.
Qed.

(** The unstarted condition rejected: [A(0) = unstarted], yet [M_n]
    resolves [Ls0] at [ρ0]. *)
Example ex_unstarted_rejected : ¬ AllocWF DD Θ_n St_node M_n {[MkRegion 0 := Unstarted]} ∅.
Proof.
  intros [H _]. apply (H (MkRegion 0) ltac:(reflexivity)). exists Ls0, [], (cTree 0 0). split; [|apply ls0_res].
  exists Tree. split; [reflexivity|constructor].
Qed.
