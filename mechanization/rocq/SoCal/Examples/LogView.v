(** * lem:logview: examples

    Labels. "complete application": [Results.LogView.lem_logview] (or one
    of its item lemmas) applied at a proved write log, the conclusion read
    off. "store-only": a computed fact of a concrete list, no theorem
    applied. "predicate-level": a computed fact about the write-log
    predicate at concrete maps, no theorem applied. Every example here is about the store and location map alone;
    none involves a typing derivation or a step.

    The world: [Θg = {R_b ↦ Tree, R_q ↦ P}], [Mg = {L_b^{R_b} ↦ ⟨0⟩(⟨0⟩)}],
    allocating [R_b.ε] and [R_b.(Node,1)], and the store
    [Sg = [(R_b.ε[2], Leaf); (R_b.(Node,1)[0], MkP); (R_b.ε[1], Leaf); (R_b.ε[0], Node)]],
    the order in which [Node(MkP, Leaf, Leaf)] is written when the root tag
    is written last.

    - [exlg_order] (complete application, item 2): at the one
      position [R_b.ε], the indices [0 < 1 < 2] carry the stamps [3 > 2 > 0]:
      stamp order is event order, not index order, and each stamp is the
      only one of its address.
    - [exlg_range] (complete application, item 3): the stamps of [Sg] are
      exactly [0, 1, 2, 3]; [exlg_range_empty]: the empty log has none.
    - [exlg_append] (complete application, item 4): the legal append of
      [(R_b.ε[3], Leaf)] gets the stamp 4 and only it, [R_b.ε[0]] keeps
      exactly 3, [Cells] goes from 4 to 5.
    - [exlg_append_illegal] (complete application of [snoc_Stamp];
      store-only otherwise): appending at the written [R_b.ε[1]] is not a
      write log, and that address then has two stamps, 2 and 4.
    - [exlg_widen] (complete application, item 5): [Mg' = Mg] plus
      [L_q^{R_q} ↦ ⟨0⟩] allocates [R_q.ε], which [Mg] does not; the same
      [Sg], with no event added, is a write log at [Mg'], [dom Sg] gains
      [R_q.ε], [Cells] stays 4 and no event names [R_q.ε] (stamps and tags
      take no map, so they are [Sg]'s by definition).
    - [exlg_widen_fails] (predicate-level, at the two maps): a store with an event at [R_q.ε] is
      a write log at [Mg'] and not at [Mg]: the membership obligation reads
      the map. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Decide Store Results.Store Syntax
  Envs Resolve Results.Resolve StoreView Results.LogView Dynamic Results.Dynamic
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing.
From SoCal Require Examples.MaxStamp.

Module MS := Examples.MaxStamp.

Notation Rq := (MkRegion 61).
Notation Lq := (MkAtom 61).
Notation pQ := (MkPos Rq []).

Definition Θg : Theta := {[Rb := Tree; Rq := P]}.
Definition Mg : MEnv := {[lr Lb := cTree 0 0]}.
Definition Mg' : MEnv := <[MkLoc Lq pQ := cP 0]> Mg.
Definition Sg : Store := [(MkAddr pR 2, Leaf); (MkAddr pRN 0, MkP); (MkAddr pR 1, Leaf); (MkAddr pR 0, Node)].

Lemma Sg_wo : WriteOnce Sg.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma exlg_wlog : WLog (AllocPos DD Θg Mg) Sg.
Proof. apply (MS.wlog_root _ Mg Lb Rb Tree (cTree 0 0)); [reflexivity|reflexivity|apply cTree_IsCursor|by_decide|exact Sg_wo]. Qed.

(** ** Items 2 and 3: stamp order is not index order *)

Example exlg_order :
  Stamp Sg (MkAddr pR 0) 3 ∧ Stamp Sg (MkAddr pR 1) 2 ∧ Stamp Sg (MkAddr pR 2) 0 ∧
  (∀ n, Stamp Sg (MkAddr pR 0) n → n = 3) ∧ (∀ n, Stamp Sg (MkAddr pR 2) n → n = 0) ∧
  TagAt Sg pR 0 Node ∧ (∀ K, TagAt Sg pR 0 K → K = Node).
Proof.
  destruct (lem_logview Mg Sg exlg_wlog) as (_ & (_ & _ & _ & Hst & _ & Htag) & _).
  assert (H0 : Stamp Sg (MkAddr pR 0) 3) by (by exists Node).
  assert (H2 : Stamp Sg (MkAddr pR 2) 0) by (by exists Leaf).
  assert (HT : TagAt Sg pR 0 Node) by (split; [exact Sg_wo|by exists 3]).
  split_and!; [done|by exists Leaf|done| | |done|].
  - intros n Hn. exact (Hst _ _ _ Hn H0).
  - intros n Hn. exact (Hst _ _ _ Hn H2).
  - intros K HK. exact (Htag _ _ _ _ HK HT).
Qed.

(** ** Item 3: the exact range *)

Example exlg_range : ∀ n, (∃ a, Stamp Sg a n) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3.
Proof.
  destruct (lem_logview Mg Sg exlg_wlog) as (_ & _ & (_ & _ & _ & _ & Hr) & _).
  intros n. rewrite Hr. simpl. rewrite !elem_of_cons, elem_of_nil. naive_solver.
Qed.

Example exlg_range_empty : ∀ n, ¬ ∃ a, Stamp [] a n.
Proof.
  intros n. destruct (lem_logview (DD := DD) (Θ := Θg) Mg [] (WLog_nil _)) as (_ & _ & (_ & _ & _ & _ & Hr) & _).
  rewrite Hr. simpl. apply not_elem_of_nil.
Qed.

(** ** Item 4: a legal append *)

Definition Sg4 : Store := snoc Sg (MkAddr pR 3) Leaf.

Lemma exlg_wlog4 : WLog (AllocPos DD Θg Mg) Sg4.
Proof.
  apply WLog_snoc. split_and!; [exact exlg_wlog| |by_decide].
  exists Lb, (cTree 0 0). apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
Qed.

Example exlg_append :
  (∀ n, Stamp Sg4 (MkAddr pR 3) n ↔ n = 4) ∧
  (∀ n, Stamp Sg4 (MkAddr pR 0) n ↔ n = 3) ∧
  cells Sg = 4 ∧ cells Sg4 = 5 ∧
  (∀ b, b ∈ addrs Sg4 ↔ b ∈ addrs Sg ∨ b = MkAddr pR 3) ∧ MkAddr pR 3 ∉ addrs Sg.
Proof.
  destruct (lem_logview Mg Sg exlg_wlog) as (_ & (_ & _ & _ & Hst & _) & _ & Happ & _).
  destruct (Happ _ _ exlg_wlog4) as (Hfr & _ & Hnew & Hold & Hadd & Hcells).
  split_and!; [exact Hnew| |reflexivity|reflexivity|exact Hadd|exact Hfr].
  intros n. rewrite Hold by by_decide. split; [|intros ->; by exists Node].
  intros Hn. by apply (Hst _ _ _ Hn); exists Node.
Qed.

(** An append at a written address: no write log, two stamps. *)
Example exlg_append_illegal :
  ¬ WLog (AllocPos DD Θg Mg) (snoc Sg (MkAddr pR 1) Leaf) ∧
  Stamp (snoc Sg (MkAddr pR 1) Leaf) (MkAddr pR 1) 2 ∧ Stamp (snoc Sg (MkAddr pR 1) Leaf) (MkAddr pR 1) 4.
Proof.
  split_and!.
  - intros [_ Hwo]. revert Hwo. unfold WriteOnce. by_decide.
  - apply snoc_Stamp. left. by exists Leaf.
  - apply snoc_Stamp. by right.
Qed.

(** ** Item 5: widening without new events *)

Lemma exlg_Mg_res_q : MRes DD Θg Mg' (MkLoc Lq pQ) (cP 0).
Proof. apply (MRes_at _ _ _ _ _ P P); [reflexivity|reflexivity|constructor]. Qed.

Lemma exlg_not_alloc_q : ¬ AllocPos DD Θg Mg pQ.
Proof.
  intros (Lx & c & π0 & π1 & τR & τ0 & c0 & HM & _). unfold Mg in HM.
  apply lookup_singleton_Some in HM as [HM _]. injection HM as _ HR. done.
Qed.

Lemma exlg_incl ρ : AllocPos DD Θg Mg ρ → AllocPos DD Θg Mg' ρ.
Proof.
  intros (Lx & c & Hc). exists Lx, c. apply MRes_extend; [|done].
  intros l c' Hl. unfold Mg in Hl. apply lookup_singleton_Some in Hl as [<- _]. done.
Qed.

Example exlg_widen :
  AllocPos DD Θg Mg' pQ ∧ ¬ AllocPos DD Θg Mg pQ ∧
  WLog (AllocPos DD Θg Mg') Sg ∧ store_dom DD Θg Mg' Sg pQ ∧ ¬ store_dom DD Θg Mg Sg pQ ∧
  cells Sg = 4 ∧ (∀ i, MkAddr pQ i ∉ addrs Sg).
Proof.
  destruct (lem_logview Mg Sg exlg_wlog) as (_ & _ & _ & _ & Hw).
  destruct (Hw Mg' exlg_incl) as [Hw' _].
  assert (Hq : AllocPos DD Θg Mg' pQ) by (exists Lq, (cP 0); exact exlg_Mg_res_q).
  split_and!; [done|exact exlg_not_alloc_q|done|done|exact exlg_not_alloc_q|reflexivity|].
  intros i. unfold addrs, Sg. simpl. rewrite !elem_of_cons, elem_of_nil. naive_solver.
Qed.

(** The membership obligation reads the map. *)
Example exlg_widen_fails :
  WLog (AllocPos DD Θg Mg') [(MkAddr pQ 0, MkP)] ∧ ¬ WLog (AllocPos DD Θg Mg) [(MkAddr pQ 0, MkP)].
Proof.
  split.
  - split; [|unfold WriteOnce; by_decide]. intros e He. apply elem_of_list_singleton in He as ->.
    exists Lq, (cP 0). exact exlg_Mg_res_q.
  - intros [Hp _]. apply exlg_not_alloc_q. apply (Hp (MkAddr pQ 0, MkP)). by left.
Qed.
