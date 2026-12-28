(** * lem:logview: reading the store log

    The Rocq counterpart of Lean's [lem_logview] ([Results/StoreBasics.lean]),
    at the source's hypothesis [S : WLog(AllocatedPositions M)] and with
    every item stated separately. A store is the list of its events
    ([SoCal.Store]); an event occurrence is an index [n < |S|] with
    [S !! n = Some (a, K)], its address [a], its rank [n]. A stamp
    ([Stamp S a n]) is a relation between an address and a rank: it is
    single-valued only under write-once, and defined exactly on [addrs S].
    Stamp order is rank order in the sequence, not the order of the index
    [i] inside an address [ρ[i]] ([Examples.LogView.exlg_order]).

    - [logview_allocated] (item 1): every event's position is allocated.
    - [logview_once] (item 2): no address occurs in two event occurrences;
      the stamp is defined exactly on [addrs S] and single-valued there; the
      tag reading [S(ρ)(i)] ([TagAt], defined only at a write-once store) is
      defined exactly at the written addresses and single-valued.
    - [logview_stamps] (item 3): each event occurrence's address has its
      rank as its one stamp; distinct occurrences have distinct addresses
      and distinct stamps; one rank stamps one address; the ranks are
      exactly [0 … |S|−1] ([seq 0 |S|]), none for the empty log.
    - [snoc_Stamp] (any append, no formation condition): the stamps of
      [S · (a, K)] are those of [S] together with [(a, |S|)].
    - [logview_append] (item 4) at a formed append, [S · (a, K) :
      WLog(AllocatedPositions M)], which is [S]'s write log, [a]'s position
      allocated and [a ∉ addrs S] ([WLog_snoc]): the new event's one stamp
      is [|S|]; every address of [S] keeps exactly its stamps; [addrs] gains
      [a], which it lacked, and nothing else; [Cells] rises by one; the new
      tag is read at [a] and every other tag reading is unchanged.
    - [logview_widen] (item 5): the write-log property at a superset of
      allocated positions, and [dom S] grows with it. Condition 2 and
      every other reading ([Stamp], [TagAt], [written_at], [cells],
      [max_idx], the traversal judgment [Valid] and its read sets [reads])
      take no location map at all: their Rocq definitions have no [M]
      argument, so reading [S] at [M'] returns what it returned at [M], at
      every position, not only at the positions [M] already allocated.
      [logview_widen_needs] shows the membership obligation is the one
      that reads [M]: without the inclusion it can fail.
    - [lem_logview]: the five items at the source's hypothesis.

    Definedness. [TagAt] includes write-once, so a tag reading at a store
    with a repeated address is no reading at all; the stamp relation gives
    no default rank, and [max_idx] is [-1] exactly where nothing is
    written ([Results.Store.max_idx_empty_iff]).

    Deviations from Lean. Lean's item 4 is stated for any append and gives
    the new event's stamp as one stamp among possibly several; here the
    formation condition is a hypothesis of [logview_append] and the stamp
    is the only one, the unconditional facts being [snoc_Stamp]. Lean's
    item 3 gives the range by [n < |S|]; here also as membership in
    [seq 0 |S|]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Envs Store Results.Store Resolve StoreView.

Section logview.
  Context {DD : Decls} {Θ : Theta}.
  Implicit Types (S : Store) (M : MEnv) (a : Addr) (K : Con) (ρ : Pos).

  (** Item 1. *)
  Lemma logview_allocated M S : WLog (AllocPos DD Θ M) S → ∀ e, e ∈ S → AllocPos DD Θ M (addr_pos e.1).
  Proof. by intros [Hp _]. Qed.

  (** Two occurrences naming one address are one occurrence. *)
  Lemma wo_occ_inj S n1 n2 e1 e2 :
    WriteOnce S → S !! n1 = Some e1 → S !! n2 = Some e2 → e1.1 = e2.1 → n1 = n2.
  Proof.
    intros Hwo H1 H2 He. eapply (NoDup_lookup (addrs S)); [exact Hwo| |].
    - unfold addrs. by rewrite list_lookup_fmap, H1.
    - unfold addrs. rewrite list_lookup_fmap, H2. simpl. by rewrite He.
  Qed.

  (** Item 2. *)
  Lemma logview_once M S : WLog (AllocPos DD Θ M) S →
    WriteOnce S ∧
    (∀ n1 n2 e1 e2, S !! n1 = Some e1 → S !! n2 = Some e2 → e1.1 = e2.1 → n1 = n2) ∧
    (∀ a, a ∈ addrs S ↔ ∃ n, Stamp S a n) ∧
    (∀ a n1 n2, Stamp S a n1 → Stamp S a n2 → n1 = n2) ∧
    (∀ ρ i, MkAddr ρ i ∈ addrs S ↔ ∃ K, TagAt S ρ i K) ∧
    (∀ ρ i K1 K2, TagAt S ρ i K1 → TagAt S ρ i K2 → K1 = K2).
  Proof.
    intros [_ Hwo]. split_and!.
    - done.
    - intros ????. by apply wo_occ_inj.
    - apply Stamp_iff_addrs.
    - intros a n1 n2. by apply Stamp_unique.
    - intros ρ i. split.
      + intros (K & HK)%addrs_Lookup. by exists K.
      + intros (K & _ & HK). by eapply Lookup_addrs.
    - intros ρ i K1 K2. apply TagAt_functional.
  Qed.

  (** Item 3. *)
  Lemma logview_stamps M S : WLog (AllocPos DD Θ M) S →
    (∀ n e, S !! n = Some e → Stamp S e.1 n ∧ ∀ n', Stamp S e.1 n' → n' = n) ∧
    (∀ n1 n2 e1 e2, S !! n1 = Some e1 → S !! n2 = Some e2 → n1 ≠ n2 → e1.1 ≠ e2.1) ∧
    (∀ a1 a2 n1 n2, Stamp S a1 n1 → Stamp S a2 n2 → a1 ≠ a2 → n1 ≠ n2) ∧
    (∀ a1 a2 n, Stamp S a1 n → Stamp S a2 n → a1 = a2) ∧
    (∀ n, (∃ a, Stamp S a n) ↔ n ∈ seq 0 (length S)).
  Proof.
    intros [_ Hwo]. split_and!.
    - intros n [a K] Hn. split; [by exists K|]. intros n' Hn'. eapply Stamp_unique; [done|done|by exists K].
    - intros n1 n2 e1 e2 H1 H2 Hne He. apply Hne. by eapply wo_occ_inj.
    - intros a1 a2 n1 n2 [K1 H1] [K2 H2] Hne ->. rewrite H1 in H2. by injection H2 as ->.
    - intros a1 a2 n [K1 H1] [K2 H2]. rewrite H1 in H2. by injection H2.
    - intros n. rewrite elem_of_seq. split.
      + intros (a & Ha). apply Stamp_lt in Ha. lia.
      + intros [_ Hlt]. destruct (lookup_lt_is_Some_2 S n) as [[a K] Hn]; [lia|]. by exists a, K.
  Qed.

  (** The stamps of any append, with no formation condition. *)
  Lemma snoc_Stamp S a K b n : Stamp (snoc S a K) b n ↔ Stamp S b n ∨ (b = a ∧ n = length S).
  Proof.
    unfold Stamp, snoc. split.
    - intros [K' Hn]. destruct (decide (n < length S)) as [Hlt|Hge].
      + left. exists K'. by rewrite lookup_app_l in Hn.
      + right. rewrite lookup_app_r in Hn by lia. destruct (n - length S) as [|k] eqn:Hk; simpl in Hn; [|by destruct k].
        injection Hn as -> ->. split; [done|lia].
    - intros [[K' Hn]|[-> ->]].
      + exists K'. rewrite lookup_app_l; [done|]. by eapply lookup_lt_Some.
      + exists K. by rewrite lookup_app_r, Nat.sub_diag by lia.
  Qed.

  Lemma snoc_Lookup S a K ρ i K' :
    Lookup (snoc S a K) ρ i K' ↔ Lookup S ρ i K' ∨ (MkAddr ρ i = a ∧ K' = K).
  Proof.
    unfold Lookup, snoc. split.
    - intros [n Hn]. destruct (decide (n < length S)) as [Hlt|Hge].
      + left. exists n. by rewrite lookup_app_l in Hn.
      + right. rewrite lookup_app_r in Hn by lia. destruct (n - length S) as [|k]; simpl in Hn; [|by destruct k].
        by injection Hn as -> ->.
    - intros [[n Hn]|[<- ->]].
      + exists n. rewrite lookup_app_l; [done|]. by eapply lookup_lt_Some.
      + exists (length S). by rewrite lookup_app_r, Nat.sub_diag by lia.
  Qed.

  (** Item 4, at a formed append. *)
  Lemma logview_append M S a K : WLog (AllocPos DD Θ M) (snoc S a K) →
    WLog (AllocPos DD Θ M) S ∧ AllocPos DD Θ M (addr_pos a) ∧ a ∉ addrs S ∧
    (∀ n, Stamp (snoc S a K) a n ↔ n = length S) ∧
    (∀ b n, b ∈ addrs S → Stamp (snoc S a K) b n ↔ Stamp S b n) ∧
    addrs (snoc S a K) = addrs S ++ [a] ∧
    (∀ b, b ∈ addrs (snoc S a K) ↔ b ∈ addrs S ∨ b = a) ∧
    cells (snoc S a K) = cells S + 1 ∧
    TagAt (snoc S a K) (addr_pos a) (addr_idx a) K ∧
    (∀ ρ i K', MkAddr ρ i ≠ a → TagAt (snoc S a K) ρ i K' ↔ TagAt S ρ i K').
  Proof.
    intros Hf. pose proof Hf as [_ Hwo']. apply WLog_snoc in Hf as (Hwl & Hpos & Hfresh).
    assert (HwoS : WriteOnce S) by apply Hwl.
    split_and!; try done.
    - intros n. rewrite snoc_Stamp. split; [|intros ->; by right].
      intros [Hs|[_ ->]]; [|done]. exfalso. apply Hfresh, Stamp_iff_addrs. by exists n.
    - intros b n Hb. rewrite snoc_Stamp. split; [|by left].
      intros [Hs|[-> _]]; [done|done].
    - apply addrs_snoc.
    - intros b. apply elem_of_addrs_snoc.
    - rewrite cells_snoc. lia.
    - split; [done|]. apply snoc_Lookup. right. by destruct a.
    - intros ρ i K' Hne. unfold TagAt. rewrite snoc_Lookup. split.
      + intros (_ & [Hl|[He _]]); [done|done].
      + intros (_ & Hl). split; [done|by left].
  Qed.

  (** Item 5. *)
  Lemma logview_widen M M' S : WLog (AllocPos DD Θ M) S →
    (∀ ρ, AllocPos DD Θ M ρ → AllocPos DD Θ M' ρ) →
    WLog (AllocPos DD Θ M') S ∧ (∀ ρ, store_dom DD Θ M S ρ → store_dom DD Θ M' S ρ).
  Proof. intros [Hp Hwo] Hsub. split; [split; [intros e He; by apply Hsub, Hp|done]|done]. Qed.

  (** The obligation that reads [M]: condition 1 at [M'] is not implied by
      condition 1 at [M] without the inclusion, while write-once is. *)
  Lemma logview_widen_needs M M' S : WLog (AllocPos DD Θ M) S →
    WriteOnce S ∧ (WLog (AllocPos DD Θ M') S ↔ ∀ e, e ∈ S → AllocPos DD Θ M' (addr_pos e.1)).
  Proof. intros [_ Hwo]. split; [done|]. split; [by intros []|]. intros Hp. by split. Qed.

  (** lem:logview, the five items at [S : WLog(AllocatedPositions M)]. *)
  Theorem lem_logview M S : WLog (AllocPos DD Θ M) S →
    (** 1 *)
    (∀ e, e ∈ S → AllocPos DD Θ M (addr_pos e.1)) ∧
    (** 2 *)
    (WriteOnce S ∧
     (∀ n1 n2 e1 e2, S !! n1 = Some e1 → S !! n2 = Some e2 → e1.1 = e2.1 → n1 = n2) ∧
     (∀ a, a ∈ addrs S ↔ ∃ n, Stamp S a n) ∧
     (∀ a n1 n2, Stamp S a n1 → Stamp S a n2 → n1 = n2) ∧
     (∀ ρ i, MkAddr ρ i ∈ addrs S ↔ ∃ K, TagAt S ρ i K) ∧
     (∀ ρ i K1 K2, TagAt S ρ i K1 → TagAt S ρ i K2 → K1 = K2)) ∧
    (** 3 *)
    ((∀ n e, S !! n = Some e → Stamp S e.1 n ∧ ∀ n', Stamp S e.1 n' → n' = n) ∧
     (∀ n1 n2 e1 e2, S !! n1 = Some e1 → S !! n2 = Some e2 → n1 ≠ n2 → e1.1 ≠ e2.1) ∧
     (∀ a1 a2 n1 n2, Stamp S a1 n1 → Stamp S a2 n2 → a1 ≠ a2 → n1 ≠ n2) ∧
     (∀ a1 a2 n, Stamp S a1 n → Stamp S a2 n → a1 = a2) ∧
     (∀ n, (∃ a, Stamp S a n) ↔ n ∈ seq 0 (length S))) ∧
    (** 4 *)
    (∀ a K, WLog (AllocPos DD Θ M) (snoc S a K) →
       a ∉ addrs S ∧ AllocPos DD Θ M (addr_pos a) ∧
       (∀ n, Stamp (snoc S a K) a n ↔ n = length S) ∧
       (∀ b n, b ∈ addrs S → Stamp (snoc S a K) b n ↔ Stamp S b n) ∧
       (∀ b, b ∈ addrs (snoc S a K) ↔ b ∈ addrs S ∨ b = a) ∧
       cells (snoc S a K) = cells S + 1) ∧
    (** 5 *)
    (∀ M', (∀ ρ, AllocPos DD Θ M ρ → AllocPos DD Θ M' ρ) →
       WLog (AllocPos DD Θ M') S ∧ (∀ ρ, store_dom DD Θ M S ρ → store_dom DD Θ M' S ρ)).
  Proof.
    intros Hw. refine (conj _ (conj _ (conj _ (conj _ _)))).
    - exact (logview_allocated M S Hw).
    - exact (logview_once M S Hw).
    - exact (logview_stamps M S Hw).
    - intros a K Hf. destruct (logview_append M S a K Hf) as (_ & Hp & Hfr & H1 & H2 & _ & H3 & H4 & _).
      by split_and!.
    - intros M' Hsub. exact (logview_widen M M' S Hw Hsub).
  Qed.
End logview.
