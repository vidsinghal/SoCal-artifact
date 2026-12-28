(** * Write coverage of a location chain (lem:chain-dense)

    The Rocq counterpart of Lean's [lem_chain_dense]
    ([Results/ChainDense.lean]). Locations [L_0 … L_m] and [L'_0 … L'_r]
    at one position [ρ], with [C] recording [advanceField L_{j-1} (K,j)]
    at [L_j] ([1 ≤ j ≤ m]), [advanceTags L_m K] at [L'_0], and
    [after τ_k@L'_{k-1}] at [L'_k] ([1 ≤ k ≤ r]); the atoms are functions of
    the index, as the source's sequences are.

    - [chain_dense_defined]: [M] resolves every [L_j] and every [L'_k]
      (each is an argument or a key of a realized entry, swf:constraints):
      the readings below are of resolutions that exist.
    - [chain_dense_core]: with distinct key atoms (resolution is unique, as
      the source's [M(·)] is a function), (1) every [M(L_j)] has [M(L_0)]'s
      root index [i]; (2) [M(L'_0)]'s is [i + 1]; (3) the root indices of
      [M(L'_k)] strictly increase; (4) every index in [[i + 1, idx M(L'_r))]
      is written at [ρ]. Each reading quantifies over the resolutions.
    - [lem_chain_dense]: the source's statement, at a write-once store.
      Write-once is the source's reading condition; the proof does not use
      it ([vwf_curle], [vwf_written] hold at any store). The [after]
      entries may carry different types; the source's one [τ] is the
      special case.

    Item 4 composes [vwf_written] on each [after] traversal: the
    sub-intervals [[idx M(L'_{k-1}), idx M(L'_k))] abut, the first
    starting at [i + 1] (item 2). No constraint acyclicity is assumed: the
    chain is the given finite sequence. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta Chains Typing Alloc Results.Alloc.

Section chain_dense.
  Context {DD : Decls} {Θ : Theta}.
  Context (St : Store) (C : CEnv) (M : MEnv) (ρ : Pos) (K : Con) (m r : nat) (ls ls' : nat → Atom).

  (** The chain's entries in [C]. *)
  Definition ChainShape : Prop :=
    (∀ j, 1 ≤ j → j ≤ m → ∃ t, C !! MkLoc (ls j) ρ = Some (LAdvField (MkLoc (ls (j - 1)) ρ) K j t)) ∧
    C !! MkLoc (ls' 0) ρ = Some (LAdvTags (MkLoc (ls m) ρ) K) ∧
    (∀ k, 1 ≤ k → k ≤ r → ∃ τ, C !! MkLoc (ls' k) ρ = Some (LAfter (MkLTy τ (MkLoc (ls' (k - 1)) ρ)))).

  (** Every location of the chain is resolved. *)
  Theorem chain_dense_defined :
    CReal DD Θ St C M → ChainShape →
    (∀ j, j ≤ m → MDef DD Θ M (MkLoc (ls j) ρ)) ∧ (∀ k, k ≤ r → MDef DD Θ M (MkLoc (ls' k) ρ)).
  Proof.
    intros Hcr (Hfac & Htag & Haft).
    assert (Hm : MDef DD Θ M (MkLoc (ls m) ρ)).
    { pose proof (Hcr _ _ Htag) as Hrz; apply Realizes_Tags_iff in Hrz as (_ & c & c' & _ & Hc' & _). by exists c'. }
    split.
    - intros j Hj. destruct (decide (j = m)) as [->|Hne]; [done|].
      destruct (Hfac (S j) ltac:(lia) ltac:(lia)) as [t Ht]. replace (S j - 1) with j in Ht by lia.
      pose proof (Hcr _ _ Ht) as Hrz; apply Realizes_Field_iff in Hrz as (_ & c & c' & _ & _ & _ & Hc' & _). by exists c'.
    - intros k Hk. destruct (decide (k = r)) as [->|Hne].
      + destruct r as [|r'].
        * pose proof (Hcr _ _ Htag) as Hrz; apply Realizes_Tags_iff in Hrz as (_ & c & c' & Hc & _). by exists c.
        * destruct (Haft (S r') ltac:(lia) ltac:(lia)) as [τ Ht].
          pose proof (Hcr _ _ Ht) as Hrz; apply Realizes_After_iff in Hrz as (_ & c & c' & Hc & _). by exists c.
      + destruct (Haft (S k) ltac:(lia) ltac:(lia)) as [τ Ht]. replace (S k - 1) with k in Ht by lia.
        pose proof (Hcr _ _ Ht) as Hrz; apply Realizes_After_iff in Hrz as (_ & c & c' & _ & Hc' & _). by exists c'.
  Qed.

  Theorem chain_dense_core :
    MAtomsUnique M → CReal DD Θ St C M → ChainShape →
    (∀ j, j ≤ m → ∀ c0 c, MRes DD Θ M (MkLoc (ls 0) ρ) c0 → MRes DD Θ M (MkLoc (ls j) ρ) c → cur_idx c = cur_idx c0) ∧
    (∀ c0 c, MRes DD Θ M (MkLoc (ls 0) ρ) c0 → MRes DD Θ M (MkLoc (ls' 0) ρ) c → cur_idx c = cur_idx c0 + 1) ∧
    (∀ k, k < r → ∀ c c', MRes DD Θ M (MkLoc (ls' k) ρ) c → MRes DD Θ M (MkLoc (ls' (S k)) ρ) c' →
       cur_idx c < cur_idx c') ∧
    (∀ c0 c, MRes DD Θ M (MkLoc (ls 0) ρ) c0 → MRes DD Θ M (MkLoc (ls' r) ρ) c →
       ∀ n, cur_idx c0 + 1 ≤ n → n < cur_idx c → n ∈ written_at St ρ).
  Proof.
    intros Hu Hcr Hsh. pose proof Hsh as (Hfac & Htag & Haft).
    destruct (chain_dense_defined Hcr Hsh) as [Hdl Hdl'].
    (* item 1: an [advanceField] entry keeps the root index *)
    assert (I1 : ∀ j, j ≤ m → ∀ c0 c, MRes DD Θ M (MkLoc (ls 0) ρ) c0 → MRes DD Θ M (MkLoc (ls j) ρ) c →
                 cur_idx c = cur_idx c0).
    { intros j. induction j as [|j IH]; intros Hj c0 c H0 H.
      - by rewrite (MRes_functional _ _ _ _ Hu H H0).
      - destruct (Hfac (S j) ltac:(lia) Hj) as [t Ht]. replace (S j - 1) with j in Ht by lia.
        pose proof (Realizes_forall _ _ _ _ Hu (Hcr _ _ Ht)) as Hf. simpl in Hf.
        destruct (Hdl j ltac:(lia)) as [cp Hcp].
        destruct (Hf c cp H Hcp) as (cj & g & _ & _ & ->). rewrite replace_idx. exact (IH ltac:(lia) c0 cp H0 Hcp). }
    (* item 2: the [advanceTags] entry raises it by one *)
    assert (I2 : ∀ c0 c, MRes DD Θ M (MkLoc (ls 0) ρ) c0 → MRes DD Θ M (MkLoc (ls' 0) ρ) c → cur_idx c = cur_idx c0 + 1).
    { intros c0 c H0 H. pose proof (Realizes_forall _ _ _ _ Hu (Hcr _ _ Htag)) as Hf. simpl in Hf.
      destruct (Hdl m ltac:(lia)) as [cm Hcm]. rewrite (Hf c cm H Hcm), tag_next_idx.
      by rewrite (I1 m ltac:(lia) c0 cm H0 Hcm). }
    (* the [after] entries: a traversal from [M(L'_k)] to [M(L'_{k+1})] *)
    assert (Tr : ∀ k, k < r → ∀ c c', MRes DD Θ M (MkLoc (ls' k) ρ) c → MRes DD Θ M (MkLoc (ls' (S k)) ρ) c' →
                 ∃ τ, VWF DD St ρ c τ c').
    { intros k Hk c c' H H'. destruct (Haft (S k) ltac:(lia) ltac:(lia)) as [τ Ht]. replace (S k - 1) with k in Ht by lia.
      pose proof (Realizes_forall _ _ _ _ Hu (Hcr _ _ Ht)) as Hf. simpl in Hf. exists τ. exact (Hf c' c H' H). }
    assert (I3 : ∀ k, k < r → ∀ c c', MRes DD Θ M (MkLoc (ls' k) ρ) c → MRes DD Θ M (MkLoc (ls' (S k)) ρ) c' →
                 cur_idx c < cur_idx c').
    { intros k Hk c c' H H'. destruct (Tr k Hk c c' H H') as [τ Hv]. exact (proj2 (vwf_curle _ _ _ _ _ Hv)). }
    split_and!; [exact I1|exact I2|exact I3|].
    (* item 4: the traversals' root intervals abut *)
    intros c0 c H0 H n Hn1 Hn2.
    assert (Cov : ∀ k, k ≤ r → ∀ c, MRes DD Θ M (MkLoc (ls' k) ρ) c → ∀ n, cur_idx c0 + 1 ≤ n → n < cur_idx c →
                  n ∈ written_at St ρ).
    { intros k. induction k as [|k IH]; intros Hk c' H' n' H1 H2.
      - rewrite (I2 c0 c' H0 H') in H2. lia.
      - destruct (Hdl' k ltac:(lia)) as [cp Hcp].
        destruct (decide (n' < cur_idx cp)) as [Hlt|Hge]; [exact (IH ltac:(lia) cp Hcp n' H1 Hlt)|].
        destruct (Tr k ltac:(lia) cp c' Hcp H') as [τ Hv].
        apply (vwf_written _ _ _ _ _ Hv); lia. }
    exact (Cov r ltac:(lia) c H n Hn1 Hn2).
  Qed.
End chain_dense.

(** lem:chain-dense, as stated: a write-once store, swf:constraints and the
    chain; [M] a location map (distinct key atoms). *)
Theorem lem_chain_dense DD Θ St C M ρ K m r ls ls' :
  WriteOnce St → MAtomsUnique M → CReal DD Θ St C M → ChainShape C ρ K m r ls ls' →
  ((∀ j, j ≤ m → MDef DD Θ M (MkLoc (ls j) ρ)) ∧ (∀ k, k ≤ r → MDef DD Θ M (MkLoc (ls' k) ρ))) ∧
  (∀ j, j ≤ m → ∀ c0 c, MRes DD Θ M (MkLoc (ls 0) ρ) c0 → MRes DD Θ M (MkLoc (ls j) ρ) c → cur_idx c = cur_idx c0) ∧
  (∀ c0 c, MRes DD Θ M (MkLoc (ls 0) ρ) c0 → MRes DD Θ M (MkLoc (ls' 0) ρ) c → cur_idx c = cur_idx c0 + 1) ∧
  (∀ k, k < r → ∀ c c', MRes DD Θ M (MkLoc (ls' k) ρ) c → MRes DD Θ M (MkLoc (ls' (S k)) ρ) c' →
     cur_idx c < cur_idx c') ∧
  (∀ c0 c, MRes DD Θ M (MkLoc (ls 0) ρ) c0 → MRes DD Θ M (MkLoc (ls' r) ρ) c →
     ∀ n, cur_idx c0 + 1 ≤ n → n < cur_idx c → n ∈ written_at St ρ).
Proof.
  intros _ Hu Hcr Hsh. split; [exact (chain_dense_defined (DD := DD) (Θ := Θ) St C M ρ K m r ls ls' Hcr Hsh)|].
  exact (chain_dense_core (DD := DD) (Θ := Θ) St C M ρ K m r ls ls' Hu Hcr Hsh).
Qed.
