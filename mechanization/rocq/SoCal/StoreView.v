(** * The store view that reads the location map

    The rest of def:storeview and gr:environments-stor: [dom S =
    AllocatedPositions(M)] and the runtime store formation
    [S : WLog(AllocatedPositions M)], with their laws. [Cells] and [MaxIdx]
    compute from [S] alone ([SoCal.Store]); the notation the document
    defines "from [M] and [S]" is stated here, and which arguments each
    piece reads is explicit: [store_dom] reads [M] and not [S]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Envs Resolve Results.Resolve.

Section view.
  Context (DD : Decls) (Θ : Theta).

  (** [dom S = AllocatedPositions(M)]: by definition, not the positions
      [S] has written. *)
  Definition store_dom (M : MEnv) (S : Store) (ρ : Pos) : Prop := AllocPos DD Θ M ρ.

  (** [S : WLog(AllocatedPositions M)]. *)
  Definition RuntimeStoreWF (M : MEnv) (S : Store) : Prop := WLog (AllocPos DD Θ M) S.
End view.

Section laws.
  Context {DD : Decls} {Θ : Theta}.

  (** [dom S] does not depend on [S]. *)
  Lemma store_dom_indep M S S' ρ : store_dom DD Θ M S ρ ↔ store_dom DD Θ M S' ρ.
  Proof. done. Qed.

  (** An allocated position with no event is in [dom S], has no written
      index, and has [MaxIdx = -1]. *)
  Lemma allocated_unwritten M S ρ :
    AllocPos DD Θ M ρ → (∀ i, MkAddr ρ i ∉ addrs S) →
    store_dom DD Θ M S ρ ∧ written_at S ρ = ∅ ∧ max_idx S ρ = (-1)%Z.
  Proof.
    intros Ha Hn. assert (He : written_at S ρ = ∅).
    { apply set_eq. intros i. rewrite written_at_spec. split; [intros H; by destruct (Hn i H)|set_solver]. }
    split_and!; [done|done|]. by apply max_idx_empty_iff.
  Qed.

  Lemma RuntimeStoreWF_WriteOnce M S : RuntimeStoreWF DD Θ M S → WriteOnce S.
  Proof. by intros [_ ?]. Qed.

  (** Every event stands at a position of [dom S]. *)
  Lemma RuntimeStoreWF_event_dom M S e : RuntimeStoreWF DD Θ M S → e ∈ S → store_dom DD Θ M S (addr_pos e.1).
  Proof. intros [Hpos _] He. by apply Hpos. Qed.

  (** Stamps are unique at the documented domain. *)
  Lemma RuntimeStoreWF_Stamp_unique M S a n1 n2 :
    RuntimeStoreWF DD Θ M S → Stamp S a n1 → Stamp S a n2 → n1 = n2.
  Proof. intros H. apply Stamp_unique, (RuntimeStoreWF_WriteOnce M), H. Qed.

  Lemma RuntimeStoreWF_nil M : RuntimeStoreWF DD Θ M [].
  Proof. apply WLog_nil. Qed.

  Lemma RuntimeStoreWF_snoc M S a K :
    RuntimeStoreWF DD Θ M (snoc S a K) ↔
    RuntimeStoreWF DD Θ M S ∧ AllocPos DD Θ M (addr_pos a) ∧ a ∉ addrs S.
  Proof. apply WLog_snoc. Qed.

  (** Extending [M] by a fresh atom keeps the store well formed. *)
  Lemma RuntimeStoreWF_extend M S L R π c :
    (∀ l c', M !! l = Some c' → loc_atom l ≠ L) →
    RuntimeStoreWF DD Θ M S → RuntimeStoreWF DD Θ (<[MkLoc L (MkPos R π) := c]> M) S.
  Proof.
    intros Hfresh [Hpos Hwo]. split; [|done]. intros e He.
    destruct (Hpos e He) as (Lx & c' & Hr). exists Lx, c'. by apply MRes_extend.
  Qed.
End laws.
