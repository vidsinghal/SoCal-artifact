(** * lem:inert-restore: restoring inert keys preserves store well-formedness

    Lean [Results/InertRestore.lean]: [AEnv.restoreSet], [aobs_restore_loc],
    [lem_inert_restore].

    [a_restore Q A] is [A[R_d ↦ φ | R_d ∈ Q]], read where no member of [Q]
    is a key of [A] (the lemma's hypothesis): stdpp's left-biased union with
    the map sending every member of [Q] to [φ], so an entry [A] already
    carries is unchanged.

    Four readings are kept apart ([restore_new_key], [observe_missing],
    [observe_unstarted], [observe_off_paths]):
    - a region missing from [A]: no entry, every observation at it
      undefined;
    - an unstarted entry: the map's value [φ] at the key, the observation
      [φ] at every path of the region's type;
    - an undefined positional observation: at a missing region, or off the
      paths of the region's type, unstarted or not;
    - a region with no runtime resolutions ([Unresolved], item
      inert:unresolved): a fact about [M], independent of [A].

    The clause audit ([inert_restore_storewf]): the extension adds keys and
    changes no entry [A] carried. At a restored key the map holds [φ], so
    the observation there is [φ] or undefined, never a location
    ([observe_restore_loc]). Of StoreWF's fourteen clauses:
    - swf:complete, swf:creal, swf:nursery, swf:claims-walk,
      swf:claims-cover, swf:claims-disjoint, swf:chains' first two
      conjuncts, swf:node-order, swf:cursor-cut and swf:nursery-cross read
      no allocation environment: the hypothesis's directly;
    - awf:unstarted gains an instance at each restored key: what it asks
      there ([M] resolves no location of that region at a path of its type)
      is the lemma's hypothesis on [Q]; at every other key it is the
      hypothesis's;
    - awf:entry, swf:chains' third conjunct, swf:entry-max, swf:straddler
      and swf:member-front (universal: its existence half and its
      inequality half alike) are guarded by an observation that is a
      location; those are the same before and after.
    Neither ⊢wfdecl nor the write log is used ([lem_inert_restore] keeps
    them as the source states them), nor lem:unstarted-empty: no clause
    guarded by a location observation can be triggered at a restored key,
    so no member of [N] or [U] needs to be shown absent from it. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Names Envs Results.Envs Resolve StoreView Traversal
  Deriv Typing Results.Typing Alloc StoreWF Results.Restriction.

(** ** Restoring keys *)

Definition a_restore (Q : gset Region) (A : AEnv) : AEnv := A ∪ gset_to_gmap Unstarted Q.

Lemma a_restore_old Q A R s : A !! R = Some s → a_restore Q A !! R = Some s.
Proof. intros H. unfold a_restore. by apply lookup_union_Some_l. Qed.

Lemma a_restore_new Q A R : A !! R = None → R ∈ Q → a_restore Q A !! R = Some Unstarted.
Proof. intros H HR. unfold a_restore. apply lookup_union_Some_raw. right. split; [done|]. by apply lookup_gset_to_gmap_Some. Qed.

Lemma a_restore_out Q A R : R ∉ Q → a_restore Q A !! R = A !! R.
Proof.
  intros HR. destruct (A !! R) eqn:E; [by apply a_restore_old|]. unfold a_restore. apply lookup_union_None.
  split; [done|]. by apply lookup_gset_to_gmap_None.
Qed.

Lemma a_restore_cases Q A R s :
  a_restore Q A !! R = Some s → A !! R = Some s ∨ (A !! R = None ∧ R ∈ Q ∧ s = Unstarted).
Proof.
  unfold a_restore. intros [H|[H1 H2]]%lookup_union_Some_raw; [by left|right].
  apply lookup_gset_to_gmap_Some in H2 as [? <-]. done.
Qed.

(** A restored key: a missing region becomes an unstarted entry. *)
Lemma restore_new_key Q A R : R ∈ Q → A !! R = None → a_restore Q A !! R = Some Unstarted ∧ A !! R ≠ Some Unstarted.
Proof. intros HR H. split; [by apply a_restore_new|by rewrite H]. Qed.

(** Restoring what the removal dropped, at unstarted entries. *)
Lemma a_restore_drop Q A : (∀ R, R ∈ Q → A !! R = Some Unstarted) → a_restore Q (a_drop Q A) = A.
Proof.
  intros H. apply map_eq. intros R. destruct (decide (R ∈ Q)) as [HR|HR].
  - rewrite (H R HR). apply a_restore_new; [by apply a_drop_in|done].
  - rewrite a_restore_out by done. by apply a_drop_out.
Qed.

(** The same, up to pointwise equality. *)
Lemma a_restore_eq Q A B : AEnvEq B (a_drop Q A) → (∀ R, R ∈ Q → A !! R = Some Unstarted) → AEnvEq (a_restore Q B) A.
Proof.
  intros HB HQ R. destruct (decide (R ∈ Q)) as [HR|HR].
  - assert (HBn : B !! R = None).
    { specialize (HB R). rewrite a_drop_in in HB by done. by destruct (B !! R). }
    rewrite a_restore_new, HQ by done. done.
  - rewrite a_restore_out by done. specialize (HB R). by rewrite a_drop_out in HB.
Qed.

Section observe.
  Context (DD : Decls) (Θ : Theta).

  (** The four readings. *)
  Lemma observe_missing A R π : A !! R = None → ¬ ∃ o, Observe DD Θ A R π o.
  Proof. intros H (o & τR & _ & _ & [[H1 _]|(f & L & H1 & _)]); congruence. Qed.

  Lemma observe_unstarted A R π : A !! R = Some Unstarted → PathsReg DD Θ R π → Observe DD Θ A R π OPhi.
  Proof. intros H (τR & HR & Hp). exists τR. split_and!; [done|done|]. by left. Qed.

  Lemma observe_off_paths A R π : ¬ PathsReg DD Θ R π → ¬ ∃ o, Observe DD Θ A R π o.
  Proof. intros H (o & τR & HR & Hp & _). apply H. by exists τR. Qed.

  (** At an unstarted entry no observation is a location. *)
  Lemma observe_unstarted_loc A R π E : A !! R = Some Unstarted → ¬ Observe DD Θ A R π (OLoc E).
  Proof. intros H (τR & _ & _ & [[_ ?]|(f & L & Hf & _)]); congruence. Qed.

  (** Location observations are unchanged by restoration. *)
  Lemma observe_restore_loc Q A R π E : Observe DD Θ (a_restore Q A) R π (OLoc E) ↔ Observe DD Θ A R π (OLoc E).
  Proof.
    split.
    - intros (τR & HR & Hp & [[_ ?]|(f & L & Hf & HL & Ho)]); [done|].
      apply a_restore_cases in Hf as [Hf|(_ & _ & ?)]; [|done].
      exists τR. split_and!; [done|done|]. right. by exists f, L.
    - intros (τR & HR & Hp & [[_ ?]|(f & L & Hf & HL & Ho)]); [done|].
      exists τR. split_and!; [done|done|]. right. exists f, L. split_and!; [by apply a_restore_old|done|done].
  Qed.

  (** ** lem:inert-restore *)

  (** The clause audit, at the hypotheses the clauses use: no member of [Q]
      a key of [A], and [M] resolving no location of a member at a path of
      its type. *)
  Theorem inert_restore_storewf Σ C A N U M S (Q : gset Region) :
    StoreWF DD Θ Σ C A N U M S →
    (∀ R, R ∈ Q → A !! R = None) →
    (∀ R, R ∈ Q → ∀ Lx π, PathsReg DD Θ R π → ¬ MDef DD Θ M (MkLoc Lx (MkPos R π))) →
    StoreWF DD Θ Σ C (a_restore Q A) N U M S.
  Proof.
    intros (H1 & H2 & (Hu & He) & H4 & H5 & H6 & H7 & (Hc1 & Hc2 & Hc3) & H9 & H10 & H11 & H12 & H13 & H14) HQ HM.
    assert (Ho : ∀ R π E, Observe DD Θ (a_restore Q A) R π (OLoc E) → Observe DD Θ A R π (OLoc E)).
    { intros R π E. apply observe_restore_loc. }
    split_and!; try done.
    - split.
      + (* awf:unstarted: a new instance at each restored key *)
        intros R HR (Lx & π & c & Hp & Hc). destruct (A !! R) as [s|] eqn:E.
        * rewrite (a_restore_old Q A R s E) in HR. injection HR as ->. apply (Hu R E). by exists Lx, π, c.
        * apply a_restore_cases in HR as [HR|(_ & HRQ & _)]; [congruence|]. apply (HM R HRQ Lx π Hp). by exists c.
      + (* awf:entry: guarded by a location observation *)
        intros R π E HO. exact (He R π E (Ho _ _ _ HO)).
    - split_and!; [done|done|]. intros R π E HO. exact (Hc3 R π E (Ho _ _ _ HO)).
    - intros R π E x cx cE HO. apply (H9 R π E x cx cE), Ho, HO.
    - intros R π E x HO. apply (H12 R π E x), Ho, HO.
    - intros R π E lx HO. apply (H13 R π E lx), Ho, HO.
  Qed.

  (** As the source states it: [⊢wfdecl], [S] a write log at [M]'s
      allocated positions, [Q_r] none of them a key of [A], [M] resolving no
      [L_x^{R_d.π}], [π ∈ paths(τ_{R_d})]. *)
  Theorem lem_inert_restore Σ C A N U M S (Q : gset Region) :
    WfDecl DD → WLog (AllocPos DD Θ M) S →
    StoreWF DD Θ Σ C A N U M S →
    (∀ R, R ∈ Q → A !! R = None) →
    (∀ R, R ∈ Q → ∀ Lx π, PathsReg DD Θ R π → ¬ MDef DD Θ M (MkLoc Lx (MkPos R π))) →
    StoreWF DD Θ Σ C (a_restore Q A) N U M S.
  Proof. intros _ _. apply inert_restore_storewf. Qed.

  (** Item inert:unresolved gives the hypothesis on [M] (at every path, so at
      the paths of the region's type). *)
  Lemma unresolved_paths M R : Unresolved DD Θ M R → ∀ Lx π, PathsReg DD Θ R π → ¬ MDef DD Θ M (MkLoc Lx (MkPos R π)).
  Proof. intros H Lx π _. apply H. Qed.
End observe.
