(** * lem:unstarted-empty: a region with no resolved location carries no member

    The Rocq counterpart of Lean's [lem_unstarted_empty] and
    [lem_unstarted_empty_unstarted] ([Results/StoreBasics.lean]).

    The hypothesis on [M] is about resolution ([MRes], def:mresolve), not
    about [M]'s keys: [NoResolutionAt DD Θ M R] says that [M] resolves no
    [L_x^{R.π}] at any atom [L_x] and any [π ∈ paths(τ_R)], projected
    descendants of a key included. A position of [R]'s family is [R.π]
    with [π ∈ paths(τ_R)] ([InFamily]).

    - [unstarted_empty_core]: from swf:nursery and swf:claims-walk alone,
      which make [M] defined at every member of [N] and of [U], no member of
      either stands at a position of [R]'s family.
    - [lem_unstarted_empty]: the source's statement, with its write-log
      hypothesis, which the proof does not read.
    - [lem_unstarted_empty_unstarted]: the source's "in particular", at
      [⊢data] (not read), full [StoreWF] (of which awf:unstarted,
      swf:nursery and swf:claims-walk are read) and [A(R) = φ]: the
      hypothesis on [M] is awf:unstarted at [R]; [A] observes [φ] at every
      path of [paths(τ_R)], and no location there; and the core's
      conclusion.

    Five situations kept apart.
    - No map key: [no_key_no_resolution] derives [NoResolutionAt] from the
      absence of every key in region [R], at any path. The absence of the
      one direct key [L_x^{R.π}] is not enough: a key at a proper prefix
      resolves [L_x^{R.π}] by projection
      ([Examples.UnstartedEmpty.exue_projected]).
    - No resolved location: [NoResolutionAt] itself, the core's hypothesis.
    - A region outside [Θ]: [outside_theta] — [R]'s family is empty, the
      hypothesis and the conclusion are vacuous, and [A] observes nothing
      at [R], not even [φ].
    - A missing allocation key, [A(R)] undefined: [missing_alloc_key] — no
      observation at [R], and awf:unstarted says nothing about [R]
      ([Examples.UnstartedEmpty.exue_missing_key]: [M] may resolve there).
    - An unstarted allocation entry, [A(R) = φ]: awf:unstarted gives
      [NoResolutionAt] and [A] observes [φ] at each valid path. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Envs Store Results.Store Syntax Resolve Typing Alloc StoreWF.

(** [M] resolves no [L_x^{R.π}], [π ∈ paths(τ_R)]. *)
Definition NoResolutionAt (DD : Decls) (Θ : Theta) (M : MEnv) (R : Region) : Prop :=
  ∀ Lx π, PathsReg DD Θ R π → ¬ MDef DD Θ M (MkLoc Lx (MkPos R π)).

(** [l] stands at a position of [R]'s family. *)
Definition InFamily (DD : Decls) (Θ : Theta) (R : Region) (l : Loc) : Prop :=
  pos_region (loc_pos l) = R ∧ PathsReg DD Θ R (pos_path (loc_pos l)).

Section unstarted.
  Context {DD : Decls} {Θ : Theta}.

  Lemma unstarted_empty_core S M N U R :
    Nursery DD Θ S M N → ClaimsWalk DD Θ S M U → NoResolutionAt DD Θ M R →
    (∀ l, l ∈ N → ¬ InFamily DD Θ R l) ∧ (∀ l, l ∈ U → ¬ InFamily DD Θ R l).
  Proof.
    intros Hn Hw HR. split.
    - intros [Lx [R' π]] Hl [HRe Hp]. simpl in *. subst R'. destruct (Hn _ Hl) as (c & Hc & _).
      by apply (HR Lx π Hp); exists c.
    - intros [Lx [R' π]] Hl [HRe Hp]. simpl in *. subst R'. destruct (Hw _ Hl) as (c & Hc & _).
      by apply (HR Lx π Hp); exists c.
  Qed.

  (** lem:unstarted-empty, at the source's hypotheses (the write log is
      not read). *)
  Theorem lem_unstarted_empty S M N U R :
    WLog (AllocPos DD Θ M) S →
    Nursery DD Θ S M N → ClaimsWalk DD Θ S M U → NoResolutionAt DD Θ M R →
    (∀ l, l ∈ N → ¬ InFamily DD Θ R l) ∧ (∀ l, l ∈ U → ¬ InFamily DD Θ R l).
  Proof. intros _. apply unstarted_empty_core. Qed.

  (** The "in particular" ([⊢data] is not read). *)
  Theorem lem_unstarted_empty_unstarted Σ C A N U M S R :
    WfDecl DD → StoreWF DD Θ Σ C A N U M S → A !! R = Some Unstarted →
    NoResolutionAt DD Θ M R ∧
    (∀ π, PathsReg DD Θ R π → Observe DD Θ A R π OPhi) ∧
    (∀ π l, ¬ Observe DD Θ A R π (OLoc l)) ∧
    (∀ l, l ∈ N → ¬ InFamily DD Θ R l) ∧ (∀ l, l ∈ U → ¬ InFamily DD Θ R l).
  Proof.
    intros _ Hswf HA. destruct Hswf as (_ & _ & [Hun _] & Hn & Hw & _).
    assert (HR : NoResolutionAt DD Θ M R).
    { intros Lx π Hp [c Hc]. apply (Hun R HA). by exists Lx, π, c. }
    destruct (unstarted_empty_core S M N U R Hn Hw HR) as [HN HU]. split_and!; try done.
    - intros π (τR & HΘ & Hp). exists τR. split_and!; [done|done|]. by left.
    - intros π l (τR & _ & _ & [[_ ?]|(f & L & HA' & _)]); [done|]. by rewrite HA in HA'.
  Qed.

  (** ** The five situations *)

  (** No key of [M] in region [R]: no resolution there. *)
  Lemma no_key_no_resolution M R :
    (∀ l c, M !! l = Some c → pos_region (loc_pos l) ≠ R) → NoResolutionAt DD Θ M R.
  Proof.
    intros Hk Lx π _ [c (π0 & π1 & τR & τ0 & c0 & HM & _)]. by apply (Hk _ _ HM).
  Qed.

  (** A region outside [Θ]: its family is empty, and [A] observes nothing
      there. *)
  Lemma outside_theta (A : AEnv) M R :
    Θ !! R = None →
    (∀ π, ¬ PathsReg DD Θ R π) ∧ NoResolutionAt DD Θ M R ∧ (∀ l, ¬ InFamily DD Θ R l) ∧ (∀ π o, ¬ Observe DD Θ A R π o).
  Proof.
    intros HΘ. assert (Hp : ∀ π, ¬ PathsReg DD Θ R π) by (intros π (τR & H & _); by rewrite HΘ in H).
    split_and!; [done|intros Lx π Hπ; by destruct (Hp π)|intros l [_ Hl]; by apply (Hp _ Hl)|].
    intros π o (τR & H & _). by rewrite HΘ in H.
  Qed.

  (** A missing allocation key: no observation at [R], [φ] included. *)
  Lemma missing_alloc_key (A : AEnv) R : A !! R = None → ∀ π o, ¬ Observe DD Θ A R π o.
  Proof. intros HA π o (τR & _ & _ & [[H _]|(f & L & H & _)]); by rewrite HA in H. Qed.

  (** At an unstarted entry the observation at a valid path is [φ], and
      only [φ]. *)
  Lemma unstarted_observe (A : AEnv) R π o :
    A !! R = Some Unstarted → Observe DD Θ A R π o ↔ PathsReg DD Θ R π ∧ o = OPhi.
  Proof.
    intros HA. split.
    - intros (τR & HΘ & Hp & [[_ ->]|(f & L & H & _)]); [by split; [exists τR|]|by rewrite HA in H].
    - intros [(τR & HΘ & Hp) ->]. exists τR. split_and!; [done|done|by left].
  Qed.
End unstarted.
