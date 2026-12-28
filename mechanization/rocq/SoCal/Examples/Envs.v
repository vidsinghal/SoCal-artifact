(** * Environment examples

    Allocation environments, location resolution and the store view over
    the declarations of [SoCal.Examples.Foundations]. They exercise the
    definitions; they are not examples of typing, admission or safety. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store
  Decide Envs Results.Envs FinEnvs Resolve Results.Resolve StoreView Examples.Foundations.

Notation R0 := (MkRegion 0).
Notation R1 := (MkRegion 1).
Notation R2 := (MkRegion 2).
Notation R3 := (MkRegion 3).
Notation La := (MkAtom 1).
Notation Lb := (MkAtom 2).
Notation Lc := (MkAtom 3).
Notation Ld := (MkAtom 4).

Definition κN1 : Key := MkKey Node 1.
Definition κB1 : Key := MkKey MkBox 1.
Definition κB2 : Key := MkKey MkBox 2.

(** [Θ = {R0 ↦ Tree, R1 ↦ Tree, R2 ↦ Box}]. *)
Definition Θ : Theta := {[ R0 := Tree; R1 := Tree; R2 := Box ]}.

(** ** The four allocation states *)

(** [R0] unstarted; [R1] started with a family defined at [ε] only
    (partial, given as a finite family); [R2] started with the constant
    family [Lb] on [paths(Box)] (total); [R3] has no entry. *)
Definition F1 : FinFamily := {[ [] := La ]}.

Definition A0 : AEnv :=
  {[ R0 := Unstarted; R1 := Started (fam_of_fin F1); R2 := Started (fam_const DD Box Lb) ]}.

(** Observations, computed and checked against the relation: exact with no
    hypothesis on the declarations. *)
Ltac obs_ok := apply observe_spec; reflexivity.
Ltac obs_none := intros ?Ho%(observe_complete); discriminate Ho.

Lemma ex_states :
  (** unstarted: [φ] at every path of [Tree], *)
  Observe DD Θ A0 R0 [] OPhi ∧ Observe DD Θ A0 R0 [κN1] OPhi ∧
  (** partial: defined at [ε], undefined at [(Node,1)], *)
  Observe DD Θ A0 R1 [] (OLoc (MkLoc La (MkPos R1 []))) ∧ (∀ o, ¬ Observe DD Θ A0 R1 [κN1] o) ∧
  (** total: the started atom at every path of [Box], *)
  Observe DD Θ A0 R2 [κB1; κN1] (OLoc (MkLoc Lb (MkPos R2 [κB1; κN1]))) ∧
  Observe DD Θ A0 R2 [κB2] (OLoc (MkLoc Lb (MkPos R2 [κB2]))) ∧
  (** no entry: undefined, not [φ]. *)
  (∀ o π, ¬ Observe DD Θ A0 R3 π o).
Proof.
  split_and!; try obs_ok.
  - intros o. obs_none.
  - intros o π. apply Observe_no_entry. reflexivity.
Qed.

(** Undefined outside the paths of the region's type: [(Node, 2)] is a
    self-recursive key, [(Node, 1).(Node, 1)] is no path of [Tree]; and
    defined at a path of [Tree] at an unstarted region. *)
Lemma ex_undefined_paths o :
  ¬ Observe DD Θ A0 R0 [MkKey Node 2] o ∧ ¬ Observe DD Θ A0 R0 [κN1; κN1] o ∧
  ¬ Observe DD Θ A0 R2 [κB1; MkKey Node 2] o.
Proof. split_and!; obs_none. Qed.

(** The family at [R1] is partial, so [A0] is not of its sort, though its
    shape is: every family stays on the paths of its region's type. *)
Lemma ex_partial_not_of_sort : ¬ AOfSort DD Θ A0.
Proof.
  intros Hs. destruct (Hs R1 (fam_of_fin F1) eq_refl) as (τR & HΘ & Htot).
  injection HΘ as <-. destruct (proj2 (Htot [κN1]) ltac:(apply (paths_of_spec _ _ DD_wf); by_decide)) as [? H].
  discriminate H.
Qed.

Lemma ex_shape : AShape DD Θ A0.
Proof.
  intros R f Ha. unfold A0 in Ha.
  apply lookup_insert_Some in Ha as [[<- [=]]|[_ Ha]].
  apply lookup_insert_Some in Ha as [[<- [= <-]]|[_ Ha]].
  - exists Tree. split; [reflexivity|]. intros π L Hf.
    unfold fam_of_fin, F1 in Hf. apply lookup_singleton_Some in Hf as [<- _]. constructor.
  - apply lookup_singleton_Some in Ha as [<- [= <-]].
    exists Box. split; [reflexivity|]. intros π L Hf. by apply fam_const_Some in Hf as [_ ?].
Qed.

(** Agreement needs both observations defined: [A0] agrees with itself at
    a [φ] position, and with nothing at [R3]. *)
Lemma ex_agreement A : ObsAgree DD Θ A0 A0 R0 [] ∧ ¬ ObsAgree DD Θ A0 A R3 [].
Proof.
  split.
  - exists OPhi. split; obs_ok.
  - apply ObsAgree_undefined_l. intros o. apply Observe_no_entry. reflexivity.
Qed.

(** ** Three distinct states with no defined observation in common

    At [R1] an empty started family, at [R0] [φ], at [R3] no entry. The
    empty family and the missing entry are both unobservable at every path,
    yet the three environments obtained by changing [R1]'s state are
    pairwise inequivalent, and insertion tells the missing entry apart. *)
Definition A_empty : AEnv := {[ R0 := Unstarted; R1 := Started (λ _, None) ]}.

Lemma ex_distinct_states :
  (∀ π o, ¬ Observe DD Θ A_empty R1 π o) ∧ (∀ π o, ¬ Observe DD Θ (delete R1 A_empty) R1 π o) ∧
  Observe DD Θ (<[R1 := Unstarted]> A_empty) R1 [] OPhi ∧
  ¬ AEnvEq A_empty (delete R1 A_empty) ∧ ¬ AEnvEq A_empty (<[R1 := Unstarted]> A_empty) ∧
  ¬ AEnvEq (delete R1 A_empty) (<[R1 := Unstarted]> A_empty) ∧
  a_insert A_empty R1 = None ∧ is_Some (a_insert (delete R1 A_empty) R1).
Proof.
  split_and!.
  - intros π o (τR & _ & _ & [[Ha _]|(f & L & Ha & Hf & _)]); unfold A_empty in Ha;
      rewrite lookup_insert_ne, lookup_singleton in Ha by done.
    + discriminate Ha.
    + injection Ha as <-. discriminate Hf.
  - intros π o. apply Observe_no_entry. apply lookup_delete.
  - obs_ok.
  - intros H. specialize (H R1). by rewrite lookup_delete in H.
  - intros H. specialize (H R1). by rewrite lookup_insert in H.
  - intros H. specialize (H R1). by rewrite lookup_delete, lookup_insert in H.
  - reflexivity.
  - by eexists.
Qed.

(** ** The operations *)

(** Insertion is defined only at a region with no entry. *)
Lemma ex_insert :
  a_insert A0 R0 = None ∧ a_insert A0 R3 = Some (<[R3 := Unstarted]> A0).
Proof. split; reflexivity. Qed.

(** Point and descendant updates are undefined at an unstarted region and
    at a missing one: they never start a region. *)
Lemma ex_updates_unstarted :
  a_point DD Θ A0 R0 [] Lc = None ∧ a_desc DD Θ A0 R0 [] Lc = None ∧
  a_point DD Θ A0 R3 [] Lc = None ∧ a_desc DD Θ A0 R3 [] Lc = None.
Proof. split_and!; reflexivity. Qed.

(** A point update at [R1.(Node,1)]: defined there afterwards; [ε] keeps its
    atom. *)
Definition A1 : AEnv := default ∅ (a_point DD Θ A0 R1 [κN1] Lc).

Lemma ex_point :
  a_point DD Θ A0 R1 [κN1] Lc = Some A1 ∧
  Observe DD Θ A1 R1 [κN1] (OLoc (MkLoc Lc (MkPos R1 [κN1]))) ∧
  Observe DD Θ A1 R1 [] (OLoc (MkLoc La (MkPos R1 []))).
Proof. split_and!; [reflexivity|obs_ok..]. Qed.

(** A descendant-set update at [R2.(MkBox,1)]: [(MkBox,1)] itself and its
    descendant [(MkBox,1).(Node,1)] observe [Ld]; [ε] and [(MkBox,2)], outside
    the descendant set, keep [Lb]. *)
Definition A2 : AEnv := default ∅ (a_desc DD Θ A0 R2 [κB1] Ld).

Lemma ex_desc :
  a_desc DD Θ A0 R2 [κB1] Ld = Some A2 ∧
  Observe DD Θ A2 R2 [κB1] (OLoc (MkLoc Ld (MkPos R2 [κB1]))) ∧
  Observe DD Θ A2 R2 [κB1; κN1] (OLoc (MkLoc Ld (MkPos R2 [κB1; κN1]))) ∧
  Observe DD Θ A2 R2 [] (OLoc (MkLoc Lb (MkPos R2 []))) ∧
  Observe DD Θ A2 R2 [κB2] (OLoc (MkLoc Lb (MkPos R2 [κB2]))).
Proof. split_and!; [reflexivity|obs_ok..]. Qed.

(** ** Runtime resolution *)

(** One binding, at the root of [R2] (a [Box]). *)
Definition M0 : MEnv := {[ MkLoc La (MkPos R2 []) := cBox 0 3 1 1 ]}.

Lemma ex_M0_wf : MWF DD Θ M0.
Proof.
  split.
  - intros k c Hk. unfold M0 in Hk. apply lookup_singleton_Some in Hk as [<- <-]. exists Box, Box.
    split_and!; [reflexivity|constructor|apply cBox_IsCursor].
  - intros l1 l2 c1 c2 H1 H2 _. unfold M0 in H1, H2. apply lookup_singleton_Some in H1 as [<- _].
    by apply lookup_singleton_Some in H2 as [<- _].
Qed.

(** Exact resolution at the key, and descendant resolution below it, by
    projection. *)
Lemma ex_resolve :
  MRes DD Θ M0 (MkLoc La (MkPos R2 [])) (cBox 0 3 1 1) ∧
  MRes DD Θ M0 (MkLoc La (MkPos R2 [κB1; κN1])) (cP 1) ∧
  MRes DD Θ M0 (MkLoc La (MkPos R2 [κB2])) (cP 1).
Proof.
  split_and!.
  - apply MRes_exact; [apply ex_M0_wf|reflexivity].
  - exists [], [κB1; κN1], Box, Box, (cBox 0 3 1 1). split_and!; try reflexivity.
    + constructor.
    + apply (TypeAt_PathOf _ _ _ typeAt_box_p).
  - exists [], [κB2], Box, Box, (cBox 0 3 1 1). split_and!; try reflexivity.
    + constructor.
    + econstructor; [by apply Fac_Box; right|apply tof_MkBox_2|constructor].
Qed.

(** No other atom resolves there: [Lb] has no binding. *)
Lemma ex_resolve_other_atom c : ¬ MRes DD Θ M0 (MkLoc Lb (MkPos R2 [])) c.
Proof.
  intros (π0 & π1 & τR & τ0 & d & Hd & _). unfold M0 in Hd.
  apply lookup_singleton_Some in Hd as [Heq _]. discriminate Heq.
Qed.

(** Two keys at different positions carrying one atom violate formation. *)
Definition M_bad : MEnv := {[ MkLoc La (MkPos R2 []) := cBox 0 0 0 0; MkLoc La (MkPos R0 []) := cTree 0 0 ]}.

Lemma ex_repeated_atom : ¬ MAtomsUnique M_bad.
Proof.
  apply (MAtomsUnique_violation _ (MkLoc La (MkPos R2 [])) (MkLoc La (MkPos R0 [])) (cBox 0 0 0 0) (cTree 0 0));
    [reflexivity|reflexivity|discriminate|reflexivity].
Qed.

(** The allocated positions of [M0]: the four paths of [Box] below its one
    binding. *)
Lemma ex_alloc_positions :
  alloc_positions DD Θ M0 = [MkPos R2 []; MkPos R2 [κB1]; MkPos R2 [κB1; κN1]; MkPos R2 [κB2]].
Proof. reflexivity. Qed.

(** ** The store view *)

(** One event: [MkBox]'s tag at [R2.ε[0]]. *)
Definition S0 : Store := [(MkAddr (MkPos R2 []) 0, MkBox)].

(** [R2.(MkBox,2)] is allocated but unwritten: it is in [dom S], holds no
    event, and [MaxIdx] is [-1] there; at [R2.ε], [MaxIdx] is [0]; and the
    store is well formed at [M0]. *)
Lemma ex_store_view :
  store_dom DD Θ M0 S0 (MkPos R2 [κB2]) ∧ written_at S0 (MkPos R2 [κB2]) = ∅ ∧
  max_idx S0 (MkPos R2 [κB2]) = (-1)%Z ∧
  max_idx S0 (MkPos R2 []) = 0%Z ∧ cells S0 = 1 ∧
  RuntimeStoreWF DD Θ M0 S0.
Proof.
  assert (Ha : AllocPos DD Θ M0 (MkPos R2 [κB2])) by (eexists; eexists; apply ex_resolve).
  assert (Hn : ∀ i, MkAddr (MkPos R2 [κB2]) i ∉ addrs S0).
  { intros i Hi. unfold addrs in Hi. simpl in Hi. apply elem_of_list_singleton in Hi. discriminate. }
  destruct (allocated_unwritten M0 S0 _ Ha Hn) as (Hd & Hw & Hm).
  split_and!; try done; try reflexivity.
  split.
  - intros e He. apply elem_of_list_singleton in He as ->. simpl.
    exists La, (cBox 0 3 1 1). apply ex_resolve.
  - by_decide.
Qed.

(** After a second write at [R2.ε[3]], [MaxIdx] there is [3], and it is
    unchanged elsewhere. *)
Lemma ex_max_idx_snoc :
  max_idx (snoc S0 (MkAddr (MkPos R2 []) 3) MkBox) (MkPos R2 []) = 3%Z ∧
  max_idx (snoc S0 (MkAddr (MkPos R2 []) 3) MkBox) (MkPos R2 [κB2]) = (-1)%Z.
Proof. split; reflexivity. Qed.
