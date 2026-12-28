(** * Finite refinement, infinite families, and freshness: examples

    The finite/production bridge on the well-formed declarations of
    [SoCal.Examples.Foundations], and the cyclic declarations [DD_cycle]
    ([data A = MkA B], [data B = MkB A]), where the start and descendant
    operations produce infinite families. These exercise definitions and
    operations; no typing derivation is checked here, and the cyclic
    T-DataConstructor instance remains source-reviewed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Decide Envs Results.Envs
  FinEnvs Results.FinEnvs Names Results.Names Examples.Foundations Examples.Envs.

(** ** Well-formed declarations: the bridge *)

(** The empty family, and the partial family defined at [ε] only, round
    trip through the production representation. *)
Lemma ex_empty_partial :
  FamEq (fam_of_fin ∅) (λ _, None) ∧
  fam_of_fin F1 [] = Some La ∧ fam_of_fin F1 [κN1] = None ∧
  fin_of_fam [[]] (fam_of_fin F1) = F1.
Proof.
  split_and!; [apply fam_of_fin_empty|reflexivity|reflexivity|].
  apply fin_of_fam_of. intros π [L HL]. unfold F1 in HL.
  apply lookup_singleton_Some in HL as [<- _]. left.
Qed.

(** The executable constant family on [paths(Box)] is the production one;
    spot values: defined at a path, undefined off the paths. *)
Lemma ex_const_bridge :
  FamEq (fam_of_fin (fin_const DD Box Lb)) (fam_const DD Box Lb) ∧
  fam_const DD Box Lb [κB1; κN1] = Some Lb ∧ fam_const DD Box Lb [κB1; MkKey Node 2] = None.
Proof. split_and!; [apply fin_const_ref, DD_wf|reflexivity|reflexivity]. Qed.

(** The executable descendant override is the production one. *)
Lemma ex_desc_bridge :
  FamEq (fam_of_fin (fin_desc_fam DD Tree [κB1] Ld (fin_const DD Box Lb)))
        (fam_desc DD Box [κB1] Ld (fam_of_fin (fin_const DD Box Lb))) ∧
  fam_desc DD Box [κB1] Ld (fam_of_fin (fin_const DD Box Lb)) [κB2] = Some Lb ∧
  fam_desc DD Box [κB1] Ld (fam_of_fin (fin_const DD Box Lb)) [κB1; κN1] = Some Ld.
Proof.
  split_and!; [|reflexivity|reflexivity]. apply fin_desc_fam_ref; [apply DD_wf|].
  econstructor; [by apply Fac_Box; left|apply tof_MkBox_1|constructor].
Qed.

(** [A0] of [SoCal.Examples.Envs] as a finite environment: all four states,
    the partial family included. *)
Definition FA0 : FinAEnv :=
  {[ R0 := FUnstarted; R1 := FStarted F1; R2 := FStarted (fin_const DD Box Lb) ]}.

Lemma ex_fin_env : AEnvEq (aenv_of_fin FA0) A0.
Proof.
  unfold FA0, A0, aenv_of_fin. rewrite !fmap_insert, map_fmap_singleton.
  apply AEnvEq_insert; [|done]. apply AEnvEq_insert; [|done]. intros R.
  destruct (decide (R = R2)) as [->|Hne]; [rewrite !lookup_singleton; simpl; by apply fin_const_ref, DD_wf|].
  by rewrite !lookup_singleton_ne.
Qed.

(** The finite observation answers as the production one, undefinedness
    included: no entry, a non-path, a partial family's missing path. *)
Lemma ex_fin_observe :
  fin_observe DD Θ FA0 R0 [] = Some OPhi ∧
  fin_observe DD Θ FA0 R1 [] = Some (OLoc (MkLoc La (MkPos R1 []))) ∧
  fin_observe DD Θ FA0 R3 [] = None ∧
  fin_observe DD Θ FA0 R0 [MkKey Node 2] = None ∧
  fin_observe DD Θ FA0 R1 [κN1] = None.
Proof. split_and!; reflexivity. Qed.

Lemma ex_undefined_ref o :
  ¬ Observe DD Θ (aenv_of_fin FA0) R3 [] o ∧ ¬ Observe DD Θ (aenv_of_fin FA0) R1 [κN1] o.
Proof. split; apply fin_observe_None; reflexivity. Qed.

(** The finite operations, run, and their production counterparts. *)
Lemma ex_fin_ops :
  fin_point DD Θ FA0 R0 [] Lc = None ∧ fin_desc DD Θ FA0 R0 [] Lc = None ∧
  fin_insert FA0 R0 = None ∧
  opt_rel AEnvEq (aenv_of_fin <$> fin_point DD Θ FA0 R1 [κN1] Lc) (a_point DD Θ A0 R1 [κN1] Lc) ∧
  opt_rel AEnvEq (aenv_of_fin <$> fin_desc DD Θ FA0 R2 [κB1] Ld) (a_desc DD Θ A0 R2 [κB1] Ld).
Proof.
  split_and!; try reflexivity.
  - pose proof (a_point_proper (DD := DD) (Θ := Θ) _ _ R1 [κN1] Lc ex_fin_env) as H2.
    pose proof (fin_point_ref (DD := DD) (Θ := Θ) FA0 R1 [κN1] Lc) as H1.
    destruct (fin_point DD Θ FA0 R1 [κN1] Lc), (a_point DD Θ (aenv_of_fin FA0) R1 [κN1] Lc),
      (a_point DD Θ A0 R1 [κN1] Lc); simpl in *; try done. by etrans.
  - pose proof (a_desc_proper (DD := DD) (Θ := Θ) _ _ R2 [κB1] Ld ex_fin_env) as H2.
    pose proof (fin_desc_ref (DD := DD) (Θ := Θ) FA0 R2 [κB1] Ld DD_wf) as H1.
    destruct (fin_desc DD Θ FA0 R2 [κB1] Ld), (a_desc DD Θ (aenv_of_fin FA0) R2 [κB1] Ld),
      (a_desc DD Θ A0 R2 [κB1] Ld); simpl in *; try done. by etrans.
Qed.

(** The finite occurrence list and the propositional occurrence agree. *)
Lemma ex_fin_fresh :
  AEnvOcc (aenv_of_fin FA0) (NAtom La) ∧ AFresh (NAtom Lc) (aenv_of_fin FA0) ∧
  AFresh (NRegion R3) (aenv_of_fin FA0).
Proof.
  split_and!.
  - apply AEnvOcc_fin. by_decide.
  - apply AFresh_fin. unfold Fresh. by_decide.
  - apply AFresh_fin. unfold Fresh. by_decide.
Qed.

(** ** Cyclic declarations: infinite families *)

Notation TA := (MkTy 10).
Notation TB := (MkTy 11).
Notation KA := (MkCon 10).
Notation KB := (MkCon 11).

(** [DD_cycle] fails only item 4 of [⊢data]: names are unique. *)
Lemma DD_cycle_names_unique : NamesUnique DD_cycle.
Proof. split; by_decide. Qed.

(** The alternating paths [(MkA,1).(MkB,1).(MkA,1)...] of every length. *)
Fixpoint alt (n : nat) (b : bool) : Path :=
  match n with
  | 0 => []
  | S n => (if b then MkKey KA 1 else MkKey KB 1) :: alt n (negb b)
  end.

Lemma alt_length n b : length (alt n b) = n.
Proof. revert b. induction n as [|n IH]; intros b; simpl; [done|]. by rewrite IH. Qed.

Lemma alt_path (n : nat) (b : bool) : PathOf DD_cycle (if b then TA else TB) (alt n b).
Proof.
  revert b. induction n as [|n IH]; intros b; simpl; [constructor|].
  destruct b; simpl.
  - apply (PathOf_cons _ _ TB); [apply InFac_iff_fac_keys; by_decide|by_decide|apply (IH false)].
  - apply (PathOf_cons _ _ TA); [apply InFac_iff_fac_keys; by_decide|by_decide|apply (IH true)].
Qed.

Lemma TA_unbounded n : ∃ π, PathOf DD_cycle TA π ∧ n ≤ length π.
Proof. exists (alt n true). split; [apply (alt_path n true)|rewrite alt_length; lia]. Qed.

(** Claim 1: neither the constant family on [paths(A)] nor the override of
    [Desc(R, ε)] for a region of type [A] is a finite family, whatever the
    family overridden. *)
Lemma ex_cycle_not_finite L f :
  ¬ (∃ F, FamEq (fam_of_fin F) (fam_const DD_cycle TA L)) ∧
  ¬ (∃ F, FamEq (fam_of_fin F) (fam_desc DD_cycle TA [] L f)) ∧
  ¬ (∃ F, ConstFam DD_cycle TA L F).
Proof.
  split_and!.
  - apply unbounded_not_representable, TA_unbounded.
  - apply unbounded_desc_not_representable, TA_unbounded.
  - intros [F HF%ConstFam_iff_ref]. eapply (unbounded_not_representable (DD := DD_cycle)); [apply TA_unbounded|].
    by exists F.
Qed.

(** Claim 2, with the production operations: from a finite environment, a
    start and a descendant update at [R0.ε] of type [A] yield environments
    with no finite counterpart. *)
Definition CΘ : Theta := {[ R0 := TA ]}.
Definition CA0 : AEnv := {[ R0 := Started (fam_of_fin {[ [] := Lb ]}) ]}.
Definition CA_desc : AEnv := default ∅ (a_desc DD_cycle CΘ CA0 R0 [] La).
Definition CA_start : AEnv := default ∅ (a_start DD_cycle CΘ ∅ R0 La).

Lemma ex_cycle_operations :
  a_desc DD_cycle CΘ CA0 R0 [] La = Some CA_desc ∧
  a_start DD_cycle CΘ ∅ R0 La = Some CA_start ∧
  Observe DD_cycle CΘ CA_desc R0 (alt 5 true) (OLoc (MkLoc La (MkPos R0 (alt 5 true)))) ∧
  Observe DD_cycle CΘ CA_start R0 (alt 6 true) (OLoc (MkLoc La (MkPos R0 (alt 6 true)))) ∧
  (∃ A', AEnvEq (aenv_of_fin A') CA0) ∧
  ¬ (∃ A', AEnvEq (aenv_of_fin A') CA_desc) ∧ ¬ (∃ A', AEnvEq (aenv_of_fin A') CA_start).
Proof.
  split_and!; try reflexivity.
  - apply observe_spec. reflexivity.
  - apply observe_spec. reflexivity.
  - exists {[ R0 := FStarted {[ [] := Lb ]} ]}. unfold aenv_of_fin. by rewrite map_fmap_singleton.
  - intros Hrep. destruct (proj1 (aenv_representable_iff _) Hrep R0 _ eq_refl) as [l Hl].
    eapply (unbounded_desc_not_representable (DD := DD_cycle) TA La); [apply TA_unbounded|].
    apply representable_iff. by exists l.
  - intros Hrep. destruct (proj1 (aenv_representable_iff _) Hrep R0 _ eq_refl) as [l Hl].
    eapply (unbounded_not_representable (DD := DD_cycle) TA La); [apply TA_unbounded|].
    apply representable_iff. by exists l.
Qed.

(** ** Freshness on infinite families *)

(** The started environment has infinite path support but one occurring
    atom: [La] occurs, [Lb] is fresh, and the region [R0] occurs. *)
Lemma ex_const_freshness :
  AEnvOcc CA_start (NAtom La) ∧ AFresh (NAtom Lb) CA_start ∧
  AEnvOcc CA_start (NRegion R0) ∧ AFresh (NRegion R1) CA_start ∧
  AtomsFinite CA_start ∧ ∃ L, AFresh (NAtom L) CA_start.
Proof.
  assert (Hocc : ∀ a, AEnvOcc CA_start a ↔ a = NRegion R0 ∨ a = NAtom La).
  { intros a. change CA_start with (<[R0 := Started (fam_const DD_cycle TA La)]> (∅ : AEnv)).
    rewrite AEnvOcc_insert. simpl. rewrite FamOcc_const.
    split; [intros [?|[?|(? & ? & Ha & _)]]; [by left|by right|by rewrite delete_empty, lookup_empty in Ha]|].
    intros [?|?]; [by left|by right; left]. }
  assert (HA : AtomsFinite CA_start).
  { exists [La]. intros L [[=]|[= ->]]%Hocc. by left. }
  split_and!.
  - apply Hocc. by right.
  - by intros [[=]|[=]]%Hocc.
  - apply Hocc. by left.
  - by intros [[=]|[=]]%Hocc.
  - done.
  - by apply fresh_atom_exists_aenv.
Qed.

(** A family holding a different atom at every path of [A]: one region,
    shaped, infinitely many atoms, and no fresh atom. Finitely many regions
    do not make an atom fresh. *)
Definition fam_all : Family := λ π, if decide (PathOf DD_cycle TA π) then Some (MkAtom (length π)) else None.
Definition CA_all : AEnv := {[ R0 := Started fam_all ]}.

Lemma ex_no_fresh_atom :
  AShape DD_cycle CΘ CA_all ∧ size (dom CA_all) = 1 ∧
  ¬ AtomsFinite CA_all ∧ ¬ ∃ L, AFresh (NAtom L) CA_all.
Proof.
  assert (Hall : ∀ L, AEnvOcc CA_all (NAtom L)).
  { intros [n]. exists R0, (Started fam_all). split; [apply lookup_singleton|right].
    exists (alt n true), (MkAtom n). split; [|done]. unfold fam_all.
    rewrite decide_True by apply (alt_path n true). by rewrite alt_length. }
  split_and!.
  - intros R f Ha. unfold CA_all in Ha. apply lookup_singleton_Some in Ha as [<- [= <-]].
    exists TA. split; [reflexivity|]. intros π L. unfold fam_all.
    by destruct (decide (PathOf DD_cycle TA π)).
  - unfold CA_all. by rewrite dom_singleton_L, size_singleton.
  - intros Hfin. destruct (fresh_atom_exists_aenv _ Hfin) as [L HL]. by apply HL.
  - intros [L HL]. by apply HL.
Qed.
