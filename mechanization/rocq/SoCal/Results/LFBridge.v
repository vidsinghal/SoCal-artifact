(** * D-LetLoc-Advance-Field: the step's data and their link to the step

    Lean [Results/PreservationLF.lean] ([BStep.letLocField], its
    [renaming]).

    The operational reduct is the lexical [atom_rename L L_f e]
    ([SoCal.Prepare]), the document's lexical opening (def:binder-opening). The two agree on [e] because
    the redex's own binder discipline makes [L] no binder of [e]
    ([SoCal.Results.LSBridge.ls_binder_free], [ls_textual], stated for any
    [letloc] and reused here).

    - [lf_sd], [FieldStepOf]: D-LetLoc-Advance-Field's step data: the atom
      renaming [L ↦ L_f] ([ls_ren]), no region allocated, no output
      location, the key [L_f^ρ] bound at the redex's own
      [advanceField L'^ρ (K,j) τ'@L_0^{ρ.(K,j)}], the atom [L_f]
      freshened, no write, and the row [PR_Field L_f ρ].
    - [FieldStepOf_step]: the actual step: its fresh atom, the argument's
      resolution [c = M(L'^ρ)], the projection [c_K] at the selected
      field, the traversal from [c_K] at [ρ.(K,j)] and the annotation's
      type with its end cursor [g], the replacement binding and the exact
      reduct. The annotation's location is the redex's own syntax; nothing
      here resolves it. [FieldStepOf_unique]: the step's [M''] fixes [L_f],
      and so the data. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Traversal Syntax Names Envs Resolve Typing Prepare
  Dynamic Results.Dynamic Package AtomMap Results.LSBridge.

Definition lf_sd (L Lf L' : Atom) (ρ : Pos) (K : Con) (j : nat) (t0 : LTy) : StepData :=
  MkSD (ls_ren L Lf) [] None (Some (MkLoc Lf ρ, LAdvField (MkLoc L' ρ) K j t0)) [Lf] [] None (PR_Field Lf ρ).

(** The step data of a D-LetLoc-Advance-Field contraction of [r] to [r']
    taking [M] to [M']: [L_f^ρ] the key the step adds to [M], bound at a
    replacement [replace c (K,j) g]. That [c = M(L'^ρ)] and that [g] is the
    traversal's end are [FieldStepOf_step]'s, not this shape's. *)
Definition FieldStepOf (M M' : MEnv) (r r' : Expr) (sd : StepData) : Prop :=
  ∃ L ρ L' K j t0 e Lf c g, r = ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e ∧ M !! MkLoc Lf ρ = None ∧
    M' = <[MkLoc Lf ρ := replace c (MkKey K j) g]> M ∧ r' = atom_rename L Lf e ∧ sd = lf_sd L Lf L' ρ K j t0.

Lemma FieldStepOf_step DD FD Θ S M E L ρ L' K j t0 e Θ' S' M' r' :
  BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) Θ' S' M' r' →
  ∃ Lf c cK g, FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) FD (NAtom Lf) ∧
    loc_pos (lty_loc t0) = pos_child ρ (MkKey K j) ∧
    MRes DD Θ M (MkLoc L' ρ) c ∧ proj c [MkKey K j] = Some cK ∧
    VWF DD S (pos_child ρ (MkKey K j)) cK (lty_ty t0) g ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf ρ := replace c (MkKey K j) g]> M ∧ r' = atom_rename L Lf e ∧
    FieldStepOf M M' (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j t0) e) r' (lf_sd L Lf L' ρ K j t0).
Proof.
  intros (Lf & c & cK & g & _ & Ht & Hc & HcK & Hv & Hf & -> & -> & HM & ->)%inv_field.
  cbn [loc_pos loc_atom] in *. subst M'.
  exists Lf, c, cK, g. split_and!; try done. exists L, ρ, L', K, j, t0, e, Lf, c, g. split_and!; try done.
  destruct (M !! MkLoc Lf ρ) as [c0|] eqn:EM; [|done]. exfalso. apply (proj1 Hf).
  unfold transition_names. rewrite !elem_of_app. right. left. exact (menv_key_atom M _ c0 EM).
Qed.

(** The step's [M''] determines [L_f], and so the data. *)
Lemma FieldStepOf_unique M M' r r' sd1 sd2 : FieldStepOf M M' r r' sd1 → FieldStepOf M M' r r' sd2 → sd1 = sd2.
Proof.
  intros (L & ρ & L' & K & j & t0 & e & Lf & c & g & -> & H1 & -> & _ & ->)
         (L2 & ρ2 & L2' & K2 & j2 & t2 & e2 & Lf' & c' & g' & Heq & H2 & HM & _ & ->).
  assert (L2 = L ∧ ρ2 = ρ ∧ L2' = L' ∧ K2 = K ∧ j2 = j ∧ t2 = t0 ∧ e2 = e) as (-> & -> & -> & -> & -> & -> & ->)
    by (injection Heq; intros; subst; repeat split).
  clear Heq.
  destruct (decide (Lf = Lf')) as [<-|Hne]; [done|].
  assert (H : <[MkLoc Lf ρ := replace c (MkKey K j) g]> M !! MkLoc Lf ρ =
              <[MkLoc Lf' ρ := replace c' (MkKey K j) g']> M !! MkLoc Lf ρ) by (by rewrite HM).
  rewrite lookup_insert, lookup_insert_ne in H by congruence. congruence.
Qed.
