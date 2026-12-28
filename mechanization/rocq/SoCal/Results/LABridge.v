(** * D-LetLoc-After: the step's data and their link to the step

    Lean [Results/PreservationLA.lean] ([BStep.letLocAfter], its
    [renaming]).

    The operational reduct is the lexical [atom_rename L L_f e]
    ([SoCal.Prepare]), the document's lexical opening (def:binder-opening). The two agree on [e] because
    the redex's own binder discipline makes [L] no binder of [e]
    ([SoCal.Results.LSBridge.ls_binder_free], [ls_textual], stated for any
    [letloc] and reused here).

    - [la_sd], [AfterStepOf]: D-LetLoc-After's step data: the atom renaming
      [L ↦ L_f] ([ls_ren]), no region allocated, no output location, the key
      [L_f^ρ] bound at the redex's own [after τ'@L'^ρ], the atom [L_f]
      freshened, no write, and the row [PR_After L_f ρ]. [AfterStepOf] records
      the shape of the contraction: its cursor is not tied to the traversal
      here, which [AfterStepOf_step] and the theorems state separately.
    - [AfterStepOf_step]: the actual step: its fresh atom, the argument's
      resolution [c = M(L'^ρ)], the traversal from [c] at [ρ] and [τ'] with
      end cursor [c'], the binding [c'] and the exact reduct.
      [AfterStepOf_unique]: the step's [M''] fixes [L_f], and so the data. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Traversal Syntax Names Envs Resolve Typing Prepare
  Dynamic Results.Dynamic Package AtomMap Results.LSBridge.

Definition la_sd (L Lf L' : Atom) (ρ : Pos) (τ' : Ty) : StepData :=
  MkSD (ls_ren L Lf) [] None (Some (MkLoc Lf ρ, LAfter (MkLTy τ' (MkLoc L' ρ)))) [Lf] [] None (PR_After Lf ρ).

(** The step data of a D-LetLoc-After contraction of [r] to [r'] taking [M]
    to [M']: [L_f^ρ] the key the step adds to [M], at some cursor [c']. That
    [c'] is the traversal's end is [AfterStepOf_step]'s, not this shape's. *)
Definition AfterStepOf (M M' : MEnv) (r r' : Expr) (sd : StepData) : Prop :=
  ∃ L ρ L' τ' e Lf c', r = ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e ∧ M !! MkLoc Lf ρ = None ∧
    M' = <[MkLoc Lf ρ := c']> M ∧ r' = atom_rename L Lf e ∧ sd = la_sd L Lf L' ρ τ'.

Lemma AfterStepOf_step DD FD Θ S M E L ρ L' τ' e Θ' S' M' r' :
  BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) Θ' S' M' r' →
  ∃ Lf c c', FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) FD (NAtom Lf) ∧
    MRes DD Θ M (MkLoc L' ρ) c ∧ VWF DD S ρ c τ' c' ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf ρ := c']> M ∧ r' = atom_rename L Lf e ∧
    AfterStepOf M M' (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) r' (la_sd L Lf L' ρ τ').
Proof.
  intros (Lf & c & c' & _ & Hc & Hv & Hf & -> & -> & HM & ->)%inv_after.
  cbn [loc_pos loc_atom lty_loc lty_ty] in *. subst M'.
  exists Lf, c, c'. split_and!; try done. exists L, ρ, L', τ', e, Lf, c'. split_and!; try done.
  destruct (M !! MkLoc Lf ρ) as [c0|] eqn:EM; [|done]. exfalso. apply (proj1 Hf).
  unfold transition_names. rewrite !elem_of_app. right. left. exact (menv_key_atom M _ c0 EM).
Qed.

(** The step's [M''] determines [L_f], and so the data. *)
Lemma AfterStepOf_unique M M' r r' sd1 sd2 : AfterStepOf M M' r r' sd1 → AfterStepOf M M' r r' sd2 → sd1 = sd2.
Proof.
  intros (L & ρ & L' & τ' & e & Lf & c' & -> & H1 & -> & _ & ->)
         (L2 & ρ2 & L2' & τ2 & e2 & Lf' & c2 & Heq & H2 & HM & _ & ->).
  assert (L2 = L ∧ ρ2 = ρ ∧ L2' = L' ∧ τ2 = τ' ∧ e2 = e) as (-> & -> & -> & -> & ->)
    by (injection Heq; intros; subst; repeat split).
  clear Heq.
  destruct (decide (Lf = Lf')) as [<-|Hne]; [done|].
  assert (H : <[MkLoc Lf ρ := c']> M !! MkLoc Lf ρ = <[MkLoc Lf' ρ := c2]> M !! MkLoc Lf ρ) by (by rewrite HM).
  rewrite lookup_insert, lookup_insert_ne in H by congruence. congruence.
Qed.
