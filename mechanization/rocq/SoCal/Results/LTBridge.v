(** * D-LetLoc-Advance-Tags: the step's data and their link to the step

    Lean [Results/PreservationLT.lean] ([BStep.letLocTags], its
    [renaming]).

    The operational reduct is the lexical [atom_rename L L_f e]
    ([SoCal.Prepare]), the document's lexical opening (def:binder-opening). The derivation
    transformation is lem:rename-atom's textual [am_expr (repl L L_f)], and
    the two agree on [e] because the redex's own binder discipline makes [L]
    no binder of [e] ([SoCal.Results.LSBridge.ls_binder_free],
    [ls_textual], which are stated for any [letloc] and are reused here).
    The atom action and its laws are [SoCal.Results.LSBridge]'s.

    - [lt_sd], [TagsStepOf]: D-LetLoc-Advance-Tags' step data: the atom
      renaming [L ↦ L_f] ([ls_ren]), no region allocated, no output
      location, the key [L_f^ρ] bound at [advanceTags L'^ρ K], the atom
      [L_f] freshened, no write, and the row [PR_Tags L_f ρ].
    - [TagsStepOf_step]: the actual step, its fresh atom, its cursor
      [c = M(L'^ρ)] and its exact reduct; [TagsStepOf_unique]: the step's
      [M''] fixes [L_f] and so the data. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Envs Resolve Typing Prepare Dynamic Results.Dynamic
  Package AtomMap Results.LSBridge.

Definition lt_sd (L Lf L' : Atom) (ρ : Pos) (K : Con) : StepData :=
  MkSD (ls_ren L Lf) [] None (Some (MkLoc Lf ρ, LAdvTags (MkLoc L' ρ) K)) [Lf] [] None (PR_Tags Lf ρ).

(** The step data of a D-LetLoc-Advance-Tags contraction of [r] to [r']
    taking [M] to [M']: [r = letloc L^ρ = advanceTags L'^ρ K in e], [L_f^ρ]
    the key the step adds to [M] (at the tag advance of a cursor), [r'] the
    lexical renaming. *)
Definition TagsStepOf (M M' : MEnv) (r r' : Expr) (sd : StepData) : Prop :=
  ∃ L ρ L' K e Lf c, r = ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e ∧ M !! MkLoc Lf ρ = None ∧
    M' = <[MkLoc Lf ρ := tag_next c]> M ∧ r' = atom_rename L Lf e ∧ sd = lt_sd L Lf L' ρ K.

Lemma TagsStepOf_step DD FD Θ S M E L ρ L' K e Θ' S' M' r' :
  BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e) Θ' S' M' r' →
  ∃ Lf c, FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e) FD (NAtom Lf) ∧
    MRes DD Θ M (MkLoc L' ρ) c ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf ρ := tag_next c]> M ∧ r' = atom_rename L Lf e ∧
    TagsStepOf M M' (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e) r' (lt_sd L Lf L' ρ K).
Proof.
  intros (Lf & c & _ & Hc & Hf & -> & -> & HM & ->)%inv_tags. cbn [loc_pos loc_atom] in HM. subst M'.
  exists Lf, c. split_and!; try done. exists L, ρ, L', K, e, Lf, c. split_and!; try done.
  destruct (M !! MkLoc Lf ρ) as [c0|] eqn:EM; [|done]. exfalso. apply (proj1 Hf).
  unfold transition_names. rewrite !elem_of_app. right. left. exact (menv_key_atom M _ c0 EM).
Qed.

(** The step's [M''] determines [L_f], and so the data. *)
Lemma TagsStepOf_unique M M' r r' sd1 sd2 : TagsStepOf M M' r r' sd1 → TagsStepOf M M' r r' sd2 → sd1 = sd2.
Proof.
  intros (L & ρ & L' & K & e & Lf & c & -> & H1 & -> & _ & ->)
         (L2 & ρ2 & L2' & K2 & e2 & Lf' & c' & Heq & H2 & HM & _ & ->).
  assert (L2 = L ∧ ρ2 = ρ ∧ L2' = L' ∧ K2 = K ∧ e2 = e) as (-> & -> & -> & -> & ->)
    by (injection Heq; intros; subst; repeat split).
  clear Heq.
  destruct (decide (Lf = Lf')) as [<-|Hne]; [done|].
  assert (H : <[MkLoc Lf ρ := tag_next c]> M !! MkLoc Lf ρ = <[MkLoc Lf' ρ := tag_next c']> M !! MkLoc Lf ρ)
    by (by rewrite HM).
  rewrite lookup_insert, lookup_insert_ne in H by congruence. congruence.
Qed.
