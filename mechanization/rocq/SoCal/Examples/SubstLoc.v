(** * lem:subst-loc: examples

    **Valid derivations**, each substituted by [sl_tree] through
    [lem_subst_loc], with every hypothesis checked:
    - [ex_nested]: [MkP L_n^{R_n.(Node,1)}], a nested source path, with
      [R_n : Tree] mapped beneath the nonempty prefix [R_x.(MkBox,1)],
      [R_x : Box], the target atom equal to the source atom. The rule's
      descendant-set update ([a_desc]) is transported. The substituted
      subject is [MkP L_n^{R_x.(MkBox,1).(Node,1)}] ([ex_nested_subject]).
    - [ex_nested_fresh]: the same with a fresh different target atom
      [L₃₀].
    - [ex_let_update]: [Examples.TypingMore.tlet5], a T-Let whose first
      premise is a T-DataConstructor with its descendant-set update and
      whose second is the continuation [w], read at the substituted
      intermediate state: [L₅^{R₅}] to [L₅^{R_b.(Node,1)}].
    - [ex_sl_local_region]: [letregion R₉ in w], the [letregion] binder
      unrelated to the source [R₂] and the target [R_b]; the body is read
      at [Θ[R₉ ↦ P]] and keeps type agreement there.

    **Observation domains** ([ex_undefined_off]): in [ex_nested]'s
    substituted allocation environment the family at [R_x] observes at
    [(MkBox,1).(Node,1)], and nothing at [ε] or at [(MkBox,2)], although
    both are paths of [Box]: the embedded family is undefined outside the
    embedded subtree.

    **T-LetLoc-After at the source root** ([ex_after_root],
    [ex_after_root_witness]): a T-LetLoc-After instance at [R₂.ε] whose
    input pending set is empty holds, and its substitute beneath the
    nonempty prefix [(Node,1)] does not: the guard is on. With a pending
    location at [R₂.ε], the substitute holds.

    **Failures outside the hypotheses**:
    - [ex_type_disagree]: [R_b.ε] is of type [Tree], not [P]; the
      substituted constructor derivation is not valid.
    - [ex_collision]: [σ] identifies [L^{R.ε}] and the target location;
      the constraint environment's image drops both keys ([kimg]).

    **Raw families** (no derivation, not source-formed): [ex_raw_infinite]
    (a family defined at every path, also off [paths(P)]) and
    [ex_raw_partial] (defined at [ε] only). The embedding is defined
    exactly at the prefixed images of the family's own domain. [ex_unrelated_region]: an entry at another region is kept. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Subst Results.Subst KeyImage Results.KeyImage
  Results.OutputAtoms LocAction Results.LocAction Results.SubstLoc
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.

(** ** Helpers *)

Lemma TypeAt_Box1 : TypeAt DD Box [MkKey MkBox 1] Tree.
Proof. apply type_at_exact_spec. reflexivity. Qed.

Lemma TypeAt_Node1 : TypeAt DD Tree [MkKey Node 1] P.
Proof. apply type_at_exact_spec. reflexivity. Qed.

Lemma no_after (lab : TLabel) R : lrule lab ≠ RAfter → AfterOK R lab.
Proof. intros H ?????????? Hr. by destruct (H Hr). Qed.

Lemma aenv_occ_const R τ L n :
  AEnvOcc ({[R := Started (fam_const DD τ L)]} : AEnv) n → n = NRegion R ∨ n = NAtom L.
Proof.
  intros (R0 & s & Hs & [->|Ho]); apply lookup_singleton_Some in Hs as [<- <-]; [by left|].
  destruct Ho as (π & L1 & Hf & ->). apply fam_const_Some in Hf as [-> _]. by right.
Qed.

Lemma static_one Γ Σ R τ L N U n :
  StaticOcc (MkTyCtx Γ Σ ∅) (MkAlCtx {[R := Started (fam_const DD τ L)]} N U) n →
  (∃ x t, Γ !! x = Some t ∧ (n = NVar x ∨ n ∈ lty_names t)) ∨
  (∃ l, (l ∈ Σ ∨ l ∈ N ∨ l ∈ U) ∧ n ∈ loc_names l) ∨ n = NRegion R ∨ n = NAtom L.
Proof.
  unfold StaticOcc. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - left. by apply elem_of_tenv_names.
  - apply elem_of_locset_names in H as (l & ? & ?). right; left. eauto.
  - apply elem_of_cenv_names in H as (l & le & Hl & _). by rewrite lookup_empty in Hl.
  - apply aenv_occ_const in H. tauto.
  - apply elem_of_locset_names in H as (l & ? & ?). right; left. eauto.
  - apply elem_of_locset_names in H as (l & ? & ?). right; left. eauto.
Qed.

(** A decidable hypothesis that fails. *)
Ltac refute H := let T := type of H in let Hn := fresh in assert (¬ T) as Hn by by_decide; exact (Hn H).

(** A name absent from a static context with empty [Γ]. *)
Ltac static_absent H :=
  apply static_one in H as [(? & ? & Hx & _)|[(l0 & Hl0 & H)|[H|H]]];
  [by rewrite lookup_empty in Hx|
   repeat match type of Hl0 with
   | _ ∨ _ => destruct Hl0 as [Hl0|Hl0]
   | _ ∈ ∅ => by apply not_elem_of_empty in Hl0
   | _ ∈ {[_]} => apply elem_of_singleton in Hl0 as ->; refute H
   end|refute H|refute H].

(** ** A nested source path beneath a nonempty target prefix *)

Notation Rn := (MkRegion 20).
Notation Rx := (MkRegion 21).
Notation Ln := (MkAtom 20).
Notation ρn := (MkPos Rn [MkKey Node 1]).
Notation ln := (MkLoc Ln ρn).

Definition Θn : Theta := {[Rn := Tree; Rx := Box]}.
Definition An : AEnv := {[Rn := Started (fam_const DD Tree Ln)]}.
Definition jn : EJ :=
  MkEJ Θn (MkTyCtx ∅ ∅ ∅) (MkAlCtx An {[ln]} ∅) (EData MkP ln []) (MkLTy P ln) (MkAlCtx An ∅ {[ln]}).
Definition tnest : rtree TLabel := leaf (RData [] [] []) jn.

Lemma valid_tnest : TValid DD [] tnest.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - intros (l' & K & j & t & H). by rewrite lookup_empty in H.
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists Ln. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_const_singleton; [reflexivity|]. apply paths_Tree. by right.
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split; [intros ->%elem_of_singleton; by right|intros [(Hx & _ & _)| ->]; set_solver].
Qed.

Lemma cc_leaf r j : (∀ s, r ≠ RCase s) → ClauseComplete (leaf r j).
Proof.
  intros Hr [|i p] lab k Hl Hk; unfold label_at in Hl; simpl in Hl; [|by destruct i].
  injection Hl as <-. unfold case_clauses in Hk. simpl in Hk. destruct r; try done. by destruct (Hr s).
Qed.

Lemma all_leaf (P0 : TLabel → Prop) r j : P0 (MkTLabel r (JExp j)) → AllNodes P0 (leaf r j).
Proof. intros H. apply AllNodes_node. split; [done|constructor]. Qed.

(** The hypotheses at [ex_nested]'s root, for a target atom [L']. *)
Lemma nested_hyps L' : (L' = Ln ∨ ¬ (NAtom L' ∈ expr_names (EData MkP ln []) ∨
      StaticOcc (MkTyCtx ∅ ∅ ∅) (MkAlCtx An {[ln]} ∅) (NAtom L'))) →
  TValid DD [] (sl_tree Ln Rn L' Rx [MkKey MkBox 1] tnest) ∧ ClauseComplete (sl_tree Ln Rn L' Rx [MkKey MkBox 1] tnest) ∧
  tconcl (sl_tree Ln Rn L' Rx [MkKey MkBox 1] tnest) = JExp (sl_ej Ln Rn L' Rx [MkKey MkBox 1] jn).
Proof.
  intros HL. apply (lem_subst_loc DD [] tnest Θn ∅ ∅ ∅ An {[ln]} ∅ (EData MkP ln []) (MkLTy P ln) (MkAlCtx An ∅ {[ln]})).
  - apply valid_tnest.
  - by apply cc_leaf.
  - done.
  - intros [H|H]; [refute H|static_absent H].
  - done.
  - intros n Hn. simpl. by intros ?%elem_of_nil.
  - simpl. by intros ?%elem_of_nil.
  - simpl. by intros ?%elem_of_nil.
  - apply all_leaf. by apply no_after.
  - exists Tree, Box. split_and!; [reflexivity|reflexivity|apply TypeAt_Box1].
  - eexists. reflexivity.
Qed.

Example ex_nested :
  TValid DD [] (sl_tree Ln Rn Ln Rx [MkKey MkBox 1] tnest) ∧ ClauseComplete (sl_tree Ln Rn Ln Rx [MkKey MkBox 1] tnest).
Proof. destruct (nested_hyps Ln (or_introl eq_refl)) as (H1 & H2 & _). by split. Qed.

(** The substituted subject and type: the nested path below the prefix. *)
Example ex_nested_subject :
  ej_e (sl_ej Ln Rn Ln Rx [MkKey MkBox 1] jn) = EData MkP (MkLoc Ln (MkPos Rx [MkKey MkBox 1; MkKey Node 1])) [] ∧
  ej_t (sl_ej Ln Rn Ln Rx [MkKey MkBox 1] jn) = MkLTy P (MkLoc Ln (MkPos Rx [MkKey MkBox 1; MkKey Node 1])).
Proof. split; reflexivity. Qed.

Notation L30 := (MkAtom 30).

Example ex_nested_fresh :
  TValid DD [] (sl_tree Ln Rn L30 Rx [MkKey MkBox 1] tnest) ∧
  ej_e (sl_ej Ln Rn L30 Rx [MkKey MkBox 1] jn) = EData MkP (MkLoc L30 (MkPos Rx [MkKey MkBox 1; MkKey Node 1])) [].
Proof.
  split; [|reflexivity]. apply (nested_hyps L30). right. intros [H|H]; [refute H|static_absent H].
Qed.

(** ** Observation domains *)

Example ex_undefined_off :
  let A' := sl_aenv Ln Rn Ln Rx [MkKey MkBox 1] An in
  Observe DD Θn A' Rx [MkKey MkBox 1; MkKey Node 1] (OLoc (MkLoc Ln (MkPos Rx [MkKey MkBox 1; MkKey Node 1]))) ∧
  PathOf DD Box [] ∧ PathOf DD Box [MkKey MkBox 2] ∧
  (∀ o, ¬ Observe DD Θn A' Rx [] o) ∧ (∀ o, ¬ Observe DD Θn A' Rx [MkKey MkBox 2] o).
Proof.
  intros A'. split_and!.
  - exists Box. split_and!; [reflexivity|apply (PathOf_app _ [MkKey MkBox 1] Tree [MkKey Node 1]);
      [apply TypeAt_Box1|apply PathOf_iff_TypeAt; exists P; apply TypeAt_Node1]|].
    right. exists (sl_tgt Ln Rn Ln Rx [MkKey MkBox 1] An), Ln. split_and!.
    + apply slA_R'.
    + change (sl_tgt Ln Rn Ln Rx [MkKey MkBox 1] An ([MkKey MkBox 1] ++ [MkKey Node 1]) = Some Ln).
      rewrite (stg_prefix Ln Rn Ln Rx [MkKey MkBox 1] An (fam_const DD Tree Ln) [MkKey Node 1]) by reflexivity.
      apply fmap_Some. exists Ln. split; [|reflexivity]. apply fam_const_Some. split; [done|].
      apply PathOf_iff_TypeAt. exists P. apply TypeAt_Node1.
    + done.
  - constructor.
  - apply PathOf_iff_TypeAt. exists P. apply type_at_exact_spec. reflexivity.
  - intros o. by apply (Observe_sl_off Ln Rn Ln Rx [MkKey MkBox 1] DD Θn An).
  - intros o. by apply (Observe_sl_off Ln Rn Ln Rx [MkKey MkBox 1] DD Θn An).
Qed.

(** ** An unrelated local-region binder *)

Notation R9 := (MkRegion 9).
Definition Av : AEnv := {[R2 := Started (fam_const DD P Lw)]}.
Definition A9 : AEnv := <[R9 := Unstarted]> Av.
Definition e9 : Expr := ELetRegion R9 P (EVal (VVar vw)).
Definition tv9 : rtree TLabel :=
  leaf RVar (MkEJ (<[R9 := P]> Θg) (MkTyCtx Γd Σd ∅) (MkAlCtx A9 ∅ ∅) (EVal (VVar vw)) tw (MkAlCtx A9 ∅ ∅)).
Definition tlr9 : rtree TLabel :=
  RNode (MkTLabel (RLetRegion A9 ∅) (JExp (MkEJ Θg (MkTyCtx Γd Σd ∅) (MkAlCtx Av ∅ ∅) e9 tw (MkAlCtx Av ∅ ∅)))) [tv9].

Lemma valid_tlr9 : TValid DD [] tlr9.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
      split_and!; [| |unfold Fresh; by_decide| |unfold Fresh; by_decide|unfold Fresh; by_decide].
      * apply Fresh_tenv_iff. intros x t Hx. unfold Γd in Hx. map_cases Hx. split; [intros [=]|by_decide].
      * apply Fresh_locset_iff. intros x Hx. unfold Σd in Hx. apply elem_of_singleton in Hx as ->. by_decide.
      * intros Ho. apply aenv_occ_const in Ho as [Ho|Ho]; discriminate.
    + done.
    + set_solver.
    + set_solver.
    + unfold a_remove, A9. by rewrite delete_insert.
    + apply set_eq. intros x. rewrite elem_of_filter. set_solver.
  - exists tv9. split_and!; [done| |].
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σd; set_solver|tyat|reflexivity].
    + simpl. split_and!; try done.
Qed.

Ltac allnodes :=
  repeat match goal with
  | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [first [reflexivity|by apply no_after]|]
  | |- Forall _ _ => constructor
  end.

Lemma cc_tlr9 : ClauseComplete tlr9.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tlr9)
    by (unfold tlr9, tv9, leaf; allnodes). by rewrite (H p lab Hl) in Hn.
Qed.

(** The source [L_w^{R₂.ε}] goes to [L_w^{R_b.(Node,1)}], [R_b : Tree]. *)
Lemma tlr9_hyps :
  TValid DD [] (sl_tree Lw R2 Lw Rb [MkKey Node 1] tlr9) ∧ ClauseComplete (sl_tree Lw R2 Lw Rb [MkKey Node 1] tlr9) ∧
  tconcl (sl_tree Lw R2 Lw Rb [MkKey Node 1] tlr9) =
    JExp (sl_ej Lw R2 Lw Rb [MkKey Node 1] (MkEJ Θg (MkTyCtx Γd Σd ∅) (MkAlCtx Av ∅ ∅) e9 tw (MkAlCtx Av ∅ ∅))).
Proof.
  apply (lem_subst_loc DD [] tlr9 Θg Γd Σd ∅ Av ∅ ∅ e9 tw (MkAlCtx Av ∅ ∅)).
  - apply valid_tlr9.
  - apply cc_tlr9.
  - done.
  - intros [H|H]; [refute H|]. unfold Av in H.
    apply static_one in H as [(x & t & Hx & Hn)|[(l0 & Hl0 & H)|[H|H]]]; [|unfold Σd in Hl0; set_solver + Hl0 H|refute H|refute H].
    unfold Γd in Hx. apply lookup_singleton_Some in Hx as [<- <-]. destruct Hn as [Hn|Hn]; [discriminate|refute Hn].
  - by left.
  - intros n Hn Hb. cbn [expr_binders e9] in Hb. apply elem_of_list_singleton in Hb as ->. refute Hn.
  - by_decide.
  - by_decide.
  - unfold tlr9, tv9, leaf. allnodes.
  - exists P, Tree. split_and!; [reflexivity|reflexivity|apply TypeAt_Node1].
  - eexists. reflexivity.
Qed.

(** The [letregion] node is read at [Θ_g], its body at [Θ_g[R₉ ↦ P]]
    where type agreement still holds; the substituted body is
    [w : P@L_w^{R_b.(Node,1)}]. The unstarted entry at the local region
    [R₉] is kept: an unchanged unrelated region. *)
Example ex_sl_local_region :
  TValid DD [] (sl_tree Lw R2 Lw Rb [MkKey Node 1] tlr9) ∧
  judg_theta (tconcl (sl_tree Lw R2 Lw Rb [MkKey Node 1] tv9)) = <[R9 := P]> Θg ∧
  ej_t (sl_ej Lw R2 Lw Rb [MkKey Node 1]
    (MkEJ (<[R9 := P]> Θg) (MkTyCtx Γd Σd ∅) (MkAlCtx A9 ∅ ∅) (EVal (VVar vw)) tw (MkAlCtx A9 ∅ ∅))) =
    MkLTy P (MkLoc Lw (MkPos Rb [MkKey Node 1])) ∧
  sl_aenv Lw R2 Lw Rb [MkKey Node 1] A9 !! R9 = Some Unstarted ∧
  sl_aenv Lw R2 Lw Rb [MkKey Node 1] A9 !! R2 = None.
Proof.
  split_and!; [apply tlr9_hyps|reflexivity|reflexivity| |].
  - rewrite (slA_other Lw R2 Lw Rb [MkKey Node 1]) by done. unfold A9. apply lookup_insert.
  - by apply (slA_R Lw R2 Lw Rb [MkKey Node 1]).
Qed.

(** ** T-LetLoc-After at the source root *)

Notation Lk := (MkAtom 41).
Notation lk := (MkLoc Lk (MkPos R2 [])).
Notation Lp := (MkAtom 40).
Notation lp := (MkLoc Lp (MkPos R2 [])).

(** [letloc L_k^{R₂.ε} = after(P@L_w^{R₂.ε}) in w] with input pending set
    [N]. *)
Definition jaft (N : LocSet) : EJ :=
  MkEJ Θg (MkTyCtx ∅ {[lw]} ∅) (MkAlCtx Av N {[lw]}) (ELetLoc lk (LAfter tw) (EVal (VVar vw))) tw (MkAlCtx Av ∅ {[lw]}).

Lemma after_src N : lw ∉ N → (∀ x, x ∈ N → x = lp) → Rule_After DD (jaft N).
Proof.
  intros HN HNp. unfold Rule_After, jaft. simpl. split_and!.
  - done.
  - obs.
  - set_solver.
  - tyat.
  - set_solver.
  - done.
  - done.
  - intros πc Lx (τ & (τR & [= <-] & Hτ) & Hp) Hne. apply type_at_exact_spec in Hτ. injection Hτ as <-.
    by apply paths_P in Hp.
  - unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
    + unfold Fresh; by_decide.
    + apply Fresh_locset_iff. intros x ->%elem_of_singleton. by_decide.
    + unfold Fresh; by_decide.
    + intros Ho. apply aenv_occ_const in Ho as [Ho|Ho]; discriminate.
    + apply Fresh_locset_iff. intros x ->%HNp. by_decide.
    + apply Fresh_locset_iff. intros x ->%elem_of_singleton. by_decide.
  - set_solver.
  - done.
Qed.

(** With no pending location at [R₂.ε] the source rule holds and its
    substitute beneath the nonempty prefix [(Node,1)] does not: the
    substituted bound location [L_k^{R_b.(Node,1)}] has a nonempty path
    and no pending location there. *)
Example ex_after_root :
  Rule_After DD (jaft ∅) ∧ ¬ Rule_After DD (sl_ej Lw R2 Lw Rb [MkKey Node 1] (jaft ∅)).
Proof.
  split; [apply after_src; set_solver|].
  unfold Rule_After, jaft, sl_ej. cbn [ej_theta ej_ty ej_in ej_e ej_t ej_out sl_tyctx sl_alctx tc_G tc_S tc_C ac_A ac_N ac_U].
  change (ls_expr (sl_sigma Lw R2 Lw Rb [MkKey Node 1]) (ELetLoc lk (LAfter tw) (EVal (VVar vw))))
    with (ELetLoc (MkLoc Lk (MkPos Rb [MkKey Node 1])) (LAfter (MkLTy P (MkLoc Lw (MkPos Rb [MkKey Node 1]))))
      (EVal (VVar vw))).
  intros (_ & _ & _ & _ & _ & _ & Hg & _). destruct (Hg ltac:(done)) as (Lx & HLx).
  unfold sl_locset in HLx. set_solver.
Qed.

(** With the pending witness [L_p^{R₂.ε}] the substitute holds, through
    the rule transport of [lem_subst_loc]. *)
Example ex_after_root_witness :
  Rule_After DD (jaft {[lp]}) ∧ Rule_After DD (sl_ej Lw R2 Lw Rb [MkKey Node 1] (jaft {[lp]})).
Proof.
  assert (H : Rule_After DD (jaft {[lp]})) by (apply after_src; set_solver). split; [done|].
  apply (Rule_After_sl Lw R2 Lw Rb [MkKey Node 1] ltac:(done) DD Θg P Tree eq_refl eq_refl TypeAt_Node1
    ∅ {[lw]} ∅ Av {[lp]} {[lw]} _ tw (MkAlCtx Av ∅ {[lw]}) (fam_const DD P Lw)); [|reflexivity|by_decide| |exact H].
  - split; [|by left]. intros [Hn|[Hn|[Hn|Hn]]]; cbn [ej_e ej_ty ej_in ej_t ej_out] in Hn.
    + refute Hn.
    + unfold Av in Hn. static_absent Hn.
    + refute Hn.
    + destruct Hn as [Hn|[(l0 & Hl0 & Hn)%elem_of_locset_names|(l0 & Hl0 & Hn)%elem_of_locset_names]];
        cbn [ac_A ac_N ac_U] in *.
      * apply aenv_occ_const in Hn as [Hn|Hn]; discriminate.
      * set_solver.
      * apply elem_of_singleton in Hl0 as ->. refute Hn.
  - intros l t' e0 [= <- <- <-] _. exists Lp. set_solver.
Qed.

(** ** Failure outside type agreement *)

(** [tmkp] writes [MkP L₅^{R₅.ε}], [R₅ : P]; sent to [R_b.ε], [R_b : Tree],
    the target prefix [ε] is not of the source region's type [P]: type
    agreement fails, and the substituted constructor derivation is not
    valid (no [P] value stands at [R_b.ε]). *)
Example ex_type_disagree :
  ¬ TypeAt DD Tree [] P ∧ ¬ TValid DD [] (sl_tree L5 R5 L5 Rb [] (tmkp F5c)).
Proof.
  split; [intros H; apply type_at_exact_spec in H; discriminate|].
  intros H. apply adequacy_Data in H as (Hr & _).
  destruct Hr as (_ & _ & (τR & HR & Hτ) & _). cbn in HR. injection HR as <-.
  apply type_at_exact_spec in Hτ. discriminate.
Qed.

(** ** Raw: a collision outside freshness *)

(** Raw (not a source context: [R_b] occurs in it). [C] has keys
    [L_w^{R₂.ε}] and [L_w^{R_b.(Node,1)}]; [σ] sends the first to the
    second. The key image keeps neither, although both keys are bound. *)
Notation lwN := (MkLoc Lw (MkPos Rb [MkKey Node 1])).
Definition Ccol : CEnv := <[lw := LStart R2 P]> {[lwN := LStart Rb Tree]}.

Example ex_collision :
  ls_loc (sl_sigma Lw R2 Lw Rb [MkKey Node 1]) lw = ls_loc (sl_sigma Lw R2 Lw Rb [MkKey Node 1]) lwN ∧
  is_Some (Ccol !! lw) ∧ is_Some (Ccol !! lwN) ∧ sl_cenv Lw R2 Lw Rb [MkKey Node 1] Ccol !! lwN = None.
Proof.
  split_and!; [reflexivity|by eexists|by eexists|].
  unfold sl_cenv. apply lookup_kimg_None. intros k v Hk Hc. exfalso.
  revert Hc. apply not_false_iff_true, kcollides_spec. unfold Ccol in Hk.
  apply lookup_insert_Some in Hk as [[<- _]|[Hne Hk]].
  - exists lwN, (LStart Rb Tree). split_and!; [reflexivity|done|reflexivity].
  - apply lookup_singleton_Some in Hk as [<- _]. exists lw, (LStart R2 P). split_and!; [reflexivity|done|reflexivity].
Qed.

(** ** Raw families: domains of the embedding *)

(** Raw (no derivation; neither family is a shape of [P]). [f_inf] is
    defined at every path, also off [paths(P) = {ε}]; [f_part] at [ε]
    only. The embedding beneath [R_b.(Node,1)] is defined exactly at
    [(Node,1).q] for every [q] in the family's own domain: at every
    path beneath the prefix for [f_inf] (also off [paths(Tree)]), at
    [(Node,1)] alone for [f_part]; nowhere outside the prefix, since [A]
    has no family at [R_b]. *)
Definition f_inf : Family := λ _, Some Lw.
Definition f_part : Family := λ π, if decide (π = []) then Some Lw else None.

Lemma stg_dom (f : Family) q :
  sl_tgt Lw R2 Lw Rb [MkKey Node 1] {[R2 := Started f]} q =
    match strip_prefix [MkKey Node 1] q with Some q0 => f q0 | None => None end.
Proof.
  unfold sl_tgt. destruct (strip_prefix [MkKey Node 1] q) as [q0|]; [|reflexivity].
  rewrite lookup_singleton. destruct (f q0) as [a|]; [|reflexivity]. simpl. unfold sl_atom.
  destruct (decide (R2 = R2 ∧ a = Lw)) as [[_ ->]|]; reflexivity.
Qed.

Example ex_raw_infinite :
  f_inf [MkKey Node 1] = Some Lw ∧ ¬ PathOf DD P [MkKey Node 1] ∧
  (∀ q, sl_tgt Lw R2 Lw Rb [MkKey Node 1] {[R2 := Started f_inf]} ([MkKey Node 1] ++ q) = Some Lw) ∧
  (∀ q, is_Some (sl_tgt Lw R2 Lw Rb [MkKey Node 1] {[R2 := Started f_inf]} q) ↔ is_Some (strip_prefix [MkKey Node 1] q)).
Proof.
  split_and!; [done| |intros q; by rewrite stg_dom, strip_prefix_app|].
  - intros Hp. by apply paths_P in Hp.
  - intros q. rewrite stg_dom. destruct (strip_prefix [MkKey Node 1] q) as [q0|].
    + split; intros _; [exists q0|exists Lw]; reflexivity.
    + split; by intros [? ?].
Qed.

Example ex_raw_partial :
  ∀ q, is_Some (sl_tgt Lw R2 Lw Rb [MkKey Node 1] {[R2 := Started f_part]} q) ↔ q = [MkKey Node 1].
Proof.
  intros q. rewrite stg_dom. destruct (strip_prefix [MkKey Node 1] q) as [q0|] eqn:Hq.
  - apply strip_prefix_Some in Hq as ->. unfold f_part. destruct (decide (q0 = [])) as [->|Hne].
    + split; [done|by eexists].
    + split; [by intros [? ?]|]. intros Heq. exfalso. apply Hne. by apply (app_inv_head [MkKey Node 1]) in Heq.
  - split; [by intros [? ?]|]. intros ->. discriminate Hq.
Qed.

(** Raw: an entry at another region, here an arbitrary family at [R₉],
    is kept. *)
Example ex_unrelated_region :
  sl_aenv Lw R2 Lw Rb [MkKey Node 1] (<[R9 := Started f_inf]> {[R2 := Started f_part]}) !! R9 = Some (Started f_inf).
Proof. rewrite (slA_other Lw R2 Lw Rb [MkKey Node 1]) by done. apply lookup_insert. Qed.

(** ** A full tree: an allocation update and its continuation *)

(** [Examples.TypingMore.tlet5]: [let q : P@L₅^{R₅} = MkP L₅^{R₅} in w] at
    [Θ_g[R₅ ↦ P]], [R₅]'s family started. The first premise is a
    T-DataConstructor node whose rule updates the descendant set; T-Let's
    intermediate state carries its output to the continuation [w]. [σ]
    sends [L₅^{R₅}] to [L₅^{R_b.(Node,1)}], [R_b : Tree]: the substituted
    tree is valid through the update, the intermediate state and the
    continuation. *)
Lemma static_tlet5 n :
  StaticOcc (MkTyCtx Γd Σd C5) (MkAlCtx {[R5 := Started F5c]} {[l5]} ∅) n →
  n = NVar vw ∨ n ∈ lty_names tw ∨ n ∈ loc_names lw ∨ n ∈ loc_names l5 ∨ n ∈ locexpr_names (LStart R5 P) ∨
  n = NRegion R5 ∨ n = NAtom L5.
Proof.
  unfold StaticOcc. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & Hn). unfold Γd in Hx.
    apply lookup_singleton_Some in Hx as [<- <-]. tauto.
  - apply elem_of_locset_names in H as (l & Hl & Hn). unfold Σd in Hl. apply elem_of_singleton in Hl as ->. tauto.
  - apply elem_of_cenv_names in H as (l & le & Hl & Hn). unfold C5 in Hl.
    apply lookup_insert_Some in Hl as [[<- <-]|[_ Hl]]; [tauto|by rewrite lookup_empty in Hl].
  - apply aenv_occ_const in H. tauto.
  - apply elem_of_locset_names in H as (l & Hl & Hn). apply elem_of_singleton in Hl as ->. tauto.
  - apply elem_of_locset_names in H as (l & Hl & _). by apply not_elem_of_empty in Hl.
Qed.

Lemma cc_tlet5 : ClauseComplete (tlet5 F5c).
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) (tlet5 F5c))
    by (unfold tlet5, tmkp, tw2, leaf; allnodes). by rewrite (H p lab Hl) in Hn.
Qed.

Lemma tlet5_hyps :
  TValid DD [] (sl_tree L5 R5 L5 Rb [MkKey Node 1] (tlet5 F5c)) ∧
  ClauseComplete (sl_tree L5 R5 L5 Rb [MkKey Node 1] (tlet5 F5c)) ∧
  tconcl (sl_tree L5 R5 L5 Rb [MkKey Node 1] (tlet5 F5c)) =
    JExp (sl_ej L5 R5 L5 Rb [MkKey Node 1] (MkEJ Θd' (MkTyCtx Γd Σd C5) (MkAlCtx {[R5 := Started F5c]} {[l5]} ∅)
      elet tw (MkAlCtx {[R5 := Started F5c]} ∅ U5))).
Proof.
  apply (lem_subst_loc DD [] (tlet5 F5c) Θd' Γd Σd C5 {[R5 := Started F5c]} {[l5]} ∅ elet tw
    (MkAlCtx {[R5 := Started F5c]} ∅ U5)).
  - by apply valid_tlet5.
  - apply cc_tlet5.
  - done.
  - intros [H|H]; [refute H|]. apply static_tlet5 in H as [H|[H|[H|[H|[H|[H|H]]]]]]; try discriminate; refute H.
  - by left.
  - intros n Hn Hb. cbn [expr_binders elet] in Hb. revert Hn. apply elem_of_list_singleton in Hb as ->. intros Hn. refute Hn.
  - by_decide.
  - by_decide.
  - unfold tlet5, tmkp, tw2, leaf. allnodes.
  - exists P, Tree. split_and!; [reflexivity|reflexivity|apply TypeAt_Node1].
  - eexists. reflexivity.
Qed.

(** The substituted continuation [w] is read at T-Let's substituted
    intermediate state; the data node's subject and the bound type now
    stand at [R_b.(Node,1)]. *)
Example ex_let_update :
  TValid DD [] (sl_tree L5 R5 L5 Rb [MkKey Node 1] (tlet5 F5c)) ∧
  ls_expr (sl_sigma L5 R5 L5 Rb [MkKey Node 1]) elet =
    ELet vq (MkLTy P (MkLoc L5 (MkPos Rb [MkKey Node 1])))
      (EData MkP (MkLoc L5 (MkPos Rb [MkKey Node 1])) []) (EVal (VVar vw)) ∧
  label_at (sl_tree L5 R5 L5 Rb [MkKey Node 1] (tlet5 F5c)) [1] =
    sl_lab L5 R5 L5 Rb [MkKey Node 1] <$> label_at (tlet5 F5c) [1] ∧
  lrule <$> label_at (sl_tree L5 R5 L5 Rb [MkKey Node 1] (tlet5 F5c)) [] =
    Some (RLet (sl_alctx L5 R5 L5 Rb [MkKey Node 1] (MkAlCtx {[R5 := Started F5c]} ∅ U5))).
Proof.
  split_and!; [apply tlet5_hyps|reflexivity|apply lem_subst_loc_nodes|reflexivity].
Qed.
