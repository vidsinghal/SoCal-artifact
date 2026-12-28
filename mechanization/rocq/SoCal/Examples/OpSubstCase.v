(** * D-Case's typed bridge on a three-field clause (configuration)

    The store [St_node] holds [Node(MkP, Leaf, Leaf)] at [ρ0], and
    [Ls0^{ρ0}] is its root ([SoCal.Examples.Dynamic]). The redex is
    [case Ls0^{ρ0} of Leaf → Ls0^{ρ0} | Node (x1 : P@La1^{ρ1}) (x2 : Tree@La2^{ρ0}) (x3 : Tree@La3^{ρ0}) → b],
    where [b = let z : Tree@La2^{ρ0} = x2 in Ls0^{ρ0}].
    - [tcase_t]: a valid, clause-complete derivation of the redex, at
      [Γ = ∅], [Σ = {Ls0^{ρ0}}] and empty allocation contexts.
      - T-Concrete-Loc types the scrutinee.
      - T-Pattern types each clause, and the Node clause's binders are
        fresh.
      - The body's [let] reads [x2] by T-Var.
    - [ex_case_step]: D-Case at the fresh atoms [Lf1, Lf2, Lf3] steps to
      exactly [let z : Tree@Lf2^{ρ0} = Lf2^{ρ0} in Ls0^{ρ0}].
      - The atom stage renames the annotation [La2] to [Lf2].
      - The value stage replaces [x2] by its field's location.
      - The variable binder [z] is kept, because it cannot capture.
      - The superseded representative [csub_avoiding]
        (CORRESPONDENCE-HISTORY.md#milestone-17.1) freshens [z] as well. It is
        α-equivalent and a different term.
    - [ex_case_bridge]: [dcase_bridge] types that exact reduct at the
      redex's own located type and outputs, against
      [Σ ∪ {the fresh field locations}]. Every location in that set is
      bound by the post-state's location map.
    - [ex_case_bridge_closed]: the same through
      [dcase_bridge_closed], with [CaseAtomsFixed] derived from the
      derivation ([case_atoms_fixed]) rather than supplied.
      [ex_clause_atoms_everywhere] (structural): the conclusion's form at
      every position. It is not demanding here, since the outputs are
      empty; [SoCal.Examples.Nursery.ex_zero_clause_obstruction] is the
      nontrivial counterpart.
    - [ex_case_ctx] (contextual): the same case inside
      [let z' : Tree@Ls0^{ρ0} = □ in Ls0^{ρ0}]. The tree [tctx] is the
      [let]'s derivation. [dcase_bridge_ctx] types the step's exact reduct
      at the node the context addresses (address [[0]]), with its result
      and outputs.
    - The bridge's hypotheses are each discharged here:
      - [WfDecl DD];
      - the derivation is clause-complete;
      - environment-name containment ([grounded_case]);
      - [CaseAtomsFixed] ([case_atoms_fixed_t], checked by hand here): the result [Tree@Ls0^{ρ0}]
        and the empty outputs name no annotation atom. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Resolve Traversal Results.Traversal Deriv Results.Deriv Typing Results.Typing Rename
  Results.Rename Subst Results.Subst CASubst Results.CASubst OpSubst Results.OpSubst Prepare Results.Prepare
  Coherent Dynamic Results.Dynamic Results.OutputAtoms Results.SubstBridge Results.Nursery Results.CaseAtoms
  Results.Descent Examples.Foundations Examples.TypingLib
  Examples.Typing Examples.Traversal Examples.Subst Examples.Layout Examples.Dynamic.

Notation zc := (MkVar 14).
Notation tLa2 := (MkLTy Tree (MkLoc La2 ρ0)).

Definition s0 : LTy := MkLTy Tree ls0.
Definition Σ0 : LocSet := {[ls0]}.
Definition G0 : TyCtx := MkTyCtx ∅ Σ0 ∅.
Definition Ω0 : AlCtx := MkAlCtx ∅ ∅ ∅.

Definition body_t : Expr := ELet zc tLa2 (EVal (VVar x2)) (EVal (VLoc ls0)).
Definition pats_t : list Pat := [PClause Leaf [] (EVal (VLoc ls0)); PClause Node bs_n body_t].
Definition r_case : Expr := ECase (VLoc ls0) pats_t.

Definition jc (G : TyCtx) (e : Expr) (t : LTy) : EJ := MkEJ Θ_n G Ω0 e t Ω0.
Definition G1 : TyCtx := MkTyCtx (bind_vars ∅ bs_n) (bind_locs Σ0 bs_n) ∅.

Definition tscr : rtree TLabel := RNode (MkTLabel RConcLoc (JExp (jc G0 (EVal (VLoc ls0)) s0))) [].
Definition tclL : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θ_n s0 G0 Ω0 (PClause Leaf [] (EVal (VLoc ls0))) s0 Ω0)))
    [RNode (MkTLabel RConcLoc (JExp (jc (MkTyCtx (bind_vars ∅ []) (bind_locs Σ0 []) ∅) (EVal (VLoc ls0)) s0))) []].
Definition tvar : rtree TLabel := RNode (MkTLabel RVar (JExp (jc G1 (EVal (VVar x2)) tLa2))) [].
Definition tret : rtree TLabel :=
  RNode (MkTLabel RConcLoc (JExp (jc (MkTyCtx (<[zc := tLa2]> (bind_vars ∅ bs_n)) (bind_locs Σ0 bs_n ∪ {[MkLoc La2 ρ0]}) ∅)
    (EVal (VLoc ls0)) s0))) [].
Definition tlet : rtree TLabel := RNode (MkTLabel (RLet Ω0) (JExp (jc G1 body_t s0))) [tvar; tret].
Definition tclN : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θ_n s0 G0 Ω0 (PClause Node bs_n body_t) s0 Ω0))) [tlet].
Definition tcase_t : rtree TLabel := RNode (MkTLabel (RCase s0) (JExp (jc G0 r_case s0))) [tscr; tclL; tclN].

Lemma tyat_ρ0 : TyAt DD Θ_n ρ0 Tree.
Proof. tyat. Qed.

Lemma fresh_G0 a : a = La1 ∨ a = La2 ∨ a = La3 → FreshCtx (NAtom a) G0 Ω0.
Proof.
  intros Ha. unfold FreshCtx, G0, Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [unfold Fresh; by_decide| |unfold Fresh; by_decide|apply AFresh_empty|unfold Fresh; by_decide|unfold Fresh; by_decide].
  unfold Fresh, Σ0. rewrite elem_of_locset_names. intros (l & Hl & Hn). apply elem_of_singleton in Hl as ->.
  apply elem_of_cons in Hn as [Hn|Hn]; [|by apply elem_of_list_singleton in Hn].
  destruct Ha as [->|[->| ->]]; discriminate.
Qed.

Lemma valid_tcase_t : TValid DD [] tcase_t.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - exists tscr. split_and!; [done| |eprem]. apply adequacy_ConcLoc. split; [|done].
    simpl. split_and!; [done|unfold Σ0; set_solver|apply tyat_ρ0|reflexivity].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!; try done.
        -- apply InCtors_Tree_Leaf.
        -- constructor.
        -- constructor.
      * eexists. split_and!; [done| |eprem]. apply adequacy_ConcLoc. split; [|done].
        simpl. split_and!; [done|unfold bind_locs, Σ0; set_solver|apply tyat_ρ0|reflexivity].
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
        -- apply InCtors_Tree_Node.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; apply fresh_G0; auto.
        -- by_decide.
        -- by_decide.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; done.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; done.
      * exists tlet. split_and!; [done| |eprem]. apply (adequacy_Let Ω0). exists tvar, tret. split_and!; [done| | | |].
        -- apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold bind_locs; set_solver|apply tyat_ρ0|reflexivity].
        -- apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold bind_locs, Σ0; set_solver|apply tyat_ρ0|reflexivity].
        -- eprem.
        -- eprem.
Qed.

Lemma cc_tcase_t : ClauseComplete tcase_t.
Proof.
  apply ClauseComplete_node. split; [intros n [= <-]; lia|].
  repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|]);
    repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|]); repeat constructor;
    apply ClauseComplete_node; (split; [intros n Hn; discriminate|constructor]).
Qed.

(** Environment-name containment (def:grounded): the static components
    name only what the redex names. *)
Lemma grounded_case : Grounded G0 Ω0 M_n (fill CHole r_case) [].
Proof.
  intros a _. unfold StaticOcc, G0, Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]].
  - unfold tenv_names in Ha. rewrite map_to_list_empty in Ha. simpl in Ha. by apply elem_of_nil in Ha.
  - apply elem_of_locset_names in Ha as (l & Hl & Hn). unfold Σ0 in Hl. apply elem_of_singleton in Hl as ->.
    simpl. set_solver.
  - unfold cenv_names in Ha. rewrite map_to_list_empty in Ha. simpl in Ha. by apply elem_of_nil in Ha.
  - destruct Ha as (R & s & Hs & _). by rewrite lookup_empty in Hs.
  - apply elem_of_locset_names in Ha as (l & Hl & _). by apply elem_of_empty in Hl.
  - apply elem_of_locset_names in Ha as (l & Hl & _). by apply elem_of_empty in Hl.
Qed.

Lemma OutOcc_Ω0 a : ¬ OutOcc Ω0 a.
Proof.
  unfold OutOcc, Ω0. simpl. intros [(R & s & Hs & _)|[(l & Hl & _)%elem_of_locset_names|(l & Hl & _)%elem_of_locset_names]].
  - by rewrite lookup_empty in Hs.
  - by apply elem_of_empty in Hl.
  - by apply elem_of_empty in Hl.
Qed.

Lemma case_atoms_fixed_t : CaseAtomsFixed pats_t s0 Ω0.
Proof.
  intros [|[|κ]] K bs eκ Hκ L HL; simpl in Hκ; try discriminate; injection Hκ as <- <- <-.
  - by apply elem_of_nil in HL.
  - split; [|apply OutOcc_Ω0]. unfold binder_atoms in HL. simpl in HL.
    unfold s0, lty_names, loc_names, pos_names. simpl.
    intros [Heq|Heq]%elem_of_cons; [|by apply elem_of_list_singleton in Heq].
    injection Heq as ->. set_unfold in HL. repeat match type of HL with _ ∨ _ => destruct HL as [HL|HL] end; try discriminate; done.
Qed.

(** The exact reduct, and the earlier representative. *)
Definition r_t : Expr := ELet zc (MkLTy Tree (MkLoc Lf2 ρ0)) (EVal (VLoc (MkLoc Lf2 ρ0))) (EVal (VLoc ls0)).

Definition θ_t : gmap Var Val := {[x1 := VLoc (MkLoc Lf1 ρ1); x2 := VLoc (MkLoc Lf2 ρ0); x3 := VLoc (MkLoc Lf3 ρ0)]}.

Lemma reduct_t :
  osub (footprint [] Θ_n St_node M_n CHole r_case ++ (NAtom <$> Lfs_n)) θ_t (rn (case_ren bs_n Lfs_n) body_t) = r_t.
Proof. reflexivity. Qed.

Definition r_old : Expr := ELet (MkVar 15) (MkLTy Tree (MkLoc Lf2 ρ0)) (EVal (VLoc (MkLoc Lf2 ρ0))) (EVal (VLoc ls0)).

Lemma old_t :
  csub_avoiding (footprint [] Θ_n St_node M_n CHole r_case ++ (NAtom <$> Lfs_n)) θ_t (rn (case_ren bs_n Lfs_n) body_t) = r_old.
Proof. reflexivity. Qed.

(** Configuration. The D-Case step. Its exact reduct keeps [z], renames
    the annotation atom and substitutes the field location. The
    superseded representative [csub_avoiding] freshens [z]: α-equivalent,
    another term. *)
Example ex_case_step :
  BasicStep DD [] Θ_n St_node M_n CHole r_case Θ_n St_node M_case r_t ∧
  Step DD [] (MkCfg Θ_n St_node M_n r_case) (MkCfg Θ_n St_node M_case r_t) ∧
  rn (case_ren bs_n Lfs_n) body_t = ELet zc (MkLTy Tree (MkLoc Lf2 ρ0)) (EVal (VVar x2)) (EVal (VLoc ls0)) ∧
  csub_avoiding (footprint [] Θ_n St_node M_n CHole r_case ++ (NAtom <$> Lfs_n)) θ_t (rn (case_ren bs_n Lfs_n) body_t) ≠ r_t ∧
  alpha [] r_t
    (csub_avoiding (footprint [] Θ_n St_node M_n CHole r_case ++ (NAtom <$> Lfs_n)) θ_t (rn (case_ren bs_n Lfs_n) body_t)).
Proof.
  assert (Hs : BasicStep DD [] Θ_n St_node M_n CHole r_case Θ_n St_node M_case r_t).
  { rewrite <-reduct_t. unfold r_case.
    apply (D_Case DD [] Θ_n St_node M_n CHole ls0 pats_t 0 {[MkKey Node 1 := cP 0]} Node Tree [P; Tree; Tree] 1 bs_n
      body_t 3 1 2 d_n (λ _, cP 1) f_n (λ _, P) (λ _, cP 0) Lfs_n).
    - apply ls0_res.
    - split; [by_decide|by exists 3].
    - by_decide.
    - reflexivity.
    - intros [|[|κ']] p' Hp' Hc; [|done|by destruct κ'].
      simpl in Hp'. injection Hp' as <-. discriminate Hc.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
    - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
    - intros j H1 H2. rewrite (one_le j H1 H2). simpl.
      apply (VWF_of (mkp ρ1 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
    - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
    - reflexivity.
    - intros [|[|[|k]]] H1 H2; [lia| | |lia].
      + apply (VWF_of (Examples.Traversal.leaf ρ0 1 1)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 1].
      + apply (VWF_of (Examples.Traversal.leaf ρ0 2 1)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 2].
    - intros [|[|[|h]]] b Hb; simpl in Hb; [injection Hb as <-..|done]; split; reflexivity.
    - reflexivity.
    - split; [by_decide|]. repeat (apply Forall_cons_2; [fresh_ok|]). apply Forall_nil_2.
    - by_decide.
    - reflexivity.
    - by_decide. }
  split_and!; [done|by apply step_top|reflexivity| |].
  - rewrite old_t. discriminate.
  - rewrite <-reduct_t. apply osub_csub_avoiding_alpha.
Qed.

(** Configuration (the step) and its redex-level typing. [dcase_bridge] at this step: the exact reduct is
    typed at the redex's [Θ], [Γ = ∅], input, result [Tree@Ls0^{ρ0}] and
    outputs. Its complete-location set extends [Σ] by fresh field
    locations bound in [M_case]. *)
Example ex_case_bridge :
  ∃ Ls : list Loc,
    (∀ l, l ∈ Ls → FreshForTransition Θ_n St_node M_n CHole r_case [] (NAtom (loc_atom l)) ∧ is_Some (M_case !! l)) ∧
    Typing DD [] (JExp (MkEJ Θ_n (MkTyCtx ∅ (Σ0 ∪ list_to_set Ls) ∅) Ω0 r_t s0 Ω0)).
Proof.
  destruct ex_case_step as (Hs & _).
  destruct (dcase_bridge DD [] Θ_n St_node M_n CHole ∅ Σ0 ∅ Ω0 ls0 pats_t s0 Ω0 tcase_t Θ_n St_node M_case r_t
    DD_wf valid_tcase_t cc_tcase_t eq_refl) as (_ & _ & H).
  - intros y s Hy. by rewrite lookup_empty in Hy.
  - exact grounded_case.
  - exact case_atoms_fixed_t.
  - exact Hs.
  - exact H.
Qed.

(** ** [CaseAtomsFixed] derived ([case_atoms_fixed]) *)

(** Configuration (the step) and its redex-level typing, through the
    closed bridge: no [CaseAtomsFixed] argument. *)
Example ex_case_bridge_closed :
  ∃ Ls : list Loc,
    (∀ l, l ∈ Ls → FreshForTransition Θ_n St_node M_n CHole r_case [] (NAtom (loc_atom l)) ∧ is_Some (M_case !! l)) ∧
    Typing DD [] (JExp (MkEJ Θ_n (MkTyCtx ∅ (Σ0 ∪ list_to_set Ls) ∅) Ω0 r_t s0 Ω0)).
Proof.
  destruct ex_case_step as (Hs & _).
  destruct (dcase_bridge_closed DD [] Θ_n St_node M_n CHole ∅ Σ0 ∅ Ω0 ls0 pats_t s0 Ω0 tcase_t Θ_n St_node M_case r_t
    DD_wf valid_tcase_t cc_tcase_t eq_refl ltac:(intros y s Hy; by rewrite lookup_empty in Hy) grounded_case Hs)
    as (_ & _ & H).
  exact H.
Qed.

(** Structural, at a typed derivation: the form [case_atoms_fixed]
    gives, at every position. Inside the Node clause the annotation atom
    [La2] is present: in the body's [Σ] at [ρ0]. Its absence from the
    result and the shared outputs is an interface fact. This instance's
    outputs are empty and its result is on [Ls0], so the conclusion is
    not a demanding check here. [SoCal.Examples.Nursery.ex_zero_clause_obstruction]
    is the nontrivial counterpart: there, without clause-completeness, the
    conclusion fails. *)
Example ex_clause_atoms_everywhere :
  MkLoc La2 ρ0 ∈ bind_locs Σ0 bs_n ∧
  ∀ L, L ∈ binder_atoms bs_n → ∀ ρ, lty_loc s0 ≠ MkLoc L ρ ∧ MkLoc L ρ ∉ ac_N Ω0 ∧ MkLoc L ρ ∉ ac_U Ω0 ∧
    ¬ AEnvOcc (ac_A Ω0) (NAtom L).
Proof.
  split; [apply bind_locs_elem; right; by exists 1, (x2, MkLTy Tree (MkLoc La2 ρ0))|].
  intros L HL ρ. pose proof (case_atoms_fixed tcase_t _ _ _ _ _ _ _ valid_tcase_t cc_tcase_t eq_refl) as Hf.
  destruct (Hf 1 Node bs_n body_t eq_refl L HL) as [Hr Ho]. split_and!.
  - intros Heq. apply Hr. unfold lty_names. rewrite Heq. by left.
  - intros Hin. apply Ho. right; left. apply atom_locset. by exists (MkLoc L ρ).
  - intros Hin. apply Ho. right; right. apply atom_locset. by exists (MkLoc L ρ).
  - intros Hin. apply Ho. by left.
Qed.

(** ** A contextual D-Case ([dcase_bridge_ctx]) *)

Notation zq := (MkVar 16).

Definition E_ctx : Ctx := CLet zq s0 CHole (EVal (VLoc ls0)).
Definition tcont : rtree TLabel :=
  RNode (MkTLabel RConcLoc (JExp (MkEJ Θ_n (MkTyCtx (<[zq := s0]> ∅) (Σ0 ∪ {[lty_loc s0]}) ∅) Ω0 (EVal (VLoc ls0)) s0 Ω0))) [].
Definition tctx : rtree TLabel :=
  RNode (MkTLabel (RLet Ω0) (JExp (jc G0 (fill E_ctx r_case) s0))) [tcase_t; tcont].

Lemma valid_tctx : TValid DD [] tctx.
Proof.
  apply (adequacy_Let Ω0). exists tcase_t, tcont. split_and!; [done|apply valid_tcase_t| |eprem|eprem].
  apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold Σ0; set_solver|apply tyat_ρ0|reflexivity].
Qed.

Lemma cc_tctx : ClauseComplete tctx.
Proof.
  apply ClauseComplete_node. split; [intros n Hn; discriminate Hn|].
  apply Forall_cons_2; [apply cc_tcase_t|]. apply Forall_cons_2; [|apply Forall_nil_2].
  apply ClauseComplete_node. split; [intros n Hn; discriminate Hn|apply Forall_nil_2].
Qed.

Lemma grounded_ctx : Grounded G0 Ω0 M_n (fill E_ctx r_case) [].
Proof.
  intros a _. unfold StaticOcc, G0, Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]].
  - unfold tenv_names in Ha. rewrite map_to_list_empty in Ha. simpl in Ha. by apply elem_of_nil in Ha.
  - apply elem_of_locset_names in Ha as (l & Hl & Hn). unfold Σ0 in Hl. apply elem_of_singleton in Hl as ->.
    simpl. set_solver.
  - unfold cenv_names in Ha. rewrite map_to_list_empty in Ha. simpl in Ha. by apply elem_of_nil in Ha.
  - destruct Ha as (R & s & Hs & _). by rewrite lookup_empty in Hs.
  - apply elem_of_locset_names in Ha as (l & Hl & _). by apply elem_of_empty in Hl.
  - apply elem_of_locset_names in Ha as (l & Hl & _). by apply elem_of_empty in Hl.
Qed.

Lemma reduct_t_ctx :
  osub (footprint [] Θ_n St_node M_n E_ctx r_case ++ (NAtom <$> Lfs_n)) θ_t (rn (case_ren bs_n Lfs_n) body_t) = r_t.
Proof. reflexivity. Qed.

Lemma case_step_ctx : BasicStep DD [] Θ_n St_node M_n E_ctx r_case Θ_n St_node M_case r_t.
Proof.
  rewrite <-reduct_t_ctx. unfold r_case.
  apply (D_Case DD [] Θ_n St_node M_n E_ctx ls0 pats_t 0 {[MkKey Node 1 := cP 0]} Node Tree [P; Tree; Tree] 1 bs_n
    body_t 3 1 2 d_n (λ _, cP 1) f_n (λ _, P) (λ _, cP 0) Lfs_n).
  - apply ls0_res.
  - split; [by_decide|by exists 3].
  - by_decide.
  - reflexivity.
  - intros [|[|κ']] p' Hp' Hc; [|done|by destruct κ'].
    simpl in Hp'. injection Hp' as <-. discriminate Hc.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). simpl.
    apply (VWF_of (mkp ρ1 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - reflexivity.
  - intros [|[|[|k]]] H1 H2; [lia| | |lia].
    + apply (VWF_of (Examples.Traversal.leaf ρ0 1 1)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 1].
    + apply (VWF_of (Examples.Traversal.leaf ρ0 2 1)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 2].
  - intros [|[|[|h]]] b Hb; simpl in Hb; [injection Hb as <-..|done]; split; reflexivity.
  - reflexivity.
  - split; [by_decide|]. repeat (apply Forall_cons_2; [fresh_ok|]). apply Forall_nil_2.
  - by_decide.
  - reflexivity.
  - by_decide.
Qed.

(** A contextual step of a raw configuration, and the redex's typing at
    tree level (no [CfgWFAt] witness is built): the
    whole term steps by D-Ctx, and the reduct is typed at the case node of
    [tctx] that [E_ctx] addresses, with that node's own result and
    outputs. *)
Example ex_case_ctx :
  Step DD [] (MkCfg Θ_n St_node M_n (fill E_ctx r_case)) (MkCfg Θ_n St_node M_case (fill E_ctx r_t)) ∧
  ∃ k Ω1 t1 Ω1', subtree_at tctx (ctx_addr E_ctx) = Some k ∧ k = tcase_t ∧
    tconcl k = JExp (MkEJ Θ_n G0 Ω1 r_case t1 Ω1') ∧
    ∃ Ls : list Loc,
      (∀ l, l ∈ Ls → FreshForTransition Θ_n St_node M_n E_ctx r_case [] (NAtom (loc_atom l)) ∧ is_Some (M_case !! l)) ∧
      Typing DD [] (JExp (MkEJ Θ_n (MkTyCtx ∅ (Σ0 ∪ list_to_set Ls) ∅) Ω1 r_t t1 Ω1')).
Proof.
  split; [apply (D_Ctx DD [] Θ_n St_node M_n E_ctx); apply case_step_ctx|].
  destruct (dcase_bridge_ctx DD [] tctx Θ_n ∅ Σ0 ∅ Ω0 E_ctx ls0 pats_t s0 Ω0 St_node M_n Θ_n St_node M_case r_t
    DD_wf valid_tctx cc_tctx eq_refl ltac:(intros y s Hy; by rewrite lookup_empty in Hy) grounded_ctx case_step_ctx)
    as (k & Ω1 & t1 & Ω1' & Hk & Hck & _ & _ & _ & HT).
  simpl in Hk. injection Hk as <-. exists tcase_t, Ω1, t1, Ω1'. split_and!; [done|done|done|exact HT].
Qed.
