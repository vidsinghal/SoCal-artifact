(** * Admission examples

    Two kinds of example are kept apart:
    - **admitted programs**, with every component of def:admitted and their
      actual T-Program derivations at the supplied bootstrap data
      ([ex_admitted_node], [ex_admitted_f]), and the initial state they give
      ([ex_init_node]);
    - **examples of one predicate**, on syntax that is not claimed to be
      admitted (no typing derivation is given): the program region typing
      environment, declared annotations, and global binder uniqueness and
      scope discipline, accepted and rejected.

    No admission, initialization or safety claim is made beyond what is
    stated. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Names
  Results.Names Envs Resolve StoreView Deriv Typing Results.Typing Rename Subst Prepare Dynamic Admission
  Results.Admission Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Layout.

(** The bootstrap data both admitted programs take: region [Rb], atom
    [Lb], type [Tree]. *)
Definition bN : Boot := MkBoot Rb Lb Tree.

Ltac sb_ok := by_decide.

(** ** Admitted programs *)

(** [Examples.Typing]'s program building [Node(MkP, Leaf, Leaf)] in its
    bootstrap region: no declaration, [ℬ = {(Rb, Tree)}]. Its derivation
    [tprog] takes [Rb] and [Lb] at the root. *)
Theorem ex_admitted_node : AdmittedWith prog_node bN Θb tprog tT Ωf.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - apply Consistent_iff. by_decide.
  - by_decide.
  - sb_ok.
  - reflexivity.
  - split; [apply (proj1 ex_program_node)|reflexivity].
Qed.

(** [Examples.TypingMore]'s program calling [f : ∀_{Lf^{Rf}}. → Tree@Lf^{Rf}]:
    [ℬ = {(Rf, Tree), (Rb, Tree)}] and [Θ_{P;b} = Θf]; a declaration's
    function typing is a child of the derivation. *)
Theorem ex_admitted_f : AdmittedWith prog_f bN Θf tprog_f tT Ωm.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - apply Consistent_iff. by_decide.
  - by_decide.
  - sb_ok.
  - reflexivity.
  - split; [apply (proj1 (proj1 ex_function_program))|reflexivity].
Qed.

Corollary ex_admitted : IsAdmitted prog_node bN ∧ IsAdmitted prog_f bN.
Proof. split; [exists Θb, tprog, tT, Ωf; apply ex_admitted_node|exists Θf, tprog_f, tT, Ωm; apply ex_admitted_f]. Qed.

(** The initial state from the witness: [⟨Θb; ε; {Lb^{Rb} ↦ ⟨0⟩ (Node,1, ⟨0⟩)}; e1⟩].
    Its map is well formed, and its allocated positions are [Rb] and
    [Rb.(Node,1)], the paths of [Tree]. *)
Example ex_init_node :
  init_cfg prog_node bN Θb = MkCfg Θb [] {[lr Lb := cTree 0 0]} e1 ∧
  MWF DD Θb (init_menv DD bN) ∧
  (∀ ρ, AllocPos DD Θb (init_menv DD bN) ρ ↔ ρ = pR ∨ ρ = pRN) ∧
  RuntimeStoreWF DD Θb (init_menv DD bN) [].
Proof.
  pose proof ex_admitted_node as Ha. split_and!.
  - reflexivity.
  - apply (init_mwf _ _ _ _ _ _ Ha).
  - intros [R π]. rewrite (init_allocpos _ _ _ _ _ _ Ha). simpl. rewrite paths_Tree'. split.
    + intros [-> [->| ->]]; [by left|by right].
    + intros [[= -> ->]|[= -> ->]]; split; auto.
  - by destruct (init_store prog_node bN Θb) as (_ & _ & ? & _).
Qed.

(** ** The program region typing environment (predicate examples) *)

Notation Ra := (MkRegion 40).
Notation Rp4 := (MkRegion 41).
Notation Rp5 := (MkRegion 42).
Notation Rr4 := (MkRegion 43).
Notation La4 := (MkAtom 40).
Notation Lb4 := (MkAtom 41).
Notation Lp4 := (MkAtom 42).
Notation Lq4 := (MkAtom 43).
Notation Lc4 := (MkAtom 44).
Notation vx := (MkVar 40).
Notation vsh := (MkVar 41).
Notation vf1 := (MkVar 42).
Notation vf2 := (MkVar 43).

Definition main0 : Expr := EVal (VLoc (lr Lb)).

(** One region [Ra] shared by two distinct quantified atoms, at one type:
    the argument and the result each contribute [(Ra, Tree)]. *)
Definition ts_sh : Scheme :=
  MkScheme [(La4, Ra); (Lb4, Ra)] [MkLTy Tree (loc_root La4 Ra)] (MkLTy Tree (loc_root Lb4 Ra)).
Definition P_sh : Top := MkTop DD [MkFunDecl vsh ts_sh [vx] (EVal (VVar vx))] main0.

Example ex_shared_region :
  SchemeForm ts_sh ∧ NoDup (sch_quant ts_sh).*1 ∧
  b_pairs P_sh bN = [(Ra, Tree); (Ra, Tree); (Rb, Tree)] ∧ Consistent P_sh bN ∧
  ∃ Θ, program_theta P_sh bN = Some Θ ∧ Θ !! Ra = Some Tree ∧ Θ !! Rb = Some Tree ∧
    (∀ R, R ∈ dom Θ ↔ R = Ra ∨ R = Rb).
Proof.
  assert (Hc : Consistent P_sh bN) by (apply Consistent_iff; by_decide).
  split_and!; [|by_decide|reflexivity|done|].
  - split_and!; [done| |by eexists]. intros [|i] a Ha; simpl in Ha; [|by destruct i]. injection Ha as <-. by eexists.
  - destruct (proj2 (program_theta_defined P_sh bN) Hc) as [Θ HΘ]. exists Θ.
    pose proof (program_theta_lookup _ _ _ HΘ) as Hl. split_and!; [done|apply Hl..|].
    + left. exists (MkFunDecl vsh ts_sh [vx] (EVal (VVar vx))). split; [by left|done].
    + by right; right.
    + intros R. rewrite (program_theta_dom _ _ _ HΘ). setoid_rewrite BRel_pairs. simpl. split.
      * intros (τ & Hτ). change (b_pairs P_sh bN) with [(Ra, Tree); (Ra, Tree); (Rb, Tree)] in Hτ.
        list_mem Hτ; simplify_eq; auto.
      * intros HR. exists Tree. change (b_pairs P_sh bN) with [(Ra, Tree); (Ra, Tree); (Rb, Tree)].
        destruct HR as [HR|HR]; rewrite HR; set_solver.
Qed.

(** The region binders count [Ra] once for that scheme, so uniqueness
    holds; without the deduplication the list would repeat it. *)
Example ex_shared_region_binders :
  sb_regions main0 (top_funs P_sh) Rb = [Ra; Rb] ∧ NoDup (sb_regions main0 (top_funs P_sh) Rb) ∧
  ¬ NoDup (sch_quant ts_sh).*2 ∧ SinglyBound P_sh bN.
Proof. split_and!; [reflexivity|by_decide|by_decide|sb_ok]. Qed.

(** Conflicting types at one region: the argument at [Tree], the result at
    [P]. [Θ_{P;b}] is undefined, whatever the order of the pairs. *)
Definition ts_cf : Scheme :=
  MkScheme [(La4, Ra); (Lb4, Ra)] [MkLTy Tree (loc_root La4 Ra)] (MkLTy P (loc_root Lb4 Ra)).
Definition P_cf : Top := MkTop DD [MkFunDecl vsh ts_cf [vx] (EVal (VVar vx))] main0.

Example ex_conflict_rejected :
  ¬ Consistent P_cf bN ∧ program_theta P_cf bN = None ∧ ∀ Θ, ¬ IsProgTheta P_cf bN Θ.
Proof.
  assert (Hn : ¬ Consistent P_cf bN) by (rewrite Consistent_iff; by_decide).
  split_and!; [done|reflexivity|]. intros Θ H. apply Hn. by eapply IsProgTheta_consistent.
Qed.

(** A conflict with the bootstrap pair: a result at [Rb] of type [P]. *)
Definition ts_cb : Scheme := MkScheme [(La4, Rb)] [] (MkLTy P (loc_root La4 Rb)).
Definition P_cb : Top := MkTop DD [MkFunDecl vsh ts_cb [] main0] main0.

Example ex_conflict_boot : ¬ Consistent P_cb bN ∧ program_theta P_cb bN = None.
Proof. split; [rewrite Consistent_iff; by_decide|reflexivity]. Qed.

(** A [letregion] annotation is no family: [Ra] is not in [Θ_{P;b}]. *)
Definition P_lr : Top := MkTop DD [] (ELetRegion Ra P main0).

Example ex_letregion_not_in_theta :
  program_theta P_lr bN = Some {[Rb := Tree]} ∧ ({[Rb := Tree]} : Theta) !! Ra = None ∧ ¬ BRel P_lr bN Ra P.
Proof.
  split_and!; [reflexivity|reflexivity|]. rewrite BRel_pairs. by_decide.
Qed.

(** ** Declared annotations (predicate examples) *)

Notation Ud := (MkTy 99).

(** An undeclared [letregion] annotation, an undeclared [start]
    annotation, and an undeclared scheme argument type are each rejected. *)
Example ex_undeclared_rejected :
  ¬ DeclaredAnn (MkTop DD [] (ELetRegion Ra Ud main0)) bN ∧
  ¬ DeclaredAnn (MkTop DD [] (ELetLoc (loc_root La4 Ra) (LStart Ra Ud) main0)) bN ∧
  ¬ DeclaredAnn (MkTop DD [MkFunDecl vsh (MkScheme [(La4, Ra); (Lb4, Ra)] [MkLTy Ud (loc_root La4 Ra)]
                                         (MkLTy Tree (loc_root Lb4 Ra))) [vx] (EVal (VVar vx))] main0) bN ∧
  ¬ DeclaredAnn prog_node (MkBoot Rb Lb Ud).
Proof. split_and!; by_decide. Qed.

(** Only the listed sites are asked about: an undeclared type on a [let]'s
    located-type annotation is not one of them. *)
Example ex_unlisted_site_not_checked :
  DeclaredAnn (MkTop DD [] (ELet vx (MkLTy Ud (lr Lb)) main0 (EVal (VVar vx)))) bN.
Proof. by_decide. Qed.

(** ** Global binder uniqueness and scope discipline (predicate examples) *)

(** A scope violation binder-list [NoDup] misses: [La4] is bound once, by
    the inner [letloc], but used outside its body, in the [let]'s
    annotation and continuation. *)
Definition e_sv : Expr :=
  ELet vx (MkLTy Tree (loc_root La4 Ra))
    (ELetLoc (loc_root La4 Ra) (LStart Ra Tree) (EVal (VLoc (loc_root La4 Ra))))
    (EData Leaf (loc_root La4 Ra) []).

Example ex_scope_violation :
  NoDup (expr_binders e_sv) ∧ NoDup (sb_atoms e_sv [] Lb) ∧ NoDup (sb_regions e_sv [] Rb) ∧
  ¬ MainScope e_sv ∧ ¬ SinglyBoundAgainst e_sv [] Lb Rb.
Proof. split_and!; by_decide. Qed.

(** The site the condition fails at: [La4]'s body, and the occurrences
    outside it. *)
Example ex_scope_violation_site :
  (NAtom La4, EVal (VLoc (loc_root La4 Ra)), [NRegion Ra; NRegion Ra] ++ [] ++ []) ∈ sites (ELetLoc (loc_root La4 Ra) (LStart Ra Tree) (EVal (VLoc (loc_root La4 Ra)))) ∧
  ∃ o, (NAtom La4, EVal (VLoc (loc_root La4 Ra)), o) ∈ sites e_sv ∧ NAtom La4 ∈ o.
Proof.
  split; [by left|]. eexists. split; [by left|]. by_decide.
Qed.

(** Cross-declaration leakage: the second declaration's body names the
    first's quantified atom [Lp4]. Every binder is unique, and each body
    alone has the local discipline, but the declaration scope fails. *)
Definition fd1 : FunDecl := MkFunDecl vf1 (MkScheme [(Lp4, Rp4)] [] (MkLTy Tree (loc_root Lp4 Rp4))) [] (EData Leaf (loc_root Lp4 Rp4) []).
Definition fd2 : FunDecl := MkFunDecl vf2 (MkScheme [(Lq4, Rp5)] [] (MkLTy Tree (loc_root Lq4 Rp5))) [] (EData Leaf (loc_root Lp4 Rp5) []).

Example ex_cross_decl_leak :
  NoDup (sb_atoms main0 [fd1; fd2] Lb) ∧ NoDup (sb_regions main0 [fd1; fd2] Rb) ∧ MainScope main0 ∧
  ScopeDisc (fd_body fd1) ∧ ScopeDisc (fd_body fd2) ∧
  ¬ DeclScope main0 [fd1; fd2] ∧ ¬ Isolated main0 [fd1; fd2] 0 (NAtom Lp4).
Proof.
  split_and!; try by_decide; try done.
  intros [_ H]. exact (H 1 fd2 eq_refl ltac:(lia) ltac:(by_decide)).
Qed.

(** A main expression naming a declaration's quantified atom is rejected
    too. *)
Example ex_main_leak : ¬ SinglyBoundAgainst (EData Leaf (loc_root Lp4 Rp4) []) [fd1] Lb Rb.
Proof. by_decide. Qed.

(** Repeated term-variable spellings: [let x = Lb^{Rb} in let x = x in x]. Term
    variables are not constrained, so this is accepted, although its binder
    list repeats [x]. *)
Definition e_tv : Expr := ELet vx tT main0 (ELet vx tT (EVal (VVar vx)) (EVal (VVar vx))).

Example ex_term_vars_unconstrained : ¬ NoDup (expr_binders e_tv) ∧ SinglyBoundAgainst e_tv [] Lb Rb.
Proof. split; [by_decide|sb_ok]. Qed.

(** The bootstrap allowance: a declaration's body names the bootstrap
    region and location, which no binder of the declaration takes. The
    condition asks nothing of that. *)
Definition fd_bt : FunDecl :=
  MkFunDecl vf1 (MkScheme [(Lp4, Rp4)] [] (MkLTy Tree (loc_root Lp4 Rp4))) []
    (ELetLoc (loc_root Lc4 Rb) (LStart Rb Tree) (EData Leaf (loc_root Lp4 Rp4) [VLoc (lr Lb)])).

Example ex_bootstrap_allowance :
  NAtom Lb ∈ fundecl_names fd_bt ∧ NRegion Rb ∈ fundecl_names fd_bt ∧ SinglyBoundAgainst main0 [fd_bt] Lb Rb.
Proof. split_and!; [by_decide|by_decide|sb_ok]. Qed.

(** But the bootstrap names are binders for uniqueness: a main [letloc]
    rebinding [Lb] is rejected. The converse of
    [SinglyBound_ScopeDisc_main] fails here: the term has the local
    discipline. *)
Definition e_rb : Expr := ELetLoc (lr Lb) (LStart Rb Tree) main0.

Example ex_bootstrap_rebound : ¬ SinglyBoundAgainst e_rb [] Lb Rb ∧ ScopeDisc e_rb.
Proof.
  split; [by_decide|]. simpl. split_and!; [done|by_decide|]. intros n Hn. simpl in Hn. by apply not_elem_of_nil in Hn.
Qed.

(** ** Further predicate examples *)

(** Main-expression binders are not restricted inside declarations (the
    recorded reading): a body using the main [letregion]'s region, and a
    body naming the main [letloc]'s atom free, are accepted. *)
Definition e_mr : Expr := ELetRegion Ra Tree (ELetLoc (loc_root La4 Ra) (LStart Ra Tree) main0).
Definition fd_mr : FunDecl :=
  MkFunDecl vf1 (MkScheme [(Lp4, Rp4)] [] (MkLTy Tree (loc_root Lp4 Rp4))) [] (EData Leaf (loc_root La4 Ra) []).

Example ex_main_binders_in_decl :
  NRegion Ra ∈ fundecl_names fd_mr ∧ NAtom La4 ∈ fundecl_names fd_mr ∧ SinglyBoundAgainst e_mr [fd_mr] Lb Rb.
Proof. split_and!; by_decide. Qed.

(** No deduplication across schemes: two declarations quantifying one
    region [Ra] are two binders of it, and rejected. *)
Definition fd_ra1 : FunDecl := MkFunDecl vf1 (MkScheme [(La4, Ra)] [] (MkLTy Tree (loc_root La4 Ra))) [] main0.
Definition fd_ra2 : FunDecl := MkFunDecl vf2 (MkScheme [(Lb4, Ra)] [] (MkLTy Tree (loc_root Lb4 Ra))) [] main0.

Example ex_two_schemes_one_region :
  sb_regions main0 [fd_ra1; fd_ra2] Rb = [Ra; Ra; Rb] ∧ ¬ NoDup (sb_regions main0 [fd_ra1; fd_ra2] Rb) ∧
  ¬ SinglyBoundAgainst main0 [fd_ra1; fd_ra2] Lb Rb ∧ Consistent (MkTop DD [fd_ra1; fd_ra2] main0) bN.
Proof. split_and!; [reflexivity|by_decide|by_decide|apply Consistent_iff; by_decide]. Qed.

(** Declared annotations at the body sites and the result type, rejected
    when undeclared; a clause binder's and an [after]'s located types are
    not listed sites, and are not checked. *)
Example ex_declared_more :
  ¬ DeclaredAnn (MkTop DD [MkFunDecl vf1 (MkScheme [(La4, Ra)] [] (MkLTy Tree (loc_root La4 Ra))) []
                             (ELetRegion Rp4 Ud main0)] main0) bN ∧
  ¬ DeclaredAnn (MkTop DD [MkFunDecl vf1 (MkScheme [(La4, Ra)] [] (MkLTy Tree (loc_root La4 Ra))) []
                             (ELetLoc (loc_root Lb4 Rp4) (LStart Rp4 Ud) main0)] main0) bN ∧
  ¬ DeclaredAnn (MkTop DD [MkFunDecl vf1 (MkScheme [(La4, Ra)] [] (MkLTy Ud (loc_root La4 Ra))) [] main0] main0) bN ∧
  DeclaredAnn (MkTop DD [] (ECase (VLoc (lr Lb)) [PClause Leaf [(vx, MkLTy Ud (lr Lb))] main0])) bN ∧
  DeclaredAnn (MkTop DD [] (ELetLoc (loc_root Lb4 Rb) (LAfter (MkLTy Ud (lr Lb))) main0)) bN.
Proof. split_and!; by_decide. Qed.
