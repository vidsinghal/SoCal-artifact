(** * The dynamic rules on raw terms: focused examples

    Each example is about the production relation [BasicStep] at a term no
    typing or binder-uniqueness assumption is made of.

    1. Lexical opening and shadowing.
       - [exrc_shadow_atom] (step): D-LetLoc-Start at
         [letloc L₁ = start R_b in letloc L₁ = start R_b in L₁] opens the
         outer binder with a fresh atom and leaves the inner [letloc] and
         the occurrence it binds as written.
       - [exrc_shadow_region] (step): D-LetRegion at
         [letregion R_b in letregion R_b in L₁^{R_b}] leaves the inner
         [letregion] and its body as written; the region renaming of
         def:region-renaming would rewrite them ([exrc_region_open]).
       - [exrc_case_open] (operation): the simultaneous opening of a
         clause's annotation atom rewrites its free occurrences in the
         branch and stops at an inner [letloc] of the same atom.
    2. Definedness guards: no step.
       - a repeated formal parameter: [Examples.FirstMatch.exfm_dup_param];
       - [exrc_dup_quant]: a scheme with a repeated quantified atom;
       - [exrc_dup_clause_var], [exrc_dup_clause_atom]: D-Case at a clause
         with a repeated variable, with a repeated annotation atom;
       - [exrc_dup_nested_app]: D-App at a body with such a clause under a
         [let];
       - [exrc_dup_nested_letval]: D-Let-Val at such a continuation.
    3. Capture, one example per sort of name, at D-Let-Val. In each the
       plain replacement would capture ([exrc_plain_captures]) and the
       step's contractum renames the clashing binder:
       - [exrc_capture_var]: a variable value under a [let] of that
         variable;
       - [exrc_capture_atom]: a location under a [letloc] of its atom;
       - [exrc_capture_region]: a location under a [letregion] of its
         region.
       - [exrc_case_region] (operation): D-Case's two stages together, at
         a branch with a [letregion] of the field location's region: the
         opening introduces no binder, and the substitution renames the
         [letregion].
    Where no binder clashes the contractum is the plain replacement:
    [SoCal.Results.OpSubst.osub_nocapture].
    4. D-App's value substitution on raw terms: [app_vresult]. Under the
       rule's fresh picks no binder of the freshened, location-substituted
       body captures an argument, so the reduct [vsub θ (ls_expr σ e1)] is a
       result of def:value-subst, the only one, at every D-App step. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Admission Results.Admission StoreWF Results.StoreWF Rename Subst OpSubst
  Results.OpSubst Prepare Results.Prepare Dynamic Results.Dynamic AtomMap RegionMap Results.SemanticsReadings
  Results.FirstMatchOps Results.FirstMatchSteps
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.TypeSafety Examples.Typing Examples.Admission
  Examples.SemanticsReadings Examples.ArgStage Examples.FirstMatch.

(** ** 1. Lexical opening and shadowing *)

Theorem exrc_shadow_atom :
  BasicStep DD [] Θb [] ∅ CHole exsr_e Θb [] exsr_M exsr_inner ∧ atom_rename L1 Lx exsr_inner = exsr_inner.
Proof. split; [exact exsr_lex_step|reflexivity]. Qed.

Notation Rz := (MkRegion 905).
Definition exrc_rin : Expr := ELetRegion Rb Tree (EVal (VLoc (lr L1))).
Definition exrc_rout : Expr := ELetRegion Rb Tree exrc_rin.

Lemma exrc_region_open :
  region_rename Rb Rz exrc_rin = exrc_rin ∧
  rg_expr (rrepl Rb Rz) exrc_rin = ELetRegion Rz Tree (EVal (VLoc (MkLoc L1 (MkPos Rz [])))).
Proof. split; reflexivity. Qed.

Theorem exrc_shadow_region : BasicStep DD [] Θb [] ∅ CHole exrc_rout (<[Rz := Tree]> Θb) [] ∅ exrc_rin.
Proof.
  change (BasicStep DD [] Θb [] ∅ CHole exrc_rout (<[Rz := Tree]> Θb) [] ∅ (region_rename Rb Rz exrc_rin)).
  apply D_LetRegion. exsr_fresh.
Qed.

Notation La9 := (MkAtom 910).
Notation Lf9 := (MkAtom 911).
Notation v910 := (MkVar 910).
Notation v911 := (MkVar 911).
Definition exrc_bs : list (Var * LTy) := [(v910, MkLTy P (lr La9))].
Definition exrc_branch : Expr :=
  ELet v911 (MkLTy P (lr La9)) (EVal (VLoc (lr La9))) (ELetLoc (lr La9) (LStart Rb Tree) (EVal (VLoc (lr La9)))).

Lemma exrc_case_open :
  rn (case_ren exrc_bs [Lf9]) exrc_branch =
    ELet v911 (MkLTy P (lr Lf9)) (EVal (VLoc (lr Lf9))) (ELetLoc (lr La9) (LStart Rb Tree) (EVal (VLoc (lr La9)))).
Proof. reflexivity. Qed.

(** ** 2. Definedness guards *)

Definition exrc_ts_q : Scheme :=
  MkScheme [(Lx2, Rx2); (Lx2, Ry2); (Lf2, Rf2)] [MkLTy P lx2; MkLTy P (MkLoc Lx2 (MkPos Ry2 []))] (MkLTy Tree lf2).
Definition exrc_FDq : list FunDecl := [MkFunDecl vk exrc_ts_q [x1; x2] (EVal (VVar x1))].

Theorem exrc_dup_quant locs vs Θ' S' M' r' : ¬ BasicStep DD exrc_FDq Θk [] ∅ CHole (EApp vk locs vs) Θ' S' M' r'.
Proof.
  intros Hs. apply app_step_guards in Hs as (ts & xs & e & Hl & _ & Hq & _).
  destruct Hl as (fd & Hin & _ & Hts & _). apply elem_of_list_singleton in Hin as ->. simpl in Hts. subst ts.
  simpl in Hq. apply NoDup_cons in Hq as [Hn _]. apply Hn. by left.
Qed.

Definition exrc_pats_v : list Pat := [PClause Leaf [(zz, MkLTy P lx2); (zz, MkLTy P ly2)] (EVal (VVar zz))].
Definition exrc_pats_a : list Pat :=
  [PClause Leaf [(zz, MkLTy P lx2); (v911, MkLTy P (MkLoc Lx2 (MkPos Ry2 [])))] (EVal (VVar zz))].

Theorem exrc_dup_clause_var Θ S M E v Θ' S' M' r' : ¬ BasicStep DD [] Θ S M E (ECase v exrc_pats_v) Θ' S' M' r'.
Proof.
  intros Hs. apply case_step_guards in Hs as (κ & K & bs & eκ & Hκ & _ & Hv & _).
  destruct κ as [|κ]; [|by destruct κ]. injection Hκ as <- <- <-. simpl in Hv.
  apply NoDup_cons in Hv as [Hn _]. apply Hn. by left.
Qed.

Theorem exrc_dup_clause_atom Θ S M E v Θ' S' M' r' : ¬ BasicStep DD [] Θ S M E (ECase v exrc_pats_a) Θ' S' M' r'.
Proof.
  intros Hs. apply case_step_guards in Hs as (κ & K & bs & eκ & Hκ & _ & _ & Ha & _).
  destruct κ as [|κ]; [|by destruct κ]. injection Hκ as <- <- <-. unfold binder_atoms in Ha. simpl in Ha.
  apply NoDup_cons in Ha as [Hn _]. apply Hn. by left.
Qed.

Definition exrc_body_n : Expr := ELet v911 (MkLTy P lx2) (EVal (VVar x1)) exfm_body_r.
Definition exrc_FDn : list FunDecl := [MkFunDecl vk ts_k [x1; x2] exrc_body_n].

Theorem exrc_dup_nested_app locs vs Θ' S' M' r' : ¬ BasicStep DD exrc_FDn Θk [] ∅ CHole (EApp vk locs vs) Θ' S' M' r'.
Proof.
  intros Hs. apply app_step_guards in Hs as (ts & xs & e & Hl & _ & _ & Hc).
  destruct Hl as (fd & Hin & _ & _ & _ & Hb & _). apply elem_of_list_singleton in Hin as ->. simpl in Hb. subst e.
  apply clnd_spec in Hc. cbv in Hc. discriminate Hc.
Qed.

Theorem exrc_dup_nested_letval Θ S M E x t v Θ' S' M' r' :
  ¬ BasicStep DD [] Θ S M E (ELet x t (EVal v) exrc_body_n) Θ' S' M' r'.
Proof. intros (Hc & _)%letval_step_iff. apply clnd_spec in Hc. cbv in Hc. discriminate Hc. Qed.

(** ** 3. Capture, in each sort of name *)

Notation cx := (MkVar 940).
Notation cy := (MkVar 941).
Notation tL1 := (MkLTy Tree (lr L1)).

Definition exrc_ev : Expr := ELet cy tL1 (EVal (VLoc (lr L1))) (EVal (VVar cx)).
Definition exrc_ea : Expr := ELetLoc (lr L1) (LStart Rb Tree) (EVal (VVar cx)).
Definition exrc_er : Expr := ELetRegion Rb Tree (EVal (VVar cx)).

(** The plain replacement would capture in each case. *)
Lemma exrc_plain_captures :
  vsub {[cx := VVar cy]} exrc_ev = ELet cy tL1 (EVal (VLoc (lr L1))) (EVal (VVar cy)) ∧
  vsub {[cx := VLoc (lr L1)]} exrc_ea = ELetLoc (lr L1) (LStart Rb Tree) (EVal (VLoc (lr L1))) ∧
  vsub {[cx := VLoc (lr L1)]} exrc_er = ELetRegion Rb Tree (EVal (VLoc (lr L1))).
Proof. split_and!; reflexivity. Qed.

Theorem exrc_capture_var :
  ∃ y', y' ≠ cy ∧
    BasicStep DD [] Θb [] ∅ CHole (ELet cx tL1 (EVal (VVar cy)) exrc_ev) Θb [] ∅
      (ELet y' tL1 (EVal (VLoc (lr L1))) (EVal (VVar cy))).
Proof.
  eexists. split; [|apply letval_step_iff; split_and!; [by_decide|done|done|done|reflexivity]]. by_decide.
Qed.

Theorem exrc_capture_atom :
  ∃ L', L' ≠ L1 ∧
    BasicStep DD [] Θb [] ∅ CHole (ELet cx tL1 (EVal (VLoc (lr L1))) exrc_ea) Θb [] ∅
      (ELetLoc (lr L') (LStart Rb Tree) (EVal (VLoc (lr L1)))).
Proof.
  eexists. split; [|apply letval_step_iff; split_and!; [by_decide|done|done|done|reflexivity]]. by_decide.
Qed.

Theorem exrc_capture_region :
  ∃ R', R' ≠ Rb ∧
    BasicStep DD [] Θb [] ∅ CHole (ELet cx tL1 (EVal (VLoc (lr L1))) exrc_er) Θb [] ∅
      (ELetRegion R' Tree (EVal (VLoc (lr L1)))).
Proof.
  eexists. split; [|apply letval_step_iff; split_and!; [by_decide|done|done|done|reflexivity]]. by_decide.
Qed.

(** D-Case's two stages at a branch that binds the field location's
    region: after the opening no binder bears the fresh atom, and the
    substitution renames the [letregion]. *)
Theorem exrc_case_region :
  rn (case_ren exrc_bs [Lf9]) (ELetRegion Rb Tree (EVal (VVar v910))) = ELetRegion Rb Tree (EVal (VVar v910)) ∧
  ∃ R', R' ≠ Rb ∧
    osub [] {[v910 := VLoc (lr Lf9)]} (rn (case_ren exrc_bs [Lf9]) (ELetRegion Rb Tree (EVal (VVar v910)))) =
      ELetRegion R' Tree (EVal (VLoc (lr Lf9))).
Proof. split; [reflexivity|]. eexists. split; [|reflexivity]. by_decide. Qed.

(** ** 4. D-App's value substitution *)

(** At every D-App step, raw terms included, at the step's own lookup,
    fresh picks [sup] and Freshen result [e1 = freshen sup e]: the subject
    [(Freshen e)σ] has no capture ([dapp_avoidance]: every binder is a pick
    fresh for the transition, and the arguments' names occur in the redex),
    so the plain replacement [vsub] is a result ([vsub_result]) and the
    only one ([vresult_nocapture_exact]). The counterpart of
    [letval_vresult] and [case_vresult] ([SoCal.Results.Dynamic]). *)
Theorem app_vresult DD FD Θ S M E fn locs vs Θ' S' M' r' :
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  ∃ ts xs e sup e1 θ, FunctionLookup FD fn ts xs e ∧
    FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧ vec_subst xs vs = Some θ ∧
    NoCapture θ (ls_expr (dapp_sigma ts locs) e1) ∧
    VResult (FreshForTransition Θ S M E (EApp fn locs vs) FD) θ (ls_expr (dapp_sigma ts locs) e1) r'.
Proof.
  intros Hs. apply inv_app in Hs
    as (ts & xs & e & quant & args & res & sup & e1 & θ & Hfl & _ & _ & _ & _ & _ & _ & _ & Hfp & Hfr & Hθ & _ & _ & _ & ->).
  destruct (dapp_avoidance Θ S M E FD fn locs vs sup ts xs e e1 Hfp ltac:(by eapply function_lookup_agree) Hfr)
    as (_ & _ & _ & _ & Hnc & _).
  exists ts, xs, e, sup, e1, θ. split_and!; [done|done|done|done|exact (Hnc θ Hθ)|].
  apply vsub_result. exact (Hnc θ Hθ).
Qed.
