(** * Syntax and name examples

    Terms over the declarations of [SoCal.Examples.Foundations]. They are
    syntax only: nothing here is typed, admitted or run, and the program is
    not claimed to be well formed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Results.Syntax Envs Names Results.Names
  Examples.Foundations.

Notation R1 := (MkRegion 1).
Notation R2 := (MkRegion 2).
Notation R3 := (MkRegion 3).
Notation R4 := (MkRegion 4).
Notation La := (MkAtom 1).
Notation Lb := (MkAtom 2).
Notation Lc := (MkAtom 3).
Notation Ld := (MkAtom 4).
Notation Le := (MkAtom 5).
Notation Lf := (MkAtom 6).
Notation fx := (MkVar 0).
Notation x := (MkVar 1).
Notation y := (MkVar 2).
Notation p := (MkVar 3).
Notation l := (MkVar 4).
Notation r := (MkVar 5).

Definition root (L : Atom) (R : Region) : Loc := loc_root L R.

(** [f : ∀ La^R1, Lb^R1. Tree@La^R1 → Tree@Lb^R1]: two quantified atoms
    sharing one region, each at its root. *)
Definition f_scheme : Scheme :=
  MkScheme [(La, R1); (Lb, R1)] [MkLTy Tree (root La R1)] (MkLTy Tree (root Lb R1)).

(** A body using every expression form, all four location expressions, a
    runtime location value, a region local to the function body, and one
    local to a [case] branch:

    letregion R3 : P in                     (annotation P, result type Tree)
    letloc Lc^R3 = start R3 : P in
    let y : P@Lc^R3 = MkP Lc^R3 [] in
    case x of
      Leaf → letregion R4 : Tree in Leaf Lb^R1 []
      Node (p : P@Ld^{R1.(Node,1)}) (l : Tree@Le^R1) (r : Tree@Lf^R1) →
        letloc Lf^R1 = after Tree@Le^R1 in
        letloc Le^R1 = advanceTags La^R1 for Node in
        letloc Ld^{R1.(Node,1)} = advanceField La^R1 (Node,1) beyond P@Ld^{R1.(Node,1)} in
        let y : Tree@Lb^R1 = f [La^R1, Lb^R1] [locval(Le^R1)] in y *)
Definition ρN1 : Pos := MkPos R1 [MkKey Node 1].

Definition f_body : Expr :=
  ELetRegion R3 P
    (ELetLoc (root Lc R3) (LStart R3 P)
      (ELet y (MkLTy P (root Lc R3)) (EData MkP (root Lc R3) [])
        (ECase (VVar x)
          [PClause Leaf [] (ELetRegion R4 Tree (EData Leaf (root Lb R1) []));
           PClause Node [(p, MkLTy P (MkLoc Ld ρN1)); (l, MkLTy Tree (root Le R1)); (r, MkLTy Tree (root Lf R1))]
             (ELetLoc (root Lf R1) (LAfter (MkLTy Tree (root Le R1)))
               (ELetLoc (root Le R1) (LAdvTags (root La R1) Node)
                 (ELetLoc (MkLoc Ld ρN1) (LAdvField (root La R1) Node 1 (MkLTy P (MkLoc Ld ρN1)))
                   (ELet y (MkLTy Tree (root Lb R1))
                      (EApp fx [root La R1; root Lb R1] [VLoc (root Le R1)])
                      (EVal (VVar y))))))]))).

Definition f_decl : FunDecl := MkFunDecl fx f_scheme [x] f_body.

Definition prog : Top := MkTop DD [f_decl] (EApp fx [root La R1; root Lb R1] [VVar x]).

(** The scheme's quantified locations stand at their region's root, and two
    of them share a region. *)
Lemma ex_scheme_roots : sch_quant_locs f_scheme = [MkLoc La (MkPos R1 []); MkLoc Lb (MkPos R1 [])].
Proof. reflexivity. Qed.

(** [Function(f)] returns the scheme, the parameters and the body together. *)
Lemma ex_function_lookup :
  function_lookup [f_decl] fx = Some (f_scheme, [x], f_body) ∧
  FunctionLookup [f_decl] fx f_scheme [x] f_body.
Proof.
  split; [reflexivity|]. apply function_lookup_spec; [|reflexivity].
  unfold FunNamesUnique. simpl. repeat constructor. set_solver.
Qed.

(** An undeclared function has no lookup. *)
Lemma ex_function_lookup_none : function_lookup [f_decl] x = None.
Proof. reflexivity. Qed.

(** The focus of the body is its [letregion] (no leading [let]); the focus of
    a [let] chain is the innermost bound expression, and the maximal context
    is the chain of [let]s. *)
Definition chain : Expr :=
  ELet x (MkLTy P (root La R1)) (ELet y (MkLTy P (root Lb R1)) (EVal (VLoc (root La R1))) (EVal (VVar y)))
    (EVal (VVar x)).

Lemma ex_focus :
  focus f_body = f_body ∧ focus chain = EVal (VLoc (root La R1)) ∧
  max_ctx chain = CLet x (MkLTy P (root La R1)) (CLet y (MkLTy P (root Lb R1)) CHole (EVal (VVar y))) (EVal (VVar x)) ∧
  ctx_depth (max_ctx chain) = 2.
Proof. split_and!; reflexivity. Qed.

(** ** Names *)

(** Every occurrence is counted, binders and annotations included, in
    order and with multiplicity. *)
Lemma ex_binders :
  expr_binders f_body =
    [NRegion R3; NAtom Lc; NVar y; NRegion R4; NVar p; NAtom Ld; NVar l; NAtom Le; NVar r; NAtom Lf;
     NAtom Lf; NAtom Le; NAtom Ld; NVar y].
Proof. reflexivity. Qed.

(** A repeated binder is visible in the binder list ([y], twice), though a
    set would hide it. *)
Lemma ex_repeated_binder : ¬ NoDup (expr_binders f_body).
Proof. by_decide. Qed.

(** The body's free variables are [x] only; the function name [f] is a
    call, not a free variable, but it is an occurrence for freshness. *)
Lemma ex_fv_calls : expr_fv f_body = [x] ∧ expr_calls f_body = [fx] ∧ NVar fx ∈ expr_names f_body.
Proof. split_and!; [reflexivity|reflexivity|by_decide]. Qed.

(** [p] occurs only as a clause binder, [R4] only at a [letregion] binder,
    and [Ld] only in an annotation and at a [letloc]: none of them is free,
    and none is fresh for the body. *)
Lemma ex_not_fresh_binders :
  p ∉ expr_fv f_body ∧ ¬ Fresh (NVar p) (expr_names f_body) ∧
  ¬ Fresh (NRegion R4) (expr_names f_body) ∧ ¬ Fresh (NAtom Ld) (expr_names f_body).
Proof. unfold Fresh. split_and!; by_decide. Qed.

(** An atom that appears only in an annotation of a [let]. *)
Definition annot_only : Expr := ELet y (MkLTy P (root Lf R2)) (EVal (VVar x)) (EVal (VVar y)).

Lemma ex_annotation_only : ¬ Fresh (NAtom Lf) (expr_names annot_only) ∧ ¬ Fresh (NRegion R2) (expr_names annot_only).
Proof. unfold Fresh. split; by_decide. Qed.

(** Names in environments: an atom only in a variable environment's value,
    a variable only as a key, a region only as a key of [Θ]. *)
Definition Γ0 : TEnv := {[ y := MkLTy Tree (root Lc R4) ]}.
Definition Θ0 : Theta := {[ R3 := Tree ]}.

Lemma ex_env_names :
  ¬ Fresh (NAtom Lc) (tenv_names Γ0) ∧ ¬ Fresh (NVar y) (tenv_names Γ0) ∧
  ¬ Fresh (NRegion R3) (theta_names Θ0) ∧ Fresh (NAtom La) (tenv_names Γ0).
Proof. unfold Fresh. split_and!; by_decide. Qed.

(** A fresh atom for the whole program exists, and is computed. *)
Lemma ex_fresh_program : ∃ L, Fresh (NAtom L) (top_names prog).
Proof. eexists. apply fresh_atom_exists. Qed.
