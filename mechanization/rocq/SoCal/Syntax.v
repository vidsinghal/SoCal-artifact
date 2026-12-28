(** * Located types, terms, functions, programs, evaluation contexts

    Section "Located Types, Values, Expressions, Functions, and Programs" of
    [socal-design.tex]: gr:locatedtypes, gr:locexpr, gr:termgrammar,
    gr:functiondecl, gr:program-top, def:function-lookup, gr:evalctx,
    def:evalfocus.

    The syntax is plain data. It represents ill-formed programs too: no
    typing, scoping or admission condition is built into a constructor.
    Runtime location values [locval(L^ρ)] are ordinary values; that a source
    program contains none is a later admission condition, not a restriction
    here. Names are nominal and terms are not quotiented by α-equivalence:
    every binder carries its own name. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions.

(** ** Located types and type schemes (gr:locatedtypes) *)

(** [τ@loc]. *)
Record LTy := MkLTy { lty_ty : Ty; lty_loc : Loc }.

(** [∀_{L⃗^{R⃗}}. τ̂⃗ → τ̂]: the quantified locations as (atom, region)
    pairs, each standing at its region's root [L^{R.ε}]; several atoms may
    share one region. Then the argument located types and the result. *)
Record Scheme := MkScheme {
  sch_quant : list (Atom * Region); sch_args : list LTy; sch_res : LTy
}.

(** The quantified locations, at their regions' roots. *)
Definition sch_quant_locs (ts : Scheme) : list Loc :=
  (λ q : Atom * Region, loc_root q.1 q.2) <$> sch_quant ts.

(** ** Location expressions (gr:locexpr) *)

Inductive LocExpr :=
  | LStart (R : Region) (τ : Ty)                       (* start R : τ *)
  | LAdvTags (l : Loc) (K : Con)                        (* advanceTags L^ρ for K *)
  | LAfter (t : LTy)                                    (* after τ̂ *)
  | LAdvField (l : Loc) (K : Con) (j : nat) (t : LTy).  (* advanceField L^ρ (K,j) beyond τ̂ *)

(** ** Values, expressions and pattern clauses (gr:termgrammar) *)

(** [v ::= x | locval(L^ρ)]. *)
Inductive Val := VVar (x : Var) | VLoc (l : Loc).

Inductive Expr :=
  | EVal (v : Val)                                          (* v *)
  | EApp (f : Var) (locs : list Loc) (args : list Val)      (* f [L⃗^ρ⃗] v⃗ *)
  | EData (K : Con) (dst : Loc) (args : list Val)           (* K L^ρ v⃗ *)
  | ELet (x : Var) (t : LTy) (e1 e2 : Expr)                 (* let x : τ̂ = e1 in e2 *)
  | ELetLoc (l : Loc) (le : LocExpr) (e : Expr)             (* letloc L^ρ = le in e *)
  | ELetRegion (R : Region) (τ : Ty) (e : Expr)             (* letregion R : τ in e *)
  | ECase (v : Val) (pats : list Pat)                       (* case v of pat⃗ *)
with Pat :=
  | PClause (K : Con) (binders : list (Var * LTy)) (body : Expr).  (* K (x : τ̂)⃗ → e *)

(** Application arguments and the case scrutinee are values by
    construction ([list Val], [Val]). The name [f] of [f [L⃗^ρ⃗] v⃗] is a
    function name, resolved by [Function(f)] (def:function-lookup); it is
    not a value and not a term-variable occurrence of the variable
    environment. *)

Definition pat_con (p : Pat) : Con := match p with PClause K _ _ => K end.
Definition pat_binders (p : Pat) : list (Var * LTy) := match p with PClause _ bs _ => bs end.
Definition pat_body (p : Pat) : Expr := match p with PClause _ _ e => e end.

(** Induction over expressions and clauses together, with a hypothesis for
    every clause of a [case]. *)
Section Expr_ind.
  Context (P : Expr → Prop) (Q : Pat → Prop).
  Context (Hval : ∀ v, P (EVal v))
    (Happ : ∀ f locs args, P (EApp f locs args))
    (Hdata : ∀ K l args, P (EData K l args))
    (Hlet : ∀ x t e1 e2, P e1 → P e2 → P (ELet x t e1 e2))
    (Hletloc : ∀ l le e, P e → P (ELetLoc l le e))
    (Hletregion : ∀ R τ e, P e → P (ELetRegion R τ e))
    (Hcase : ∀ v pats, Forall Q pats → P (ECase v pats))
    (Hpat : ∀ K bs e, P e → Q (PClause K bs e)).

  Fixpoint Expr_ind' (e : Expr) : P e :=
    match e with
    | EVal v => Hval v
    | EApp f locs args => Happ f locs args
    | EData K l args => Hdata K l args
    | ELet x t e1 e2 => Hlet x t e1 e2 (Expr_ind' e1) (Expr_ind' e2)
    | ELetLoc l le e => Hletloc l le e (Expr_ind' e)
    | ELetRegion R τ e => Hletregion R τ e (Expr_ind' e)
    | ECase v pats =>
        Hcase v pats
          ((fix go (l : list Pat) : Forall Q l :=
              match l with
              | [] => Forall_nil_2 _
              | p :: l' => Forall_cons_2 _ _ _ (Pat_ind' p) (go l')
              end) pats)
    end
  with Pat_ind' (p : Pat) : Q p :=
    match p with PClause K bs e => Hpat K bs e (Expr_ind' e) end.
End Expr_ind.

(** ** Function declarations and programs *)

(** [f : ts ; f x⃗ = e] (gr:functiondecl): the two occurrences of [f] are one
    metavariable, so one name. *)
Record FunDecl := MkFunDecl {
  fd_name : Var; fd_scheme : Scheme; fd_params : list Var; fd_body : Expr
}.

(** [top ::= dd⃗ ; fd⃗ ; e] (gr:program-top), named after the document's
    metavariable [top]. *)
Record Top := MkTop { top_decls : Decls; top_funs : list FunDecl; top_main : Expr }.

(** Each function declared once: the uniqueness def:function-lookup rests
    on. *)
Definition FunNamesUnique (FD : list FunDecl) : Prop := NoDup (fd_name <$> FD).

(** [Function(f) = (ts, x⃗, e)] (def:function-lookup): the scheme,
    parameter vector and body [fd⃗] declares for [f]. A definite
    description: it holds only when every declaration named [f] is that
    one. *)
Definition FunctionLookup (FD : list FunDecl) (f : Var) (ts : Scheme) (xs : list Var) (e : Expr)
    : Prop :=
  ∃ fd, fd ∈ FD ∧ fd_name fd = f ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    ∀ fd', fd' ∈ FD → fd_name fd' = f → fd' = fd.

(** [Function(f)], computed: the first declaration named [f]. *)
Definition function_lookup (FD : list FunDecl) (f : Var) : option (Scheme * list Var * Expr) :=
  (λ fd, (fd_scheme fd, fd_params fd, fd_body fd)) <$> head (filter (λ fd, fd_name fd = f) FD).

(** ** Evaluation contexts and focus (gr:evalctx, def:evalfocus) *)

(** [E ::= [] | let x : τ̂ = E in e₂]: contexts descend through the bound
    expression of a [let] only. *)
Inductive Ctx := CHole | CLet (x : Var) (t : LTy) (E : Ctx) (e2 : Expr).

(** [E[e₀]]. *)
Fixpoint fill (E : Ctx) (e0 : Expr) : Expr :=
  match E with CHole => e0 | CLet x t E' e2 => ELet x t (fill E' e0) e2 end.

(** [E₁[E₂]], the context [E₂] placed in [E₁]'s hole. *)
Fixpoint ctx_comp (E1 E2 : Ctx) : Ctx :=
  match E1 with CHole => E2 | CLet x t E e2 => CLet x t (ctx_comp E E2) e2 end.

(** The number of [let] layers. *)
Fixpoint ctx_depth (E : Ctx) : nat := match E with CHole => 0 | CLet _ _ E _ => S (ctx_depth E) end.

(** Whether an expression is a [let]. *)
Definition is_let (e : Expr) : bool := match e with ELet _ _ _ _ => true | _ => false end.

(** The context as large as the grammar allows: descend into the bound
    expression of every leading [let]. *)
Fixpoint max_ctx (e : Expr) : Ctx :=
  match e with ELet x t e1 e2 => CLet x t (max_ctx e1) e2 | _ => CHole end.

(** [focus(e)] (def:evalfocus): the [e₀] with [e = E[e₀]] for that largest
    [E]: the first expression, descending through bound expressions, that
    is not a [let]. *)
Fixpoint focus (e : Expr) : Expr :=
  match e with ELet _ _ e1 _ => focus e1 | _ => e end.

#[global] Instance LTy_eq_dec : EqDecision LTy.
Proof. solve_decision. Defined.
#[global] Instance Scheme_eq_dec : EqDecision Scheme.
Proof. solve_decision. Defined.
#[global] Instance LocExpr_eq_dec : EqDecision LocExpr.
Proof. solve_decision. Defined.
#[global] Instance Val_eq_dec : EqDecision Val.
Proof. solve_decision. Defined.
