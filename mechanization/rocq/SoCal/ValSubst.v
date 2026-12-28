(** * The typed representative of [e[x ↦ v]], and variable renaming

    lem:subst-val's proof renames a binder of [e] that is a variable of
    [v] before substituting, so that no free variable of [v] is captured.
    [tsubst x v e] does exactly that, and nothing more.
    - When [v = y], a variable, every binder of [e] named [y], a [let] or
      clause variable, is renamed to one fresh variable [y_f]. Its bound
      occurrences follow it. Nested such binders all take [y_f], each
      shadowing the last, as their originals did.
    - Every free occurrence of [x] (not beneath a binder of [x]) becomes
      [v].
    - Nothing else changes: no atom or region binder, no other variable
      binder, no location.

    [y_f] avoids [e]'s names, [v]'s and [x] ([tsub_fresh]). The operation
    is parameterized by it ([ts]). The typing theorem holds at every
    admissible choice ([SoCal.Results.SubstVal.lem_subst_val_any]), and
    the source statement is given at the canonical one.

    [SoCal.Results.ValSubst] proves that [tsubst x v e] meets the
    binding-aware specification [CaSubst {x ↦ v}], so it is α-equivalent
    to [csub]. That needs atom and region binders not to capture [v]'s
    atom or region, which typing guarantees.

    [var_rename x x' e] is lem:rename-var's [e[x/x']], the lexical renaming
    of the free occurrences of [x], as D-LetLoc-*'s [atom_rename] is for
    atoms. When [x'] occurs nowhere in [e] it is [tsubst x x' e]
    ([SoCal.Results.SubstVal.ts_var_rename]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename.

Section ts.
  Context (x : Var) (v : Val) (yf : Var).

  (** [z] is a variable of [v]. *)
  Definition is_y (z : Var) : bool := match v with VVar y => bool_decide (z = y) | VLoc _ => false end.

  (** A binder's new name. *)
  Definition tb (z : Var) : Var := if is_y z then yf else z.

  (** [act]: [x] is free here (no binder of [x] above). [yb]: a renamed
      binder of [v]'s variable is in scope. *)
  Definition tval (act yb : bool) (w : Val) : Val :=
    match w with
    | VVar z => if act && bool_decide (z = x) then v else if yb && is_y z then VVar yf else VVar z
    | VLoc l => VLoc l
    end.

  Fixpoint ts (act yb : bool) (e : Expr) : Expr :=
    match e with
    | EVal w => EVal (tval act yb w)
    | EApp f locs args => EApp f locs (tval act yb <$> args)
    | EData K l args => EData K l (tval act yb <$> args)
    | ELet z t e1 e2 => ELet (tb z) t (ts act yb e1) (ts (act && bool_decide (z ≠ x)) (yb || is_y z) e2)
    | ELetLoc l le e0 => ELetLoc l le (ts act yb e0)
    | ELetRegion R τ e0 => ELetRegion R τ (ts act yb e0)
    | ECase w pats => ECase (tval act yb w) (List.map (ts_pat act yb) pats)
    end
  with ts_pat (act yb : bool) (p : Pat) : Pat :=
    match p with
    | PClause K bs e0 =>
        PClause K ((λ b : Var * LTy, (tb b.1, b.2)) <$> bs)
          (ts (act && bool_decide (x ∉ bs.*1)) (yb || existsb is_y bs.*1) e0)
    end.
End ts.

(** The fresh variable: none of [e]'s, [v]'s or [x]. *)
Definition tsub_fresh (x : Var) (v : Val) (e : Expr) : Var :=
  fresh (list_to_set (vars_of (NVar x :: val_names v ++ expr_names e)) : gset Var).

Definition tsubst (x : Var) (v : Val) (e : Expr) : Expr := ts x v (tsub_fresh x v e) true false e.

(** lem:rename-var's [e[x/x']]: lexical renaming of [x]'s free occurrences. *)
Definition var_rename (x x' : Var) (e : Expr) : Expr := rn [(NVar x, NVar x')] e.
