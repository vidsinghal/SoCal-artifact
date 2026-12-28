(** * The operational representative of [e[θ]]

    D-Let-Val and D-Case take [osub extra θ e]. It is total, simultaneous
    and capture-avoiding.
    - When no atom or region binder of [e] is a name of a value of [θ]
      ([SafeAR]), it is [vrep]. [vrep] renames only the variable binders
      named by a variable of a substituted value (a superset of those
      that would capture), and substitutes in one pass.
      - The conflict set [C] is the variables occurring in [θ]'s values.
      - A variable binder [z ∈ C] becomes the fresh variable [r z], and
        its bound occurrences follow it.
      - Every other binder stays as it is: atoms, regions, variables
        outside [C].
      - A free [z ∈ dom θ] becomes [θ(z)], once. Substituted values are
        not substituted again.
      - The fresh names [r] avoid [e]'s names, [dom θ], [θ]'s values'
        names, and [extra]. At a step, [extra] is the whole transition
        footprint.
    - Otherwise it is [csub_avoiding], which freshens every binder.
      [SafeAR] is a syntactic name-clash test, sufficient for capture
      freedom of atoms and regions. The fallback may therefore freshen
      binders that could not capture.

    Typed redexes take the first branch: typing puts atom and region
    binders outside [Σ] ([SoCal.Results.SubstVal.typed_binders_fresh]).
    There the reduct binds the redex's own atoms and regions, so its
    located type and outputs are the redex's
    ([SoCal.Results.SubstBridge]). [csub_avoiding] freshens atom and region
    binders that may reach those outputs. Its results are α-equivalent to
    [osub]'s ([SoCal.Results.OpSubst.osub_csub_avoiding_alpha]), but they
    do not keep the interface ([SoCal.Examples.SubstVal.ex_csub_interface]).

    [vs C r θa Y] is the pass itself:
    - [θa] is the active part of [θ];
    - [Y ⊆ C] lists the conflicting variables whose renamed binder is in
      scope.

    At a singleton [θ] it is [ts]
    ([SoCal.Results.OpSubst.vrep_singleton]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename Subst CASubst.

Definition is_var_name (n : Name) : bool := match n with NVar _ => true | _ => false end.

(** The names of [θ]'s values. *)
Definition sub_names (θ : gmap Var Val) : list Name := mjoin (val_names <$> (map_to_list θ).*2).

(** No atom or region binder of [e] is a name of a value of [θ]. *)
Definition SafeAR (θ : gmap Var Val) (e : Expr) : Prop :=
  Forall (λ n, n ∈ sub_names θ → is_var_name n = true) (expr_binders e).

Global Instance SafeAR_dec θ e : Decision (SafeAR θ e).
Proof. unfold SafeAR. apply _. Defined.

(** The conflict set: the variables of [θ]'s values. *)
Definition sub_conf (θ : gmap Var Val) : list Var := remove_dups (vars_of (sub_names θ)).

Section vs.
  Context (C : list Var) (r : Var → Var).

  (** A variable binder's new name. *)
  Definition vb (z : Var) : Var := if decide (z ∈ C) then r z else z.

  Definition vval (θa : gmap Var Val) (Y : list Var) (w : Val) : Val :=
    match w with
    | VVar z => match θa !! z with Some u => u | None => if decide (z ∈ Y) then VVar (r z) else VVar z end
    | VLoc l => VLoc l
    end.

  Fixpoint vs (θa : gmap Var Val) (Y : list Var) (e : Expr) : Expr :=
    match e with
    | EVal w => EVal (vval θa Y w)
    | EApp f locs args => EApp f locs (vval θa Y <$> args)
    | EData K l args => EData K l (vval θa Y <$> args)
    | ELet z t e1 e2 =>
        ELet (vb z) t (vs θa Y e1) (vs (delete z θa) (if decide (z ∈ C) then z :: Y else Y) e2)
    | ELetLoc l le e0 => ELetLoc l le (vs θa Y e0)
    | ELetRegion R τ e0 => ELetRegion R τ (vs θa Y e0)
    | ECase w pats => ECase (vval θa Y w) (List.map (vs_pat θa Y) pats)
    end
  with vs_pat (θa : gmap Var Val) (Y : list Var) (p : Pat) : Pat :=
    match p with
    | PClause K bs e0 =>
        PClause K ((λ b : Var * LTy, (vb b.1, b.2)) <$> bs)
          (vs (foldr delete θa bs.*1) (filter (λ z, z ∈ C) bs.*1 ++ Y) e0)
    end.
End vs.

(** [k] distinct variables, none a variable of [avoid]. *)
Fixpoint var_supply (avoid : list Name) (k : nat) : list Var :=
  match k with
  | 0 => []
  | S k => let s := var_supply avoid k in fresh (list_to_set (vars_of (avoid ++ (NVar <$> s))) : gset Var) :: s
  end.

(** The names the fresh variables avoid. *)
Definition vrep_avoid (extra : list Name) (θ : gmap Var Val) (e : Expr) : list Name := csub_avoid θ e ++ extra.

(** [r]: the [i]-th conflicting variable to the [i]-th fresh one. *)
Definition vrep_r (extra : list Name) (θ : gmap Var Val) (e : Expr) (z : Var) : Var :=
  default z ((list_to_map (zip (sub_conf θ) (var_supply (vrep_avoid extra θ e) (length (sub_conf θ))))
                : gmap Var Var) !! z).

Definition vrep (extra : list Name) (θ : gmap Var Val) (e : Expr) : Expr :=
  vs (sub_conf θ) (vrep_r extra θ e) θ [] e.

Definition osub (extra : list Name) (θ : gmap Var Val) (e : Expr) : Expr :=
  if decide (SafeAR θ e) then vrep extra θ e else csub_avoiding extra θ e.
