(** * Capture-avoiding substitution

    - [casub Γ θ e₁ e₂]: the binding-aware specification. [e₂] is a
      capture-avoiding substitution of [θ] into [e₁] when the two have the
      same shape, with binders related pairwise by the stack [Γ] (as in
      [alpha]), and the variable occurrences behave as follows.
      - A variable occurrence bound in [e₁] corresponds to the occurrence
        of its binder's partner in [e₂].
      - A free occurrence of [x ∈ dom θ] becomes [θ(x)] itself, none of
        whose names is a name [Γ] binds in [e₂]; nothing captures it.
      - Every other free occurrence stays, free.

      Locations, annotations and location expressions are related as by
      [alpha], and call names are equal.
    - [CaSubst θ e e'] is [casub [] θ e e']. Its results form one
      α-class ([SoCal.Results.CASubst]).
    - [csub θ e], the algorithm: freshen every binder of [e] with the
      canonical supply [gen_supply], which avoids the names of [e], [dom θ]
      and the names of [θ]'s values; then substitute with [vsub]. It is
      total and deterministic; it freshens every binder, not only the
      conflicting ones, so it agrees with [vsub] up to α-equivalence, not
      syntactically. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename Subst.

(** ** The specification *)

Definition csv (Γ : Ren) (θ : gmap Var Val) (v1 v2 : Val) : Prop :=
  match v1 with
  | VVar x =>
      if decide (NVar x ∈ Γ.*1) then alpha_val Γ v1 v2
      else match θ !! x with
           | Some v => v2 = v ∧ ∀ n, n ∈ val_names v → n ∉ Γ.*2
           | None => alpha_val Γ v1 v2
           end
  | VLoc _ => alpha_val Γ v1 v2
  end.

Fixpoint casub (Γ : Ren) (θ : gmap Var Val) (e1 e2 : Expr) : Prop :=
  match e1, e2 with
  | EVal v1, EVal v2 => csv Γ θ v1 v2
  | EApp f1 locs1 args1, EApp f2 locs2 args2 =>
      f1 = f2 ∧ Forall2 (alpha_loc Γ) locs1 locs2 ∧ Forall2 (csv Γ θ) args1 args2
  | EData K1 l1 args1, EData K2 l2 args2 => K1 = K2 ∧ alpha_loc Γ l1 l2 ∧ Forall2 (csv Γ θ) args1 args2
  | ELet x1 t1 e1 e1', ELet x2 t2 e2 e2' =>
      alpha_lty Γ t1 t2 ∧ casub Γ θ e1 e2 ∧ casub ((NVar x1, NVar x2) :: Γ) θ e1' e2'
  | ELetLoc l1 le1 e1, ELetLoc l2 le2 e2 =>
      alpha_pos Γ (loc_pos l1) (loc_pos l2) ∧ alpha_le Γ le1 le2 ∧
      casub ((NAtom (loc_atom l1), NAtom (loc_atom l2)) :: Γ) θ e1 e2
  | ELetRegion R1 τ1 e1, ELetRegion R2 τ2 e2 => τ1 = τ2 ∧ casub ((NRegion R1, NRegion R2) :: Γ) θ e1 e2
  | ECase v1 pats1, ECase v2 pats2 =>
      csv Γ θ v1 v2 ∧
      (fix go (ps1 ps2 : list Pat) : Prop :=
         match ps1, ps2 with
         | [], [] => True
         | p1 :: ps1', p2 :: ps2' => casub_pat Γ θ p1 p2 ∧ go ps1' ps2'
         | _, _ => False
         end) pats1 pats2
  | _, _ => False
  end
with casub_pat (Γ : Ren) (θ : gmap Var Val) (p1 p2 : Pat) : Prop :=
  match p1, p2 with
  | PClause K1 bs1 e1, PClause K2 bs2 e2 =>
      K1 = K2 ∧ Forall2 (alpha_binder Γ) bs1 bs2 ∧ casub (binder_pairs bs1 bs2 ++ Γ) θ e1 e2
  end.

Definition CaSubst (θ : gmap Var Val) (e e' : Expr) : Prop := casub [] θ e e'.

(** ** The algorithm *)

(** A name of the sort of [n], not in [avoid]. *)
Definition pick (n : Name) (avoid : list Name) : Name :=
  match n with
  | NAtom _ => NAtom (fresh (list_to_set (atoms_of avoid) : gset Atom))
  | NRegion _ => NRegion (fresh (list_to_set (regions_of avoid) : gset Region))
  | NVar _ => NVar (fresh (list_to_set (vars_of avoid) : gset Var))
  end.

(** One name per template entry, of its sort, avoiding [avoid] and each
    other. *)
Fixpoint gen_supply (avoid tmpl : list Name) : list Name :=
  match tmpl with
  | [] => []
  | n :: tmpl' => let s := gen_supply avoid tmpl' in pick n (avoid ++ s) :: s
  end.

(** The names a substitution must avoid: [e]'s, [dom θ], and its values'. *)
Definition csub_avoid (θ : gmap Var Val) (e : Expr) : list Name :=
  expr_names e ++ (NVar <$> (map_to_list θ).*1) ++ mjoin (val_names <$> (map_to_list θ).*2).

Definition csub (θ : gmap Var Val) (e : Expr) : Expr :=
  match freshen (gen_supply (csub_avoid θ e) (expr_binders e)) e with
  | Some e1 => vsub θ e1
  | None => e
  end.

(** ** Choosing the representative in context

    [csub] picks binders that avoid only [e] and [θ]. In an operational
    step the result is placed back in its context, beside a runtime map,
    declarations and [dom Θ]. [csub_avoiding extra θ e] also avoids the
    names [extra]. It is another representative of the same α-class
    ([SoCal.Results.CASubst]), not a new premise of anything. *)
Definition csub_avoiding (extra : list Name) (θ : gmap Var Val) (e : Expr) : Expr :=
  match freshen (gen_supply (csub_avoid θ e ++ extra) (expr_binders e)) e with
  | Some e1 => vsub θ e1
  | None => e
  end.
