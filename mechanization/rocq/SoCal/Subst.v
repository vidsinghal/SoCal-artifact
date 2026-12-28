(** * Term-variable substitution and location substitution

    - [vsub θ e]: simultaneous substitution of values for term variables,
      [θ : gmap Var Val]. One pass replaces every free occurrence of a
      variable of [dom θ] in value position; a [let] or clause binder
      removes its own variables from [θ] for its scope. A call's function
      name is untouched. The substituted values are not renamed: the
      operation is capture-avoiding when no binder of [e] names a name of
      a substituted value ([NoCapture], [SoCal.Results.Subst]).
    - [vec_subst xs vs]: the simultaneous substitution [x⃗ ↦ v⃗], defined at
      equal lengths and pairwise-distinct [x⃗].
    - [LocSubst] (def:locsubst): root locations [L⃗^{R⃗}] (atom, region at the
      empty path) and target locations [L'⃗^{ρ'⃗}].
      - [LSWF] is well-formedness: equal lengths, pairwise-distinct root
        atoms, one target position per domain region (def:locsubst's
        item); the fourth conjunct, one target atom per root atom, follows
        from the distinct root atoms and is kept for convenience
        (def:locsubst no longer lists it).
      - [ls_pos σ R] is the target position of a domain region, and
        [ls_atom σ R L] the atom map at [R].
      - [ls_loc] acts on locations; [ls_lty], [ls_le], [ls_val], [ls_expr]
        act location by location. Bare regions ([start R], [letregion R])
        are not locations and are not rewritten.

      Actions on static and allocation environments: [SoCal.LocAction] (one
      root), [SoCal.Relocation] and [SoCal.LocSubstEnv] (any number of
      roots). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names.

(** ** Term-variable substitution *)

Section vsub.
  Context (θ : gmap Var Val).

  Definition sv (v : Val) : Val := match v with VVar x => default (VVar x) (θ !! x) | VLoc l => VLoc l end.
End vsub.

Fixpoint vsub (θ : gmap Var Val) (e : Expr) : Expr :=
  match e with
  | EVal v => EVal (sv θ v)
  | EApp f locs args => EApp f locs (sv θ <$> args)
  | EData K l args => EData K l (sv θ <$> args)
  | ELet x t e1 e2 => ELet x t (vsub θ e1) (vsub (delete x θ) e2)
  | ELetLoc l le e0 => ELetLoc l le (vsub θ e0)
  | ELetRegion R τ e0 => ELetRegion R τ (vsub θ e0)
  | ECase v pats => ECase (sv θ v) (List.map (vsub_pat θ) pats)
  end
with vsub_pat (θ : gmap Var Val) (p : Pat) : Pat :=
  match p with PClause K bs e0 => PClause K bs (vsub (foldr delete θ bs.*1) e0) end.

(** [x⃗ ↦ v⃗]: equal lengths and distinct variables. Repeated variables are
    rejected: the simultaneous substitution is defined only at pairwise
    distinct variables (def:value-subst), so D-App and D-Case do not apply
    there. *)
Definition vec_subst (xs : list Var) (vs : list Val) : option (gmap Var Val) :=
  if decide (length xs = length vs ∧ NoDup xs) then Some (list_to_map (zip xs vs)) else None.

(** No binder of [e] names a name of a value [θ] substitutes. *)
Definition NoCapture (θ : gmap Var Val) (e : Expr) : Prop :=
  ∀ n, n ∈ expr_binders e → ∀ x v, θ !! x = Some v → n ∉ val_names v.

(** ** Location substitution (def:locsubst) *)

Record LocSubst := MkLS { ls_roots : list (Atom * Region); ls_targets : list Loc }.

Definition LSWF (σ : LocSubst) : Prop :=
  length (ls_roots σ) = length (ls_targets σ) ∧
  NoDup (ls_roots σ).*1 ∧
  (∀ i k ri rk ti tk, ls_roots σ !! i = Some ri → ls_roots σ !! k = Some rk →
     ls_targets σ !! i = Some ti → ls_targets σ !! k = Some tk → ri.2 = rk.2 → loc_pos ti = loc_pos tk) ∧
  (∀ i k ri rk ti tk, ls_roots σ !! i = Some ri → ls_roots σ !! k = Some rk →
     ls_targets σ !! i = Some ti → ls_targets σ !! k = Some tk → ri.1 = rk.1 → loc_atom ti = loc_atom tk).


Definition ls_pairs (σ : LocSubst) : list ((Atom * Region) * Loc) := zip (ls_roots σ) (ls_targets σ).

(** [ρ_σ(R)]: the target position of a domain region (any of its roots';
    item 1 makes them one). Outside [LSWF] it reads the first root at [R],
    a value with no source meaning: results that identify it with the
    source's action assume [LSWF]. *)
Definition ls_pos (σ : LocSubst) (R : Region) : option Pos :=
  (λ p : (Atom * Region) * Loc, loc_pos p.2) <$> head (filter (λ p : (Atom * Region) * Loc, p.1.2 = R) (ls_pairs σ)).

(** [a_R(L)]: the target atom of the root [L^R], or [L]. *)
Definition ls_atom (σ : LocSubst) (R : Region) (L : Atom) : Atom :=
  match head (filter (λ p : (Atom * Region) * Loc, p.1 = (L, R)) (ls_pairs σ)) with
  | Some p => loc_atom p.2
  | None => L
  end.

(** [L^{R.π}σ = a_R(L)^{ρ_σ(R).π}] at a domain region, [L^ρ] elsewhere. *)
Definition ls_loc (σ : LocSubst) (l : Loc) : Loc :=
  match ls_pos σ (pos_region (loc_pos l)) with
  | Some ρ' => MkLoc (ls_atom σ (pos_region (loc_pos l)) (loc_atom l)) (pos_extend ρ' (pos_path (loc_pos l)))
  | None => l
  end.

Definition ls_lty (σ : LocSubst) (t : LTy) : LTy := MkLTy (lty_ty t) (ls_loc σ (lty_loc t)).
Definition ls_le (σ : LocSubst) (le : LocExpr) : LocExpr :=
  match le with
  | LStart R τ => LStart R τ
  | LAdvTags l K => LAdvTags (ls_loc σ l) K
  | LAfter t => LAfter (ls_lty σ t)
  | LAdvField l K j t => LAdvField (ls_loc σ l) K j (ls_lty σ t)
  end.
Definition ls_val (σ : LocSubst) (v : Val) : Val := match v with VVar x => VVar x | VLoc l => VLoc (ls_loc σ l) end.

Fixpoint ls_expr (σ : LocSubst) (e : Expr) : Expr :=
  match e with
  | EVal v => EVal (ls_val σ v)
  | EApp f locs args => EApp f (ls_loc σ <$> locs) (ls_val σ <$> args)
  | EData K l args => EData K (ls_loc σ l) (ls_val σ <$> args)
  | ELet x t e1 e2 => ELet x (ls_lty σ t) (ls_expr σ e1) (ls_expr σ e2)
  | ELetLoc l le e0 => ELetLoc (ls_loc σ l) (ls_le σ le) (ls_expr σ e0)
  | ELetRegion R τ e0 => ELetRegion R τ (ls_expr σ e0)
  | ECase v pats => ECase (ls_val σ v) (List.map (ls_pat σ) pats)
  end
with ls_pat (σ : LocSubst) (p : Pat) : Pat :=
  match p with PClause K bs e0 => PClause K ((λ b : Var * LTy, (b.1, ls_lty σ b.2)) <$> bs) (ls_expr σ e0) end.

(** The names [σ] reads or writes: its roots' and targets' atoms and
    regions. *)
Definition ls_names (σ : LocSubst) : list Name :=
  mjoin ((λ q : Atom * Region, [NAtom q.1; NRegion q.2]) <$> ls_roots σ) ++ mjoin (loc_names <$> ls_targets σ).

(** No binder of [e] is one of [σ]'s names: [σ] neither renames a binder
    nor moves a target into a binder's scope. *)
Definition LSApplicable (σ : LocSubst) (e : Expr) : Prop := ∀ n, n ∈ expr_binders e → n ∉ ls_names σ.
