(** * Names, occurrences, and freshness

    def:fresh-core: a name (a location atom, a region, or a term variable)
    is fresh for finite syntactic objects when it occurs in none of them,
    free or bound. This module computes, for every syntactic and
    environment object implemented so far, the list of its name
    occurrences: every occurrence, bound occurrences and binders included,
    in a fixed order and with multiplicity.

    Three analyses are kept apart:
    - [*_names]: all occurrences, for freshness;
    - [*_binders]: the binding occurrences only, in order and with
      multiplicity, so that a later binder-uniqueness condition can see a
      repeated binder (a set could not);
    - [expr_fv]: the free term-variable occurrences of values, and
      [expr_calls]: the function names called. A call's name is resolved by
      [Function(f)], not by the variable environment, so it is not a free
      term-variable occurrence; it is an occurrence of the name [f] for
      freshness.

    Neither the dynamic freshness convention nor [SinglyBound] is
    implemented here.

    Allocation environments. The production environment can hold infinite
    families, whose occurrences are not a list. The author-approved reading
    of def:fresh-core: a name is fresh when it occurs nowhere in the object,
    including its keys and values; this applies to infinite allocation
    families, and does not imply that a fresh name exists. So:
    - [FamOcc], [AStateOcc], [AEnvOcc] are the propositional occurrence
      relations of production families, states and environments, and
      [AFresh] is freshness for an environment;
    - [astate_names], [aenv_names] list the occurrences of a finite
      ([SoCal.FinEnvs]) state or environment, and
      [SoCal.Results.Names] proves that they list exactly the occurrences
      of its denotation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Envs FinEnvs.

(** A name of one of the three sorts def:fresh-core quantifies over. *)
Inductive Name := NAtom (L : Atom) | NRegion (R : Region) | NVar (x : Var).

#[global] Instance Name_eq_dec : EqDecision Name.
Proof. solve_decision. Defined.

(** ** Occurrences in syntax *)

(** A position contributes its region (a path holds no name). *)
Definition pos_names (ρ : Pos) : list Name := [NRegion (pos_region ρ)].
(** A location [L^ρ] contributes its atom and its position's region. *)
Definition loc_names (l : Loc) : list Name := NAtom (loc_atom l) :: pos_names (loc_pos l).
Definition lty_names (t : LTy) : list Name := loc_names (lty_loc t).
Definition scheme_names (ts : Scheme) : list Name :=
  mjoin ((λ q : Atom * Region, [NAtom q.1; NRegion q.2]) <$> sch_quant ts) ++
  mjoin (lty_names <$> sch_args ts) ++ lty_names (sch_res ts).

Definition locexpr_names (le : LocExpr) : list Name :=
  match le with
  | LStart R _ => [NRegion R]
  | LAdvTags l _ => loc_names l
  | LAfter t => lty_names t
  | LAdvField l _ _ t => loc_names l ++ lty_names t
  end.

Definition val_names (v : Val) : list Name :=
  match v with VVar x => [NVar x] | VLoc l => loc_names l end.

(** Every name occurrence of an expression, binders included. *)
Fixpoint expr_names (e : Expr) : list Name :=
  match e with
  | EVal v => val_names v
  | EApp f locs args => NVar f :: mjoin (loc_names <$> locs) ++ mjoin (val_names <$> args)
  | EData _ l args => loc_names l ++ mjoin (val_names <$> args)
  | ELet x t e1 e2 => NVar x :: lty_names t ++ expr_names e1 ++ expr_names e2
  | ELetLoc l le e => loc_names l ++ locexpr_names le ++ expr_names e
  | ELetRegion R _ e => NRegion R :: expr_names e
  | ECase v pats => val_names v ++ mjoin (List.map pat_names pats)
  end
with pat_names (p : Pat) : list Name :=
  match p with
  | PClause _ bs e => mjoin ((λ b : Var * LTy, NVar b.1 :: lty_names b.2) <$> bs) ++ expr_names e
  end.

(** The binding occurrences, in order: [let] variables, [letloc] atoms,
    [letregion] regions, and each [case] clause's variables and the atoms of
    its annotations. *)
Fixpoint expr_binders (e : Expr) : list Name :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet x _ e1 e2 => NVar x :: expr_binders e1 ++ expr_binders e2
  | ELetLoc l _ e => NAtom (loc_atom l) :: expr_binders e
  | ELetRegion R _ e => NRegion R :: expr_binders e
  | ECase _ pats => mjoin (List.map pat_binders_names pats)
  end
with pat_binders_names (p : Pat) : list Name :=
  match p with
  | PClause _ bs e =>
      mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs) ++ expr_binders e
  end.

Definition val_fv (v : Val) : list Var := match v with VVar x => [x] | VLoc _ => [] end.

(** Free term-variable occurrences: variables in value position not bound
    by an enclosing [let] or [case] clause. *)
Fixpoint expr_fv (e : Expr) : list Var :=
  match e with
  | EVal v => val_fv v
  | EApp _ _ args => mjoin (val_fv <$> args)
  | EData _ _ args => mjoin (val_fv <$> args)
  | ELet x _ e1 e2 => expr_fv e1 ++ filter (λ y, y ≠ x) (expr_fv e2)
  | ELetLoc _ _ e => expr_fv e
  | ELetRegion _ _ e => expr_fv e
  | ECase v pats => val_fv v ++ mjoin (List.map pat_fv pats)
  end
with pat_fv (p : Pat) : list Var :=
  match p with PClause _ bs e => filter (λ y, y ∉ bs.*1) (expr_fv e) end.

(** The function names an expression calls. *)
Fixpoint expr_calls (e : Expr) : list Var :=
  match e with
  | EApp f _ _ => [f]
  | ELet _ _ e1 e2 => expr_calls e1 ++ expr_calls e2
  | ELetLoc _ _ e | ELetRegion _ _ e => expr_calls e
  | ECase _ pats => mjoin (List.map pat_calls pats)
  | _ => []
  end
with pat_calls (p : Pat) : list Var := match p with PClause _ _ e => expr_calls e end.

Definition fundecl_names (fd : FunDecl) : list Name :=
  NVar (fd_name fd) :: scheme_names (fd_scheme fd) ++ (NVar <$> fd_params fd) ++ expr_names (fd_body fd).

Definition fundecls_names (FD : list FunDecl) : list Name := mjoin (fundecl_names <$> FD).

(** A top-level program [dd⃗ ; fd⃗ ; e]: its declarations name no atom,
    region or variable. *)
Definition top_names (P : Top) : list Name :=
  fundecls_names (top_funs P) ++ expr_names (top_main P).

(** ** Occurrences in environments *)

Definition theta_names (Θ : Theta) : list Name := NRegion <$> (map_to_list Θ).*1.
Definition tenv_names (Γ : TEnv) : list Name :=
  mjoin ((λ xt : Var * LTy, NVar xt.1 :: lty_names xt.2) <$> map_to_list Γ).
Definition locset_names (X : LocSet) : list Name := mjoin (loc_names <$> elements X).
Definition cenv_names (C : CEnv) : list Name :=
  mjoin ((λ ll : Loc * LocExpr, loc_names ll.1 ++ locexpr_names ll.2) <$> map_to_list C).
(** An allocation environment: its region keys and the atoms its families
    hold. [φ] carries no name, and a family's keys are paths, which hold no
    name. Every entry of a raw family counts, also one off [paths(τ_R)]: it
    is part of the object. *)
Definition FamOcc (f : Family) (a : Name) : Prop := ∃ π L, f π = Some L ∧ a = NAtom L.

Definition AStateOcc (s : AState) (a : Name) : Prop :=
  match s with Unstarted => False | Started f => FamOcc f a end.

Definition AEnvOcc (A : AEnv) (a : Name) : Prop :=
  ∃ R s, A !! R = Some s ∧ (a = NRegion R ∨ AStateOcc s a).

(** [a # A]: [a] occurs nowhere in [A]. *)
Definition AFresh (a : Name) (A : AEnv) : Prop := ¬ AEnvOcc A a.

(** The occurrence lists of a finite state and environment. *)
Definition astate_names (ap : FinAState) : list Name :=
  match ap with FUnstarted => [] | FStarted F => NAtom <$> (map_to_list F).*2 end.
Definition aenv_names (A : FinAEnv) : list Name :=
  mjoin ((λ ra : Region * FinAState, NRegion ra.1 :: astate_names ra.2) <$> map_to_list A).
(** The location map: its keys (a cursor holds no name). *)
Definition menv_names (M : MEnv) : list Name := mjoin (loc_names <$> (map_to_list M).*1).
(** The store: the regions of its addresses. *)
Definition store_names (S : Store) : list Name := mjoin ((λ e : Event, pos_names (addr_pos e.1)) <$> S).

(** [a # F₁, …, Fₖ]: [a] occurs in none of the occurrence lists. *)
Definition Fresh (a : Name) (occs : list Name) : Prop := a ∉ occs.
