(** * Bound-name avoidance (def:avoids)

    An object avoids an expression [e] when no location atom and no region
    occurring in it is bound in [e] by a [letloc], a [letregion] or a
    [case] clause's annotation. Occurrence is def:fresh-core's
    ([SoCal.Names]); the binders are the atom and region members of
    [expr_binders]: a [letloc]'s atom, a [letregion]'s region, a clause
    annotation's atom. Variable binders ([let], clause variables) are not
    among them, and a variable occurring in the object (a key of [Γ]) is
    not checked: avoidance is about atoms and regions only.

    Avoidance is not freshness: a name may occur free in [e] (in a
    location [e] names but does not bind) and the object still avoids [e]
    ([SoCal.Examples.Avoids]).

    The objects the definition names, each with the names checked:
    - a map entry [k ↦ v], key and value both:
      - of [Γ] ([tenv_entry_avoids]): the variable key holds no atom or
        region; the value's location its atom and region;
      - of [C] ([cenv_entry_avoids]): the key location, and every name of
        the value, the bare region of a [start] included;
      - of [Θ] ([theta_entry_avoids]): the region key (a type holds no
        name);
      - of [M] ([menv_entry_avoids]): the key location (a cursor holds no
        name);
      - of [A] at a region ([aenv_entry_avoids]): the region key and every
        atom its family holds, a family being possibly infinite, so the
        occurrence is propositional ([AStateOcc]);
      - of [A] at a position ([obs_entry_avoids]): the entry
        [q ↦ A(q)] that lem:transport reads, its position's region and
        the observed location's atom and region;
    - a member of a set-valued environment ([Σ], [N], [U]):
      [member_avoids];
    - the source or the target of a location substitution: a root
      [L_i^{R_i}] ([ls_source_avoids_at]) and a target
      [L'^{R'.π'}] ([ls_target_avoids_at]), and every root and target
      ([ls_source_avoids], [ls_target_avoids]);
    - the source or the target of a region substitution [R ↦ R_f]
      ([rs_source_avoids], [rs_target_avoids]).

    A path carries no atom and no region: a position's names are its
    region's ([pos_names]), whatever its path
    ([SoCal.Results.Avoids.pos_names_extend]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Envs Names Subst.

(** ** The binders avoidance reads *)

(** An atom or a region: a name avoidance checks. *)
Definition IsLR (n : Name) : Prop := match n with NVar _ => False | _ => True end.

#[global] Instance IsLR_dec n : Decision (IsLR n).
Proof. destruct n; simpl; apply _. Defined.

(** [n] is bound in [e] by a [letloc], a [letregion] or a clause
    annotation. *)
Definition BoundLR (e : Expr) (n : Name) : Prop := IsLR n ∧ n ∈ expr_binders e.

(** ** Avoidance of an object given by its occurrences *)

(** The object whose occurrences are [occ] avoids [e]. *)
Definition OccAvoid (occ : Name → Prop) (e : Expr) : Prop := ∀ n, occ n → ¬ BoundLR e n.

(** A finite object, by its occurrence list. (Not [SoCal.Results.CASubst]'s
    [Avoids], which is about a variable substitution's values.) *)
Definition NamesAvoid (ns : list Name) (e : Expr) : Prop := OccAvoid (λ n, n ∈ ns) e.

(** ** The objects def:avoids names *)

Definition loc_avoids (l : Loc) (e : Expr) : Prop := NamesAvoid (loc_names l) e.
Definition pos_avoids (ρ : Pos) (e : Expr) : Prop := NamesAvoid (pos_names ρ) e.

(** Map entries: key and value both. *)
Definition tenv_entry_avoids (x : Var) (t : LTy) (e : Expr) : Prop := NamesAvoid (NVar x :: lty_names t) e.
Definition cenv_entry_avoids (k : Loc) (le : LocExpr) (e : Expr) : Prop := NamesAvoid (loc_names k ++ locexpr_names le) e.
Definition theta_entry_avoids (R : Region) (τ : Ty) (e : Expr) : Prop := NamesAvoid [NRegion R] e.
Definition menv_entry_avoids (l : Loc) (c : cursor) (e : Expr) : Prop := NamesAvoid (loc_names l) e.
Definition aenv_entry_avoids (R : Region) (st : AState) (e : Expr) : Prop :=
  OccAvoid (λ n, n = NRegion R ∨ AStateOcc st n) e.

(** An allocation entry at a position: [q ↦ o], the position's region and,
    when [o] is a location, its names. *)
Definition obs_value_names (o : Obs) : list Name := match o with OPhi => [] | OLoc l => loc_names l end.
Definition obs_entry_avoids (q : Pos) (o : Obs) (e : Expr) : Prop := NamesAvoid (pos_names q ++ obs_value_names o) e.

(** A member of [Σ], [N] or [U]. *)
Definition member_avoids (l : Loc) (e : Expr) : Prop := loc_avoids l e.

(** A location substitution's source (a root at the empty path) and
    target, one index and all. *)
Definition ls_source_avoids_at (q : Atom * Region) (e : Expr) : Prop := loc_avoids (loc_root q.1 q.2) e.
Definition ls_target_avoids_at (t : Loc) (e : Expr) : Prop := loc_avoids t e.
Definition ls_source_avoids (σ : LocSubst) (e : Expr) : Prop := ∀ q, q ∈ ls_roots σ → ls_source_avoids_at q e.
Definition ls_target_avoids (σ : LocSubst) (e : Expr) : Prop := ∀ t, t ∈ ls_targets σ → ls_target_avoids_at t e.

(** A single region (a key of [A] lem:transport checks). *)
Definition region_avoids (R : Region) (e : Expr) : Prop := NamesAvoid [NRegion R] e.

(** A region substitution [R ↦ R_f]: its source and its target region. *)
Definition rs_source_avoids (R : Region) (e : Expr) : Prop := region_avoids R e.
Definition rs_target_avoids (Rf : Region) (e : Expr) : Prop := region_avoids Rf e.
