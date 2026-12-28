(** * Lexical renaming, Freshen, and α-equivalence

    Binding (the audit at CORRESPONDENCE-HISTORY.md#milestone-7). An
    occurrence of a name is bound by the innermost enclosing binder of the
    same sort and name:
    - [let x : τ̂ = e₁ in e₂] binds the term variable [x] in [e₂] (not in
      [τ̂] or [e₁]);
    - [letloc L^ρ = le in e] binds the atom [L] in [e] (not in [ρ] or
      [le]);
    - [letregion R : τ in e] binds the region [R] in [e], at positions and
      at the bare occurrence [start R]; an inner [letregion R] is a new
      binder and shadows it;
    - a clause [K (x : τ@L^ρ)⃗ → e] binds each [x] and each annotation atom
      [L] in [e] (not in the annotations' positions).

    A function's name in a call is not a term-variable occurrence and is
    never renamed. Names are compared by sort ([Name]).

    A renaming context [Ren] is a stack of (old, new) pairs: an occurrence
    of [n] becomes the [new] of the first pair whose [old] is [n].
    Entering a binder pushes a pair, so an inner binder shadows an outer
    one of the same name.
    - [rn Γ e] renames occurrences per [Γ] and keeps binders: under a
      binder, the pairs for its own name are dropped ([shadow]). This is
      lexical renaming: the atom replacement of D-Case, the region
      renaming of D-LetRegion, and the renaming of one binder's bound
      occurrences.
    - [freshen sup e] (def:freshen) gives each binding occurrence, in the
      order [expr_binders e] lists them, the next name of [sup], which
      must have the binder's sort. It renames that binder and exactly the
      occurrences it binds; every other occurrence stays.
    - [alpha Γ e₁ e₂] is α-equivalence relative to a stack of binder
      pairs; [FreeIn n e]: [n] occurs free in [e] (call names aside). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names.

(** ** Sorts and renaming contexts *)

Definition sort_of (n : Name) : nat := match n with NAtom _ => 0 | NRegion _ => 1 | NVar _ => 2 end.

Definition as_atom (n : Name) (d : Atom) : Atom := match n with NAtom L => L | _ => d end.
Definition as_region (n : Name) (d : Region) : Region := match n with NRegion R => R | _ => d end.
Definition as_var (n : Name) (d : Var) : Var := match n with NVar x => x | _ => d end.

Notation Ren := (list (Name * Name)).

Fixpoint ren_lookup (Γ : Ren) (n : Name) : Name :=
  match Γ with [] => n | (a, b) :: Γ' => if decide (a = n) then b else ren_lookup Γ' n end.

Definition ren_atom (Γ : Ren) (L : Atom) : Atom := as_atom (ren_lookup Γ (NAtom L)) L.
Definition ren_region (Γ : Ren) (R : Region) : Region := as_region (ren_lookup Γ (NRegion R)) R.
Definition ren_var (Γ : Ren) (x : Var) : Var := as_var (ren_lookup Γ (NVar x)) x.

Definition ren_pos (Γ : Ren) (ρ : Pos) : Pos := MkPos (ren_region Γ (pos_region ρ)) (pos_path ρ).
Definition ren_loc (Γ : Ren) (l : Loc) : Loc := MkLoc (ren_atom Γ (loc_atom l)) (ren_pos Γ (loc_pos l)).
Definition ren_lty (Γ : Ren) (t : LTy) : LTy := MkLTy (lty_ty t) (ren_loc Γ (lty_loc t)).
Definition ren_le (Γ : Ren) (le : LocExpr) : LocExpr :=
  match le with
  | LStart R τ => LStart (ren_region Γ R) τ
  | LAdvTags l K => LAdvTags (ren_loc Γ l) K
  | LAfter t => LAfter (ren_lty Γ t)
  | LAdvField l K j t => LAdvField (ren_loc Γ l) K j (ren_lty Γ t)
  end.
Definition ren_val (Γ : Ren) (v : Val) : Val :=
  match v with VVar x => VVar (ren_var Γ x) | VLoc l => VLoc (ren_loc Γ l) end.

(** The names a clause's binders bind, as pairs pushed for its body: the
    later binder on top. *)
Fixpoint binder_pairs (bs1 bs2 : list (Var * LTy)) : Ren :=
  match bs1, bs2 with
  | (x1, t1) :: bs1', (x2, t2) :: bs2' =>
      binder_pairs bs1' bs2' ++
        [(NAtom (loc_atom (lty_loc t1)), NAtom (loc_atom (lty_loc t2))); (NVar x1, NVar x2)]
  | _, _ => []
  end.

(** ** Lexical renaming *)

(** [Γ] with the pairs for names [ns] removed: under a binder of one of
    them, the outer renaming no longer applies. *)
Definition shadow (ns : list Name) (Γ : Ren) : Ren := filter (λ ab : Name * Name, ab.1 ∉ ns) Γ.

(** The names a clause's binders bind. *)
Definition binder_names (bs : list (Var * LTy)) : list Name :=
  mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs).

(** A binder keeps its name; the annotation positions of a clause's
    binders are occurrences. *)
Definition rn_binder (Γ : Ren) (b : Var * LTy) : Var * LTy :=
  (b.1, MkLTy (lty_ty b.2) (MkLoc (loc_atom (lty_loc b.2)) (ren_pos Γ (loc_pos (lty_loc b.2))))).

Fixpoint rn (Γ : Ren) (e : Expr) : Expr :=
  match e with
  | EVal v => EVal (ren_val Γ v)
  | EApp f locs args => EApp f (ren_loc Γ <$> locs) (ren_val Γ <$> args)
  | EData K l args => EData K (ren_loc Γ l) (ren_val Γ <$> args)
  | ELet x t e1 e2 => ELet x (ren_lty Γ t) (rn Γ e1) (rn (shadow [NVar x] Γ) e2)
  | ELetLoc l le e0 =>
      ELetLoc (MkLoc (loc_atom l) (ren_pos Γ (loc_pos l))) (ren_le Γ le) (rn (shadow [NAtom (loc_atom l)] Γ) e0)
  | ELetRegion R τ e0 => ELetRegion R τ (rn (shadow [NRegion R] Γ) e0)
  | ECase v pats => ECase (ren_val Γ v) (List.map (rn_pat Γ) pats)
  end
with rn_pat (Γ : Ren) (p : Pat) : Pat :=
  match p with PClause K bs e0 => PClause K (rn_binder Γ <$> bs) (rn (shadow (binder_names bs) Γ) e0) end.

(** ** Freshen (def:freshen) *)

(** The next supply name, if it has the sort of the binder [n]. *)
Definition take (n : Name) (sup : list Name) : option (Name * list Name) :=
  match sup with
  | s :: sup' => if decide (sort_of s = sort_of n) then Some (s, sup') else None
  | [] => None
  end.

(** A clause's binders: per binder, its variable, then its atom. *)
Fixpoint fr_binders (Γ : Ren) (bs : list (Var * LTy)) (sup : list Name)
    : option (list (Var * LTy) * Ren * list Name) :=
  match bs with
  | [] => Some ([], [], sup)
  | (x, t) :: bs' =>
      '(nx, sup1) ← take (NVar x) sup;
      '(na, sup2) ← take (NAtom (loc_atom (lty_loc t))) sup1;
      '(bs'', P, sup3) ← fr_binders Γ bs' sup2;
      Some ((as_var nx x, MkLTy (lty_ty t) (MkLoc (as_atom na (loc_atom (lty_loc t))) (ren_pos Γ (loc_pos (lty_loc t)))))
              :: bs'',
            P ++ [(NAtom (loc_atom (lty_loc t)), na); (NVar x, nx)], sup3)
  end.

Fixpoint fr (Γ : Ren) (e : Expr) (sup : list Name) {struct e} : option (Expr * list Name) :=
  match e with
  | EVal v => Some (EVal (ren_val Γ v), sup)
  | EApp f locs args => Some (EApp f (ren_loc Γ <$> locs) (ren_val Γ <$> args), sup)
  | EData K l args => Some (EData K (ren_loc Γ l) (ren_val Γ <$> args), sup)
  | ELet x t e1 e2 =>
      '(nx, sup1) ← take (NVar x) sup;
      '(e1', sup2) ← fr Γ e1 sup1;
      '(e2', sup3) ← fr ((NVar x, nx) :: Γ) e2 sup2;
      Some (ELet (as_var nx x) (ren_lty Γ t) e1' e2', sup3)
  | ELetLoc l le e0 =>
      '(na, sup1) ← take (NAtom (loc_atom l)) sup;
      '(e0', sup2) ← fr ((NAtom (loc_atom l), na) :: Γ) e0 sup1;
      Some (ELetLoc (MkLoc (as_atom na (loc_atom l)) (ren_pos Γ (loc_pos l))) (ren_le Γ le) e0', sup2)
  | ELetRegion R τ e0 =>
      '(nr, sup1) ← take (NRegion R) sup;
      '(e0', sup2) ← fr ((NRegion R, nr) :: Γ) e0 sup1;
      Some (ELetRegion (as_region nr R) τ e0', sup2)
  | ECase v pats =>
      '(pats', sup') ←
        (fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
           match ps with
           | [] => Some ([], s)
           | p :: ps' => '(p', s1) ← fr_pat Γ p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
           end) pats sup;
      Some (ECase (ren_val Γ v) pats', sup')
  end
with fr_pat (Γ : Ren) (p : Pat) (sup : list Name) {struct p} : option (Pat * list Name) :=
  match p with
  | PClause K bs e0 =>
      '(bs', P, sup1) ← fr_binders Γ bs sup;
      '(e0', sup2) ← fr (P ++ Γ) e0 sup1;
      Some (PClause K bs' e0', sup2)
  end.

(** [Freshen(e)] at the supply [sup]: defined when [sup] has exactly one
    name per binding occurrence, of its sort. *)
Definition freshen (sup : list Name) (e : Expr) : option Expr :=
  match fr [] e sup with Some (e', []) => Some e' | _ => None end.

(** ** α-equivalence *)

(** [n₁] (left) and [n₂] (right) are related by [Γ]: the first pair
    naming either one names both; with none, they are equal. *)
Fixpoint alpha_name (Γ : Ren) (n1 n2 : Name) : Prop :=
  match Γ with
  | [] => n1 = n2
  | (a, b) :: Γ' => if decide (a = n1) then b = n2 else b ≠ n2 ∧ alpha_name Γ' n1 n2
  end.

Definition alpha_pos (Γ : Ren) (ρ1 ρ2 : Pos) : Prop :=
  alpha_name Γ (NRegion (pos_region ρ1)) (NRegion (pos_region ρ2)) ∧ pos_path ρ1 = pos_path ρ2.
Definition alpha_loc (Γ : Ren) (l1 l2 : Loc) : Prop :=
  alpha_name Γ (NAtom (loc_atom l1)) (NAtom (loc_atom l2)) ∧ alpha_pos Γ (loc_pos l1) (loc_pos l2).
Definition alpha_lty (Γ : Ren) (t1 t2 : LTy) : Prop := lty_ty t1 = lty_ty t2 ∧ alpha_loc Γ (lty_loc t1) (lty_loc t2).
Definition alpha_le (Γ : Ren) (le1 le2 : LocExpr) : Prop :=
  match le1, le2 with
  | LStart R1 τ1, LStart R2 τ2 => alpha_name Γ (NRegion R1) (NRegion R2) ∧ τ1 = τ2
  | LAdvTags l1 K1, LAdvTags l2 K2 => alpha_loc Γ l1 l2 ∧ K1 = K2
  | LAfter t1, LAfter t2 => alpha_lty Γ t1 t2
  | LAdvField l1 K1 j1 t1, LAdvField l2 K2 j2 t2 => alpha_loc Γ l1 l2 ∧ K1 = K2 ∧ j1 = j2 ∧ alpha_lty Γ t1 t2
  | _, _ => False
  end.
Definition alpha_val (Γ : Ren) (v1 v2 : Val) : Prop :=
  match v1, v2 with
  | VVar x1, VVar x2 => alpha_name Γ (NVar x1) (NVar x2)
  | VLoc l1, VLoc l2 => alpha_loc Γ l1 l2
  | _, _ => False
  end.

(** A clause's binders: the same types, annotation positions related at
    the outer context. *)
Definition alpha_binder (Γ : Ren) (b1 b2 : Var * LTy) : Prop :=
  lty_ty b1.2 = lty_ty b2.2 ∧ alpha_pos Γ (loc_pos (lty_loc b1.2)) (loc_pos (lty_loc b2.2)).

Fixpoint alpha (Γ : Ren) (e1 e2 : Expr) : Prop :=
  match e1, e2 with
  | EVal v1, EVal v2 => alpha_val Γ v1 v2
  | EApp f1 locs1 args1, EApp f2 locs2 args2 =>
      f1 = f2 ∧ Forall2 (alpha_loc Γ) locs1 locs2 ∧ Forall2 (alpha_val Γ) args1 args2
  | EData K1 l1 args1, EData K2 l2 args2 => K1 = K2 ∧ alpha_loc Γ l1 l2 ∧ Forall2 (alpha_val Γ) args1 args2
  | ELet x1 t1 e1 e1', ELet x2 t2 e2 e2' =>
      alpha_lty Γ t1 t2 ∧ alpha Γ e1 e2 ∧ alpha ((NVar x1, NVar x2) :: Γ) e1' e2'
  | ELetLoc l1 le1 e1, ELetLoc l2 le2 e2 =>
      alpha_pos Γ (loc_pos l1) (loc_pos l2) ∧ alpha_le Γ le1 le2 ∧
      alpha ((NAtom (loc_atom l1), NAtom (loc_atom l2)) :: Γ) e1 e2
  | ELetRegion R1 τ1 e1, ELetRegion R2 τ2 e2 => τ1 = τ2 ∧ alpha ((NRegion R1, NRegion R2) :: Γ) e1 e2
  | ECase v1 pats1, ECase v2 pats2 =>
      alpha_val Γ v1 v2 ∧
      (fix go (ps1 ps2 : list Pat) : Prop :=
         match ps1, ps2 with
         | [], [] => True
         | p1 :: ps1', p2 :: ps2' => alpha_pat Γ p1 p2 ∧ go ps1' ps2'
         | _, _ => False
         end) pats1 pats2
  | _, _ => False
  end
with alpha_pat (Γ : Ren) (p1 p2 : Pat) : Prop :=
  match p1, p2 with
  | PClause K1 bs1 e1, PClause K2 bs2 e2 =>
      K1 = K2 ∧ Forall2 (alpha_binder Γ) bs1 bs2 ∧ alpha (binder_pairs bs1 bs2 ++ Γ) e1 e2
  end.

(** ** Free occurrences *)

(** [n] occurs free in [e]: at an occurrence no enclosing binder of its
    sort and name binds. A call's function name is not an occurrence here
    ([expr_calls]). *)
Fixpoint FreeIn (n : Name) (e : Expr) : Prop :=
  match e with
  | EVal v => n ∈ val_names v
  | EApp _ locs args => n ∈ mjoin (loc_names <$> locs) ∨ n ∈ mjoin (val_names <$> args)
  | EData _ l args => n ∈ loc_names l ∨ n ∈ mjoin (val_names <$> args)
  | ELet x t e1 e2 => n ∈ lty_names t ∨ FreeIn n e1 ∨ (FreeIn n e2 ∧ n ≠ NVar x)
  | ELetLoc l le e0 =>
      n = NRegion (pos_region (loc_pos l)) ∨ n ∈ locexpr_names le ∨ (FreeIn n e0 ∧ n ≠ NAtom (loc_atom l))
  | ELetRegion R _ e0 => FreeIn n e0 ∧ n ≠ NRegion R
  | ECase v pats =>
      n ∈ val_names v ∨
      (fix go (ps : list Pat) : Prop := match ps with [] => False | p :: ps' => FreeInPat n p ∨ go ps' end) pats
  end
with FreeInPat (n : Name) (p : Pat) : Prop :=
  match p with
  | PClause _ bs e0 =>
      (∃ b, b ∈ bs ∧ n = NRegion (pos_region (loc_pos (lty_loc b.2)))) ∨
      (FreeIn n e0 ∧ ∀ b, b ∈ bs → n ≠ NVar b.1 ∧ n ≠ NAtom (loc_atom (lty_loc b.2)))
  end.
