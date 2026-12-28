(** * lem:sigma-split: the two components of a call's location substitution

    At a call of a declaration whose scheme quantifies the roots
    [L⃗_ι^{R_ι}, L^R], the call location substitution [σ] is
    [dapp_sigma ts locs] ([SoCal.Prepare]). It factors as
    [σ = σ_par ∘ σ_out], [σ_out] applied first:
    - [σ_out] is the location substitution with the single root [L^R] and
      the single target [L'^{R'.π}], the call's output location
      ([sl_sigma L R L' R' π], [SoCal.LocAction]; [sigma_out] there reads
      it off the scheme and the location vector);
    - [σ_par] ([par_loc], [par_pos]) is a relocation, not a location
      substitution: at the output region [R'] it rewrites a location's
      atom by [σ]'s atom map [a_R] at [R] and keeps its position, since
      [σ_out] has already moved [R]'s locations there; at a domain region
      of [σ] other than [R] it acts as [σ]; elsewhere it is the identity.

    The first branch of [par_loc] reads the output region; the second a
    domain region. The two do not overlap where [R'] is not a domain
    region of [σ], which the source derives from declaration scope (the
    output region occurs in the caller's term, a scheme region does not).

    A relocation acts on terms, located types, variable environments and
    location sets location by location ([lm_*], [lm_tenv], [lm_locset]);
    it has no action on location-constraint or allocation environments,
    and none is defined here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Envs Subst LocAction.

(** ** Relocations (def:locsubst) *)

(** [f] moves a location's position by [g] alone; [g] carries a residual
    path and fixes every position of an unmoved region; [f] fixes a
    location whose atom and region are both unmoved, keeps every unmoved
    atom, and sends every moved atom to a target atom. *)
Record IsRelocation (f : Loc → Loc) (g : Pos → Pos) (MA TA : Atom → Prop) (MR : Region → Prop) : Prop := {
  rel_pos : ∀ l, loc_pos (f l) = g (loc_pos l);
  rel_ext : ∀ ρ π, g (pos_extend ρ π) = pos_extend (g ρ) π;
  rel_fix : ∀ l, ¬ MA (loc_atom l) → ¬ MR (pos_region (loc_pos l)) → f l = l;
  rel_fixpos : ∀ ρ, ¬ MR (pos_region ρ) → g ρ = ρ;
  rel_atom : ∀ l, ¬ MA (loc_atom l) → loc_atom (f l) = loc_atom l;
  rel_tgt : ∀ l, MA (loc_atom l) → TA (loc_atom (f l))
}.

(** ** The parameter-only component *)

Section par.
  Context (σ : LocSubst) (R R' : Region).

  (** [σ]'s position map at a domain region other than [R]; the identity
      elsewhere ([R'] included, [R'] being no domain region). *)
  Definition par_pos (ρ : Pos) : Pos :=
    match ls_pos σ (pos_region ρ) with
    | Some ρ' => if decide (pos_region ρ = R) then ρ else pos_extend ρ' (pos_path ρ)
    | None => ρ
    end.

  Definition par_loc (l : Loc) : Loc :=
    if decide (pos_region (loc_pos l) = R') then MkLoc (ls_atom σ R (loc_atom l)) (loc_pos l)
    else match ls_pos σ (pos_region (loc_pos l)) with
         | Some _ => if decide (pos_region (loc_pos l) = R) then l else ls_loc σ l
         | None => l
         end.

  (** The moved atoms, the target atoms and the moved regions. *)
  Definition par_MA (a : Atom) : Prop := a ∈ (ls_roots σ).*1.
  Definition par_TA (a : Atom) : Prop := a ∈ (ls_roots σ).*1 ∨ ∃ t, t ∈ ls_targets σ ∧ loc_atom t = a.
  Definition par_MR (r : Region) : Prop := is_Some (ls_pos σ r) ∧ r ≠ R.
End par.

(** ** A location map on terms, located types and environments *)

Section lm.
  Context (f : Loc → Loc).

  Definition lm_lty (t : LTy) : LTy := MkLTy (lty_ty t) (f (lty_loc t)).
  Definition lm_le (le : LocExpr) : LocExpr :=
    match le with
    | LStart R τ => LStart R τ
    | LAdvTags l K => LAdvTags (f l) K
    | LAfter t => LAfter (lm_lty t)
    | LAdvField l K j t => LAdvField (f l) K j (lm_lty t)
    end.
  Definition lm_val (v : Val) : Val := match v with VVar x => VVar x | VLoc l => VLoc (f l) end.

  Fixpoint lm_expr (e : Expr) : Expr :=
    match e with
    | EVal v => EVal (lm_val v)
    | EApp g locs args => EApp g (f <$> locs) (lm_val <$> args)
    | EData K l args => EData K (f l) (lm_val <$> args)
    | ELet x t e1 e2 => ELet x (lm_lty t) (lm_expr e1) (lm_expr e2)
    | ELetLoc l le e0 => ELetLoc (f l) (lm_le le) (lm_expr e0)
    | ELetRegion R τ e0 => ELetRegion R τ (lm_expr e0)
    | ECase v pats => ECase (lm_val v) (List.map lm_pat pats)
    end
  with lm_pat (p : Pat) : Pat :=
    match p with PClause K bs e0 => PClause K ((λ b : Var * LTy, (b.1, lm_lty b.2)) <$> bs) (lm_expr e0) end.

  Definition lm_tenv (Γ : TEnv) : TEnv := lm_lty <$> Γ.
  Definition lm_locset (X : LocSet) : LocSet := set_map f X.
End lm.

(** ** The locations a term names *)

Definition lty_locs (t : LTy) : list Loc := [lty_loc t].
Definition le_locs (le : LocExpr) : list Loc :=
  match le with
  | LStart _ _ => []
  | LAdvTags l _ => [l]
  | LAfter t => [lty_loc t]
  | LAdvField l _ _ t => [l; lty_loc t]
  end.
Definition val_locs (v : Val) : list Loc := match v with VVar _ => [] | VLoc l => [l] end.

Fixpoint expr_locs (e : Expr) : list Loc :=
  match e with
  | EVal v => val_locs v
  | EApp _ locs args => locs ++ mjoin (val_locs <$> args)
  | EData _ l args => l :: mjoin (val_locs <$> args)
  | ELet _ t e1 e2 => lty_loc t :: expr_locs e1 ++ expr_locs e2
  | ELetLoc l le e0 => l :: le_locs le ++ expr_locs e0
  | ELetRegion _ _ e0 => expr_locs e0
  | ECase v pats => val_locs v ++ mjoin (List.map pat_locs pats)
  end
with pat_locs (p : Pat) : list Loc :=
  match p with PClause _ bs e0 => ((λ b : Var * LTy, lty_loc b.2) <$> bs) ++ expr_locs e0 end.

(** The locations a variable environment's located types and a location
    set name. *)
Definition tenv_locs (Γ : TEnv) (l : Loc) : Prop := ∃ x t, Γ !! x = Some t ∧ lty_loc t = l.

(** ** The support of the call

    A location is named at the call when its atom is a scheme atom or a
    Freshen pick, and its region a scheme region or a Freshen pick
    (the call census, [SoCal.Results.CallCensus]). *)
Definition CallNamed (ts : Scheme) (sup : list Name) (l : Loc) : Prop :=
  (loc_atom l ∈ (sch_quant ts).*1 ∨ NAtom (loc_atom l) ∈ sup) ∧
  (pos_region (loc_pos l) ∈ (sch_quant ts).*2 ∨ NRegion (pos_region (loc_pos l)) ∈ sup).
