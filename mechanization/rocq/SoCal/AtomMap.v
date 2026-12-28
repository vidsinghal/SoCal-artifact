(** * The atom action on syntax, environments and derivations

    def:atom-renaming's operation is [repl L L_f]: [L] becomes [L_f]; every
    other atom, every region, path, position, variable and the declarations
    are unchanged. It is not globally injective: [L] and [L_f] both map to
    [L_f] when distinct. The action is defined here for any atom map [f]
    ([am_*]), textually, binders included:
    - on syntax, at every location occurrence (a location value, a
      [letloc]'s location, a constructor's destination, a call's locations,
      a located type's location, a location expression's arguments);
    - on a type environment, its values; on a location set, its image
      ([set_map]);
    - on an allocation environment (def:aenv-renaming's atom part), each
      family's returned atoms pointwise ([am_fam]): paths and region keys
      unchanged, [φ] unchanged;
    - on a constraint environment, keys and values. Two distinct keys with
      one image collide; then neither is kept ([am_cenv]). This is explicit,
      not a construction order: the image is defined exactly where the key
      has a unique preimage ([lookup_am_cenv], [SoCal.Results.AtomMap]);
    - on judgments, rule data and trees, componentwise. T-App's rule data
      (the declaration's scheme, parameters and body) and the function and
      program judgments are not touched: declarations stay fixed.

    [swp L L_f] exchanges the two atoms. It is a proof device only:
    [SoCal.Results.AtomMap] proves that [am (repl L L_f)] and
    [am (swp L L_f)] agree on every object in which [L_f] does not occur.

    The lexical renaming of D-LetLoc-* ([atom_rename], [rn]) is a different
    operation. It agrees with [am_expr (repl L L_f)] when no binder of the
    term binds [L] ([atom_rename_textual]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Deriv Typing.

(** ** The two atom maps *)

Definition repl (L Lf : Atom) (a : Atom) : Atom := if decide (a = L) then Lf else a.
Definition swp (L Lf : Atom) (a : Atom) : Atom := if decide (a = L) then Lf else if decide (a = Lf) then L else a.

Section am.
  Context (f : Atom → Atom).

  Definition am_loc (l : Loc) : Loc := MkLoc (f (loc_atom l)) (loc_pos l).
  Definition am_lty (t : LTy) : LTy := MkLTy (lty_ty t) (am_loc (lty_loc t)).
  Definition am_le (le : LocExpr) : LocExpr :=
    match le with
    | LStart R τ => LStart R τ
    | LAdvTags l K => LAdvTags (am_loc l) K
    | LAfter t => LAfter (am_lty t)
    | LAdvField l K j t => LAdvField (am_loc l) K j (am_lty t)
    end.
  Definition am_val (v : Val) : Val := match v with VVar x => VVar x | VLoc l => VLoc (am_loc l) end.
  Definition am_binder (b : Var * LTy) : Var * LTy := (b.1, am_lty b.2).

  Fixpoint am_expr (e : Expr) : Expr :=
    match e with
    | EVal v => EVal (am_val v)
    | EApp fn locs args => EApp fn (am_loc <$> locs) (am_val <$> args)
    | EData K l args => EData K (am_loc l) (am_val <$> args)
    | ELet x t e1 e2 => ELet x (am_lty t) (am_expr e1) (am_expr e2)
    | ELetLoc l le e0 => ELetLoc (am_loc l) (am_le le) (am_expr e0)
    | ELetRegion R τ e0 => ELetRegion R τ (am_expr e0)
    | ECase v pats => ECase (am_val v) (List.map am_pat pats)
    end
  with am_pat (p : Pat) : Pat :=
    match p with PClause K bs e0 => PClause K (am_binder <$> bs) (am_expr e0) end.

  Definition am_tenv (Γ : TEnv) : TEnv := am_lty <$> Γ.
  Definition am_locset (X : LocSet) : LocSet := set_map am_loc X.

  (** A key of [C] collides when another key of [C] has its image. *)
  Definition collides (C : CEnv) (k : Loc) : bool :=
    existsb (λ k2, bool_decide (k2 ≠ k ∧ am_loc k2 = am_loc k)) (map_to_list C).*1.

  Definition am_cenv (C : CEnv) : CEnv :=
    list_to_map (omap (λ kv : Loc * LocExpr, if collides C kv.1 then None else Some (am_loc kv.1, am_le kv.2))
      (map_to_list C)).

  Definition am_fam (F : Family) : Family := λ π, f <$> F π.
  Definition am_state (s : AState) : AState := match s with Unstarted => Unstarted | Started F => Started (am_fam F) end.
  Definition am_aenv (A : AEnv) : AEnv := am_state <$> A.

  Definition am_tyctx (G : TyCtx) : TyCtx := MkTyCtx (am_tenv (tc_G G)) (am_locset (tc_S G)) (am_cenv (tc_C G)).
  Definition am_alctx (Ω : AlCtx) : AlCtx := MkAlCtx (am_aenv (ac_A Ω)) (am_locset (ac_N Ω)) (am_locset (ac_U Ω)).

  Definition am_ej (j : EJ) : EJ :=
    MkEJ (ej_theta j) (am_tyctx (ej_ty j)) (am_alctx (ej_in j)) (am_expr (ej_e j)) (am_lty (ej_t j)) (am_alctx (ej_out j)).
  Definition am_pj (j : PJ) : PJ :=
    MkPJ (pj_theta j) (am_lty (pj_scrut j)) (am_tyctx (pj_ty j)) (am_alctx (pj_in j)) (am_pat (pj_pat j))
      (am_lty (pj_t j)) (am_alctx (pj_out j)).
  Definition am_judg (J : Judg) : Judg :=
    match J with JExp j => JExp (am_ej j) | JPat j => JPat (am_pj j) | _ => J end.

  Definition am_rule (r : TRule) : TRule :=
    match r with
    | RLet mid => RLet (am_alctx mid)
    | RLetRegion A2 U2 => RLetRegion (am_aenv A2) (am_locset U2)
    | RCase s => RCase (am_lty s)
    | RTags τs L0 => RTags τs (f L0)
    | RData τs Ls Ls' => RData τs (f <$> Ls) (f <$> Ls')
    | _ => r
    end.

  Definition am_lab (lab : TLabel) : TLabel := MkTLabel (am_rule (lrule lab)) (am_judg (lconcl lab)).
  Definition am_tree (t : rtree TLabel) : rtree TLabel := tmap am_lab t.
End am.
