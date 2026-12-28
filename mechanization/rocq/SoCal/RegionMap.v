(** * The region action on positions, syntax, environments and derivations

    def:region-renaming's operation is [rrepl R R_f]: [R] becomes [R_f],
    every other region, every path, atom and variable, and the
    declarations are unchanged. It is not globally injective: [R] and
    [R_f] both map to [R_f] when distinct. The action is defined here for
    any region map [h] ([rg_*]), textually, binders included:
    - on a position [R'.π], [h(R').π]; on locations, located types and
      values through their positions;
    - on syntax, at every position and at the two places a bare region
      stands: a [letregion]'s binder and a [start R] location expression.
      The source's wording names positions only; [start R] must be renamed
      too for the renamed T-LetLoc-Start to type ([rg_le]);
    - on a type environment, its values; on a location set, its image;
    - on a constraint environment, keys and values, and on an allocation
      environment, its region keys, by the key image [kimg]: two keys with
      one image collide and neither is kept. A family is not touched:
      paths and atoms are unchanged (def:aenv-renaming);
    - on judgments, every component except [Θ], which the tree action
      supplies; on rule data, T-Let's intermediate context, T-LetRegion's
      [A'']/[U'] and T-Case's scrutinee type. T-App's data (the
      declaration) and the function and program judgments are not touched.

    [Θ] is not renamed by key replacement. def:region-renaming keeps
    [Θ]'s entry at [R] and gives [R_f] the same entry when there is one
    ([theta_ext]). The tree action [rg_tree h Θ'] is read top-down from
    the root's target [Θ']: every node gets its parent's target, except
    T-LetRegion's body, which gets its parent's target extended at the
    renamed binder ([child_theta]). Copying [Θ]'s entry at [R] into each
    original node's own [Θ] instead would give a body under a [letregion]
    binding [R] the parent's entry at [R], not the binder's: the two
    differ there.

    [rswp R R_f] exchanges the two regions: a proof device only, related
    to [rrepl] by the agreement theorem of [SoCal.Results.SubstReg]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Deriv Typing KeyImage.

Definition rrepl (R Rf : Region) (R' : Region) : Region := if decide (R' = R) then Rf else R'.
Definition rswp (R Rf : Region) (R' : Region) : Region :=
  if decide (R' = R) then Rf else if decide (R' = Rf) then R else R'.

(** The root's region typing environment after the renaming: [Θ] with
    [R_f] given [R]'s entry where [R ∈ dom Θ]; [Θ]'s entry at [R] kept. *)
Definition theta_ext (R Rf : Region) (Θ : Theta) : Theta :=
  match Θ !! R with Some τ => <[Rf := τ]> Θ | None => Θ end.

Section rg.
  Context (h : Region → Region).

  Definition rg_pos (ρ : Pos) : Pos := MkPos (h (pos_region ρ)) (pos_path ρ).
  Definition rg_loc (l : Loc) : Loc := MkLoc (loc_atom l) (rg_pos (loc_pos l)).
  Definition rg_lty (t : LTy) : LTy := MkLTy (lty_ty t) (rg_loc (lty_loc t)).
  Definition rg_le (le : LocExpr) : LocExpr :=
    match le with
    | LStart R τ => LStart (h R) τ
    | LAdvTags l K => LAdvTags (rg_loc l) K
    | LAfter t => LAfter (rg_lty t)
    | LAdvField l K j t => LAdvField (rg_loc l) K j (rg_lty t)
    end.
  Definition rg_val (v : Val) : Val := match v with VVar x => VVar x | VLoc l => VLoc (rg_loc l) end.
  Definition rg_binder (b : Var * LTy) : Var * LTy := (b.1, rg_lty b.2).

  Fixpoint rg_expr (e : Expr) : Expr :=
    match e with
    | EVal v => EVal (rg_val v)
    | EApp fn locs args => EApp fn (rg_loc <$> locs) (rg_val <$> args)
    | EData K l args => EData K (rg_loc l) (rg_val <$> args)
    | ELet x t e1 e2 => ELet x (rg_lty t) (rg_expr e1) (rg_expr e2)
    | ELetLoc l le e0 => ELetLoc (rg_loc l) (rg_le le) (rg_expr e0)
    | ELetRegion R τ e0 => ELetRegion (h R) τ (rg_expr e0)
    | ECase v pats => ECase (rg_val v) (List.map rg_pat pats)
    end
  with rg_pat (p : Pat) : Pat :=
    match p with PClause K bs e0 => PClause K (rg_binder <$> bs) (rg_expr e0) end.

  Definition rg_tenv (Γ : TEnv) : TEnv := rg_lty <$> Γ.
  Definition rg_locset (X : LocSet) : LocSet := set_map rg_loc X.
  Definition rg_cenv (C : CEnv) : CEnv := kimg rg_loc rg_le C.
  Definition rg_aenv (A : AEnv) : AEnv := kimg h id A.

  Definition rg_tyctx (G : TyCtx) : TyCtx := MkTyCtx (rg_tenv (tc_G G)) (rg_locset (tc_S G)) (rg_cenv (tc_C G)).
  Definition rg_alctx (Ω : AlCtx) : AlCtx := MkAlCtx (rg_aenv (ac_A Ω)) (rg_locset (ac_N Ω)) (rg_locset (ac_U Ω)).

  (** A judgment at a supplied region typing environment [Θ']. *)
  Definition rg_ej (Θ' : Theta) (j : EJ) : EJ :=
    MkEJ Θ' (rg_tyctx (ej_ty j)) (rg_alctx (ej_in j)) (rg_expr (ej_e j)) (rg_lty (ej_t j)) (rg_alctx (ej_out j)).
  Definition rg_pj (Θ' : Theta) (j : PJ) : PJ :=
    MkPJ Θ' (rg_lty (pj_scrut j)) (rg_tyctx (pj_ty j)) (rg_alctx (pj_in j)) (rg_pat (pj_pat j))
      (rg_lty (pj_t j)) (rg_alctx (pj_out j)).
  Definition rg_judg (Θ' : Theta) (J : Judg) : Judg :=
    match J with JExp j => JExp (rg_ej Θ' j) | JPat j => JPat (rg_pj Θ' j) | _ => J end.

  Definition rg_rule (r : TRule) : TRule :=
    match r with
    | RLet mid => RLet (rg_alctx mid)
    | RLetRegion A2 U2 => RLetRegion (rg_aenv A2) (rg_locset U2)
    | RCase s => RCase (rg_lty s)
    | _ => r
    end.

  Definition rg_lab (Θ' : Theta) (lab : TLabel) : TLabel := MkTLabel (rg_rule (lrule lab)) (rg_judg Θ' (lconcl lab)).

  (** The target [Θ] a node's children are read at, from the node's own. *)
  Definition child_theta (Θ' : Theta) (lab : TLabel) : Theta :=
    match lrule lab, lconcl lab with
    | RLetRegion _ _, JExp j => match ej_e j with ELetRegion R0 τa _ => <[h R0 := τa]> Θ' | _ => Θ' end
    | _, _ => Θ'
    end.

  Fixpoint rg_tree (Θ' : Theta) (t : rtree TLabel) : rtree TLabel :=
    match t with RNode lab ks => RNode (rg_lab Θ' lab) (List.map (rg_tree (child_theta Θ' lab)) ks) end.
End rg.

(** The renamed derivation of lem:subst-reg: [R ↦ R_f] throughout, the
    root read at [theta_ext R R_f Θ]. *)
Definition subst_reg_tree (R Rf : Region) (t : rtree TLabel) : rtree TLabel :=
  rg_tree (rrepl R Rf) (theta_ext R Rf (judg_theta (tconcl t))) t.
