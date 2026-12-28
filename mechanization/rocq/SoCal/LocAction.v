(** * The single-root location substitution on environments and derivations

    lem:subst-loc's [σ]: the one root location [L^R] and the one target
    [L'^{R'.π'}] (def:locsubst). On terms, located types, values and
    locations it is the existing [ls_*] at the singleton substitution
    [sl_sigma] ([SoCal.Subst]); [SoCal.Results.LocAction] proves that it
    is the action written out below ([sl_loc]):
    - a location at [R] moves to [R'], its path [π] beneath the prefix
      [π'], and its atom by the atom map [a_R] ([sl_atom]: [L ↦ L'],
      every other atom fixed);
    - a location at any other region is fixed.

    On environments (the source's reading):
    - [Γσ] rewrites every binding's located type ([sl_tenv]);
    - [Σσ], [Nσ], [Uσ] are set images ([sl_locset]), defined whether or
      not [σ] is injective;
    - [Cσ] rewrites keys and values ([sl_cenv]). It is the key image
      [kimg] of [SoCal.KeyImage]: two keys with one image collide and
      neither is kept. Nothing here assumes the image collision-free; the
      laws that need exact lookups prove the absence of collisions from
      their hypotheses;
    - [Aσ] ([sl_aenv]): [R] loses its key; [R'] holds a family,
      started whatever [R] and [R'] held ([sl_tgt]). At a path [π'.π'']
      it observes [a_R] of what [R]'s family holds at [π''], and nothing
      where that family holds nothing, or where [R] holds no family. At a
      path not beneath [π'] it holds what [A]'s own family at [R'] holds,
      and nothing if there is none. Every other region keeps its entry.
      Families are functions; nothing is assumed of their support, and the
      family at [R'] is undefined outside the embedded paths.

    The region typing environment is not rewritten: [σ] moves no region
    of [Θ] ([sl_judg] keeps each judgment's own [Θ]).

    Rule data is rewritten as its judgments are: T-Let's intermediate
    state, T-LetRegion's outputs, T-Case's scrutinee type, and the atoms
    T-DataConstructor and T-LetLoc-Advance-Tags record at their own
    position, by the atom map of that position's region. T-App's datum
    (the declaration) is not rewritten. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Deriv Typing Subst KeyImage.

(** [q] beneath the prefix [p]: the remainder. *)
Fixpoint strip_prefix (p q : Path) : option Path :=
  match p, q with
  | [], _ => Some q
  | κ :: p', κ' :: q' => if decide (κ = κ') then strip_prefix p' q' else None
  | _ :: _, [] => None
  end.

(** The regions a [start] form of a term names: lem:subst-loc's "no
    [start] binding a location at [R]" is [R ∉ start_regions e]. *)
Fixpoint start_regions (e : Expr) : list Region :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ _ e1 e2 => start_regions e1 ++ start_regions e2
  | ELetLoc _ le e0 => match le with LStart R0 _ => [R0] | _ => [] end ++ start_regions e0
  | ELetRegion _ _ e0 => start_regions e0
  | ECase _ pats => mjoin (List.map start_regions_pat pats)
  end
with start_regions_pat (p : Pat) : list Region :=
  match p with PClause _ _ e0 => start_regions e0 end.

Section one.
  Context (L : Atom) (R : Region) (L' : Atom) (R' : Region) (π' : Path).

  (** The substitution of the existing implementation. *)
  Definition sl_sigma : LocSubst := MkLS [(L, R)] [MkLoc L' (MkPos R' π')].

  (** [a_R]: an atom read at a region. *)
  Definition sl_atom (R0 : Region) (a : Atom) : Atom := if decide (R0 = R ∧ a = L) then L' else a.

  Definition sl_pos (ρ : Pos) : Pos := if decide (pos_region ρ = R) then MkPos R' (π' ++ pos_path ρ) else ρ.

  Definition sl_loc (l : Loc) : Loc := MkLoc (sl_atom (pos_region (loc_pos l)) (loc_atom l)) (sl_pos (loc_pos l)).

  Notation lsl := (ls_loc sl_sigma).

  Definition sl_tenv (Γ : TEnv) : TEnv := ls_lty sl_sigma <$> Γ.
  Definition sl_locset (X : LocSet) : LocSet := set_map lsl X.
  Definition sl_cenv (C : CEnv) : CEnv := kimg lsl (ls_le sl_sigma) C.

  (** The family [R'] holds. *)
  Definition sl_tgt (A : AEnv) : Family :=
    λ q, match strip_prefix π' q with
         | Some q0 => match A !! R with Some (Started f) => sl_atom R <$> f q0 | _ => None end
         | None => match A !! R' with Some (Started g) => g q | _ => None end
         end.

  Definition sl_aenv (A : AEnv) : AEnv := <[R' := Started (sl_tgt A)]> (delete R A).

  Definition sl_tyctx (G : TyCtx) : TyCtx := MkTyCtx (sl_tenv (tc_G G)) (sl_locset (tc_S G)) (sl_cenv (tc_C G)).
  Definition sl_alctx (Ω : AlCtx) : AlCtx := MkAlCtx (sl_aenv (ac_A Ω)) (sl_locset (ac_N Ω)) (sl_locset (ac_U Ω)).

  Definition sl_ej (j : EJ) : EJ :=
    MkEJ (ej_theta j) (sl_tyctx (ej_ty j)) (sl_alctx (ej_in j)) (ls_expr sl_sigma (ej_e j)) (ls_lty sl_sigma (ej_t j))
      (sl_alctx (ej_out j)).
  Definition sl_pj (j : PJ) : PJ :=
    MkPJ (pj_theta j) (ls_lty sl_sigma (pj_scrut j)) (sl_tyctx (pj_ty j)) (sl_alctx (pj_in j))
      (ls_pat sl_sigma (pj_pat j)) (ls_lty sl_sigma (pj_t j)) (sl_alctx (pj_out j)).
  Definition sl_judg (J : Judg) : Judg :=
    match J with JExp j => JExp (sl_ej j) | JPat j => JPat (sl_pj j) | _ => J end.

  (** The region of the position a node's own rule data is read at: the
      destination of T-DataConstructor, the bound location of a letloc. *)
  Definition data_region (J : Judg) : option Region :=
    match J with
    | JExp j => match ej_e j with
                | EData _ l _ | ELetLoc l _ _ => Some (pos_region (loc_pos l))
                | _ => None
                end
    | _ => None
    end.

  Definition sl_atom_o (r : option Region) (a : Atom) : Atom := match r with Some R0 => sl_atom R0 a | None => a end.

  Definition sl_rule (r : option Region) (ru : TRule) : TRule :=
    match ru with
    | RLet mid => RLet (sl_alctx mid)
    | RLetRegion A2 U2 => RLetRegion (sl_aenv A2) (sl_locset U2)
    | RCase s => RCase (ls_lty sl_sigma s)
    | RData τs Ls Ls' => RData τs (sl_atom_o r <$> Ls) (sl_atom_o r <$> Ls')
    | RTags τs L0 => RTags τs (sl_atom_o r L0)
    | _ => ru
    end.

  Definition sl_lab (lab : TLabel) : TLabel :=
    MkTLabel (sl_rule (data_region (lconcl lab)) (lrule lab)) (sl_judg (lconcl lab)).

  (** The substituted derivation: every node at its own [Θ]. *)
  Definition sl_tree (t : rtree TLabel) : rtree TLabel := tmap sl_lab t.
End one.

(** The result-region component of D-App's call substitution
    ([dapp_sigma ts locs]): the scheme's result location, the quantifier
    at position [n] = the number of arguments, mapped to the call's output
    location [locs !! n]. *)
Definition sigma_out (ts : Scheme) (locs : list Loc) : option LocSubst :=
  match sch_quant ts !! length (sch_args ts), locs !! length (sch_args ts) with
  | Some q, Some t => Some (MkLS [q] [t])
  | _, _ => None
  end.
