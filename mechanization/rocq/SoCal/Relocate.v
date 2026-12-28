(** * Typing transport under a relocation: the contract

    A relocation ([IsRelocation], [SoCal.CallSplit]) acts on a judgment's
    variable environment, complete-location set, subject and result type
    ([rl_judg]); the constraint and allocation environments, the pending
    and consumable sets, and the outputs are kept. At a T-Case node its
    rule datum, the scrutinee's located type, is relocated with the
    judgments ([rl_rule]); no other rule datum names a relocated location.
    The derivation is carried node by node ([rl_tree]).

    The proof ([SoCal.Results.Relocate]) needs more than the relocation
    conditions. Its contract, against two atom sets [LetA] (atoms the
    subject's [letloc]s bind) and [PatA] (atoms its clause annotations
    bind):
    - [RelTy Θ]: positional types are kept at [Θ], each node's own;
    - [RelIn]: what the inputs must satisfy. Every location of [N] and
      [U] is [Fixed] (neither its atom moved nor its region moved, so the
      action fixes it and every premise reading it reads the same
      location) and on no clause-bound atom. [A]'s keys are unmoved
      regions and its families hold no moved atom, so every observation is
      unaffected. A [Σ] member on a [letloc]-bound atom stands at an
      unmoved region. [C] is kept and asked nothing: the rules read it only
      at locations built from fixed members of [N] and [U];
    - [RelOut]: what the outputs and the result then satisfy: [N'], [U']
      fixed as above, [A'] as [A]; the result on a [letloc]-bound atom at
      an unmoved region; the result on a clause-bound atom a member of [Σ];
    - [RelBound R]: a region the subject binds is not moved and is the
      region of no moved position's image;
    - [RelSubj]: the subject's binders are among [LetA], [PatA], and its
      region binders satisfy [RelBound].

    Pointwise fixedness of the locations a rule reads is not the whole
    contract: the result disequality at the [letloc] rules and at
    T-Pattern, and the freshness of binders, are carried by the separate
    atom conditions ([LetA], [PatA] neither moved nor targets) and by
    [RelOut]'s two result facts. No injectivity is asked. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Deriv Typing CallSplit.

(** ** The relocated judgment and tree *)

Section rl.
  Context (f : Loc → Loc).

  Definition rl_tyctx (G : TyCtx) : TyCtx := MkTyCtx (lm_tenv f (tc_G G)) (lm_locset f (tc_S G)) (tc_C G).

  Definition rl_ej (j : EJ) : EJ :=
    MkEJ (ej_theta j) (rl_tyctx (ej_ty j)) (ej_in j) (lm_expr f (ej_e j)) (lm_lty f (ej_t j)) (ej_out j).
  Definition rl_pj (j : PJ) : PJ :=
    MkPJ (pj_theta j) (lm_lty f (pj_scrut j)) (rl_tyctx (pj_ty j)) (pj_in j) (lm_pat f (pj_pat j))
      (lm_lty f (pj_t j)) (pj_out j).
  Definition rl_judg (J : Judg) : Judg :=
    match J with JExp j => JExp (rl_ej j) | JPat j => JPat (rl_pj j) | _ => J end.

  Definition rl_rule (ru : TRule) : TRule := match ru with RCase s => RCase (lm_lty f s) | _ => ru end.

  Definition rl_lab (lab : TLabel) : TLabel := MkTLabel (rl_rule (lrule lab)) (rl_judg (lconcl lab)).

  Definition rl_tree (t : rtree TLabel) : rtree TLabel := tmap rl_lab t.
End rl.

(** ** The subject's [letloc]-bound and clause-bound atoms *)

Fixpoint ll_atoms (e : Expr) : list Atom :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ _ e1 e2 => ll_atoms e1 ++ ll_atoms e2
  | ELetLoc l _ e0 => loc_atom l :: ll_atoms e0
  | ELetRegion _ _ e0 => ll_atoms e0
  | ECase _ pats => mjoin (List.map ll_atoms_pat pats)
  end
with ll_atoms_pat (p : Pat) : list Atom := match p with PClause _ _ e0 => ll_atoms e0 end.

Fixpoint pb_atoms (e : Expr) : list Atom :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ _ e1 e2 => pb_atoms e1 ++ pb_atoms e2
  | ELetLoc _ _ e0 => pb_atoms e0
  | ELetRegion _ _ e0 => pb_atoms e0
  | ECase _ pats => mjoin (List.map pb_atoms_pat pats)
  end
with pb_atoms_pat (p : Pat) : list Atom :=
  match p with PClause _ bs e0 => ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs) ++ pb_atoms e0 end.

Fixpoint region_binders (e : Expr) : list Region :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ _ e1 e2 => region_binders e1 ++ region_binders e2
  | ELetLoc _ _ e0 => region_binders e0
  | ELetRegion R _ e0 => R :: region_binders e0
  | ECase _ pats => mjoin (List.map region_binders_pat pats)
  end
with region_binders_pat (p : Pat) : list Region := match p with PClause _ _ e0 => region_binders e0 end.

(** ** The contract *)

Section contract.
  Context (DD : Decls) (g : Pos → Pos) (MA : Atom → Prop) (MR : Region → Prop).

  (** Positional types are kept at [Θ]. *)
  Definition RelTy (Θ : Theta) : Prop :=
    ∀ ρ τR τ, Θ !! pos_region ρ = Some τR → TypeAt DD τR (pos_path ρ) τ →
      ∃ τR', Θ !! pos_region (g ρ) = Some τR' ∧ TypeAt DD τR' (pos_path (g ρ)) τ.

  (** Neither the atom nor the region moved. *)
  Definition Fixed (l : Loc) : Prop := ¬ MA (loc_atom l) ∧ ¬ MR (pos_region (loc_pos l)).

  (** [A]'s keys unmoved, its families holding no moved atom. *)
  Definition AUnmoved (A : AEnv) : Prop :=
    ∀ R st, A !! R = Some st → ¬ MR R ∧ ∀ h π a, st = Started h → h π = Some a → ¬ MA a.

  Context (LetA PatA : Atom → Prop).

  Record RelIn (G : TyCtx) (Ω : AlCtx) : Prop := {
    ri_N : ∀ l, l ∈ ac_N Ω → Fixed l ∧ ¬ PatA (loc_atom l);
    ri_U : ∀ l, l ∈ ac_U Ω → Fixed l ∧ ¬ PatA (loc_atom l);
    ri_A : AUnmoved (ac_A Ω);
    ri_SgLet : ∀ l, l ∈ tc_S G → LetA (loc_atom l) → ¬ MR (pos_region (loc_pos l))
  }.

  Record RelOut (S : LocSet) (Ω' : AlCtx) (t : LTy) : Prop := {
    ro_N : ∀ l, l ∈ ac_N Ω' → Fixed l ∧ ¬ PatA (loc_atom l);
    ro_U : ∀ l, l ∈ ac_U Ω' → Fixed l ∧ ¬ PatA (loc_atom l);
    ro_A : AUnmoved (ac_A Ω');
    ro_tLet : LetA (loc_atom (lty_loc t)) → ¬ MR (pos_region (loc_pos (lty_loc t)));
    ro_tPat : PatA (loc_atom (lty_loc t)) → lty_loc t ∈ S
  }.

  (** A bound region: not moved, and no moved position's image. *)
  Definition RelBound (R : Region) : Prop := ¬ MR R ∧ ∀ ρ, MR (pos_region ρ) → pos_region (g ρ) ≠ R.

  Definition RelSubj (e : Expr) : Prop :=
    (∀ a, a ∈ ll_atoms e → LetA a) ∧ (∀ a, a ∈ pb_atoms e → PatA a) ∧ (∀ R, R ∈ region_binders e → RelBound R).
  Definition RelSubjPat (p : Pat) : Prop :=
    (∀ a, a ∈ ll_atoms_pat p → LetA a) ∧ (∀ a, a ∈ pb_atoms_pat p → PatA a) ∧
    (∀ R, R ∈ region_binders_pat p → RelBound R).

  (** The invariant at a node, and what it returns. *)
  Definition JRelInv (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ Θ G Ω e _ _) => RelTy Θ ∧ RelIn G Ω ∧ RelSubj e
    | JPat (MkPJ Θ _ G Ω p _ _) => RelTy Θ ∧ RelIn G Ω ∧ RelSubjPat p
    | _ => False
    end.

  Definition JRelOut (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ _ G _ _ t Ω') | JPat (MkPJ _ _ G _ _ t Ω') => RelOut (tc_S G) Ω' t
    | _ => True
    end.
End contract.
