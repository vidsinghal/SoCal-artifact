(** * Transition freshness and the substitution steps of D-App, D-Case,
      D-Let-Val

    - [FreshForTransition] (def:fresh-dynamic): a name is fresh for the
      transition from [⟨Θ; S; M; E[r]⟩] at declarations [FD] when it occurs
      in none of [S], [M], the whole context-filled expression [E[r]], [FD],
      and, for a region, is outside [dom Θ]. [FreshPicks]: several picks,
      pairwise distinct, each fresh, so that each later pick avoids the
      earlier ones.
    - [ScopeDisc e]: every atom and region a binder of [e] binds occurs,
      apart from its binding occurrence, only inside that binder's own
      body (def:singlybound's main-expression scope, read node by node).
      Term-variable binders are not constrained. It is a sufficient
      condition for the simple substitution to agree with the
      capture-avoiding one at D-Let-Val and D-Case; no operation requires
      it.
    - D-App ([dapp_stage1], [dapp_stage2], [dapp_stage3], [dapp_prepare]):
      look the function up, freshen its body with a supply, apply
      [σ = [L⃗^{R⃗}, L^R ↦ locs]], then substitute the arguments for the
      parameters simultaneously.
    - D-Case ([case_inst]): in the selected branch, replace the clause's
      annotation atoms by the fresh atoms (lexically), then substitute the
      runtime location values for the clause's variables simultaneously,
      capture-avoiding ([csub]).
    - D-Let-Val ([letval_inst]): substitute the value for the variable,
      capture-avoiding ([csub]).
    - D-App's last stage uses the simple [vsub]: there no binder can
      capture, by the freshness of the supply ([dapp_stage3_casubst]).

    Each [_fast] variant uses [vsub]; it agrees with the capture-avoiding
    one up to α-equivalence under the stated avoidance conditions. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Envs Rename Subst CASubst.

(** ** Freshness for a transition (def:fresh-dynamic) *)

Definition transition_names (S : Store) (M : MEnv) (e : Expr) (FD : list FunDecl) : list Name :=
  store_names S ++ menv_names M ++ expr_names e ++ fundecls_names FD.

Definition FreshForTransition (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) (FD : list FunDecl)
    (a : Name) : Prop :=
  Fresh a (transition_names S M (fill E r) FD) ∧ ∀ R, a = NRegion R → R ∉ dom Θ.

Definition FreshPicks (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) (FD : list FunDecl)
    (picks : list Name) : Prop :=
  NoDup picks ∧ Forall (FreshForTransition Θ S M E r FD) picks.

(** ** Scope discipline for atoms and regions *)

Definition ar (ns : list Name) : list Name := filter (λ n, sort_of n ≠ 2) ns.

Fixpoint ScopeDisc (e : Expr) : Prop :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => True
  | ELet _ t e1 e2 =>
      ScopeDisc e1 ∧ ScopeDisc e2 ∧
      (∀ n, n ∈ ar (expr_binders e1) → n ∉ lty_names t ∧ n ∉ expr_names e2) ∧
      (∀ n, n ∈ ar (expr_binders e2) → n ∉ lty_names t ∧ n ∉ expr_names e1)
  | ELetLoc l le e0 =>
      ScopeDisc e0 ∧ NAtom (loc_atom l) ∉ locexpr_names le ∧
      (∀ n, n ∈ ar (expr_binders e0) → n ∉ loc_names l ∧ n ∉ locexpr_names le)
  | ELetRegion R _ e0 => ScopeDisc e0 ∧ ∀ n, n ∈ ar (expr_binders e0) → n ≠ NRegion R
  | ECase v pats =>
      (fix go (ps : list Pat) : Prop := match ps with [] => True | p :: ps' => ScopeDiscPat p ∧ go ps' end) pats ∧
      (∀ i p, pats !! i = Some p → ∀ n, n ∈ ar (pat_binders_names p) → n ∉ val_names v) ∧
      (∀ i j p q, pats !! i = Some p → pats !! j = Some q → i ≠ j →
         ∀ n, n ∈ ar (pat_binders_names p) → n ∉ pat_names q)
  end
with ScopeDiscPat (p : Pat) : Prop :=
  match p with
  | PClause _ bs e0 =>
      ScopeDisc e0 ∧
      (∀ n, n ∈ ar (expr_binders e0) → ∀ b, b ∈ bs → n ∉ lty_names b.2) ∧
      (∀ i j b c, bs !! i = Some b → bs !! j = Some c → i ≠ j → NAtom (loc_atom (lty_loc b.2)) ∉ lty_names c.2)
  end.

(** ** D-App *)

Definition dapp_sigma (ts : Scheme) (locs : list Loc) : LocSubst := MkLS (sch_quant ts) locs.

(** (2) the freshened body; (3) [σ] applied; (4) the arguments substituted. *)
Definition dapp_stage1 (sup : list Name) (body : Expr) : option Expr := freshen sup body.
Definition dapp_stage2 (ts : Scheme) (locs : list Loc) (e1 : Expr) : Expr := ls_expr (dapp_sigma ts locs) e1.
Definition dapp_stage3 (xs : list Var) (args : list Val) (e2 : Expr) : option Expr :=
  θ ← vec_subst xs args; Some (vsub θ e2).

(** The whole contractum of [f [locs] args] at the supply [sup]. *)
Definition dapp_prepare (FD : list FunDecl) (f : Var) (locs : list Loc) (args : list Val) (sup : list Name)
    : option Expr :=
  '(ts, xs, body) ← function_lookup FD f;
  e1 ← dapp_stage1 sup body;
  dapp_stage3 xs args (dapp_stage2 ts locs e1).

(** ** D-Case *)

Definition binder_atoms (bs : list (Var * LTy)) : list Atom := (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs.

(** ** Clause-distinct terms

    A clause's binders form one binding group: its variables and its
    annotation atoms, all with the branch as their scope. A term is
    clause-distinct when every clause in it, at every depth, binds pairwise
    distinct variables and pairwise distinct annotation atoms. Freshen and
    the value substitution are defined on clause-distinct subjects, and
    D-Let-Val, D-Case and D-App ask it of the term those operations act
    on. T-Pattern gives it of every typed term
    ([SoCal.Results.FirstMatchOps.typing_clnd]). *)
Inductive ClND : Expr → Prop :=
  | cn_val v : ClND (EVal v)
  | cn_app f locs args : ClND (EApp f locs args)
  | cn_data K l args : ClND (EData K l args)
  | cn_let x t e1 e2 : ClND e1 → ClND e2 → ClND (ELet x t e1 e2)
  | cn_letloc l le e : ClND e → ClND (ELetLoc l le e)
  | cn_letregion R τ e : ClND e → ClND (ELetRegion R τ e)
  | cn_case v pats :
      (∀ K bs e, PClause K bs e ∈ pats → NoDup bs.*1 ∧ NoDup (binder_atoms bs) ∧ ClND e) → ClND (ECase v pats).

Definition ClPat (p : Pat) : Prop :=
  match p with PClause K bs e => NoDup bs.*1 ∧ NoDup (binder_atoms bs) ∧ ClND e end.

(** The same, computed. *)
Fixpoint clnd (e : Expr) : bool :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => true
  | ELet _ _ e1 e2 => clnd e1 && clnd e2
  | ELetLoc _ _ e0 => clnd e0
  | ELetRegion _ _ e0 => clnd e0
  | ECase _ pats => forallb clnd_pat pats
  end
with clnd_pat (p : Pat) : bool :=
  match p with
  | PClause _ bs e0 => bool_decide (NoDup bs.*1) && bool_decide (NoDup (binder_atoms bs)) && clnd e0
  end.

Lemma clnd_spec e : clnd e = true ↔ ClND e.
Proof.
  induction e as [v|f locs args|K l args|x t e1 e2 IH1 IH2|l le e IH|R τ e IH|v pats IH|K bs e IH] using Expr_ind'
    with (Q := λ p, clnd_pat p = true ↔ ClPat p); simpl.
  - split; [constructor|done].
  - split; [constructor|done].
  - split; [constructor|done].
  - rewrite andb_true_iff, IH1, IH2. split; [intros []; by constructor|by inversion 1].
  - rewrite IH. split; [by constructor|by inversion 1].
  - rewrite IH. split; [by constructor|by inversion 1].
  - rewrite forallb_forall. split.
    + intros H. constructor. intros K bs e Hin.
      assert (Hp : clnd_pat (PClause K bs e) = true) by (apply H, elem_of_list_In, Hin).
      exact (proj1 (proj1 (Forall_forall _ _) IH _ Hin) Hp).
    + inversion 1 as [| | | | | |v' pats' Hp]; subst. intros [K bs e] Hin%elem_of_list_In.
      apply (proj2 (proj1 (Forall_forall _ _) IH _ Hin)). exact (Hp K bs e Hin).
  - rewrite !andb_true_iff, !bool_decide_eq_true, IH. tauto.
Qed.

Global Instance ClND_dec e : Decision (ClND e).
Proof. refine (cast_if (decide (clnd e = true))); by rewrite <-clnd_spec. Defined.

(** [e[L'⃗ ↦ L_f⃗][x⃗ ↦ locval(L_f,h^{ρ_h})⃗]], with the fresh atoms [Lfs] and the
    positions [poss] of the binders, in order. *)
Definition case_vals (Lfs : list Atom) (poss : list Pos) : list Val := zip_with (λ L ρ, VLoc (MkLoc L ρ)) Lfs poss.
Definition case_ren (bs : list (Var * LTy)) (Lfs : list Atom) : Ren := zip (NAtom <$> binder_atoms bs) (NAtom <$> Lfs).

(** Repeated annotation atoms, fresh atoms or variables are rejected:
    D-Case's opening is undefined there, so no step (CORRESPONDENCE.md,
    Representation at a glance). *)
Definition case_inst (bs : list (Var * LTy)) (Lfs : list Atom) (poss : list Pos) (e : Expr) : option Expr :=
  if decide (length Lfs = length bs ∧ length poss = length bs ∧ NoDup (binder_atoms bs) ∧ NoDup Lfs) then
    θ ← vec_subst bs.*1 (case_vals Lfs poss); Some (csub θ (rn (case_ren bs Lfs) e))
  else None.

(** The same with the simple substitution: α-equivalent to [case_inst]
    where no binder of the branch captures ([case_fast_agree]). *)
Definition case_inst_fast (bs : list (Var * LTy)) (Lfs : list Atom) (poss : list Pos) (e : Expr) : option Expr :=
  if decide (length Lfs = length bs ∧ length poss = length bs ∧ NoDup (binder_atoms bs) ∧ NoDup Lfs) then
    θ ← vec_subst bs.*1 (case_vals Lfs poss); Some (vsub θ (rn (case_ren bs Lfs) e))
  else None.

(** ** D-Let-Val *)

(** [e₂[x ↦ v]]: capture-avoiding, on every term. *)
Definition letval_inst (x : Var) (v : Val) (e2 : Expr) : Expr := csub {[x := v]} e2.

(** The simple substitution: α-equivalent to [letval_inst] where no binder
    of [e₂] names a name of [v] ([letval_fast_agree]). *)
Definition letval_fast (x : Var) (v : Val) (e2 : Expr) : Expr := vsub {[x := v]} e2.

(** ** The openings of D-LetLoc-* and D-LetRegion

    [e{L_f/L}] and [e{R_f/R}] on a continuation (def:binder-opening):
    lexical, so an inner binder of [L] (of [R]) shadows and nothing in its
    scope is rewritten. These are not def:atom-renaming and
    def:region-renaming, which are textual and rewrite binders too. Under
    global binder uniqueness there is no such inner binder, and opening
    and the textual renaming agree. *)
Definition atom_rename (La Lf : Atom) (e : Expr) : Expr := rn [(NAtom La, NAtom Lf)] e.
Definition region_rename (R Rf : Region) (e : Expr) : Expr := rn [(NRegion R, NRegion Rf)] e.
