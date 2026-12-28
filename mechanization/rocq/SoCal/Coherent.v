(** * Coherence, adequacy, discharge and environment-name containment

    - def:coherent-context: [LtyCoherent] (a located type agrees with its
      position), [CoherentCtx] (its four items).
    - The located-type, [start] and [letregion] occurrences of a subject:
      [expr_ltys], [expr_starts], [lr_binders]; "coherent under a list of
      binders" ([CoherentUnder]).
    - lem:clause-complete-declared's hypotheses: [CCHyp], read only at the
      regions occurring in the subject, the variable environment and (for
      a clause judgment) the scrutinee's located type, plus the
      [letregion] annotations of the subject.
    - [AllNodes P t]: [P] holds at every node of [t].
    - def:region-environment-adequacy:
      - term adequacy: [LocAdq], [ValAdq], [LtyAdq], [LeAdq], [ExprAdq]
        (with [PatAdq]), by recursion on the subject, read with its
        binders;
      - judgment adequacy: [Adequate], over an explicit [AdqFrame] that
        selects its free components; the result is optional, and the
        bootstrap data are optional too.
    - def:settled: [Discharged], [DischargedOutright].
    - def:grounded: [StaticOcc] (with the allocation environment's
      occurrence relation [AEnvOcc], which holds of infinite families too)
      and [Grounded]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Envs Deriv Typing Rename Admission.

Section coherent.
  Context (DD : Decls).

  (** A located type [τ@L^{R.π}] is coherent at [Θ]: [π ∈ paths(τ_R)] and
      [typeAt(τ_R, π) = τ]. *)
  Definition LtyCoherent (Θ : Theta) (t : LTy) : Prop :=
    ∃ τR, Θ !! pos_region (loc_pos (lty_loc t)) = Some τR ∧
      PathOf DD τR (pos_path (loc_pos (lty_loc t))) ∧ TypeAt DD τR (pos_path (loc_pos (lty_loc t))) (lty_ty t).

  (** The located types standing in a location expression. *)
  Definition le_ltys (le : LocExpr) : list LTy :=
    match le with LAfter t => [t] | LAdvField _ _ _ t => [t] | _ => [] end.

  (** def:coherent-context's four items. *)
  Definition CoherentCtx (Θ : Theta) (G : TyCtx) : Prop :=
    (∀ x t, tc_G G !! x = Some t → LtyCoherent Θ t) ∧
    (∀ l, l ∈ tc_S G → PathsReg DD Θ (pos_region (loc_pos l)) (pos_path (loc_pos l))) ∧
    (∀ l R τ, tc_C G !! l = Some (LStart R τ) → Θ !! R = Some τ) ∧
    (∀ l le t, tc_C G !! l = Some le → t ∈ le_ltys le → LtyCoherent Θ t).

  (** Coherent under the binders [bs]: at [Θ], or at [Θ[R ↦ τ]] for a
      binder [(R, τ)] at the located type's own region. *)
  Definition CoherentUnder (Θ : Theta) (bs : list (Region * Ty)) (t : LTy) : Prop :=
    LtyCoherent Θ t ∨
    ∃ τ, (pos_region (loc_pos (lty_loc t)), τ) ∈ bs ∧ LtyCoherent (<[pos_region (loc_pos (lty_loc t)) := τ]> Θ) t.
End coherent.

(** ** Occurrences in a subject *)

(** The located types standing in a subject: [let] annotations, the
    located types of location expressions, and clause binders' located
    types. *)
Fixpoint expr_ltys (e : Expr) : list LTy :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ t e1 e2 => t :: expr_ltys e1 ++ expr_ltys e2
  | ELetLoc _ le e0 => le_ltys le ++ expr_ltys e0
  | ELetRegion _ _ e0 => expr_ltys e0
  | ECase _ pats => mjoin (List.map pat_ltys pats)
  end
with pat_ltys (p : Pat) : list LTy :=
  match p with PClause _ bs e0 => bs.*2 ++ expr_ltys e0 end.

(** The [start R : τ] forms of a subject. *)
Definition le_starts (le : LocExpr) : list (Region * Ty) := match le with LStart R τ => [(R, τ)] | _ => [] end.

Fixpoint expr_starts (e : Expr) : list (Region * Ty) :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ _ e1 e2 => expr_starts e1 ++ expr_starts e2
  | ELetLoc _ le e0 => le_starts le ++ expr_starts e0
  | ELetRegion _ _ e0 => expr_starts e0
  | ECase _ pats => mjoin (List.map pat_starts pats)
  end
with pat_starts (p : Pat) : list (Region * Ty) := match p with PClause _ _ e0 => expr_starts e0 end.

(** The [letregion R : τ] binders of a subject. *)
Fixpoint lr_binders (e : Expr) : list (Region * Ty) :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ _ e1 e2 => lr_binders e1 ++ lr_binders e2
  | ELetLoc _ _ e0 => lr_binders e0
  | ELetRegion R τ e0 => (R, τ) :: lr_binders e0
  | ECase _ pats => mjoin (List.map pat_lr_binders pats)
  end
with pat_lr_binders (p : Pat) : list (Region * Ty) := match p with PClause _ _ e0 => lr_binders e0 end.

(** ** Every node of a derivation *)

Definition AllNodes (P : TLabel → Prop) (t : rtree TLabel) : Prop := ∀ p lab, label_at t p = Some lab → P lab.

(** The triple a judgment is read at is coherent at the judgment's own [Θ]. *)
Definition NodeCoherent (DD : Decls) (lab : TLabel) : Prop :=
  match lconcl lab with
  | JExp j => CoherentCtx DD (ej_theta j) (ej_ty j)
  | JPat j => CoherentCtx DD (pj_theta j) (pj_ty j)
  | _ => True
  end.

(** ** The hypotheses of lem:clause-complete-declared *)

(** [Θ(R)] is declared at every [R ∈ dom Θ] satisfying [occ]. *)
Definition DeclaredAt (DD : Decls) (Θ : Theta) (occ : Region → Prop) : Prop :=
  ∀ R τ, occ R → Θ !! R = Some τ → Declared DD τ.

(** At an expression judgment, the regions of its subject and variable
    environment; at a clause judgment, those and its scrutinee's located
    type. And every [letregion] annotation of the subject is declared. No
    other judgment form is a hypothesis of the lemma. *)
Definition CCHyp (DD : Decls) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ Θ G _ e _ _) =>
      DeclaredAt DD Θ (λ R, NRegion R ∈ expr_names e ∨ NRegion R ∈ tenv_names (tc_G G)) ∧
      Forall (Declared DD) (lr_binders e).*2
  | JPat (MkPJ Θ s G _ p _ _) =>
      DeclaredAt DD Θ (λ R, NRegion R ∈ pat_names p ∨ NRegion R ∈ tenv_names (tc_G G) ∨ NRegion R ∈ lty_names s) ∧
      Forall (Declared DD) (pat_lr_binders p).*2
  | _ => False
  end.

(** ** Adequacy of a term (def:region-environment-adequacy) *)

Section adequacy.
  Context (DD : Decls).

  (** A location written outside a located type: its region's type is
      defined and declared. *)
  Definition LocAdq (Θ : Theta) (l : Loc) : Prop :=
    ∃ τ, Θ !! pos_region (loc_pos l) = Some τ ∧ Declared DD τ.

  Definition ValAdq (Θ : Theta) (v : Val) : Prop := match v with VVar _ => True | VLoc l => LocAdq Θ l end.

  (** A located type: its location, and path agreement. *)
  Definition LtyAdq (Θ : Theta) (t : LTy) : Prop := LocAdq Θ (lty_loc t) ∧ LtyCoherent DD Θ t.

  Definition LeAdq (Θ : Theta) (le : LocExpr) : Prop :=
    match le with
    | LStart R τ => Θ !! R = Some τ ∧ Declared DD τ
    | LAdvTags l _ => LocAdq Θ l
    | LAfter t => LtyAdq Θ t
    | LAdvField l _ _ t => LocAdq Θ l ∧ LtyAdq Θ t
    end.

  (** [Θ ⊢_adq e]: [letregion] is read at [Θ[R ↦ τ]] with [R ∉ dom Θ] and [τ]
      declared; every other form asks its directly written locations,
      values, located types and location expressions adequate, and its
      immediate subexpressions. *)
  Fixpoint ExprAdq (Θ : Theta) (e : Expr) : Prop :=
    match e with
    | EVal v => ValAdq Θ v
    | EApp _ locs args => Forall (LocAdq Θ) locs ∧ Forall (ValAdq Θ) args
    | EData _ l args => LocAdq Θ l ∧ Forall (ValAdq Θ) args
    | ELet _ t e1 e2 => LtyAdq Θ t ∧ ExprAdq Θ e1 ∧ ExprAdq Θ e2
    | ELetLoc l le e0 => LocAdq Θ l ∧ LeAdq Θ le ∧ ExprAdq Θ e0
    | ELetRegion R τ e0 => Θ !! R = None ∧ Declared DD τ ∧ ExprAdq (<[R := τ]> Θ) e0
    | ECase v pats =>
        ValAdq Θ v ∧
        (fix go (ps : list Pat) : Prop := match ps with [] => True | p :: ps' => PatAdq Θ p ∧ go ps' end) pats
    end
  with PatAdq (Θ : Theta) (p : Pat) : Prop :=
    match p with PClause _ bs e0 => Forall (λ b : Var * LTy, LtyAdq Θ b.2) bs ∧ ExprAdq Θ e0 end.

  (** ** Adequacy for a judgment *)

  (** The components a judgment's adequacy reads:
      - [af_occ]: [regions(J)], the regions occurring in its free
        components, as a predicate (an allocation family may be infinite);
      - [af_starts]: the [start] entries of its selected [C];
      - [af_ltys]: the located types of its [Γ], of its [C]'s entries, and
        its result, if it has one;
      - [af_subjects]: its subject (if any), read with its binders;
      - [af_funs]: the declarations beside it (their schemes' pairs for
        root agreement, their bodies read with their binders);
      - [af_boot]: bootstrap data, where a statement fixes them. *)
  Record AdqFrame := MkAdqFrame {
    af_occ : Region → Prop;
    af_starts : list (Region * Ty);
    af_ltys : LTy → Prop;
    af_subjects : list Expr;
    af_funs : list FunDecl;
    af_boot : option Boot
  }.

  Definition Adequate (Θ : Theta) (F : AdqFrame) : Prop :=
    (** Coverage. *)
    (∀ R, af_occ F R → is_Some (Θ !! R)) ∧
    (∀ b, af_boot F = Some b → is_Some (Θ !! b_reg b)) ∧
    (** Subjects and declaration bodies. *)
    Forall (ExprAdq Θ) (af_subjects F) ∧ Forall (λ fd, ExprAdq Θ (fd_body fd)) (af_funs F) ∧
    (** Root agreement. *)
    (∀ R τ, (R, τ) ∈ af_starts F → Θ !! R = Some τ) ∧
    (∀ fd p, fd ∈ af_funs F → p ∈ scheme_pairs (fd_scheme fd) → Θ !! p.1 = Some p.2) ∧
    (∀ b, af_boot F = Some b → Θ !! b_reg b = Some (b_ty b)) ∧
    (** Path agreement. *)
    (∀ t, af_ltys F t → LtyCoherent DD Θ t) ∧
    (** Declaredness. *)
    (∀ R, af_occ F R → ∃ τ, Θ !! R = Some τ ∧ Declared DD τ) ∧
    (∀ b, af_boot F = Some b → Declared DD (b_ty b)).
End adequacy.

(** The free components of an expression judgment's frame: its selected
    static components [Γ, Σ, C, A, N, U], its result (optional: an
    invariant judgment has none), its runtime store and location map, and
    the schemes of the declarations beside it. Neither [Θ] nor the subject
    nor a body is among them: the subject and bodies are read with their
    binders. *)
Definition StaticOcc (G : TyCtx) (Ω : AlCtx) (a : Name) : Prop :=
  a ∈ tenv_names (tc_G G) ∨ a ∈ locset_names (tc_S G) ∨ a ∈ cenv_names (tc_C G) ∨
  AEnvOcc (ac_A Ω) a ∨ a ∈ locset_names (ac_N Ω) ∨ a ∈ locset_names (ac_U Ω).

Definition cenv_starts (C : CEnv) : list (Region * Ty) := map_to_list C ≫= λ lle, le_starts lle.2.

Definition judg_frame (G : TyCtx) (Ω : AlCtx) (res : option LTy) (e : option Expr) (S : Store) (M : MEnv)
    (FD : list FunDecl) (b : option Boot) : AdqFrame :=
  MkAdqFrame
    (λ R, StaticOcc G Ω (NRegion R) ∨ (∃ t, res = Some t ∧ NRegion R ∈ lty_names t) ∨
          NRegion R ∈ store_names S ∨ NRegion R ∈ menv_names M ∨
          ∃ fd, fd ∈ FD ∧ NRegion R ∈ scheme_names (fd_scheme fd))
    (cenv_starts (tc_C G))
    (λ t, (∃ x, tc_G G !! x = Some t) ∨ (∃ l le, tc_C G !! l = Some le ∧ t ∈ le_ltys le) ∨ res = Some t)
    (from_option (λ e0, [e0]) [] e) FD b.

(** ** Discharge (def:settled) *)

Definition Discharged (N Nf Uf : LocSet) : Prop :=
  N ∩ Nf = ∅ ∧ ∀ l, l ∈ Uf → pos_path (loc_pos l) = [].

(** An expression judgment discharged against its own outputs. *)
Definition DischargedOutright (j : EJ) : Prop := Discharged (ac_N (ej_in j)) (ac_N (ej_out j)) (ac_U (ej_out j)).

(** ** Environment-name containment (def:grounded) *)

(** Every location atom and region occurring in [Γ, Σ, C, A, N, U] occurs in
    [M], in [e], or in the declarations. The data declarations name no atom
    or region, so the declarations' names are the function declarations'. *)
Definition Grounded (G : TyCtx) (Ω : AlCtx) (M : MEnv) (e : Expr) (FD : list FunDecl) : Prop :=
  ∀ a, sort_of a ≠ 2 → StaticOcc G Ω a → a ∈ menv_names M ++ expr_names e ++ fundecls_names FD.
