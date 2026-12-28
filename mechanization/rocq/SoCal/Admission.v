(** * Program admission

    - Bootstrap data [b = (R_b, L_b, τ_b)] ([Boot]): supplied beside the
      program, not part of its syntax.
    - def:program-region-typing-environment:
      - [BRel P b]: the relation [ℬ(P;b)], from its three families as
        listed (scheme result pairs, scheme argument pairs, [b]'s pair). No
        [letregion] annotation is a family.
      - [b_pairs P b]: the same relation as a finite list.
      - [Consistent P b]: single-valuedness.
      - [IsProgTheta P b Θ]: [Θ] reads [ℬ(P;b)] as a partial function.
      - [program_theta P b]: that [Θ], computed, and [None] exactly when
        [ℬ(P;b)] is not single-valued. Overwriting never resolves a
        conflict, since a conflict gives no environment.
    - def:declared-annotations: [AnnDeclared] (structural, over
      [letregion] and [start] annotations only) and [DeclaredAnn P b]
      (those of the main expression and the bodies, the schemes' argument
      and result types, [τ_b]). [ann_tys] lists the same annotation sites.
    - def:singlybound:
      - [sites e]: one entry per atom or region binder of [e] (a
        [letloc], a [letregion], a clause annotation's atom): the name,
        the binder's body, and every other occurrence of names in [e]
        outside that body, the binding occurrence itself excepted
        ([SoCal.Results.Admission] proves the partition);
      - [sb_atoms], [sb_regions]: the binder lists the uniqueness
        condition draws on, a scheme's repeated region counted once;
      - [MainScope], [DeclScope] and [SinglyBoundAgainst e FD L_b R_b];
        [SinglyBound P b] at the program's own data.

      Term-variable binders are not constrained. The bootstrap names have
      no scope condition beyond uniqueness.
    - def:admitted:
      - [ProgDeriv P b Θ t τ̂ Ω']: [t] is a valid T-Program derivation of
        [Θ ⊢prog P : τ̂ ⊣ Ω'] whose root takes [b]'s region and atom;
      - [AdmittedWith] carries the witness; [IsAdmitted] hides it.
    - The initial state: [init_menv], [init_cfg]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Names Results.Names Envs Deriv Typing Dynamic.

Record Boot := MkBoot { b_reg : Region; b_atom : Atom; b_ty : Ty }.

(** ** The program region typing environment *)

(** A located type's region and type: [τ@L^{R.π} ↦ (R, τ)]. A scheme's
    argument and result located types stand at their regions' roots. *)
Definition lty_pair (t : LTy) : Region * Ty := (pos_region (loc_pos (lty_loc t)), lty_ty t).

(** [ℬ(P;b)], as the definition lists it. *)
Definition BRel (P : Top) (b : Boot) (R : Region) (τ : Ty) : Prop :=
  (∃ fd, fd ∈ top_funs P ∧ lty_pair (sch_res (fd_scheme fd)) = (R, τ)) ∨
  (∃ fd a, fd ∈ top_funs P ∧ a ∈ sch_args (fd_scheme fd) ∧ lty_pair a = (R, τ)) ∨
  (R, τ) = (b_reg b, b_ty b).

Definition scheme_pairs (ts : Scheme) : list (Region * Ty) := lty_pair (sch_res ts) :: (lty_pair <$> sch_args ts).

(** [ℬ(P;b)], listed; repeated pairs are kept. *)
Definition b_pairs (P : Top) (b : Boot) : list (Region * Ty) :=
  mjoin ((λ fd, scheme_pairs (fd_scheme fd)) <$> top_funs P) ++ [(b_reg b, b_ty b)].

(** Consistent region annotations at [b]: [ℬ(P;b)] is single-valued. *)
Definition Consistent (P : Top) (b : Boot) : Prop := ∀ R τ1 τ2, BRel P b R τ1 → BRel P b R τ2 → τ1 = τ2.

(** The listed form of consistency. *)
Definition PairsConsistent (l : list (Region * Ty)) : Prop :=
  Forall (λ p1, Forall (λ p2, p1.1 = p2.1 → p1.2 = p2.2) l) l.

(** [Θ] is [ℬ(P;b)] read as a finite partial function. *)
Definition IsProgTheta (P : Top) (b : Boot) (Θ : Theta) : Prop := ∀ R τ, Θ !! R = Some τ ↔ BRel P b R τ.

(** [Θ_{P;b}], defined only at consistent annotations. *)
Definition program_theta (P : Top) (b : Boot) : option Theta :=
  if decide (PairsConsistent (b_pairs P b)) then Some (list_to_map (b_pairs P b)) else None.

(** ** Declared annotations *)

Definition le_ann_tys (le : LocExpr) : list Ty := match le with LStart _ τ => [τ] | _ => [] end.

(** The datatype names of [letregion] and [start] annotations, in order. *)
Fixpoint ann_tys (e : Expr) : list Ty :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ _ e1 e2 => ann_tys e1 ++ ann_tys e2
  | ELetLoc _ le e0 => le_ann_tys le ++ ann_tys e0
  | ELetRegion _ τ e0 => τ :: ann_tys e0
  | ECase _ pats => mjoin (List.map pat_ann_tys pats)
  end
with pat_ann_tys (p : Pat) : list Ty := match p with PClause _ _ e0 => ann_tys e0 end.

Section declared.
  Context (DD : Decls).

  Definition LeAnnDeclared (le : LocExpr) : Prop := match le with LStart _ τ => Declared DD τ | _ => True end.

  (** Items 1 and 2: every [letregion] and [start] annotation is declared.
      No other annotation is asked about. *)
  Fixpoint AnnDeclared (e : Expr) : Prop :=
    match e with
    | EVal _ | EApp _ _ _ | EData _ _ _ => True
    | ELet _ _ e1 e2 => AnnDeclared e1 ∧ AnnDeclared e2
    | ELetLoc _ le e0 => LeAnnDeclared le ∧ AnnDeclared e0
    | ELetRegion _ τ e0 => Declared DD τ ∧ AnnDeclared e0
    | ECase _ pats =>
        (fix go (ps : list Pat) : Prop := match ps with [] => True | p :: ps' => PatAnnDeclared p ∧ go ps' end) pats
    end
  with PatAnnDeclared (p : Pat) : Prop := match p with PClause _ _ e0 => AnnDeclared e0 end.

  (** Item 3: a scheme's argument and result types. *)
  Definition SchemeDeclared (ts : Scheme) : Prop :=
    Declared DD (lty_ty (sch_res ts)) ∧ Forall (λ a, Declared DD (lty_ty a)) (sch_args ts).
End declared.

(** Declared annotations at [b], against the program's own declarations. *)
Definition DeclaredAnn (P : Top) (b : Boot) : Prop :=
  AnnDeclared (top_decls P) (top_main P) ∧
  Forall (λ fd, AnnDeclared (top_decls P) (fd_body fd) ∧ SchemeDeclared (top_decls P) (fd_scheme fd)) (top_funs P) ∧
  Declared (top_decls P) (b_ty b).

(** ** Global binder uniqueness and scope discipline *)

(** A clause's binder list's occurrences: each [x : τ@L^ρ] contributes
    [x], [L] and [ρ]'s region. *)
Definition bs_names (bs : list (Var * LTy)) : list Name := mjoin ((λ b : Var * LTy, NVar b.1 :: lty_names b.2) <$> bs).

(** The same, with binder [h]'s own atom occurrence left out. *)
Fixpoint bs_names_but (bs : list (Var * LTy)) (h : nat) : list Name :=
  match bs, h with
  | [], _ => []
  | b :: bs', 0 => (NVar b.1 :: pos_names (loc_pos (lty_loc b.2))) ++ bs_names bs'
  | b :: bs', Datatypes.S h' => (NVar b.1 :: lty_names b.2) ++ bs_names_but bs' h'
  end.

(** The occurrences of every clause but the [i]-th. *)
Definition others (pats : list Pat) (i : nat) : list Name := mjoin (List.map pat_names (delete i pats)).

(** A binding site: the bound name, the binder's body, and the occurrences
    outside the body other than the binding one. *)
Notation Site := (Name * Expr * list Name)%type.

Definition site_out (pre post : list Name) (s : Site) : Site := (s.1.1, s.1.2, pre ++ s.2 ++ post).

(** The sites of clauses [i, i+1, …], each prefixed by [pre] at its index. *)
Fixpoint site_go (f : Pat → list Site) (pre : nat → list Name) (i : nat) (ps : list Pat) : list Site :=
  match ps with
  | [] => []
  | p :: ps' => (site_out (pre i) [] <$> f p) ++ site_go f pre (i + 1) ps'
  end.

Fixpoint sites (e : Expr) : list Site :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet x t e1 e2 =>
      (site_out (NVar x :: lty_names t) (expr_names e2) <$> sites e1) ++
      (site_out (NVar x :: lty_names t ++ expr_names e1) [] <$> sites e2)
  | ELetLoc l le e0 =>
      (NAtom (loc_atom l), e0, pos_names (loc_pos l) ++ locexpr_names le) ::
      (site_out (loc_names l ++ locexpr_names le) [] <$> sites e0)
  | ELetRegion R _ e0 => (NRegion R, e0, []) :: (site_out [NRegion R] [] <$> sites e0)
  | ECase v pats => site_go pat_sites (λ i, val_names v ++ others pats i) 0 pats
  end
with pat_sites (p : Pat) : list Site :=
  match p with
  | PClause _ bs e0 =>
      imap (λ h (b : Var * LTy), (NAtom (loc_atom (lty_loc b.2)), e0, bs_names_but bs h)) bs ++
      (site_out (bs_names bs) [] <$> sites e0)
  end.

(** Main-expression scope: a binder's name occurs outside its body only at
    its binding occurrence. *)
Definition MainScope (e : Expr) : Prop := ∀ n bd o, (n, bd, o) ∈ sites e → n ∉ o.

(** The names a scheme quantifies. *)
Definition quant_names (ts : Scheme) : list Name := (NAtom <$> (sch_quant ts).*1) ++ (NRegion <$> (sch_quant ts).*2).

(** Declaration [i]'s names occur in [e] nowhere and in another declaration
    nowhere. *)
Definition Isolated (e : Expr) (FD : list FunDecl) (i : nat) (n : Name) : Prop :=
  n ∉ expr_names e ∧ ∀ j fd', FD !! j = Some fd' → j ≠ i → n ∉ fundecl_names fd'.

(** Declaration scope: a scheme-quantified name is isolated in the
    declaration; a body binder's name occurs within the declaration
    (scheme and body) only inside its own body, and is isolated too. *)
Definition DeclScope (e : Expr) (FD : list FunDecl) : Prop :=
  ∀ i fd, FD !! i = Some fd →
    (∀ n, n ∈ quant_names (fd_scheme fd) → Isolated e FD i n) ∧
    (∀ n bd o, (n, bd, o) ∈ sites (fd_body fd) → n ∉ o ∧ n ∉ scheme_names (fd_scheme fd) ∧ Isolated e FD i n).

(** The atom binders: [e]'s [letloc]s and clause annotations, each scheme's
    quantified atoms, each body's [letloc]s and clause annotations, and the
    bootstrap atom. *)
Definition sb_atoms (e : Expr) (FD : list FunDecl) (Lb : Atom) : list Atom :=
  atoms_of (expr_binders e) ++
  mjoin ((λ fd, (sch_quant (fd_scheme fd)).*1 ++ atoms_of (expr_binders (fd_body fd))) <$> FD) ++ [Lb].

(** The region binders: [e]'s [letregion]s, each scheme's quantified regions
    (a region repeated in one scheme is that scheme's one binder), each
    body's [letregion]s, and the bootstrap region. *)
Definition sb_regions (e : Expr) (FD : list FunDecl) (Rb : Region) : list Region :=
  regions_of (expr_binders e) ++
  mjoin ((λ fd, remove_dups (sch_quant (fd_scheme fd)).*2 ++ regions_of (expr_binders (fd_body fd))) <$> FD) ++ [Rb].

Definition SinglyBoundAgainst (e : Expr) (FD : list FunDecl) (Lb : Atom) (Rb : Region) : Prop :=
  NoDup (sb_atoms e FD Lb) ∧ NoDup (sb_regions e FD Rb) ∧ MainScope e ∧ DeclScope e FD.

Definition SinglyBound (P : Top) (b : Boot) : Prop :=
  SinglyBoundAgainst (top_main P) (top_funs P) (b_atom b) (b_reg b).

(** ** Admission *)

(** [t] is a T-Program derivation of [Θ ⊢prog P : τ̂ ⊣ Ω'] at the program's
    own declarations, whose root takes [b]'s region and atom as the
    bootstrap. *)
Definition ProgDeriv (P : Top) (b : Boot) (Θ : Theta) (t : rtree TLabel) (τ̂ : LTy) (Ω' : AlCtx) : Prop :=
  TValid (top_decls P) (top_funs P) t ∧
  rlabel t = MkTLabel (RProgram (b_reg b) (b_atom b)) (JProg (MkPrJ Θ P τ̂ Ω')).

(** Admitted at [b], with the witness named. *)
Definition AdmittedWith (P : Top) (b : Boot) (Θ : Theta) (t : rtree TLabel) (τ̂ : LTy) (Ω' : AlCtx) : Prop :=
  Consistent P b ∧ DeclaredAnn P b ∧ SinglyBound P b ∧ program_theta P b = Some Θ ∧ ProgDeriv P b Θ t τ̂ Ω'.

Definition IsAdmitted (P : Top) (b : Boot) : Prop := ∃ Θ t τ̂ Ω', AdmittedWith P b Θ t τ̂ Ω'.

(** ** The initial state *)

(** [M_0 = {L_b^{R_b} ↦ zeroCursor(τ_b)}]. *)
Definition init_menv (DD : Decls) (b : Boot) : MEnv := {[loc_root (b_atom b) (b_reg b) := zero_cursor DD (b_ty b)]}.

(** [⟨Θ_{P;b}; ε; M_0; e_0⟩]. *)
Definition init_cfg (P : Top) (b : Boot) (Θ : Theta) : Cfg := MkCfg Θ [] (init_menv (top_decls P) b) (top_main P).
