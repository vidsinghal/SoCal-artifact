(** * Static typing: judgments, rules, derivation trees

    Section "Static Semantics" of [socal-design.tex]: def:derivation, the
    rules T-Var, T-Concrete-Loc, T-Let, T-Pattern, T-Case,
    T-LetLoc-Start, T-LetLoc-Advance-Tags, T-LetLoc-Advance-Field,
    T-LetLoc-After, T-DataConstructor, T-FunctionDef, T-App, T-LetRegion,
    T-Program, and def:clause-complete.

    Structure.
    - Contexts and the four judgment forms are plain records. Every judgment
      carries its own [Θ]. Judgments are compared by [JudgEq]: equality of
      ordinary data, [AEnvEq] at allocation environments.
    - For each rule, [Rule_X] states everything the rule asks of its
      conclusion and its rule data: the subject's form, the side conditions,
      and the output equations. [Prems_X] lists its judgment premises, in
      the rule's order, each as the set of judgments acceptable there
      (extensionally: an allocation environment is matched up to
      [AEnvEq]).
    - A derivation is a proof-free tree [rtree TLabel]: each node a rule,
      its data, and its conclusion. [TValid] checks [Rule_X] and the premise
      list at every node. Function and program judgments are nodes of the
      same tree type, so their roots and ordered premises have addresses.
    - [Typing] is the rules as an inductive judgment, written as the
      document writes them, premises at the rule's own metavariables.
      [SoCal.Results.Typing] proves derivability correspondence between the
      two.

    Readings (CORRESPONDENCE-HISTORY.md#milestone-4) that are not mechanical:
    - The ambient declarations [DD] and functions [FD] are parameters of
      every judgment. T-Program asks that the program's own [dd⃗] and [fd⃗]
      be the ambient ones.
    - Equations between allocation environments are mathematical equalities
      of functions, so pointwise ([AEnvEq], [opt_rel AEnvEq]); every other
      equation is Leibniz.
    - A set defined by a comprehension over [paths(τ)], possibly infinite, is
      added to or subtracted from a finite set by membership equivalence.
      Where the result would be infinite no finite set satisfies it, and the
      rule instance does not exist; nothing enumerates paths.
    - [C ∪ {L^ρ ↦ le}] is map insertion; the rule's freshness premise makes
      [L^ρ ∉ dom C], where the two agree. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Syntax Decide Envs FinEnvs Names Traversal Deriv Chains.

(** ** Contexts and judgments *)

(** The typing context [Γ;Σ;C]. *)
Record TyCtx := MkTyCtx { tc_G : TEnv; tc_S : LocSet; tc_C : CEnv }.

(** The allocation context [A;N;U]. *)
Record AlCtx := MkAlCtx { ac_A : AEnv; ac_N : LocSet; ac_U : LocSet }.

(** [Θ; Γ̄; Ω ⊢ e : τ̂ ⊣ Ω']. *)
Record EJ := MkEJ { ej_theta : Theta; ej_ty : TyCtx; ej_in : AlCtx; ej_e : Expr; ej_t : LTy; ej_out : AlCtx }.

(** [Θ; τ''@L_s^{ρ_s}; Γ̄; Ω ⊢pat pat : τ̂ ⊣ Ω']. *)
Record PJ := MkPJ {
  pj_theta : Theta; pj_scrut : LTy; pj_ty : TyCtx; pj_in : AlCtx; pj_pat : Pat; pj_t : LTy; pj_out : AlCtx
}.

(** [Θ ⊢fun fd]. *)
Record FJ := MkFJ { fj_theta : Theta; fj_fd : FunDecl }.

(** [Θ ⊢prog dd⃗; fd⃗; e : τ̂ ⊣ Ω']. *)
Record PrJ := MkPrJ { prj_theta : Theta; prj_top : Top; prj_t : LTy; prj_out : AlCtx }.

Inductive Judg := JExp (j : EJ) | JPat (j : PJ) | JFun (j : FJ) | JProg (j : PrJ).

(** The region typing environment a judgment is read at
    (def:derivation item 6). *)
Definition judg_theta (J : Judg) : Theta :=
  match J with
  | JExp j => ej_theta j | JPat j => pj_theta j | JFun j => fj_theta j | JProg j => prj_theta j
  end.

(** ** Equality of judgments: ordinary data equal, environments pointwise *)

Definition AlCtxEq (Ω1 Ω2 : AlCtx) : Prop :=
  AEnvEq (ac_A Ω1) (ac_A Ω2) ∧ ac_N Ω1 = ac_N Ω2 ∧ ac_U Ω1 = ac_U Ω2.

Definition EJEq (j1 j2 : EJ) : Prop :=
  ej_theta j1 = ej_theta j2 ∧ ej_ty j1 = ej_ty j2 ∧ AlCtxEq (ej_in j1) (ej_in j2) ∧
  ej_e j1 = ej_e j2 ∧ ej_t j1 = ej_t j2 ∧ AlCtxEq (ej_out j1) (ej_out j2).

Definition PJEq (j1 j2 : PJ) : Prop :=
  pj_theta j1 = pj_theta j2 ∧ pj_scrut j1 = pj_scrut j2 ∧ pj_ty j1 = pj_ty j2 ∧
  AlCtxEq (pj_in j1) (pj_in j2) ∧ pj_pat j1 = pj_pat j2 ∧ pj_t j1 = pj_t j2 ∧
  AlCtxEq (pj_out j1) (pj_out j2).

Definition PrJEq (j1 j2 : PrJ) : Prop :=
  prj_theta j1 = prj_theta j2 ∧ prj_top j1 = prj_top j2 ∧ prj_t j1 = prj_t j2 ∧
  AlCtxEq (prj_out j1) (prj_out j2).

Definition JudgEq (J1 J2 : Judg) : Prop :=
  match J1, J2 with
  | JExp j1, JExp j2 => EJEq j1 j2
  | JPat j1, JPat j2 => PJEq j1 j2
  | JFun j1, JFun j2 => j1 = j2
  | JProg j1, JProg j2 => PrJEq j1 j2
  | _, _ => False
  end.

(** ** Runtime location values in a program (T-Program's syntax premise) *)

Definition val_locvals (v : Val) : list Loc := match v with VLoc l => [l] | VVar _ => [] end.

Fixpoint expr_locvals (e : Expr) : list Loc :=
  match e with
  | EVal v => val_locvals v
  | EApp _ _ args => mjoin (val_locvals <$> args)
  | EData _ _ args => mjoin (val_locvals <$> args)
  | ELet _ _ e1 e2 => expr_locvals e1 ++ expr_locvals e2
  | ELetLoc _ _ e => expr_locvals e
  | ELetRegion _ _ e => expr_locvals e
  | ECase v pats => val_locvals v ++ mjoin (List.map pat_locvals pats)
  end
with pat_locvals (p : Pat) : list Loc := match p with PClause _ _ e => expr_locvals e end.

(** ** Schemes of the form the rules read *)

(** [∀_{L⃗_ι^{R_ι}, L^R}. τ⃗_ι@L_ι^{R_ι} → τ@L^R]: the quantified vector is
    the argument locations followed by the result location, one more than
    the arguments, each at its region's root. *)
Definition SchemeForm (ts : Scheme) : Prop :=
  length (sch_quant ts) = length (sch_args ts) + 1 ∧
  (∀ i a, sch_args ts !! i = Some a → ∃ q, sch_quant ts !! i = Some q ∧ lty_loc a = loc_root q.1 q.2) ∧
  (∃ q, sch_quant ts !! length (sch_args ts) = Some q ∧ lty_loc (sch_res ts) = loc_root q.1 q.2).

(** ** Rule tags, rule data, and node labels *)

(** One tag per rule, carrying the rule's metavariables beyond its
    conclusion: T-App's [Function(f)] components, the
    constructor's field types and chain atoms, T-Let's intermediate
    context, T-Case's scrutinee type, T-LetLoc-Advance-Tags' field types and
    chain-root atom, T-LetRegion's body outputs [A''] and [U'],
    T-FunctionDef's body output [N'], T-Program's bootstrap region and
    atom. Nothing else: no proof, no internal witness of a defined
    predicate ([FieldChain]'s sequence, a freshness certificate), no
    bookkeeping. Quantities a rule defines by an equation ([m], [p], [n])
    are computed, not stored. *)
Inductive TRule :=
  | RVar
  | RConcLoc
  | RApp (ts : Scheme) (xs : list Var) (ef : Expr)
  | RData (τs : list Ty) (Ls Ls' : list Atom)
  | RLet (mid : AlCtx)
  | RPattern
  | RCase (s : LTy)
  | RStart
  | RTags (τs : list Ty) (L0 : Atom)
  | RField
  | RAfter
  | RLetRegion (A2 : AEnv) (U2 : LocSet)
  | RFunDef (Nb : LocSet)
  | RProgram (R : Region) (L : Atom).

(** Rule data compared as judgments are: environments pointwise. *)
Definition RuleEq (r1 r2 : TRule) : Prop :=
  match r1, r2 with
  | RLet m1, RLet m2 => AlCtxEq m1 m2
  | RLetRegion A1 U1, RLetRegion A2 U2 => AEnvEq A1 A2 ∧ U1 = U2
  | _, _ => r1 = r2
  end.

(** A node: the rule applied, its data, and the judgment it concludes. *)
Record TLabel := MkTLabel { lrule : TRule; lconcl : Judg }.

Definition LabelEq (l1 l2 : TLabel) : Prop := RuleEq (lrule l1) (lrule l2) ∧ JudgEq (lconcl l1) (lconcl l2).

(** The judgment a derivation concludes. *)
Definition tconcl (t : rtree TLabel) : Judg := lconcl (rlabel t).

(** ** Premise specifications *)

(** An expression-judgment premise at [Θ], with the typing context, input
    components and output specified by predicates (a predicate [eq X] for a
    component the rule gives exactly), the subject and the located type
    exact. *)
Definition ExpPrem (Θ : Theta) (PG : TyCtx → Prop) (PA : AEnv → Prop) (PN PU : LocSet → Prop)
    (e : Expr) (t : LTy) (PO : AlCtx → Prop) (c : Judg) : Prop :=
  match c with
  | JExp (MkEJ Θc Gc (MkAlCtx Ac Nc Uc) ec tc Oc) =>
      Θc = Θ ∧ PG Gc ∧ PA Ac ∧ PN Nc ∧ PU Uc ∧ ec = e ∧ tc = t ∧ PO Oc
  | _ => False
  end.

(** A clause-judgment premise. *)
Definition PatPrem (Θ : Theta) (s : LTy) (PG : TyCtx → Prop) (PA : AEnv → Prop) (PN PU : LocSet → Prop)
    (p : Pat) (t : LTy) (PO : AlCtx → Prop) (c : Judg) : Prop :=
  match c with
  | JPat (MkPJ Θc sc Gc (MkAlCtx Ac Nc Uc) pc tc Oc) =>
      Θc = Θ ∧ sc = s ∧ PG Gc ∧ PA Ac ∧ PN Nc ∧ PU Uc ∧ pc = p ∧ tc = t ∧ PO Oc
  | _ => False
  end.

(** A function-judgment premise. *)
Definition FunPrem (Θ : Theta) (fd : FunDecl) (c : Judg) : Prop := c = JFun (MkFJ Θ fd).

Section rules.
  Context (DD : Decls) (FD : list FunDecl).

  (** ** Readings shared by the rules *)

  (** [τ = typeAt(τ_R, π)] for [ρ = R.π], [τ_R = Θ(R)]: both defined. *)
  Definition TyAt (Θ : Theta) (ρ : Pos) (τ : Ty) : Prop :=
    ∃ τR, Θ !! pos_region ρ = Some τR ∧ TypeAt DD τR (pos_path ρ) τ.

  (** [A(ρ) = o] (def:aenv-core, read at [ρ = R.π]). *)
  Definition ObsAt (Θ : Theta) (A : AEnv) (ρ : Pos) (o : Obs) : Prop :=
    Observe DD Θ A (pos_region ρ) (pos_path ρ) o.

  (** [π_c ∈ paths(typeAt(τ_R, π))]. *)
  Definition PathsAt (Θ : Theta) (ρ : Pos) (πc : Path) : Prop :=
    ∃ τ, TyAt Θ ρ τ ∧ PathOf DD τ πc.

  (** [q ∈ Desc(R, π)]. *)
  Definition DescAt (Θ : Theta) (ρ : Pos) (q : Path) : Prop :=
    ∃ τR, Θ !! pos_region ρ = Some τR ∧ Desc DD τR (pos_path ρ) q.

  (** [π ∈ paths(R)], that is [paths(τ_R)]. *)
  Definition PathsReg (Θ : Theta) (R : Region) (π : Path) : Prop :=
    ∃ τR, Θ !! R = Some τR ∧ PathOf DD τR π.

  (** [{R ↦ started(F_L)}] at [Θ], up to pointwise equality. *)
  Definition StartedOnly (Θ : Theta) (R : Region) (L : Atom) (A : AEnv) : Prop :=
    ∃ τR, Θ !! R = Some τR ∧ AEnvEq A {[R := Started (fam_const DD τR L)]}.

  (** [{L^{R.π} | π ∈ paths(R)}], by membership. *)
  Definition SeedSet (Θ : Theta) (R : Region) (L : Atom) (X : LocSet) : Prop :=
    ∀ l, l ∈ X ↔ ∃ π, PathsReg Θ R π ∧ l = MkLoc L (MkPos R π).

  (** [fresh(a; Γ̄, Ω)] = [fresh(a; Γ, Σ, C, A, N, U)] (def:fresh-core, with
      the author-approved reading at [A]). *)
  Definition FreshCtx (a : Name) (G : TyCtx) (Ω : AlCtx) : Prop :=
    Fresh a (tenv_names (tc_G G)) ∧ Fresh a (locset_names (tc_S G)) ∧ Fresh a (cenv_names (tc_C G)) ∧
    AFresh a (ac_A Ω) ∧ Fresh a (locset_names (ac_N Ω)) ∧ Fresh a (locset_names (ac_U Ω)).

  (** ** The rules: conclusion, side conditions, outputs ([Rule_X]) and
      ordered premises ([Prems_X]) *)

  (** T-Var. *)
  Definition Rule_Var (j : EJ) : Prop :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) Ω e t Ω') := j in
    match e with
    | EVal (VVar x) =>
        Γ !! x = Some t ∧ lty_loc t ∈ Σ ∧ TyAt Θ (loc_pos (lty_loc t)) (lty_ty t) ∧
        AlCtxEq Ω' Ω
    | _ => False
    end.

  (** T-Concrete-Loc. *)
  Definition Rule_ConcLoc (j : EJ) : Prop :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) Ω e t Ω') := j in
    match e with
    | EVal (VLoc l) => lty_loc t = l ∧ l ∈ Σ ∧ TyAt Θ (loc_pos l) (lty_ty t) ∧ AlCtxEq Ω' Ω
    | _ => False
    end.

  (** T-App. [Function(f)] is [(ts, x⃗_f, e_f)], of the scheme form; [n]
      arguments; [n+1] actual locations, the last [L'_out^{ρ_out}]; region
      consistency over the whole [(n+1)]-vector; the scheme's result type
      [τ] at [ρ_out]; the output-family conditions; outputs [A] unchanged,
      [N' = N − {L'_out^{ρ_out.π''} | π'' ∈ paths(τ)}], [U ∪ {L'_out}]. *)
  Definition Rule_App (ts : Scheme) (xs : list Var) (ef : Expr) (j : EJ) : Prop :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t (MkAlCtx A' N' U')) := j in
    match e with
    | EApp f locs args =>
        FunctionLookup FD f ts xs ef ∧ SchemeForm ts ∧
        length args = length (sch_args ts) ∧ length locs = length args + 1 ∧
        (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
           locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) ∧
        lty_ty t = lty_ty (sch_res ts) ∧ locs !! length args = Some (lty_loc t) ∧
        TyAt Θ (loc_pos (lty_loc t)) (lty_ty t) ∧
        lty_loc t ∈ N ∧ ¬ InFieldLinks C (lty_loc t) ∧
        ObsAt Θ A (loc_pos (lty_loc t)) (OLoc (lty_loc t)) ∧
        (∀ πc, PathOf DD (lty_ty t) πc → πc ≠ [] →
           ¬ InFieldLinks C (MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc)) ∧
           ¬ InSources C (MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc)) ∧
           ∀ Lx, MkLoc Lx (pos_extend (loc_pos (lty_loc t)) πc) ∈ N → Lx = loc_atom (lty_loc t)) ∧
        AEnvEq A' A ∧
        (∀ l, l ∈ N' ↔ l ∈ N ∧
           ¬ ∃ π'', PathOf DD (lty_ty t) π'' ∧
             l = MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) π'')) ∧
        U' = U ∪ {[lty_loc t]}
    | _ => False
    end.

  (** T-App's premises: the [n] arguments in order, each
      [v_ι : τ_ι@L'_ι^{ρ'_ι} ⊣ Ω] at the unchanged contexts. *)
  Definition Prems_App (ts : Scheme) (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ G Ω e t Ω') := j in
    match e with
    | EApp f locs args =>
        imap (λ i v c, ∃ a l', sch_args ts !! i = Some a ∧ locs !! i = Some l' ∧
                ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v)
                  (MkLTy (lty_ty a) l') (AlCtxEq Ω) c) args
    | _ => []
    end.

  (** T-DataConstructor. [L_0 = L] and the chain atoms [L_1 … L_m] are
      [L :: Ls]; [L'_0 … L'_{p-1}] are [Ls']; [m] counts the fields not of
      [τ], [p = n − m]. Indices are one-based as in the rule. *)
  Definition Rule_Data (τs : list Ty) (Ls Ls' : list Atom) (j : EJ) : Prop :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t (MkAlCtx A' N' U')) := j in
    match e with
    | EData K l args =>
        let ρ := loc_pos l in let L := loc_atom l in let τ := lty_ty t in
        let m := num_factored τs τ in let p := length args - m in
        lty_loc t = l ∧
        InCtors DD τ K τs ∧ TyAt Θ ρ τ ∧ length args = length τs ∧
        length Ls = m ∧ length Ls' = p ∧
        (∀ jj, 1 ≤ jj → jj ≤ m →
           ∃ aj aj1 τj, (L :: Ls) !! jj = Some aj ∧ (L :: Ls) !! (jj - 1) = Some aj1 ∧
             τs !! (jj - 1) = Some τj ∧
             C !! MkLoc aj ρ = Some (LAdvField (MkLoc aj1 ρ) K jj (MkLTy τj (MkLoc L (pos_extend ρ [MkKey K jj]))))) ∧
        (p > 0 → ∃ a0 am, Ls' !! 0 = Some a0 ∧ (L :: Ls) !! m = Some am ∧
           C !! MkLoc a0 ρ = Some (LAdvTags (MkLoc am ρ) K)) ∧
        (∀ k, 1 ≤ k → k ≤ p - 1 → ∃ ak ak1, Ls' !! k = Some ak ∧ Ls' !! (k - 1) = Some ak1 ∧
           C !! MkLoc ak ρ = Some (LAfter (MkLTy τ (MkLoc ak1 ρ)))) ∧
        l ∈ N ∧ ¬ InFieldLinks C l ∧
        (∀ jj a, 1 ≤ jj → jj ≤ m → Ls !! (jj - 1) = Some a → MkLoc a ρ ∈ N) ∧
        (∀ π' Lx, PathOf DD τ π' → π' ≠ [] → MkLoc Lx (pos_extend ρ π') ∈ N →
           Lx = L ∧ ∃ K' j' π'', π' = MkKey K' j' :: π'' ∧ K' ≠ K) ∧
        (p > 0 → ∃ a, Ls' !! (p - 1) = Some a ∧ ObsAt Θ A ρ (OLoc (MkLoc a ρ))) ∧
        (p = 0 → ∃ a, (L :: Ls) !! m = Some a ∧ ObsAt Θ A ρ (OLoc (MkLoc a ρ)) ∧ MkLoc a ρ ∈ N) ∧
        (∀ jj, 1 ≤ jj → jj ≤ m → MkLoc L (pos_extend ρ [MkKey K jj]) ∈ U) ∧
        (∀ tt a, Ls' !! tt = Some a → MkLoc a ρ ∈ U) ∧
        opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) (Some A') ∧
        (∀ x, x ∈ N' ↔ x ∈ N ∧ x ≠ l ∧ (∀ a, a ∈ Ls → x ≠ MkLoc a ρ) ∧
           ¬ ∃ K' j' π', PathOf DD τ (MkKey K' j' :: π') ∧ K' ≠ K ∧
             x = MkLoc L (pos_extend ρ (MkKey K' j' :: π'))) ∧
        (∀ x, x ∈ U' ↔
           (x ∈ U ∧ (∀ jj, 1 ≤ jj → jj ≤ m → x ≠ MkLoc L (pos_extend ρ [MkKey K jj])) ∧
            (∀ a, a ∈ Ls' → x ≠ MkLoc a ρ)) ∨ x = l)
    | _ => False
    end.

  (** T-DataConstructor's premises: the arguments in order; the first [m]
      at the factored field positions, the rest at the self-recursive chain
      locations, at [τ]. *)
  Definition Prems_Data (τs : list Ty) (Ls' : list Atom) (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ G Ω e t Ω') := j in
    match e with
    | EData K l args =>
        let m := num_factored τs (lty_ty t) in
        imap (λ i v c,
          if decide (i < m) then
            ∃ τj, τs !! i = Some τj ∧
              ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v)
                (MkLTy τj (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K (S i)]))) (AlCtxEq Ω) c
          else
            ∃ a, Ls' !! (i - m) = Some a ∧
              ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v)
                (MkLTy (lty_ty t) (MkLoc a (loc_pos l))) (AlCtxEq Ω) c) args
    | _ => []
    end.

  (** T-Let: no side condition. *)
  Definition Rule_Let (j : EJ) : Prop := match ej_e j with ELet _ _ _ _ => True | _ => False end.

  Definition Prems_Let (mid : AlCtx) (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) Ω e t Ω') := j in
    match e with
    | ELet x t1 e1 e2 =>
        [ExpPrem Θ (eq (MkTyCtx Γ Σ C)) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) e1 t1 (AlCtxEq mid);
         ExpPrem Θ (eq (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C))
           (AEnvEq (ac_A mid)) (eq (ac_N mid)) (eq (ac_U mid)) e2 t (AlCtxEq Ω')]
    | _ => []
    end.

  (** T-Pattern. The field types are the binders' annotation types; [m]
      counts those not of [τ'']; binder [ι] (one-based) stands at
      [ρ_s.(K,ι)] for [ι ≤ m], at [ρ_s] otherwise. *)
  Definition Rule_Pattern (j : PJ) : Prop :=
    let '(MkPJ Θ s G Ω p t Ω') := j in
    match p with
    | PClause K bs e =>
        let τs := (λ b : Var * LTy, lty_ty b.2) <$> bs in
        let m := num_factored τs (lty_ty s) in
        InCtors DD (lty_ty s) K τs ∧
        (∀ i b, bs !! i = Some b → FreshCtx (NAtom (loc_atom (lty_loc b.2))) G Ω) ∧
        NoDup ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs) ∧
        NoDup (fst <$> bs) ∧
        (∀ i b, bs !! i = Some b → lty_loc t ≠ lty_loc b.2) ∧
        (∀ i b, bs !! i = Some b →
           loc_pos (lty_loc b.2) =
             if decide (i < m) then pos_extend (loc_pos (lty_loc s)) [MkKey K (S i)] else loc_pos (lty_loc s))
    end.

  (** [Γ[x_1 ↦ τ̂_1, …, x_n ↦ τ̂_n]], and [Σ ∪ {L'_ι^{ρ_ι}}]. *)
  Definition bind_vars (Γ : TEnv) (bs : list (Var * LTy)) : TEnv :=
    foldl (λ Γ b, <[b.1 := b.2]> Γ) Γ bs.
  Definition bind_locs (Σ : LocSet) (bs : list (Var * LTy)) : LocSet :=
    Σ ∪ list_to_set ((λ b : Var * LTy, lty_loc b.2) <$> bs).

  Definition Prems_Pattern (j : PJ) : list (Judg → Prop) :=
    let '(MkPJ Θ s (MkTyCtx Γ Σ C) Ω p t Ω') := j in
    match p with
    | PClause K bs e =>
        [ExpPrem Θ (eq (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C))
           (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) e t (AlCtxEq Ω')]
    end.

  (** T-Case: clause constructors pairwise distinct and covering [Ctors(τ'')];
      [n = |pat⃗|] may be 0. *)
  Definition Rule_Case (s : LTy) (j : EJ) : Prop :=
    match ej_e j with
    | ECase v pats =>
        NoDup (pat_con <$> pats) ∧
        (∀ K' τs', InCtors DD (lty_ty s) K' τs' → K' ∈ pat_con <$> pats)
    | _ => False
    end.

  (** T-Case's premises: the scrutinee first, then the clauses in order. *)
  Definition Prems_Case (s : LTy) (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ G Ω e t Ω') := j in
    match e with
    | ECase v pats =>
        ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v) s (AlCtxEq Ω) ::
        ((λ p, PatPrem Θ s (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) p t (AlCtxEq Ω')) <$> pats)
    | _ => []
    end.

  (** T-LetLoc-Start. *)
  Definition Rule_Start (j : EJ) : Prop :=
    let '(MkEJ Θ G Ω e t Ω') := j in
    match e with
    | ELetLoc l (LStart R τ) e0 =>
        loc_pos l = MkPos R [] ∧
        ObsAt Θ (ac_A Ω) (MkPos R []) OPhi ∧ Θ !! R = Some τ ∧
        FreshCtx (NAtom (loc_atom l)) G Ω ∧ l ∉ ac_N Ω' ∧ lty_loc t ≠ l
    | _ => False
    end.

  Definition Prems_Start (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') := j in
    match e with
    | ELetLoc l (LStart R τ) e0 =>
        [ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LStart R τ]> C)))
           (λ Ac, opt_rel AEnvEq (a_start DD Θ A R (loc_atom l)) (Some Ac))
           (λ Nc, ∀ x, x ∈ Nc ↔ x ∈ N ∨ ∃ π, PathsReg Θ R π ∧ x = MkLoc (loc_atom l) (MkPos R π))
           (eq U) e0 t (AlCtxEq Ω')]
    | _ => []
    end.

  (** T-LetLoc-Advance-Tags. [τ⃗'] and [L_0] are rule data. *)
  Definition Rule_Tags (τs : list Ty) (L0 : Atom) (j : EJ) : Prop :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') := j in
    match e with
    | ELetLoc l (LAdvTags l' K) e0 =>
        let ρ := loc_pos l in
        loc_pos l' = ρ ∧ ObsAt Θ A ρ (OLoc l') ∧ l' ∈ N ∧
        (∃ τρ, TyAt Θ ρ τρ ∧ InCtors DD τρ K τs ∧ length τs > num_factored τs τρ ∧
           FieldChain DD C (MkLoc L0 ρ) K (S (num_factored τs τρ)) l') ∧
        ChainRoot C l' (MkLoc L0 ρ) ∧
        (∀ κ π' Lx, PathsAt Θ ρ (κ :: π') → MkLoc Lx (pos_extend ρ (κ :: π')) ∈ N →
           Lx = L0 ∧ kcon κ ≠ K) ∧
        FreshCtx (NAtom (loc_atom l)) (MkTyCtx Γ Σ C) (MkAlCtx A N U) ∧
        l ∉ ac_N Ω' ∧ l ≠ lty_loc t
    | _ => False
    end.

  Definition Prems_Tags (L0 : Atom) (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') := j in
    match e with
    | ELetLoc l (LAdvTags l' K) e0 =>
        let ρ := loc_pos l in
        [ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAdvTags l' K]> C)))
           (λ Ac, opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) (Some Ac))
           (λ Nc, ∀ x, x ∈ Nc ↔
              (x ∈ N ∨ ∃ q, DescAt Θ ρ q ∧ x = MkLoc (loc_atom l) (MkPos (pos_region ρ) q)) ∧
              ¬ ∃ κ π', PathsAt Θ ρ (κ :: π') ∧ kcon κ ≠ K ∧ x = MkLoc L0 (pos_extend ρ (κ :: π')))
           (eq U) e0 t (AlCtxEq Ω')]
    | _ => []
    end.

  (** T-LetLoc-Advance-Field. *)
  Definition Rule_Field (j : EJ) : Prop :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') := j in
    match e with
    | ELetLoc l (LAdvField l' K jj t0) e0 =>
        let ρ := loc_pos l in
        loc_pos l' = ρ ∧ loc_pos (lty_loc t0) = pos_extend ρ [MkKey K jj] ∧
        ObsAt Θ A ρ (OLoc l') ∧ l' ∈ N ∧ lty_loc t0 ∈ Σ ∧ lty_loc t0 ∈ U ∧
        TypeOfField DD K jj (lty_ty t0) ∧
        FieldChain DD C (MkLoc (loc_atom (lty_loc t0)) ρ) K jj l' ∧
        FreshCtx (NAtom (loc_atom l)) (MkTyCtx Γ Σ C) (MkAlCtx A N U) ∧
        l ∉ ac_N Ω' ∧ l ≠ lty_loc t
    | _ => False
    end.

  Definition Prems_Field (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') := j in
    match e with
    | ELetLoc l (LAdvField l' K jj t0) e0 =>
        let ρ := loc_pos l in
        [ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAdvField l' K jj t0]> C)))
           (λ Ac, opt_rel AEnvEq (a_point DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) (Some Ac))
           (eq (N ∪ {[l]})) (eq U) e0 t (AlCtxEq Ω')]
    | _ => []
    end.

  (** T-LetLoc-After. *)
  Definition Rule_After (j : EJ) : Prop :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') := j in
    match e with
    | ELetLoc l (LAfter t') e0 =>
        let ρ := loc_pos l in let l' := lty_loc t' in
        loc_pos l' = ρ ∧ ObsAt Θ A ρ (OLoc l') ∧ l' ∈ Σ ∧ TyAt Θ ρ (lty_ty t') ∧
        l' ∈ U ∧ l' ∉ N ∧
        (pos_path ρ ≠ [] → ∃ Lx, MkLoc Lx ρ ∈ N) ∧
        (∀ πc Lx, PathsAt Θ ρ πc → πc ≠ [] → MkLoc Lx (pos_extend ρ πc) ∉ N) ∧
        FreshCtx (NAtom (loc_atom l)) (MkTyCtx Γ Σ C) (MkAlCtx A N U) ∧
        l ∉ ac_N Ω' ∧ l ≠ lty_loc t
    | _ => False
    end.

  Definition Prems_After (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e t Ω') := j in
    match e with
    | ELetLoc l (LAfter t') e0 =>
        let ρ := loc_pos l in
        [ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAfter t']> C)))
           (λ Ac, opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) (loc_atom l)) (Some Ac))
           (λ Nc, ∀ x, x ∈ Nc ↔ x ∈ N ∨ ∃ q, DescAt Θ ρ q ∧ x = MkLoc (loc_atom l) (MkPos (pos_region ρ) q))
           (eq U) e0 t (AlCtxEq Ω')]
    | _ => []
    end.

  (** T-LetRegion. [A''] and [U'] are rule data; the conclusion's outputs
      are [A'' ∖ R], [N'], [U' ∖ R]. *)
  Definition Rule_LetRegion (A2 : AEnv) (U2 : LocSet) (j : EJ) : Prop :=
    let '(MkEJ Θ G Ω e t (MkAlCtx A' N' U')) := j in
    match e with
    | ELetRegion R τa e0 =>
        Θ !! R = None ∧ FreshCtx (NRegion R) G Ω ∧
        R ≠ pos_region (loc_pos (lty_loc t)) ∧
        (∀ x, x ∈ N' → pos_region (loc_pos x) ≠ R) ∧
        (∀ x, x ∈ U2 → pos_region (loc_pos x) = R → pos_path (loc_pos x) = []) ∧
        AEnvEq A' (a_remove A2 R) ∧
        U' = filter (λ x, pos_region (loc_pos x) ≠ R) U2
    | _ => False
    end.

  (** The body premise at [Θ[R ↦ τ_ann]]. *)
  Definition Prems_LetRegion (A2 : AEnv) (U2 : LocSet) (j : EJ) : list (Judg → Prop) :=
    let '(MkEJ Θ G (MkAlCtx A N U) e t Ω') := j in
    match e with
    | ELetRegion R τa e0 =>
        [ExpPrem (<[R := τa]> Θ) (eq G) (λ Ac, opt_rel AEnvEq (a_insert A R) (Some Ac)) (eq N) (eq U) e0 t
           (λ Oc, AEnvEq (ac_A Oc) A2 ∧ ac_N Oc = ac_N Ω' ∧ ac_U Oc = U2)]
    | _ => []
    end.

  (** T-FunctionDef. The declaration's scheme is of the form; [L^R] is its
      result location; [N'] (rule data) is disjoint from the seeded [N]. *)
  Definition Rule_FunDef (Nb : LocSet) (j : FJ) : Prop :=
    let '(MkFJ Θ fd) := j in
    let ts := fd_scheme fd in let res := lty_loc (sch_res ts) in
    let L := loc_atom res in let R := pos_region (loc_pos res) in
    SchemeForm ts ∧ length (fd_params fd) = length (sch_args ts) ∧
    NoDup (fst <$> sch_quant ts) ∧ NoDup (fd_params fd) ∧
    (∃ τR, Θ !! R = Some τR) ∧
    (∀ x, x ∈ Nb → ¬ ∃ π, PathsReg Θ R π ∧ x = MkLoc L (MkPos R π)).

  (** [Γ_0 = {x_ι ↦ τ_ι@L_ι^{R_ι}}], [Σ_0 = {L_ι^{R_ι}}]. *)
  Definition fun_ctx (fd : FunDecl) : TyCtx :=
    MkTyCtx (list_to_map (zip (fd_params fd) (sch_args (fd_scheme fd))))
      (list_to_set (lty_loc <$> sch_args (fd_scheme fd))) ∅.

  Definition Prems_FunDef (Nb : LocSet) (j : FJ) : list (Judg → Prop) :=
    let '(MkFJ Θ fd) := j in
    let ts := fd_scheme fd in let res := lty_loc (sch_res ts) in
    let L := loc_atom res in let R := pos_region (loc_pos res) in
    [ExpPrem Θ (eq (fun_ctx fd)) (StartedOnly Θ R L) (SeedSet Θ R L) (eq ∅) (fd_body fd) (sch_res ts)
       (λ Oc, StartedOnly Θ R L (ac_A Oc) ∧ ac_N Oc = Nb ∧ ac_U Oc = {[res]})].

  (** T-Program, at bootstrap data [R], [L]. The program's declarations and
      functions are the ambient ones. *)
  Definition Rule_Program (R : Region) (L : Atom) (j : PrJ) : Prop :=
    let '(MkPrJ Θ P t (MkAlCtx A' N' U')) := j in
    top_decls P = DD ∧ top_funs P = FD ∧ WfDecl DD ∧ FunNamesUnique (top_funs P) ∧
    Forall (λ fd, expr_locvals (fd_body fd) = []) (top_funs P) ∧ expr_locvals (top_main P) = [] ∧
    (∃ τR, Θ !! R = Some τR) ∧
    (∀ x, x ∈ N' → ¬ ∃ π, PathsReg Θ R π ∧ x = MkLoc L (MkPos R π)) ∧
    (∀ x, x ∈ U' → pos_path (loc_pos x) = []).

  (** [Γ_0 = ∅], [Σ_0 = ∅], [C_0 = {L^R ↦ start R : τ_R}]. *)
  Definition ProgCtx (Θ : Theta) (R : Region) (L : Atom) (G : TyCtx) : Prop :=
    ∃ τR, Θ !! R = Some τR ∧ G = MkTyCtx ∅ ∅ {[loc_root L R := LStart R τR]}.

  Definition Prems_Program (R : Region) (L : Atom) (j : PrJ) : list (Judg → Prop) :=
    let '(MkPrJ Θ P t Ω') := j in
    (FunPrem Θ <$> top_funs P) ++
    [ExpPrem Θ (ProgCtx Θ R L) (StartedOnly Θ R L) (SeedSet Θ R L) (eq ∅) (top_main P) t (AlCtxEq Ω')].

  (** ** Nodes and validity *)

  (** What a rule asks of its node, its premises aside. A rule applies only
      to its own judgment form. *)
  Definition RuleConcl (lab : TLabel) : Prop :=
    match lrule lab, lconcl lab with
    | RVar, JExp j => Rule_Var j
    | RConcLoc, JExp j => Rule_ConcLoc j
    | RApp ts xs ef, JExp j => Rule_App ts xs ef j
    | RData τs Ls Ls', JExp j => Rule_Data τs Ls Ls' j
    | RLet _, JExp j => Rule_Let j
    | RPattern, JPat j => Rule_Pattern j
    | RCase s, JExp j => Rule_Case s j
    | RStart, JExp j => Rule_Start j
    | RTags τs L0, JExp j => Rule_Tags τs L0 j
    | RField, JExp j => Rule_Field j
    | RAfter, JExp j => Rule_After j
    | RLetRegion A2 U2, JExp j => Rule_LetRegion A2 U2 j
    | RFunDef Nb, JFun j => Rule_FunDef Nb j
    | RProgram R L, JProg j => Rule_Program R L j
    | _, _ => False
    end.

  (** Its judgment premises, in order. *)
  Definition RulePrems (lab : TLabel) : list (Judg → Prop) :=
    match lrule lab, lconcl lab with
    | RVar, JExp _ | RConcLoc, JExp _ => []
    | RApp ts _ _, JExp j => Prems_App ts j
    | RData τs _ Ls', JExp j => Prems_Data τs Ls' j
    | RLet mid, JExp j => Prems_Let mid j
    | RPattern, JPat j => Prems_Pattern j
    | RCase s, JExp j => Prems_Case s j
    | RStart, JExp j => Prems_Start j
    | RTags _ L0, JExp j => Prems_Tags L0 j
    | RField, JExp j => Prems_Field j
    | RAfter, JExp j => Prems_After j
    | RLetRegion A2 U2, JExp j => Prems_LetRegion A2 U2 j
    | RFunDef Nb, JFun j => Prems_FunDef Nb j
    | RProgram R L, JProg j => Prems_Program R L j
    | _, _ => []
    end.

  (** The node is an instance of its rule: the rule's conditions hold, and
      the children's conclusions are, in order and in number, the rule's
      premises. *)
  Definition NodeOK (lab : TLabel) (cs : list Judg) : Prop :=
    RuleConcl lab ∧ Forall2 (λ P c, P c) (RulePrems lab) cs.

  (** A valid derivation: every node is an instance of its rule. *)
  Fixpoint TValid (t : rtree TLabel) : Prop :=
    match t with
    | RNode lab ks =>
        NodeOK lab (tconcl <$> ks) ∧
        (fix go (ks : list (rtree TLabel)) : Prop :=
           match ks with [] => True | k :: ks' => TValid k ∧ go ks' end) ks
    end.

  (** [D] derives [J] (def:derivation item 4). *)
  Definition Derives (t : rtree TLabel) (J : Judg) : Prop := TValid t ∧ tconcl t = J.

  (** ** The rules as an inductive judgment

      Each constructor is one rule, its judgment premises at the rule's own
      metavariables, as the document writes them; its other conditions are
      the rule's [Rule_X]. *)
  Inductive Typing : Judg → Prop :=
    | T_Var j : Rule_Var j → Typing (JExp j)
    | T_ConcLoc j : Rule_ConcLoc j → Typing (JExp j)
    | T_App Θ G Ω f locs args t Ω' ts xs ef :
        Rule_App ts xs ef (MkEJ Θ G Ω (EApp f locs args) t Ω') →
        (∀ i v a l', args !! i = Some v → sch_args ts !! i = Some a → locs !! i = Some l' →
           Typing (JExp (MkEJ Θ G Ω (EVal v) (MkLTy (lty_ty a) l') Ω))) →
        Typing (JExp (MkEJ Θ G Ω (EApp f locs args) t Ω'))
    | T_Data Θ G Ω K l args t Ω' τs Ls Ls' :
        Rule_Data τs Ls Ls' (MkEJ Θ G Ω (EData K l args) t Ω') →
        (∀ jj v τj, 1 ≤ jj → jj ≤ num_factored τs (lty_ty t) → args !! (jj - 1) = Some v →
           τs !! (jj - 1) = Some τj →
           Typing (JExp (MkEJ Θ G Ω (EVal v)
             (MkLTy τj (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj]))) Ω))) →
        (∀ tt v a, args !! (num_factored τs (lty_ty t) + tt) = Some v → Ls' !! tt = Some a →
           Typing (JExp (MkEJ Θ G Ω (EVal v) (MkLTy (lty_ty t) (MkLoc a (loc_pos l))) Ω))) →
        Typing (JExp (MkEJ Θ G Ω (EData K l args) t Ω'))
    | T_Let Θ Γ Σ C Ω x t1 e1 e2 t Ω1 Ω2 :
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e1 t1 Ω1)) →
        Typing (JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 t Ω2)) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) t Ω2))
    | T_Pattern Θ s Γ Σ C Ω K bs e t Ω' :
        Rule_Pattern (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω') →
        Typing (JExp (MkEJ Θ (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C) Ω e t Ω')) →
        Typing (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω'))
    | T_Case Θ G Ω v pats t Ω' s :
        Rule_Case s (MkEJ Θ G Ω (ECase v pats) t Ω') →
        Typing (JExp (MkEJ Θ G Ω (EVal v) s Ω)) →
        (∀ i p, pats !! i = Some p → Typing (JPat (MkPJ Θ s G Ω p t Ω'))) →
        Typing (JExp (MkEJ Θ G Ω (ECase v pats) t Ω'))
    | T_Start Θ Γ Σ C A N U l R τ e t Ω' A1 N1 :
        Rule_Start (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t Ω') →
        opt_rel AEnvEq (a_start DD Θ A R (loc_atom l)) (Some A1) →
        (∀ x, x ∈ N1 ↔ x ∈ N ∨ ∃ π, PathsReg Θ R π ∧ x = MkLoc (loc_atom l) (MkPos R π)) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ (<[l := LStart R τ]> C)) (MkAlCtx A1 N1 U) e t Ω')) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t Ω'))
    | T_Tags Θ Γ Σ C A N U l l' K e t Ω' τs L0 A1 N1 :
        Rule_Tags τs L0 (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω') →
        opt_rel AEnvEq (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some A1) →
        (∀ x, x ∈ N1 ↔
           (x ∈ N ∨ ∃ q, DescAt Θ (loc_pos l) q ∧ x = MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) q)) ∧
           ¬ ∃ κ π', PathsAt Θ (loc_pos l) (κ :: π') ∧ kcon κ ≠ K ∧
             x = MkLoc L0 (pos_extend (loc_pos l) (κ :: π'))) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ (<[l := LAdvTags l' K]> C)) (MkAlCtx A1 N1 U) e t Ω')) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω'))
    | T_Field Θ Γ Σ C A N U l l' K jj t0 e t Ω' A1 :
        Rule_Field (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω') →
        opt_rel AEnvEq (a_point DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some A1) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ (<[l := LAdvField l' K jj t0]> C)) (MkAlCtx A1 (N ∪ {[l]}) U) e t Ω')) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω'))
    | T_After Θ Γ Σ C A N U l t' e t Ω' A1 N1 :
        Rule_After (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω') →
        opt_rel AEnvEq (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some A1) →
        (∀ x, x ∈ N1 ↔ x ∈ N ∨
           ∃ q, DescAt Θ (loc_pos l) q ∧ x = MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) q)) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ (<[l := LAfter t']> C)) (MkAlCtx A1 N1 U) e t Ω')) →
        Typing (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω'))
    | T_LetRegion Θ G A N U R τa e t A' N' U' A1 A2 U2 :
        Rule_LetRegion A2 U2 (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U')) →
        opt_rel AEnvEq (a_insert A R) (Some A1) →
        Typing (JExp (MkEJ (<[R := τa]> Θ) G (MkAlCtx A1 N U) e t (MkAlCtx A2 N' U2))) →
        Typing (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U')))
    | T_FunDef Θ fd Nb A0 N0 :
        Rule_FunDef Nb (MkFJ Θ fd) →
        StartedOnly Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))
          (loc_atom (lty_loc (sch_res (fd_scheme fd)))) A0 →
        SeedSet Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))
          (loc_atom (lty_loc (sch_res (fd_scheme fd)))) N0 →
        Typing (JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) (fd_body fd) (sch_res (fd_scheme fd))
          (MkAlCtx A0 Nb {[lty_loc (sch_res (fd_scheme fd))]}))) →
        Typing (JFun (MkFJ Θ fd))
    | T_Program Θ P t Ω' R L τR A0 N0 :
        Rule_Program R L (MkPrJ Θ P t Ω') →
        Θ !! R = Some τR → StartedOnly Θ R L A0 → SeedSet Θ R L N0 →
        (∀ i fd, top_funs P !! i = Some fd → Typing (JFun (MkFJ Θ fd))) →
        Typing (JExp (MkEJ Θ (MkTyCtx ∅ ∅ {[loc_root L R := LStart R τR]}) (MkAlCtx A0 N0 ∅)
          (top_main P) t Ω')) →
        Typing (JProg (MkPrJ Θ P t Ω')).
End rules.

(** ** Occurrence roles and clause-completeness *)

(** The role of a node occurrence: the root, or the kind of premise its
    parent's rule makes it. *)
Inductive Role := RoleRoot | RoleValuePrem | RoleExprPrem | RoleClausePrem | RoleFunPrem.

(** The role of child [i] of a node with rule [r]: T-App's and
    T-DataConstructor's arguments, and T-Case's child 0, are value
    premises; T-Case's other children are clauses; T-Program's first
    [|fd⃗|] children are function premises; every other premise is an
    expression premise. A value judgment in an expression-premise position
    (T-Let's first premise when [e₁] is a value) keeps that role. *)
Definition child_role (lab : TLabel) (i : nat) : Role :=
  match lrule lab with
  | RApp _ _ _ | RData _ _ _ => RoleValuePrem
  | RCase _ => if decide (i = 0) then RoleValuePrem else RoleClausePrem
  | RProgram _ _ =>
      match lconcl lab with
      | JProg j => if decide (i < length (top_funs (prj_top j))) then RoleFunPrem else RoleExprPrem
      | _ => RoleExprPrem
      end
  | _ => RoleExprPrem
  end.

(** The role at an address: the root's is [RoleRoot]; a child's is given
    by its parent. *)
Definition role_at (t : rtree TLabel) (p : NodeAddr) : option Role :=
  match p with
  | [] => Some RoleRoot
  | _ =>
      match last p with
      | Some i => (λ lab, child_role lab i) <$> label_at t (take (length p - 1) p)
      | None => None
      end
  end.

(** The clause count of a T-Case node. *)
Definition case_clauses (lab : TLabel) : option nat :=
  match lrule lab, lconcl lab with
  | RCase _, JExp j => match ej_e j with ECase _ pats => Some (length pats) | _ => None end
  | _, _ => None
  end.

(** def:clause-complete: every T-Case node, at the root or beneath, has
    [n ≥ 1]. *)
Definition ClauseComplete (t : rtree TLabel) : Prop :=
  ∀ p lab n, label_at t p = Some lab → case_clauses lab = Some n → 1 ≤ n.
