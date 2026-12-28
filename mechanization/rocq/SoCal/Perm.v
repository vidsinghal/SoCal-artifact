(** * Name permutations and their action (def:name-permutation)

    A name permutation is three bijections: on term variables, on location
    atoms and on regions. Each is a function with a two-sided inverse
    ([NamePerm]). Nothing restricts the support: a permutation may move
    infinitely many names. A bijection given only as an injective and
    surjective function has such an inverse, computed constructively over
    the countable name sorts ([perm_of_bij]).

    Function names, constructor names, datatype names, keys and paths are not
    renamed.
    - Function names and term variables share the type [Var]; their roles
      are syntactic. A call's function position and a declaration's name are
      left as they are, whatever the variable bijection does at that name.
      The source adds that the variable bijection fixes every declared
      function name ([FixesFuns]); with the action fixed at function
      positions, the typing transport does not need that condition
      ([SoCal.Results.PermTyping]).
    - The datatype declarations name no atom, region or variable, so they
      are fixed; so are cursors.

    The action, name by name:
    - on syntax, at every occurrence, binders included;
    - on schemes, declarations (parameters, scheme and body; not the name)
      and programs; on bootstrap data, supplies of names, addresses and the
      store's events;
    - on maps keyed by names ([Θ], [Γ], [C], [A], [M]), key and value
      together ([kmap]), so that [(π X)(π k) = π(X(k))];
    - on sets of locations ([Σ], [N], [U]), element by element;
    - on an allocation family, pointwise on the returned atoms: paths are
      kept, an undefined path stays undefined, and an infinite family stays
      a function ([pm_fam]);
    - on judgments, rule data, labels and derivation trees, componentwise,
      each node's own [Θ] included. *)

From stdpp Require Import prelude gmap countable.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Store Deriv Typing Admission.

(** ** Permutations *)

Record NamePerm := MkNamePerm {
  pv : Var → Var; pv_inv : Var → Var;
  pv_inv_l : ∀ x, pv_inv (pv x) = x; pv_inv_r : ∀ x, pv (pv_inv x) = x;
  pa : Atom → Atom; pa_inv : Atom → Atom;
  pa_inv_l : ∀ a, pa_inv (pa a) = a; pa_inv_r : ∀ a, pa (pa_inv a) = a;
  pr : Region → Region; pr_inv : Region → Region;
  pr_inv_l : ∀ R, pr_inv (pr R) = R; pr_inv_r : ∀ R, pr (pr_inv R) = R
}.

(** The inverse permutation: the three inverses. *)
Definition perm_inv (pm : NamePerm) : NamePerm :=
  MkNamePerm (pv_inv pm) (pv pm) (pv_inv_r pm) (pv_inv_l pm)
    (pa_inv pm) (pa pm) (pa_inv_r pm) (pa_inv_l pm)
    (pr_inv pm) (pr pm) (pr_inv_r pm) (pr_inv_l pm).

(** The identity permutation. *)
Definition perm_id : NamePerm :=
  MkNamePerm id id (λ _, eq_refl) (λ _, eq_refl) id id (λ _, eq_refl) (λ _, eq_refl)
    id id (λ _, eq_refl) (λ _, eq_refl).

(** Composition: [perm_comp p q] acts as [q] first, then [p]. *)
Section comp.
  Context (p q : NamePerm).
  Lemma comp_v_l x : pv_inv q (pv_inv p (pv p (pv q x))) = x.
  Proof. by rewrite pv_inv_l, pv_inv_l. Qed.
  Lemma comp_v_r x : pv p (pv q (pv_inv q (pv_inv p x))) = x.
  Proof. by rewrite pv_inv_r, pv_inv_r. Qed.
  Lemma comp_a_l x : pa_inv q (pa_inv p (pa p (pa q x))) = x.
  Proof. by rewrite pa_inv_l, pa_inv_l. Qed.
  Lemma comp_a_r x : pa p (pa q (pa_inv q (pa_inv p x))) = x.
  Proof. by rewrite pa_inv_r, pa_inv_r. Qed.
  Lemma comp_r_l x : pr_inv q (pr_inv p (pr p (pr q x))) = x.
  Proof. by rewrite pr_inv_l, pr_inv_l. Qed.
  Lemma comp_r_r x : pr p (pr q (pr_inv q (pr_inv p x))) = x.
  Proof. by rewrite pr_inv_r, pr_inv_r. Qed.
End comp.

Definition perm_comp (p q : NamePerm) : NamePerm :=
  MkNamePerm (λ x, pv p (pv q x)) (λ x, pv_inv q (pv_inv p x)) (comp_v_l p q) (comp_v_r p q)
    (λ x, pa p (pa q x)) (λ x, pa_inv q (pa_inv p x)) (comp_a_l p q) (comp_a_r p q)
    (λ x, pr p (pr q x)) (λ x, pr_inv q (pr_inv p x)) (comp_r_l p q) (comp_r_r p q).

(** A bijection given as an injective, surjective function has a two-sided
    inverse: over a countable sort with decidable equality the preimage is
    found by search ([choice]), without any axiom. So [NamePerm] is exactly
    "three bijections". *)
Section of_bij.
  Context `{Countable A} (f : A → A) (Hinj : Inj (=) (=) f) (Hsurj : ∀ y, ∃ x, f x = y).

  Definition bij_inv (y : A) : A := proj1_sig (choice (λ x, f x = y) (Hsurj y)).

  Lemma bij_inv_r y : f (bij_inv y) = y.
  Proof. unfold bij_inv. destruct (choice _ _) as [x Hx]. done. Qed.

  Lemma bij_inv_l x : bij_inv (f x) = x.
  Proof. apply Hinj. apply bij_inv_r. Qed.
End of_bij.

Definition perm_of_bij (fv : Var → Var) (fa : Atom → Atom) (fr : Region → Region)
    (Hv : Inj (=) (=) fv) (Hvs : ∀ y, ∃ x, fv x = y) (Ha : Inj (=) (=) fa) (Has : ∀ y, ∃ x, fa x = y)
    (Hr : Inj (=) (=) fr) (Hrs : ∀ y, ∃ x, fr x = y) : NamePerm :=
  MkNamePerm fv (bij_inv fv Hvs) (bij_inv_l fv Hv Hvs) (bij_inv_r fv Hvs)
    fa (bij_inv fa Has) (bij_inv_l fa Ha Has) (bij_inv_r fa Has)
    fr (bij_inv fr Hrs) (bij_inv_l fr Hr Hrs) (bij_inv_r fr Hrs).

(** The source's side condition on the variable bijection: it fixes every
    function name the program declares. *)
Definition FixesFuns (pm : NamePerm) (FD : list FunDecl) : Prop :=
  ∀ fd, fd ∈ FD → pv pm (fd_name fd) = fd_name fd.

(** ** The action *)

Section act.
  Context (pm : NamePerm).

  (** Names, positions, locations, addresses. *)
  Definition pm_name (n : Name) : Name :=
    match n with NAtom L => NAtom (pa pm L) | NRegion R => NRegion (pr pm R) | NVar x => NVar (pv pm x) end.
  Definition pm_pos (ρ : Pos) : Pos := MkPos (pr pm (pos_region ρ)) (pos_path ρ).
  Definition pm_loc (l : Loc) : Loc := MkLoc (pa pm (loc_atom l)) (pm_pos (loc_pos l)).
  Definition pm_addr (a : Addr) : Addr := MkAddr (pm_pos (addr_pos a)) (addr_idx a).

  (** Located types and location expressions. *)
  Definition pm_lty (t : LTy) : LTy := MkLTy (lty_ty t) (pm_loc (lty_loc t)).
  Definition pm_le (le : LocExpr) : LocExpr :=
    match le with
    | LStart R τ => LStart (pr pm R) τ
    | LAdvTags l K => LAdvTags (pm_loc l) K
    | LAfter t => LAfter (pm_lty t)
    | LAdvField l K j t => LAdvField (pm_loc l) K j (pm_lty t)
    end.

  (** Values, terms and clauses, binders included. A call's function
      position is a function name: kept. *)
  Definition pm_val (v : Val) : Val := match v with VVar x => VVar (pv pm x) | VLoc l => VLoc (pm_loc l) end.
  Definition pm_binder (b : Var * LTy) : Var * LTy := (pv pm b.1, pm_lty b.2).

  Fixpoint pm_expr (e : Expr) : Expr :=
    match e with
    | EVal v => EVal (pm_val v)
    | EApp f locs args => EApp f (pm_loc <$> locs) (pm_val <$> args)
    | EData K l args => EData K (pm_loc l) (pm_val <$> args)
    | ELet x t e1 e2 => ELet (pv pm x) (pm_lty t) (pm_expr e1) (pm_expr e2)
    | ELetLoc l le e0 => ELetLoc (pm_loc l) (pm_le le) (pm_expr e0)
    | ELetRegion R τ e0 => ELetRegion (pr pm R) τ (pm_expr e0)
    | ECase v pats => ECase (pm_val v) (List.map pm_pat pats)
    end
  with pm_pat (p : Pat) : Pat :=
    match p with PClause K bs e0 => PClause K (pm_binder <$> bs) (pm_expr e0) end.

  (** Schemes, declarations (name kept), programs. *)
  Definition pm_scheme (ts : Scheme) : Scheme :=
    MkScheme ((λ q : Atom * Region, (pa pm q.1, pr pm q.2)) <$> sch_quant ts) (pm_lty <$> sch_args ts)
      (pm_lty (sch_res ts)).
  Definition pm_fd (fd : FunDecl) : FunDecl :=
    MkFunDecl (fd_name fd) (pm_scheme (fd_scheme fd)) (pv pm <$> fd_params fd) (pm_expr (fd_body fd)).
  Definition pm_funs (FD : list FunDecl) : list FunDecl := pm_fd <$> FD.
  Definition pm_top (P : Top) : Top := MkTop (top_decls P) (pm_funs (top_funs P)) (pm_expr (top_main P)).

  (** Bootstrap data, supplies, the store. *)
  Definition pm_boot (b : Boot) : Boot := MkBoot (pr pm (b_reg b)) (pa pm (b_atom b)) (b_ty b).
  Definition pm_supply (sup : list Name) : list Name := pm_name <$> sup.
  Definition pm_event (ev : Event) : Event := (pm_addr ev.1, ev.2).
  Definition pm_store (S : Store) : Store := pm_event <$> S.

  (** Observations, families and states. *)
  Definition pm_obs (o : Obs) : Obs := match o with OPhi => OPhi | OLoc l => OLoc (pm_loc l) end.
  Definition pm_fam (F : Family) : Family := λ q, pa pm <$> F q.
  Definition pm_state (s : AState) : AState :=
    match s with Unstarted => Unstarted | Started F => Started (pm_fam F) end.

  (** Maps keyed by names: key and value together. Sets: element by
      element. *)
  Definition pm_theta (Θ : Theta) : Theta := kmap (pr pm) Θ.
  Definition pm_tenv (Γ : TEnv) : TEnv := kmap (pv pm) (pm_lty <$> Γ).
  Definition pm_locset (X : LocSet) : LocSet := set_map pm_loc X.
  Definition pm_cenv (C : CEnv) : CEnv := kmap pm_loc (pm_le <$> C).
  Definition pm_aenv (A : AEnv) : AEnv := kmap (pr pm) (pm_state <$> A).
  Definition pm_menv (M : MEnv) : MEnv := kmap pm_loc M.

  (** Contexts and judgments, each at its own [Θ]. *)
  Definition pm_tyctx (G : TyCtx) : TyCtx := MkTyCtx (pm_tenv (tc_G G)) (pm_locset (tc_S G)) (pm_cenv (tc_C G)).
  Definition pm_alctx (Ω : AlCtx) : AlCtx := MkAlCtx (pm_aenv (ac_A Ω)) (pm_locset (ac_N Ω)) (pm_locset (ac_U Ω)).
  Definition pm_ej (j : EJ) : EJ :=
    MkEJ (pm_theta (ej_theta j)) (pm_tyctx (ej_ty j)) (pm_alctx (ej_in j)) (pm_expr (ej_e j)) (pm_lty (ej_t j))
      (pm_alctx (ej_out j)).
  Definition pm_pj (j : PJ) : PJ :=
    MkPJ (pm_theta (pj_theta j)) (pm_lty (pj_scrut j)) (pm_tyctx (pj_ty j)) (pm_alctx (pj_in j)) (pm_pat (pj_pat j))
      (pm_lty (pj_t j)) (pm_alctx (pj_out j)).
  Definition pm_fj (j : FJ) : FJ := MkFJ (pm_theta (fj_theta j)) (pm_fd (fj_fd j)).
  Definition pm_prj (j : PrJ) : PrJ :=
    MkPrJ (pm_theta (prj_theta j)) (pm_top (prj_top j)) (pm_lty (prj_t j)) (pm_alctx (prj_out j)).
  Definition pm_judg (J : Judg) : Judg :=
    match J with
    | JExp j => JExp (pm_ej j) | JPat j => JPat (pm_pj j) | JFun j => JFun (pm_fj j) | JProg j => JProg (pm_prj j)
    end.

  (** Rule data: every name it carries. *)
  Definition pm_rule (r : TRule) : TRule :=
    match r with
    | RVar => RVar
    | RConcLoc => RConcLoc
    | RApp ts xs ef => RApp (pm_scheme ts) (pv pm <$> xs) (pm_expr ef)
    | RData τs Ls Ls' => RData τs (pa pm <$> Ls) (pa pm <$> Ls')
    | RLet mid => RLet (pm_alctx mid)
    | RPattern => RPattern
    | RCase s => RCase (pm_lty s)
    | RStart => RStart
    | RTags τs L0 => RTags τs (pa pm L0)
    | RField => RField
    | RAfter => RAfter
    | RLetRegion A2 U2 => RLetRegion (pm_aenv A2) (pm_locset U2)
    | RFunDef Nb => RFunDef (pm_locset Nb)
    | RProgram R L => RProgram (pr pm R) (pa pm L)
    end.

  Definition pm_lab (lab : TLabel) : TLabel := MkTLabel (pm_rule (lrule lab)) (pm_judg (lconcl lab)).

  (** The permuted derivation: node for node, the same shape. *)
  Definition pm_tree (t : rtree TLabel) : rtree TLabel := tmap pm_lab t.
End act.
