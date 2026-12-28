(** * The operational semantics

    A configuration [⟨Θ; S; M; e⟩] ([Cfg]) is a region typing environment,
    an ordered store (an event list), a runtime location map and an
    expression.

    Section "Dynamic Semantics": the nine basic contractions (D-Let-Val,
    D-LetRegion, D-LetLoc-Start, -Advance-Tags, -Advance-Field, -After,
    D-DataConstructor, D-Case = rule:dcase, D-App = rule:dapp) are the
    constructors of [BasicStep]; D-Ctx (rule:dctx) is [Step]; def:multistep
    is [Steps]. Freshness for a transition (def:fresh-dynamic) is
    [FreshForTransition] in [SoCal.Prepare].

    The basic contraction [BasicStep Θ S M E r Θ' S' M' r'] contracts the
    redex [r] in the context [E]. The context is a parameter because
    def:fresh-dynamic reads its freshness premises against the whole
    [E[r]], and D-Let-Val and D-Case choose their substitution
    representatives' fresh names against the same footprint. D-Ctx ([Step]) lifts a
    basic contraction in [E] to [E[r]] with that same [E]; no contraction is
    transferred to another context. [Steps] is the reflexive-transitive
    closure.

    The rules use:
    - resolution [MRes] for every [M(L^ρ)] (def:mresolve), a relation that
      is functional only on well-formed maps;
    - [TagAt] for every [S(ρ)(i)] (def:storeview's lookup convention);
    - the traversal judgment [VWF];
    - [FunctionLookup] for [Function(f)];
    - [IsZeroCursor] for [zeroCursor(τ)].

    A rule applies only where the operations its where-block names are
    defined:
    - a simultaneous substitution or opening needs pairwise distinct
      domain names: [vec_subst] at D-App (the formal parameters) and D-Case
      (the clause's variables), and the distinct annotation atoms at
      D-Case;
    - D-App's location substitution is well formed ([LSWF]: distinct root
      atoms, one target prefix per domain region);
    - Freshen and the value substitution are defined on clause-distinct
      subjects ([ClND]): the declared body at D-App, the selected branch
      at D-Case, the continuation at D-Let-Val.

    Opening a binder is lexical ([atom_rename], [region_rename], [rn] at
    D-LetLoc-*, D-LetRegion and D-Case's annotation atoms): the free
    occurrences of the bound name are replaced, and an inner binder of the
    same name shadows.

    D-Let-Val and D-Case substitute with [osub] ([SoCal.OpSubst]).
    - When no atom or region binder of the body is a name of a substituted
      value ([SafeAR], a syntactic test), [osub] renames only the
      variable binders named by a substituted value's variable, to
      footprint-fresh variables, and keeps every other binder.
    - Otherwise it freshens every binder ([csub_avoiding]).

    Its result is a capture-avoiding substitution in either case
    ([SoCal.Results.OpSubst.osub_CaSubst]). Typed redexes take the first
    branch, so the reduct binds the redex's own atoms and regions, and
    def:step-renaming's identity renaming at these rules is consistent with
    typing ([SoCal.Results.SubstBridge]). Until the change recorded at
    CORRESPONDENCE-HISTORY.md#milestone-17.1 these rules used
    [csub_avoiding] unconditionally. The two relations differ, and their
    reducts are α-equivalent ([SoCal.Results.Dynamic.letval_alpha_old]).

    No rule has a typing, [⊢data], [ScopeDisc], closedness, [SinglyBound]
    or configuration-invariant premise. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Syntax Names Envs Resolve Traversal Rename Subst
  CASubst OpSubst Prepare Typing.

Record Cfg := MkCfg { cf_theta : Theta; cf_store : Store; cf_menv : MEnv; cf_expr : Expr }.

(** The position of D-Case's binder [h] (one-based): the factored position
    [ρ_s.(K,h)] for [h ≤ m], the scrutinee's position otherwise. *)
Definition case_pos (ρs : Pos) (K : Con) (m h : nat) : Pos :=
  if decide (h ≤ m) then pos_child ρs (MkKey K h) else ρs.

Definition case_poss (ρs : Pos) (K : Con) (m n : nat) : list Pos := case_pos ρs K m <$> seq 1 n.

(** Binder [h]'s starting cursor: [d_{h-1}(K,h)] for [h ≤ m], [f_{h-m-1}]
    otherwise. *)
Definition case_start (cj f : nat → cursor) (m h : nat) : cursor := if decide (h ≤ m) then cj h else f (h - m - 1).

Definition case_starts (cj f : nat → cursor) (m n : nat) : list cursor := case_start cj f m <$> seq 1 n.

(** [{L_{f,h}^{ρ_h} ↦ c_h | h ≤ n}]. *)
Definition case_binds (Lfs : list Atom) (poss : list Pos) (cs : list cursor) : list (Loc * cursor) :=
  zip (zip_with MkLoc Lfs poss) cs.

Section dynamic.
  Context (DD : Decls) (FD : list FunDecl).

  (** The transition footprint: what a name fresh for the transition avoids. *)
  Definition footprint (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) : list Name :=
    transition_names S M (fill E r) FD ++ theta_names Θ.

  Inductive BasicStep : Theta → Store → MEnv → Ctx → Expr → Theta → Store → MEnv → Expr → Prop :=
    (** D-Let-Val. *)
    | D_LetVal Θ S M E x t v e2 :
        ClND e2 →
        BasicStep Θ S M E (ELet x t (EVal v) e2)
          Θ S M (osub (footprint Θ S M E (ELet x t (EVal v) e2)) {[x := v]} e2)
    (** D-LetRegion. *)
    | D_LetRegion Θ S M E R τ e Rf :
        FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf) →
        BasicStep Θ S M E (ELetRegion R τ e) (<[Rf := τ]> Θ) S M (region_rename R Rf e)
    (** D-LetLoc-Start. *)
    | D_Start Θ S M E L R τ e Lf c :
        Θ !! R = Some τ →
        IsZeroCursor DD τ c →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) FD (NAtom Lf) →
        BasicStep Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)
          Θ S (<[MkLoc Lf (MkPos R []) := c]> M) (atom_rename L Lf e)
    (** D-LetLoc-Advance-Tags. *)
    | D_Tags Θ S M E L ρ L' K e Lf c :
        MRes DD Θ M (MkLoc L' ρ) c →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e) FD (NAtom Lf) →
        BasicStep Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e)
          Θ S (<[MkLoc Lf ρ := tag_next c]> M) (atom_rename L Lf e)
    (** D-LetLoc-Advance-Field. *)
    | D_Field Θ S M E L ρ L' K j τ' L0 e Lf c cj g :
        MRes DD Θ M (MkLoc L' ρ) c →
        proj c [MkKey K j] = Some cj →
        VWF DD S (pos_child ρ (MkKey K j)) cj τ' g →
        FreshForTransition Θ S M E
          (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e) FD (NAtom Lf) →
        BasicStep Θ S M E
          (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e)
          Θ S (<[MkLoc Lf ρ := replace c (MkKey K j) g]> M) (atom_rename L Lf e)
    (** D-LetLoc-After. *)
    | D_After Θ S M E L ρ τ' L' e Lf c c' :
        MRes DD Θ M (MkLoc L' ρ) c →
        VWF DD S ρ c τ' c' →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) FD (NAtom Lf) →
        BasicStep Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)
          Θ S (<[MkLoc Lf ρ := c']> M) (atom_rename L Lf e)
    (** D-DataConstructor: one tag event appended, at the destination's
        cell. *)
    | D_Data Θ S M E K l vs i CF :
        MRes DD Θ M l (CMk i CF) →
        BasicStep Θ S M E (EData K l vs) Θ (snoc S (MkAddr (loc_pos l) i) K) M (EVal (VLoc l))
    (** D-Case. [d], [g], [f], [τf], [cj] are the cursor sequences and
        field types, as at VWF-Data; only their values in the index ranges
        matter. *)
    | D_Case Θ S M E ls pats i CF K τ τs κ bs eκ n m p (d g f : nat → cursor) (τf : nat → Ty) (cj : nat → cursor)
        Lfs θ :
        MRes DD Θ M ls (CMk i CF) →
        TagAt S (loc_pos ls) i K →
        InCtors DD τ K τs →
        pats !! κ = Some (PClause K bs eκ) →
        (∀ κ' p', pats !! κ' = Some p' → pat_con p' = K → κ' = κ) →
        n = length τs → length bs = n →
        m = num_factored τs τ → p = n - m →
        d 0 = CMk i CF →
        (∀ j, 1 ≤ j → j ≤ m → τs !! (j - 1) = Some (τf j)) →
        (∀ j, 1 ≤ j → j ≤ m → proj (d (j - 1)) [MkKey K j] = Some (cj j)) →
        (∀ j, 1 ≤ j → j ≤ m → VWF DD S (pos_child (loc_pos ls) (MkKey K j)) (cj j) (τf j) (g j)) →
        (∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)) →
        f 0 = tag_next (d m) →
        (∀ k, 1 ≤ k → k ≤ p → VWF DD S (loc_pos ls) (f (k - 1)) τ (f k)) →
        (∀ h b, bs !! h = Some b →
           τs !! h = Some (lty_ty b.2) ∧ loc_pos (lty_loc b.2) = case_pos (loc_pos ls) K m (h + 1)) →
        length Lfs = n →
        FreshPicks Θ S M E (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) →
        NoDup (binder_atoms bs) →
        vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
        ClND eκ →
        BasicStep Θ S M E (ECase (VLoc ls) pats)
          Θ S (list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M)
          (osub (footprint Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ))
    (** D-App. *)
    | D_App Θ S M E fn locs vs ts xs e quant args res sup e1 θ :
        FunctionLookup FD fn ts xs e →
        ts = MkScheme quant args res →
        SchemeForm ts →
        length vs = length xs → length xs = length args → length locs = length args + 1 →
        (∀ i k qi qk li lk, quant !! i = Some qi → quant !! k = Some qk → locs !! i = Some li → locs !! k = Some lk →
           qi.2 = qk.2 → loc_pos li = loc_pos lk) →
        LSWF (dapp_sigma ts locs) →
        FreshPicks Θ S M E (EApp fn locs vs) FD sup →
        freshen sup e = Some e1 →
        vec_subst xs vs = Some θ →
        ClND e →
        BasicStep Θ S M E (EApp fn locs vs) Θ S M (vsub θ (ls_expr (dapp_sigma ts locs) e1)).

  (** D-Ctx. *)
  Inductive Step : Cfg → Cfg → Prop :=
    | D_Ctx Θ S M E r Θ' S' M' r' :
        BasicStep Θ S M E r Θ' S' M' r' → Step (MkCfg Θ S M (fill E r)) (MkCfg Θ' S' M' (fill E r')).

  Definition Steps : Cfg → Cfg → Prop := rtc Step.
End dynamic.
