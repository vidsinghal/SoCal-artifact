(** * lem:progress-core and thm:progress

    - **Base steps** ([step_letval] … [step_app]): one lemma per redex
      form. Each contracts its redex in *every* enclosing context [E]: the
      only premises reading [E] are freshness and the substitution
      representatives, and fresh names exist for any [E]
      ([fresh_picks_exist]: the transition footprint is finite).
    - **Field chains** ([field_chain_entry]): following a recorded field
      chain back from the argument to its root, each [advanceField] link
      replaces its own key only. So the argument's entry at the target key
      is the root's own entry there, though the whole cursors differ.
    - **The strengthened claim** ([progress_gen]), by induction on the
      typing tree: a step-ready non-value is [E₀[r]] with [r] contracting in
      every enclosing context [E_o ∘ E₀]. The names are therefore fresh for
      the whole enclosing term, not only for the focus.
    - [lem_progress_core]: step-readiness gives a value or a step, with
      [Θ ⊆ Θ'']. [thm_progress]: the same from [CfgWF].
    - [data_step_log]: D-DataConstructor's appended event keeps the write
      log, by the nursery's unwritten conjunct.

    The relation is [Step] ([SoCal.Dynamic]). Its two readings are the
    document's, as the author settled them (CORRESPONDENCE.md,
    Representation at a glance; recorded at
    CORRESPONDENCE-HISTORY.md#milestone-91, readings 753–761): a repeated
    substitution-domain name gives no step, since the where-block's
    operation is undefined there, and binders open lexically
    (def:binder-opening). So [thm_progress] is thm:progress for the
    document's rules.

    Typing excludes the repeated-domain configurations at every redex
    progress meets:
    - D-Case's clause binders: T-Pattern's [NoDup] of variables and of
      annotation atoms;
    - D-App's parameters and quantified atoms: T-FunctionDef's [NoDup]s.

    Repeated binders inside a callee's body are no obstruction: [freshen]
    is defined at any supply of the right sorts. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve StoreView Traversal
  Results.Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Results.Rename Subst Results.Subst
  CASubst Prepare Results.Prepare Results.ClauseDistinct Dynamic Admission Coherent Results.Coherent Alloc Results.Alloc StoreWF
  Results.StoreWF Results.VWFMeta Results.Inversion Results.Descent StepReady Results.StepReady.

(** ** Fresh names for a transition *)

Section fresh.
  Context (FD : list FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr).

  Lemma fresh_atom_for : ∃ Lf, FreshForTransition Θ S M E r FD (NAtom Lf).
  Proof.
    destruct (fresh_picks_exist Θ S M E r FD [NAtom (MkAtom 0)]) as (picks & Hs & _ & Hf).
    inversion Hs as [|a ? ? ? Ha Hnil]; subst. inversion Hnil; subst.
    destruct a as [L| |]; simpl in Ha; try discriminate. exists L. by apply Forall_inv in Hf.
  Qed.

  Lemma fresh_region_for : ∃ Rf, FreshForTransition Θ S M E r FD (NRegion Rf).
  Proof.
    destruct (fresh_picks_exist Θ S M E r FD [NRegion (MkRegion 0)]) as (picks & Hs & _ & Hf).
    inversion Hs as [|a ? ? ? Ha Hnil]; subst. inversion Hnil; subst.
    destruct a as [|R|]; simpl in Ha; try discriminate. exists R. by apply Forall_inv in Hf.
  Qed.

  Lemma SameSorts_atoms picks n :
    SameSorts picks (replicate n (NAtom (MkAtom 0))) → ∃ Lfs, picks = NAtom <$> Lfs ∧ length Lfs = n.
  Proof.
    revert picks. induction n as [|n IH]; intros picks Hs; simpl in Hs.
    - inversion Hs. by exists [].
    - inversion Hs as [|a ? ps ? Ha Hps]; subst. destruct (IH ps Hps) as (Lfs & -> & Hl).
      destruct a as [L| |]; simpl in Ha; try discriminate. exists (L :: Lfs). simpl. by rewrite Hl.
  Qed.

  Lemma fresh_atoms_for n : ∃ Lfs, length Lfs = n ∧ FreshPicks Θ S M E r FD (NAtom <$> Lfs).
  Proof.
    destruct (fresh_picks_exist Θ S M E r FD (replicate n (NAtom (MkAtom 0)))) as (picks & Hs & Hf).
    destruct (SameSorts_atoms picks n Hs) as (Lfs & -> & Hl). by exists Lfs.
  Qed.
End fresh.

(** ** Base steps, in every enclosing context *)

Section base.
  Context {DD : Decls} {FD : list FunDecl} {Θ : Theta} {S : Store} {M : MEnv}.

  Lemma step_letval E x t v e2 : ClND e2 → ∃ r', BasicStep DD FD Θ S M E (ELet x t (EVal v) e2) Θ S M r'.
  Proof. intros H. eexists. by constructor. Qed.

  (** D-LetRegion, at a region fresh for the transition; [Θ] grows by one
      entry outside its domain. *)
  Lemma step_letregion E R τ e :
    ∃ Θ'' r', Θ ⊆ Θ'' ∧ BasicStep DD FD Θ S M E (ELetRegion R τ e) Θ'' S M r'.
  Proof.
    destruct (fresh_region_for FD Θ S M E (ELetRegion R τ e)) as [Rf HF].
    exists (<[Rf := τ]> Θ), (region_rename R Rf e). split.
    - apply insert_subseteq, not_elem_of_dom. by apply (proj2 HF Rf).
    - by constructor.
  Qed.

  (** D-LetLoc-Start: the equation is T-LetLoc-Start's own; the zero cursor
      exists under [⊢data]. *)
  Lemma step_start E L R τ e :
    WfDecl DD → Θ !! R = Some τ →
    ∃ M'' r', BasicStep DD FD Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) Θ S M'' r'.
  Proof.
    intros Hwf HR. destruct (fresh_atom_for FD Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)) as [Lf HF].
    eexists _, _. eapply D_Start; [done|apply (zero_cursor_spec τ Hwf)|exact HF].
  Qed.

  Lemma step_tags E L ρ L' K e c :
    MRes DD Θ M (MkLoc L' ρ) c →
    ∃ M'' r', BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e) Θ S M'' r'.
  Proof.
    intros Hc. destruct (fresh_atom_for FD Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e)) as [Lf HF].
    eexists _, _. by eapply D_Tags.
  Qed.

  Lemma step_after E L ρ τ' L' e c c' :
    MRes DD Θ M (MkLoc L' ρ) c → VWF DD S ρ c τ' c' →
    ∃ M'' r', BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) Θ S M'' r'.
  Proof.
    intros Hc Hw. destruct (fresh_atom_for FD Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)) as [Lf HF].
    eexists _, _. by eapply D_After.
  Qed.

  Lemma step_field E L ρ L' K j τ' L0 e c cj g :
    MRes DD Θ M (MkLoc L' ρ) c → proj c [MkKey K j] = Some cj → VWF DD S (pos_child ρ (MkKey K j)) cj τ' g →
    ∃ M'' r', BasicStep DD FD Θ S M E
      (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e) Θ S M'' r'.
  Proof.
    intros Hc Hcj Hw.
    destruct (fresh_atom_for FD Θ S M E
      (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e)) as [Lf HF].
    eexists _, _. by eapply D_Field.
  Qed.

  Lemma step_data E K l vs i CF :
    MRes DD Θ M l (CMk i CF) →
    BasicStep DD FD Θ S M E (EData K l vs) Θ (snoc S (MkAddr (loc_pos l) i) K) M (EVal (VLoc l)).
  Proof. intros Hc. by eapply D_Data. Qed.

  (** D-Case: the traversal at the scrutinee's binding gives the tag, the
      field vector and the cursor sequences (lem:vwf-inv); T-Case's coverage
      and distinctness select one clause; T-Pattern gives its arity, its
      binders' types and positions, and the distinctness of its variables
      and annotation atoms, so the substitution is formed. *)
  Lemma step_case E ls pats s c c' :
    NamesUnique DD →
    MRes DD Θ M ls c → VWF DD S (loc_pos ls) c (lty_ty s) c' → lty_loc s = ls →
    NoDup (pat_con <$> pats) → (∀ K' τs', InCtors DD (lty_ty s) K' τs' → K' ∈ pat_con <$> pats) →
    (∀ i p, pats !! i = Some p → ∃ Θ1 G1 Ω1 t1 Ω1', Rule_Pattern DD (MkPJ Θ1 s G1 Ω1 p t1 Ω1')) →
    ClND (ECase (VLoc ls) pats) →
    ∃ M'' r', BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ S M'' r'.
  Proof.
    intros Hnu Hres Hw Hls Hnd Hcov Hpat Hclnd.
    destruct (vwf_inv_data _ _ _ _ _ Hw)
      as (K & τs & d & g & f & Htag & Hctor & Hd0 & Hfac & _ & Hf0 & Hself & Hend).
    set (τ := lty_ty s). set (m := num_factored τs τ). set (n := length τs).
    fold τ m in Hfac, Hf0, Hself, Hend.
    (* the clause the tag selects *)
    pose proof (Hcov K τs Hctor) as HK. apply elem_of_list_fmap in HK as ([K' bs eκ] & HKK & Hin).
    simpl in HKK. subst K'. apply elem_of_list_lookup in Hin as [κ Hκ].
    assert (Huniq : ∀ κ' p', pats !! κ' = Some p' → pat_con p' = K → κ' = κ).
    { intros κ' p' Hp' Hc'. apply (NoDup_lookup (pat_con <$> pats) κ' κ K Hnd);
        rewrite list_lookup_fmap; [rewrite Hp'; simpl; by rewrite Hc'|by rewrite Hκ]. }
    destruct (Hpat κ _ Hκ) as (Θ1 & G1 & Ω1 & t1 & Ω1' & Hrp). simpl in Hrp.
    destruct Hrp as (Hct & _ & Hnda & Hndv & _ & Hposb).
    (* the clause's field vector is the tag's *)
    destruct (InCtors_unique _ _ _ _ _ Hnu Hctor Hct) as [_ Hτs].
    assert (Hlen : length bs = n) by (unfold n; rewrite Hτs; by rewrite length_fmap).
    destruct c as [i CF]. simpl in Htag.
    set (τf := λ j, default τ (τs !! (j - 1))).
    set (cj := λ j, default (CMk 0 ∅) (cur_sub (d (j - 1)) !! MkKey K j)).
    destruct (fresh_atoms_for FD Θ S M E (ECase (VLoc ls) pats) n) as (Lfs & HLfs & HF).
    destruct (vec_subst_Some bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n))) as [θ Hθ].
    { rewrite length_fmap. unfold case_vals, case_poss. rewrite length_zip_with, length_fmap, length_seq. lia. }
    { done. }
    eexists _, _.
    apply (D_Case DD FD Θ S M E ls pats i CF K τ τs κ bs eκ n m (n - m) d g f τf cj Lfs θ); try done;
      try exact (proj2 (proj2 (ClND_clause _ _ _ _ _ _ Hclnd Hκ))).
    - intros j Hj1 Hj2. destruct (Hfac j Hj1 Hj2) as (cj' & τj & _ & _ & Hτj & _). unfold τf. by rewrite Hτj.
    - intros j Hj1 Hj2. destruct (Hfac j Hj1 Hj2) as (cj' & τj & _ & Hcd & _). unfold cj.
      by rewrite proj_single, Hcd.
    - intros j Hj1 Hj2. destruct (Hfac j Hj1 Hj2) as (cj' & τj & _ & Hcd & Hτj & Hwj & _).
      unfold cj, τf. rewrite Hcd, Hτj. simpl. exact Hwj.
    - intros j Hj1 Hj2. by destruct (Hfac j Hj1 Hj2) as (cj' & τj & _ & _ & _ & _ & ?).
    - intros h bh Hb. split.
      + rewrite Hτs, list_lookup_fmap, Hb. done.
      + rewrite (Hposb h bh Hb). unfold case_pos. rewrite <-Hls, <-Hτs. fold τ m.
        destruct (decide (h < m)), (decide (h + 1 ≤ m)); try lia; [|done].
        unfold pos_child. do 3 f_equal. lia.
  Qed.

  (** T-FunctionDef's own conditions, read off a function judgment. *)
  Lemma fun_typing_rule Θ0 fd : Typing DD FD (JFun (MkFJ Θ0 fd)) → ∃ Nb, Rule_FunDef DD Nb (MkFJ Θ0 fd).
  Proof. inversion 1 as [| | | | | | | | | | | | Θ2 fd2 Nb A0 N0 Hrule _ _ _ |]; subst. by exists Nb. Qed.

  (** D-App from the premises it reads: the declaration [Function(f)]
      names (a definite description, not a deterministic lookup), the
      scheme form, the arities, the sharing condition, and that
      declaration's T-FunctionDef conditions. *)
  Lemma step_app_core E f locs args ts xs ef :
    FunctionLookup FD f ts xs ef → SchemeForm ts →
    length args = length (sch_args ts) → length locs = length args + 1 →
    (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
       locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
    (∀ fd, fd ∈ FD → ∃ Nb, Rule_FunDef DD Nb (MkFJ Θ fd)) →
    ClND ef →
    ∃ r', BasicStep DD FD Θ S M E (EApp f locs args) Θ S M r'.
  Proof.
    intros Hlook Hform Hlen Hlenl Hshare Hfun Hclnd.
    pose proof Hlook as (fd & Hfd & Hname & Hts & Hxs & Hef & Huq).
    destruct (Hfun fd Hfd) as (Nb & Hrule). destruct Hrule as (_ & Hlenp & Hndq & Hndp & _).
    rewrite Hts in Hlenp, Hndq. rewrite Hxs in Hlenp, Hndp.
    destruct (fresh_picks_exist Θ S M E (EApp f locs args) FD (expr_binders ef)) as (sup & Hss & HF).
    destruct (proj2 (freshen_defined sup ef) Hss) as [e1 He1].
    destruct (vec_subst_Some xs args) as [θ Hθ]; [lia|done|].
    destruct ts as [quant sargs res] eqn:Hts'. simpl in *.
    eexists. apply (D_App DD FD Θ S M E f locs args ts xs ef quant sargs res sup e1 θ); subst ts; try done; try lia.
    apply dapp_sigma_wf; simpl; [|done|done]. destruct Hform as (Hq & _). simpl in Hq. lia.
  Qed.

  (** D-App at a T-App instance, the function judgments supplied by
      step-readiness. *)
  Lemma step_app E Θ0 G Ω f locs args τ̂ Ω' ts xs ef :
    Rule_App DD FD ts xs ef (MkEJ Θ0 G Ω (EApp f locs args) τ̂ Ω') →
    (∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ fd))) →
    ∃ r', BasicStep DD FD Θ S M E (EApp f locs args) Θ S M r'.
  Proof.
    destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
    intros (Hlook & Hform & Hlen & Hlenl & Hshare & _) Hfun.
    apply (step_app_core E f locs args ts xs ef); try done.
    - intros fd Hfd. by apply fun_typing_rule, Hfun.
    - destruct Hlook as (fd & Hfd & _ & _ & _ & <- & _). exact (proj2 (proj2 (fundef_nodup DD FD Θ fd (Hfun fd Hfd)))).
  Qed.
End base.

(** ** Field chains *)

Section chains.
  Context {DD : Decls} {Θ : Theta}.

  (** Along a recorded field chain from [l₀] to [l'] for [K]'s [j]-th
      field, [M(l')] and [M(l₀)] hold the same entry at [(K, j)]: each link
      [k < j] replaces its own key [(K, k)] alone. The two cursors need not
      be equal. *)
  Theorem field_chain_entry S C M l0 K jj l' c :
    CReal DD Θ S C M → MAtomsUnique M → FieldChain DD C l0 K jj l' → MRes DD Θ M l' c →
    ∃ d0, MRes DD Θ M l0 d0 ∧ cur_sub c !! MkKey K jj = cur_sub d0 !! MkKey K jj.
  Proof.
    intros Hcr Hu (Hj & Hpos & Ls & HlenL & H0 & Hlast & Hlinks) Hc.
    assert (Hstep : ∀ n, n ≤ jj - 1 →
      ∃ a d, Ls !! (jj - 1 - n) = Some a ∧ MRes DD Θ M (MkLoc a (loc_pos l0)) d ∧
        cur_sub d !! MkKey K jj = cur_sub c !! MkKey K jj).
    { induction n as [|n IH]; intros Hn.
      - exists (loc_atom l'), c. rewrite Nat.sub_0_r. split_and!; [done| |done].
        destruct l' as [La ρa]. simpl in *. by rewrite <-Hpos.
      - destruct (IH ltac:(lia)) as (a & d & Ha & Hd & Hent).
        set (k := jj - 1 - n). assert (Hk1 : 1 ≤ k) by (unfold k; lia). assert (Hkj : k ≤ jj - 1) by (unfold k; lia).
        destruct (Hlinks k Hk1 Hkj) as (ak & ak1 & τk & Hak & Hak1 & _ & HC).
        fold k in Ha. rewrite Ha in Hak. injection Hak as <-.
        pose proof (Hcr _ _ HC) as Hr.
        inversion Hr as [| | |l1 K1 j1 t1 c1 c1' cj g Hp H1 H1' Hcj Hw Ec].
        pose proof (MRes_functional _ _ _ _ Hu H1 Hd) as Heq.
        exists ak1, c1'. split_and!; [by replace (jj - 1 - Datatypes.S n) with (k - 1) by (unfold k; lia)|done|].
        rewrite <-Hent, <-Heq, Ec, replace_lookup_ne; [done|]. intros [= ?]. lia. }
    destruct (Hstep (jj - 1) ltac:(lia)) as (a & d & Ha & Hd & Hent).
    rewrite Nat.sub_diag, H0 in Ha. injection Ha as <-. exists d. destruct l0. split; [done|by rewrite Hent].
  Qed.
End chains.

(** ** The appended log *)

Lemma data_step_log {DD Θ} S M N l i CF K :
  WLog (AllocPos DD Θ M) S → MAtomsUnique M → Nursery DD Θ S M N → l ∈ N → MRes DD Θ M l (CMk i CF) →
  WLog (AllocPos DD Θ M) (snoc S (MkAddr (loc_pos l) i) K).
Proof.
  intros Hlog Hu Hn Hl Hc. apply WLog_snoc. split_and!; [done| |].
  - simpl. exists (loc_atom l), (CMk i CF). by destruct l.
  - destruct (Hn l Hl) as (c' & Hc' & Hun). rewrite (MRes_functional _ _ _ _ Hu Hc' Hc) in Hun.
    simpl in Hun. intros Ha. apply Hun. by apply written_at_spec.
Qed.

(** ** Progress *)

Section progress.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv}.

  (** The redex steps in every enclosing context. *)
  Definition StepsEverywhere (E0 : Ctx) (r : Expr) : Prop :=
    ∀ Eo, ∃ Θ'' S'' M'' r', Θ ⊆ Θ'' ∧ BasicStep DD FD Θ S M (ctx_comp Eo E0) r Θ'' S'' M'' r'.

  Local Lemma hole_steps r :
    (∀ E, ∃ Θ'' S'' M'' r', Θ ⊆ Θ'' ∧ BasicStep DD FD Θ S M E r Θ'' S'' M'' r') → StepsEverywhere CHole r.
  Proof. intros H Eo. rewrite ctx_comp_hole_r. apply H. Qed.

  Theorem progress_gen t : TValid DD FD t →
    ∀ G Ω e τ̂ Ω', tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') → StepReadyAt DD FD b Θ S M G Ω e →
    (∃ l, e = EVal (VLoc l)) ∨ ∃ E0 r, e = fill E0 r ∧ StepsEverywhere E0 r.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv G Ω e τ̂ Ω' Hc Hr.
    pose proof Hr as (HG & Hwf & Hfun & Hlog & Hcomp & Hcr & Hnur & Hadq & [Hty Hu]).
    destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. simpl in HG, Hcomp, Hcr, Hnur. subst Γ.
    assert (Hclnd : ClND e).
    { apply (expr_clnd DD FD Θ (MkTyCtx ∅ Σ C) (MkAlCtx A N U) e τ̂ (MkAlCtx A' N' U')).
      apply (proj2 (Typing_iff_tree _)). eexists. split; [exact Hv|exact Hc]. }
    destruct e as [[x|l]|f locs args|K l args|x t1 e1 e2|l le e0|R τa e0|v pats].
    - (* T-Var: the empty variable environment *)
      exfalso. destruct (tinv_var _ _ _ _ _ _ _ Hv Hc) as [_ (Hx & _)]. by rewrite lookup_empty in Hx.
    - (* T-Concrete-Loc: a value *)
      by left; exists l.
    - (* T-App *)
      right. exists CHole, (EApp f locs args). split; [done|]. apply hole_steps. intros E.
      destruct (tinv_app _ _ _ _ _ _ _ _ _ Hv Hc) as (ts & xs & ef & ks' & _ & Hrule & _).
      destruct (step_app (Θ := Θ) (S := S) (M := M) E _ _ _ _ _ _ _ _ ts xs ef Hrule Hfun) as [r' Hs].
      by exists Θ, S, M, r'.
    - (* T-DataConstructor: the nursery resolves the destination *)
      right. exists CHole, (EData K l args). split; [done|]. apply hole_steps. intros E.
      destruct (tinv_data _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & Ls & Ls' & ks' & _ & Hrule & _).
      simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HlN & _).
      destruct (Hnur l HlN) as ([i CF] & Hres & _).
      exists Θ, (snoc S (MkAddr (loc_pos l) i) K), M, (EVal (VLoc l)). split; [done|]. by apply (step_data E K l args i CF).
    - (* T-Let *)
      right. destruct (tinv_let _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (mid & k0 & k1 & Heq & Hv0 & _ & H0 & _).
      injection Heq as _ ->.
      assert (Hval : (∃ v, e1 = EVal v) ∨ ¬ ∃ v, e1 = EVal v)
        by (destruct e1; [left; by eexists|right; intros [? ?]; discriminate..]).
      destruct Hval as [[v ->]|Hnv].
      { exists CHole, (ELet x t1 (EVal v) e2). split; [done|]. apply hole_steps. intros E.
        destruct (step_letval (DD := DD) (FD := FD) (Θ := Θ) (S := S) (M := M) E x t1 v e2
          (proj2 (ClND_let _ _ _ _ Hclnd))) as [r' Hs].
        by exists Θ, S, M, r'. }
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & <- & HA0 & <- & <- & _).
      assert (Hr0 : StepReadyAt DD FD b Θ S M (MkTyCtx ∅ Σ C) (MkAlCtx A0 N U) e1).
      { apply (StepReadyAt_proper _ (MkAlCtx A N U)); [split_and!; simpl; [by symmetry|done|done]|].
        by apply (StepReadyAt_fill _ _ (CLet x t1 CHole e2)). }
      pose proof (Forall_inv IH) as IH0.
      destruct (IH0 Hv0 _ _ _ _ _ E0 Hr0) as [[l ->]|(E1 & r & -> & Hst)]; [exfalso; apply Hnv; by eexists|].
      exists (CLet x t1 E1 e2), r. split; [done|]. intros Eo.
      destruct (Hst (ctx_comp Eo (CLet x t1 CHole e2))) as (Θ'' & S'' & M'' & r' & Hsub & Hs).
      rewrite ctx_comp_assoc in Hs. simpl in Hs. by exists Θ'', S'', M'', r'.
    - (* the four letloc rules *)
      right. exists CHole, (ELetLoc l le e0). split; [done|]. apply hole_steps. intros E.
      destruct le as [R τ|l' K|t'|l' K jj t0].
      + (* T-LetLoc-Start *)
        destruct (tinv_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & _ & Hrule & _).
        destruct Hrule as (Hpos & _ & HR & _). destruct l as [L ρ]. simpl in Hpos. subst ρ.
        destruct (step_start (DD := DD) (FD := FD) (S := S) (M := M) E L R τ e0 Hwf HR) as (M'' & r' & Hs).
        by exists Θ, S, M'', r'.
      + (* T-LetLoc-Advance-Tags: the nursery resolves the argument *)
        destruct (tinv_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & L0 & k & _ & Hrule & _).
        destruct Hrule as (Hpos & _ & Hl'N & _). destruct (Hnur l' Hl'N) as (c & Hres & _).
        destruct l as [L ρ], l' as [L' ρ']. simpl in Hpos. subst ρ'.
        destruct (step_tags (DD := DD) (FD := FD) (S := S) E L ρ L' K e0 c Hres) as (M'' & r' & Hs).
        by exists Θ, S, M'', r'.
      + (* T-LetLoc-After: completeness at the argument, in Σ *)
        destruct (tinv_after _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & _ & Hrule & _).
        destruct Hrule as (Hpos & _ & HΣ & HTy & _).
        destruct (Hcomp _ HΣ) as (c & Hres & τ0 & c' & HT0 & Hw).
        rewrite (TyAt_functional (DD := DD) (Θ := Θ) _ _ _ HT0 (eq_ind_r (λ ρ, TyAt DD Θ ρ (lty_ty t')) HTy Hpos)) in Hw.
        destruct l as [L ρ], t' as [τ' [L' ρ']]. simpl in *. subst ρ'.
        destruct (step_after (DD := DD) (FD := FD) (S := S) E L ρ τ' L' e0 c c' Hres Hw) as (M'' & r' & Hs).
        by exists Θ, S, M'', r'.
      + (* T-LetLoc-Advance-Field *)
        destruct (tinv_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & _ & Hrule & _).
        destruct Hrule as (Hpos & Hpos0 & _ & Hl'N & HΣ0 & _ & Htof & Hchain & _).
        destruct (Hnur l' Hl'N) as (c & Hres & _).
        destruct (field_chain_entry S C M _ K jj l' c Hcr Hu Hchain Hres) as (d0 & Hd0 & Hent).
        destruct (Hcomp _ HΣ0) as (c0 & Hres0 & τ0 & c0' & HT0 & Hw0).
        destruct l as [L [R π]], l' as [L' ρ'], t0 as [τ' [L0 ρ0]]. simpl in *. subst ρ' ρ0.
        destruct HT0 as (τR & HR & HTa). simpl in HR, HTa.
        apply TypeAt_app_inv in HTa as (τρ & Hρ & Hκ).
        destruct (MRes_proj (DD := DD) (Θ := Θ) M L0 R π d0 τR τρ [MkKey K jj] Hty Hd0 HR Hρ
          (TypeAt_PathOf _ _ _ Hκ)) as (c2 & Hc2 & Hres2).
        rewrite (MRes_functional _ _ _ _ Hu Hres2 Hres0) in Hc2.
        assert (Hcj : proj c [MkKey K jj] = Some c0) by (rewrite proj_single, Hent, <-proj_single; done).
        apply TypeAt_cons_inv in Hκ as (_ & τj & Htj & Hnil). apply TypeAt_nil_inv in Hnil. subst τ0.
        simpl in Htj. rewrite (TypeOfField_functional _ _ _ _ Htj Htof) in Hw0.
        destruct (step_field (DD := DD) (FD := FD) (S := S) E L (MkPos R π) L' K jj τ' L0 e0 c c0 c0' Hres Hcj Hw0)
          as (M'' & r' & Hs).
        by exists Θ, S, M'', r'.
    - (* T-LetRegion *)
      right. exists CHole, (ELetRegion R τa e0). split; [done|]. apply hole_steps. intros E.
      destruct (step_letregion (DD := DD) (FD := FD) (S := S) (M := M) (Θ := Θ) E R τa e0) as (Θ'' & r' & Hsub & Hs).
      by exists Θ'', S, M, r'.
    - (* T-Case: the scrutinee is a location, by the empty Γ *)
      right. exists CHole, (ECase v pats). split; [done|]. apply hole_steps. intros E.
      destruct (tinv_case _ _ _ _ _ _ _ _ Hv Hc) as (s & ks' & Heq & Hrule & Hlenc & (k0 & Hk0 & Hv0 & H0) & Hcl).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & <- & _ & <- & <- & _).
      destruct v as [x|ls].
      { exfalso. destruct (tinv_var _ _ _ _ _ _ _ Hv0 E0) as [_ (Hx & _)]. by rewrite lookup_empty in Hx. }
      destruct (tinv_concloc _ _ _ _ _ _ _ Hv0 E0) as [_ (Hls & HlsΣ & HT & _)].
      destruct (Hcomp _ HlsΣ) as (c & Hres & τ0 & c' & HT0 & Hw).
      rewrite (TyAt_functional (DD := DD) (Θ := Θ) _ _ _ HT0 HT) in Hw.
      destruct Hrule as (Hnd & Hcov).
      assert (Hpat : ∀ i p, pats !! i = Some p → ∃ Θ1 G1 Ω1 t1 Ω1', Rule_Pattern DD (MkPJ Θ1 s G1 Ω1 p t1 Ω1')).
      { intros i p Hp. injection Heq as _ ->.
        destruct (lookup_lt_is_Some_2 ks' (Datatypes.S i)) as [k Hk].
        { apply lookup_lt_Some in Hp. lia. }
        destruct (Hcl i p k Hp Hk) as [Hvk Hpp]. apply PatPrem_inv in Hpp as (G1 & A1 & N1 & U1 & O1 & E1 & _).
        destruct G1 as [Γ1 Σ1 C1], p as [Kp bs ep].
        destruct (tinv_pattern _ _ _ _ _ _ _ _ _ _ _ _ Hvk E1) as (k' & _ & Hrp & _).
        by eexists _, _, _, _, _. }
      destruct (step_case (DD := DD) (FD := FD) (Θ := Θ) (S := S) (M := M) E ls pats s c c'
        (wf_names_unique _ Hwf) Hres Hw Hls Hnd Hcov Hpat Hclnd) as (M'' & r' & Hs).
      by exists Θ, S, M'', r'.
  Qed.

  (** lem:progress-core: a step-ready derivation's subject is a value, or
      the configuration steps, [Θ] extended. *)
  Theorem lem_progress_core t G Ω e τ l Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e (MkLTy τ l) Ω') → StepReadyAt DD FD b Θ S M G Ω e →
    (∃ v, e = EVal v) ∨ ∃ Θ'' S'' M'' e'', Θ ⊆ Θ'' ∧ Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'').
  Proof.
    intros Hv Hc Hr. destruct (progress_gen t Hv G Ω e _ Ω' Hc Hr) as [[l' ->]|(E0 & r & -> & Hst)].
    - left. by eexists.
    - right. destruct (Hst CHole) as (Θ'' & S'' & M'' & r' & Hsub & Hs). simpl in Hs.
      exists Θ'', S'', M'', (fill E0 r'). split; [done|]. by constructor.
  Qed.

  (** The same at a derivation that is step-ready ([StepReady]). *)
  Corollary lem_progress_core_ready t :
    StepReady DD FD b Θ S M t →
    ∃ G Ω e τ̂ Ω', tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') ∧
      ((∃ v, e = EVal v) ∨ ∃ Θ'' S'' M'' e'', Θ ⊆ Θ'' ∧ Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'')).
  Proof.
    intros (Hv & G & Ω & e & τ & l & Ω' & Hc & Hr). exists G, Ω, e, (MkLTy τ l), Ω'. split; [done|].
    by eapply lem_progress_core.
  Qed.

  (** thm:progress. *)
  Theorem thm_progress e τ :
    CfgWF DD FD b Θ S M e τ →
    (∃ v, e = EVal v) ∨ ∃ Θ'' S'' M'' e'', Θ ⊆ Θ'' ∧ Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'').
  Proof.
    intros Hw. destruct (step_ready_cfgwf e τ Hw) as (t & G & Ω & l & Ω' & Hc & [Hv _] & Hr).
    by eapply lem_progress_core.
  Qed.

  (** At a well-formed configuration a value is a location value: no
      variable is typed under the empty variable environment. *)
  Corollary thm_progress_loc e τ :
    CfgWF DD FD b Θ S M e τ →
    (∃ l, e = EVal (VLoc l)) ∨ ∃ Θ'' S'' M'' e'', Θ ⊆ Θ'' ∧ Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'').
  Proof.
    intros Hw. destruct (step_ready_cfgwf e τ Hw) as (t & G & Ω & l & Ω' & Hc & [Hv _] & Hr).
    destruct (progress_gen t Hv G Ω e _ Ω' Hc Hr) as [Hl|(E0 & r & -> & Hst)]; [by left|].
    right. destruct (Hst CHole) as (Θ'' & S'' & M'' & r' & Hsub & Hs). simpl in Hs.
    exists Θ'', S'', M'', (fill E0 r'). split; [done|]. by constructor.
  Qed.
End progress.
