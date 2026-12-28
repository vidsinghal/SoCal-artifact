(** * D-LetRegion: the step's data, the renaming bridge, and the region action

    Lean [Results/PreservationLR.lean] ([lrA], [RegRen], [SinglyBound.letRegion],
    [Expr.adeq_regRen]).

    The operational reduct is the lexical [region_rename R R_f e]
    ([SoCal.Prepare]): an inner binder of [R] would shadow. The pending
    author decision between the lexical and the textual readings is not
    resolved here. The derivation transformation is lem:subst-reg's textual
    [rg_expr (rrepl R R_f)] ([SoCal.Results.SubstReg]). The two agree on
    [e] when no binder of [e] binds [R] ([region_rename_textual]). That
    binder exclusion is derived from the source's binder discipline at the
    redex: [R] is the redex's own binder, so it is no binder of [e]
    ([lr_binder_free]). A bare [start R] in [e] is renamed by both readings,
    and so is every free occurrence, nested unrelated [letregion]s
    included.

    - [lr_ren]: the region action [ρ = R ↦ R_f] on located-type sets,
      constraint environments, allocation environments and located types,
      as the existing operations [rg_locset], [rg_cenv], [rg_aenv]
      ([kimg], collisions explicit) and [rg_lty] at [rrepl R R_f].
    - [lr_sd], [LetRegionStepOf]: D-LetRegion's step data and their
      relation to the actual step, [Q_B = {R_f}]; the step's [Θ''] fixes
      [R_f] ([LetRegionStepOf_unique]). The reduct alone does not when [R]
      does not occur in [e]. The relation records only [R_f ∉ dom Θ]; the
      step's full freshness ([FreshForTransition]) is carried beside it, at
      the same [R_f] ([LetRegionStepOf_step], [lem_preservation_lr]).
    - [lrA]: the source's [A''], [A[R_f ↦ φ]] when [R] occurs in [e], [A]
      otherwise.
    - The action fixes every component that does not name [R]
      ([rg_*_fix]), and at a component that does not name [R_f] it is the
      transposition's ([rg_aenv_swp]).
    - [ScopeDisc_rg], [ExprAdq_rg]: scope discipline and term adequacy
      move along a region map injective on the term's names, from one
      region typing environment to another typing each image as the first
      types its source. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Rename Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Package
  KeyImage Results.KeyImage RegionMap Results.RegionMap Results.RegionEquiv Results.SubstFresh Results.BinderScope.

(** ** The step's data *)

(** [ρ = R ↦ R_f], read on each component by the existing region action. *)
Definition lr_ren (R Rf : Region) : Renaming :=
  MkRen (rg_locset (rrepl R Rf)) (rg_cenv (rrepl R Rf)) (rg_aenv (rrepl R Rf)) (rg_lty (rrepl R Rf)).

(** The renaming [ρ], [Q_B = {R_f}], no output location, no key bound, no
    atom and the region [R_f] freshened, no write, the row [N'' = N]. *)
Definition lr_sd (R Rf : Region) : StepData := MkSD (lr_ren R Rf) [Rf] None None [] [Rf] None PR_Same.

(** The step data of a D-LetRegion contraction from [Θ] to [Θ'] of [r] to
    [r']: [r = letregion R : τ in e], [R_f] the region the step adds to
    [Θ], [r'] the lexical renaming. *)
Definition LetRegionStepOf (Θ Θ' : Theta) (r r' : Expr) (sd : StepData) : Prop :=
  ∃ R τ e Rf, r = ELetRegion R τ e ∧ Θ !! Rf = None ∧ Θ' = <[Rf := τ]> Θ ∧ r' = region_rename R Rf e ∧
    sd = lr_sd R Rf.

Lemma LetRegionStepOf_step DD FD Θ S M E R τ e Θ' S' M' r' :
  BasicStep DD FD Θ S M E (ELetRegion R τ e) Θ' S' M' r' →
  ∃ Rf, FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf) ∧ Θ' = <[Rf := τ]> Θ ∧ S' = S ∧ M' = M ∧
    r' = region_rename R Rf e ∧ LetRegionStepOf Θ Θ' (ELetRegion R τ e) r' (lr_sd R Rf).
Proof.
  intros (Rf & Hf & -> & -> & -> & ->)%inv_letregion. exists Rf. split_and!; try done.
  exists R, τ, e, Rf. split_and!; try done. apply not_elem_of_dom. by apply (proj2 Hf).
Qed.

(** The step's [Θ''] determines [R_f], and so the data. *)
Lemma LetRegionStepOf_unique Θ Θ' r r' sd1 sd2 :
  LetRegionStepOf Θ Θ' r r' sd1 → LetRegionStepOf Θ Θ' r r' sd2 → sd1 = sd2.
Proof.
  intros (R & τ & e & Rf & -> & H1 & -> & _ & ->) (R' & τ' & e' & Rf' & [= <- <- <-] & H2 & HΘ & _ & ->).
  destruct (decide (Rf = Rf')) as [<-|Hne]; [done|].
  assert (H : <[Rf := τ]> Θ !! Rf = <[Rf' := τ]> Θ !! Rf) by (by rewrite HΘ).
  rewrite lookup_insert, lookup_insert_ne in H by done. congruence.
Qed.

(** ** The input allocation environment *)

Definition lrA (A : AEnv) (R Rf : Region) (e : Expr) : AEnv :=
  if decide (NRegion R ∈ expr_names e) then <[Rf := Unstarted]> A else A.

(** ** The lexical and the textual renaming *)

(** The redex's own binder is no binder of its body. *)
Lemma lr_binder_free R τ e FD Lb Rb : SinglyBoundAgainst (ELetRegion R τ e) FD Lb Rb → NRegion R ∉ expr_binders e.
Proof.
  intros (_ & Hr & _ & _) Hb. unfold sb_regions in Hr. simpl in Hr. apply NoDup_cons in Hr as [Hn _].
  apply Hn, elem_of_app. left. by apply elem_of_regions_of.
Qed.

Theorem lr_textual R τ e Rf FD Lb Rb :
  SinglyBoundAgainst (ELetRegion R τ e) FD Lb Rb → region_rename R Rf e = rg_expr (rrepl R Rf) e.
Proof. intros H. by apply region_rename_textual, (lr_binder_free R τ e FD Lb Rb). Qed.

(** ** The region action fixes what does not name [R] *)

Local Lemma fmap_id_pt {X} (f : X → X) (l : list X) : (∀ x, x ∈ l → f x = x) → f <$> l = l.
Proof.
  induction l as [|x l IH]; [done|]. intros H. rewrite fmap_cons, H by (by left). rewrite IH; [done|].
  intros y Hy. apply H. by right.
Qed.

Local Lemma map_id_pt {X} (f : X → X) (l : list X) : (∀ x, x ∈ l → f x = x) → List.map f l = l.
Proof.
  induction l as [|x l IH]; [done|]. intros H. cbn [List.map]. rewrite H by (by left). rewrite IH; [done|].
  intros y Hy. apply H. by right.
Qed.

Lemma rg_val_id v : rg_val (λ R, R) v = v.
Proof. destruct v; simpl; by rewrite ?rg_loc_id. Qed.

Lemma rg_expr_id : (∀ e, rg_expr (λ R, R) e = e) ∧ (∀ p, rg_pat (λ R, R) p = p).
Proof.
  apply (Expr_mutind (λ e, rg_expr (λ R, R) e = e) (λ p, rg_pat (λ R, R) p = p)); cbn [rg_expr rg_pat].
  - intros v. by rewrite rg_val_id.
  - intros f locs args. rewrite !fmap_id_pt; [done| |]; intros x _; [apply rg_val_id|apply rg_loc_id].
  - intros K l args. rewrite rg_loc_id, fmap_id_pt; [done|]. intros x _. apply rg_val_id.
  - intros x t e1 e2 -> ->. by rewrite rg_lty_id.
  - intros l le e ->. by rewrite rg_loc_id, rg_le_id.
  - intros R τ e ->. done.
  - intros v pats IH. rewrite rg_val_id. f_equal. induction IH as [|p ps Hp _ IHps]; simpl; [done|]. by rewrite Hp, IHps.
  - intros K bs e ->. rewrite fmap_id_pt; [done|]. intros [x t] _. unfold rg_binder. simpl. by rewrite rg_lty_id.
Qed.

Section fix_R.
  Context (R Rf : Region).
  Local Notation h := (rrepl R Rf).

  Lemma rrepl_off R' : R' ≠ R → h R' = R'.
  Proof. apply rrepl_other. Qed.

  Lemma rg_name_fix n : n ≠ NRegion R → rg_name h n = n.
  Proof. destruct n as [|R'|]; simpl; intros Hn; [done| |done]. rewrite rrepl_off; [done|]. by intros ->. Qed.

  Lemma rg_expr_fix e : NRegion R ∉ expr_names e → rg_expr h e = e.
  Proof.
    intros H. rewrite (rg_expr_agree h (λ R, R)); [apply rg_expr_id|]. intros R' HR'. apply rrepl_off. by intros ->.
  Qed.

  Lemma rg_lty_fix t : NRegion R ∉ lty_names t → rg_lty h t = t.
  Proof.
    intros H. rewrite (rg_lty_agree h (λ R, R)); [apply rg_lty_id|]. intros R' HR'. apply rrepl_off. by intros ->.
  Qed.

  Lemma rg_loc_fix l : pos_region (loc_pos l) ≠ R → rg_loc h l = l.
  Proof. intros H. destruct l as [a [R' π]]. unfold rg_loc, rg_pos. simpl in *. by rewrite rrepl_off. Qed.

  Lemma rg_locset_fix X : NRegion R ∉ locset_names X → rg_locset h X = X.
  Proof.
    intros H. rewrite (rg_locset_agree h (λ R, R)); [apply rg_locset_id|]. intros R' HR'. apply rrepl_off. by intros ->.
  Qed.

  Lemma rg_cenv_fix C : NRegion R ∉ cenv_names C → rg_cenv h C = C.
  Proof.
    intros H. rewrite (rg_cenv_agree h (λ R, R)); [apply rg_cenv_id|]. intros R' HR'. apply rrepl_off. by intros ->.
  Qed.

  Lemma rg_aenv_fix A : ¬ AEnvOcc A (NRegion R) → rg_aenv h A = A.
  Proof.
    intros H. rewrite (rg_aenv_agree h (λ R, R)); [apply rg_aenv_id|]. intros R' HR'. apply rrepl_off. by intros ->.
  Qed.

  Lemma rg_tyctx_fix G : ¬ StaticOcc G (MkAlCtx ∅ ∅ ∅) (NRegion R) → rg_tyctx h G = G.
  Proof.
    intros H. rewrite (rg_tyctx_agree h (λ R, R)); [apply rg_tyctx_id|]. intros R' HR'. apply rrepl_off. by intros ->.
  Qed.

  (** At an allocation environment with no key [R_f], the action is the
      transposition's. *)
  Lemma rg_aenv_swp A : A !! Rf = None → rg_aenv h A = rg_aenv (rswp R Rf) A.
  Proof.
    intros H. apply rg_aenv_agree. intros R' (R'' & s & HR'' & [[= <-]|Hs]);
      [|destruct s as [|f]; [done|destruct Hs as (π & L & _ & ?); discriminate]].
    apply rrepl_rswp. intros ->. congruence.
  Qed.

  (** Lookups at the transposition. *)
  Lemma rg_aenv_swp_Rf A : rg_aenv (rswp R Rf) A !! Rf = A !! R.
  Proof.
    rewrite <-(rg_aenv_bij (σ := rswp R Rf) A R). f_equal. unfold rswp. by rewrite decide_True.
  Qed.

  Lemma rg_aenv_swp_R A : rg_aenv (rswp R Rf) A !! R = A !! Rf.
  Proof.
    rewrite <-(rg_aenv_bij (σ := rswp R Rf) A Rf). f_equal. unfold rswp.
    destruct (decide (Rf = R)) as [->|]; [done|]. by rewrite decide_True.
  Qed.

  Lemma rg_aenv_swp_other A R' : R' ≠ R → R' ≠ Rf → rg_aenv (rswp R Rf) A !! R' = A !! R'.
  Proof.
    intros H1 H2. rewrite <-(rg_aenv_bij (σ := rswp R Rf) A R'). f_equal. unfold rswp.
    by rewrite !decide_False.
  Qed.

  (** Names under the action. *)
  Lemma rg_name_in n (l : list Name) :
    n ∈ rg_name h <$> l → (n ∈ l ∧ n ≠ NRegion R) ∨ (n = NRegion Rf ∧ NRegion R ∈ l).
  Proof.
    intros (m & -> & Hm)%elem_of_list_fmap. destruct m as [|R'|]; simpl; [left; by split| |left; by split].
    destruct (decide (R' = R)) as [->|Hne].
    - right. by rewrite rrepl_self.
    - left. rewrite rrepl_off by done. split; [done|congruence].
  Qed.

  Lemma rg_name_mem m (l : list Name) : m ∈ l → rg_name h m ∈ rg_name h <$> l.
  Proof. intros H. by apply elem_of_list_fmap_1. Qed.
End fix_R.

(** ** Names and binders under a region map *)

Section names.
  Context (h : Region → Region).

  Lemma lty_names_map t : lty_names (rg_lty h t) = rg_name h <$> lty_names t.
  Proof. done. Qed.
  Lemma loc_names_map l : loc_names (rg_loc h l) = rg_name h <$> loc_names l.
  Proof. done. Qed.
  Lemma le_names_map le : locexpr_names (rg_le h le) = rg_name h <$> locexpr_names le.
  Proof. by destruct le. Qed.
  Lemma val_names_map v : val_names (rg_val h v) = rg_name h <$> val_names v.
  Proof. by destruct v. Qed.

  Local Lemma mjoin_names {X} (nm nm' : X → list Name) (k : X → X) (l : list X) :
    (∀ x, nm' (k x) = rg_name h <$> nm x) → mjoin (nm' <$> (k <$> l)) = rg_name h <$> mjoin (nm <$> l).
  Proof.
    intros H. induction l as [|x l IH]; [done|]. rewrite !fmap_cons. simpl. rewrite fmap_app, IH, H. done.
  Qed.

  Local Lemma mjoin_map_names {X} (nm nm' : X → list Name) (k : X → X) (l : list X) :
    Forall (λ x, nm' (k x) = rg_name h <$> nm x) l →
    mjoin (List.map nm' (List.map k l)) = rg_name h <$> mjoin (List.map nm l).
  Proof. induction 1 as [|x l Hx _ IH]; [done|]. simpl. by rewrite fmap_app, IH, Hx. Qed.

  Theorem names_map :
    (∀ e, expr_names (rg_expr h e) = rg_name h <$> expr_names e) ∧
    (∀ p, pat_names (rg_pat h p) = rg_name h <$> pat_names p).
  Proof.
    apply (Expr_mutind (λ e, expr_names (rg_expr h e) = rg_name h <$> expr_names e)
                       (λ p, pat_names (rg_pat h p) = rg_name h <$> pat_names p)); cbn [rg_expr rg_pat expr_names pat_names].
    - intros v. apply val_names_map.
    - intros f locs args. rewrite fmap_cons, fmap_app. f_equal. f_equal; apply mjoin_names; intros; [done|apply val_names_map].
    - intros K l args. rewrite fmap_app. f_equal. apply mjoin_names. intros. apply val_names_map.
    - intros x t e1 e2 H1 H2. by rewrite fmap_cons, !fmap_app, H1, H2.
    - intros l le e H. by rewrite !fmap_app, le_names_map, H.
    - intros R τ e H. by rewrite fmap_cons, H.
    - intros v pats IH. rewrite fmap_app, val_names_map. f_equal. apply mjoin_map_names.
      eapply Forall_impl; [exact IH|]. done.
    - intros K bs e H. rewrite fmap_app, H. f_equal. apply mjoin_names. intros [x t]. done.
  Qed.

  Theorem binders_map :
    (∀ e, expr_binders (rg_expr h e) = rg_name h <$> expr_binders e) ∧
    (∀ p, pat_binders_names (rg_pat h p) = rg_name h <$> pat_binders_names p).
  Proof.
    apply (Expr_mutind (λ e, expr_binders (rg_expr h e) = rg_name h <$> expr_binders e)
                       (λ p, pat_binders_names (rg_pat h p) = rg_name h <$> pat_binders_names p));
      cbn [rg_expr rg_pat expr_binders pat_binders_names].
    - done.
    - done.
    - done.
    - intros x t e1 e2 H1 H2. by rewrite fmap_cons, fmap_app, H1, H2.
    - intros l le e H. by rewrite fmap_cons, H.
    - intros R τ e H. by rewrite fmap_cons, H.
    - intros v pats IH. apply mjoin_map_names. eapply Forall_impl; [exact IH|]. done.
    - intros K bs e H. rewrite fmap_app, H. f_equal. apply mjoin_names. intros [x t]. done.
  Qed.

  Lemma sort_rg_name n : sort_of (rg_name h n) = sort_of n.
  Proof. by destruct n. Qed.

  (** [h] identifies no two names of [ns]. *)
  Definition NInj (ns : list Name) : Prop := ∀ n m, n ∈ ns → m ∈ ns → rg_name h n = rg_name h m → n = m.

  Lemma NInj_sub ns ms : NInj ms → ns ⊆ ms → NInj ns.
  Proof. intros H Hs n m Hn Hm. apply H; by apply Hs. Qed.

  Lemma ar_map n l : n ∈ ar (rg_name h <$> l) → ∃ m, m ∈ ar l ∧ n = rg_name h m.
  Proof.
    intros (Hn & Hs)%scope_elem_of_ar. apply elem_of_list_fmap in Hn as (m & -> & Hm). exists m.
    split; [|done]. apply scope_elem_of_ar. split; [done|]. by rewrite sort_rg_name in Hs.
  Qed.

  (** A name [n] of [ns] outside [ms] has no image among [ms]'s. *)
  Lemma rg_name_out ns ms n : NInj (ns ++ ms) → n ∈ ns → n ∉ ms → rg_name h n ∉ rg_name h <$> ms.
  Proof.
    intros Hi Hn Hnm (m & Hm & Hmm)%elem_of_list_fmap. apply Hnm.
    rewrite (Hi n m); [done|set_solver|set_solver|done].
  Qed.

  Lemma atom_rg_name a (l : list Name) : NAtom a ∈ rg_name h <$> l → NAtom a ∈ l.
  Proof. intros (m & Hm & Hl)%elem_of_list_fmap. destruct m; simpl in Hm; congruence. Qed.

  Local Lemma lookup_map_inv {X} (f : X → X) (l : list X) i y :
    List.map f l !! i = Some y → ∃ x, l !! i = Some x ∧ y = f x.
  Proof.
    revert i. induction l as [|x l IH]; intros [|i]; simpl; try done.
    - intros [= <-]. by exists x.
    - apply IH.
  Qed.

  Local Lemma lookup_fmap_inv {X} (f : X → X) (l : list X) i y : (f <$> l) !! i = Some y → ∃ x, l !! i = Some x ∧ y = f x.
  Proof. rewrite list_lookup_fmap. destruct (l !! i) as [x|]; simpl; [intros [= <-]; by exists x|done]. Qed.

  (** Scope discipline moves along [h] injective on the term's names. *)
  Theorem ScopeDisc_rg :
    (∀ e, ScopeDisc e → NInj (expr_names e) → ScopeDisc (rg_expr h e)) ∧
    (∀ p, ScopeDiscPat p → NInj (pat_names p) → ScopeDiscPat (rg_pat h p)).
  Proof.
    destruct names_map as [Hne Hnp]. destruct binders_map as [Hbe Hbp]. destruct binders_names as [Hbn Hbpn].
    apply (Expr_mutind (λ e, ScopeDisc e → NInj (expr_names e) → ScopeDisc (rg_expr h e))
                       (λ p, ScopeDiscPat p → NInj (pat_names p) → ScopeDiscPat (rg_pat h p))); simpl.
    - done.
    - done.
    - done.
    - intros x t e1 e2 IH1 IH2 (H1 & H2 & H3 & H4) Hi. split_and!.
      + apply IH1; [done|]. eapply NInj_sub; [exact Hi|set_solver].
      + apply IH2; [done|]. eapply NInj_sub; [exact Hi|set_solver].
      + intros n Hn. rewrite Hbe in Hn. apply ar_map in Hn as (m & Hm & ->).
        destruct (H3 m Hm) as [Ht He]. apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm.
        rewrite lty_names_map, Hne. split; (eapply rg_name_out; [|exact Hm|done]); eapply NInj_sub; try exact Hi; set_solver.
      + intros n Hn. rewrite Hbe in Hn. apply ar_map in Hn as (m & Hm & ->).
        destruct (H4 m Hm) as [Ht He]. apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm.
        rewrite lty_names_map, Hne. split; (eapply rg_name_out; [|exact Hm|done]); eapply NInj_sub; try exact Hi; set_solver.
    - intros l le e IH (H1 & H2 & H3) Hi. split_and!.
      + apply IH; [done|]. eapply NInj_sub; [exact Hi|set_solver].
      + rewrite le_names_map. intros Ha. by apply H2, (atom_rg_name (loc_atom l)).
      + intros n Hn. rewrite Hbe in Hn. apply ar_map in Hn as (m & Hm & ->).
        destruct (H3 m Hm) as [Hl Hle]. apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm.
        rewrite loc_names_map, le_names_map.
        split; (eapply rg_name_out; [|exact Hm|done]); eapply NInj_sub; try exact Hi; set_solver.
    - intros R τ e IH (H1 & H2) Hi. split.
      + apply IH; [done|]. eapply NInj_sub; [exact Hi|set_solver].
      + intros n Hn Heq. rewrite Hbe in Hn. apply ar_map in Hn as (m & Hm & ->).
        apply (H2 m Hm). apply Hi; [|by left|done]. apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm. by right.
    - intros v pats IH (H1 & H2 & H3) Hi. split_and!.
      + clear H2 H3. induction IH as [|p ps Hp Hps IHps]; [done|]. destruct H1 as [Hp1 Hps1]. split.
        * apply Hp; [done|]. eapply NInj_sub; [exact Hi|]. simpl. set_solver.
        * apply IHps; [done|]. eapply NInj_sub; [exact Hi|]. simpl. set_solver.
      + intros i p' Hp' n Hn. apply lookup_map_inv in Hp' as (p & Hp & ->). rewrite Hbp in Hn.
        apply ar_map in Hn as (m & Hm & ->). pose proof (H2 i p Hp m Hm) as Hv.
        apply scope_elem_of_ar in Hm as [Hm _]. apply Hbpn in Hm. rewrite val_names_map.
        eapply rg_name_out; [|exact Hm|done]. eapply NInj_sub; [exact Hi|].
        intros x Hx. apply elem_of_app in Hx as [Hx|Hx]; apply elem_of_app; [right|by left].
        apply elem_of_list_join. exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In.
        by eapply elem_of_list_lookup_2.
      + intros i j p' q' Hp' Hq' Hij n Hn. apply lookup_map_inv in Hp' as (p & Hp & ->).
        apply lookup_map_inv in Hq' as (q & Hq & ->). rewrite Hbp in Hn.
        apply ar_map in Hn as (m & Hm & ->). pose proof (H3 i j p q Hp Hq Hij m Hm) as Hv.
        apply scope_elem_of_ar in Hm as [Hm _]. apply Hbpn in Hm. rewrite Hnp.
        assert (Hin : ∀ r k, pats !! k = Some r → pat_names r ⊆ expr_names (ECase v pats)).
        { intros r k Hr x Hx. simpl. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names r).
          split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2. }
        eapply rg_name_out; [|exact Hm|done]. eapply NInj_sub; [exact Hi|].
        intros x Hx. apply elem_of_app in Hx as [Hx|Hx]; [by apply (Hin p i)|by apply (Hin q j)].
    - intros K bs e IH (H1 & H2 & H3) Hi. split_and!.
      + apply IH; [done|]. eapply NInj_sub; [exact Hi|set_solver].
      + intros n Hn b' Hb'. rewrite Hbe in Hn. apply ar_map in Hn as (m & Hm & ->).
        apply elem_of_list_fmap in Hb' as ([x t] & -> & Hb). unfold rg_binder. simpl.
        pose proof (H2 m Hm (x, t) Hb) as Ht. simpl in Ht.
        apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm. rewrite lty_names_map.
        eapply rg_name_out; [|exact Hm|done]. eapply NInj_sub; [exact Hi|].
        intros y Hy. apply elem_of_app in Hy as [Hy|Hy]; apply elem_of_app; [by right|left].
        apply elem_of_list_join. exists (NVar x :: lty_names t). split; [by right|]. apply elem_of_list_fmap.
        by exists (x, t).
      + intros i j b' c' Hb' Hc' Hij Ha. apply lookup_fmap_inv in Hb' as (b & Hb & ->).
        apply lookup_fmap_inv in Hc' as (c & Hc & ->). destruct b as [x t], c as [y s]. unfold rg_binder in Ha.
        simpl in Ha. apply (H3 i j (x, t) (y, s) Hb Hc Hij). simpl. by apply (atom_rg_name _ (lty_names s)).
  Qed.

  (** Term adequacy moves along [h] injective on the term's names, to a
      region typing environment typing each image as the first types its
      source. *)
  Section adq.
    Context (DD : Decls).

    Definition ThetaRelOn (Θ1 Θ2 : Theta) (ns : list Name) : Prop := ∀ R, NRegion R ∈ ns → Θ2 !! h R = Θ1 !! R.

    Lemma ThetaRelOn_sub Θ1 Θ2 ns ms : ThetaRelOn Θ1 Θ2 ms → ns ⊆ ms → ThetaRelOn Θ1 Θ2 ns.
    Proof. intros H Hs R HR. by apply H, Hs. Qed.

    Lemma LocAdq_rg Θ1 Θ2 l : Θ2 !! h (pos_region (loc_pos l)) = Θ1 !! pos_region (loc_pos l) →
      LocAdq DD Θ1 l → LocAdq DD Θ2 (rg_loc h l).
    Proof. intros HΘ (τ & H1 & H2). exists τ. simpl. by rewrite HΘ. Qed.

    Lemma LtyAdq_rg Θ1 Θ2 t : Θ2 !! h (pos_region (loc_pos (lty_loc t))) = Θ1 !! pos_region (loc_pos (lty_loc t)) →
      LtyAdq DD Θ1 t → LtyAdq DD Θ2 (rg_lty h t).
    Proof.
      intros HΘ [Hl (τR & H1 & H2 & H3)]. split; [by apply (LocAdq_rg Θ1)|]. exists τR. simpl. by rewrite HΘ.
    Qed.

    Lemma ValAdq_rg Θ1 Θ2 v : ThetaRelOn Θ1 Θ2 (val_names v) → ValAdq DD Θ1 v → ValAdq DD Θ2 (rg_val h v).
    Proof.
      destruct v as [x|l]; simpl; [done|]. intros H Hl. apply (LocAdq_rg Θ1); [|done].
      apply H. unfold loc_names, pos_names. set_solver.
    Qed.

    Lemma LeAdq_rg Θ1 Θ2 le : ThetaRelOn Θ1 Θ2 (locexpr_names le) → LeAdq DD Θ1 le → LeAdq DD Θ2 (rg_le h le).
    Proof.
      destruct le as [R τ|l K|t|l K j t]; simpl; intros H.
      - intros [H1 H2]. split; [|done]. rewrite H; [done|]. simpl. set_solver.
      - intros Hl. apply (LocAdq_rg Θ1); [|done]. apply H. simpl. set_solver.
      - intros Ht. apply (LtyAdq_rg Θ1); [|done]. apply H. simpl. set_solver.
      - intros [H1 H2]. split; [apply (LocAdq_rg Θ1); [apply H|done]|apply (LtyAdq_rg Θ1); [apply H|done]];
          simpl; set_solver.
    Qed.

    Theorem ExprAdq_rg :
      (∀ e Θ1 Θ2, ThetaRelOn Θ1 Θ2 (expr_names e) → NInj (expr_names e) → ExprAdq DD Θ1 e → ExprAdq DD Θ2 (rg_expr h e)) ∧
      (∀ p Θ1 Θ2, ThetaRelOn Θ1 Θ2 (pat_names p) → NInj (pat_names p) → PatAdq DD Θ1 p → PatAdq DD Θ2 (rg_pat h p)).
    Proof.
      apply (Expr_mutind
        (λ e, ∀ Θ1 Θ2, ThetaRelOn Θ1 Θ2 (expr_names e) → NInj (expr_names e) → ExprAdq DD Θ1 e → ExprAdq DD Θ2 (rg_expr h e))
        (λ p, ∀ Θ1 Θ2, ThetaRelOn Θ1 Θ2 (pat_names p) → NInj (pat_names p) → PatAdq DD Θ1 p → PatAdq DD Θ2 (rg_pat h p)));
        cbn [ExprAdq PatAdq rg_expr rg_pat expr_names pat_names].
      - intros v Θ1 Θ2 H _. by apply ValAdq_rg.
      - intros f locs args Θ1 Θ2 H _ [Hl Ha]. split.
        + apply Forall_fmap. rewrite Forall_forall in Hl |- *. intros l Hin. apply (LocAdq_rg Θ1); [|by apply Hl].
          apply H. apply elem_of_cons. right. apply elem_of_app. left. apply elem_of_list_join.
          exists (loc_names l). split; [unfold loc_names, pos_names; set_solver|]. by apply elem_of_list_fmap_1.
        + apply Forall_fmap. rewrite Forall_forall in Ha |- *. intros v Hin. apply (ValAdq_rg Θ1); [|by apply Ha].
          eapply ThetaRelOn_sub; [exact H|]. intros n Hn. apply elem_of_cons. right. apply elem_of_app. right.
          apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1.
      - intros K l args Θ1 Θ2 H _ [Hl Ha]. split.
        + apply (LocAdq_rg Θ1); [|done]. apply H. unfold loc_names, pos_names. set_solver.
        + apply Forall_fmap. rewrite Forall_forall in Ha |- *. intros v Hin. apply (ValAdq_rg Θ1); [|by apply Ha].
          eapply ThetaRelOn_sub; [exact H|]. intros n Hn. apply elem_of_app. right.
          apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1.
      - intros x t e1 e2 IH1 IH2 Θ1 Θ2 H Hi (Ht & H1 & H2). split_and!.
        + apply (LtyAdq_rg Θ1); [|done]. apply H. unfold lty_names, loc_names, pos_names. set_solver.
        + apply (IH1 Θ1); [eapply ThetaRelOn_sub; [exact H|set_solver]|eapply NInj_sub; [exact Hi|set_solver]|done].
        + apply (IH2 Θ1); [eapply ThetaRelOn_sub; [exact H|set_solver]|eapply NInj_sub; [exact Hi|set_solver]|done].
      - intros l le e IH Θ1 Θ2 H Hi (Hl & Hle & He). split_and!.
        + apply (LocAdq_rg Θ1); [|done]. apply H. unfold loc_names, pos_names. set_solver.
        + apply (LeAdq_rg Θ1); [|done]. eapply ThetaRelOn_sub; [exact H|set_solver].
        + apply (IH Θ1); [eapply ThetaRelOn_sub; [exact H|set_solver]|eapply NInj_sub; [exact Hi|set_solver]|done].
      - intros R τ e IH Θ1 Θ2 H Hi (HR & Hd & He). split_and!; [rewrite H; [done|by left]|done|].
        apply (IH (<[R := τ]> Θ1)); [|eapply NInj_sub; [exact Hi|set_solver]|done].
        intros R' HR'. destruct (decide (R' = R)) as [->|Hne]; [by rewrite !lookup_insert|].
        rewrite !lookup_insert_ne; [apply H; by right|done|].
        intros Heq. apply Hne. assert (Hn : NRegion R' = NRegion R) by (apply Hi; [by right|by left|simpl; by rewrite Heq]).
        congruence.
      - intros v pats IH Θ1 Θ2 H Hi [Hv Hps]. split.
        + apply (ValAdq_rg Θ1); [|done]. eapply ThetaRelOn_sub; [exact H|set_solver].
        + clear Hv. induction IH as [|p ps Hp _ IHps]; [done|]. destruct Hps as [Hp0 Hps]. split.
          * apply (Hp Θ1); [eapply ThetaRelOn_sub; [exact H|]|eapply NInj_sub; [exact Hi|]|done]; simpl; set_solver.
          * apply IHps; [eapply ThetaRelOn_sub; [exact H|]|eapply NInj_sub; [exact Hi|]|done]; simpl; set_solver.
      - intros K bs e IH Θ1 Θ2 H Hi [Hbs He]. split.
        + apply Forall_fmap. rewrite Forall_forall in Hbs |- *. intros [x t] Hin. pose proof (Hbs _ Hin) as Ht.
          simpl in *. apply (LtyAdq_rg Θ1); [|done]. apply H. apply elem_of_app. left. apply elem_of_list_join.
          exists (NVar x :: lty_names t). split; [unfold lty_names, loc_names, pos_names; set_solver|].
          apply elem_of_list_fmap. by exists (x, t).
        + apply (IH Θ1); [eapply ThetaRelOn_sub; [exact H|set_solver]|eapply NInj_sub; [exact Hi|set_solver]|done].
    Qed.
  End adq.
End names.

(** [rrepl R R_f] identifies no two names of a list not naming [R_f]. *)
Lemma NInj_rrepl R Rf (ns : list Name) : NRegion Rf ∉ ns → NInj (rrepl R Rf) ns.
Proof.
  intros Hf n m Hn Hm. destruct n as [|a|], m as [|b|]; simpl; try congruence.
  intros [= Hab]. f_equal. apply (rrepl_inj_off R Rf); [intros ->; done|intros ->; done|done].
Qed.
