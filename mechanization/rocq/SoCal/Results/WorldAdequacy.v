(** * Region-environment adequacy after reduction (lem:world-adequacy)

    Adequacy of [Θ] for the runtime state [S;M;e] and the declarations is
    [Adequate DD Θ (rt_frame S M e FD)] (def:region-environment-adequacy at
    the frame whose free components are the store, the location map and
    the schemes): coverage and declaredness at the regions of [S], of [M]
    and of every scheme, the subject [e] and every declaration body
    adequate, read with their binders, and root agreement at every scheme
    pair. No location-constraint environment, result or bootstrap stands
    beside it, so path agreement asks nothing. [Adequate_rt] unfolds it
    to [RtAdq]. This is not adequacy for a typing judgment, which also
    reads [Γ, Σ, C, A, N, U] and the result, and it is not StoreWF or the
    configuration invariant: neither is read or concluded here.

    - [ExprAdq_no_region_binder]: no [letregion] of an adequate term binds
      a region [Θ] defines.
    - Freshen ([ExprAdq_fr], [ExprAdq_freshen]): a renaming of every binder
      to supply names keeps adequacy when the supply's regions lie outside
      [dom Θ], are distinct, and are no region of the term. Each renamed
      [letregion] is read at [Θ] extended at its new name exactly where it
      was read at the old one.
    - Location substitution ([ExprAdq_ls]): [σ] keeps adequacy at every
      extension of [Θ] by regions [Θ] does not define, when each domain
      region [R] with target [ρ'] has [Θ(R) = typeAt(Θ(ρ'.R), ρ'.π)] and a
      declared target region ([LSAdq]); path composition carries each
      located type. [dapp_LSAdq] establishes [LSAdq] at a T-App instance:
      at a parameter index from the argument premise's located result
      ([lem_located_coherent]) and root agreement, at the result from T-App's
      own [TyAt ρ_out τ]. The equation holds at every index, read or not.
    - The nine basic contractions ([world_basic]):
      - D-Let-Val: the step's exact [osub] representative is [ts], read
        off the redex's own typing ([lv_reduct]); the substituted value may
        be a variable. [ts_adq] carries adequacy.
      - D-Case: the exact representative is [vsub θ (rn (case_ren bs Lfs)
        eκ)]: the values substituted name the fresh atoms [Lfs] and the
        scrutinee's region, no binder of [eκ] being either (freshness, and
        [ExprAdq_no_region_binder] at the defined scrutinee region), so
        [osub] takes its first branch ([vrep_nil]). The new map entries
        stand at the scrutinee's region.
      - The four [letloc] rules: the atom renaming moves no region; the new
        map key stands at the [letloc]'s own position.
      - D-DataConstructor: the new store event stands at the destination's
        region.
      - D-App: the contractum [vsub θ (σ(Freshen_sup(e_f)))] at the
        selected declaration, the actual supply, [σ = dapp_sigma ts locs]
        and the argument substitution.
      - D-LetRegion: [Θ'' = Θ[R_f ↦ τ]], [R_f ∉ dom Θ]; the lexical
        renaming is the textual one ([region_rename_textual], the redex's
        binder being bound nowhere in its body by adequacy), and
        [ExprAdq_rg] reads the body at [Θ[R ↦ τ]] and its image at
        [Θ[R_f ↦ τ]], nested binders included; the declaration bodies stay
        adequate by [ExprAdq_ww], [R_f] being none of their binders.
    - The context ([ExprAdq_refill]): the context's annotations and
      continuations are carried from [Θ] to [Θ''] by [LtyAdq_mono] and
      [ExprAdq_ww], no binder of the whole term being a region [Θ''] adds.
    - [world_adequacy_core]: at production [Step], from a valid,
      clause-complete derivation of the whole subject at [Θ] and [RtAdq]
      alone. [lem_world_adequacy] is the source's statement: it also
      carries [⊢data], [⊢fun] at clause-complete bodies and adequacy for the
      judgment's frame, of which only the runtime part is read. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Rename Results.Rename Subst Results.Subst CASubst OpSubst Results.OpSubst Prepare Admission Dynamic Results.Dynamic
  Results.Inversion Results.Descent Results.StepReady Results.WorldWeaken Results.CaseReduct Results.StoreCase
  RegionMap Results.RegionMap Results.LRBridge Results.TsFacts Results.PreservationLV Results.CallStage
  Results.MapFresh Results.AllocDomain.

(** ** The runtime frame *)

Definition RtOcc (S : Store) (M : MEnv) (FD : list FunDecl) (R : Region) : Prop :=
  NRegion R ∈ store_names S ∨ NRegion R ∈ menv_names M ∨ ∃ fd, fd ∈ FD ∧ NRegion R ∈ scheme_names (fd_scheme fd).

Definition rt_frame (S : Store) (M : MEnv) (e : Expr) (FD : list FunDecl) : AdqFrame :=
  MkAdqFrame (RtOcc S M FD) [] (λ _, False) [e] FD None.

(** Adequacy for [S;M;e] and the declarations, unfolded. *)
Definition RtAdq (DD : Decls) (Θ : Theta) (S : Store) (M : MEnv) (e : Expr) (FD : list FunDecl) : Prop :=
  (∀ R, RtOcc S M FD R → ∃ τ, Θ !! R = Some τ ∧ Declared DD τ) ∧
  ExprAdq DD Θ e ∧
  (∀ fd, fd ∈ FD → ExprAdq DD Θ (fd_body fd)) ∧
  (∀ fd p, fd ∈ FD → p ∈ scheme_pairs (fd_scheme fd) → Θ !! p.1 = Some p.2).

Lemma Adequate_rt DD Θ S M e FD : Adequate DD Θ (rt_frame S M e FD) ↔ RtAdq DD Θ S M e FD.
Proof.
  unfold Adequate, RtAdq, rt_frame. simpl. split.
  - intros (_ & _ & Hs & Hb & _ & Hr & _ & _ & Hd & _). split_and!.
    + exact Hd.
    + by inversion Hs.
    + by apply Forall_forall.
    + exact Hr.
  - intros (Hd & He & Hb & Hr). split_and!.
    + intros R HR. destruct (Hd R HR) as (τ & Hτ & _). by eexists.
    + intros b Hb'. done.
    + constructor; [exact He|constructor].
    + by apply Forall_forall.
    + intros R τ HR. by apply elem_of_nil in HR.
    + exact Hr.
    + intros b Hb'. done.
    + intros t [].
    + exact Hd.
    + intros b Hb'. done.
Qed.

(** Adequacy for a judgment's frame, the runtime state and the
    declarations contains the runtime part. *)
Lemma RtAdq_of_judg DD Θ G Ω res e S M FD b :
  Adequate DD Θ (judg_frame G Ω res (Some e) S M FD b) → RtAdq DD Θ S M e FD.
Proof.
  intros (_ & _ & Hs & Hb & _ & Hr & _ & _ & Hd & _). simpl in *. split_and!.
  - intros R HR. apply Hd. right. right. exact HR.
  - by inversion Hs.
  - by apply Forall_forall.
  - exact Hr.
Qed.

(** ** Names *)

Lemma wa_expr_names_fill E e0 n : n ∈ expr_names e0 → n ∈ expr_names (fill E e0).
Proof.
  induction E as [|x t E IH e2]; [done|]. intros H. specialize (IH H). cbn [fill expr_names].
  right. apply elem_of_app. right. apply elem_of_app. by left.
Qed.

Lemma pat_names_in_case v pats κ p n : pats !! κ = Some p → n ∈ pat_names p → n ∈ expr_names (ECase v pats).
Proof.
  intros Hp Hn. cbn [expr_names pat_names]. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p). split; [done|].
  apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

Lemma fd_names_in FD fd n : fd ∈ FD → n ∈ expr_names (fd_body fd) → n ∈ fundecls_names FD.
Proof.
  intros Hfd Hn. unfold fundecls_names. apply elem_of_list_join. exists (fundecl_names fd). split; [|by apply elem_of_list_fmap_1].
  unfold fundecl_names. right. rewrite !elem_of_app. right. right. done.
Qed.

Lemma fresh_transition_expr Θ S M E r FD a : FreshForTransition Θ S M E r FD a → a ∉ expr_names (fill E r).
Proof. intros [Hf _] Ha. apply Hf. unfold transition_names. rewrite !elem_of_app. right. right. by left. Qed.

Lemma fresh_transition_fd Θ S M E r FD a : FreshForTransition Θ S M E r FD a → a ∉ fundecls_names FD.
Proof. intros [Hf _] Ha. apply Hf. unfold transition_names. rewrite !elem_of_app. right. right. by right. Qed.

Lemma store_names_snoc' S a K n : n ∈ store_names (snoc S a K) → n ∈ store_names S ∨ n ∈ pos_names (addr_pos a).
Proof.
  unfold store_names, snoc. rewrite fmap_app, join_app, elem_of_app. simpl. rewrite ?app_nil_r. done.
Qed.

Lemma menv_names_insert_sub (M : MEnv) k c n : n ∈ menv_names (<[k := c]> M) → n ∈ menv_names M ∨ n ∈ loc_names k.
Proof.
  intros (l & c' & Hl & Hn)%elem_of_menv_names. apply lookup_insert_Some in Hl as [[<- _]|[Hne Hl]]; [by right|].
  left. apply elem_of_menv_names. by exists l, c'.
Qed.

Lemma menv_names_union_sub (M1 M2 : MEnv) n :
  n ∈ menv_names (M1 ∪ M2) → n ∈ menv_names M1 ∨ n ∈ menv_names M2.
Proof.
  intros (l & c & Hl & Hn)%elem_of_menv_names. apply lookup_union_Some_raw in Hl as [Hl|[_ Hl]].
  - left. apply elem_of_menv_names. by exists l, c.
  - right. apply elem_of_menv_names. by exists l, c.
Qed.

Section world.
  Context {DD : Decls} {FD : list FunDecl}.

  (** ** No [letregion] binds a defined region *)

  Theorem ExprAdq_no_region_binder :
    (∀ e Θ R, ExprAdq DD Θ e → is_Some (Θ !! R) → NRegion R ∉ expr_binders e) ∧
    (∀ p Θ R, PatAdq DD Θ p → is_Some (Θ !! R) → NRegion R ∉ pat_binders_names p).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ Θ R, ExprAdq DD Θ e → is_Some (Θ !! R) → NRegion R ∉ expr_binders e)
      (λ p, ∀ Θ R, PatAdq DD Θ p → is_Some (Θ !! R) → NRegion R ∉ pat_binders_names p));
      cbn [ExprAdq PatAdq expr_binders pat_binders_names].
    - intros v Θ R _ _. by intros ?%elem_of_nil.
    - intros f locs args Θ R _ _. by intros ?%elem_of_nil.
    - intros K l args Θ R _ _. by intros ?%elem_of_nil.
    - intros x t e1 e2 IH1 IH2 Θ R (_ & H1 & H2) HR. rewrite elem_of_cons, elem_of_app. intros [[=]|[H|H]].
      + by apply (IH1 Θ R H1 HR).
      + by apply (IH2 Θ R H2 HR).
    - intros l le e IH Θ R (_ & _ & He) HR. rewrite elem_of_cons. intros [[=]|H]. by apply (IH Θ R He HR).
    - intros R0 τ e IH Θ R (HR0 & _ & He) HR. rewrite elem_of_cons. intros [[= ->]|H].
      + rewrite HR0 in HR. by destruct HR.
      + apply (IH (<[R0 := τ]> Θ) R He); [|done]. destruct (decide (R = R0)) as [->|Hne]; [by rewrite lookup_insert|].
        by rewrite lookup_insert_ne.
    - intros v pats IH Θ R [_ Hps] HR. induction IH as [|p ps Hp _ IHps]; simpl; [by intros ?%elem_of_nil|].
      destruct Hps as [Hp0 Hps]. rewrite elem_of_app. intros [H|H]; [by apply (Hp Θ R Hp0 HR)|by apply IHps].
    - intros K bs e IH Θ R [_ He] HR. rewrite elem_of_app. intros [H|H]; [|by apply (IH Θ R He HR)].
      apply elem_of_list_join in H as (ns & Hns & H). apply elem_of_list_fmap in H as (b & -> & _).
      rewrite elem_of_cons, elem_of_list_singleton in Hns. by destruct Hns as [[=]|[=]].
  Qed.

  (** ** Freshen keeps adequacy *)

  Definition FrA (Θ1 Θ2 : Theta) (Γ : Ren) (sup ns : list Name) : Prop :=
    (∀ R, NRegion R ∈ ns → Θ2 !! ren_region Γ R = Θ1 !! R) ∧
    (∀ R, NRegion R ∈ sup → Θ2 !! R = None) ∧
    (∀ R, NRegion R ∈ ns → NRegion (ren_region Γ R) ∉ sup) ∧
    NoDup sup.

  Lemma FrA_sub Θ1 Θ2 Γ sup ns ns' : FrA Θ1 Θ2 Γ sup ns → (∀ n, n ∈ ns' → n ∈ ns) → FrA Θ1 Θ2 Γ sup ns'.
  Proof. intros (H1 & H2 & H3 & H4) Hs. split_and!; [intros R HR; apply H1, Hs, HR|done|intros R HR; apply H3, Hs, HR|done]. Qed.

  Lemma FrA_suffix Θ1 Θ2 Γ used sup ns : FrA Θ1 Θ2 Γ (used ++ sup) ns → FrA Θ1 Θ2 Γ sup ns.
  Proof.
    intros (H1 & H2 & H3 & H4). split_and!.
    - done.
    - intros R HR. apply H2. set_solver.
    - intros R HR Hin. apply (H3 R HR). set_solver.
    - by apply NoDup_app in H4 as (_ & _ & H4).
  Qed.

  Lemma ren_region_cons_ne Γ a b R : a ≠ NRegion R → ren_region ((a, b) :: Γ) R = ren_region Γ R.
  Proof. intros Ha. unfold ren_region. simpl. by rewrite decide_False by done. Qed.

  Lemma ren_region_cons_other Γ a b R : (∀ R', a ≠ NRegion R') → ren_region ((a, b) :: Γ) R = ren_region Γ R.
  Proof. intros Ha. by apply ren_region_cons_ne. Qed.

  Lemma ren_region_app_other P Γ R : Forall (λ ab : Name * Name, ∀ R', ab.1 ≠ NRegion R') P →
    ren_region (P ++ Γ) R = ren_region Γ R.
  Proof.
    induction P as [|[a b] P IH]; simpl; [done|]. intros [Ha HP]%Forall_cons.
    rewrite (ren_region_cons_other _ a b R Ha). by apply IH.
  Qed.

  Lemma FrA_push_other Θ1 Θ2 Γ sup ns a b :
    (∀ R', a ≠ NRegion R') → FrA Θ1 Θ2 Γ sup ns → FrA Θ1 Θ2 ((a, b) :: Γ) sup ns.
  Proof.
    intros Ha (H1 & H2 & H3 & H4). split_and!; [|done| |done]; intros R HR; rewrite (ren_region_cons_other _ a b R Ha);
      [by apply H1|by apply H3].
  Qed.

  Lemma FrA_app_other Θ1 Θ2 Γ sup ns P :
    Forall (λ ab : Name * Name, ∀ R', ab.1 ≠ NRegion R') P → FrA Θ1 Θ2 Γ sup ns → FrA Θ1 Θ2 (P ++ Γ) sup ns.
  Proof.
    intros HP (H1 & H2 & H3 & H4). split_and!; [|done| |done]; intros R HR; rewrite (ren_region_app_other P Γ R HP);
      [by apply H1|by apply H3].
  Qed.

  Lemma binder_pairs_other bs bs' : Forall (λ ab : Name * Name, ∀ R', ab.1 ≠ NRegion R') (binder_pairs bs bs').
  Proof.
    revert bs'. induction bs as [|[x t] bs IH]; intros [|[x' t'] bs']; simpl; try constructor.
    apply Forall_app. split; [apply IH|]. repeat constructor; simpl; intros R' [=].
  Qed.

  Lemma LocAdq_ren Θ1 Θ2 Γ l :
    Θ2 !! ren_region Γ (pos_region (loc_pos l)) = Θ1 !! pos_region (loc_pos l) →
    ∀ L, LocAdq DD Θ1 l → LocAdq DD Θ2 (MkLoc L (ren_pos Γ (loc_pos l))).
  Proof. intros H L (τ & Hτ & Hd). exists τ. simpl. by rewrite H. Qed.

  Lemma LtyAdq_ren Θ1 Θ2 Γ t :
    Θ2 !! ren_region Γ (pos_region (loc_pos (lty_loc t))) = Θ1 !! pos_region (loc_pos (lty_loc t)) →
    ∀ L, LtyAdq DD Θ1 t → LtyAdq DD Θ2 (MkLTy (lty_ty t) (MkLoc L (ren_pos Γ (loc_pos (lty_loc t))))).
  Proof.
    intros H L [Hl (τR & HR & Hp & HT)]. split; [by apply (LocAdq_ren Θ1)|]. exists τR. simpl. by rewrite H.
  Qed.

  Lemma FrA_loc Θ1 Θ2 Γ sup ns l : FrA Θ1 Θ2 Γ sup ns → NRegion (pos_region (loc_pos l)) ∈ ns →
    Θ2 !! ren_region Γ (pos_region (loc_pos l)) = Θ1 !! pos_region (loc_pos l).
  Proof. intros (H1 & _) Hn. by apply H1. Qed.

  Lemma ValAdq_ren Θ1 Θ2 Γ sup ns v : FrA Θ1 Θ2 Γ sup ns → (∀ n, n ∈ val_names v → n ∈ ns) →
    ValAdq DD Θ1 v → ValAdq DD Θ2 (ren_val Γ v).
  Proof.
    intros HF Hs Hv. destruct v as [x|l]; simpl; [done|]. apply (LocAdq_ren Θ1); [|done].
    apply (FrA_loc _ _ _ sup ns); [done|]. apply Hs. simpl. by right; left.
  Qed.

  Lemma LtyAdq_ren' Θ1 Θ2 Γ sup ns t : FrA Θ1 Θ2 Γ sup ns → (∀ n, n ∈ lty_names t → n ∈ ns) →
    LtyAdq DD Θ1 t → LtyAdq DD Θ2 (ren_lty Γ t).
  Proof.
    intros HF Hs Ht. apply (LtyAdq_ren Θ1); [|done]. apply (FrA_loc _ _ _ sup ns); [done|]. apply Hs. by right; left.
  Qed.

  Lemma LeAdq_ren Θ1 Θ2 Γ sup ns le : FrA Θ1 Θ2 Γ sup ns → (∀ n, n ∈ locexpr_names le → n ∈ ns) →
    LeAdq DD Θ1 le → LeAdq DD Θ2 (ren_le Γ le).
  Proof.
    intros HF Hs. destruct le as [R τ|l K|t|l K j t]; simpl.
    - intros [HR Hd]. split; [|done]. destruct HF as (H1 & _). rewrite H1; [done|]. apply Hs. by left.
    - intros Hl. apply (LocAdq_ren Θ1); [|done]. apply (FrA_loc _ _ _ sup ns); [done|]. apply Hs. by right; left.
    - intros Ht. apply (LtyAdq_ren' Θ1 Θ2 Γ sup ns); [done| |done]. intros n Hn. by apply Hs.
    - intros [Hl Ht]. split.
      + apply (LocAdq_ren Θ1); [|done]. apply (FrA_loc _ _ _ sup ns); [done|]. apply Hs. simpl. by right; left.
      + apply (LtyAdq_ren' Θ1 Θ2 Γ sup ns); [done| |done]. intros n Hn. apply Hs. simpl. set_solver.
  Qed.

  Theorem ExprAdq_fr :
    (∀ e Γ sup e' sup' Θ1 Θ2, fr Γ e sup = Some (e', sup') → FrA Θ1 Θ2 Γ sup (expr_names e) →
       ExprAdq DD Θ1 e → ExprAdq DD Θ2 e') ∧
    (∀ p Γ sup p' sup' Θ1 Θ2, fr_pat Γ p sup = Some (p', sup') → FrA Θ1 Θ2 Γ sup (pat_names p) →
       PatAdq DD Θ1 p → PatAdq DD Θ2 p').
  Proof.
    apply (Expr_mutind
      (λ e, ∀ Γ sup e' sup' Θ1 Θ2, fr Γ e sup = Some (e', sup') → FrA Θ1 Θ2 Γ sup (expr_names e) →
         ExprAdq DD Θ1 e → ExprAdq DD Θ2 e')
      (λ p, ∀ Γ sup p' sup' Θ1 Θ2, fr_pat Γ p sup = Some (p', sup') → FrA Θ1 Θ2 Γ sup (pat_names p) →
         PatAdq DD Θ1 p → PatAdq DD Θ2 p')).
    - intros v Γ sup e' sup' Θ1 Θ2 [= <- <-] HF Hv. simpl in *. apply (ValAdq_ren Θ1 Θ2 Γ sup (val_names v)); done.
    - intros f locs args Γ sup e' sup' Θ1 Θ2 [= <- <-] HF [Hl Ha]. simpl. split.
      + apply Forall_fmap, Forall_forall. intros l Hlin. rewrite Forall_forall in Hl.
        apply (LocAdq_ren Θ1); [|by apply Hl]. apply (FrA_loc _ _ _ sup (expr_names (EApp f locs args))); [done|].
        cbn [expr_names pat_names]. right. apply elem_of_app. left. apply elem_of_list_join. exists (loc_names l).
        split; [by right; left|by apply elem_of_list_fmap_1].
      + apply Forall_fmap, Forall_forall. intros v Hvin. rewrite Forall_forall in Ha.
        apply (ValAdq_ren Θ1 Θ2 Γ sup (expr_names (EApp f locs args))); [done| |by apply Ha].
        intros n Hn. cbn [expr_names pat_names]. right. apply elem_of_app. right. apply elem_of_list_join. exists (val_names v).
        split; [done|by apply elem_of_list_fmap_1].
    - intros K l args Γ sup e' sup' Θ1 Θ2 [= <- <-] HF [Hl Ha]. simpl. split.
      + apply (LocAdq_ren Θ1); [|done]. apply (FrA_loc _ _ _ sup (expr_names (EData K l args))); [done|].
        cbn [expr_names pat_names]. apply elem_of_app. left. by right; left.
      + apply Forall_fmap, Forall_forall. intros v Hvin. rewrite Forall_forall in Ha.
        apply (ValAdq_ren Θ1 Θ2 Γ sup (expr_names (EData K l args))); [done| |by apply Ha].
        intros n Hn. cbn [expr_names pat_names]. apply elem_of_app. right. apply elem_of_list_join. exists (val_names v).
        split; [done|by apply elem_of_list_fmap_1].
    - intros x t e1 e2 IH1 IH2 Γ sup e' sup' Θ1 Θ2 H HF (Ht & H1 & H2). simpl in H.
      destruct (take (NVar x) sup) as [[nx sup1]|] eqn:Et; [|done]. simpl in H.
      destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E1; [|done]. simpl in H.
      destruct (fr ((NVar x, nx) :: Γ) e2 sup2) as [[e2' sup3]|] eqn:E2; [|done]. simpl in H. injection H as <- <-.
      apply take_Some in Et as [-> _].
      assert (HF1 : FrA Θ1 Θ2 Γ sup1 (expr_names (ELet x t e1 e2))) by exact (FrA_suffix _ _ _ [nx] _ _ HF).
      destruct (proj1 fr_spec _ _ _ _ _ E1) as (used & -> & _).
      simpl. split_and!.
      + apply (LtyAdq_ren' Θ1 Θ2 Γ _ _ _ HF); [|done]. intros n Hn. simpl. right. set_solver.
      + apply (IH1 Γ (used ++ sup2) e1' sup2 Θ1 Θ2 E1); [|done]. eapply FrA_sub; [exact HF1|]. simpl. set_solver.
      + apply (IH2 ((NVar x, nx) :: Γ) sup2 e2' sup3 Θ1 Θ2 E2); [|done]. apply FrA_push_other; [by intros R' [=]|].
        apply (FrA_suffix _ _ _ used). eapply FrA_sub; [exact HF1|]. simpl. set_solver.
    - intros l le e IH Γ sup e' sup' Θ1 Θ2 H HF (Hl & Hle & He). simpl in H.
      destruct (take (NAtom (loc_atom l)) sup) as [[na sup1]|] eqn:Et; [|done]. simpl in H.
      destruct (fr ((NAtom (loc_atom l), na) :: Γ) e sup1) as [[e0' sup2]|] eqn:E0; [|done]. simpl in H.
      injection H as <- <-. apply take_Some in Et as [-> _]. simpl. split_and!.
      + apply (LocAdq_ren Θ1); [|done]. apply (FrA_loc _ _ _ _ _ _ HF). cbn [expr_names pat_names]. apply elem_of_app. left. by right; left.
      + apply (LeAdq_ren Θ1 Θ2 Γ _ _ le HF); [|done]. intros n Hn. simpl. set_solver.
      + apply (IH _ sup1 e0' sup2 Θ1 Θ2 E0); [|done]. apply FrA_push_other; [by intros R' [=]|].
        apply (FrA_suffix _ _ _ [na]). eapply FrA_sub; [exact HF|]. simpl. set_solver.
    - intros R τ e IH Γ sup e' sup' Θ1 Θ2 H HF (HR & Hd & He). simpl in H.
      destruct (take (NRegion R) sup) as [[nr sup1]|] eqn:Et; [|done]. simpl in H.
      destruct (fr ((NRegion R, nr) :: Γ) e sup1) as [[e0' sup2]|] eqn:E0; [|done]. simpl in H.
      injection H as <- <-. apply take_Some in Et as [-> Hs].
      destruct nr as [a|Rn|y]; simpl in Hs; try done. simpl.
      destruct HF as (H1 & H2 & H3 & H4). apply NoDup_cons in H4 as [Hnr H4].
      split_and!; [apply H2; by left|done|].
      apply (IH ((NRegion R, NRegion Rn) :: Γ) sup1 e0' sup2 (<[R := τ]> Θ1) (<[Rn := τ]> Θ2) E0); [|done].
      split_and!.
      + intros R' HR'. destruct (decide (R' = R)) as [->|Hne].
        * unfold ren_region. simpl. rewrite decide_True by done. simpl. by rewrite !lookup_insert.
        * rewrite (ren_region_cons_ne Γ (NRegion R) (NRegion Rn) R') by congruence.
          rewrite (lookup_insert_ne Θ1 R R') by congruence. rewrite lookup_insert_ne.
          -- apply H1. by right.
          -- intros Heq. apply (H3 R'); [by right|]. rewrite <-Heq. by left.
      + intros R' HR'. rewrite lookup_insert_ne; [apply H2; by right|]. intros ->. done.
      + intros R' HR'. destruct (decide (R' = R)) as [->|Hne].
        * unfold ren_region. simpl. rewrite decide_True by done. simpl. done.
        * rewrite (ren_region_cons_ne Γ (NRegion R) (NRegion Rn) R') by congruence.
          intros Hin. apply (H3 R'); [by right|]. by right.
      + done.
    - intros v pats IH Γ sup e' sup' Θ1 Θ2 H HF [Hv Hps]. simpl in H.
      match type of H with context [?g pats sup] => destruct (g pats sup) as [[pats' sup'']|] eqn:Ego end; [|done].
      simpl in H. injection H as <- <-. simpl. split.
      { apply (ValAdq_ren Θ1 Θ2 Γ sup (expr_names (ECase v pats))); [done| |done]. intros n Hn. simpl. set_solver. }
      assert (HFp : FrA Θ1 Θ2 Γ sup (mjoin (List.map pat_names pats))) by (eapply FrA_sub; [exact HF|]; simpl; set_solver).
      clear HF Hv. revert sup pats' sup'' Ego HFp Hps. induction IH as [|p ps Hp _ IHps]; intros sup pats' sup'' Ego HFp Hps.
      + by injection Ego as <- <-.
      + simpl in Ego. destruct (fr_pat Γ p sup) as [[p' s1]|] eqn:Ep; [|done]. simpl in Ego.
        match type of Ego with context [?g ps s1] => destruct (g ps s1) as [[ps'' s2]|] eqn:Eps end; [|done].
        simpl in Ego. injection Ego as <- <-. destruct Hps as [Hp0 Hps]. simpl.
        destruct (proj2 fr_spec _ _ _ _ _ Ep) as (used & -> & _). split.
        * apply (Hp Γ (used ++ s1) p' s1 Θ1 Θ2 Ep); [|done]. eapply FrA_sub; [exact HFp|]. simpl. set_solver.
        * apply (IHps s1 ps'' s2 Eps); [|done]. apply (FrA_suffix _ _ _ used). eapply FrA_sub; [exact HFp|]. simpl. set_solver.
    - intros K bs e IH Γ sup p' sup' Θ1 Θ2 H HF [Hbs He]. simpl in H.
      destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|] eqn:Eb; [|done]. simpl in H.
      destruct (fr (P ++ Γ) e sup1) as [[e0' sup2]|] eqn:Ee; [|done]. simpl in H. injection H as <- <-.
      destruct (fr_binders_spec _ _ _ _ _ _ Eb) as (used & -> & _ & _ & Hlen & HP & HF2). simpl. split.
      + apply Forall_forall. intros b' Hb'. apply elem_of_list_lookup in Hb' as [i Hi].
        destruct (Forall2_lookup_r _ _ _ _ _ HF2 Hi) as (b & Hb & Hty & Hpos).
        rewrite Forall_forall in Hbs. pose proof (Hbs b (elem_of_list_lookup_2 _ _ _ Hb)) as Hba.
        assert (Heq : b' = (b'.1, MkLTy (lty_ty b.2) (MkLoc (loc_atom (lty_loc b'.2)) (ren_pos Γ (loc_pos (lty_loc b.2)))))).
        { destruct b' as [y [ty [La ρa]]]. simpl in *. by rewrite Hty, Hpos. }
        rewrite Heq. simpl. apply (LtyAdq_ren Θ1); [|done]. apply (FrA_loc _ _ _ _ _ _ HF). cbn [expr_names pat_names]. apply elem_of_app. left.
        apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split; [right; by right; left|].
        apply elem_of_list_fmap. exists b. split; [done|]. by eapply elem_of_list_lookup_2.
      + apply (IH (P ++ Γ) sup1 e0' sup2 Θ1 Θ2 Ee); [|done]. rewrite HP. apply FrA_app_other; [apply binder_pairs_other|].
        apply (FrA_suffix _ _ _ used). eapply FrA_sub; [exact HF|]. simpl. set_solver.
  Qed.

  Corollary ExprAdq_freshen Θ sup e e1 :
    freshen sup e = Some e1 → NoDup sup → (∀ R, NRegion R ∈ sup → Θ !! R = None) →
    (∀ R, NRegion R ∈ expr_names e → NRegion R ∉ sup) → ExprAdq DD Θ e → ExprAdq DD Θ e1.
  Proof.
    intros Hfr Hnd Hsup Hnm He. unfold freshen in Hfr.
    destruct (fr [] e sup) as [[e1' [|? ?]]|] eqn:E; try done. injection Hfr as <-.
    apply ((proj1 ExprAdq_fr) e [] sup e1' [] Θ Θ E); [|done]. split_and!; [by intros R _|done| |done].
    intros R HR. by apply Hnm.
  Qed.

  (** ** The location substitution keeps adequacy *)

  Definition LSAdq (Θ : Theta) (σ : LocSubst) : Prop :=
    ∀ R ρ', ls_pos σ R = Some ρ' → ∃ τ τ', Θ !! R = Some τ ∧ Θ !! pos_region ρ' = Some τ' ∧ Declared DD τ' ∧
      TypeAt DD τ' (pos_path ρ') τ.

  Lemma LSAdq_ext Θ Θ' σ : ThetaExt Θ Θ' → LSAdq Θ σ → LSAdq Θ' σ.
  Proof.
    intros Hx H R ρ' Hρ. destruct (H R ρ' Hρ) as (τ & τ' & H1 & H2 & H3 & H4). exists τ, τ'. split_and!; try done; by apply Hx.
  Qed.

  Lemma LocAdq_ls Θ σ l : LSAdq Θ σ → LocAdq DD Θ l → LocAdq DD Θ (ls_loc σ l).
  Proof.
    intros Hs Hl. unfold ls_loc. destruct (ls_pos σ (pos_region (loc_pos l))) as [ρ'|] eqn:E; [|done].
    destruct (Hs _ _ E) as (τ & τ' & _ & H2 & H3 & _). exists τ'. simpl. by split.
  Qed.

  Lemma LtyCoherent_ls Θ σ t : LSAdq Θ σ → LtyCoherent DD Θ t → LtyCoherent DD Θ (ls_lty σ t).
  Proof.
    intros Hs (τR & HR & Hp & HT). unfold ls_lty, ls_loc. simpl.
    destruct (ls_pos σ (pos_region (loc_pos (lty_loc t)))) as [ρ'|] eqn:E; [|by exists τR].
    destruct (Hs _ _ E) as (τ & τ' & H1 & H2 & _ & H4). rewrite HR in H1. injection H1 as <-.
    exists τ'. simpl. split_and!; [done|by eapply PathOf_app|by eapply TypeAt_app].
  Qed.

  Lemma LtyAdq_ls Θ σ t : LSAdq Θ σ → LtyAdq DD Θ t → LtyAdq DD Θ (ls_lty σ t).
  Proof. intros Hs [Hl Hc]. split; [by apply LocAdq_ls|by apply LtyCoherent_ls]. Qed.

  Lemma ValAdq_ls Θ σ v : LSAdq Θ σ → ValAdq DD Θ v → ValAdq DD Θ (ls_val σ v).
  Proof. destruct v; simpl; [done|]. apply LocAdq_ls. Qed.

  Lemma LeAdq_ls Θ σ le : LSAdq Θ σ → LeAdq DD Θ le → LeAdq DD Θ (ls_le σ le).
  Proof.
    intros Hs. destruct le as [R τ|l K|t|l K j t]; simpl; [done|by apply LocAdq_ls|by apply LtyAdq_ls|].
    intros [Hl Ht]. split; [by apply LocAdq_ls|by apply LtyAdq_ls].
  Qed.

  Theorem ExprAdq_ls σ :
    (∀ e Θ, LSAdq Θ σ → ExprAdq DD Θ e → ExprAdq DD Θ (ls_expr σ e)) ∧
    (∀ p Θ, LSAdq Θ σ → PatAdq DD Θ p → PatAdq DD Θ (ls_pat σ p)).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ Θ, LSAdq Θ σ → ExprAdq DD Θ e → ExprAdq DD Θ (ls_expr σ e))
      (λ p, ∀ Θ, LSAdq Θ σ → PatAdq DD Θ p → PatAdq DD Θ (ls_pat σ p)));
      cbn [ls_expr ls_pat ExprAdq PatAdq].
    - intros v Θ Hs Hv. by apply ValAdq_ls.
    - intros f locs args Θ Hs [Hl Ha]. split.
      + apply Forall_fmap. eapply Forall_impl; [exact Hl|]. intros l. by apply LocAdq_ls.
      + apply Forall_fmap. eapply Forall_impl; [exact Ha|]. intros v. by apply ValAdq_ls.
    - intros K l args Θ Hs [Hl Ha]. split; [by apply LocAdq_ls|].
      apply Forall_fmap. eapply Forall_impl; [exact Ha|]. intros v. by apply ValAdq_ls.
    - intros x t e1 e2 IH1 IH2 Θ Hs (Ht & H1 & H2). split_and!; [by apply LtyAdq_ls|by apply IH1|by apply IH2].
    - intros l le e IH Θ Hs (Hl & Hle & He). split_and!; [by apply LocAdq_ls|by apply LeAdq_ls|by apply IH].
    - intros R τ e IH Θ Hs (HR & Hd & He). split_and!; [done|done|]. apply IH; [|done].
      apply (LSAdq_ext Θ); [by apply ThetaExt_insert_fresh|done].
    - intros v pats IH Θ Hs [Hv Hps]. split; [by apply ValAdq_ls|]. clear Hv.
      induction IH as [|p ps Hp _ IHps]; simpl; [done|]. destruct Hps as [Hp0 Hps]. split; [by apply Hp|by apply IHps].
    - intros K bs e IH Θ Hs [Hbs He]. split; [|by apply IH].
      apply Forall_fmap. eapply Forall_impl; [exact Hbs|]. intros b. simpl. by apply LtyAdq_ls.
  Qed.

  (** [σ]'s domain regions and targets at a T-App instance. *)
  Lemma ls_pos_some σ R ρ' : ls_pos σ R = Some ρ' →
    ∃ i q l, ls_roots σ !! i = Some q ∧ ls_targets σ !! i = Some l ∧ q.2 = R ∧ ρ' = loc_pos l.
  Proof.
    unfold ls_pos. destruct (head _) as [p|] eqn:E; simpl; [|done]. intros [= <-].
    apply head_Some_elem_of, elem_of_list_filter in E as [HR Hp]. apply elem_of_list_lookup in Hp as [i Hi].
    unfold ls_pairs in Hi. apply lookup_zip_with_Some in Hi as (q & l & -> & Hq & Hl). by exists i, q, l.
  Qed.

  Lemma dapp_LSAdq Θ ts locs nargs :
    SchemeForm ts → length (sch_args ts) = nargs → length locs = nargs + 1 →
    (∀ p, p ∈ scheme_pairs ts → Θ !! p.1 = Some p.2) →
    Forall (LocAdq DD Θ) locs →
    (∀ i a l', sch_args ts !! i = Some a → locs !! i = Some l' → TyAt DD Θ (loc_pos l') (lty_ty a)) →
    (∀ l', locs !! nargs = Some l' → TyAt DD Θ (loc_pos l') (lty_ty (sch_res ts))) →
    LSAdq Θ (dapp_sigma ts locs).
  Proof.
    intros (Hlq & Hqa & q0 & Hq0 & Hres) Hna Hnl Hroot Hladq Hargs Hout R ρ' Hρ.
    destruct (ls_pos_some _ _ _ Hρ) as (i & q & l & Hq & Hl & <- & ->). simpl in Hq, Hl.
    rewrite Forall_forall in Hladq. destruct (Hladq l (elem_of_list_lookup_2 _ _ _ Hl)) as (τ' & Hτ' & Hd).
    assert (Hi : i < nargs + 1) by (rewrite <-Hnl; by eapply lookup_lt_Some).
    destruct (decide (i < nargs)) as [Hlt|Hge].
    - destruct (lookup_lt_is_Some_2 (sch_args ts) i) as [a Ha]; [lia|].
      destruct (Hqa i a Ha) as (q' & Hq' & Hloc). rewrite Hq in Hq'. injection Hq' as <-.
      destruct (Hargs i a l Ha Hl) as (τ'' & Hτ'' & HT). rewrite Hτ' in Hτ''. injection Hτ'' as <-.
      exists (lty_ty a), τ'. split_and!; [|done|done|done].
      assert (Hp : lty_pair a ∈ scheme_pairs ts).
      { unfold scheme_pairs. right. apply elem_of_list_fmap. exists a. split; [done|]. by eapply elem_of_list_lookup_2. }
      pose proof (Hroot _ Hp) as H. unfold lty_pair in H. simpl in H. by rewrite Hloc in H.
    - assert (i = nargs) as -> by lia. rewrite Hna in Hq0. rewrite Hq in Hq0. injection Hq0 as <-.
      destruct (Hout l Hl) as (τ'' & Hτ'' & HT). rewrite Hτ' in Hτ''. injection Hτ'' as <-.
      exists (lty_ty (sch_res ts)), τ'. split_and!; [|done|done|done].
      assert (Hp : lty_pair (sch_res ts) ∈ scheme_pairs ts) by (unfold scheme_pairs; by left).
      pose proof (Hroot _ Hp) as H. unfold lty_pair in H. simpl in H. by rewrite Hres in H.
  Qed.

  (** ** The context *)

  Lemma NewAvoid_sub' Θ Θ' ns ms : NewAvoid Θ Θ' ms → (∀ n, n ∈ ns → n ∈ ms) → NewAvoid Θ Θ' ns.
  Proof. intros H Hs R H1 H2 Hn. apply (H R H1 H2). by apply Hs. Qed.

  Theorem ExprAdq_refill Θ Θ'' E r r'' :
    ThetaExt Θ Θ'' → NewAvoid Θ Θ'' (expr_binders (fill E r)) →
    ExprAdq DD Θ (fill E r) → ExprAdq DD Θ'' r'' → ExprAdq DD Θ'' (fill E r'').
  Proof.
    intros Hx. induction E as [|x t E IH e2]; simpl; [done|]. intros HN (Ht & H1 & H2) Hr. split_and!.
    - by apply (LtyAdq_mono DD Θ).
    - apply IH; [|done|done]. eapply NewAvoid_sub'; [exact HN|]. intros n Hn. right. apply elem_of_app. by left.
    - apply (proj1 (ExprAdq_ww DD) e2 Θ); [done| |done]. eapply NewAvoid_sub'; [exact HN|].
      intros n Hn. right. apply elem_of_app. by right.
  Qed.

  Lemma NewAvoid_refl Θ ns : NewAvoid Θ Θ ns.
  Proof. intros R H1 H2. rewrite H1 in H2. by destruct H2. Qed.

  (** ** The nine basic contractions *)

  (** The redex's own typing: a valid, clause-complete derivation at [Θ]. *)
  Definition RedexTyped (Θ : Theta) (r : Expr) (k : rtree TLabel) : Prop :=
    TValid DD FD k ∧ ClauseComplete k ∧ ∃ G Ω t Ω', tconcl k = JExp (MkEJ Θ G Ω r t Ω').

  Lemma RtAdq_same Θ S M r S'' M'' r'' :
    RtAdq DD Θ S M r FD → ExprAdq DD Θ r'' →
    (∀ R, NRegion R ∈ store_names S'' → NRegion R ∈ store_names S ∨ ∃ τ, Θ !! R = Some τ ∧ Declared DD τ) →
    (∀ R, NRegion R ∈ menv_names M'' → NRegion R ∈ menv_names M ∨ ∃ τ, Θ !! R = Some τ ∧ Declared DD τ) →
    RtAdq DD Θ S'' M'' r'' FD.
  Proof.
    intros (Hd & _ & Hb & Hr) He HS HM. split_and!; [|done|done|done].
    intros R [HR|[HR|HR]].
    - destruct (HS R HR) as [H|H]; [apply Hd; by left|done].
    - destruct (HM R HR) as [H|H]; [apply Hd; by right; left|done].
    - apply Hd. by right; right.
  Qed.

  Lemma letloc_menv Θ S M L ρ le e k c :
    RtAdq DD Θ S M (ELetLoc (MkLoc L ρ) le e) FD → pos_region (loc_pos k) = pos_region ρ →
    ∀ R, NRegion R ∈ menv_names (<[k := c]> M) → NRegion R ∈ menv_names M ∨ ∃ τ, Θ !! R = Some τ ∧ Declared DD τ.
  Proof.
    intros (_ & (Hl & _ & _) & _) Hk R HR. apply menv_names_insert_sub in HR as [HR|HR]; [by left|right].
    unfold loc_names, pos_names in HR. rewrite elem_of_cons, elem_of_list_singleton in HR.
    destruct HR as [[=]|[= ->]]. rewrite Hk. exact Hl.
  Qed.

  Lemma vec_subst_vals xs vs θ x u : vec_subst xs vs = Some θ → θ !! x = Some u → u ∈ vs.
  Proof.
    unfold vec_subst. destruct (decide _); [|discriminate]. intros [= <-] Hx.
    by apply elem_of_list_to_map_2, elem_of_zip_r in Hx.
  Qed.

  Theorem world_basic Θ S M E r Θ'' S'' M'' r'' k :
    BasicStep DD FD Θ S M E r Θ'' S'' M'' r'' →
    RedexTyped Θ r k → RtAdq DD Θ S M r FD →
    ThetaExt Θ Θ'' ∧ NewAvoid Θ Θ'' (expr_binders (fill E r)) ∧
    (∀ fd, fd ∈ FD → NewAvoid Θ Θ'' (expr_binders (fd_body fd))) ∧ RtAdq DD Θ'' S'' M'' r'' FD.
  Proof.
    intros Hst Hred Had. revert Hred Had.
    destruct Hst as [Θ S M E x t v e2 Hcd2
      |Θ S M E R τ e Rf Hfr
      |Θ S M E L R τ e Lf c HR Hc Hfr
      |Θ S M E L ρ L' K e Lf c Hc Hfr
      |Θ S M E L ρ L' K j τ' L0 e Lf c cj g Hc Hj Hg Hfr
      |Θ S M E L ρ τ' L' e Lf c c' Hc Hv Hfr
      |Θ S M E K l vs i CF Hc
      |Θ S M E ls pats i CF K τ τs κ bs eκ n m p d g f τf cj Lfs θ Hc Htag Hin Hκ Huniq Hn Hbn Hm Hp Hd0 Hτf Hcj Hg Hdj
         Hf0 Hfk Hpos HLn Hpk Hnda Hθ Hcdκ
      |Θ S M E fn locs vs ts xs e quant args res sup e1 θ Hfl Hts Hsf Hl1 Hl2 Hl3 Hcons Hlswf Hpk Hfr Hθ Hcde];
      intros (Hvk & Hcck & Gk & Ωk & tk & Ωk' & Hck) Had;
      try (split; [intros ? ? H; exact H|]; split; [apply NewAvoid_refl|]; split; [intros; apply NewAvoid_refl|]).
    - (* D-Let-Val: osub is ts, read off the redex's own typing *)
      destruct Gk as [Γk Σk Ck].
      pose proof (tree_Typing (DD := DD) (FD := FD) k Hvk) as HT. rewrite Hck in HT.
      destruct (lv_reduct DD FD Θ S M E Γk Σk Ck Ωk x t v e2 tk Ωk' HT) as (yf & _ & _ & _ & ->).
      pose proof Had as (Hd & (Ht & Hv & He2) & Hb & Hr).
      apply (RtAdq_same Θ S M (ELet x t (EVal v) e2)); [done| |by intros ? ?; left|by intros ? ?; left].
      by apply (proj1 (ts_adq x v yf DD)).
    - (* D-LetRegion *)
      destruct Hfr as [Hfresh Hdom]. assert (HRf : Θ !! Rf = None) by (apply not_elem_of_dom; by apply (Hdom Rf)).
      assert (Hfr' : FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf)) by (split; done).
      pose proof (fresh_transition_expr _ _ _ _ _ _ _ Hfr') as HnE. pose proof (fresh_transition_fd _ _ _ _ _ _ _ Hfr') as HnF.
      assert (Hx : ThetaExt Θ (<[Rf := τ]> Θ)) by by apply ThetaExt_insert_fresh.
      assert (Hnew : ∀ ns, NRegion Rf ∉ ns → NewAvoid Θ (<[Rf := τ]> Θ) ns).
      { intros ns Hns R' H1 H2 Hin. destruct (decide (R' = Rf)) as [->|Hne]; [done|].
        rewrite lookup_insert_ne in H2 by done. rewrite H1 in H2. by destruct H2. }
      split; [done|]. split; [apply Hnew; intros Hin; apply HnE; by apply expr_binders_names|].
      split; [intros fd Hfd; apply Hnew; intros Hin; apply HnF; apply (fd_names_in FD fd); [done|by apply expr_binders_names]|].
      destruct Had as (Hd & (HR & Hdecl & He) & Hb & Hr). split_and!.
      + intros R' HR'. destruct (Hd R' HR') as (τ0 & H0 & Hd0). exists τ0. split; [by apply Hx|done].
      + assert (HnoR : NRegion R ∉ expr_binders e).
        { apply ((proj1 ExprAdq_no_region_binder) e (<[R := τ]> Θ) R He). rewrite lookup_insert. by eexists. }
        rewrite (region_rename_textual R Rf e HnoR).
        assert (HnRf : NRegion Rf ∉ expr_names e) by (intros Hin; apply HnE, (wa_expr_names_fill E); simpl; by right).
        apply ((proj1 (ExprAdq_rg (rrepl R Rf) DD)) e (<[R := τ]> Θ)); [|by apply NInj_rrepl|done].
        intros R' HR'. destruct (decide (R' = R)) as [->|Hne]; [by rewrite rrepl_self, !lookup_insert|].
        rewrite rrepl_other by done. rewrite !lookup_insert_ne; [done|congruence|]. intros ->. done.
      + intros fd Hfd. apply (proj1 (ExprAdq_ww DD) (fd_body fd) Θ); [done| |by apply Hb].
        apply Hnew. intros Hin. apply HnF. apply (fd_names_in FD fd); [done|by apply expr_binders_names].
      + intros fd q Hfd Hq. apply Hx. by apply (Hr fd q).
    - (* D-LetLoc-Start *)
      apply (RtAdq_same Θ S M (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)); [done| |by intros ? ?; left|].
      + destruct Had as (_ & (_ & _ & He) & _). unfold atom_rename. apply (proj1 (cr_adq_rn DD)); [apply Forall_singleton; by eexists _, _|done].
      + eapply letloc_menv; [exact Had|done].
    - (* D-LetLoc-Advance-Tags *)
      apply (RtAdq_same Θ S M (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e)); [done| |by intros ? ?; left|].
      + destruct Had as (_ & (_ & _ & He) & _). unfold atom_rename. apply (proj1 (cr_adq_rn DD)); [apply Forall_singleton; by eexists _, _|done].
      + eapply letloc_menv; [exact Had|done].
    - (* D-LetLoc-Advance-Field *)
      apply (RtAdq_same Θ S M (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e));
        [done| |by intros ? ?; left|].
      + destruct Had as (_ & (_ & _ & He) & _). unfold atom_rename. apply (proj1 (cr_adq_rn DD)); [apply Forall_singleton; by eexists _, _|done].
      + eapply letloc_menv; [exact Had|done].
    - (* D-LetLoc-After *)
      apply (RtAdq_same Θ S M (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)); [done| |by intros ? ?; left|].
      + destruct Had as (_ & (_ & _ & He) & _). unfold atom_rename. apply (proj1 (cr_adq_rn DD)); [apply Forall_singleton; by eexists _, _|done].
      + eapply letloc_menv; [exact Had|done].
    - (* D-DataConstructor *)
      pose proof Had as (Hd & (Hl & Ha) & Hb & Hr).
      apply (RtAdq_same Θ S M (EData K l vs)); [done|exact Hl| |by intros ? ?; left].
      intros R HR. apply store_names_snoc' in HR as [HR|HR]; [by left|right]. simpl in HR.
      apply elem_of_list_singleton in HR. injection HR as ->. exact Hl.
    - (* D-Case: the exact osub representative, adequacy, the new map entries *)
      pose proof Had as (Hd & (Hls & Hps) & Hb & Hr).
      pose proof (cr_case_pat_adq DD _ _ _ _ _ Hκ (conj Hls Hps)) as [_ Heκ].
      assert (Hsafe : SafeAR θ (rn (case_ren bs Lfs) eκ)).
      { apply Forall_forall. intros nb Hnb Hsub. exfalso.
        rewrite (proj1 (proj1 rn_binders_calls eκ (case_ren bs Lfs))) in Hnb.
        apply elem_of_sub_names in Hsub as (x & u & Hxu & Hu).
        destruct (case_theta_vals _ _ _ _ _ _ _ _ _ Hθ Hxu) as (h & L & HL & _ & ->).
        unfold val_names, loc_names, pos_names in Hu. simpl in Hu.
        rewrite elem_of_cons, elem_of_list_singleton in Hu. destruct Hu as [ -> | -> ].
        - destruct Hpk as [_ Hpk]. rewrite Forall_forall in Hpk.
          assert (HfL : FreshForTransition Θ S M E (ECase (VLoc ls) pats) FD (NAtom L)).
          { apply Hpk. apply elem_of_list_fmap. exists L. split; [done|]. by eapply elem_of_list_lookup_2. }
          apply (fresh_transition_expr _ _ _ _ _ _ _ HfL). apply wa_expr_names_fill.
          apply (pat_names_in_case _ pats κ (PClause K bs eκ)); [done|]. cbn [expr_names pat_names]. apply elem_of_app. right.
          by apply expr_binders_names.
        - rewrite case_pos_region in Hnb. destruct Hls as (τl & Hτl & _).
          apply ((proj1 ExprAdq_no_region_binder) eκ Θ (pos_region (loc_pos ls)) Heκ); [by eexists|done]. }
      assert (Hosub : osub (footprint FD Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ)
                      = vsub θ (rn (case_ren bs Lfs) eκ)).
      { unfold osub. rewrite decide_True by done. apply vrep_nil. intros x u Hxu.
        destruct (case_theta_vals _ _ _ _ _ _ _ _ _ Hθ Hxu) as (h & L & _ & _ & ->). by eexists. }
      rewrite Hosub.
      apply (RtAdq_same Θ S M (ECase (VLoc ls) pats)); [done| |by intros ? ?; left|].
      + exact (case_reduct_adq DD Θ ls pats κ K bs eκ Lfs m n θ Hκ Hθ (conj Hls Hps)).
      + intros R HR. apply menv_names_union_sub in HR as [HR|HR]; [right|by left].
        apply elem_of_menv_names in HR as (l' & c0 & Hl' & Hnm). apply elem_of_list_to_map_2 in Hl'.
        unfold case_binds in Hl'. apply elem_of_zip_l in Hl'.
        apply elem_of_lookup_zip_with in Hl' as (h & L & ρ & -> & _ & Hρ).
        unfold case_poss in Hρ. apply list_lookup_fmap_Some in Hρ as (h' & _ & ->).
        unfold loc_names, pos_names in Hnm. simpl in Hnm. rewrite elem_of_cons, elem_of_list_singleton in Hnm.
        destruct Hnm as [[=]|[= ->]]. rewrite case_pos_region. exact Hls.
    - (* D-App *)
      pose proof Had as (Hd & (Hladq & Hvadq) & Hb & Hr). subst ts.
      destruct Gk as [Γk Σk Ck], Ωk as [Ak Nk Uk], Ωk' as [Ao No Uo].
      destruct (tinv_app k Θ _ _ fn locs vs tk _ Hvk Hck) as (ts0 & xs0 & ef0 & ks & -> & Hrule & Hlen & Hkids).
      pose proof Hrule as Hrule'. simpl in Hrule'.
      destruct Hrule' as (Hfl0 & _ & Hla & Hll & _ & Hty & Hlo & HTo & _).
      destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl0 Hfl) as (-> & -> & ->).
      destruct Hfl as (fd & Hfd & _ & Hsch & _ & Hbody & _).
      apply ClauseComplete_node in Hcck as [_ Hcck].
      assert (Hsig : LSAdq Θ (dapp_sigma (MkScheme quant args res) locs)).
      { apply (dapp_LSAdq Θ (MkScheme quant args res) locs (length vs)); [done|simpl; lia|lia| | | |].
        - intros q Hq. rewrite <-Hsch in Hq. by apply (Hr fd q Hfd).
        - done.
        - intros i a l' Ha Hl'. simpl in Ha.
          destruct (lookup_lt_is_Some_2 vs i) as [v Hv]; [apply lookup_lt_Some in Ha; simpl in Ha; lia|].
          destruct (lookup_lt_is_Some_2 ks i) as [kk Hkk]; [rewrite Hlen; by eapply lookup_lt_Some|].
          destruct (Hkids i v kk Hv Hkk) as (Hvkk & a' & l'' & Ha' & Hl'' & Hprem). simpl in Ha'.
          rewrite Ha in Ha'. injection Ha' as <-. rewrite Hl' in Hl''. injection Hl'' as <-.
          rewrite Forall_forall in Hcck. pose proof (Hcck kk (elem_of_list_lookup_2 _ _ _ Hkk)) as Hcckk.
          pose proof (lem_located_coherent (DD := DD) (FD := FD) kk Hvkk Hcckk) as Hag.
          apply ExpPrem_inv in Hprem as (Gc & Ac & Nc & Uc & Oc & Ekk & _). rewrite Ekk in Hag. exact Hag.
        - intros l' Hl'. rewrite Hlo in Hl'. injection Hl' as <-. rewrite <-Hty. exact HTo. }
      assert (He1 : ExprAdq DD Θ e1).
      { apply (ExprAdq_freshen Θ sup e e1 Hfr); [by destruct Hpk| | |rewrite <-Hbody; by apply Hb].
        - intros R HR. destruct Hpk as [_ Hpk]. rewrite Forall_forall in Hpk. destruct (Hpk _ HR) as [_ HnR].
          apply not_elem_of_dom. by apply HnR.
        - intros R HR Hin. destruct Hpk as [_ Hpk]. rewrite Forall_forall in Hpk.
          apply (fresh_transition_fd _ _ _ _ _ _ _ (Hpk _ Hin)). apply (fd_names_in FD fd); [done|by rewrite Hbody]. }
      apply (RtAdq_same Θ S M (EApp fn locs vs)); [done| |by intros ? ?; left|by intros ? ?; left].
      apply (proj1 (cr_adq_vsub DD)).
      + intros x u Hxu. rewrite Forall_forall in Hvadq. apply Hvadq. by apply (vec_subst_vals xs vs θ x).
      + by apply (proj1 (ExprAdq_ls _)).
  Qed.

  (** ** lem:world-adequacy *)

  (** The core: a valid, clause-complete derivation of the whole subject at
      [Θ] and adequacy for the runtime state and the declarations. *)
  Theorem world_adequacy_core t Θ G Ω e τ̂ Ω' S M Θ'' S'' M'' e'' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    RtAdq DD Θ S M e FD →
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'') →
    ThetaExt Θ Θ'' ∧ RtAdq DD Θ'' S'' M'' e'' FD.
  Proof.
    intros Hv Hcc Hc Had Hst.
    apply step_inv in Hst as (Θ0 & S0 & M0 & E & r & Θ1 & S1 & M1 & r'' & [= <- <- <- He] & [= <- <- <- ->] & Hb).
    subst e. destruct (descent_node E t Θ G Ω r τ̂ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & Hk & Hvk & Hck & _ & _).
    assert (Hred : RedexTyped Θ r k).
    { split_and!; [done|by apply (ClauseComplete_subtree t (ctx_addr E))|]. by exists G, Ω0, t0, Ω0'. }
    destruct Had as (Hd & Hwhole & Hbod & Hr).
    assert (Hadr : RtAdq DD Θ S M r FD) by (split_and!; [done|by apply (ExprAdq_fill (DD := DD) (Θ := Θ) E)|done|done]).
    destruct (world_basic Θ S M E r Θ'' S'' M'' r'' k Hb Hred Hadr) as (Hx & Hnw & _ & Hd'' & Hr'' & Hb'' & Hroot'').
    split; [done|]. split_and!; [done| |done|done].
    by apply (ExprAdq_refill Θ Θ'' E r r'').
  Qed.

  (** The same at the frame interface. *)
  Corollary world_adequacy_frame t Θ G Ω e τ̂ Ω' S M Θ'' S'' M'' e'' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    Adequate DD Θ (rt_frame S M e FD) →
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'') →
    ThetaExt Θ Θ'' ∧ Adequate DD Θ'' (rt_frame S'' M'' e'' FD).
  Proof.
    intros Hv Hcc Hc Had Hst. apply Adequate_rt in Had.
    destruct (world_adequacy_core t Θ G Ω e τ̂ Ω' S M Θ'' S'' M'' e'' Hv Hcc Hc Had Hst) as [Hx H].
    split; [done|]. by apply Adequate_rt.
  Qed.

  (** lem:world-adequacy, with the source's hypotheses: [⊢data], [⊢fun] at
      every declaration with a clause-complete body derivation, a
      clause-complete derivation of the judgment, and [Θ] adequate for the
      judgment, for [S;M;e] and for the declarations (one frame). Only the
      runtime part of the adequacy and the derivation are read. *)
  Theorem lem_world_adequacy t Θ G Ω e τ̂ Ω' S M Θ'' S'' M'' e'' :
    WfDecl DD →
    (∀ fd, fd ∈ FD → ∃ tf, TValid DD FD tf ∧ tconcl tf = JFun (MkFJ Θ fd) ∧
       ∀ kb, subtree_at tf [0] = Some kb → ClauseComplete kb) →
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    Adequate DD Θ (judg_frame G Ω (Some τ̂) (Some e) S M FD None) →
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'') →
    ThetaExt Θ Θ'' ∧ Adequate DD Θ'' (rt_frame S'' M'' e'' FD).
  Proof.
    intros _ _ Hv Hcc Hc Had Hst. apply RtAdq_of_judg in Had.
    destruct (world_adequacy_core t Θ G Ω e τ̂ Ω' S M Θ'' S'' M'' e'' Hv Hcc Hc Had Hst) as [Hx H].
    split; [done|]. by apply Adequate_rt.
  Qed.
End world.
