(** * Type safety is equivariant; thm:equivariance assembled

    thm:equivariance's consequence for thm:type-safety, with its
    quantifiers:
    - the hypotheses of thm:type-safety hold of [P] at [b] iff they hold of
      [πP] at [πb] ([type_safety_hyps_pm]): consistent annotations
      ([Consistent_pm]), declared annotations ([DeclaredAnn_pm]), binder
      discipline ([SinglyBound_pm]), [Θ_{P;b}] ([program_theta_pm]: defined at
      [πP], [πb] exactly when at [P], [b], and then its image) and a
      T-Program derivation at it ([ProgDeriv_pm]), whose result type [τ] is
      unchanged and whose result location is carried on its own;
    - the initial configuration of [πP] at [πb] is the image of [P]'s at [b]
      ([init_cfg_pm]): the bootstrap binding is moved, its zero cursor
      [zero_cursor (b_ty b)] computed from the unchanged datatype;
    - a configuration is reachable from [P]'s initial one iff its image is
      reachable from [πP]'s ([reach_pm_iff]), and is well formed, a value, or
      able to step exactly when its image is ([SafeCfg_pm]);
    - so the conclusion holds of every configuration reachable from [P]'s
      initial one iff it holds of every configuration reachable from [πP]'s
      ([TypeSafeAt_pm]).

    The step item needs the variable bijection to fix [P]'s declared
    function names ([FixesFuns]); the hypotheses' transport does not. No
    termination or determinism is used or claimed.

    [thm_equivariance] bundles the three items and the corollary. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Syntax Names Results.Names Envs Results.Envs
  Resolve Traversal Rename Subst OpSubst Prepare Typing Results.Typing Deriv Admission Results.Admission StoreWF
  Dynamic Results.CfgPreservation Results.InitCfg Results.TypeSafety
  Perm Results.PermLaws Results.PermTyping Results.PermStore Results.PermCfg Results.PermOps Results.PermStep.

Section program.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  (** ** The program's region typing environment *)

  Lemma lty_pair_pm t : lty_pair (pm_lty pm t) = (pr pm (lty_pair t).1, (lty_pair t).2).
  Proof. done. Qed.

  Lemma BRel_pm P b R τ : BRel (pm_top pm P) (pm_boot pm b) (pr pm R) τ ↔ BRel P b R τ.
  Proof.
    unfold BRel. cbn [pm_top top_funs pm_boot b_reg b_ty]. unfold pm_funs. split.
    - intros [(fd & Hfd & Hp)|[(fd & a & Hfd & Ha & Hp)|Hp]].
      + apply elem_of_list_fmap in Hfd as (fd0 & -> & Hfd0). left. exists fd0. split; [done|].
        cbn [pm_fd fd_scheme pm_scheme sch_res] in Hp. rewrite lty_pair_pm in Hp.
        destruct (lty_pair (sch_res (fd_scheme fd0))) as [R0 τ0]. simpl in Hp. injection Hp as Hr <-.
        apply (inj _) in Hr. by subst.
      + apply elem_of_list_fmap in Hfd as (fd0 & -> & Hfd0). cbn [pm_fd fd_scheme pm_scheme sch_args] in Ha.
        apply elem_of_list_fmap in Ha as (a0 & -> & Ha0). right; left. exists fd0, a0. split_and!; [done|done|].
        rewrite lty_pair_pm in Hp. destruct (lty_pair a0) as [R0 τ0]. simpl in Hp. injection Hp as Hr <-.
        apply (inj _) in Hr. by subst.
      + injection Hp as Hr ->. apply (inj _) in Hr. subst. by right; right.
    - intros [(fd & Hfd & Hp)|[(fd & a & Hfd & Ha & Hp)|Hp]].
      + left. exists (pm_fd pm fd). split; [by apply elem_of_list_fmap_1|].
        cbn [pm_fd fd_scheme pm_scheme sch_res]. by rewrite lty_pair_pm, Hp.
      + right; left. exists (pm_fd pm fd), (pm_lty pm a). split_and!; [by apply elem_of_list_fmap_1| |].
        * cbn [pm_fd fd_scheme pm_scheme sch_args]. by apply elem_of_list_fmap_1.
        * by rewrite lty_pair_pm, Hp.
      + injection Hp as -> ->. by right; right.
  Qed.

  Lemma BRel_pm' P b R τ : BRel (pm_top pm P) (pm_boot pm b) R τ ↔ BRel P b (pr_inv pm R) τ.
  Proof. rewrite <-(pr_inv_r pm R) at 1. apply BRel_pm. Qed.

  Lemma Consistent_pm P b : Consistent (pm_top pm P) (pm_boot pm b) ↔ Consistent P b.
  Proof.
    unfold Consistent. split.
    - intros H R τ1 τ2 H1 H2. apply (H (pr pm R)); by apply BRel_pm.
    - intros H R τ1 τ2 H1 H2. rewrite BRel_pm' in H1, H2. exact (H _ _ _ H1 H2).
  Qed.

  Definition pm_pair (p : Region * Ty) : Region * Ty := (pr pm p.1, p.2).

  Lemma scheme_pairs_pm' ts : scheme_pairs (pm_scheme pm ts) = pm_pair <$> scheme_pairs ts.
  Proof. unfold scheme_pairs. cbn [pm_scheme sch_res sch_args]. rewrite fmap_cons, <-!list_fmap_compose. done. Qed.

  Lemma b_pairs_pm P b : b_pairs (pm_top pm P) (pm_boot pm b) = pm_pair <$> b_pairs P b.
  Proof.
    unfold b_pairs. cbn [pm_top top_funs pm_boot b_reg b_ty]. unfold pm_funs. rewrite fmap_app.
    f_equal. apply (mjoin_fmap_exact (λ fd, scheme_pairs (fd_scheme fd)) (λ fd, scheme_pairs (fd_scheme fd))).
    intros fd. apply scheme_pairs_pm'.
  Qed.

  Lemma PairsConsistent_pm l : PairsConsistent (pm_pair <$> l) ↔ PairsConsistent l.
  Proof.
    unfold PairsConsistent. rewrite Forall_fmap. apply Forall_iff. intros p1. simpl. rewrite Forall_fmap.
    apply Forall_iff. intros p2. simpl. split; intros H Heq; apply H; [by f_equal|]. by apply (inj (pr pm)).
  Qed.

  Theorem program_theta_pm P b : program_theta (pm_top pm P) (pm_boot pm b) = pm_theta pm <$> program_theta P b.
  Proof.
    unfold program_theta. rewrite b_pairs_pm.
    destruct (decide (PairsConsistent (b_pairs P b))) as [H|H].
    - rewrite decide_True by (by apply PairsConsistent_pm). simpl. f_equal. unfold pm_theta.
      rewrite kmap_list_to_map by apply _. f_equal; apply list_fmap_ext; by intros i [R τ] _.
    - rewrite decide_False; [done|]. by rewrite PairsConsistent_pm.
  Qed.

  (** ** Declared annotations *)

  Lemma AnnDeclared_pm DD : ∀ e, AnnDeclared DD (pm_expr pm e) ↔ AnnDeclared DD e.
  Proof.
    apply (Expr_ind' (λ e, AnnDeclared DD (pm_expr pm e) ↔ AnnDeclared DD e)
                     (λ p, PatAnnDeclared DD (pm_pat pm p) ↔ PatAnnDeclared DD p)); simpl; try done.
    - intros x t e1 e2 IH1 IH2. by rewrite IH1, IH2.
    - intros l le e IH. rewrite IH. by destruct le.
    - intros R τ e IH. by rewrite IH.
    - intros v pats IH. induction pats as [|p pats IHp]; simpl; [done|]. apply Forall_cons in IH as [Hp IH].
      rewrite Hp. by rewrite IHp.
  Qed.

  Lemma SchemeDeclared_pm DD ts : SchemeDeclared DD (pm_scheme pm ts) ↔ SchemeDeclared DD ts.
  Proof. unfold SchemeDeclared. cbn [pm_scheme sch_res sch_args]. by rewrite Forall_fmap. Qed.

  Theorem DeclaredAnn_pm P b : DeclaredAnn (pm_top pm P) (pm_boot pm b) ↔ DeclaredAnn P b.
  Proof.
    unfold DeclaredAnn. cbn [pm_top top_decls top_funs top_main pm_boot b_ty]. unfold pm_funs.
    rewrite (AnnDeclared_pm (top_decls P) (top_main P)), Forall_fmap.
    assert (Hf : Forall ((λ fd, AnnDeclared (top_decls P) (fd_body fd) ∧ SchemeDeclared (top_decls P) (fd_scheme fd))
                   ∘ pm_fd pm) (top_funs P) ↔
                 Forall (λ fd, AnnDeclared (top_decls P) (fd_body fd) ∧ SchemeDeclared (top_decls P) (fd_scheme fd))
                   (top_funs P)).
    { apply Forall_iff. intros fd. cbn [compose pm_fd fd_body fd_scheme].
      by rewrite (AnnDeclared_pm (top_decls P) (fd_body fd)), (SchemeDeclared_pm (top_decls P) (fd_scheme fd)). }
    by rewrite Hf.
  Qed.

  (** ** Binder discipline *)

  Theorem SinglyBound_pm P b : SinglyBound (pm_top pm P) (pm_boot pm b) ↔ SinglyBound P b.
  Proof.
    unfold SinglyBound. cbn [pm_top top_main top_funs pm_boot b_atom b_reg]. split.
    - intros H. apply (SinglyBoundAgainst_pm_fwd pm') in H.
      rewrite pm_expr_inv, pm_funs_inv in H. cbn [perm_inv pa pr] in H. by rewrite pa_inv_l, pr_inv_l in H.
    - apply SinglyBoundAgainst_pm_fwd.
  Qed.

  (** ** The program judgment and admission *)

  Lemma rlabel_pm t : rlabel (pm_tree pm t) = pm_lab pm (rlabel t).
  Proof. by destruct t. Qed.

  Theorem ProgDeriv_pm P b Θ t τ̂ Ω' :
    ProgDeriv P b Θ t τ̂ Ω' →
    ProgDeriv (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) (pm_tree pm t) (pm_lty pm τ̂) (pm_alctx pm Ω').
  Proof.
    intros [Hv Hl]. split.
    - exact (TValid_pm pm (top_decls P) (top_funs P) t Hv).
    - rewrite rlabel_pm, Hl. done.
  Qed.

  Theorem AdmittedWith_pm P b Θ t τ̂ Ω' :
    AdmittedWith P b Θ t τ̂ Ω' →
    AdmittedWith (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) (pm_tree pm t) (pm_lty pm τ̂) (pm_alctx pm Ω').
  Proof.
    intros (Hc & Hd & Hs & HΘ & Hp). split_and!.
    - by apply Consistent_pm.
    - by apply DeclaredAnn_pm.
    - by apply SinglyBound_pm.
    - by rewrite program_theta_pm, HΘ.
    - by apply ProgDeriv_pm.
  Qed.

  (** ** The initial configuration *)

  Theorem init_cfg_pm P b Θ : init_cfg (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) = pm_cfg pm (init_cfg P b Θ).
  Proof.
    unfold init_cfg, pm_cfg, init_menv. cbn [cf_theta cf_store cf_menv cf_expr pm_top top_decls top_main pm_boot
      b_atom b_reg b_ty]. f_equal. unfold pm_menv. rewrite kmap_singleton by apply _. done.
  Qed.

  (** ** Safety at a configuration *)

  Lemma ThetaExt_pm Θ Θ' : ThetaExt (pm_theta pm Θ) (pm_theta pm Θ') ↔ ThetaExt Θ Θ'.
  Proof.
    unfold ThetaExt. split.
    - intros H R τ HR. rewrite <-(lookup_pm_theta pm Θ') . apply H. by rewrite lookup_pm_theta.
    - intros H R τ HR. rewrite lookup_pm_theta' in HR |- *. by apply H.
  Qed.

  Lemma pm_expr_val e : (∃ v, pm_expr pm e = EVal v) ↔ ∃ v, e = EVal v.
  Proof.
    split; intros (v & Hv); [|subst; by eexists].
    destruct e; try discriminate. by eexists.
  Qed.
End program.

(** thm:type-safety's conclusion at one configuration [c]: [Θ ⊑ Θ_c], [c] is
    well formed at [τ], and is a value or steps, extending its [Θ]. *)
Definition SafeCfg (P : Top) (b : Boot) (Θ : Theta) (τ : Ty) (c : Cfg) : Prop :=
  ThetaExt Θ (cf_theta c) ∧ CfgWF (top_decls P) (top_funs P) b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ ∧
  ((∃ v, cf_expr c = EVal v) ∨
   ∃ Θk1 Sk1 Mk1 ek1, ThetaExt (cf_theta c) Θk1 ∧ Step (top_decls P) (top_funs P) c (MkCfg Θk1 Sk1 Mk1 ek1)).

(** thm:type-safety's conclusion, for every configuration reachable from the
    initial one at [Θ]. *)
Definition TypeSafeAt (P : Top) (b : Boot) (Θ : Theta) (τ : Ty) : Prop :=
  ∀ c, Steps (top_decls P) (top_funs P) (init_cfg P b Θ) c → SafeCfg P b Θ τ c.

Section safety.
  Context (pm : NamePerm) (P : Top) (b : Boot) (Θ : Theta) (τ : Ty).
  Local Notation pm' := (perm_inv pm).
  Local Notation DD := (top_decls P).
  Local Notation FD := (top_funs P).

  Theorem SafeCfg_pm c :
    FixesFuns pm FD → SafeCfg P b Θ τ c ↔ SafeCfg (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) τ (pm_cfg pm c).
  Proof.
    intros HF. destruct c as [Θk Sk Mk ek]. unfold SafeCfg, pm_cfg. cbn [cf_theta cf_store cf_menv cf_expr pm_top
      top_decls top_funs].
    rewrite ThetaExt_pm, <-(CfgWF_pm pm DD Θk FD b Sk Mk ek τ), pm_expr_val. split.
    - intros (Hx & Hw & [Hv|(Θ1 & S1 & M1 & e1 & H1 & Hs)]); split_and!; try done; [by left|]. right.
      exists (pm_theta pm Θ1), (pm_store pm S1), (pm_menv pm M1), (pm_expr pm e1). split; [by apply ThetaExt_pm|].
      exact (step_pm_fwd pm DD FD b Θk Sk Mk ek τ (MkCfg Θ1 S1 M1 e1) HF Hw Hs).
    - intros (Hx & Hw & [Hv|(Θ1 & S1 & M1 & e1 & H1 & Hs)]); split_and!; try done; [by left|]. right.
      destruct (step_pm_bwd pm DD FD b Θk Sk Mk ek τ _ HF Hw Hs) as ([Θ1' S1' M1' e1'] & Heq & Hs').
      injection Heq as -> -> -> ->. exists Θ1', S1', M1', e1'. split; [by apply (ThetaExt_pm pm)|exact Hs'].
  Qed.

  (** Reachability from the initial configuration, both ways. *)
  Theorem reach_pm_iff c :
    FixesFuns pm FD → CfgWF DD FD b Θ [] (init_menv DD b) (top_main P) τ →
    Steps DD FD (init_cfg P b Θ) c ↔
    Steps (top_decls (pm_top pm P)) (top_funs (pm_top pm P)) (init_cfg (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ))
      (pm_cfg pm c).
  Proof. intros HF Hw. rewrite init_cfg_pm. exact (steps_pm_iff pm DD FD b τ (init_cfg P b Θ) c HF Hw). Qed.

  Theorem TypeSafeAt_pm_fwd :
    FixesFuns pm FD → TypeSafeAt P b Θ τ → TypeSafeAt (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) τ.
  Proof.
    intros HF H c' Hs.
    assert (Hw : WFAt DD FD b τ (init_cfg P b Θ)) by (destruct (H _ (rtc_refl _ _)) as (_ & Hw & _); exact Hw).
    rewrite init_cfg_pm in Hs.
    destruct (steps_pm_bwd pm DD FD b τ _ c' HF Hw Hs) as (c & -> & Hs0).
    by apply SafeCfg_pm, H.
  Qed.
End safety.

(** The corollary: thm:type-safety's conclusion holds of every configuration
    reachable from [P]'s initial one at [b] iff it holds of every one
    reachable from [πP]'s at [πb]. *)
Theorem TypeSafeAt_pm pm P b Θ τ :
  FixesFuns pm (top_funs P) →
  TypeSafeAt P b Θ τ ↔ TypeSafeAt (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) τ.
Proof.
  intros HF. split; [by apply TypeSafeAt_pm_fwd|]. intros H.
  pose proof (TypeSafeAt_pm_fwd (perm_inv pm) (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) τ
    (FixesFuns_inv pm (top_funs P) HF) H) as H'.
  by rewrite pm_top_inv, pm_boot_inv, pm_theta_inv in H'.
Qed.

(** thm:type-safety's hypotheses, at the result datatype [τ]; the
    T-Program derivation's result location and outputs are existential. *)
Definition TypeSafetyHyps (P : Top) (b : Boot) (τ : Ty) : Prop :=
  Consistent P b ∧ DeclaredAnn P b ∧ SinglyBound P b ∧
  ∃ Θ t lres Ω', program_theta P b = Some Θ ∧ ProgDeriv P b Θ t (MkLTy τ lres) Ω'.

Lemma type_safety_hyps_pm_fwd pm P b τ : TypeSafetyHyps P b τ → TypeSafetyHyps (pm_top pm P) (pm_boot pm b) τ.
Proof.
  intros (Hc & Hd & Hs & Θ & t & lres & Ω' & HΘ & Hp). split_and!.
  - by apply Consistent_pm.
  - by apply DeclaredAnn_pm.
  - by apply SinglyBound_pm.
  - exists (pm_theta pm Θ), (pm_tree pm t), (pm_loc pm lres), (pm_alctx pm Ω'). split.
    + by rewrite program_theta_pm, HΘ.
    + exact (ProgDeriv_pm pm P b Θ t (MkLTy τ lres) Ω' Hp).
Qed.

(** The hypotheses of thm:type-safety hold of [P] at [b] iff they hold of
    [πP] at [πb], at the same result datatype. *)
Theorem type_safety_hyps_pm pm P b τ : TypeSafetyHyps P b τ ↔ TypeSafetyHyps (pm_top pm P) (pm_boot pm b) τ.
Proof.
  split; [apply type_safety_hyps_pm_fwd|]. intros H. apply (type_safety_hyps_pm_fwd (perm_inv pm)) in H.
  by rewrite pm_top_inv, pm_boot_inv in H.
Qed.

(** thm:type-safety at [πP], [πb], from [P]'s admission: its conclusion,
    read at the permuted program's own [Θ_{πP;πb}]. *)
Corollary type_safety_pm pm P b Θ t τ̂ Ω' :
  AdmittedWith P b Θ t τ̂ Ω' → TypeSafeAt (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) (lty_ty τ̂).
Proof.
  intros Ha c Hs. pose proof (AdmittedWith_pm pm P b Θ t τ̂ Ω' Ha) as Ha'. destruct c as [Θk Sk Mk ek].
  exact (thm_type_safety_at (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) (pm_tree pm t) (pm_lty pm τ̂) (pm_alctx pm Ω')
    Θk Sk Mk ek Ha' Hs).
Qed.

(** ** thm:equivariance *)

Theorem thm_equivariance (pm : NamePerm) (DD : Decls) (FD : list FunDecl) :
  (* item 1: typing, every judgment form, both directions, node for node (thm_equivariance_typing) *)
  ((∀ J, (∃ t, Derives DD FD t J) ↔ (∃ t, Derives DD (pm_funs pm FD) t (pm_judg pm J))) ∧
   (∀ J, Typing DD FD J ↔ Typing DD (pm_funs pm FD) (pm_judg pm J)) ∧
   (∀ t, TValid DD (pm_funs pm FD) (pm_tree pm t) ↔ TValid DD FD t) ∧
   (∀ t J, Derives DD FD t J → Derives DD (pm_funs pm FD) (pm_tree pm t) (pm_judg pm J)) ∧
   (∀ t p, IsNode (pm_tree pm t) p ↔ IsNode t p) ∧
   (∀ t p lab, label_at t p = Some lab →
      label_at (pm_tree pm t) p = Some (pm_lab pm lab) ∧ rule_name (lrule (pm_lab pm lab)) = rule_name (lrule lab) ∧
      judg_theta (lconcl (pm_lab pm lab)) = pm_theta pm (judg_theta (lconcl lab))) ∧
   (∀ t p, role_at (pm_tree pm t) p = role_at t p) ∧
   (∀ t, ClauseComplete (pm_tree pm t) ↔ ClauseComplete t) ∧
   (∀ J, (∃ t, Derives DD FD t J ∧ ClauseComplete t) ↔
         (∃ t, Derives DD (pm_funs pm FD) t (pm_judg pm J) ∧ ClauseComplete t))) ∧
  (* item 2: well-formedness, both directions *)
  (∀ b Θ S M e τ, CfgWF DD FD b Θ S M e τ ↔
     CfgWF DD (pm_funs pm FD) (pm_boot pm b) (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_expr pm e) τ) ∧
  (* item 3: steps, at well-formed configurations, the declared function names fixed *)
  (FixesFuns pm FD → ∀ b Θ S M e τ, CfgWF DD FD b Θ S M e τ →
     (∀ c', Step DD FD (MkCfg Θ S M e) c' ↔ Step DD (pm_funs pm FD) (pm_cfg pm (MkCfg Θ S M e)) (pm_cfg pm c')) ∧
     (∀ c'', Step DD (pm_funs pm FD) (pm_cfg pm (MkCfg Θ S M e)) c'' →
        ∃ c', c'' = pm_cfg pm c' ∧ Step DD FD (MkCfg Θ S M e) c') ∧
     (∀ c', Steps DD FD (MkCfg Θ S M e) c' ↔ Steps DD (pm_funs pm FD) (pm_cfg pm (MkCfg Θ S M e)) (pm_cfg pm c'))) ∧
  (* the corollary: thm:type-safety's hypotheses and conclusion *)
  (∀ P b τ, TypeSafetyHyps P b τ ↔ TypeSafetyHyps (pm_top pm P) (pm_boot pm b) τ) ∧
  (∀ P b Θ, program_theta (pm_top pm P) (pm_boot pm b) = pm_theta pm <$> program_theta P b ∧
     init_cfg (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) = pm_cfg pm (init_cfg P b Θ)) ∧
  (∀ P b Θ τ, FixesFuns pm (top_funs P) →
     TypeSafeAt P b Θ τ ↔ TypeSafeAt (pm_top pm P) (pm_boot pm b) (pm_theta pm Θ) τ).
Proof.
  split; [exact (thm_equivariance_typing pm DD FD)|].
  split_and!.
  - intros b Θ S M e τ. apply CfgWF_pm.
  - intros HF b Θ S M e τ Hw. split_and!.
    + intros c'. exact (step_pm_iff pm DD FD b Θ S M e τ c' HF Hw).
    + intros c''. exact (step_pm_bwd pm DD FD b Θ S M e τ c'' HF Hw).
    + intros c'. exact (steps_pm_iff pm DD FD b τ (MkCfg Θ S M e) c' HF Hw).
  - apply type_safety_hyps_pm.
  - intros P b Θ. split; [apply program_theta_pm|apply init_cfg_pm].
  - intros P b Θ τ HF. by apply TypeSafeAt_pm.
Qed.
