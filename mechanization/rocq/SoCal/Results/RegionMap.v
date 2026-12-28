(** * The region action: basic laws, occurrence, agreement, tree shape, lexical agreement

    - [rrepl R R_f] is not globally injective ([rrepl_not_injective]); it
      is injective off [R_f] ([rrepl_inj_off]) and agrees with the swap
      off [R_f] ([rrepl_rswp]).
    - Name occurrence at a node ([LabNOcc]): its judgment's subject,
      inputs, result, outputs (and a clause's scrutinee), and its rule
      data, T-App's declaration data included. It is stated for any name;
      region renaming reads it at regions.
    - Agreement ([rg_tree_agree]): two region maps that agree on every
      region a node names give, at the same target [Θ], trees equivalent
      node for node.
    - Tree shape ([label_at_rg], [IsNode_rg], [role_at_rg],
      [ClauseComplete_rg]): the region action keeps every address, rule,
      child order and role, and clause-completeness.
    - Lexical and textual ([region_rename_textual]): when no binder of [e]
      binds [R], the lexical renaming of D-LetRegion is the textual one.
      Both rename [start R] and every position; they differ at a
      [letregion] binding [R], which the lexical renaming leaves, with
      everything under it ([ex_lexical_textual] in the examples). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Deriv Results.Deriv Typing Results.Typing Rename Prepare KeyImage Results.KeyImage RegionMap
  Coherent Results.Coherent Results.OutputAtoms.

(** ** The two region maps *)

Lemma rrepl_not_injective R Rf : R ≠ Rf → rrepl R Rf R = rrepl R Rf Rf.
Proof. intros Hne. unfold rrepl. rewrite decide_True, decide_False; done. Qed.

Lemma rrepl_inj_off R Rf a b : a ≠ Rf → b ≠ Rf → rrepl R Rf a = rrepl R Rf b → a = b.
Proof. unfold rrepl. intros Ha Hb. repeat case_decide; congruence. Qed.

Lemma rrepl_rswp R Rf a : a ≠ Rf → rrepl R Rf a = rswp R Rf a.
Proof. unfold rrepl, rswp. intros Ha. repeat case_decide; congruence. Qed.

Lemma rswp_invol R Rf a : rswp R Rf (rswp R Rf a) = a.
Proof. unfold rswp. repeat case_decide; congruence. Qed.

Lemma rrepl_id R a : rrepl R R a = a.
Proof. unfold rrepl. case_decide; congruence. Qed.

Lemma rrepl_other R Rf a : a ≠ R → rrepl R Rf a = a.
Proof. unfold rrepl. intros. by rewrite decide_False. Qed.

Lemma rrepl_self R Rf : rrepl R Rf R = Rf.
Proof. unfold rrepl. by rewrite decide_True. Qed.

Global Instance rswp_cancel R Rf : Cancel (=) (rswp R Rf) (rswp R Rf).
Proof. intros a. apply rswp_invol. Qed.

Global Instance rswp_inj R Rf : Inj (=) (=) (rswp R Rf).
Proof. intros a b H. by rewrite <-(rswp_invol R Rf a), H, rswp_invol. Qed.

(** [Θ] after the renaming, at each region. *)
Lemma theta_ext_lookup R Rf Θ R' :
  theta_ext R Rf Θ !! R' =
    if decide (R' = Rf) then (match Θ !! R with Some τ => Some τ | None => Θ !! Rf end) else Θ !! R'.
Proof.
  unfold theta_ext. destruct (Θ !! R) as [τ|] eqn:E; case_decide; subst.
  - by rewrite lookup_insert.
  - by rewrite lookup_insert_ne.
  - done.
  - done.
Qed.

(** [Θ]'s entry at [R] is kept. *)
Lemma theta_ext_keeps R Rf Θ : R ≠ Rf → theta_ext R Rf Θ !! R = Θ !! R.
Proof. intros Hne. rewrite theta_ext_lookup. by rewrite decide_False. Qed.

Lemma theta_ext_target R Rf Θ τ : Θ !! R = Some τ → theta_ext R Rf Θ !! Rf = Some τ.
Proof. intros H. rewrite theta_ext_lookup, decide_True, H; done. Qed.

Lemma theta_ext_absent R Rf Θ : Θ !! R = None → theta_ext R Rf Θ = Θ.
Proof. unfold theta_ext. by intros ->. Qed.

(** ** Name occurrence at a node *)

Definition JNOcc (J : Judg) (n : Name) : Prop :=
  match J with
  | JExp j => n ∈ expr_names (ej_e j) ∨ StaticOcc (ej_ty j) (ej_in j) n ∨ n ∈ lty_names (ej_t j) ∨ OutOcc (ej_out j) n
  | JPat j => n ∈ pat_names (pj_pat j) ∨ StaticOcc (pj_ty j) (pj_in j) n ∨ n ∈ lty_names (pj_scrut j) ∨
              n ∈ lty_names (pj_t j) ∨ OutOcc (pj_out j) n
  | _ => False
  end.

Definition RuleNOcc (r : TRule) (n : Name) : Prop :=
  match r with
  | RLet mid => OutOcc mid n
  | RLetRegion A2 U2 => AEnvOcc A2 n ∨ n ∈ locset_names U2
  | RCase s => n ∈ lty_names s
  | RTags _ L0 => n = NAtom L0
  | RData _ Ls Ls' => n ∈ NAtom <$> (Ls ++ Ls')
  | RApp ts xs ef => n ∈ scheme_names ts ∨ n ∈ NVar <$> xs ∨ n ∈ expr_names ef
  | RFunDef Nb => n ∈ locset_names Nb
  | RProgram R L => n = NRegion R ∨ n = NAtom L
  | _ => False
  end.

Definition LabNOcc (lab : TLabel) (n : Name) : Prop := JNOcc (lconcl lab) n ∨ RuleNOcc (lrule lab) n.

(** [n] is fresh for a derivation: it occurs at no node, in its judgment
    or its rule data, and no node's region typing environment has it in
    its domain (meaningful for a region). *)
Definition DerivFresh (n : Name) (t : rtree TLabel) : Prop :=
  ∀ p lab, label_at t p = Some lab →
    ¬ LabNOcc lab n ∧ ∀ R, n = NRegion R → judg_theta (lconcl lab) !! R = None.

(** Derivation freshness, node by node. *)
Lemma DerivFresh_node n lab ks :
  DerivFresh n (RNode lab ks) ↔
  (¬ LabNOcc lab n ∧ ∀ R, n = NRegion R → judg_theta (lconcl lab) !! R = None) ∧ Forall (DerivFresh n) ks.
Proof.
  split.
  - intros H. split; [apply (H [] lab eq_refl)|]. apply Forall_lookup_2. intros i k Hk p lab' Hl.
    apply (H (i :: p)). unfold label_at in *. rewrite subtree_at_cons. simpl. by rewrite Hk.
  - intros [Hr Hks] [|i p] lab' Hl.
    + unfold label_at in Hl. simpl in Hl. by injection Hl as <-.
    + unfold label_at in Hl. rewrite subtree_at_cons in Hl. simpl in Hl. destruct (ks !! i) as [k|] eqn:Hk; [|done].
      exact (Forall_lookup_1 _ _ _ _ Hks Hk p lab' Hl).
Qed.

(** ** Agreement of two region maps *)

Section agree.
  Context (h1 h2 : Region → Region).

  Lemma rg_pos_agree ρ : h1 (pos_region ρ) = h2 (pos_region ρ) → rg_pos h1 ρ = rg_pos h2 ρ.
  Proof. unfold rg_pos. by intros ->. Qed.

  Lemma rg_loc_agree l : (∀ R, NRegion R ∈ loc_names l → h1 R = h2 R) → rg_loc h1 l = rg_loc h2 l.
  Proof. intros H. unfold rg_loc. f_equal. apply rg_pos_agree, H. by right; left. Qed.

  Lemma rg_lty_agree t : (∀ R, NRegion R ∈ lty_names t → h1 R = h2 R) → rg_lty h1 t = rg_lty h2 t.
  Proof. intros H. unfold rg_lty. f_equal. by apply rg_loc_agree. Qed.

  Lemma rg_le_agree le : (∀ R, NRegion R ∈ locexpr_names le → h1 R = h2 R) → rg_le h1 le = rg_le h2 le.
  Proof.
    destruct le; simpl; intros H.
    - f_equal. apply H. by left.
    - f_equal. apply rg_loc_agree. intros. by apply H.
    - f_equal. apply rg_lty_agree. intros. by apply H.
    - f_equal; [apply rg_loc_agree|apply rg_lty_agree]; intros R0 HR; apply H; set_solver.
  Qed.

  Lemma rg_val_agree v : (∀ R, NRegion R ∈ val_names v → h1 R = h2 R) → rg_val h1 v = rg_val h2 v.
  Proof. destruct v; simpl; intros H; [done|]. f_equal. by apply rg_loc_agree. Qed.

  Local Lemma fmap_agree {A B} (k1 k2 : A → B) (l : list A) : (∀ x, x ∈ l → k1 x = k2 x) → k1 <$> l = k2 <$> l.
  Proof. intros H. induction l as [|x l IH]; simpl; [done|]. f_equal; [apply H; by left|apply IH; set_solver]. Qed.

  Lemma rg_expr_agree e : (∀ R, NRegion R ∈ expr_names e → h1 R = h2 R) → rg_expr h1 e = rg_expr h2 e.
  Proof.
    induction e using Expr_ind' with
      (Q := λ p, (∀ R, NRegion R ∈ pat_names p → h1 R = h2 R) → rg_pat h1 p = rg_pat h2 p); simpl; intros Hn.
    - by rewrite rg_val_agree.
    - f_equal.
      + apply fmap_agree. intros l Hl. apply rg_loc_agree. intros R HR. apply Hn. apply elem_of_cons. right.
        apply elem_of_app. left. apply elem_of_list_join. exists (loc_names l). split; [done|]. by apply elem_of_list_fmap_1.
      + apply fmap_agree. intros v Hv. apply rg_val_agree. intros R HR. apply Hn. apply elem_of_cons. right.
        apply elem_of_app. right. apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1.
    - f_equal.
      + apply rg_loc_agree. intros R HR. apply Hn. unfold loc_names, pos_names in HR. set_solver.
      + apply fmap_agree. intros v Hv. apply rg_val_agree. intros R HR. apply Hn. do 2 apply elem_of_list_further.
        apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1.
    - rewrite rg_lty_agree, IHe1, IHe2; [done| | |]; intros R HR; apply Hn; set_solver.
    - rewrite rg_loc_agree, rg_le_agree, IHe; [done| | |]; intros; apply Hn; set_solver.
    - rewrite IHe, (Hn R); [done|by left|]. intros R' HR. apply Hn. set_solver.
    - rewrite rg_val_agree; [|intros R HR; apply Hn; set_solver]. f_equal.
      induction H as [|p pats Hp _ IHp]; simpl; [done|]. f_equal.
      + apply Hp. intros R HR. apply Hn. simpl. set_solver.
      + apply IHp. intros R HR. apply Hn. simpl in *. set_solver.
    - f_equal; [|apply IHe; intros R HR; apply Hn; set_solver].
      apply fmap_agree. intros [x t] Hb. unfold rg_binder. simpl. rewrite rg_lty_agree; [done|].
      intros R HR. apply Hn. apply elem_of_app. left. apply elem_of_list_join.
      exists (NVar x :: lty_names t). split; [by right|]. apply elem_of_list_fmap. by exists (x, t).
  Qed.

  Lemma rg_pat_agree p : (∀ R, NRegion R ∈ pat_names p → h1 R = h2 R) → rg_pat h1 p = rg_pat h2 p.
  Proof.
    destruct p as [K bs e]. simpl. intros Hn. f_equal; [|apply rg_expr_agree; intros R HR; apply Hn; set_solver].
    apply fmap_agree. intros [x t] Hb. unfold rg_binder. simpl. rewrite rg_lty_agree; [done|].
    intros R HR. apply Hn. apply elem_of_app. left. apply elem_of_list_join.
    exists (NVar x :: lty_names t). split; [by right|]. apply elem_of_list_fmap. by exists (x, t).
  Qed.

  Lemma rg_tenv_agree Γ : (∀ R, NRegion R ∈ tenv_names Γ → h1 R = h2 R) → rg_tenv h1 Γ = rg_tenv h2 Γ.
  Proof.
    intros H. apply map_eq. intros x. unfold rg_tenv. rewrite !lookup_fmap. destruct (Γ !! x) as [t|] eqn:Hx; [|done].
    simpl. f_equal. apply rg_lty_agree. intros R HR. apply H, elem_of_tenv_names. exists x, t. by split; [|right].
  Qed.

  Lemma rg_locset_agree X : (∀ R, NRegion R ∈ locset_names X → h1 R = h2 R) → rg_locset h1 X = rg_locset h2 X.
  Proof.
    intros H. apply set_eq. intros x. unfold rg_locset. rewrite !elem_of_map. split; intros (y & -> & Hy); exists y;
      split; try done; [|symmetry]; apply rg_loc_agree; intros R HR; apply H, elem_of_locset_names; by exists y.
  Qed.

  Lemma rg_cenv_agree C : (∀ R, NRegion R ∈ cenv_names C → h1 R = h2 R) → rg_cenv h1 C = rg_cenv h2 C.
  Proof.
    intros H. unfold rg_cenv. apply kimg_agree.
    - intros k v Hkv. apply rg_loc_agree. intros R HR. apply H, elem_of_cenv_names. exists k, v. by split; [|left].
    - intros k v Hkv. apply rg_le_agree. intros R HR. apply H, elem_of_cenv_names. exists k, v. by split; [|right].
  Qed.

  Lemma rg_aenv_agree A : (∀ R, AEnvOcc A (NRegion R) → h1 R = h2 R) → rg_aenv h1 A = rg_aenv h2 A.
  Proof.
    intros H. unfold rg_aenv. apply kimg_agree; [|done]. intros R s HR. apply H. exists R, s. by split; [|left].
  Qed.

  Lemma rg_tyctx_agree G : (∀ R, StaticOcc G (MkAlCtx ∅ ∅ ∅) (NRegion R) → h1 R = h2 R) → rg_tyctx h1 G = rg_tyctx h2 G.
  Proof.
    destruct G as [Γ Σ C]. intros H. unfold rg_tyctx. simpl. f_equal.
    - apply rg_tenv_agree. intros R HR. apply H. by left.
    - apply rg_locset_agree. intros R HR. apply H. by right; left.
    - apply rg_cenv_agree. intros R HR. apply H. by right; right; left.
  Qed.

  Lemma rg_alctx_agree Ω : (∀ R, OutOcc Ω (NRegion R) → h1 R = h2 R) → rg_alctx h1 Ω = rg_alctx h2 Ω.
  Proof.
    destruct Ω as [A N U]. intros H. unfold rg_alctx. simpl. f_equal.
    - apply rg_aenv_agree. intros R HR. apply H. by left.
    - apply rg_locset_agree. intros R HR. apply H. by right; left.
    - apply rg_locset_agree. intros R HR. apply H. by right; right.
  Qed.

  Lemma static_split G Ω n : StaticOcc G Ω n ↔ StaticOcc G (MkAlCtx ∅ ∅ ∅) n ∨ OutOcc Ω n.
  Proof.
    unfold StaticOcc, OutOcc. simpl. split.
    - intros [H|[H|[H|H]]]; [left; by left|left; by right; left|left; by right; right; left|by right].
    - intros [[H|[H|[H|[H|[H|H]]]]]|H].
      + by left.
      + by right; left.
      + by right; right; left.
      + destruct H as (? & ? & Hl & _). by rewrite lookup_empty in Hl.
      + apply elem_of_locset_names in H as (? & Hx & _). set_solver.
      + apply elem_of_locset_names in H as (? & Hx & _). set_solver.
      + by right; right; right.
  Qed.

  Lemma rg_lab_agree Θ' lab : (∀ R, LabNOcc lab (NRegion R) → h1 R = h2 R) → rg_lab h1 Θ' lab = rg_lab h2 Θ' lab.
  Proof.
    destruct lab as [r J]. intros H. unfold rg_lab. simpl. f_equal.
    - destruct r; simpl; try done; f_equal; try (apply rg_alctx_agree); try (apply rg_aenv_agree);
        try (apply rg_locset_agree); try (apply rg_lty_agree); intros R HR; apply H; right; simpl; auto.
    - destruct J as [j|j| |]; simpl; try done; f_equal; [destruct j|destruct j]; unfold rg_ej, rg_pj; simpl; f_equal.
      all: first [apply rg_tyctx_agree; intros R HR; apply H; left; simpl; right; left; apply static_split; by left
                 |apply rg_alctx_agree; intros R HR; apply H; left; simpl; right; left; apply static_split; by right
                 |apply rg_expr_agree; intros R HR; apply H; left; simpl; by left
                 |apply rg_pat_agree; intros R HR; apply H; left; simpl; by left
                 |apply rg_lty_agree; intros R HR; apply H; left; simpl; auto 6
                 |idtac].
      all: apply rg_alctx_agree; intros R HR; apply H; left; simpl; auto 6.
  Qed.

  Lemma child_theta_agree Θ' lab : (∀ R, LabNOcc lab (NRegion R) → h1 R = h2 R) →
    child_theta h1 Θ' lab = child_theta h2 Θ' lab.
  Proof.
    destruct lab as [r [j| | |]]; intros H; unfold child_theta; simpl; destruct r; try done.
    destruct j as [Θ G Ω e t Ω']; simpl. destruct e; try done. rewrite (H R); [done|]. left. simpl. left. by left.
  Qed.

  (** At every node: equivalent trees, node for node, at one target [Θ]. *)
  Theorem rg_tree_agree t Θ' :
    (∀ p lab R, label_at t p = Some lab → LabNOcc lab (NRegion R) → h1 R = h2 R) →
    rtree_rel LabelEq (rg_tree h1 Θ' t) (rg_tree h2 Θ' t).
  Proof.
    revert Θ'. induction t as [lab ks IH] using rtree_ind'. intros Θ' H. cbn [rg_tree].
    rewrite rtree_rel_node. split.
    - rewrite (rg_lab_agree Θ' lab); [reflexivity|]. intros R HR. by apply (H [] lab).
    - rewrite (child_theta_agree Θ' lab); [|intros R HR; by apply (H [] lab)].
      apply Forall2_same_length_lookup. split; [by rewrite !length_map|].
      intros i k1 k2 Hk1 Hk2. rewrite list_lookup_map_std in Hk1. rewrite list_lookup_map_std in Hk2.
      destruct (ks !! i) as [k|] eqn:Hk; simpl in Hk1, Hk2; [|done]. injection Hk1 as <-. injection Hk2 as <-.
      rewrite Forall_forall in IH. apply (IH k ltac:(by eapply elem_of_list_lookup_2)).
      intros p lab' R Hl HR. apply (H (i :: p) lab'); [|done]. unfold label_at in *. rewrite subtree_at_cons. simpl.
      by rewrite Hk.
  Qed.
End agree.

(** ** Tree shape *)

Section shape.
  Context (h : Region → Region).

  (** Every address of the original is an address of the renamed tree,
      at the renamed label read at some target [Θ], and conversely. *)
  Lemma subtree_at_rg t Θ' p :
    (subtree_at t p = None ↔ subtree_at (rg_tree h Θ' t) p = None) ∧
    ∀ u, subtree_at t p = Some u → ∃ Θp, subtree_at (rg_tree h Θ' t) p = Some (rg_tree h Θp u).
  Proof.
    revert t Θ'. induction p as [|i p IH]; intros [lab ks] Θ'; simpl.
    - split; [done|]. intros u [= <-]. by exists Θ'.
    - rewrite list_lookup_map_std. destruct (ks !! i) as [k|]; simpl; [apply IH|]. split; [done|]. by intros u.
  Qed.

  Lemma label_at_rg t Θ' p lab :
    label_at t p = Some lab → ∃ Θp, label_at (rg_tree h Θ' t) p = Some (rg_lab h Θp lab).
  Proof.
    unfold label_at. intros Hl. destruct (subtree_at t p) as [[lab' ks]|] eqn:E; simpl in Hl; [|done].
    injection Hl as <-. destruct (proj2 (subtree_at_rg t Θ' p) _ E) as [Θp ->]. by exists Θp.
  Qed.

  Lemma label_at_rg_inv t Θ' p lab' :
    label_at (rg_tree h Θ' t) p = Some lab' → ∃ Θp lab, label_at t p = Some lab ∧ lab' = rg_lab h Θp lab.
  Proof.
    unfold label_at. intros Hl. destruct (subtree_at t p) as [u|] eqn:E.
    - destruct (proj2 (subtree_at_rg t Θ' p) _ E) as [Θp Hs]. rewrite Hs in Hl. destruct u as [lab ks].
      simpl in Hl. injection Hl as <-. exists Θp, lab. by split.
    - apply (subtree_at_rg t Θ' p) in E. by rewrite E in Hl.
  Qed.

  Lemma IsNode_rg t Θ' p : IsNode (rg_tree h Θ' t) p ↔ IsNode t p.
  Proof.
    unfold IsNode. destruct (subtree_at t p) as [u|] eqn:E.
    - destruct (proj2 (subtree_at_rg t Θ' p) _ E) as [Θp ->]. split; by eexists.
    - apply (subtree_at_rg t Θ' p) in E. rewrite E. split; by intros [].
  Qed.

  Lemma rule_name_rg r : rule_name (rg_rule h r) = rule_name r.
  Proof. by destruct r. Qed.

  Lemma child_role_rg Θ' lab i : child_role (rg_lab h Θ' lab) i = child_role lab i.
  Proof. destruct lab as [r J]. unfold child_role. destruct r; simpl; try done. by destruct J. Qed.

  Lemma role_at_rg t Θ' p : role_at (rg_tree h Θ' t) p = role_at t p.
  Proof.
    unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [j|]; [|done].
    match goal with |- context [label_at t ?q] => destruct (label_at t q) as [lab|] eqn:E end.
    - destruct (label_at_rg t Θ' _ lab E) as [Θp ->]. simpl. by rewrite child_role_rg.
    - match goal with |- context [label_at (rg_tree h Θ' t) ?q] => destruct (label_at (rg_tree h Θ' t) q) as [lab'|] eqn:E' end;
        [|done].
      destruct (label_at_rg_inv t Θ' _ lab' E') as (Θp & lab & Hl & _). congruence.
  Qed.

  Lemma case_clauses_rg Θ' lab : case_clauses (rg_lab h Θ' lab) = case_clauses lab.
  Proof.
    destruct lab as [r J]. unfold case_clauses. destruct r; simpl; try done.
    destruct J as [[Θ G Ω e t Ω']| | |]; simpl; try done. destruct e; simpl; try done. by rewrite length_map.
  Qed.

  Lemma ClauseComplete_rg t Θ' : ClauseComplete (rg_tree h Θ' t) ↔ ClauseComplete t.
  Proof.
    unfold ClauseComplete. split.
    - intros H p lab n Hl Hn. destruct (label_at_rg t Θ' p lab Hl) as [Θp Hl']. apply (H p _ n Hl').
      by rewrite case_clauses_rg.
    - intros H p lab' n Hl Hn. destruct (label_at_rg_inv t Θ' p lab' Hl) as (Θp & lab & Hl0 & ->).
      rewrite case_clauses_rg in Hn. by apply (H p lab n).
  Qed.

  Lemma tconcl_rg t Θ' : tconcl (rg_tree h Θ' t) = rg_judg h Θ' (tconcl t).
  Proof. by destruct t. Qed.

  Lemma judg_theta_rg Θ' J : IsExpOrPat J → judg_theta (rg_judg h Θ' J) = Θ'.
  Proof. by destruct J. Qed.
End shape.

(** ** Lexical and textual region replacement *)

Section lexical.
  Context (R Rf : Region).
  Local Notation Γ1 := [(NRegion R, NRegion Rf)].

  Lemma ren_region_one a : ren_region Γ1 a = rrepl R Rf a.
  Proof.
    unfold ren_region, rrepl. simpl. destruct (decide (NRegion R = NRegion a)) as [[= ->]|Hne]; simpl.
    - by rewrite decide_True.
    - rewrite decide_False; [done|]. intros ->. by apply Hne.
  Qed.

  Lemma ren_atom_reg a : ren_atom Γ1 a = a.
  Proof. done. Qed.

  Lemma ren_pos_reg ρ : ren_pos Γ1 ρ = rg_pos (rrepl R Rf) ρ.
  Proof. unfold ren_pos, rg_pos. by rewrite ren_region_one. Qed.

  Lemma ren_loc_reg l : ren_loc Γ1 l = rg_loc (rrepl R Rf) l.
  Proof. unfold ren_loc, rg_loc. by rewrite ren_pos_reg. Qed.

  Lemma ren_lty_reg t : ren_lty Γ1 t = rg_lty (rrepl R Rf) t.
  Proof. unfold ren_lty, rg_lty. by rewrite ren_loc_reg. Qed.

  Lemma ren_le_reg le : ren_le Γ1 le = rg_le (rrepl R Rf) le.
  Proof. destruct le; simpl; rewrite ?ren_loc_reg, ?ren_lty_reg, ?ren_region_one; done. Qed.

  Lemma ren_val_reg v : ren_val Γ1 v = rg_val (rrepl R Rf) v.
  Proof. destruct v; simpl; [done|by rewrite ren_loc_reg]. Qed.

  Lemma shadow_reg ns : NRegion R ∉ ns → shadow ns Γ1 = Γ1.
  Proof. intros H. unfold shadow. rewrite filter_cons_True; [done|done]. Qed.

  (** Where no binder of [e] binds [R], the lexical renaming of
      D-LetRegion is the textual replacement. *)
  Theorem region_rename_textual e : NRegion R ∉ expr_binders e → region_rename R Rf e = rg_expr (rrepl R Rf) e.
  Proof.
    unfold region_rename.
    induction e using Expr_ind' with
      (Q := λ p, NRegion R ∉ pat_binders_names p → rn_pat Γ1 p = rg_pat (rrepl R Rf) p); simpl; intros Hb.
    - by rewrite ren_val_reg.
    - f_equal; apply list_fmap_ext; intros; [apply ren_loc_reg|apply ren_val_reg].
    - rewrite ren_loc_reg. f_equal. apply list_fmap_ext. intros. apply ren_val_reg.
    - rewrite ren_lty_reg, shadow_reg, IHe1, IHe2; [done|set_solver|set_solver|set_solver].
    - rewrite shadow_reg, IHe, ren_le_reg; [|set_solver|set_solver]. unfold rg_loc. by rewrite ren_pos_reg.
    - rewrite shadow_reg, IHe, rrepl_other; [done| |set_solver|set_solver]. intros ->. apply Hb. by left.
    - rewrite ren_val_reg. f_equal. induction H as [|p pats Hp _ IHp]; simpl; [done|].
      simpl in Hb. f_equal; [apply Hp; set_solver|apply IHp; set_solver].
    - rewrite shadow_reg, IHe; [|set_solver|].
      2:{ intros Hin. unfold binder_names in Hin. apply elem_of_list_join in Hin as (l & Hl & Hin).
          apply elem_of_list_fmap in Hin as (b & -> & _). set_solver. }
      f_equal. apply list_fmap_ext. intros i [x t] Hi. unfold rn_binder, rg_binder, rg_lty, rg_loc. simpl.
      by rewrite ren_pos_reg.
  Qed.
End lexical.
