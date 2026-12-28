(** * Region-environment weakening (lem:world-weaken)

    Extending [Θ] to [Θ' ⊒ Θ] keeps a derivation, read node by node at the
    extended environment, and keeps the runtime predicates whose regions
    [Θ] covers.

    - Typing. [ww_tree Θ' t] is [t] with every node's [Θ] replaced: the
      root's by [Θ'], every other node's by [Θ'] followed by the extensions
      of the [letregion]s above it ([theta_at_ww]; [theta_at_valid] for [t]
      itself). Rules, rule data, subjects, every other component, premise
      order and node addresses are unchanged ([ww_corr]). It is valid when
      no region of [dom Θ' ∖ dom Θ] is a [letregion] binder of the subject
      ([TValid_ww]): T-LetRegion's [Θ(R)] undefined is the only negative
      reading of [Θ] at a region the rule does not otherwise read as
      defined. Function and program judgments need no further hypothesis:
      T-FunctionDef and T-Program ask their region in [dom Θ] themselves.
      Clause-completeness is a property of the shape and is kept
      separately ([ClauseComplete_ww]).
    - Runtime. Every predicate is monotone in [Θ] where it reads [Θ] only
      positively ([*_mono]). Equivalence needs coverage: [MCov] ([M]'s key
      regions in [dom Θ]) for everything that reads through resolution,
      [ACov] ([A]'s regions in [dom Θ]) for observations
      ([*_cov]). Frontiers are transported through their relational
      definition, the failure branch included ([Front_cov]); no totality is
      used.
    - Store well-formedness: each of the fourteen clauses is equivalent at
      [Θ] and [Θ'] under [MCov] and [ACov] ([StoreWF_cov]).
    - Adequacy survives under the same binder avoidance on the frame's
      subjects and bodies ([Adequate_ww]); coverage is then read off it
      ([Adequate_MCov], [Adequate_ACov]).

    No write log, [⊢data] or traversal hypothesis is needed: the clauses
    are defined at any store, and [VWF], [Valid], [WriteOnce], [WfDecl] take
    no [Θ]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Store Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Rename Results.Rename Resolve Alloc StoreWF.

(** ** Agreement at a region *)

Lemma ext_agree Θ Θ' R : ThetaExt Θ Θ' → is_Some (Θ !! R) → Θ' !! R = Θ !! R.
Proof. intros H [τ HR]. rewrite HR. by apply H. Qed.

Lemma ThetaExt_insert Θ Θ' R τ : ThetaExt Θ Θ' → ThetaExt (<[R := τ]> Θ) (<[R := τ]> Θ').
Proof.
  intros H R0 τ0. destruct (decide (R0 = R)) as [->|Hne]; [by rewrite !lookup_insert|].
  rewrite !lookup_insert_ne by done. apply H.
Qed.

Section agree.
  Context (DD : Decls).

  Lemma TyAt_agree Θ1 Θ2 ρ τ : Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → TyAt DD Θ1 ρ τ ↔ TyAt DD Θ2 ρ τ.
  Proof. intros H. unfold TyAt. by rewrite H. Qed.

  Lemma Observe_agree Θ1 Θ2 A R π o : Θ1 !! R = Θ2 !! R → Observe DD Θ1 A R π o ↔ Observe DD Θ2 A R π o.
  Proof. intros H. unfold Observe. by rewrite H. Qed.

  Lemma PathsAt_agree Θ1 Θ2 ρ π : Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → PathsAt DD Θ1 ρ π ↔ PathsAt DD Θ2 ρ π.
  Proof. intros H. unfold PathsAt. by setoid_rewrite (TyAt_agree _ _ ρ _ H). Qed.

  Lemma DescAt_agree Θ1 Θ2 ρ q : Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → DescAt DD Θ1 ρ q ↔ DescAt DD Θ2 ρ q.
  Proof. intros H. unfold DescAt. by rewrite H. Qed.

  Lemma PathsReg_agree Θ1 Θ2 R π : Θ1 !! R = Θ2 !! R → PathsReg DD Θ1 R π ↔ PathsReg DD Θ2 R π.
  Proof. intros H. unfold PathsReg. by rewrite H. Qed.

  Lemma StartedOnly_agree Θ1 Θ2 R L A : Θ1 !! R = Θ2 !! R → StartedOnly DD Θ1 R L A ↔ StartedOnly DD Θ2 R L A.
  Proof. intros H. unfold StartedOnly. by rewrite H. Qed.

  Lemma SeedSet_agree Θ1 Θ2 R L X : Θ1 !! R = Θ2 !! R → SeedSet DD Θ1 R L X ↔ SeedSet DD Θ2 R L X.
  Proof. intros H. unfold SeedSet. by setoid_rewrite (PathsReg_agree _ _ R _ H). Qed.

  Lemma ProgCtx_agree Θ1 Θ2 R L G : Θ1 !! R = Θ2 !! R → ProgCtx Θ1 R L G ↔ ProgCtx Θ2 R L G.
  Proof. intros H. unfold ProgCtx. by rewrite H. Qed.

  Lemma a_start_agree Θ1 Θ2 A R L : Θ1 !! R = Θ2 !! R → a_start DD Θ1 A R L = a_start DD Θ2 A R L.
  Proof. intros H. unfold a_start. by rewrite H. Qed.

  Lemma a_point_agree Θ1 Θ2 A R π L : Θ1 !! R = Θ2 !! R → a_point DD Θ1 A R π L = a_point DD Θ2 A R π L.
  Proof. intros H. unfold a_point. by rewrite H. Qed.

  Lemma a_desc_agree Θ1 Θ2 A R π L : Θ1 !! R = Θ2 !! R → a_desc DD Θ1 A R π L = a_desc DD Θ2 A R π L.
  Proof. intros H. unfold a_desc. by rewrite H. Qed.

  (** The readings that ask [Θ(R)] defined. *)
  Lemma TyAt_def Θ ρ τ : TyAt DD Θ ρ τ → is_Some (Θ !! pos_region ρ).
  Proof. by intros (τR & H & _). Qed.

  Lemma Observe_def Θ A R π o : Observe DD Θ A R π o → is_Some (Θ !! R).
  Proof. by intros (τR & H & _). Qed.

  Lemma Observe_key Θ A R π o : Observe DD Θ A R π o → is_Some (A !! R).
  Proof. by intros (τR & _ & _ & [[H _]|(f & L & H & _)]). Qed.

  Lemma a_desc_def Θ A R π L A1 : a_desc DD Θ A R π L = Some A1 → is_Some (Θ !! R).
  Proof. unfold a_desc. destruct (Θ !! R); simpl; [by eexists|done]. Qed.

  Lemma a_point_def Θ A R π L A1 : a_point DD Θ A R π L = Some A1 → is_Some (Θ !! R).
  Proof. unfold a_point. destruct (Θ !! R); simpl; [by eexists|done]. Qed.

  Lemma opt_rel_some_l {X} (Rel : X → X → Prop) o y : opt_rel Rel o (Some y) → ∃ x, o = Some x.
  Proof. destruct o; simpl; [by eexists|done]. Qed.

  (** Monotone readings: a defined reading at [Θ] is the same at [Θ']. *)
  Context (Θ Θ' : Theta) (Hext : ThetaExt Θ Θ').

  Lemma TyAt_mono ρ τ : TyAt DD Θ ρ τ → TyAt DD Θ' ρ τ.
  Proof. intros (τR & H & Ht). exists τR. split; [by apply Hext|done]. Qed.

  Lemma Observe_mono A R π o : Observe DD Θ A R π o → Observe DD Θ' A R π o.
  Proof. intros (τR & H & Hp & Ho). exists τR. split_and!; [by apply Hext|done|done]. Qed.

  Lemma ObsAt_mono A ρ o : ObsAt DD Θ A ρ o → ObsAt DD Θ' A ρ o.
  Proof. apply Observe_mono. Qed.

  Lemma PathsReg_mono R π : PathsReg DD Θ R π → PathsReg DD Θ' R π.
  Proof. intros (τR & H & Hp). exists τR. split; [by apply Hext|done]. Qed.

  Lemma PathsAt_mono ρ π : PathsAt DD Θ ρ π → PathsAt DD Θ' ρ π.
  Proof. intros (τ & H & Hp). exists τ. split; [by apply TyAt_mono|done]. Qed.

  Lemma DescAt_mono ρ q : DescAt DD Θ ρ q → DescAt DD Θ' ρ q.
  Proof. intros (τR & H & Hp). exists τR. split; [by apply Hext|done]. Qed.
End agree.

(** ** The transformed derivation *)

(** A judgment read at [Θ']: everything but its [Θ] unchanged. *)
Definition ww_judg (Θ' : Theta) (J : Judg) : Judg :=
  match J with
  | JExp (MkEJ _ G Ω e t Ω') => JExp (MkEJ Θ' G Ω e t Ω')
  | JPat (MkPJ _ s G Ω p t Ω') => JPat (MkPJ Θ' s G Ω p t Ω')
  | JFun (MkFJ _ fd) => JFun (MkFJ Θ' fd)
  | JProg (MkPrJ _ P t Ω') => JProg (MkPrJ Θ' P t Ω')
  end.

Definition ww_lab (Θ' : Theta) (lab : TLabel) : TLabel := MkTLabel (lrule lab) (ww_judg Θ' (lconcl lab)).

(** The extension a node makes for its premises: T-LetRegion's
    [R ↦ τ_ann], nothing at any other rule. *)
Definition lr_here (lab : TLabel) : list (Region * Ty) :=
  match lrule lab, lconcl lab with
  | RLetRegion _ _, JExp j => match ej_e j with ELetRegion R τa _ => [(R, τa)] | _ => [] end
  | _, _ => []
  end.

(** [Θ] followed by the extensions [bs], outermost first. *)
Definition ins_all (bs : list (Region * Ty)) (Θ : Theta) : Theta := foldl (λ Θ b, <[b.1 := b.2]> Θ) Θ bs.

(** The extensions of the [letregion]s strictly above the node at [p]. *)
Fixpoint lr_exts (t : rtree TLabel) (p : NodeAddr) : list (Region * Ty) :=
  match p, t with
  | [], _ => []
  | i :: p', RNode lab ks => lr_here lab ++ from_option (λ k, lr_exts k p') [] (ks !! i)
  end.

(** Every node at the root's [Θ'] followed by its enclosing extensions. *)
Fixpoint ww_tree (Θ' : Theta) (t : rtree TLabel) : rtree TLabel :=
  match t with
  | RNode lab ks => RNode (ww_lab Θ' lab) (List.map (ww_tree (ins_all (lr_here lab) Θ')) ks)
  end.

Lemma ww_tree_node Θ' lab ks : ww_tree Θ' (RNode lab ks) = RNode (ww_lab Θ' lab) (ww_tree (ins_all (lr_here lab) Θ') <$> ks).
Proof. done. Qed.

Lemma tconcl_ww Θ' t : tconcl (ww_tree Θ' t) = ww_judg Θ' (tconcl t).
Proof. by destruct t. Qed.

Lemma judg_theta_ww Θ' J : judg_theta (ww_judg Θ' J) = Θ'.
Proof. by destruct J as [[]|[]|[]|[]]. Qed.

Lemma ww_judg_theta J : ww_judg (judg_theta J) J = J.
Proof. by destruct J as [[]|[]|[]|[]]. Qed.

Lemma ww_judg_ww Θ1 Θ2 J : ww_judg Θ1 (ww_judg Θ2 J) = ww_judg Θ1 J.
Proof. by destruct J as [[]|[]|[]|[]]. Qed.

Lemma ins_all_app bs1 bs2 Θ : ins_all (bs1 ++ bs2) Θ = ins_all bs2 (ins_all bs1 Θ).
Proof. unfold ins_all. by rewrite foldl_app. Qed.

(** ** Correspondence: same shape, same rules and data, each node's [Θ] *)

Theorem subtree_at_ww Θ' t p : subtree_at (ww_tree Θ' t) p = ww_tree (ins_all (lr_exts t p) Θ') <$> subtree_at t p.
Proof.
  revert t Θ'. induction p as [|i p IH]; intros [lab ks] Θ'; [done|].
  rewrite ww_tree_node, !subtree_at_cons. cbn [lr_exts]. rewrite list_lookup_fmap.
  destruct (ks !! i) as [k|] eqn:Hk; simpl; [|done]. rewrite IH, ins_all_app. done.
Qed.

Corollary label_at_ww Θ' t p : label_at (ww_tree Θ' t) p = ww_lab (ins_all (lr_exts t p) Θ') <$> label_at t p.
Proof. unfold label_at. rewrite subtree_at_ww. destruct (subtree_at t p) as [[]|]; done. Qed.

Corollary IsNode_ww Θ' t p : IsNode (ww_tree Θ' t) p ↔ IsNode t p.
Proof.
  unfold IsNode. rewrite subtree_at_ww. destruct (subtree_at t p); simpl; split; intros H; try by eexists.
  all: by destruct H.
Qed.

(** At every address: the same rule and rule data, the same judgment but for
    its [Θ], which is [Θ'] followed by the enclosing extensions. *)
Theorem ww_corr Θ' t p lab :
  label_at t p = Some lab →
  ∃ lab', label_at (ww_tree Θ' t) p = Some lab' ∧ lrule lab' = lrule lab ∧
    lconcl lab' = ww_judg (ins_all (lr_exts t p) Θ') (lconcl lab) ∧
    judg_theta (lconcl lab') = ins_all (lr_exts t p) Θ'.
Proof.
  intros Hl. rewrite label_at_ww, Hl. eexists. split_and!; [done|done|done|]. simpl. apply judg_theta_ww.
Qed.

Theorem label_at_ww_inv Θ' t p lab' :
  label_at (ww_tree Θ' t) p = Some lab' → ∃ lab, label_at t p = Some lab ∧ lab' = ww_lab (ins_all (lr_exts t p) Θ') lab.
Proof. rewrite label_at_ww. destruct (label_at t p) as [lab|]; simpl; [|done]. intros [=<-]. by eexists. Qed.

Theorem theta_at_ww Θ' t p s' :
  subtree_at (ww_tree Θ' t) p = Some s' → judg_theta (tconcl s') = ins_all (lr_exts t p) Θ'.
Proof.
  rewrite subtree_at_ww. destruct (subtree_at t p) as [s|]; simpl; [|done]. intros [=<-].
  by rewrite tconcl_ww, judg_theta_ww.
Qed.

Section theta_at_valid.
  Context {DD : Decls} {FD : list FunDecl}.

  (** In a valid derivation, a premise's [Θ] is its conclusion's followed by
      the node's own extension. *)
  Lemma TValid_child_lr lab ks i k :
    TValid DD FD (RNode lab ks) → ks !! i = Some k → judg_theta (tconcl k) = ins_all (lr_here lab) (judg_theta (lconcl lab)).
  Proof.
    intros Hv Hk. destruct (TValid_child_theta lab ks i k Hv Hk) as [H|H].
    - rewrite H. destruct lab as [r J]. unfold lr_here. simpl.
      destruct r; try done. destruct J as [[Θ G [A N U] e t Ω']| | |]; try done. simpl. destruct e as [| | | | |R τa e0|]; try done.
      apply adequacy_LetRegion in Hv as (Hr & k' & -> & _ & Hp). destruct i as [|i]; [|done]. injection Hk as <-.
      apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc0 & _). rewrite Hc0 in H. simpl in H. exfalso. destruct Ω' as [A' N' U']. simpl in Hr. destruct Hr as (HR & _).
      assert (Hc : (<[R := τa]> Θ : Theta) !! R = Θ !! R) by (by rewrite H). rewrite lookup_insert, HR in Hc. done.
    - destruct H as (A2 & U2 & Θ & G & Ω & R & τa & e & t & Ω' & -> & H). by rewrite H.
  Qed.

  (** Each node of a valid derivation is at the root's [Θ] followed by its
      enclosing extensions. *)
  Theorem theta_at_valid t p s :
    TValid DD FD t → subtree_at t p = Some s → judg_theta (tconcl s) = ins_all (lr_exts t p) (judg_theta (tconcl t)).
  Proof.
    revert t. induction p as [|i p IH]; intros [lab ks] Hv Hs.
    - rewrite subtree_at_root in Hs. by injection Hs as <-.
    - rewrite subtree_at_cons in Hs. cbn [lr_exts]. destruct (ks !! i) as [k|] eqn:Hk; simpl in Hs; [|done].
      rewrite ins_all_app, (IH k); [|by eapply TValid_child|done]. f_equal. by eapply TValid_child_lr.
  Qed.
End theta_at_valid.

(** ** The binder-avoidance condition *)

(** The binders the hypothesis reads: the subject's; a function's body's;
    a program's main expression's and every body's. *)
Definition judg_binders (J : Judg) : list Name :=
  match J with
  | JExp j => expr_binders (ej_e j)
  | JPat j => pat_binders_names (pj_pat j)
  | JFun j => expr_binders (fd_body (fj_fd j))
  | JProg j => expr_binders (top_main (prj_top j)) ++ mjoin ((λ fd, expr_binders (fd_body fd)) <$> top_funs (prj_top j))
  end.

(** No region of [dom Θ' ∖ dom Θ] is among [ns]. *)
Definition NewAvoid (Θ Θ' : Theta) (ns : list Name) : Prop :=
  ∀ R, Θ !! R = None → is_Some (Θ' !! R) → NRegion R ∉ ns.

(** lem:world-weaken's hypotheses on [Θ']: an extension, and no new region a
    [letregion] binder of the subject. *)
Definition WWAvoid (Θ Θ' : Theta) (J : Judg) : Prop := ThetaExt Θ Θ' ∧ NewAvoid Θ Θ' (judg_binders J).

Lemma WWAvoid_child Θ Θ' ns J :
  ThetaExt Θ Θ' → NewAvoid Θ Θ' ns → judg_theta J = Θ → judg_binders J ⊆ ns → WWAvoid (judg_theta J) Θ' J.
Proof. intros H1 H2 -> H3. split; [done|]. intros R HR HR' Hin. apply (H2 R HR HR'). by apply H3. Qed.

Lemma WWAvoid_child_lr Θ Θ' R τ ns J :
  ThetaExt Θ Θ' → NewAvoid Θ Θ' (NRegion R :: ns) → judg_theta J = <[R := τ]> Θ → judg_binders J ⊆ ns →
  WWAvoid (judg_theta J) (<[R := τ]> Θ') J.
Proof.
  intros H1 H2 -> H3. split; [by apply ThetaExt_insert|].
  intros R0 HR HR' Hin. destruct (decide (R0 = R)) as [->|Hne]; [by rewrite lookup_insert in HR|].
  rewrite lookup_insert_ne in HR, HR' by done. apply (H2 R0 HR HR'). right. by apply H3.
Qed.

Lemma ExpPrem_shape Θ PG PA PN PU e t PO c :
  ExpPrem Θ PG PA PN PU e t PO c → judg_theta c = Θ ∧ judg_binders c = expr_binders e.
Proof. destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done. by intros (-> & _ & _ & _ & _ & -> & _). Qed.

Lemma PatPrem_shape Θ s PG PA PN PU p t PO c :
  PatPrem Θ s PG PA PN PU p t PO c → judg_theta c = Θ ∧ judg_binders c = pat_binders_names p.
Proof. destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done. by intros (-> & _ & _ & _ & _ & _ & -> & _). Qed.

Lemma ExpPrem_ww Θ Θ' PG PA PN PU e t PO c (PG' : TyCtx → Prop) (PA' : AEnv → Prop) (PN' : LocSet → Prop)
    (PO' : AlCtx → Prop) :
  ExpPrem Θ PG PA PN PU e t PO c → (∀ G, PG G → PG' G) → (∀ A, PA A → PA' A) → (∀ N, PN N → PN' N) →
  (∀ O, PO O → PO' O) → ExpPrem Θ' PG' PA' PN' PU e t PO' (ww_judg Θ' c).
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & HG & HA & HN & HU & -> & -> & HO) H1 H2 H3 H4. split_and!; auto.
Qed.

Lemma PatPrem_ww Θ Θ' s PG PA PN PU p t PO c :
  PatPrem Θ s PG PA PN PU p t PO c → PatPrem Θ' s PG PA PN PU p t PO (ww_judg Θ' c).
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & HG & HA & HN & HU & -> & -> & HO). by split_and!.
Qed.

(** ** Validity (lem:world-weaken, typing) *)

Section valid_ww.
  Context (DD : Decls) (FD : list FunDecl).

  Theorem TValid_ww t Θ' :
    TValid DD FD t → WWAvoid (judg_theta (tconcl t)) Θ' (tconcl t) → TValid DD FD (ww_tree Θ' t).
  Proof.
    revert Θ'. induction t as [lab ks IH] using rtree_ind'. intros Θ' Hv HW.
    assert (IHk : ∀ i k Θk, ks !! i = Some k → TValid DD FD k → WWAvoid (judg_theta (tconcl k)) Θk (tconcl k) →
      TValid DD FD (ww_tree Θk k)).
    { intros i k Θk Hk. rewrite Forall_forall in IH. apply IH. by eapply elem_of_list_lookup_2. }
    rewrite ww_tree_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ G Ω e t Ω']. destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta] in Hext.
      apply adequacy_Var in Hv as [Hr ->]. unfold ww_lab. cbn [ww_judg lrule lconcl]. apply adequacy_Var. split; [|done].
      destruct e as [[z|l]| | | | | |]; try done. destruct G as [Γ Σ C]. destruct Hr as (Hz & HS & HT & HΩ).
      split_and!; [done|done|by eapply TyAt_mono|done].
    - (* T-Concrete-Loc *)
      destruct j as [Θ G Ω e t Ω']. destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta] in Hext.
      apply adequacy_ConcLoc in Hv as [Hr ->]. unfold ww_lab. cbn [ww_judg lrule lconcl]. apply adequacy_ConcLoc. split; [|done].
      destruct e as [[z|l]| | | | | |]; try done. destruct G as [Γ Σ C]. destruct Hr as (Hl & HS & HT & HΩ).
      split_and!; [done|done|by eapply TyAt_mono|done].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e] in Hext, HN.
      apply adequacy_App in Hv as (Hr & Hlen & Hks).
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_App. split_and!.
      + simpl in Hr |- *. destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
        split_and!; try done; [by eapply TyAt_mono|by eapply ObsAt_mono].
      + by rewrite length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk as <-. destruct (Hks i v k0 Hvi Hk0) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply (IHk i k0 Θ' Hk0 Hv0). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [H1 H2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact H1|]. rewrite H2. cbn [expr_binders]. set_solver.
        * exists a, l'. split_and!; [done|done|]. rewrite tconcl_ww. by eapply ExpPrem_ww.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e] in Hext, HN.
      apply adequacy_Data in Hv as (Hr & Hlen & Hks).
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_Data. split_and!.
      + simpl in Hr |- *.
        destruct Hr as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17 & D18 & D19 & D20).
        assert (Hag : Θ' !! pos_region (loc_pos l) = Θ !! pos_region (loc_pos l)).
        { apply ext_agree; [done|]. by eapply TyAt_def. }
        split_and!; try done.
        * by eapply TyAt_mono.
        * intros Hp. destruct (D14 Hp) as (a & ? & Ho). exists a. split; [done|]. by eapply ObsAt_mono.
        * intros Hp. destruct (D15 Hp) as (a & ? & Ho & ?). exists a. split_and!; [done| |done]. by eapply ObsAt_mono.
        * by rewrite (a_desc_agree _ Θ' Θ).
      + by rewrite length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk as <-. destruct (Hks i v k0 Hvi Hk0) as (Hv0 & H1 & H2).
        split_and!.
        * apply (IHk i k0 Θ' Hk0 Hv0). destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
             eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
             eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. rewrite tconcl_ww. by eapply ExpPrem_ww.
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. rewrite tconcl_ww. by eapply ExpPrem_ww.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e] in Hext, HN.
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_Let. exists (ww_tree Θ' k0), (ww_tree Θ' k1). split_and!.
      + done.
      + apply (IHk 0 k0 Θ' eq_refl Hv0). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ H0) as [E1 E2].
        eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
      + apply (IHk 1 k1 Θ' eq_refl Hv1). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ H1) as [E1 E2].
        eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
      + rewrite tconcl_ww. by eapply ExpPrem_ww.
      + rewrite tconcl_ww. by eapply ExpPrem_ww.
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta pj_theta judg_binders pj_pat] in Hext, HN.
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp).
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_Pattern. split; [exact Hr|].
      exists (ww_tree Θ' k). split_and!; [done| |].
      + apply (IHk 0 k Θ' eq_refl Hvk). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
        eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [pat_binders_names]. set_solver.
      + rewrite tconcl_ww. by eapply ExpPrem_ww.
    - (* T-Case *)
      destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e] in Hext, HN.
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hks).
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_Case. split_and!.
      + exact Hr.
      + by rewrite length_fmap.
      + exists (ww_tree Θ' k0). split_and!.
        * by rewrite list_lookup_fmap, Hk0.
        * apply (IHk 0 k0 Θ' Hk0 Hv0). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp0) as [E1 E2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
        * rewrite tconcl_ww. by eapply ExpPrem_ww.
      + intros i p k Hpi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! S i) as [k1|] eqn:Hk1; [|done].
        injection Hk as <-. destruct (Hks i p k1 Hpi Hk1) as (Hv1 & Hp1). split.
        * apply (IHk _ k1 Θ' Hk1 Hv1). destruct (PatPrem_shape _ _ _ _ _ _ _ _ _ _ Hp1) as [E1 E2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders].
          intros n Hn. apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
          apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
        * rewrite tconcl_ww. by eapply PatPrem_ww.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e] in Hext, HN.
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp).
      destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6).
      assert (Hag : Θ' !! R = Θ !! R) by (apply ext_agree; [done|by eexists]).
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_Start. split.
      + split_and!; try done; [by eapply ObsAt_mono|by apply Hext].
      + exists (ww_tree Θ' k). split_and!; [done| |].
        * apply (IHk 0 k Θ' eq_refl Hvk). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
        * rewrite tconcl_ww. eapply ExpPrem_ww; [exact Hp|auto| |auto|auto].
          -- intros A0. by rewrite (a_start_agree _ Θ' Θ).
          -- intros N0 HN0 x. cbv beta in HN0 |- *. rewrite HN0. by setoid_rewrite (PathsReg_agree _ Θ' Θ R _ Hag).
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e] in Hext, HN.
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      assert (Hag : Θ' !! pos_region (loc_pos l) = Θ !! pos_region (loc_pos l)).
      { apply ext_agree; [done|]. by eapply Observe_def. }
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_Tags. split.
      + simpl. split_and!; try done.
        * by eapply ObsAt_mono.
        * destruct H4 as (τρ & Hτ & Hrest). exists τρ. split; [by eapply TyAt_mono|done].
        * intros κ π' Lx Hpa. apply H6. by apply (PathsAt_agree _ Θ' Θ).
      + exists (ww_tree Θ' k). split_and!; [done| |].
        * apply (IHk 0 k Θ' eq_refl Hvk). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
        * rewrite tconcl_ww. eapply ExpPrem_ww; [exact Hp|auto| |auto|auto].
          -- intros A0. by rewrite (a_desc_agree _ Θ' Θ).
          -- intros N0 HN0 x. cbv beta in HN0 |- *. rewrite HN0. setoid_rewrite (DescAt_agree _ Θ' Θ _ _ Hag).
             by setoid_rewrite (PathsAt_agree _ Θ' Θ _ _ Hag).
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e] in Hext, HN.
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      assert (Hag : Θ' !! pos_region (loc_pos l) = Θ !! pos_region (loc_pos l)).
      { apply ext_agree; [done|]. by eapply Observe_def. }
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_Field. split.
      + simpl. split_and!; try done. by eapply ObsAt_mono.
      + exists (ww_tree Θ' k). split_and!; [done| |].
        * apply (IHk 0 k Θ' eq_refl Hvk). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
        * rewrite tconcl_ww. eapply ExpPrem_ww; [exact Hp|auto| |auto|auto].
          intros A0. by rewrite (a_point_agree _ Θ' Θ).
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e] in Hext, HN.
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      assert (Hag : Θ' !! pos_region (loc_pos l) = Θ !! pos_region (loc_pos l)).
      { apply ext_agree; [done|]. by eapply Observe_def. }
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_After. split.
      + simpl. split_and!; try done.
        * by eapply ObsAt_mono.
        * by eapply TyAt_mono.
        * intros πc Lx Hpa. apply H8. by apply (PathsAt_agree _ Θ' Θ).
      + exists (ww_tree Θ' k). split_and!; [done| |].
        * apply (IHk 0 k Θ' eq_refl Hvk). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. cbn [expr_binders]. set_solver.
        * rewrite tconcl_ww. eapply ExpPrem_ww; [exact Hp|auto| |auto|auto].
          -- intros A0. by rewrite (a_desc_agree _ Θ' Θ).
          -- intros N0 HN0 x. cbv beta in HN0 |- *. rewrite HN0. by setoid_rewrite (DescAt_agree _ Θ' Θ _ _ Hag).
    - (* T-LetRegion: the binder is not a new region *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & [A' N' U'] & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta ej_theta judg_binders ej_e expr_binders] in Hext, HN.
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
      assert (H1' : Θ' !! R = None).
      { destruct (Θ' !! R) eqn:E; [|done]. exfalso. apply (HN R H1); [by eexists|]. by left. }
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl ej_e fst snd].
      apply adequacy_LetRegion. split.
      + simpl. by split_and!.
      + exists (ww_tree (<[R := τa]> Θ') k). split_and!; [done| |].
        * apply (IHk 0 k _ eq_refl Hvk). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
          eapply WWAvoid_child_lr; [exact Hext|exact HN|exact E1|]. by rewrite E2.
        * rewrite tconcl_ww. by eapply ExpPrem_ww.
    - (* T-FunctionDef *)
      destruct Hs as (Nb & Θ & fd & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta fj_theta judg_binders fj_fd] in Hext, HN.
      apply adequacy_FunDef in Hv as (Hr & k & -> & Hvk & Hp).
      set (R := pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) in *.
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6).
      assert (Hag : Θ' !! R = Θ !! R) by (apply ext_agree; [done|destruct H5 as [τR H5]; by eexists]).
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_FunDef. split.
      + simpl. fold R. split_and!; try done.
        * destruct H5 as [τR H5]. exists τR. by apply Hext.
        * intros x Hx. setoid_rewrite (PathsReg_agree _ Θ' Θ _ _ Hag). by apply H6.
      + exists (ww_tree Θ' k). split_and!; [done| |].
        * apply (IHk 0 k Θ' eq_refl Hvk). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. by rewrite E2.
        * rewrite tconcl_ww. eapply ExpPrem_ww; [exact Hp|auto| | |].
          -- intros A0. fold R. by rewrite (StartedOnly_agree _ Θ' Θ _ _ _ Hag).
          -- intros N0. fold R. by rewrite (SeedSet_agree _ Θ' Θ _ _ _ Hag).
          -- intros O. cbv beta. fold R. by rewrite (StartedOnly_agree _ Θ' Θ _ _ _ Hag).
    - (* T-Program *)
      destruct Hs as (R & L & Θ & P & t & [A' N' U'] & ->).
      destruct HW as [Hext HN]. cbn [tconcl rlabel lconcl judg_theta prj_theta judg_binders prj_top] in Hext, HN.
      apply adequacy_Program in Hv as (Hr & Hlen & Hfs & (k & Hk & Hvk & Hp)).
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      assert (Hag : Θ' !! R = Θ !! R) by (apply ext_agree; [done|destruct H7 as [τR H7]; by eexists]).
      unfold ww_lab. cbn [ww_judg lrule lconcl lr_here ins_all foldl].
      apply adequacy_Program. split_and!.
      + split_and!; try done.
        * destruct H7 as [τR H7]. exists τR. by apply Hext.
        * intros x Hx. setoid_rewrite (PathsReg_agree _ Θ' Θ _ _ Hag). by apply H8.
      + by rewrite length_fmap.
      + intros i fd k' Hfd Hk'. rewrite list_lookup_fmap in Hk'. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk' as <-. destruct (Hfs i fd k0 Hfd Hk0) as [Hv0 Hc0]. split.
        * apply (IHk i k0 Θ' Hk0 Hv0). eapply WWAvoid_child; [exact Hext|exact HN|by rewrite Hc0|].
          rewrite Hc0. cbn [judg_binders fj_fd]. intros n Hn. apply elem_of_app. right.
          apply elem_of_list_join. exists (expr_binders (fd_body fd)). split; [done|].
          apply elem_of_list_fmap. exists fd. split; [done|]. by eapply elem_of_list_lookup_2.
        * by rewrite tconcl_ww, Hc0.
      + exists (ww_tree Θ' k). split_and!.
        * by rewrite list_lookup_fmap, Hk.
        * apply (IHk _ k Θ' Hk Hvk). destruct (ExpPrem_shape _ _ _ _ _ _ _ _ _ Hp) as [E1 E2].
          eapply WWAvoid_child; [exact Hext|exact HN|exact E1|]. rewrite E2. set_solver.
        * rewrite tconcl_ww. eapply ExpPrem_ww; [exact Hp| | | |auto].
          -- intros G. by rewrite (ProgCtx_agree Θ' Θ _ _ _ Hag).
          -- intros A0. by rewrite (StartedOnly_agree _ Θ' Θ _ _ _ Hag).
          -- intros N0. by rewrite (SeedSet_agree _ Θ' Θ _ _ _ Hag).
  Qed.
End valid_ww.

(** ** Clause-completeness and roles, kept separately *)

Lemma case_clauses_ww Θ' lab : case_clauses (ww_lab Θ' lab) = case_clauses lab.
Proof. destruct lab as [r J]. unfold case_clauses, ww_lab. simpl. destruct r; try done; by destruct J as [[]|[]|[]|[]]. Qed.

(** Clause-completeness reads only the shape and the subjects: it holds of
    the transformed tree exactly when it holds of [t], valid or not. *)
Theorem ClauseComplete_ww Θ' t : ClauseComplete (ww_tree Θ' t) ↔ ClauseComplete t.
Proof.
  split; intros H p lab n Hl Hn.
  - apply (H p (ww_lab (ins_all (lr_exts t p) Θ') lab)); [by rewrite label_at_ww, Hl|by rewrite case_clauses_ww].
  - apply label_at_ww_inv in Hl as (l0 & Hl0 & ->). rewrite case_clauses_ww in Hn. by apply (H p l0).
Qed.

Lemma child_role_ww Θ' lab i : child_role (ww_lab Θ' lab) i = child_role lab i.
Proof. destruct lab as [r J]. unfold child_role, ww_lab. simpl. destruct r; try done. by destruct J as [[]|[]|[]|[]]. Qed.

Theorem role_at_ww Θ' t p : role_at (ww_tree Θ' t) p = role_at t p.
Proof.
  unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)); [|done].
  rewrite label_at_ww. destruct (label_at t _); simpl; [by rewrite child_role_ww|done].
Qed.

(** ** The judgment forms *)

Section judgments_ww.
  Context (DD : Decls) (FD : list FunDecl).

  (** Expression, value and clause judgments, through derivability. *)
  Corollary Typing_ww J Θ' : Typing DD FD J → WWAvoid (judg_theta J) Θ' J → Typing DD FD (ww_judg Θ' J).
  Proof.
    intros HJ HW. destruct (@Typing_tree DD FD J HJ) as (t & Hv & Hc). subst J.
    rewrite <-tconcl_ww. apply (@tree_Typing DD FD). by apply TValid_ww.
  Qed.

  (** [Θ ⊢fun fd]: the body's [letregion] binders avoid the new regions;
      T-FunctionDef asks its result region in [dom Θ] itself. *)
  Corollary fun_ww t Θ Θ' fd :
    TValid DD FD t → tconcl t = JFun (MkFJ Θ fd) → ThetaExt Θ Θ' → NewAvoid Θ Θ' (expr_binders (fd_body fd)) →
    TValid DD FD (ww_tree Θ' t) ∧ tconcl (ww_tree Θ' t) = JFun (MkFJ Θ' fd).
  Proof. intros Hv Hc H1 H2. rewrite tconcl_ww, Hc. split; [|done]. apply TValid_ww; [done|]. by rewrite Hc. Qed.

  (** A program: main's and every body's binders avoid the new regions. *)
  Corollary prog_ww t Θ Θ' P τ Ω' :
    TValid DD FD t → tconcl t = JProg (MkPrJ Θ P τ Ω') → ThetaExt Θ Θ' →
    NewAvoid Θ Θ' (expr_binders (top_main P)) → (∀ fd, fd ∈ top_funs P → NewAvoid Θ Θ' (expr_binders (fd_body fd))) →
    TValid DD FD (ww_tree Θ' t) ∧ tconcl (ww_tree Θ' t) = JProg (MkPrJ Θ' P τ Ω').
  Proof.
    intros Hv Hc H1 H2 H3. rewrite tconcl_ww, Hc. split; [|done]. apply TValid_ww; [done|]. rewrite Hc.
    split; [done|]. intros R HR HR' Hin. cbn [judg_binders prj_top] in Hin. apply elem_of_app in Hin as [Hin|Hin].
    - by apply (H2 R HR HR').
    - apply elem_of_list_join in Hin as (ns & Hin & Hns). apply elem_of_list_fmap in Hns as (fd & -> & Hfd).
      by apply (H3 fd Hfd R HR HR').
  Qed.
End judgments_ww.

(** ** Adequacy *)

Lemma NewAvoid_sub Θ Θ' ns ns' : NewAvoid Θ Θ' ns → ns' ⊆ ns → NewAvoid Θ Θ' ns'.
Proof. intros H Hs R H1 H2 Hin. apply (H R H1 H2). by apply Hs. Qed.

Lemma NewAvoid_insert Θ Θ' R τ ns : NewAvoid Θ Θ' ns → NewAvoid (<[R := τ]> Θ) (<[R := τ]> Θ') ns.
Proof.
  intros H R0 H1 H2. destruct (decide (R0 = R)) as [->|Hne]; [by rewrite lookup_insert in H1|].
  rewrite lookup_insert_ne in H1, H2 by done. by apply H.
Qed.

Section adequacy_ww.
  Context (DD : Decls).

  Lemma LocAdq_mono Θ Θ' l : ThetaExt Θ Θ' → LocAdq DD Θ l → LocAdq DD Θ' l.
  Proof. intros H (τ & Hl & Hd). exists τ. split; [by apply H|done]. Qed.

  Lemma ValAdq_mono Θ Θ' v : ThetaExt Θ Θ' → ValAdq DD Θ v → ValAdq DD Θ' v.
  Proof. destruct v; simpl; [done|]. apply LocAdq_mono. Qed.

  Lemma LtyCoherent_mono Θ Θ' t : ThetaExt Θ Θ' → LtyCoherent DD Θ t → LtyCoherent DD Θ' t.
  Proof. intros H (τR & Hl & Hp & Ht). exists τR. split_and!; [by apply H|done|done]. Qed.

  Lemma LtyAdq_mono Θ Θ' t : ThetaExt Θ Θ' → LtyAdq DD Θ t → LtyAdq DD Θ' t.
  Proof. intros H [H1 H2]. split; [by eapply LocAdq_mono|by eapply LtyCoherent_mono]. Qed.

  Lemma LeAdq_mono Θ Θ' le : ThetaExt Θ Θ' → LeAdq DD Θ le → LeAdq DD Θ' le.
  Proof.
    intros H. destruct le; simpl.
    - intros [H1 H2]. split; [by apply H|done].
    - by apply LocAdq_mono.
    - by apply LtyAdq_mono.
    - intros [H1 H2]. split; [by eapply LocAdq_mono|by eapply LtyAdq_mono].
  Qed.

  (** A term adequate at [Θ] is adequate at [Θ'] when its [letregion]
      binders avoid the new regions: [ExprAdq] asks [Θ(R)] undefined at
      each. *)
  Theorem ExprAdq_ww :
    (∀ e Θ Θ', ThetaExt Θ Θ' → NewAvoid Θ Θ' (expr_binders e) → ExprAdq DD Θ e → ExprAdq DD Θ' e) ∧
    (∀ p Θ Θ', ThetaExt Θ Θ' → NewAvoid Θ Θ' (pat_binders_names p) → PatAdq DD Θ p → PatAdq DD Θ' p).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ Θ Θ', ThetaExt Θ Θ' → NewAvoid Θ Θ' (expr_binders e) → ExprAdq DD Θ e → ExprAdq DD Θ' e)
      (λ p, ∀ Θ Θ', ThetaExt Θ Θ' → NewAvoid Θ Θ' (pat_binders_names p) → PatAdq DD Θ p → PatAdq DD Θ' p));
      cbn [ExprAdq PatAdq expr_binders pat_binders_names].
    - intros v Θ Θ' H _ Hv. by eapply ValAdq_mono.
    - intros f locs args Θ Θ' H _ [Hl Ha]. split.
      + eapply Forall_impl; [exact Hl|]. intros l. by apply LocAdq_mono.
      + eapply Forall_impl; [exact Ha|]. intros v. by apply ValAdq_mono.
    - intros K l args Θ Θ' H _ [Hl Ha]. split; [by eapply LocAdq_mono|].
      eapply Forall_impl; [exact Ha|]. intros v. by apply ValAdq_mono.
    - intros x t e1 e2 IH1 IH2 Θ Θ' H HN (Ht & H1 & H2). split_and!.
      + by eapply LtyAdq_mono.
      + apply (IH1 Θ); [done| |done]. eapply NewAvoid_sub; [exact HN|set_solver].
      + apply (IH2 Θ); [done| |done]. eapply NewAvoid_sub; [exact HN|set_solver].
    - intros l le e IH Θ Θ' H HN (Hl & Hle & He). split_and!.
      + by eapply LocAdq_mono.
      + by eapply LeAdq_mono.
      + apply (IH Θ); [done| |done]. eapply NewAvoid_sub; [exact HN|set_solver].
    - intros R τ e IH Θ Θ' H HN (HR & Hd & He). split_and!; [|done|].
      + destruct (Θ' !! R) eqn:E; [|done]. exfalso. apply (HN R HR); [by eexists|by left].
      + apply (IH (<[R := τ]> Θ)); [by apply ThetaExt_insert| |done].
        apply NewAvoid_insert. eapply NewAvoid_sub; [exact HN|set_solver].
    - intros v pats IH Θ Θ' H HN [Hv Hps]. split; [by eapply ValAdq_mono|]. clear Hv.
      induction IH as [|p ps Hp Hps' IHps]; [done|]. destruct Hps as [Hp0 Hps].
      assert (Hsplit : mjoin (List.map pat_binders_names (p :: ps)) = pat_binders_names p ++ mjoin (List.map pat_binders_names ps))
        by done.
      rewrite Hsplit in HN. split.
      + apply (Hp Θ); [done| |done]. eapply NewAvoid_sub; [exact HN|set_solver].
      + apply IHps; [|done]. eapply NewAvoid_sub; [exact HN|set_solver].
    - intros K bs e IH Θ Θ' H HN [Hbs He]. split.
      + eapply Forall_impl; [exact Hbs|]. intros b. by apply LtyAdq_mono.
      + apply (IH Θ); [done| |done]. eapply NewAvoid_sub; [exact HN|set_solver].
  Qed.

  (** Adequacy of a frame survives the extension when its subjects' and
      bodies' binders avoid the new regions; every other item reads [Θ]
      positively. *)
  Theorem Adequate_ww Θ Θ' F :
    ThetaExt Θ Θ' → (∀ e, e ∈ af_subjects F → NewAvoid Θ Θ' (expr_binders e)) →
    (∀ fd, fd ∈ af_funs F → NewAvoid Θ Θ' (expr_binders (fd_body fd))) →
    Adequate DD Θ F → Adequate DD Θ' F.
  Proof.
    intros H Hs Hf (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10). split_and!.
    - intros R HR. destruct (A1 R HR) as [τ Hτ]. exists τ. by apply H.
    - intros b Hb. destruct (A2 b Hb) as [τ Hτ]. exists τ. by apply H.
    - rewrite Forall_forall in A3 |- *. intros e He. apply (proj1 ExprAdq_ww e Θ); [done|by apply Hs|by apply A3].
    - rewrite Forall_forall in A4 |- *. intros fd Hfd. apply (proj1 ExprAdq_ww _ Θ); [done|by apply Hf|by apply A4].
    - intros R τ HR. by apply H, A5.
    - intros fd p Hfd Hp. by apply H, (A6 fd p).
    - intros b Hb. by apply H, A7.
    - intros t Ht. eapply LtyCoherent_mono; [exact H|by apply A8].
    - intros R HR. destruct (A9 R HR) as (τ & Hτ & Hd). exists τ. split; [by apply H|done].
    - done.
  Qed.
End adequacy_ww.

(** ** Coverage *)

(** [M]'s key regions in [dom Θ]. *)
Definition MCov (Θ : Theta) (M : MEnv) : Prop := ∀ l c, M !! l = Some c → is_Some (Θ !! pos_region (loc_pos l)).

(** [A]'s regions in [dom Θ]. *)
Definition ACov (Θ : Theta) (A : AEnv) : Prop := ∀ R s, A !! R = Some s → is_Some (Θ !! R).

Lemma menv_key_region (M : MEnv) l c : M !! l = Some c → NRegion (pos_region (loc_pos l)) ∈ menv_names M.
Proof.
  intros Hl. unfold menv_names. apply elem_of_list_join. exists (loc_names l).
  split; [unfold loc_names, pos_names; set_solver|]. apply elem_of_list_fmap. exists l. split; [done|].
  apply elem_of_list_fmap. exists (l, c). split; [done|]. by apply elem_of_map_to_list.
Qed.

(** Both are read off adequacy of the invariant's frame. *)
Lemma Adequate_MCov DD Θ G Ω res e S M FD b : Adequate DD Θ (judg_frame G Ω res e S M FD b) → MCov Θ M.
Proof. intros [Hcov _] l c Hl. apply Hcov. simpl. do 3 right. left. by eapply menv_key_region. Qed.

Lemma Adequate_ACov DD Θ G Ω res e S M FD b : Adequate DD Θ (judg_frame G Ω res e S M FD b) → ACov Θ (ac_A Ω).
Proof. intros [Hcov _] R s HR. apply Hcov. simpl. left. do 3 right. left. exists R, s. split; [done|by left]. Qed.

Lemma MCov_mono Θ Θ' M : ThetaExt Θ Θ' → MCov Θ M → MCov Θ' M.
Proof. intros H HM l c Hl. destruct (HM l c Hl) as [τ Hτ]. exists τ. by apply H. Qed.

Lemma ACov_mono Θ Θ' A : ThetaExt Θ Θ' → ACov Θ A → ACov Θ' A.
Proof. intros H HA R s HR. destruct (HA R s HR) as [τ Hτ]. exists τ. by apply H. Qed.

(** ** Runtime predicates *)

Section runtime_agree.
  Context (DD : Decls).

  (** Resolution, and everything read through it at [l], reads [Θ] at
      [l]'s region only. *)
  Lemma MRes_agree Θ1 Θ2 M l c : Θ1 !! pos_region (loc_pos l) = Θ2 !! pos_region (loc_pos l) →
    MRes DD Θ1 M l c ↔ MRes DD Θ2 M l c.
  Proof. intros H. unfold MRes. by setoid_rewrite H. Qed.

  Lemma MDef_agree Θ1 Θ2 M l : Θ1 !! pos_region (loc_pos l) = Θ2 !! pos_region (loc_pos l) →
    MDef DD Θ1 M l ↔ MDef DD Θ2 M l.
  Proof. intros H. unfold MDef, MRes. by setoid_rewrite H. Qed.

  Lemma EndOf_agree Θ1 Θ2 S M l c : Θ1 !! pos_region (loc_pos l) = Θ2 !! pos_region (loc_pos l) →
    EndOf DD Θ1 S M l c ↔ EndOf DD Θ2 S M l c.
  Proof. intros H. unfold EndOf, MRes, TyAt. by setoid_rewrite H. Qed.

  Lemma MemberReads_agree Θ1 Θ2 S M l X : Θ1 !! pos_region (loc_pos l) = Θ2 !! pos_region (loc_pos l) →
    MemberReads DD Θ1 S M l X ↔ MemberReads DD Θ2 S M l X.
  Proof. intros H. unfold MemberReads, MRes, TyAt. by setoid_rewrite H. Qed.

  Lemma MemBoundary_agree Θ1 Θ2 S M N U l c : Θ1 !! pos_region (loc_pos l) = Θ2 !! pos_region (loc_pos l) →
    MemBoundary DD Θ1 S M N U l c ↔ MemBoundary DD Θ2 S M N U l c.
  Proof. intros H. unfold MemBoundary, EndOf, MRes, TyAt. by setoid_rewrite H. Qed.

  (** The frontier, both branches: the traversal's end, and the fallback at
      a pending location or at a proof that no traversal exists. *)
  Lemma Front_agree Θ1 Θ2 S M N l c : Θ1 !! pos_region (loc_pos l) = Θ2 !! pos_region (loc_pos l) →
    Front DD Θ1 S M N l c ↔ Front DD Θ2 S M N l c.
  Proof. intros H. unfold Front, MRes, TyAt. by setoid_rewrite H. Qed.

  Lemma AllocPos_agree Θ1 Θ2 M ρ : Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → AllocPos DD Θ1 M ρ ↔ AllocPos DD Θ2 M ρ.
  Proof. intros H. unfold AllocPos, MRes. simpl. by setoid_rewrite H. Qed.

  Lemma Spans_agree Θ1 Θ2 N L ρ : Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → Spans DD Θ1 N L ρ ↔ Spans DD Θ2 N L ρ.
  Proof. intros H. unfold Spans, TyAt. by setoid_rewrite H. Qed.

  Lemma APositions_agree Θ1 Θ2 A ρ : Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → APositions DD Θ1 A ρ ↔ APositions DD Θ2 A ρ.
  Proof. intros H. unfold APositions. by rewrite H. Qed.

  Lemma MRes_region Θ1 Θ0 M l c : MRes DD Θ1 M l c → MCov Θ0 M → is_Some (Θ0 !! pos_region (loc_pos l)).
  Proof. intros (π0 & π1 & τR & τ0 & c0 & Hk & _) HM. exact (HM _ _ Hk). Qed.
End runtime_agree.

Section runtime_mono.
  Context (DD : Decls) (Θ Θ' : Theta) (Hext : ThetaExt Θ Θ').

  (** Monotone: defined at [Θ], the same at [Θ']. No coverage. *)
  Lemma MRes_mono M l c : MRes DD Θ M l c → MRes DD Θ' M l c.
  Proof.
    intros Hm. pose proof Hm as (π0 & π1 & τR & τ0 & c0 & _ & _ & HR & _).
    apply (MRes_agree DD Θ' Θ); [apply ext_agree; [done|by eexists]|done].
  Qed.

  Lemma MDef_mono M l : MDef DD Θ M l → MDef DD Θ' M l.
  Proof. intros [c Hc]. exists c. by apply MRes_mono. Qed.

  Lemma AllocPos_mono M ρ : AllocPos DD Θ M ρ → AllocPos DD Θ' M ρ.
  Proof. intros (Lx & c & Hc). exists Lx, c. by apply MRes_mono. Qed.

  Lemma APositions_mono A ρ : APositions DD Θ A ρ → APositions DD Θ' A ρ.
  Proof. intros [HA (τR & H & Hp)]. split; [done|]. exists τR. split; [by apply Hext|done]. Qed.

  Lemma AShape_mono A : AShape DD Θ A → AShape DD Θ' A.
  Proof. intros H R f HR. destruct (H R f HR) as (τR & Hτ & Hp). exists τR. split; [by apply Hext|done]. Qed.

  Lemma AOfSort_mono A : AOfSort DD Θ A → AOfSort DD Θ' A.
  Proof. intros H R f HR. destruct (H R f HR) as (τR & Hτ & Hp). exists τR. split; [by apply Hext|done]. Qed.

  Lemma MKeysTyped_mono M : MKeysTyped DD Θ M → MKeysTyped DD Θ' M.
  Proof. intros H l c Hl. destruct (H l c Hl) as (τR & τ & Hτ & Ht & Hc). exists τR, τ. split_and!; [by apply Hext|done|done]. Qed.

  Lemma MWF_mono M : MWF DD Θ M → MWF DD Θ' M.
  Proof. intros [H1 H2]. split; [by apply MKeysTyped_mono|done]. Qed.
End runtime_mono.

(** ** Equivalence under coverage *)

Section runtime_cov.
  Context (DD : Decls) (Θ Θ' : Theta) (Hext : ThetaExt Θ Θ').

  Lemma TyAt_cov ρ τ : is_Some (Θ !! pos_region ρ) → TyAt DD Θ' ρ τ ↔ TyAt DD Θ ρ τ.
  Proof. intros H. apply TyAt_agree. by apply ext_agree. Qed.

  Lemma PathsReg_cov R π : is_Some (Θ !! R) → PathsReg DD Θ' R π ↔ PathsReg DD Θ R π.
  Proof. intros H. apply PathsReg_agree. by apply ext_agree. Qed.

  Lemma Spans_cov N L ρ : is_Some (Θ !! pos_region ρ) → Spans DD Θ' N L ρ ↔ Spans DD Θ N L ρ.
  Proof. intros H. apply Spans_agree. by apply ext_agree. Qed.

  (** Whatever is read through resolution: [M]'s key regions covered. *)
  Section mcov.
    Context (M : MEnv) (HM : MCov Θ M).

    Lemma MRes_reg Θ1 l c : MRes DD Θ1 M l c → is_Some (Θ !! pos_region (loc_pos l)).
    Proof. intros Hm. by eapply MRes_region. Qed.

    Lemma MRes_cov l c : MRes DD Θ' M l c ↔ MRes DD Θ M l c.
    Proof.
      split; intros Hm; pose proof (ext_agree _ _ _ Hext (MRes_reg _ _ _ Hm)) as E;
        by apply (MRes_agree DD Θ' Θ M l c E).
    Qed.

    Lemma MDef_cov l : MDef DD Θ' M l ↔ MDef DD Θ M l.
    Proof. unfold MDef. by setoid_rewrite MRes_cov. Qed.

    Lemma AllocPos_cov ρ : AllocPos DD Θ' M ρ ↔ AllocPos DD Θ M ρ.
    Proof. unfold AllocPos. by setoid_rewrite MRes_cov. Qed.

    Lemma EndOf_reg Θ1 S l c : EndOf DD Θ1 S M l c → is_Some (Θ !! pos_region (loc_pos l)).
    Proof. intros (c0 & τ & Hm & _). by eapply MRes_reg. Qed.

    Lemma EndOf_cov S l c : EndOf DD Θ' S M l c ↔ EndOf DD Θ S M l c.
    Proof.
      split; intros He; pose proof (ext_agree _ _ _ Hext (EndOf_reg _ _ _ _ He)) as E;
        by apply (EndOf_agree DD Θ' Θ S M l c E).
    Qed.

    Lemma MemberReads_cov S l X : MemberReads DD Θ' S M l X ↔ MemberReads DD Θ S M l X.
    Proof.
      split; intros Hr; pose proof Hr as (c & τ & c' & t & Hm & _);
        pose proof (ext_agree _ _ _ Hext (MRes_reg _ _ _ Hm)) as E; by apply (MemberReads_agree DD Θ' Θ S M l X E).
    Qed.

    Lemma MemBoundary_reg Θ1 S N U l c : MemBoundary DD Θ1 S M N U l c → is_Some (Θ !! pos_region (loc_pos l)).
    Proof. intros [[_ Hm]|[_ He]]; [by eapply MRes_reg|by eapply EndOf_reg]. Qed.

    Lemma MemBoundary_cov S N U l c : MemBoundary DD Θ' S M N U l c ↔ MemBoundary DD Θ S M N U l c.
    Proof.
      split; intros Hb; pose proof (ext_agree _ _ _ Hext (MemBoundary_reg _ _ _ _ _ _ Hb)) as E;
        by apply (MemBoundary_agree DD Θ' Θ S M N U l c E).
    Qed.

    (** Both branches of the frontier, the failure fallback included: the
        traversal's absence at [Θ'] is its absence at [Θ]. *)
    Lemma Front_cov S N l c : Front DD Θ' S M N l c ↔ Front DD Θ S M N l c.
    Proof.
      split; intros Hf; pose proof Hf as (c0 & Hm & _);
        pose proof (ext_agree _ _ _ Hext (MRes_reg _ _ _ Hm)) as E; by apply (Front_agree DD Θ' Θ S M N l c E).
    Qed.

    Lemma MKeysTyped_cov : MKeysTyped DD Θ' M ↔ MKeysTyped DD Θ M.
    Proof.
      split; [|apply MKeysTyped_mono, Hext]. intros H l c Hl. destruct (H l c Hl) as (τR & τ & Hτ & Ht & Hc).
      exists τR, τ. split_and!; [|done|done]. by rewrite <-(ext_agree _ _ _ Hext (HM l c Hl)).
    Qed.

    Lemma MWF_cov : MWF DD Θ' M ↔ MWF DD Θ M.
    Proof. unfold MWF. by rewrite MKeysTyped_cov. Qed.

    Lemma WLog_cov S : WLog (AllocPos DD Θ' M) S ↔ WLog (AllocPos DD Θ M) S.
    Proof. unfold WLog. by setoid_rewrite AllocPos_cov. Qed.

    Lemma StoreWFDomain_cov S : StoreWFDomain DD Θ' M S ↔ StoreWFDomain DD Θ M S.
    Proof. unfold StoreWFDomain. by rewrite WLog_cov. Qed.

    (** *** The fourteen clauses *)

    Lemma Complete_cov S Σ : Complete DD Θ' S M Σ ↔ Complete DD Θ S M Σ.
    Proof.
      split; intros H l Hl; destruct (H l Hl) as (c & Hm & τ & c' & Ht & Hw);
        pose proof (MRes_reg _ _ _ Hm) as Hr; exists c; rewrite ?MRes_cov in *; (split; [done|]);
        exists τ, c'; rewrite ?(TyAt_cov _ _ Hr) in *; done.
    Qed.

    Lemma Realizes_tr Θ1 Θ2 S l le : (∀ l c, MRes DD Θ1 M l c → MRes DD Θ2 M l c) →
      Realizes DD Θ1 S M l le → Realizes DD Θ2 S M l le.
    Proof. intros H. destruct 1; econstructor; eauto. Qed.

    Lemma CReal_cov S C : CReal DD Θ' S C M ↔ CReal DD Θ S C M.
    Proof.
      split; intros H l le Hl; eapply Realizes_tr; [|exact (H l le Hl)| |exact (H l le Hl)];
        intros l' c; by rewrite MRes_cov.
    Qed.

    Lemma Nursery_cov S N : Nursery DD Θ' S M N ↔ Nursery DD Θ S M N.
    Proof. unfold Nursery. by setoid_rewrite MRes_cov. Qed.

    Lemma ClaimsWalk_cov S U : ClaimsWalk DD Θ' S M U ↔ ClaimsWalk DD Θ S M U.
    Proof.
      split; intros H l Hl; destruct (H l Hl) as (c & Hm & Hw & τ & c' & Ht & Hv);
        pose proof (MRes_reg _ _ _ Hm) as Hr; exists c; rewrite ?MRes_cov in *; (split_and!; [done|done|]);
        exists τ, c'; rewrite ?(TyAt_cov _ _ Hr) in *; done.
    Qed.

    Lemma ClaimsCover_cov S U : ClaimsCover DD Θ' S M U ↔ ClaimsCover DD Θ S M U.
    Proof.
      split; intros H ρ i Hp Hi.
      - rewrite <-AllocPos_cov in Hp.
        destruct (H ρ i Hp Hi) as (lu & π' & τ & c & ce & k1 & k2 & Hu & Ht & Hpth & Hρ & Hm & He & H1 & H2 & Hk).
        pose proof (MRes_reg _ _ _ Hm) as Hr. exists lu, π', τ, c, ce, k1, k2.
        rewrite MRes_cov in Hm. rewrite EndOf_cov in He. rewrite (TyAt_cov (loc_pos lu) τ Hr) in Ht. split_and!; try done; lia.
      - rewrite AllocPos_cov in Hp.
        destruct (H ρ i Hp Hi) as (lu & π' & τ & c & ce & k1 & k2 & Hu & Ht & Hpth & Hρ & Hm & He & H1 & H2 & Hk).
        pose proof (MRes_reg _ _ _ Hm) as Hr. exists lu, π', τ, c, ce, k1, k2.
        rewrite MRes_cov, EndOf_cov, (TyAt_cov (loc_pos lu) τ Hr). split_and!; try done; lia.
    Qed.

    Lemma ClaimsDisjoint_cov S U : ClaimsDisjoint DD Θ' S M U ↔ ClaimsDisjoint DD Θ S M U.
    Proof. unfold ClaimsDisjoint. by setoid_rewrite MemberReads_cov. Qed.

    Lemma ChainsRoots_cov C N : ChainsRoots DD Θ' C M N ↔ ChainsRoots DD Θ C M N.
    Proof. unfold ChainsRoots. by setoid_rewrite MRes_cov. Qed.

    Lemma NodeOrder_cov S U : NodeOrder DD Θ' S M U ↔ NodeOrder DD Θ S M U.
    Proof.
      split; intros H lu c τ c' t t' Hu Hm Ht; pose proof (MRes_reg _ _ _ Hm) as Hr;
        (apply (H lu c τ c' t t' Hu); [by rewrite ?MRes_cov in *|by rewrite ?(TyAt_cov _ _ Hr) in *]).
    Qed.

    Lemma CursorCut_cov S N U : CursorCut DD Θ' S M N U ↔ CursorCut DD Θ S M N U.
    Proof.
      split; intros H lx c τ π1 π3 k1 k2 i1 i2 Hx Hb Ht; pose proof (MemBoundary_reg _ _ _ _ _ _ Hb) as Hr;
        (apply (H lx c τ π1 π3 k1 k2 i1 i2 Hx); [by rewrite ?MemBoundary_cov in *|by rewrite ?(TyAt_cov _ _ Hr) in *]).
    Qed.

    Lemma NurseryCross_cov N : NurseryCross DD Θ' M N ↔ NurseryCross DD Θ M N.
    Proof.
      split; intros H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hmx Hmy Ht; pose proof (MRes_reg _ _ _ Hmx) as Hr;
        (apply (H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp);
           [by rewrite ?MRes_cov in *|by rewrite ?MRes_cov in *|by rewrite ?(TyAt_cov _ _ Hr) in *]).
    Qed.

    (** Observations: [A]'s regions covered as well. *)
    Section acov.
      Context (A : AEnv) (HA : ACov Θ A).

      Lemma Observe_reg Θ1 R π o : Observe DD Θ1 A R π o → is_Some (Θ !! R).
      Proof. intros Ho. destruct (Observe_key DD _ _ _ _ _ Ho) as [s Hs]. by apply (HA R s). Qed.

      Lemma Observe_cov R π o : Observe DD Θ' A R π o ↔ Observe DD Θ A R π o.
      Proof.
        split; intros Ho; pose proof (ext_agree _ _ _ Hext (Observe_reg _ _ _ _ Ho)) as E;
          by apply (Observe_agree DD Θ' Θ A R π o E).
      Qed.

      Lemma ObsAt_cov ρ o : ObsAt DD Θ' A ρ o ↔ ObsAt DD Θ A ρ o.
      Proof. apply Observe_cov. Qed.

      Lemma APositions_cov ρ : APositions DD Θ' A ρ ↔ APositions DD Θ A ρ.
      Proof.
        split; intros Hp; pose proof Hp as [[s Hs] _]; pose proof (ext_agree _ _ _ Hext (HA _ _ Hs)) as E;
          by apply (APositions_agree DD Θ' Θ A ρ E).
      Qed.

      Lemma AOfSort_cov : AOfSort DD Θ' A ↔ AOfSort DD Θ A.
      Proof.
        split; [|apply AOfSort_mono, Hext]. intros H R f HR. destruct (H R f HR) as (τR & Hτ & Hp).
        exists τR. split; [|done]. by rewrite <-(ext_agree _ _ _ Hext (HA R _ HR)).
      Qed.

      Lemma AShape_cov : AShape DD Θ' A ↔ AShape DD Θ A.
      Proof.
        split; [|apply AShape_mono, Hext]. intros H R f HR. destruct (H R f HR) as (τR & Hτ & Hp).
        exists τR. split; [|done]. by rewrite <-(ext_agree _ _ _ Hext (HA R _ HR)).
      Qed.

      Lemma AllocWF_cov S N : AllocWF DD Θ' S M A N ↔ AllocWF DD Θ S M A N.
      Proof.
        split; intros [H1 H2]; split.
        - intros R HR (Lx & π & c & Hp & Hm). pose proof (ext_agree _ _ R Hext (HA R _ HR)) as E.
          apply (H1 R HR). exists Lx, π, c. rewrite (PathsReg_agree DD Θ' Θ R π E), MRes_cov. done.
        - intros R π E Ho. pose proof (Observe_def DD _ _ _ _ _ Ho) as Hr.
          destruct (H2 R π E) as (c & τ & Hm & Ht & Hw & Hpd); [by rewrite Observe_cov|].
          exists c, τ. rewrite MRes_cov, (TyAt_cov (MkPos R π) τ Hr) in *. done.
        - intros R HR (Lx & π & c & Hp & Hm). pose proof (ext_agree _ _ R Hext (HA R _ HR)) as E.
          apply (H1 R HR). exists Lx, π, c. rewrite (PathsReg_agree DD Θ' Θ R π E) in Hp. rewrite MRes_cov in Hm. done.
        - intros R π E Ho. rewrite Observe_cov in Ho. pose proof (Observe_def DD _ _ _ _ _ Ho) as Hr.
          destruct (H2 R π E Ho) as (c & τ & Hm & Ht & Hw & Hpd).
          exists c, τ. rewrite MRes_cov, (TyAt_cov (MkPos R π) τ Hr). done.
      Qed.

      Lemma ChainsEntry_cov C N : ChainsEntry DD Θ' C A N ↔ ChainsEntry DD Θ C A N.
      Proof. unfold ChainsEntry. by setoid_rewrite Observe_cov. Qed.

      Lemma Chains_cov C N : Chains DD Θ' C A M N ↔ Chains DD Θ C A M N.
      Proof. unfold Chains. by rewrite ChainsRoots_cov, ChainsEntry_cov. Qed.

      Lemma EntryMax_cov N : EntryMax DD Θ' A M N ↔ EntryMax DD Θ A M N.
      Proof. unfold EntryMax. setoid_rewrite Observe_cov. by setoid_rewrite MRes_cov. Qed.

      Lemma Straddler_cov C N : Straddler DD Θ' C A N ↔ Straddler DD Θ C A N.
      Proof.
        split; intros H R π E x Ho Hx Hp Hs; pose proof (Observe_reg _ _ _ _ Ho) as Hr;
          (apply (H R π E x); [by rewrite ?Observe_cov in *|done|done|]);
          by rewrite ?(Spans_cov N (loc_atom x) (MkPos R π) Hr) in *.
      Qed.

      (** The universal member-front: the existence of a boundary and a
          frontier, and the inequality at every boundary and frontier. *)
      Lemma MemberFront_cov S N U : MemberFront DD Θ' S A M N U ↔ MemberFront DD Θ S A M N U.
      Proof.
        split; intros H R π E lx Ho Hx Hp Hd; pose proof (Observe_reg _ _ _ _ Ho) as Hr.
        - destruct (H R π E lx) as [H1 H2]; [by rewrite Observe_cov|done|done|by rewrite MDef_cov|]. split.
          + destruct H1 as (cb & cf & Hb & Hf). exists cb, cf. by rewrite <-MemBoundary_cov, <-Front_cov.
          + intros cb cf τ π' Hb Hf Ht Hpi. apply (H2 cb cf τ π'); [by rewrite MemBoundary_cov|by rewrite Front_cov| |done].
            by rewrite (TyAt_cov (MkPos R π) τ Hr).
        - rewrite Observe_cov in Ho. rewrite MDef_cov in Hd.
          destruct (H R π E lx Ho Hx Hp Hd) as [H1 H2]. split.
          + destruct H1 as (cb & cf & Hb & Hf). exists cb, cf. by rewrite MemBoundary_cov, Front_cov.
          + intros cb cf τ π' Hb Hf Ht Hpi. rewrite MemBoundary_cov in Hb. rewrite Front_cov in Hf.
            rewrite (TyAt_cov (MkPos R π) τ Hr) in Ht. by apply (H2 cb cf τ π').
      Qed.

      (** def:storewf: all fourteen clauses, at [Θ'] exactly when at [Θ]. *)
      Theorem StoreWF_cov S Σ C N U : StoreWF DD Θ' Σ C A N U M S ↔ StoreWF DD Θ Σ C A N U M S.
      Proof.
        unfold StoreWF.
        rewrite Complete_cov, CReal_cov, AllocWF_cov, Nursery_cov, ClaimsWalk_cov, ClaimsCover_cov, ClaimsDisjoint_cov,
          Chains_cov, EntryMax_cov, NodeOrder_cov, CursorCut_cov, Straddler_cov, MemberFront_cov, NurseryCross_cov.
        done.
      Qed.
    End acov.
  End mcov.
End runtime_cov.

(** ** The invariant (def:wfinv) *)

(** The invariant at [Θ] holds at [Θ'] when the subject's and the
    declarations' [letregion] binders avoid the new regions. Coverage is
    read off the invariant's own adequacy; the write log and every store
    clause are then equivalent, and adequacy survives by [Adequate_ww]. *)
Theorem WfInv_ww DD FD b Θ Θ' G Ω M S e :
  ThetaExt Θ Θ' → NewAvoid Θ Θ' (expr_binders e) → (∀ fd, fd ∈ FD → NewAvoid Θ Θ' (expr_binders (fd_body fd))) →
  WfInv DD FD b Θ G Ω M S e → WfInv DD FD b Θ' G Ω M S e.
Proof.
  intros Hext He Hf (Hlog & Hwf & Hswf & Hadq).
  pose proof (Adequate_MCov _ _ _ _ _ _ _ _ _ _ Hadq) as HM. pose proof (Adequate_ACov _ _ _ _ _ _ _ _ _ _ Hadq) as HA.
  split_and!.
  - by rewrite (WLog_cov DD Θ Θ' Hext M HM).
  - done.
  - by rewrite (StoreWF_cov DD Θ Θ' Hext M HM _ HA).
  - apply (Adequate_ww DD Θ); [done| |done|done]. simpl. intros e0 He0. apply elem_of_list_singleton in He0 as ->. done.
Qed.

(** ** lem:world-weaken *)

(** The typing half, at an expression judgment: the transformed tree is
    valid, concludes the same judgment at [Θ'], has the same nodes, rules
    and rule data, each node at [Θ'] followed by its enclosing
    extensions, and is clause-complete exactly when [t] is. *)
Theorem lem_world_weaken DD FD t Θ Θ' G Ω e τ Ω' :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → ThetaExt Θ Θ' → NewAvoid Θ Θ' (expr_binders e) →
  TValid DD FD (ww_tree Θ' t) ∧ tconcl (ww_tree Θ' t) = JExp (MkEJ Θ' G Ω e τ Ω') ∧
  (∀ p, IsNode (ww_tree Θ' t) p ↔ IsNode t p) ∧
  (∀ p lab, label_at t p = Some lab → ∃ lab', label_at (ww_tree Θ' t) p = Some lab' ∧ lrule lab' = lrule lab ∧
     lconcl lab' = ww_judg (ins_all (lr_exts t p) Θ') (lconcl lab)) ∧
  (∀ p s, subtree_at t p = Some s → judg_theta (tconcl s) = ins_all (lr_exts t p) Θ) ∧
  (∀ p s', subtree_at (ww_tree Θ' t) p = Some s' → judg_theta (tconcl s') = ins_all (lr_exts t p) Θ') ∧
  (ClauseComplete (ww_tree Θ' t) ↔ ClauseComplete t).
Proof.
  intros Hv Hc Hext Hn. split_and!.
  - apply TValid_ww; [done|]. rewrite Hc. by split.
  - by rewrite tconcl_ww, Hc.
  - intros p. apply IsNode_ww.
  - intros p lab Hl. destruct (ww_corr Θ' t p lab Hl) as (lab' & H1 & H2 & H3 & _). by exists lab'.
  - intros p s Hs. rewrite (theta_at_valid t p s Hv Hs), Hc. done.
  - intros p s' Hs. by eapply theta_at_ww.
  - apply ClauseComplete_ww.
Qed.

(** The runtime half, at the invariant's components: the invariant at
    [Θ'], and every runtime reading equivalent at [Θ] and [Θ']. *)
Theorem lem_world_weaken_runtime DD FD b Θ Θ' G Ω M S e :
  ThetaExt Θ Θ' → NewAvoid Θ Θ' (expr_binders e) → (∀ fd, fd ∈ FD → NewAvoid Θ Θ' (expr_binders (fd_body fd))) →
  WfInv DD FD b Θ G Ω M S e →
  WfInv DD FD b Θ' G Ω M S e ∧
  (∀ l c, MRes DD Θ' M l c ↔ MRes DD Θ M l c) ∧
  (∀ ρ, AllocPos DD Θ' M ρ ↔ AllocPos DD Θ M ρ) ∧
  (∀ R π o, Observe DD Θ' (ac_A Ω) R π o ↔ Observe DD Θ (ac_A Ω) R π o) ∧
  (∀ l c, Front DD Θ' S M (ac_N Ω) l c ↔ Front DD Θ S M (ac_N Ω) l c) ∧
  (StoreWF DD Θ' (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S ↔
   StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S) ∧
  (MWF DD Θ' M ↔ MWF DD Θ M) ∧ (AOfSort DD Θ' (ac_A Ω) ↔ AOfSort DD Θ (ac_A Ω)).
Proof.
  intros Hext He Hf Hinv. pose proof Hinv as (_ & _ & _ & Hadq).
  pose proof (Adequate_MCov _ _ _ _ _ _ _ _ _ _ Hadq) as HM. pose proof (Adequate_ACov _ _ _ _ _ _ _ _ _ _ Hadq) as HA.
  split_and!.
  - by apply (WfInv_ww DD FD b Θ).
  - intros. by apply MRes_cov.
  - intros. by apply AllocPos_cov.
  - intros. by apply Observe_cov.
  - intros. by apply Front_cov.
  - by apply StoreWF_cov.
  - by apply MWF_cov.
  - by apply AOfSort_cov.
Qed.
