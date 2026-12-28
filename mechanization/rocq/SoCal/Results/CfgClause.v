(** * Configuration witnesses are clause-complete

    The witness tree of [CfgWFAt] is clause-complete (def:clause-complete):
    [CfgWFAt_clause_complete]. No hypothesis is added; the proof reads
    lem:clause-complete-declared's premises off the witness itself:
    - [⊢data] is the invariant's item wfinv:wfdecl;
    - the variable environment is empty (the witness's [tc_G G = ∅]), so
      its regions contribute nothing;
    - subject adequacy (the invariant's item wfinv:adequate, its
      "Subjects" condition) declares [Θ(R)] at every region of [dom Θ] the
      subject writes ([ExprAdq_declared]) and declares every [letregion]
      annotation ([ExprAdq_lr_declared]). A [letregion R] binder asks
      [R ∉ dom Θ] and reads its body at [Θ[R ↦ τ]], so a bound region
      contributes no obligation at [Θ].

    Three claims are kept apart:
    - an arbitrary valid derivation need not carry an allocation
      environment of its sort to one of its sort
      ([Examples.StoreWF.ex_sort_not_preserved], a zero-clause [case]);
    - a valid clause-complete derivation does ([output_aofsort],
      [SoCal.Results.StoreWF]);
    - a configuration witness is clause-complete ([CfgWFAt_clause_complete]),
      so its output's sort follows from its input's
      ([CfgWFAt_output_sort]). The proof reads only [⊢data], the tree,
      the empty [Γ] and subject adequacy ([clause_complete_of_subject],
      [output_sort_of_subject]); never [CfgFormation]. So formation's
      [AOfSort A'] follows from [AOfSort A] and those parts of the
      witness. [CfgFormation] still states both. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Envs Results.Envs Resolve Results.Resolve StoreView Traversal Results.Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Admission Coherent Results.Coherent Alloc Results.Alloc StoreWF
  Results.StoreWF Results.VWFMeta Rank Results.CrealWF.

(** ** Subject adequacy declares the subject's regions *)

Section adq.
  Context {DD : Decls}.

  (** [Θ(R)] declared at every region of [dom Θ] named in [ns]. *)
  Local Definition DA (Θ : Theta) (ns : list Name) : Prop := DeclaredAt DD Θ (λ R, NRegion R ∈ ns).

  Local Lemma DA_nil Θ : DA Θ [].
  Proof. intros R τ HR. by apply not_elem_of_nil in HR. Qed.

  Local Lemma DA_app Θ l1 l2 : DA Θ l1 → DA Θ l2 → DA Θ (l1 ++ l2).
  Proof. intros H1 H2 R τ [HR|HR]%elem_of_app; [by apply H1|by apply H2]. Qed.

  Local Lemma DA_var Θ x l : DA Θ l → DA Θ (NVar x :: l).
  Proof. intros H R τ [HR|HR]%elem_of_cons; [discriminate|by apply H]. Qed.

  Local Lemma DA_mjoin Θ (ls : list (list Name)) : Forall (DA Θ) ls → DA Θ (mjoin ls).
  Proof.
    intros H R τ (l & HR & Hl)%elem_of_list_join. rewrite Forall_forall in H. by apply (H l).
  Qed.

  Local Lemma DA_loc Θ l : LocAdq DD Θ l → DA Θ (loc_names l).
  Proof.
    intros (τ & HL & Hd) R τ' HR HR'. unfold loc_names, pos_names in HR.
    apply elem_of_cons in HR as [HR|HR]; [discriminate|]. apply elem_of_list_singleton in HR. injection HR as ->.
    rewrite HL in HR'. by injection HR' as <-.
  Qed.

  Local Lemma DA_val Θ v : ValAdq DD Θ v → DA Θ (val_names v).
  Proof. destruct v; cbn [val_names ValAdq]; [intros _; apply DA_var, DA_nil|apply DA_loc]. Qed.

  Local Lemma DA_lty Θ t : LtyAdq DD Θ t → DA Θ (lty_names t).
  Proof. intros [H _]. by apply DA_loc. Qed.

  Local Lemma DA_le Θ le : LeAdq DD Θ le → DA Θ (locexpr_names le).
  Proof.
    destruct le; cbn [locexpr_names LeAdq].
    - intros [HR Hd] R' τ' HR' HL. apply elem_of_list_singleton in HR'. injection HR' as ->.
      rewrite HR in HL. by injection HL as <-.
    - apply DA_loc.
    - apply DA_lty.
    - intros [H1 H2]. apply DA_app; [by apply DA_loc|by apply DA_lty].
  Qed.

  Local Lemma DA_insert Θ R τ l : Θ !! R = None → DA (<[R := τ]> Θ) l → DA Θ (NRegion R :: l).
  Proof.
    intros HR H R' τ' HR' HL. apply elem_of_cons in HR' as [HR'|HR'].
    - injection HR' as ->. by rewrite HR in HL.
    - apply (H R' τ'); [done|]. rewrite lookup_insert_ne; [done|]. intros ->. by rewrite HR in HL.
  Qed.

  (** Every region the subject writes, binders included, is declared at
      [Θ] where [Θ] defines it, and so is every [letregion] annotation. *)
  Theorem ExprAdq_declared_lr Θ e :
    ExprAdq DD Θ e → DA Θ (expr_names e) ∧ Forall (Declared DD) (lr_binders e).*2.
  Proof.
    revert Θ.
    induction e using Expr_ind' with
      (Q := λ p, ∀ Θ, PatAdq DD Θ p → DA Θ (pat_names p) ∧ Forall (Declared DD) (pat_lr_binders p).*2);
      intros Θ Hadq; cbn [expr_names pat_names lr_binders pat_lr_binders ExprAdq PatAdq] in *.
    - split; [by apply DA_val|constructor].
    - destruct Hadq as [Hl Ha]. split; [|constructor]. apply DA_var, DA_app; apply DA_mjoin.
      + rewrite Forall_fmap. eapply Forall_impl; [exact Hl|]. intros l. apply DA_loc.
      + rewrite Forall_fmap. eapply Forall_impl; [exact Ha|]. intros v. apply DA_val.
    - destruct Hadq as [Hl Ha]. split; [|constructor]. apply DA_app; [by apply DA_loc|]. apply DA_mjoin.
      rewrite Forall_fmap. eapply Forall_impl; [exact Ha|]. intros v. apply DA_val.
    - destruct Hadq as (Ht & H1 & H2). destruct (IHe1 _ H1) as [D1 L1]. destruct (IHe2 _ H2) as [D2 L2].
      split.
      + apply DA_var, DA_app; [by apply DA_lty|by apply DA_app].
      + rewrite fmap_app. by apply Forall_app.
    - destruct Hadq as (Hl & Hle & H0). destruct (IHe _ H0) as [D0 L0].
      split; [|done]. apply DA_app; [by apply DA_loc|]. apply DA_app; [by apply DA_le|done].
    - destruct Hadq as (HR & Hd & H0). destruct (IHe _ H0) as [D0 L0].
      split; [by eapply DA_insert|]. by constructor.
    - destruct Hadq as [Hv Hgo]. split.
      + apply DA_app; [by apply DA_val|]. apply DA_mjoin.
        induction H as [|p pats Hp _ IH]; simpl; [constructor|]. destruct Hgo as [H1 H2].
        constructor; [exact (proj1 (Hp _ H1))|by apply IH].
      + induction H as [|p pats Hp _ IH]; simpl; [constructor|]. destruct Hgo as [H1 H2].
        rewrite fmap_app. apply Forall_app. split; [exact (proj2 (Hp _ H1))|by apply IH].
    - destruct Hadq as [Hbs H0]. destruct (IHe _ H0) as [D0 L0]. split; [|done].
      apply DA_app; [|done]. apply DA_mjoin. rewrite Forall_fmap. eapply Forall_impl; [exact Hbs|].
      intros [x t] Ht. simpl in *. by apply DA_var, DA_lty.
  Qed.

  Corollary ExprAdq_declared Θ e :
    ExprAdq DD Θ e → DeclaredAt DD Θ (λ R, NRegion R ∈ expr_names e).
  Proof. apply ExprAdq_declared_lr. Qed.

  Corollary ExprAdq_lr_declared Θ e : ExprAdq DD Θ e → Forall (Declared DD) (lr_binders e).*2.
  Proof. apply ExprAdq_declared_lr. Qed.
End adq.

(** ** A typed subject with an empty variable environment *)

(** The hypotheses the configuration result reads, alone: [⊢data], a valid
    tree of an expression judgment with empty [Γ], and an adequate
    subject. *)
Theorem clause_complete_of_subject {DD FD} t Θ G Ω e τ̂ Ω' :
  WfDecl DD → TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') → tc_G G = ∅ → ExprAdq DD Θ e →
  ClauseComplete t.
Proof.
  intros Hwf Hv Hc HG Hadq. apply (lem_clause_complete_declared_exp (FD := FD) t Θ G Ω e τ̂ Ω' Hwf Hv Hc).
  - intros R τ' [HR|HR] HL; [by apply (ExprAdq_declared _ _ Hadq R)|].
    rewrite HG in HR. unfold tenv_names in HR. rewrite map_to_list_empty in HR. simpl in HR.
    by apply not_elem_of_nil in HR.
  - by apply ExprAdq_lr_declared in Hadq.
Qed.

(** Hence, at those hypotheses, the output allocation environment is of
    its sort when the input is. *)
Corollary output_sort_of_subject {DD FD} t Θ G Ω e τ̂ Ω' :
  WfDecl DD → TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') → tc_G G = ∅ → ExprAdq DD Θ e →
  AOfSort DD Θ (ac_A Ω) → AOfSort DD Θ (ac_A Ω').
Proof.
  intros Hwf Hv Hc HG Hadq. pose proof (clause_complete_of_subject (FD := FD) t Θ G Ω e τ̂ Ω' Hwf Hv Hc HG Hadq) as Hcc.
  pose proof (output_aofsort (FD := FD) t Hv Hcc) as H. rewrite Hc in H. exact H.
Qed.

(** ** The configuration witness *)

Section cfg.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {τ : Ty}.

  (** The subject's adequacy, from the invariant's frame. *)
  Lemma CfgWFAt_subject_adq t G Ω l Ω' : CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → ExprAdq DD Θ e.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & (_ & _ & _ & Hadq) & _).
    destruct Hadq as (_ & _ & Hs & _). unfold judg_frame in Hs. simpl in Hs. by inversion Hs.
  Qed.

  (** The configuration's witness tree is clause-complete: no hypothesis
      beyond the witness. *)
  Theorem CfgWFAt_clause_complete t G Ω l Ω' : CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → ClauseComplete t.
  Proof.
    intros Hw. pose proof (CfgWFAt_subject_adq _ _ _ _ _ Hw) as Hadq.
    destruct Hw as (HG & Hv & Hc & _ & _ & _ & (_ & Hwf & _) & _).
    exact (clause_complete_of_subject (FD := FD) t Θ G Ω e _ Ω' Hwf Hv Hc HG Hadq).
  Qed.

  (** Hence the output allocation environment's sort follows from the
      input's: the formation conjunct [AOfSort A'] is derivable from the
      rest of the witness. *)
  Corollary CfgWFAt_output_sort t G Ω l Ω' :
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → AOfSort DD Θ (ac_A Ω) → AOfSort DD Θ (ac_A Ω').
  Proof.
    intros Hw. pose proof (CfgWFAt_clause_complete _ _ _ _ _ Hw) as Hcc.
    destruct Hw as (_ & Hv & Hc & _). pose proof (output_aofsort (FD := FD) t Hv Hcc) as H.
    rewrite Hc in H. exact H.
  Qed.

  (** At a well-formed configuration, every resolved location has a
      unique chain root, and every observed allocation entry has one:
      lem:creal-wellfounded at the witness's own components, through
      realization and allocation well-formedness, not the straddler
      clause. *)
  Corollary CfgWFAt_chainroot t G Ω l Ω' x :
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → MDef DD Θ M x → ∃ r, ChainRoot (tc_C G) x r.
  Proof.
    intros Hw Hx. pose proof (CfgWFAt_storewf _ _ _ _ _ Hw) as (_ & Hcr & _).
    destruct (CfgWFAt_formation _ _ _ _ _ Hw) as (Hty & Hu & _).
    destruct Hw as (_ & _ & _ & _ & _ & _ & ((_ & Hwo) & Hwf & _) & _).
    by eapply (creal_chainroot_total (DD := DD) (Θ := Θ) S).
  Qed.

  Corollary CfgWFAt_chainroot_entry t G Ω l Ω' R π E :
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → Observe DD Θ (ac_A Ω) R π (OLoc E) → ∃ r, ChainRoot (tc_C G) E r.
  Proof.
    intros Hw Ho. pose proof (CfgWFAt_storewf _ _ _ _ _ Hw) as (_ & Hcr & Hawf & _).
    destruct (CfgWFAt_formation _ _ _ _ _ Hw) as (Hty & Hu & _).
    destruct Hw as (_ & _ & _ & _ & _ & _ & ((_ & Hwo) & Hwf & _) & _).
    by eapply (chainroot_at_entry (DD := DD) (Θ := Θ) S).
  Qed.
End cfg.
