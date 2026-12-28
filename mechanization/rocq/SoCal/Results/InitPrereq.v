(** * Initialization prerequisites, derived from admission

    From an admission witness [AdmittedWith P b Θ t τ̂ Ω'] (its tree [t]
    rooted at [b]'s region and atom), with nothing assumed beyond it:
    - [init_theta_declared]: every entry of [Θ_{P;b}] is declared;
    - [init_premises]: the derivation's function premises, each with its
      body premise, and its main-expression premise;
    - [init_main_cc], [init_body_cc]: those premises are clause-complete
      (lem:clause-complete-declared);
    - [init_main_ctx_coherent], [init_body_ctx_coherent]: their initial
      triples are coherent, so lem:annotations-coherent applies to them
      ([init_main_annotations], [init_body_annotations]);
    - [init_main_adequate], [init_body_adequate]: their subjects are
      adequate at [Θ_{P;b}];
    - [init_scheme_roots], [init_boot_root]: scheme-root and bootstrap
      agreement, read through [ℬ(P;b)];
    - [init_main_discharged]: the main premise is discharged outright;
    - [init_grounded]: the initial static components satisfy
      environment-name containment at [M_0], [e_0] and [fd⃗];
    - [init_adequate]: [Θ_{P;b}] is adequate for the main premise's
      components beside [M_0], [S_0 = ε], [fd⃗] and [b].

    These are prerequisites of lem:initial-cfgwf, not that lemma: its
    configuration invariant (def:wfinv: allocation and store
    well-formedness) is not proved here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Resolve Results.Resolve StoreView Traversal Deriv Results.Deriv Chains
  Typing Results.Typing Rename Subst Prepare Dynamic Admission Results.Admission Coherent Results.Coherent
  Results.Adequacy.

(** ** Facts about declarations *)

(** The [letregion] annotations of a subject with declared annotations are
    declared. *)
Lemma AnnDeclared_lr DD e : AnnDeclared DD e → Forall (Declared DD) (lr_binders e).*2.
Proof.
  induction e using Expr_ind' with (Q := λ p, PatAnnDeclared DD p → Forall (Declared DD) (pat_lr_binders p).*2);
    simpl; try (intros _; apply Forall_nil_2).
  - intros [H1 H2]. rewrite fmap_app. apply Forall_app. split; [by apply IHe1|by apply IHe2].
  - intros [_ Hx]. by apply IHe.
  - intros [Hd Hx]. constructor; [done|by apply IHe].
  - intros Hgo. induction H as [|p pats Hp _ IH]; [constructor|]. simpl. destruct Hgo as [H1 H2].
    rewrite fmap_app. apply Forall_app. split; [by apply Hp|by apply IH].
  - apply IHe.
Qed.

(** Under the rule's scheme form, every region named in a scheme is a
    region of one of its argument or result pairs. *)
Lemma scheme_names_regions ts R :
  SchemeForm ts → NRegion R ∈ scheme_names ts → ∃ τ, (R, τ) ∈ scheme_pairs ts.
Proof.
  intros (Hlen & Hargs & (qr & Hqr & Hres)) Hn. unfold scheme_names in Hn.
  repeat rewrite elem_of_app in Hn. destruct Hn as [Hn|[Hn|Hn]].
  - apply elem_of_list_join in Hn as (l & Hn & Hl). apply elem_of_list_fmap in Hl as (q & -> & Hq).
    apply elem_of_cons in Hn as [Hn|Hn]; [done|]. apply elem_of_list_singleton in Hn. injection Hn as ->.
    apply elem_of_list_lookup in Hq as [i Hi].
    destruct (decide (i < length (sch_args ts))) as [Hlt|Hge].
    + destruct (lookup_lt_is_Some_2 _ _ Hlt) as [a Ha]. destruct (Hargs i a Ha) as (q' & Hq' & Hl).
      rewrite Hi in Hq'. injection Hq' as <-. exists (lty_ty a). apply elem_of_scheme_pairs. right.
      exists a. split; [by eapply elem_of_list_lookup_2|]. unfold lty_pair. by rewrite Hl.
    + assert (i = length (sch_args ts)) as -> by (apply lookup_lt_Some in Hi; lia).
      rewrite Hi in Hqr. injection Hqr as <-. exists (lty_ty (sch_res ts)). apply elem_of_scheme_pairs. left.
      unfold lty_pair. by rewrite Hres.
  - apply elem_of_list_join in Hn as (l & Hn & Hl). apply elem_of_list_fmap in Hl as (a & -> & Ha).
    unfold lty_names, loc_names, pos_names in Hn. apply elem_of_cons in Hn as [Hn|Hn]; [done|].
    apply elem_of_list_singleton in Hn. injection Hn as ->. exists (lty_ty a). apply elem_of_scheme_pairs. right.
    by exists a.
  - unfold lty_names, loc_names, pos_names in Hn. apply elem_of_cons in Hn as [Hn|Hn]; [done|].
    apply elem_of_list_singleton in Hn. injection Hn as ->. exists (lty_ty (sch_res ts)).
    apply elem_of_scheme_pairs. by left.
Qed.

(** ** A function judgment's body premise *)

Lemma fun_body_premise DD FD k Θ fd :
  TValid DD FD k → tconcl k = JFun (MkFJ Θ fd) →
  ∃ Nb kb A0 N0 Oc, k = RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [kb] ∧ Rule_FunDef DD Nb (MkFJ Θ fd) ∧
    TValid DD FD kb ∧ tconcl kb = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) (fd_body fd) (sch_res (fd_scheme fd)) Oc) ∧
    StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) (loc_atom (lty_loc (sch_res (fd_scheme fd)))) A0 ∧
    SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) (loc_atom (lty_loc (sch_res (fd_scheme fd)))) N0.
Proof.
  destruct k as [[r J] ks]. intros Hv Hc. unfold tconcl in Hc. simpl in Hc. subst J.
  pose proof (TValid_shape _ _ Hv) as Hs.
  destruct Hs as [(j & Hj)|[(j & Hj)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[(Nb & Θ' & fd' & Hj)|Hs]]]]]]]]]]]]];
    try (repeat match goal with
      | H : _ ∨ _ |- _ => destruct H as [H|H]
      | H : ∃ _, _ |- _ => destruct H as [? H]
      end; discriminate); try discriminate.
  injection Hj as -> <- <-. apply adequacy_FunDef in Hv as (Hr & kb & -> & Hvb & H0).
  apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & Hc & <- & HA & HN & <- & _).
  exists Nb, kb, A0, N0, Oc. done.
Qed.

(** ** From an admission witness *)

Section init.
  Context (P : Top) (b : Boot) (Θ : Theta) (t : rtree TLabel) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Ha : AdmittedWith P b Θ t τ̂ Ω').

  Local Notation DD := (top_decls P).
  Local Notation FD := (top_funs P).
  Local Notation G0 := (MkTyCtx ∅ ∅ {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]}).
  Local Notation M0 := (init_menv (top_decls P) b).

  Lemma init_wf : WfDecl DD.
  Proof. by destruct (admitted_inv _ _ _ _ _ _ Ha) as (_ & _ & _ & _ & ? & _). Qed.

  Lemma init_isθ : IsProgTheta P b Θ.
  Proof. by destruct (admitted_inv _ _ _ _ _ _ Ha) as (? & _). Qed.

  Lemma init_declared_ann : DeclaredAnn P b.
  Proof. by destruct Ha as (_ & ? & _). Qed.

  (** Every entry of [Θ_{P;b}] is declared: each is a scheme's result or
      argument pair, or [b]'s, all declared annotations. *)
  Theorem init_theta_declared : AllDecl DD Θ.
  Proof.
    intros R τ HL. apply init_isθ in HL. destruct init_declared_ann as (_ & Hf & Hb).
    rewrite Forall_forall in Hf.
    destruct HL as [(fd & Hfd & Hp)|[(fd & a & Hfd & Haa & Hp)|Hp]].
    - destruct (Hf fd Hfd) as (_ & Hres & _). unfold lty_pair in Hp. injection Hp as _ <-. done.
    - destruct (Hf fd Hfd) as (_ & _ & Hargs). rewrite Forall_forall in Hargs. unfold lty_pair in Hp.
      injection Hp as _ <-. by apply Hargs.
    - injection Hp as _ ->. done.
  Qed.

  (** Scheme-root and bootstrap agreement, read through [ℬ(P;b)]. *)
  Theorem init_scheme_roots fd p : fd ∈ FD → p ∈ scheme_pairs (fd_scheme fd) → Θ !! p.1 = Some p.2.
  Proof.
    intros Hfd Hp. destruct p as [R τ]. apply init_isθ. apply elem_of_scheme_pairs in Hp as [Hp|(a & Haa & Hp)].
    - left. by exists fd.
    - right; left. by exists fd, a.
  Qed.

  Theorem init_boot_root : Θ !! b_reg b = Some (b_ty b).
  Proof. apply init_isθ. by right; right. Qed.

  (** The derivation's premises: the [i]-th function judgment with its body
      premise, and the main expression's, at the bootstrap data. *)
  Theorem init_premises :
    ∃ ks k A0 N0 Oc,
      t = RNode (MkTLabel (RProgram (b_reg b) (b_atom b)) (JProg (MkPrJ Θ P τ̂ Ω'))) ks ∧
      (∀ i fd, FD !! i = Some fd → ∃ kf, ks !! i = Some kf ∧ TValid DD FD kf ∧ tconcl kf = JFun (MkFJ Θ fd)) ∧
      ks !! length FD = Some k ∧ TValid DD FD k ∧
      tconcl k = JExp (MkEJ Θ G0 (MkAlCtx A0 N0 ∅) (top_main P) τ̂ Oc) ∧
      StartedOnly DD Θ (b_reg b) (b_atom b) A0 ∧ SeedSet DD Θ (b_reg b) (b_atom b) N0 ∧ AlCtxEq Oc Ω'.
  Proof.
    destruct (admitted_inv _ _ _ _ _ _ Ha) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ks & k & A0 & N0 & Oc & Ht & Hk & Hv & Hc & HA & HN & HO)).
    pose proof Ha as (_ & _ & _ & _ & Hv0 & _). rewrite Ht in Hv0.
    apply adequacy_Program in Hv0 as (_ & Hlen & Hf & _).
    exists ks, k, A0, N0, Oc. split_and!; try done.
    intros i fd Hi. destruct (lookup_lt_is_Some_2 ks i) as [kf Hkf]; [rewrite Hlen; apply lookup_lt_Some in Hi; lia|].
    exists kf. split; [done|]. by apply (Hf i fd kf Hi Hkf).
  Qed.

  (** The main premise's initial triple [∅; ∅; {L_b^{R_b} ↦ start R_b : τ_b}] is
      coherent. *)
  Theorem init_main_ctx_coherent : CoherentCtx DD Θ G0.
  Proof.
    split_and!; simpl.
    - intros x u Hx. by rewrite lookup_empty in Hx.
    - by intros l ?%not_elem_of_empty.
    - intros l R τ Hl. apply lookup_singleton_Some in Hl as [_ Hl]. injection Hl as <- <-. apply init_boot_root.
    - intros l le u Hl Hu. apply lookup_singleton_Some in Hl as [_ <-]. by apply not_elem_of_nil in Hu.
  Qed.

  (** A function body's initial triple [x⃗ ↦ τ⃗@L⃗^{R⃗}; {L⃗^{R⃗}}; ∅] is coherent:
      each argument stands at its region's root, at the type [ℬ(P;b)] gives
      that region. *)
  Theorem init_body_ctx_coherent fd : fd ∈ FD → SchemeForm (fd_scheme fd) → CoherentCtx DD Θ (fun_ctx fd).
  Proof.
    intros Hfd (_ & Hargs & _).
    assert (Ha' : ∀ a, a ∈ sch_args (fd_scheme fd) → LtyCoherent DD Θ a).
    { intros a Haa. pose proof Haa as Haa'. apply elem_of_list_lookup in Haa' as [i Hi].
      destruct (Hargs i a Hi) as (q & _ & Hl).
      assert (HL : Θ !! q.2 = Some (lty_ty a)).
      { apply init_isθ. right; left. exists fd, a. split_and!; [done|done|]. unfold lty_pair. by rewrite Hl. }
      exists (lty_ty a). rewrite Hl. simpl. split_and!; [done|constructor|constructor]. }
    split_and!; simpl.
    - intros x u Hx. apply elem_of_list_to_map_2, elem_of_zip_r in Hx. by apply Ha'.
    - intros l Hl. apply elem_of_list_to_set, elem_of_list_fmap in Hl as (a & -> & Haa).
      destruct (Ha' a Haa) as (τR & HL & Hp & _). by exists τR.
    - intros l R τ Hl. by rewrite lookup_empty in Hl.
    - intros l le u Hl. by rewrite lookup_empty in Hl.
  Qed.

  (** The main premise is clause-complete, coherent at every node, and has
      an adequate subject. *)
  Theorem init_main :
    ∃ ks k A0 N0 Oc, t = RNode (MkTLabel (RProgram (b_reg b) (b_atom b)) (JProg (MkPrJ Θ P τ̂ Ω'))) ks ∧ ks !! length FD = Some k ∧ TValid DD FD k ∧ tconcl k = JExp (MkEJ Θ G0 (MkAlCtx A0 N0 ∅) (top_main P) τ̂ Oc) ∧
      ClauseComplete k ∧ LtyCoherent DD Θ τ̂ ∧
      SubjCoherent DD Θ (expr_ltys (top_main P)) (expr_starts (top_main P)) (lr_binders (top_main P)) ∧
      AllNodes (NodeCoherent DD) k ∧ ExprAdq DD Θ (top_main P) ∧
      DischargedOutright (MkEJ Θ G0 (MkAlCtx A0 N0 ∅) (top_main P) τ̂ Oc) ∧
      StartedOnly DD Θ (b_reg b) (b_atom b) A0 ∧ SeedSet DD Θ (b_reg b) (b_atom b) N0.
  Proof.
    destruct init_premises as (ks & k & A0 & N0 & Oc & Ht & _ & Hk & Hv & Hc & HA & HN & HO).
    pose proof init_declared_ann as (Hdm & _ & _).
    assert (Hcc : ClauseComplete k).
    { eapply (lem_clause_complete_declared_exp k Θ G0); [apply init_wf|done|exact Hc| |by apply AnnDeclared_lr].
      intros R τ _ HL. by apply init_theta_declared in HL. }
    pose proof (lem_annotations_coherent init_wf k Hv Hcc) as Han. rewrite Hc in Han.
    destruct (Han init_main_ctx_coherent) as (Hres & Hsub & Hall).
    pose proof (typed_adequate init_wf k Hv Hcc Hall) as Hadq. rewrite Hc in Hadq.
    exists ks, k, A0, N0, Oc. split_and!; try done.
    - apply Hadq. split; [apply init_theta_declared|by apply AnnDeclared_lr].
    - (* T-Program's two last premises *)
      destruct (admitted_inv _ _ _ _ _ _ Ha) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & HU' & _).
      destruct HO as (_ & HON & HOU). split.
      + apply set_eq. intros x. rewrite elem_of_intersection. split; [|by intros ?%not_elem_of_empty].
        intros [Hx Hx']. simpl in *. rewrite HON in Hx'. exfalso. apply (HN' x Hx'). by apply HN.
      + intros l Hl. simpl in *. rewrite HOU in Hl. by apply HU'.
  Qed.

  (** Each function body premise is clause-complete, coherent at every node,
      and has an adequate subject. *)
  Theorem init_body fd :
    fd ∈ FD →
    ∃ ks i Nb kf kb A0 N0 Oc, t = RNode (MkTLabel (RProgram (b_reg b) (b_atom b)) (JProg (MkPrJ Θ P τ̂ Ω'))) ks ∧ FD !! i = Some fd ∧ ks !! i = Some kf ∧
      kf = RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [kb] ∧ TValid DD FD kb ∧
      tconcl kb = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) (fd_body fd) (sch_res (fd_scheme fd)) Oc) ∧
      ClauseComplete kb ∧ AllNodes (NodeCoherent DD) kb ∧ ExprAdq DD Θ (fd_body fd).
  Proof.
    intros Hfd. pose proof Hfd as Hfd'. apply elem_of_list_lookup in Hfd' as [i Hi].
    destruct init_premises as (ks & _ & _ & _ & _ & Ht & Hf & _).
    destruct (Hf i fd Hi) as (kf & Hkf & Hvf & Hcf).
    destruct (fun_body_premise _ _ _ _ _ Hvf Hcf) as (Nb & kb & A0 & N0 & Oc & Hkfe & Hr & Hvb & Hcb & _).
    destruct Hr as (Hsf & _).
    pose proof init_declared_ann as (_ & Hdf & _). rewrite Forall_forall in Hdf. destruct (Hdf fd Hfd) as [Hdb _].
    assert (Hcc : ClauseComplete kb).
    { eapply (lem_clause_complete_declared_exp kb Θ (fun_ctx fd)); [apply init_wf|done|exact Hcb| |by apply AnnDeclared_lr].
      intros R τ _ HL. by apply init_theta_declared in HL. }
    pose proof (lem_annotations_coherent init_wf kb Hvb Hcc) as Han. rewrite Hcb in Han.
    destruct (Han (init_body_ctx_coherent fd Hfd Hsf)) as (_ & _ & Hall).
    pose proof (typed_adequate init_wf kb Hvb Hcc Hall) as Hadq. rewrite Hcb in Hadq.
    exists ks, i, Nb, kf, kb, A0, N0, Oc. split_and!; try done. apply Hadq. split; [apply init_theta_declared|by apply AnnDeclared_lr].
  Qed.

  (** ** Environment-name containment of the initial static components *)

  Theorem init_grounded A0 N0 :
    StartedOnly DD Θ (b_reg b) (b_atom b) A0 → SeedSet DD Θ (b_reg b) (b_atom b) N0 →
    Grounded G0 (MkAlCtx A0 N0 ∅) M0 (top_main P) FD.
  Proof.
    intros (τR & _ & HA) HN a Hs Ho.
    assert (Hm : a = NAtom (b_atom b) ∨ a = NRegion (b_reg b) → a ∈ menv_names M0 ++ expr_names (top_main P) ++ fundecls_names FD).
    { intros Ha'. apply elem_of_app. left. unfold menv_names, init_menv. rewrite map_to_list_singleton. simpl.
      unfold loc_names, pos_names. simpl. set_solver. }
    apply Hm. unfold StaticOcc in Ho. simpl in Ho. destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]].
    - unfold tenv_names in Ho. rewrite map_to_list_empty in Ho. by apply not_elem_of_nil in Ho.
    - unfold locset_names in Ho. rewrite elements_empty in Ho. by apply not_elem_of_nil in Ho.
    - unfold cenv_names in Ho. rewrite map_to_list_singleton in Ho. simpl in Ho. unfold loc_names, pos_names in Ho.
      simpl in Ho. set_solver.
    - apply (AEnvOcc_proper _ _ _ HA) in Ho. destruct Ho as (R & s & Hl & Ho). apply lookup_singleton_Some in Hl as [<- <-].
      destruct Ho as [->|Ho]; [by right|]. simpl in Ho. apply FamOcc_const in Ho. by left.
    - unfold locset_names in Ho. apply elem_of_list_join in Ho as (l & Hn & Hl).
      apply elem_of_list_fmap in Hl as (x & -> & Hx). apply elem_of_elements, HN in Hx as (π & _ & ->).
      unfold loc_names, pos_names in Hn. simpl in Hn. set_solver.
    - unfold locset_names in Ho. rewrite elements_empty in Ho. by apply not_elem_of_nil in Ho.
  Qed.

  (** ** Adequacy of [Θ_{P;b}] for the initial state

      The frame: the main premise's static components and result, the
      store [ε] and map [M_0], the declarations beside, and [b]. *)
  Theorem init_adequate A0 N0 :
    StartedOnly DD Θ (b_reg b) (b_atom b) A0 → SeedSet DD Θ (b_reg b) (b_atom b) N0 →
    LtyCoherent DD Θ τ̂ → ExprAdq DD Θ (top_main P) →
    Adequate DD Θ (judg_frame G0 (MkAlCtx A0 N0 ∅) (Some τ̂) (Some (top_main P)) [] M0 FD (Some b)).
  Proof.
    intros HA0 HN0 Hres Hmain.
    assert (Hboot : is_Some (Θ !! b_reg b)) by (eexists; apply init_boot_root).
    (* Every region of the frame's free components has a declared entry. *)
    assert (Hocc : ∀ R, af_occ (judg_frame G0 (MkAlCtx A0 N0 ∅) (Some τ̂) (Some (top_main P)) [] M0 FD (Some b)) R →
                        ∃ τ, Θ !! R = Some τ ∧ Declared DD τ).
    { intros R HR. simpl in HR.
      assert (Hrb : R = b_reg b → ∃ τ, Θ !! R = Some τ ∧ Declared DD τ).
      { intros ->. exists (b_ty b). split; [apply init_boot_root|]. by destruct init_declared_ann as (_ & _ & ?). }
      destruct HR as [Ho|[(u & [= <-] & Hu)|[Hs|[Hm|(fd & Hfd & Hn)]]]].
      - apply Hrb. pose proof (init_grounded A0 N0 HA0 HN0 (NRegion R) ltac:(done) Ho) as Hg.
        destruct HA0 as (τR & _ & HA). unfold StaticOcc in Ho. simpl in Ho.
        destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]].
        + unfold tenv_names in Ho. rewrite map_to_list_empty in Ho. by apply not_elem_of_nil in Ho.
        + unfold locset_names in Ho. rewrite elements_empty in Ho. by apply not_elem_of_nil in Ho.
        + unfold cenv_names in Ho. rewrite map_to_list_singleton in Ho. simpl in Ho.
          unfold loc_names, pos_names in Ho. simpl in Ho. set_solver.
        + apply (AEnvOcc_proper _ _ _ HA) in Ho. destruct Ho as (R' & s & Hl & Ho).
          apply lookup_singleton_Some in Hl as [<- <-]. destruct Ho as [Ho|Ho]; [by injection Ho|].
          simpl in Ho. by apply FamOcc_const in Ho.
        + unfold locset_names in Ho. apply elem_of_list_join in Ho as (l & Hn & Hl).
          apply elem_of_list_fmap in Hl as (x & -> & Hx). apply elem_of_elements, HN0 in Hx as (π & _ & ->).
          unfold loc_names, pos_names in Hn. simpl in Hn. set_solver.
        + unfold locset_names in Ho. rewrite elements_empty in Ho. by apply not_elem_of_nil in Ho.
      - unfold lty_names, loc_names, pos_names in Hu. apply elem_of_cons in Hu as [Hu|Hu]; [done|].
        apply elem_of_list_singleton in Hu. injection Hu as ->. destruct Hres as (τR & HL & _).
        exists τR. split; [done|by apply init_theta_declared in HL].
      - by apply not_elem_of_nil in Hs.
      - apply Hrb. unfold menv_names, init_menv in Hm. rewrite map_to_list_singleton in Hm. simpl in Hm.
        unfold loc_names, pos_names in Hm. simpl in Hm. set_solver.
      - destruct (admitted_fun_domain _ _ _ _ _ _ _ Ha Hfd) as (_ & _ & Hsf & _).
        destruct (scheme_names_regions _ _ Hsf Hn) as (τ & Hp). exists τ.
        split; [apply (init_scheme_roots fd (R, τ) Hfd Hp)|].
        exact (init_theta_declared R τ (init_scheme_roots fd (R, τ) Hfd Hp)). }
    unfold Adequate. split_and!.
    - intros R HR. destruct (Hocc R HR) as (τ & HL & _). by eexists.
    - by intros b' [= <-].
    - simpl. by constructor.
    - apply Forall_forall. intros fd Hfd. simpl in Hfd. by destruct (init_body fd Hfd) as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & ?).
    - intros R τ Hr. simpl in Hr. unfold cenv_starts in Hr. rewrite map_to_list_singleton in Hr. simpl in Hr.
      apply elem_of_list_singleton in Hr. injection Hr as -> ->. apply init_boot_root.
    - intros fd p Hfd Hp. exact (init_scheme_roots fd p Hfd Hp).
    - intros b' [= <-]. apply init_boot_root.
    - intros u Hu. simpl in Hu. destruct Hu as [(x & Hx)|[(l & le & Hl & Hu)|[= <-]]]; [|  |done].
      + by rewrite lookup_empty in Hx.
      + apply lookup_singleton_Some in Hl as [_ <-]. by apply not_elem_of_nil in Hu.
    - done.
    - intros b' [= <-]. by destruct init_declared_ann as (_ & _ & ?).
  Qed.
  (** The prerequisites together, at the derivation's own main premise,
      with the runtime-map and empty-store facts ([MWF],
      [RuntimeStoreWF]). *)
  Corollary init_prerequisites :
    ∃ ks k A0 N0 Oc,
      t = RNode (MkTLabel (RProgram (b_reg b) (b_atom b)) (JProg (MkPrJ Θ P τ̂ Ω'))) ks ∧ ks !! length FD = Some k ∧ TValid DD FD k ∧ tconcl k = JExp (MkEJ Θ G0 (MkAlCtx A0 N0 ∅) (top_main P) τ̂ Oc) ∧
      ClauseComplete k ∧ AllNodes (NodeCoherent DD) k ∧ LtyCoherent DD Θ τ̂ ∧
      DischargedOutright (MkEJ Θ G0 (MkAlCtx A0 N0 ∅) (top_main P) τ̂ Oc) ∧
      Grounded G0 (MkAlCtx A0 N0 ∅) M0 (top_main P) FD ∧
      Adequate DD Θ (judg_frame G0 (MkAlCtx A0 N0 ∅) (Some τ̂) (Some (top_main P)) [] M0 FD (Some b)) ∧
      AllDecl DD Θ ∧ Θ !! b_reg b = Some (b_ty b) ∧
      (∀ fd, fd ∈ FD → ∃ i Nb kf kb A1 N1 O1, FD !! i = Some fd ∧ ks !! i = Some kf ∧
         kf = RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [kb] ∧ TValid DD FD kb ∧
         tconcl kb = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A1 N1 ∅) (fd_body fd) (sch_res (fd_scheme fd)) O1) ∧
         ClauseComplete kb ∧ AllNodes (NodeCoherent DD) kb ∧ ExprAdq DD Θ (fd_body fd)) ∧
      MWF DD Θ M0 ∧ RuntimeStoreWF DD Θ M0 [] ∧ SinglyBound P b.
  Proof.
    destruct init_main as (ks & k & A0 & N0 & Oc & Ht & Hk & Hv & Hc & Hcc & Hres & _ & Hall & Hadq & Hdis & HA & HN).
    exists ks, k, A0, N0, Oc. split_and!; try done.
    - by apply init_grounded.
    - by apply init_adequate.
    - apply init_theta_declared.
    - apply init_boot_root.
    - intros fd Hfd. destruct (init_body fd Hfd) as (ks' & i & Nb & kf & kb & A1 & N1 & O1 & Ht' & Hrest).
      rewrite Ht in Ht'. injection Ht' as <-. by exists i, Nb, kf, kb, A1, N1, O1.
    - apply (init_mwf _ _ _ _ _ _ Ha).
    - by destruct (init_store P b Θ) as (_ & _ & ? & _).
    - by destruct Ha as (_ & _ & ? & _).
  Qed.
End init.

(** The initial frame without a result, as def:wfinv's adequacy item reads
    it. *)
Corollary init_adequate_noresult P b Θ t τ̂ Ω' A0 N0 :
  AdmittedWith P b Θ t τ̂ Ω' →
  StartedOnly (top_decls P) Θ (b_reg b) (b_atom b) A0 → SeedSet (top_decls P) Θ (b_reg b) (b_atom b) N0 →
  LtyCoherent (top_decls P) Θ τ̂ → ExprAdq (top_decls P) Θ (top_main P) →
  Adequate (top_decls P) Θ
    (judg_frame (MkTyCtx ∅ ∅ {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]}) (MkAlCtx A0 N0 ∅)
       None (Some (top_main P)) [] (init_menv (top_decls P) b) (top_funs P) (Some b)).
Proof. intros Ha HA HN Hr Hm. eapply Adequate_drop_result, init_adequate; done. Qed.
