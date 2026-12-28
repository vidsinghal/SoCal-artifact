(** * lem:letloc-rename: renaming a location binder to its contraction's fresh atom

    Lean: [Results/LetlocRename.lean] ([lem_letloc_rename_applies],
    [lem_letloc_rename]); [Findings/LetlocRename.lean] refutes the reading in
    which [L_f] avoids the redex only.

    One theorem for the four static [letloc] rules (T-LetLoc-Start,
    -Advance-Tags, -Advance-Field, -After): the subject [letloc l = le in e]
    is typed only by them, and the continuation premise is read off the
    derivation as each rule states it ([letloc_cont], through
    lem:name-census's view [nc_view]): at the same [Θ], [Γ] and [Σ], at
    [C' = C[l ↦ le]], at the rule's own intermediate [A₁] and [N₁], at the
    rule's [U], with the rule's outputs up to pointwise equality of [A].

    The hypotheses are the source's ([lem_letloc_rename]):
    - the continuation's derivation is clause-complete (the [letloc] node
      itself carries no clause);
    - [W] contains the redex: every atom of the redex occurs in [W];
    - [L_f] occurs in neither [W], nor [M], nor the declarations (the
      source also names the store [S]; nothing here reads it, as in Lean,
      since containment confines the continuation's names to [M], [W] and
      the declarations; data declarations carry no atom);
    - environment-name containment (def:grounded) for [M; W] at the
      continuation's six input components.

    lem:rename-atom's own hypotheses are derived, not assumed:
    - [L_f ∉ e]: [e] is part of the redex, which [W] contains;
    - [L_f] occurs in none of the continuation's six inputs: containment
      places each of their atoms in [M], [W] or the declarations;
    - no binder of [e] binds [L]: the continuation's [C'] keys [l], and
      every atom binder of a clause-complete derivation's subject is fresh
      for its [C] ([nc_fresh]: [letloc] binders and clause annotation
      binders alike, as the source proof argues through lem:cenv and
      lem:pinned).

    The conclusion ([LetlocRenamed]) is about the renamed tree
    [am_tree (repl L L_f) k], built from the continuation's derivation [k]:
    valid, clause-complete, at the same [Θ] at the root, at the renamed
    components, located type and outputs, and node for node at each
    original node's own [Θ] (a T-LetRegion inside [k] keeps its extended
    [Θ]).

    Textual and lexical renaming. The subject of the renamed tree is the
    textual renaming [am_expr (repl L L_f) e], the operation the source's
    def:atom-renaming applies pointwise. [lem_letloc_rename_lexical] adds
    that it equals D-LetLoc-*'s lexical [atom_rename L L_f e], from the
    binder condition the theorem derives at a typed continuation; it adds no
    hypothesis, and it says nothing about untyped terms (B1 is not decided
    here).

    [grounded_cont] and [lem_letloc_rename_fill]: containment at the redex's
    inputs, for [W = E[redex]], gives containment at the continuation's
    inputs: the rule adds only the names of [l] and [le] (in the redex) and
    keeps the allocation environment's region domain
    (lem:aenv-domain-grows). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Results.Syntax Names Results.Names Envs Results.Envs Deriv
  Results.Deriv Typing Results.Typing Rename Coherent Results.Coherent Results.AllocDomain Prepare Results.Prepare
  AtomMap Results.AtomMap Results.OutputAtoms Results.RenameAtom Results.NameCensus.

Section letloc_rename.
  Context (DD : Decls) (FD : list FunDecl).

  (** The continuation premise, as each of the four rules states it. *)
  Lemma letloc_cont t lab k Θ Γ Σ C A N U l le e τ Ω'' :
    TValid DD FD t → t = RNode lab [k] →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l le e) τ Ω'') →
    ∃ A1 N1 Ok, tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ (<[l := le]> C)) (MkAlCtx A1 N1 U) e τ Ok) ∧
      AlCtxEq Ok Ω'' ∧
      (∀ x, x ∈ N1 → x ∈ N ∨ (loc_atom x = loc_atom l ∧ pos_region (loc_pos x) = pos_region (loc_pos l))) ∧
      (∀ La, AEnvOcc A1 (NAtom La) → AEnvOcc A (NAtom La) ∨ La = loc_atom l).
  Proof.
    intros Hv -> Hc. change (tconcl (RNode lab [k])) with (lconcl lab) in Hc.
    destruct (nc_view (DD := DD) (FD := FD) _ Hv ltac:(by change (IsExpOrPat (lconcl lab)); rewrite Hc)) as
      [lab0 ks0 Θ0 Γ0 Σ0 C0 A0 N0 U0 e0 τ0 A0' N0' U0' Ht Hl Hn Hb _ _ _ _ _
      |lab0 mid k0 k1 Θ0 Γ0 Σ0 C0 A0 N0 U0 x t1 e1 e2 τ0 A0' N0' U0' Ω0 O0 Ω1 O1 Ht Hl _ _ _ _ _ _
      |lab0 k0 Θ0 Γ0 Σ0 C0 A0 N0 U0 l0 le0 e0 τ0 A0' N0' U0' A1 N1 Ok Ht Hl Hck HOk _ HN1 HA1 _ _
      |lab0 k0 Θ0 G0 A0 N0 U0 R τa e0 τ0 A0' N0' U0' A1 A2 U2 Ok Ht Hl _ _ _ _ _ _ _ _ _
      |lab0 ks0 s Θ0 G0 Ω0 v pats τ0 Ω0' k0 Ω1 O0 Ht Hl _ _ _ _ _ _
      |lab0 k0 Θ0 s Γ0 Σ0 C0 Ω0 K bs e0 τ0 Ω0' Ωb Ob Ht Hl _ _ _ _ _];
      injection Ht as <- Hks; rewrite Hc in Hl; try discriminate.
    - injection Hl; intros; subst. simpl in Hb. discriminate.
    - injection Hl; intros; subst. exists A1, N1, Ok. by split_and!.
  Qed.

  (** Containment and freshness against [M], [W] and the declarations
      leave no occurrence in the components containment is read at. *)
  Lemma grounded_not_static G Ω M W L :
    Grounded G Ω M W FD → NAtom L ∉ menv_names M → NAtom L ∉ expr_names W → NAtom L ∉ fundecls_names FD →
    ¬ StaticOcc G Ω (NAtom L).
  Proof.
    intros Hg HM HW HF Hs. specialize (Hg (NAtom L) ltac:(discriminate) Hs). rewrite !elem_of_app in Hg. tauto.
  Qed.

  Lemma judg_theta_am f J : judg_theta (am_judg f J) = judg_theta J.
  Proof. by destruct J as [[]|[]| |]. Qed.

  (** The conclusion: the renamed continuation, at the rule's own
      continuation components. *)
  Definition LetlocRenamed (k : rtree TLabel) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (U : LocSet)
      (l : Loc) (le : LocExpr) (e : Expr) (τ : LTy) (Ω'' : AlCtx) (Lf : Atom) : Prop :=
    let f := repl (loc_atom l) Lf in
    ∃ A1 N1 Ok,
      tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ (<[l := le]> C)) (MkAlCtx A1 N1 U) e τ Ok) ∧ AlCtxEq Ok Ω'' ∧
      (* lem:rename-atom's hypotheses, derived *)
      NAtom Lf ∉ expr_names e ∧ ¬ StaticOcc (MkTyCtx Γ Σ (<[l := le]> C)) (MkAlCtx A1 N1 U) (NAtom Lf) ∧
      NAtom (loc_atom l) ∉ expr_binders e ∧
      (* the renamed continuation *)
      TValid DD FD (am_tree f k) ∧ ClauseComplete (am_tree f k) ∧
      tconcl (am_tree f k) =
        JExp (MkEJ Θ (am_tyctx f (MkTyCtx Γ Σ (<[l := le]> C))) (am_alctx f (MkAlCtx A1 N1 U)) (am_expr f e)
          (am_lty f τ) (am_alctx f Ok)) ∧
      (* node for node, each node at its own Θ *)
      (∀ p s, subtree_at k p = Some s →
         subtree_at (am_tree f k) p = Some (am_tree f s) ∧ judg_theta (tconcl (am_tree f s)) = judg_theta (tconcl s)).

  (** lem:letloc-rename. *)
  Theorem lem_letloc_rename t lab k Θ Γ Σ C A N U l le e τ Ω'' M W Lf :
    TValid DD FD t → t = RNode lab [k] →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l le e) τ Ω'') →
    ClauseComplete k →
    (∀ a, NAtom a ∈ expr_names (ELetLoc l le e) → NAtom a ∈ expr_names W) →
    NAtom Lf ∉ expr_names W → NAtom Lf ∉ menv_names M → NAtom Lf ∉ fundecls_names FD →
    (∀ j, tconcl k = JExp j → Grounded (ej_ty j) (ej_in j) M W FD) →
    LetlocRenamed k Θ Γ Σ C U l le e τ Ω'' Lf.
  Proof.
    intros Hv Ht Hc Hcck HW HfW HfM HfF Hg.
    destruct (letloc_cont t lab k Θ Γ Σ C A N U l le e τ Ω'' Hv Ht Hc) as (A1 & N1 & Ok & Hck & HOk & _ & _).
    assert (Hvk : TValid DD FD k) by (subst t; by apply (TValid_child lab [k] 0 k Hv)).
    assert (He : NAtom Lf ∉ expr_names e).
    { intros H. apply HfW, HW. cbn [expr_names]. rewrite !elem_of_app. by right; right. }
    assert (HS : ¬ StaticOcc (MkTyCtx Γ Σ (<[l := le]> C)) (MkAlCtx A1 N1 U) (NAtom Lf)).
    { apply (grounded_not_static _ _ M W); [|done|done|done]. exact (Hg _ Hck). }
    assert (Hb : NAtom (loc_atom l) ∉ expr_binders e).
    { pose proof (nc_fresh (DD := DD) (FD := FD) k Hvk Hcck ltac:(by rewrite Hck)) as Hf.
      rewrite Hck in Hf. destruct Hf as [Hfa _]. intros Hin. apply (Hfa _ Hin).
      apply elem_of_cenv_names. exists l, le. split; [apply lookup_insert_Some; by left|]. left. by left. }
    destruct (lem_rename_atom_textual DD FD (loc_atom l) Lf k Θ _ _ e τ Ok Hvk Hcck Hck He HS) as (H1 & H2 & H3).
    exists A1, N1, Ok. split_and!; try done.
    intros p s Hs. rewrite subtree_at_am, Hs. split; [done|]. by rewrite tconcl_am, judg_theta_am.
  Qed.

  (** The exact lexical reduct: D-LetLoc-*'s [atom_rename] is the textual
      renaming here, by the binder condition the theorem derives. *)
  Corollary lem_letloc_rename_lexical t lab k Θ Γ Σ C A N U l le e τ Ω'' M W Lf :
    TValid DD FD t → t = RNode lab [k] →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l le e) τ Ω'') →
    ClauseComplete k →
    (∀ a, NAtom a ∈ expr_names (ELetLoc l le e) → NAtom a ∈ expr_names W) →
    NAtom Lf ∉ expr_names W → NAtom Lf ∉ menv_names M → NAtom Lf ∉ fundecls_names FD →
    (∀ j, tconcl k = JExp j → Grounded (ej_ty j) (ej_in j) M W FD) →
    LetlocRenamed k Θ Γ Σ C U l le e τ Ω'' Lf ∧ atom_rename (loc_atom l) Lf e = am_expr (repl (loc_atom l) Lf) e.
  Proof.
    intros Hv Ht Hc Hcck HW HfW HfM HfF Hg.
    destruct (lem_letloc_rename t lab k Θ Γ Σ C A N U l le e τ Ω'' M W Lf Hv Ht Hc Hcck HW HfW HfM HfF Hg)
      as (A1 & N1 & Ok & Hrest).
    split; [by exists A1, N1, Ok|]. apply atom_rename_textual. tauto.
  Qed.

  (** Containment at the redex's inputs gives it at the continuation's. *)
  Lemma grounded_cont t lab k Θ Γ Σ C A N U l le e τ Ω'' M W :
    TValid DD FD t → t = RNode lab [k] → ClauseComplete k →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l le e) τ Ω'') →
    Grounded (MkTyCtx Γ Σ C) (MkAlCtx A N U) M W FD →
    (∀ n, n ∈ expr_names (ELetLoc l le e) → n ∈ expr_names W) →
    ∀ j, tconcl k = JExp j → Grounded (ej_ty j) (ej_in j) M W FD.
  Proof.
    intros Hv Ht Hcck Hc Hg HW.
    destruct (letloc_cont t lab k Θ Γ Σ C A N U l le e τ Ω'' Hv Ht Hc) as (A1 & N1 & Ok & Hck & HOk & HN1 & HA1).
    assert (Hvk : TValid DD FD k) by (subst t; by apply (TValid_child lab [k] 0 k Hv)).
    assert (Hcct : ClauseComplete t).
    { subst t. apply ClauseComplete_node. split; [|by apply Forall_singleton].
      intros n Hn. unfold case_clauses in Hn. change (tconcl (RNode lab [k])) with (lconcl lab) in Hc. rewrite Hc in Hn. destruct (lrule lab); simpl in Hn; discriminate. }
    (* the region domain is kept: lem:aenv-domain-grows at [t] and at [k] *)
    assert (Hdom : dom A1 = dom A).
    { rewrite <-(lem_aenv_domain_grows (DD := DD) (FD := FD) k A1 (ac_A Ok) Hvk Hcck ltac:(by rewrite Hck)
        ltac:(by rewrite Hck)).
      rewrite (AEnvEq_dom_eq _ _ (proj1 HOk)).
      apply (lem_aenv_domain_grows (DD := DD) (FD := FD) t); [done|done|by rewrite Hc|by rewrite Hc]. }
    assert (HWl : ∀ n, n ∈ loc_names l → n ∈ expr_names W) by (intros n Hn; apply HW; cbn [expr_names]; set_solver).
    assert (HWle : ∀ n, n ∈ locexpr_names le → n ∈ expr_names W) by (intros n Hn; apply HW; cbn [expr_names]; set_solver).
    assert (HinW : ∀ n, n ∈ expr_names W → n ∈ menv_names M ++ expr_names W ++ fundecls_names FD)
      by (intros n Hn; rewrite !elem_of_app; tauto).
    intros j Hj. rewrite Hck in Hj. injection Hj as <-. simpl. intros a Ha Hs.
    unfold StaticOcc in Hs. simpl in Hs.
    destruct Hs as [H|[H|[H|[H|[H|H]]]]].
    - apply Hg; [done|]. by left.
    - apply Hg; [done|]. by right; left.
    - apply cenv_names_insert in H as [H|[H|H]]; [by apply HinW, HWl|by apply HinW, HWle|].
      apply Hg; [done|]. by right; right; left.
    - destruct a as [La|r|x]; [| |done].
      + destruct (HA1 La H) as [HA| ->]; [apply Hg; [done|]; (by do 3 right; left)|].
        apply HinW, HWl. by left.
      + destruct H as (R & s & HR & [[= <-]|Hocc]).
        * assert (Hr : r ∈ dom A) by (rewrite <-Hdom; apply elem_of_dom; by eexists).
          apply elem_of_dom in Hr as [s' Hs']. apply Hg; [done|]. do 3 right; left. by exists r, s'; split; [|left].
        * destruct s as [|f]; [done|]. by destruct Hocc as (π & L0 & _ & [=]).
    - apply elem_of_locset_names in H as (x & Hx & Hn). destruct (HN1 x Hx) as [HxN|[Hxa Hxr]].
      + apply Hg; [done|]. do 4 right; left. apply elem_of_locset_names. by exists x.
      + apply HinW, HWl. unfold loc_names, pos_names in *. rewrite Hxa, Hxr in Hn. done.
    - apply Hg; [done|]. by do 5 right.
  Qed.

  (** At the configuration's term [W = E[redex]], from containment at the
      redex's own inputs. *)
  Corollary lem_letloc_rename_fill t lab k Θ Γ Σ C A N U l le e τ Ω'' M E Lf :
    TValid DD FD t → t = RNode lab [k] →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l le e) τ Ω'') →
    ClauseComplete k →
    Grounded (MkTyCtx Γ Σ C) (MkAlCtx A N U) M (fill E (ELetLoc l le e)) FD →
    NAtom Lf ∉ expr_names (fill E (ELetLoc l le e)) → NAtom Lf ∉ menv_names M → NAtom Lf ∉ fundecls_names FD →
    LetlocRenamed k Θ Γ Σ C U l le e τ Ω'' Lf ∧ atom_rename (loc_atom l) Lf e = am_expr (repl (loc_atom l) Lf) e.
  Proof.
    intros Hv Ht Hc Hcck Hg HfW HfM HfF.
    assert (HW : ∀ n, n ∈ expr_names (ELetLoc l le e) → n ∈ expr_names (fill E (ELetLoc l le e)))
      by (intros n; apply expr_names_fill).
    apply (lem_letloc_rename_lexical t lab k Θ Γ Σ C A N U l le e τ Ω'' M (fill E (ELetLoc l le e)) Lf); try done.
    - intros a. apply HW.
    - by apply (grounded_cont t lab k Θ Γ Σ C A N U l le e τ Ω'').
  Qed.

  (** A valid [letloc] node has exactly its continuation as child. *)
  Lemma letloc_shape t Θ G Ω l le e τ Ω'' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (ELetLoc l le e) τ Ω'') → ∃ lab k, t = RNode lab [k].
  Proof.
    intros Hv Hc.
    destruct (nc_view (DD := DD) (FD := FD) _ Hv ltac:(by rewrite Hc)) as
      [lab0 ks0 Θ0 Γ0 Σ0 C0 A0 N0 U0 e0 τ0 A0' N0' U0' Ht Hl Hn Hb _ _ _ _ _
      |lab0 mid k0 k1 Θ0 Γ0 Σ0 C0 A0 N0 U0 x t1 e1 e2 τ0 A0' N0' U0' Ω0 O0 Ω1 O1 Ht Hl _ _ _ _ _ _
      |lab0 k0 Θ0 Γ0 Σ0 C0 A0 N0 U0 l0 le0 e0 τ0 A0' N0' U0' A1 N1 Ok Ht Hl Hck HOk _ HN1 HA1 _ _
      |lab0 k0 Θ0 G0 A0 N0 U0 R τa e0 τ0 A0' N0' U0' A1 A2 U2 Ok Ht Hl _ _ _ _ _ _ _ _ _
      |lab0 ks0 s Θ0 G0 Ω0 v pats τ0 Ω0' k0 Ω1 O0 Ht Hl _ _ _ _ _ _
      |lab0 k0 Θ0 s Γ0 Σ0 C0 Ω0 K bs e0 τ0 Ω0' Ωb Ob Ht Hl _ _ _ _ _];
      subst t; unfold tconcl, rlabel in Hc; cbv beta iota in Hc; rewrite Hc in Hl; try discriminate.
    - injection Hl; intros; subst. simpl in Hb. discriminate.
    - by exists lab0, k0.
  Qed.

  (** The theorem read at a [letloc] node: its own child, its own
      components. *)
  Definition RenamedAt (t : rtree TLabel) (Lf : Atom) : Prop :=
    match t with
    | RNode lab [k] =>
        match lconcl lab with
        | JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l le e) τ Ω'') =>
            LetlocRenamed k Θ Γ Σ C U l le e τ Ω'' Lf ∧ atom_rename (loc_atom l) Lf e = am_expr (repl (loc_atom l) Lf) e
        | _ => False
        end
    | _ => False
    end.

  (** At a D-LetLoc-* step: [W = E[redex]], the clause-complete derivation
      of the redex, containment at its inputs, and [L_f] the step's own
      pick ([FreshForTransition]: fresh for [S], [M], [E[redex]] and the
      declarations). *)
  Corollary lem_letloc_rename_at t Θ G Ω r τ Ω'' Θc S M E Lf :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω r τ Ω'') →
    Grounded G Ω M (fill E r) FD → FreshForTransition Θc S M E r FD (NAtom Lf) →
    (∃ l le e, r = ELetLoc l le e) → RenamedAt t Lf.
  Proof.
    intros Hv Hcc Hc Hg [Hf _] (l & le & e & ->).
    destruct (letloc_shape t Θ G Ω l le e τ Ω'' Hv Hc) as (lab & k & ->).
    assert (Hcck : ClauseComplete k) by exact (ClauseComplete_child lab [k] 0 k Hcc eq_refl).
    unfold tconcl, rlabel in Hc. cbv beta iota in Hc. unfold RenamedAt. rewrite Hc. destruct G as [Γ Σ C], Ω as [A N U].
    unfold Fresh, transition_names in Hf. rewrite !elem_of_app in Hf.
    apply (lem_letloc_rename_fill (RNode lab [k]) lab k Θ Γ Σ C A N U l le e τ Ω'' M E Lf); try done; tauto.
  Qed.
End letloc_rename.
