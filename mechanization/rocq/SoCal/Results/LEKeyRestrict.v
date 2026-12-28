(** * lem:preservation-le, carrying the continuation: lem:weaken-c's key and value restrictions

    lem:weaken-c's restrictions 2 and 3 ([CRootOK], SoCal.Results.Weaken)
    are read at every node's own constraint environment. Here they are
    derived for added entries whose keys' atoms occur neither in the root's
    [C] nor in the root's subject (Lean: [CRootOK.of_fresh],
    [CRootOK.of_fresh_corr], [Results/LEKeyRestrict.lean]).

    - A node's [C] is the root's together with the entries of the
      [letloc]s enclosing it (lem:cenv, [lem_cenv]), each naming only names
      of the root's subject ([nodeC_names]); an entry added against the
      node's [C] is added against the root's ([cenv_grows]).
    - Restriction 2 ([NoAdv]) at a T-DataConstructor's destination, a
      T-App's output and every position of its output family, and a
      T-LetLoc-Advance-Tags' chain root: each is a location on an atom of
      the node's subject, hence of the root's subject, or (the chain root)
      on an atom of the node's [C], hence of the root's [C] or subject
      ([chainroot_atoms]); an added key's atom is neither.
    - Restriction 3 ([NoPred]) at the non-root positions of a T-App's
      output family is the value restriction. No typing rule gives it; it
      is carried as an explicit hypothesis ([TAppNoPred]), read against the
      root's [C] at every T-App node of the tree, and not replaced by a ban
      on every new predecessor. lem:preservation-le's value-site argument
      discharges it ([le_tapp_nopred], [SoCal.Results.LEValue]).
    - The transformed-tree form ([TAppNoPred_sr]): the hypothesis on the
      actual continuation [D₂] moves to its renamed tree [sr_tree k Θ'' D₂],
      every T-App output standing on a name of [e₂], which the
      renamed-from name is not. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms Flow Results.Flow Chains
  Results.AllocDomain Results.Weaken Results.CEnv Results.BinderScope AtomMap Results.AtomMap RegionMap
  Results.RegionMap Results.RenameAtom Results.WorldWeaken Results.LSBridge Results.LRBridge Results.LEScope
  Results.LECarry.

(** The value restriction at every T-App node of [t], against [C]: no
    entry [C₁] adds names a non-root position of the node's output family
    as its predecessor. *)
Definition TAppNoPred (DD : Decls) (C1 C : CEnv) (t : rtree TLabel) : Prop :=
  ∀ p lab, label_at t p = Some lab →
    match lrule lab, lconcl lab with
    | RApp _ _ _, JExp (MkEJ _ _ _ (EApp _ _ _) τo _) =>
        ∀ πc, PathOf DD (lty_ty τo) πc → πc ≠ [] →
          NoPred C1 C (MkLoc (loc_atom (lty_loc τo)) (pos_extend (loc_pos (lty_loc τo)) πc))
    | _, _ => True
    end.

Section keys.
  Context (DD : Decls) (FD : list FunDecl).

  (** Every name of a node's [C] is a name of the root's [C] or of the
      root's subject. *)
  Lemma nodeC_names t Θ G Ω e0 τ̂ Ω' p Cn n :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e0 τ̂ Ω') → nodeC t p = Some Cn →
    n ∈ cenv_names Cn → n ∈ cenv_names (tc_C G) ∨ n ∈ expr_names e0.
  Proof.
    intros Hv Hc HCn (k & le & Hk & Hn)%elem_of_cenv_names.
    destruct (proj1 (lem_cenv (DD := DD) (FD := FD) t p (tc_C G) Cn Hv ltac:(by rewrite Hc) HCn k le) Hk)
      as [H0|(a0 & r & lab & -> & Hl & He)].
    - left. apply elem_of_cenv_names. by exists k, le.
    - right. destruct (letloc_entry_subj lab k le He) as (e' & Hs').
      destruct (desc_subject (DD := DD) (FD := FD) a0 t lab (SExp e0) _ Hv ltac:(by rewrite Hc) ltac:(by rewrite Hc) Hl Hs')
        as (Hsub & _ & _).
      apply (Hsub n). simpl. cbn [expr_names]. set_solver.
  Qed.

  (** A node's subject names only names of the root's subject. *)
  Lemma node_subject_names t Θ G Ω e0 τ̂ Ω' p lab Θn Gn Ωn en τn Ωn' n :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e0 τ̂ Ω') → label_at t p = Some lab →
    lconcl lab = JExp (MkEJ Θn Gn Ωn en τn Ωn') → n ∈ expr_names en → n ∈ expr_names e0.
  Proof.
    intros Hv Hc Hl Hlab Hn.
    destruct (desc_subject (DD := DD) (FD := FD) p t lab (SExp e0) (SExp en) Hv ltac:(by rewrite Hc) ltac:(by rewrite Hc) Hl
      ltac:(by rewrite Hlab)) as (Hsub & _ & _).
    by apply (Hsub n).
  Qed.

  (** A node's rule conditions. *)
  Lemma node_rule t p lab : TValid DD FD t → label_at t p = Some lab → RuleConcl DD FD lab.
  Proof.
    intros Hv Hl. unfold label_at in Hl. destruct (subtree_at t p) as [[lab0 ks]|] eqn:Hs; [|done].
    simpl in Hl. injection Hl as <-. eapply TValid_RuleConcl, TValid_subtree; done.
  Qed.

  (** A T-App node's output location stands in its subject. *)
  Lemma tapp_out_names Θn Gn Ωn fn locs args τo Ωn' ts xs ef n :
    RuleConcl DD FD (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θn Gn Ωn (EApp fn locs args) τo Ωn'))) →
    n ∈ loc_names (lty_loc τo) → n ∈ expr_names (EApp fn locs args).
  Proof.
    intros Hr Hn. simpl in Hr. destruct Gn as [Γ Σ C], Ωn as [A N U], Ωn' as [A' N' U'].
    destruct Hr as (_ & _ & _ & _ & _ & _ & Hloc & _). cbn [expr_names]. apply elem_of_cons. right.
    apply elem_of_app. left. apply elem_of_list_join. exists (loc_names (lty_loc τo)). split; [done|].
    apply elem_of_list_fmap. exists (lty_loc τo). split; [done|]. by eapply elem_of_list_lookup_2.
  Qed.

  (** [CRootOK.of_fresh]: restrictions 2 and 3 at every node's own [C],
      for entries added against the root's [C] at keys whose atoms occur
      in neither the root's [C] nor its subject, restriction 3's T-App
      clause carried as [TAppNoPred]. *)
  Theorem CRootOK_of_fresh t Θ G Ω e0 τ̂ Ω' C1 :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e0 τ̂ Ω') →
    (∀ k le, C1 !! k = Some le → tc_C G !! k = None →
       NAtom (loc_atom k) ∉ cenv_names (tc_C G) ∧ NAtom (loc_atom k) ∉ expr_names e0) →
    TAppNoPred DD C1 (tc_C G) t → CRootOK DD C1 t.
  Proof.
    intros Hv Hc Hadd Hv3 p lab Hl.
    pose proof (node_rule t p lab Hv Hl) as Hr. specialize (Hv3 p lab Hl).
    destruct lab as [r [[Θn Gn Ωn en τn Ωn']|j|j|j]]; [|unfold NodeCOK; simpl; destruct r; done..].
    assert (HCn : nodeC t p = Some (tc_C Gn)) by (unfold nodeC; rewrite Hl; done).
    assert (Hgrow : ∀ key, tc_C Gn !! key = None → tc_C G !! key = None).
    { exact (cenv_grows DD FD t p (MkTLabel r (JExp (MkEJ Θn Gn Ωn en τn Ωn'))) (tc_C G) (tc_C Gn) Hv
        ltac:(by rewrite Hc) Hl eq_refl). }
    assert (Hsub : ∀ n, n ∈ expr_names en → n ∈ expr_names e0).
    { intros n. apply (node_subject_names t Θ G Ω e0 τ̂ Ω' p _ Θn Gn Ωn en τn Ωn' n Hv Hc Hl eq_refl). }
    assert (Hnames : ∀ n, n ∈ cenv_names (tc_C Gn) → n ∈ cenv_names (tc_C G) ∨ n ∈ expr_names e0).
    { intros n. apply (nodeC_names t Θ G Ω e0 τ̂ Ω' p _ n Hv Hc HCn). }
    assert (Hnoadv : ∀ k, NAtom (loc_atom k) ∈ cenv_names (tc_C G) ∨ NAtom (loc_atom k) ∈ expr_names e0 →
      NoAdv C1 (tc_C Gn) k).
    { intros k Hk le H1 H2. destruct (Hadd k le H1 (Hgrow k H2)) as [Ha Hb]. exfalso. destruct Hk; contradiction. }
    unfold NodeCOK. simpl. destruct r; try done; destruct en as [|fn locs args|K l args| |l0 le0 e'| |]; try done.
    - (* T-App: the output and its family stand on the output's atom, a name of the subject *)
      assert (Ho : NAtom (loc_atom (lty_loc τn)) ∈ expr_names e0).
      { apply Hsub. apply (tapp_out_names _ _ _ _ _ _ _ _ _ _ _ _ Hr). unfold loc_names. set_solver. }
      split; [apply Hnoadv; by right|]. intros πc Hp Hne. split; [apply Hnoadv; by right|].
      apply (NoPred_mono C1 (tc_C G) (tc_C Gn)); [done|]. by apply Hv3.
    - (* T-DataConstructor: the destination, a name of the subject *)
      apply Hnoadv. right. apply Hsub. cbn [expr_names]. unfold loc_names. set_solver.
    - (* T-LetLoc-Advance-Tags: the chain root, on the predecessor's atom or an atom of the node's C *)
      simpl in Hr. destruct Gn as [Γ Σ C], Ωn as [A N U]. destruct le0 as [|l' K| |]; try contradiction.
      destruct Hr as (_ & _ & _ & _ & Hcr & _). simpl.
      destruct (chainroot_atoms _ _ _ Hcr) as [Ha|Ha]; simpl in Ha.
      + apply Hnoadv. right. apply Hsub. rewrite Ha. cbn [expr_names locexpr_names]. unfold loc_names. set_solver.
      + apply Hnoadv. destruct (Hnames _ Ha); [by left|by right].
  Qed.

  (** ** The transformed-tree form *)

  (** At every T-App node of [t], the output location's names are names of
      the root's subject. *)
  Lemma tapp_out_root t Θ G Ω e0 τ̂ Ω' p lab ts xs ef Θn Gn Ωn fn locs args τo Ωn' n :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e0 τ̂ Ω') → label_at t p = Some lab →
    lab = MkTLabel (RApp ts xs ef) (JExp (MkEJ Θn Gn Ωn (EApp fn locs args) τo Ωn')) →
    n ∈ loc_names (lty_loc τo) → n ∈ expr_names e0.
  Proof.
    intros Hv Hc Hl -> Hn. pose proof (node_rule t p _ Hv Hl) as Hr.
    apply (node_subject_names t Θ G Ω e0 τ̂ Ω' p _ Θn Gn Ωn (EApp fn locs args) τo Ωn' n Hv Hc Hl eq_refl).
    by apply (tapp_out_names Θn Gn Ωn fn locs args τo Ωn' ts xs ef n).
  Qed.

  (** The value restriction on [D₂] holds of its renamed tree: a T-App
      output stands on names of [e₂], which the renamed-from name is not,
      so the action leaves it (and its family) in place. *)
  Theorem TAppNoPred_sr k Θ'' t Θ G Ω e0 τ̂ Ω' C1 C :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e0 τ̂ Ω') →
    (match k with
     | SR_id => True
     | SR_atom L Lf => NAtom L ∉ expr_names e0
     | SR_region R Rf => NRegion R ∉ expr_names e0
     end) →
    TAppNoPred DD C1 C t → TAppNoPred DD C1 C (sr_tree k Θ'' t).
  Proof.
    intros Hv Hc Hk Hnp p lab' Hl'. destruct k as [|L Lf|R Rf]; simpl in *.
    - exact (Hnp p lab' Hl').
    - rewrite label_at_am in Hl'. destruct (label_at t p) as [lab|] eqn:Hl; [|done]. simpl in Hl'.
      injection Hl' as <-. specialize (Hnp p lab Hl).
      destruct lab as [[] [[Θn Gn Ωn [] τo Ωn']|[]|[]|[]]]; simpl in *; try done.
      assert (Ha : repl L Lf (loc_atom (lty_loc τo)) = loc_atom (lty_loc τo)).
      { unfold repl. case_decide as HL; [|done]. exfalso. apply Hk.
        eapply (tapp_out_root t Θ G Ω e0 τ̂ Ω' p _ _ _ _ Θn Gn Ωn _ _ _ τo Ωn' _ Hv Hc Hl eq_refl).
        unfold loc_names. rewrite HL. set_solver. }
      destruct τo as [τ0 [a ρ]]. simpl in *. rewrite Ha. exact Hnp.
    - unfold subst_reg_tree in Hl'. rewrite label_at_ww in Hl'.
      destruct (label_at (rg_tree (rrepl R Rf) (theta_ext R Rf (judg_theta (tconcl t))) t) p) as [lab0|] eqn:Hl0;
        [|done].
      simpl in Hl'. injection Hl' as <-.
      destruct (label_at_rg_inv (rrepl R Rf) t _ p lab0 Hl0) as (Θp & lab & Hl & ->).
      specialize (Hnp p lab Hl).
      destruct lab as [[] [[Θn Gn Ωn [] τo Ωn']|[]|[]|[]]]; simpl in *; try done.
      assert (Hfix : rg_loc (rrepl R Rf) (lty_loc τo) = lty_loc τo).
      { apply rg_loc_fix. intros HR. apply Hk.
        eapply (tapp_out_root t Θ G Ω e0 τ̂ Ω' p _ _ _ _ Θn Gn Ωn _ _ _ τo Ωn' _ Hv Hc Hl eq_refl).
        unfold loc_names, pos_names. rewrite HR. set_solver. }
      destruct τo as [τ0 lo]. simpl in Hfix.
      assert (Hp : rg_pos (rrepl R Rf) (loc_pos lo) = loc_pos lo) by (apply (f_equal loc_pos) in Hfix; done).
      simpl in *. rewrite ?Hp. exact Hnp.
  Qed.
End keys.
