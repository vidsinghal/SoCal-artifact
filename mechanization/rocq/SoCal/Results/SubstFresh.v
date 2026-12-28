(** * lem:subst-fresh for the encoded Freshen

    A clause-complete derivation of a declaration body [e], under the
    source's hypotheses, gives a derivation of the exact term
    [freshen sup e] at the same root region typing environment, contexts,
    input, located type and outputs, at every node the same rule, address,
    role and letregion annotation.

    The construction is three tree maps:
    + regions: the product of the swaps (bound region ↔ its pick)
      ([TValid_rg], the root target [Θ] unchanged);
    + atoms: the product of the swaps (bound atom ↔ its pick)
      ([TValid_am]);
    + variables: Freshen's own traversal ([TValid_vt]).

    After the first two the subject is [Ψ e], whose atom and region
    binders are their picks, and Freshen of [Ψ e] is Freshen of [e]
    ([freshen_inv]). The variable stage then produces exactly
    [freshen sup e].

    Derived inside, not assumed:
    - no region a node names is a pick ([tree_regions]); the atom and
      local-[Θ] forms ([nodes_no_atom_pick], [nodes_theta_no_pick]) are
      recorded, not needed;
    - bound regions outside the root's [Θ] ([bound_regions_theta]);
    - no bound region free in [e] ([region_scope]).

    The statement keeps the derivation's [Θ] and the configuration's
    [Θ_c] apart, and so needs [dom Θ ⊆ dom Θ_c]: transition freshness
    puts a region pick outside [Θ_c]. This is a hypothesis of the
    generalization, not a source defect. The source reads the derivation
    at the configuration's own [Θ] (the dynamic freshness convention),
    and at one environment the inclusion is trivial
    ([lem_subst_fresh_same_theta]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent Results.Coherent
  Rename Results.Rename Prepare AtomMap RegionMap Results.AtomMap Results.RegionMap KeyImage Results.KeyImage
  Results.OutputAtoms Results.RenameAtom Results.SubstReg Results.SubstBridge Results.RegionSupport
  Results.RegionEquiv Results.FreshenInv Results.FreshenVar.

(** ** A product of disjoint region swaps *)

Fixpoint rfwd (ps : list (Region * Region)) (a : Region) : Region :=
  match ps with [] => a | p :: ps' => rswp p.1 p.2 (rfwd ps' a) end.
Fixpoint rbwd (ps : list (Region * Region)) (a : Region) : Region :=
  match ps with [] => a | p :: ps' => rbwd ps' (rswp p.1 p.2 a) end.

Lemma rfwd_rbwd ps a : rfwd ps (rbwd ps a) = a.
Proof. revert a. induction ps as [|p ps IH]; intros a; simpl; [done|]. rewrite IH. apply rswp_invol. Qed.

Lemma rbwd_rfwd ps a : rbwd ps (rfwd ps a) = a.
Proof. revert a. induction ps as [|p ps IH]; intros a; simpl; [done|]. rewrite rswp_invol. apply IH. Qed.

Global Instance rfwd_cancel ps : Cancel (=) (rfwd ps) (rbwd ps).
Proof. intros a. apply rfwd_rbwd. Qed.
Global Instance rfwd_inj ps : Inj (=) (=) (rfwd ps).
Proof. intros a b H. rewrite <-(rbwd_rfwd ps a), <-(rbwd_rfwd ps b). by rewrite H. Qed.

Lemma rfwd_off Rs Rfs a : length Rs = length Rfs → a ∉ Rs → a ∉ Rfs → rfwd (zip Rs Rfs) a = a.
Proof.
  revert Rfs. induction Rs as [|R Rs' IH]; intros [|Rf Rfs'] Hl Ha Haf; simpl in *; try done.
  rewrite IH by (lia || set_solver). unfold rswp. rewrite !decide_False by set_solver. done.
Qed.

Lemma rfwd_on Rs Rfs i R Rf :
  NoDup Rs → NoDup Rfs → length Rs = length Rfs → (∀ a, a ∈ Rfs → a ∉ Rs) →
  Rs !! i = Some R → Rfs !! i = Some Rf → rfwd (zip Rs Rfs) R = Rf.
Proof.
  revert Rfs i. induction Rs as [|R0 Rs' IH]; intros [|Rf0 Rfs'] i Hnd Hndf Hl Hd Hi Hfi; simpl in *; try done; try lia.
  apply NoDup_cons in Hnd as [Hn0 Hnd']. apply NoDup_cons in Hndf as [Hnf0 Hndf'].
  destruct i as [|i]; simpl in *.
  - injection Hi as <-. injection Hfi as <-. rewrite rfwd_off.
    + unfold rswp. by rewrite decide_True.
    + lia.
    + done.
    + intros Hin. apply (Hd R0); [by right|by left].
  - rewrite (IH Rfs' i Hnd' Hndf' ltac:(lia) ltac:(intros a Ha; specialize (Hd a ltac:(by right)); set_solver) Hi Hfi).
    assert (H1 : Rf ≠ R0) by (intros ->; apply (Hd R0); [right; by eapply elem_of_list_lookup_2|by left]).
    assert (H2 : Rf ≠ Rf0) by (intros ->; apply Hnf0; by eapply elem_of_list_lookup_2).
    unfold rswp. by rewrite !decide_False by done.
Qed.

(** ** Binders and their picks, by sort *)

Section align.
  Context {A : Type} (f : Name → option A) (Hf : ∀ n m, sort_of n = sort_of m → is_Some (f n) ↔ is_Some (f m)).

  Lemma omap_SameSorts_length bs sup : SameSorts bs sup → length (omap f bs) = length (omap f sup).
  Proof.
    induction 1 as [|b s bs sup Hs _ IH]; [done|]. simpl.
    destruct (f b) eqn:Eb, (f s) eqn:Es; simpl; [by f_equal| | |exact IH].
    - exfalso. assert (H : is_Some (f s)) by (apply (Hf b s Hs); by eexists). rewrite Es in H. by destruct H as [? [=]].
    - exfalso. assert (H : is_Some (f b)) by (apply (Hf b s Hs); by eexists). rewrite Eb in H. by destruct H as [? [=]].
  Qed.

  Lemma omap_align bs sup k b s x y :
    SameSorts bs sup → bs !! k = Some b → sup !! k = Some s → f b = Some x → f s = Some y →
    ∃ i, omap f bs !! i = Some x ∧ omap f sup !! i = Some y.
  Proof.
    intros Hss. revert k. induction Hss as [|b0 s0 bs sup Hs _ IH]; intros [|k] Hb Hs' Hx Hy; simpl in *; try done.
    - injection Hb as ->. injection Hs' as ->. rewrite Hx, Hy. by exists 0.
    - destruct (IH k Hb Hs' Hx Hy) as (i & H1 & H2).
      destruct (f b0) eqn:Eb, (f s0) eqn:Es; simpl.
      + by exists (S i).
      + exfalso. assert (H : is_Some (f s0)) by (apply (Hf b0 s0 Hs); by eexists). rewrite Es in H. by destruct H as [? [=]].
      + exfalso. assert (H : is_Some (f b0)) by (apply (Hf b0 s0 Hs); by eexists). rewrite Eb in H. by destruct H as [? [=]].
      + by exists i.
  Qed.
End align.

Lemma atoms_sort n m : sort_of n = sort_of m →
  is_Some (match n with NAtom L => Some L | _ => None end) ↔ is_Some (match m with NAtom L => Some L | _ => None end).
Proof. destruct n, m; simpl; try done; intros _; split; intros []; by eexists. Qed.

Lemma regions_sort n m : sort_of n = sort_of m →
  is_Some (match n with NRegion R => Some R | _ => None end) ↔ is_Some (match m with NRegion R => Some R | _ => None end).
Proof. destruct n, m; simpl; try done; intros _; split; intros []; by eexists. Qed.

Lemma SameSorts_sym l1 l2 : SameSorts l1 l2 → SameSorts l2 l1.
Proof. induction 1; constructor; by try symmetry. Qed.

(** ** Names under the two maps *)

Lemma fmap_mjoin_fmap {X Y Z} (h : Y → Z) (g : X → list Y) (l : list X) :
  h <$> mjoin (g <$> l) = mjoin ((λ x, h <$> g x) <$> l).
Proof.
  induction l as [|x l IH]; [done|]. rewrite !fmap_cons.
  change (mjoin (g x :: (g <$> l))) with (g x ++ mjoin (g <$> l)).
  change (mjoin ((h <$> g x) :: ((λ x, h <$> g x) <$> l))) with ((h <$> g x) ++ mjoin ((λ x, h <$> g x) <$> l)).
  by rewrite fmap_app, IH.
Qed.

Lemma mjoin_cons {X} (x : list X) (l : list (list X)) : mjoin (x :: l) = x ++ mjoin l.
Proof. done. Qed.

Section names.
  Context (fa : Atom → Atom) (fg : Region → Region).
  Local Notation ψ := (psin fa fg).

  Lemma loc_names_map l : loc_names (am_loc fa (rg_loc fg l)) = ψ <$> loc_names l.
  Proof. done. Qed.
  Lemma lty_names_map t : lty_names (am_lty fa (rg_lty fg t)) = ψ <$> lty_names t.
  Proof. done. Qed.
  Lemma val_names_map v : val_names (am_val fa (rg_val fg v)) = ψ <$> val_names v.
  Proof. by destruct v. Qed.
  Lemma locexpr_names_map le : locexpr_names (am_le fa (rg_le fg le)) = ψ <$> locexpr_names le.
  Proof. by destruct le. Qed.

  Lemma names_map :
    (∀ e, expr_names (am_expr fa (rg_expr fg e)) = ψ <$> expr_names e ∧
          expr_binders (am_expr fa (rg_expr fg e)) = ψ <$> expr_binders e) ∧
    (∀ p, pat_names (am_pat fa (rg_pat fg p)) = ψ <$> pat_names p ∧
          pat_binders_names (am_pat fa (rg_pat fg p)) = ψ <$> pat_binders_names p).
  Proof.
    apply (Expr_mutind
      (λ e, expr_names (am_expr fa (rg_expr fg e)) = ψ <$> expr_names e ∧
            expr_binders (am_expr fa (rg_expr fg e)) = ψ <$> expr_binders e)
      (λ p, pat_names (am_pat fa (rg_pat fg p)) = ψ <$> pat_names p ∧
            pat_binders_names (am_pat fa (rg_pat fg p)) = ψ <$> pat_binders_names p)).
    - intros v. split; [apply val_names_map|done].
    - intros f locs args. split; [|done]. cbn [am_expr rg_expr expr_names]. rewrite fmap_cons, fmap_app.
      rewrite !fmap_mjoin_fmap, <-!list_fmap_compose. do 2 f_equal; f_equal; apply list_fmap_ext; intros; simpl;
        try done; apply val_names_map.
    - intros K l args. split; [|done]. cbn [am_expr rg_expr expr_names]. rewrite fmap_app.
      rewrite !fmap_mjoin_fmap, <-!list_fmap_compose. f_equal. f_equal. apply list_fmap_ext. intros. apply val_names_map.
    - intros x t e1 e2 [IH1 IB1] [IH2 IB2]. cbn [am_expr rg_expr expr_names expr_binders].
      rewrite !fmap_cons, !fmap_app, IH1, IH2, IB1, IB2. done.
    - intros l le e0 [IH IB]. cbn [am_expr rg_expr expr_names expr_binders].
      rewrite !fmap_cons, !fmap_app, IH, IB, locexpr_names_map. done.
    - intros R τ e0 [IH IB]. cbn [am_expr rg_expr expr_names expr_binders]. rewrite !fmap_cons, IH, IB. done.
    - intros v pats IH. cbn [am_expr rg_expr expr_names expr_binders].
      assert (Hl : mjoin (List.map pat_names (List.map (am_pat fa) (List.map (rg_pat fg) pats))) =
                     ψ <$> mjoin (List.map pat_names pats) ∧
                   mjoin (List.map pat_binders_names (List.map (am_pat fa) (List.map (rg_pat fg) pats))) =
                     ψ <$> mjoin (List.map pat_binders_names pats)).
      { induction IH as [|p ps [IHp IBp] _ [IHps IBps]]; [done|]. cbn [List.map].
        rewrite !mjoin_cons, !fmap_app, IHp, IBp, IHps, IBps. done. }
      destruct Hl as [Hl1 Hl2]. rewrite fmap_app, val_names_map, Hl1, Hl2. done.
    - intros K bs e0 [IH IB]. cbn [am_pat rg_pat pat_names pat_binders_names].
      rewrite !fmap_app, IH, IB, !fmap_mjoin_fmap, <-!list_fmap_compose. split; f_equal; f_equal; apply list_fmap_ext; done.
  Qed.

  Lemma psin_sort n : sort_of (ψ n) = sort_of n.
  Proof. by destruct n. Qed.

  Lemma psin_var n z : ψ n = NVar z → n = NVar z.
  Proof. destruct n; simpl; by intros [= ->]. Qed.
End names.

(** ** Binders and names *)

Lemma binders_names :
  (∀ e n, n ∈ expr_binders e → n ∈ expr_names e) ∧ (∀ p n, n ∈ pat_binders_names p → n ∈ pat_names p).
Proof.
  apply (Expr_mutind (λ e, ∀ n, n ∈ expr_binders e → n ∈ expr_names e)
    (λ p, ∀ n, n ∈ pat_binders_names p → n ∈ pat_names p)); cbn [expr_binders pat_binders_names expr_names pat_names].
  - intros v n []%elem_of_nil.
  - intros f locs args n []%elem_of_nil.
  - intros K l args n []%elem_of_nil.
  - intros x t e1 e2 IH1 IH2 n [->|[Hn|Hn]%elem_of_app]%elem_of_cons; [by left| |]; right; apply elem_of_app; right;
      apply elem_of_app; [left; by apply IH1|right; by apply IH2].
  - intros l le e0 IH n Hn. change (n ∈ loc_names l ++ locexpr_names le ++ expr_names e0).
    change (n ∈ NAtom (loc_atom l) :: expr_binders e0) in Hn. apply elem_of_cons in Hn as [->|Hn]; [by left|].
    do 2 (apply elem_of_app; right). by apply IH.
  - intros R τ e0 IH n [->|Hn]%elem_of_cons; [by left|]. right. by apply IH.
  - intros v pats IH n Hn. apply elem_of_app. right. induction IH as [|p ps IHp _ IHps]; simpl in *; [done|].
    apply elem_of_app in Hn as [Hn|Hn]; apply elem_of_app; [left; by apply IHp|right; by apply IHps].
  - intros K bs e0 IH n [Hn|Hn]%elem_of_app; apply elem_of_app; [left|right; by apply IH].
    apply elem_of_list_join in Hn as (ns & Hn & Hns). apply elem_of_list_fmap in Hns as (b & -> & Hb).
    apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split; [|apply elem_of_list_fmap; by exists b].
    apply elem_of_cons in Hn as [->|Hn]; [by left|]. apply elem_of_list_singleton in Hn as ->. right. by left.
Qed.

Lemma body_names FD fd n : fd ∈ FD → n ∈ expr_names (fd_body fd) → n ∈ fundecls_names FD.
Proof.
  intros Hfd Hn. apply elem_of_list_join. exists (fundecl_names fd). split; [|apply elem_of_list_fmap; by exists fd].
  unfold fundecl_names. right. do 2 (apply elem_of_app; right). done.
Qed.

(** ** Bound regions are outside the node's region typing environment *)

Section bound.
  Context (DD : Decls) (FD : list FunDecl).

  Definition BoundOut (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ Θ _ _ e _ _) => ∀ R, NRegion R ∈ expr_binders e → Θ !! R = None
    | JPat (MkPJ Θ _ _ _ p _ _) => ∀ R, NRegion R ∈ pat_binders_names p → Θ !! R = None
    | _ => True
    end.

  Lemma bnames_no_region bs R : NRegion R ∉ bnames bs.
  Proof.
    induction bs as [|b bs IH]; [by intros ?%elem_of_nil|]. rewrite bnames_cons.
    intros [[=]|[[=]|Hn]%elem_of_cons]%elem_of_cons. by apply IH.
  Qed.

  Theorem bound_regions_theta t : TValid DD FD t → BoundOut (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv.
    assert (IHk : ∀ k, k ∈ ks → TValid DD FD k → BoundOut (tconcl k)) by (rewrite Forall_forall in IH; eauto).
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_Var in Hv as [Hr _].
      destruct e as [w| | | | | |]; simpl in Hr; try contradiction; intros R []%elem_of_nil.
    - destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr _].
      destruct e as [w| | | | | |]; simpl in Hr; try contradiction; intros R []%elem_of_nil.
    - destruct Hs as (? & ? & ? & Θ & G & Ω & fn & locs & args & t & Ω' & ->). intros R []%elem_of_nil.
    - destruct Hs as (? & ? & ? & Θ & G & Ω & K & l & args & t & Ω' & ->). intros R []%elem_of_nil.
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      pose proof (IHk k0 ltac:(by left) Hv0) as B0. pose proof (IHk k1 ltac:(by right; left) Hv1) as B1.
      apply ExpPrem_inv in H0 as (? & ? & ? & ? & ? & E0 & _). apply ExpPrem_inv in H1 as (? & ? & ? & ? & ? & E1 & _).
      rewrite E0 in B0. rewrite E1 in B1. simpl in *. intros R [[=]|[HR|HR]%elem_of_app]%elem_of_cons; auto.
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hv0 & Hp). pose proof (IHk k ltac:(by left) Hv0) as B.
      apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & E & _). rewrite E in B. simpl in *.
      intros R [HR|HR]%elem_of_app; [by apply bnames_no_region in HR|auto].
    - destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & _ & Hks). simpl. intros R HR.
      apply elem_of_list_join in HR as (ns & HR & Hns). apply elem_of_list_In, in_map_iff in Hns as (p & <- & Hp).
      apply elem_of_list_In, elem_of_list_lookup in Hp as (i & Hp).
      destruct (lookup_lt_is_Some_2 ks (S i)) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
      destruct (Hks i p k Hp Hk) as (Hv1 & H1). pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) Hv1) as B.
      apply PatPrem_inv in H1 as (? & ? & ? & ? & ? & E & _). rewrite E in B. by apply B.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R0 & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hv0 & Hp). pose proof (IHk k ltac:(by left) Hv0) as B.
      apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & E & _). rewrite E in B. simpl in *.
      intros R [[=]|HR]%elem_of_cons. auto.
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hv0 & Hp). pose proof (IHk k ltac:(by left) Hv0) as B.
      apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & E & _). rewrite E in B. simpl in *.
      intros R [[=]|HR]%elem_of_cons. auto.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hv0 & Hp). pose proof (IHk k ltac:(by left) Hv0) as B.
      apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & E & _). rewrite E in B. simpl in *.
      intros R [[=]|HR]%elem_of_cons. auto.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hv0 & Hp). pose proof (IHk k ltac:(by left) Hv0) as B.
      apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & E & _). rewrite E in B. simpl in *.
      intros R [[=]|HR]%elem_of_cons. auto.
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hv0 & Hp). pose proof (IHk k ltac:(by left) Hv0) as B.
      apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & E & _). rewrite E in B. simpl in *.
      destruct Hr as (HR0 & _). intros R [[= ->]|HR]%elem_of_cons; [done|].
      specialize (B R HR). destruct (decide (R = R0)) as [->|Hne]; [done|]. by rewrite lookup_insert_ne in B.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L & Θ & P & t & Ω' & ->). done.
  Qed.
End bound.

(** ** The region maps at the identity *)

Local Instance id_cancel_reg : Cancel (=) (λ R : Region, R) (λ R : Region, R).
Proof. by intros R. Qed.
Local Instance id_inj_reg : Inj (=) (=) (λ R : Region, R).
Proof. by intros R1 R2. Qed.

Lemma rg_lty_id t : rg_lty (λ R, R) t = t.
Proof. by destruct t as [ty [a [R π]]]. Qed.
Lemma rg_loc_id l : rg_loc (λ R, R) l = l.
Proof. by destruct l as [a [R π]]. Qed.
Lemma rg_le_id le : rg_le (λ R, R) le = le.
Proof. destruct le; simpl; by rewrite ?rg_loc_id, ?rg_lty_id. Qed.

Lemma rg_tenv_id Γ : rg_tenv (λ R, R) Γ = Γ.
Proof. apply map_eq. intros x. unfold rg_tenv. rewrite lookup_fmap. destruct (Γ !! x); simpl; [by rewrite rg_lty_id|done]. Qed.

Lemma rg_locset_id X : rg_locset (λ R, R) X = X.
Proof. apply set_eq. intros x. rewrite (rg_locset_iff (σ := λ R, R) (σ' := λ R, R)). by rewrite rg_loc_id. Qed.

Lemma rg_cenv_id C : rg_cenv (λ R, R) C = C.
Proof.
  apply map_eq. intros k. rewrite (rg_cenv_bij' (σ := λ R, R) (σ' := λ R, R)), rg_loc_id.
  destruct (C !! k); simpl; [by rewrite rg_le_id|done].
Qed.

Lemma rg_aenv_id A : rg_aenv (λ R, R) A = A.
Proof. apply map_eq. intros R. by rewrite (rg_aenv_bij' (σ := λ R, R) (σ' := λ R, R)). Qed.

Lemma rg_tyctx_id G : rg_tyctx (λ R, R) G = G.
Proof. destruct G. unfold rg_tyctx. simpl. by rewrite rg_tenv_id, rg_locset_id, rg_cenv_id. Qed.

Lemma rg_alctx_id Ω : rg_alctx (λ R, R) Ω = Ω.
Proof. destruct Ω. unfold rg_alctx. simpl. by rewrite rg_aenv_id, !rg_locset_id. Qed.

Lemma NoDup_omap_inj {X Y} (f : X → option Y) l :
  (∀ x y z, f x = Some z → f y = Some z → x = y) → NoDup l → NoDup (omap f l).
Proof.
  intros Hf. induction 1 as [|x l Hx Hnd IH]; simpl; [constructor|]. destruct (f x) as [y|] eqn:E; [|done].
  constructor; [|done]. intros (x' & Hx' & E')%elem_of_list_omap. apply Hx. by rewrite (Hf x x' y E E').
Qed.

Lemma NoDup_atoms_of ns : NoDup ns → NoDup (atoms_of ns).
Proof. apply NoDup_omap_inj. by intros [] [] ? [= <-] [= <-]. Qed.
Lemma NoDup_regions_of ns : NoDup ns → NoDup (regions_of ns).
Proof. apply NoDup_omap_inj. by intros [] [] ? [= <-] [= <-]. Qed.

(** ** The construction and its root *)

(** The three maps, at the supply. *)
Definition sf_atoms (sup : list Name) (e : Expr) : Atom → Atom := fwd (zip (atoms_of (expr_binders e)) (atoms_of sup)).
Definition sf_regions (sup : list Name) (e : Expr) : Region → Region :=
  rfwd (zip (regions_of (expr_binders e)) (regions_of sup)).

(** The renamed derivation: regions at the root's own [Θ], then atoms,
    then Freshen's variable traversal from the empty stack at the root's
    variable environment. *)
Definition subst_fresh_tree (sup : list Name) (Γ : TEnv) (e : Expr) (Θ : Theta) (t : rtree TLabel) : rtree TLabel :=
  vt (MkVSt [] Γ sup) (am_tree (sf_atoms sup e) (rg_tree (sf_regions sup e) Θ t)).

Section main.
  Context (DD : Decls) (FD : list FunDecl).
  Context (t : rtree TLabel) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (Ω Ω' : AlCtx) (e : Expr) (τ̂ : LTy).
  Context (Θc : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) (fd : FunDecl) (sup : list Name).
  Local Notation G := (MkTyCtx Γ Σ C).

  (** The derivation, of a declaration's own body, at the call's
      configuration. *)
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (Hfd : fd ∈ FD) (Hbody : fd_body fd = e).
  Context (Hgr : Grounded G Ω M (fill E r) FD).
  (** D-App's supply. *)
  Context (Hpk : FreshPicks Θc S M E r FD sup).
  (** Ambient: the derivation's [Θ] is within the configuration's. *)
  Context (HΘ : ∀ R, is_Some (Θ !! R) → is_Some (Θc !! R)).
  Context (Hdef : is_Some (freshen sup e)).
  (** sf:scope. *)
  Context (Hsa : NoDup (atoms_of (expr_binders e))) (Hsf : ∀ a, NAtom a ∈ expr_binders e → ¬ FreeIn (NAtom a) e).
  (** sf:outputs. *)
  Context (Hout : ∀ a, NAtom a ∈ expr_binders e →
             ¬ StaticOcc G Ω (NAtom a) ∧ ¬ OutOcc Ω' (NAtom a) ∧ NAtom a ∉ lty_names τ̂).
  (** sf:regs. *)
  Context (Hrd : NoDup (regions_of (expr_binders e)))
          (Hreg : ∀ R, NRegion R ∈ expr_binders e →
             ¬ StaticOcc G Ω (NRegion R) ∧ ¬ OutOcc Ω' (NRegion R) ∧ NRegion R ∉ lty_names τ̂).
  (** sf:locs. *)
  Context (Hlocs : ∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ).

  Local Notation As := (atoms_of (expr_binders e)).
  Local Notation Afs := (atoms_of sup).
  Local Notation Rs := (regions_of (expr_binders e)).
  Local Notation Rfs := (regions_of sup).
  Local Notation fA := (sf_atoms sup e).
  Local Notation fR := (sf_regions sup e).

  (** *** The picks are fresh *)

  Lemma pick_fresh s : s ∈ sup → s ∉ transition_names S M (fill E r) FD ∧ (∀ R, s = NRegion R → Θ !! R = None).
  Proof.
    intros Hs. destruct Hpk as [_ HF]. rewrite Forall_forall in HF. destruct (HF s Hs) as [Hf Hr]. split; [exact Hf|].
    intros R ->. specialize (Hr R eq_refl). apply not_elem_of_dom in Hr.
    destruct (Θ !! R) eqn:ER; [|done]. destruct (HΘ R ltac:(by eexists)) as [x Hx]. by rewrite Hx in Hr.
  Qed.

  Lemma pick_not_body s n : s ∈ sup → n ∈ expr_names e → s ≠ n.
  Proof.
    intros Hs Hn ->. apply (proj1 (pick_fresh n Hs)). unfold transition_names. do 3 (apply elem_of_app; right).
    subst e. by apply (body_names FD fd).
  Qed.

  Lemma pick_not_static s n : s ∈ sup → sort_of n ≠ 2 → StaticOcc G Ω n → s ≠ n.
  Proof.
    intros Hs Hn Hst ->. apply (proj1 (pick_fresh n Hs)). unfold transition_names. apply elem_of_app. right.
    exact (Hgr n Hn Hst).
  Qed.

  Lemma pick_not_decls s n : s ∈ sup → n ∈ fundecls_names FD → s ≠ n.
  Proof.
    intros Hs Hn ->. apply (proj1 (pick_fresh n Hs)). unfold transition_names. do 3 (apply elem_of_app; right). done.
  Qed.

  Lemma pick_not_bound s n : s ∈ sup → n ∈ expr_binders e → s ≠ n.
  Proof. intros Hs Hn. apply pick_not_body; [done|]. by apply (proj1 binders_names). Qed.

  (** At every node, every region is no pick ([tree_regions]). *)
  Lemma nodes_no_pick p lab R : label_at t p = Some lab → LabNOcc lab (NRegion R) → NRegion R ∉ sup.
  Proof.
    intros Hl HR Hin. pose proof (tree_regions t Hv Hcc ltac:(by rewrite Hc) p lab R Hl HR) as Hi.
    rewrite Hc in Hi. destruct Hi as [Hi|[Hi|Hi]].
    - exact (pick_not_body _ _ Hin Hi eq_refl).
    - exact (pick_not_static _ (NRegion R) Hin ltac:(discriminate) Hi eq_refl).
    - exact (pick_not_decls _ _ Hin Hi eq_refl).
  Qed.

  (** At every node, every atom (in its judgment or rule data) is no pick
      ([tree_atoms]). *)
  Lemma nodes_no_atom_pick p lab L : label_at t p = Some lab → LabelOcc lab L → NAtom L ∉ sup.
  Proof.
    intros Hl HL Hin. destruct (tree_atoms t Hv Hcc ltac:(by rewrite Hc)) as (_ & _ & Hs).
    pose proof (Hs p lab L Hl HL) as Hi. rewrite Hc in Hi. destruct Hi as [Hi|Hi].
    - exact (pick_not_body _ _ Hin Hi eq_refl).
    - exact (pick_not_static _ (NAtom L) Hin ltac:(discriminate) Hi eq_refl).
  Qed.

  (** No node's region typing environment has a region pick in its
      domain ([theta_fresh_nodes]): the root's does not, and the local
      ones extend it at letregion binders, which are no picks. *)
  Lemma nodes_theta_no_pick p lab Rf : NRegion Rf ∈ sup → label_at t p = Some lab → judg_theta (lconcl lab) !! Rf = None.
  Proof.
    intros Hin Hl. refine (theta_fresh_nodes DD FD Rf t Hv _ _ p lab Hl).
    - intros p' lab' Hl' HR. by apply (nodes_no_pick p' lab' Rf Hl' HR).
    - rewrite Hc. exact (proj2 (pick_fresh _ Hin) Rf eq_refl).
  Qed.

  (** *** Alignment *)

  Lemma sup_sorts : SameSorts sup (expr_binders e).
  Proof. by apply freshen_defined. Qed.

  Lemma len_atoms : length As = length Afs.
  Proof. apply (omap_SameSorts_length _ atoms_sort). apply SameSorts_sym, sup_sorts. Qed.
  Lemma len_regions : length Rs = length Rfs.
  Proof. apply (omap_SameSorts_length _ regions_sort). apply SameSorts_sym, sup_sorts. Qed.

  Lemma nodup_sup : NoDup sup.
  Proof. by destruct Hpk. Qed.

  Lemma disj_atoms a : a ∈ Afs → a ∉ As.
  Proof.
    intros Ha Hb. apply elem_of_atoms_of in Ha, Hb. exact (pick_not_bound _ _ Ha Hb eq_refl).
  Qed.
  Lemma disj_regions R : R ∈ Rfs → R ∉ Rs.
  Proof.
    intros Ha Hb. apply elem_of_regions_of in Ha, Hb. exact (pick_not_bound _ _ Ha Hb eq_refl).
  Qed.

  Lemma align_atom k a s : expr_binders e !! k = Some (NAtom a) → sup !! k = Some s → s = NAtom (fA a).
  Proof.
    intros Hb Hs. pose proof (Forall2_lookup_lr _ _ _ k s (NAtom a) sup_sorts Hs Hb) as Hso.
    destruct s as [a'| |]; try done.
    destruct (omap_align _ atoms_sort (expr_binders e) sup k _ _ a a' (SameSorts_sym _ _ sup_sorts) Hb Hs eq_refl eq_refl)
      as (i & Hi & Hi').
    unfold sf_atoms. rewrite (fwd_on As Afs i a a'); [done|done|by apply NoDup_atoms_of, nodup_sup|apply len_atoms|
      apply disj_atoms|done|done].
  Qed.

  Lemma align_region k R s : expr_binders e !! k = Some (NRegion R) → sup !! k = Some s → s = NRegion (fR R).
  Proof.
    intros Hb Hs. pose proof (Forall2_lookup_lr _ _ _ k s (NRegion R) sup_sorts Hs Hb) as Hso.
    destruct s as [|R'|]; try done.
    destruct (omap_align _ regions_sort (expr_binders e) sup k _ _ R R' (SameSorts_sym _ _ sup_sorts) Hb Hs eq_refl eq_refl)
      as (i & Hi & Hi').
    unfold sf_regions. rewrite (rfwd_on Rs Rfs i R R'); [done|done|by apply NoDup_regions_of, nodup_sup|apply len_regions|
      apply disj_regions|done|done].
  Qed.

  Lemma aligned : Aligned fA fR (expr_binders e) sup.
  Proof.
    intros k b s Hb Hs Hso. destruct b as [a|R|x]; simpl; [symmetry; by apply (align_atom k)|symmetry; by apply (align_region k)|done].
  Qed.

  (** *** Scope *)

  Lemma bound_out R : NRegion R ∈ expr_binders e → Θ !! R = None.
  Proof. pose proof (bound_regions_theta DD FD t Hv) as H. rewrite Hc in H. apply H. Qed.

  Lemma region_free_scoped R : FreeIn (NRegion R) e → is_Some (Θ !! R).
  Proof. pose proof (region_scope t Hv Hcc ltac:(by rewrite Hc)) as H. rewrite Hc in H. apply H. Qed.

  Lemma free_fixed n : FreeIn n e → sort_of n ≠ 2 → psin fA fR n = n.
  Proof.
    intros Hn Hs. pose proof (proj1 FreeIn_names e n Hn) as Hnm. destruct n as [a|R|x]; simpl; [| |done].
    - f_equal. unfold sf_atoms. apply fwd_off; [apply len_atoms| |].
      + intros Ha%elem_of_atoms_of. by apply (Hsf a).
      + intros Ha%elem_of_atoms_of. exact (pick_not_body _ _ Ha Hnm eq_refl).
    - f_equal. unfold sf_regions. apply rfwd_off; [apply len_regions| |].
      + intros HR%elem_of_regions_of. destruct (region_free_scoped R Hn) as [τ Hτ]. by rewrite bound_out in Hτ.
      + intros HR%elem_of_regions_of. exact (pick_not_body _ _ HR Hnm eq_refl).
  Qed.

  (** Freshen of the region- and atom-renamed body is Freshen of the body. *)
  Lemma freshen_renamed : freshen sup (am_expr fA (rg_expr fR e)) = freshen sup e.
  Proof.
    apply freshen_inv; [apply nodup_sup| |exact free_fixed|exact aligned].
    intros s Hs Hn. exact (pick_not_body _ _ Hs Hn eq_refl).
  Qed.

  (** *** Stage 1: regions *)

  Local Notation D := (λ R : Region, NRegion R ∉ sup).

  Lemma stage1_good : NodesGood D t.
  Proof. intros p lab R Hl HR. by apply (nodes_no_pick p lab R). Qed.

  Lemma stage1_theta : ThetaRel (σ := fR) D Θ Θ.
  Proof.
    intros R HR. destruct (decide (R ∈ Rs)) as [Hin|Hnb].
    - apply elem_of_list_lookup in Hin as (i & Hi).
      destruct (lookup_lt_is_Some_2 Rfs i) as [Rf Hf]; [rewrite <-len_regions; by eapply lookup_lt_Some|].
      unfold sf_regions. rewrite (rfwd_on Rs Rfs i R Rf); [|done|by apply NoDup_regions_of, nodup_sup|apply len_regions|
        apply disj_regions|done|done].
      rewrite (proj2 (pick_fresh (NRegion Rf) ltac:(apply elem_of_regions_of; by eapply elem_of_list_lookup_2)) Rf eq_refl).
      symmetry. apply bound_out. apply elem_of_regions_of. by eapply elem_of_list_lookup_2.
    - unfold sf_regions. rewrite rfwd_off; [done|apply len_regions|done|]. by intros ?%elem_of_regions_of.
  Qed.

  Local Notation t1 := (rg_tree fR Θ t).

  Lemma stage1_valid : TValid DD FD t1.
  Proof.
    apply (TValid_rg (σ := fR) DD FD D); [done|by rewrite Hc|exact stage1_good|]. rewrite Hc. exact stage1_theta.
  Qed.

  (** A region of the root's judgment that is not bound is fixed. *)
  Lemma root_region_fixed R : JNOcc (tconcl t) (NRegion R) → NRegion R ∉ expr_binders e → fR R = R.
  Proof.
    intros HJ Hb. unfold sf_regions. apply rfwd_off; [apply len_regions|by intros ?%elem_of_regions_of|].
    intros HR%elem_of_regions_of. apply (nodes_no_pick [] (rlabel t) R); [by destruct t|by left|done].
  Qed.

  Lemma stage1_root : tconcl t1 = JExp (MkEJ Θ G Ω (rg_expr fR e) τ̂ Ω').
  Proof.
    rewrite tconcl_rg, Hc. simpl. unfold rg_ej. simpl. f_equal. f_equal.
    - rewrite (rg_tyctx_agree fR (λ R, R)); [apply rg_tyctx_id|]. intros R HR.
      apply root_region_fixed; [rewrite Hc; right; left; apply static_split; by left|].
      intros Hb. apply (proj1 (Hreg R Hb)). apply static_split. by left.
    - rewrite (rg_alctx_agree fR (λ R, R)); [apply rg_alctx_id|]. intros R HR.
      apply root_region_fixed; [rewrite Hc; right; left; apply static_split; by right|].
      intros Hb. apply (proj1 (Hreg R Hb)). apply static_split. by right.
    - rewrite (rg_lty_agree fR (λ R, R)); [apply rg_lty_id|]. intros R HR.
      apply root_region_fixed; [rewrite Hc; by right; right; left|]. intros Hb. by apply (proj2 (proj2 (Hreg R Hb))).
    - rewrite (rg_alctx_agree fR (λ R, R)); [apply rg_alctx_id|]. intros R HR.
      apply root_region_fixed; [rewrite Hc; by right; right; right|]. intros Hb. by apply (proj1 (proj2 (Hreg R Hb))).
  Qed.

  (** *** Stage 2: atoms *)

  Local Notation t2 := (am_tree fA t1).

  Lemma stage2_valid : TValid DD FD t2.
  Proof.
    apply (TValid_am (f := fA) (g := bwd (zip As Afs))); [exact stage1_valid|by rewrite stage1_root].
  Qed.

  (** An atom of the root's inputs, result or outputs that is not bound
      is fixed. *)
  Lemma root_atom_fixed L : (NAtom L ∈ expr_names e ∨ StaticOcc G Ω (NAtom L)) → NAtom L ∉ expr_binders e → fA L = L.
  Proof.
    intros HL Hb. unfold sf_atoms. apply fwd_off; [apply len_atoms|by intros ?%elem_of_atoms_of|].
    intros Ha%elem_of_atoms_of. destruct HL as [HL|HL]; [exact (pick_not_body _ _ Ha HL eq_refl)|].
    exact (pick_not_static _ (NAtom L) Ha ltac:(discriminate) HL eq_refl).
  Qed.

  Lemma stage2_root :
    ∃ Ω2 Ω2', tconcl t2 = JExp (MkEJ Θ G Ω2 (am_expr fA (rg_expr fR e)) τ̂ Ω2') ∧ AlCtxEq Ω2 Ω ∧ AlCtxEq Ω2' Ω'.
  Proof.
    destruct (tree_atoms t Hv Hcc ltac:(by rewrite Hc)) as (Ho & Hres & _). rewrite Hc in Ho, Hres.
    exists (am_alctx fA Ω), (am_alctx fA Ω'). rewrite tconcl_am, stage1_root. simpl. unfold am_ej. simpl. split_and!.
    - f_equal. f_equal.
      + rewrite (am_tyctx_agree fA (λ a, a)); [apply am_tyctx_id|]. intros L HL.
        apply root_atom_fixed; [right; unfold StaticOcc; simpl in *; tauto|].
        intros Hb. apply (proj1 (Hout L Hb)). unfold StaticOcc. simpl in *. tauto.
      + rewrite (am_lty_agree fA (λ a, a)); [apply am_lty_id|]. intros L HL.
        apply root_atom_fixed; [by apply Hres|]. intros Hb. by apply (proj2 (proj2 (Hout L Hb))).
    - etransitivity; [|apply am_alctx_id]. apply am_alctx_agree. intros L HL.
      apply root_atom_fixed; [right; unfold StaticOcc, OutOcc in *; tauto|].
      intros Hb. apply (proj1 (Hout L Hb)). unfold StaticOcc, OutOcc in *. tauto.
    - etransitivity; [|apply am_alctx_id]. apply am_alctx_agree. intros L HL.
      apply root_atom_fixed; [by apply Ho|]. intros Hb. by apply (proj1 (proj2 (Hout L Hb))).
  Qed.
  (** *** Stage 3: variables *)

  Local Notation st0 := (MkVSt [] Γ sup).

  Lemma stage3_inv : VInv st0 (tconcl t2).
  Proof.
    destruct stage2_root as (Ω2 & Ω2' & Hr2 & _ & _). rewrite Hr2. simpl.
    destruct (names_map fA fR) as [Hnm _]. destruct (Hnm e) as [Hn Hb]. split_and!.
    - split; [constructor|]. by intros ? ? []%elem_of_nil.
    - intros z s0 Hz Hs0. exact Hs0.
    - exact Hlocs.
    - exists sup, []. split_and!; [by rewrite app_nil_r| |].
      + rewrite Hb. apply Forall2_fmap_r. eapply Forall2_impl; [exact sup_sorts|]. intros a b H. unfold compose. by rewrite psin_sort.
      + intros k b s0 Hbk Hs0 Hso. rewrite Hb, list_lookup_fmap in Hbk. apply fmap_Some in Hbk as (b0 & Hbk & ->).
        rewrite psin_id. apply (aligned k b0 s0 Hbk Hs0). by rewrite psin_sort in Hso.
    - exact nodup_sup.
    - intros s0 Hs0 Hs2 Hin. rewrite Hn in Hin. apply elem_of_list_fmap in Hin as (n & -> & Hn0).
      destruct n as [a|R|x]; simpl in Hs2; try discriminate. exact (pick_not_body _ _ Hs0 Hn0 eq_refl).
  Qed.

  (** *** lem:subst-fresh *)

  Theorem subst_fresh e' :
    freshen sup e = Some e' →
    TValid DD FD (subst_fresh_tree sup Γ e Θ t) ∧ ClauseComplete (subst_fresh_tree sup Γ e Θ t) ∧
    ∃ Ω2 Ω2', tconcl (subst_fresh_tree sup Γ e Θ t) = JExp (MkEJ Θ G Ω2 e' τ̂ Ω2') ∧ AlCtxEq Ω2 Ω ∧ AlCtxEq Ω2' Ω'.
  Proof.
    intros Hfr. unfold subst_fresh_tree. split_and!.
    - apply TValid_vt; [exact stage2_valid|exact stage3_inv].
    - by rewrite ClauseComplete_vt, ClauseComplete_am, ClauseComplete_rg.
    - destruct stage2_root as (Ω2 & Ω2' & Hr2 & H1 & H2). exists Ω2, Ω2'. split_and!; [|done|done].
      rewrite tconcl_vt, Hr2. simpl. do 2 f_equal. unfold vsubj.
      rewrite <-freshen_renamed in Hfr. unfold freshen in Hfr.
      destruct (fr [] (am_expr fA (rg_expr fR e)) sup) as [[e'' [|]]|]; [by injection Hfr|done|done].
  Qed.

  (** *** Node correspondence *)

  (** Every node of the renamed tree is the original node's label, renamed
      at its regions (at some target [Θ]), at its atoms, and by Freshen's
      traversal at a state satisfying the invariant. *)
  Theorem subst_fresh_nodes p :
    (IsNode (subst_fresh_tree sup Γ e Θ t) p ↔ IsNode t p) ∧ role_at (subst_fresh_tree sup Γ e Θ t) p = role_at t p ∧
    ∀ lab, label_at t p = Some lab → ∃ Θp st,
      label_at (subst_fresh_tree sup Γ e Θ t) p = Some (vlab st (am_lab fA (rg_lab fR Θp lab))) ∧
      VInv st (lconcl (am_lab fA (rg_lab fR Θp lab))).
  Proof.
    unfold subst_fresh_tree. split_and!.
    - by rewrite IsNode_vt, IsNode_am, IsNode_rg.
    - by rewrite role_at_vt, role_at_am, role_at_rg.
    - intros lab Hl. destruct (label_at_rg fR t Θ p lab Hl) as [Θp Hl1].
      assert (Hl2 : label_at t2 p = Some (am_lab fA (rg_lab fR Θp lab))) by by rewrite label_at_am, Hl1.
      destruct (vt_nodes DD FD t2 st0 p _ stage2_valid stage3_inv Hl2) as (st & Hl3 & HI). by exists Θp, st.
  Qed.

  (** The keyed positions. Each moves by [g = rg_pos fR]: a letregion's
      region and annotation, a letloc's location and location expression
      (Start's region root, the advancing letlocs' stated position), a data
      constructor's destination, and every node's located type (T-App's
      output). The rule is the same. *)
  Definition SubjCorr (e0 e1 : Expr) : Prop :=
    match e0 with
    | ELetRegion R τa _ => ∃ b, e1 = ELetRegion (fR R) τa b
    | ELetLoc l le _ => ∃ b, e1 = ELetLoc (am_loc fA (rg_loc fR l)) (am_le fA (rg_le fR le)) b
    | EData K l _ => ∃ args, e1 = EData K (am_loc fA (rg_loc fR l)) args
    | _ => True
    end.

  Theorem subst_fresh_keyed p lab :
    label_at t p = Some lab →
    ∃ lab', label_at (subst_fresh_tree sup Γ e Θ t) p = Some lab' ∧ lrule lab' = am_rule fA (rg_rule fR (lrule lab)) ∧
      ∀ Θ0 G0 Ω0 e0 τ0 Ω0', lconcl lab = JExp (MkEJ Θ0 G0 Ω0 e0 τ0 Ω0') →
        ∃ Θ1 G1 Ω1 e1 Ω1', lconcl lab' = JExp (MkEJ Θ1 G1 Ω1 e1 (am_lty fA (rg_lty fR τ0)) Ω1') ∧ SubjCorr e0 e1.
  Proof.
    intros Hl. destruct (proj2 (proj2 (subst_fresh_nodes p)) lab Hl) as (Θp & st & Hl' & HI).
    eexists. split; [exact Hl'|]. split; [done|]. intros Θ0 G0 Ω0 e0 τ0 Ω0' Hj.
    unfold vlab, am_lab, rg_lab in *. rewrite Hj in HI |- *. simpl in HI |- *. do 5 eexists. split; [reflexivity|].
    destruct st as [Γr Gn sup']. simpl in HI. cbn [vs_ren vs_sup].
    destruct e0 as [w|f locs args|K l args|x t1 e1 e2|l le b|R τa b|v pats]; simpl; try done.
    - pose proof HI as (HId & _ & _ & Hal & _). destruct (AlId_fr Γr (EData K (am_loc fA (rg_loc fR l)) (am_val fA <$> (rg_val fR <$> args))) _ Hal)
        as (e'' & s'' & Hfr). unfold vsubj. rewrite Hfr. simpl in Hfr. injection Hfr as <- <-.
      rewrite ren_loc_id by done. by eexists.
    - destruct (letloc_subj Γr Gn _ _ sup' (am_loc fA (rg_loc fR l)) (am_le fA (rg_le fR le)) (am_expr fA (rg_expr fR b)) _ _ HI)
        as (sup1 & e0' & s' & _ & Hfr & _).
      unfold vsubj. rewrite Hfr. by eexists.
    - destruct (letregion_subj Γr Gn _ _ sup' (fR R) τa (am_expr fA (rg_expr fR b)) _ _ HI)
        as (sup1 & e0' & s' & _ & Hfr & _).
      unfold vsubj. rewrite Hfr. by eexists.
  Qed.

  (** [g] fixes every position outside the bound regions and the picks;
      no node names a pick ([nodes_no_pick]). A bound region goes to its
      own pick ([align_region]). *)
  Lemma g_fixed ρ : pos_region ρ ∉ Rs → NRegion (pos_region ρ) ∉ sup → rg_pos fR ρ = ρ.
  Proof.
    intros H1 H2. destruct ρ as [R π]. unfold rg_pos. simpl in *. f_equal. unfold sf_regions.
    apply rfwd_off; [apply len_regions|done|]. by intros ?%elem_of_regions_of.
  Qed.
End main.

(** ** The source's statement *)

(** sf:scope: the bound atoms are distinct, and none is free in [e]. *)
Definition SFScope (e : Expr) : Prop :=
  NoDup (atoms_of (expr_binders e)) ∧ ∀ a, NAtom a ∈ expr_binders e → ¬ FreeIn (NAtom a) e.

(** sf:outputs: the bound atoms are absent from the six inputs, the
    outputs and the result. *)
Definition SFOutputs (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx) : Prop :=
  ∀ a, NAtom a ∈ expr_binders e → ¬ StaticOcc G Ω (NAtom a) ∧ ¬ OutOcc Ω' (NAtom a) ∧ NAtom a ∉ lty_names τ̂.

(** sf:regs: the bound regions are distinct and absent likewise. *)
Definition SFRegs (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx) : Prop :=
  NoDup (regions_of (expr_binders e)) ∧
  ∀ R, NRegion R ∈ expr_binders e → ¬ StaticOcc G Ω (NRegion R) ∧ ¬ OutOcc Ω' (NRegion R) ∧ NRegion R ∉ lty_names τ̂.

(** sf:locs: [Γ]'s range is in [Σ]. *)
Definition SFLocs (Γ : TEnv) (Σ : LocSet) : Prop := ∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ.

(** lem:subst-fresh. The renamed derivation is built from [t] and the
    supply alone ([subst_fresh_tree]). It derives the exact Freshen output
    at the same [Θ], contexts, located type, input and output ([A]
    pointwise), and is clause-complete. *)
Theorem lem_subst_fresh DD FD t Θ Γ Σ C Ω e τ̂ Ω' Θc S M E r fd sup e' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ̂ Ω') →
  fd ∈ FD → fd_body fd = e →
  Grounded (MkTyCtx Γ Σ C) Ω M (fill E r) FD →
  FreshPicks Θc S M E r FD sup →
  (∀ R, is_Some (Θ !! R) → is_Some (Θc !! R)) →
  SFScope e → SFOutputs (MkTyCtx Γ Σ C) Ω e τ̂ Ω' → SFRegs (MkTyCtx Γ Σ C) Ω e τ̂ Ω' → SFLocs Γ Σ →
  freshen sup e = Some e' →
  TValid DD FD (subst_fresh_tree sup Γ e Θ t) ∧ ClauseComplete (subst_fresh_tree sup Γ e Θ t) ∧
  JudgEq (tconcl (subst_fresh_tree sup Γ e Θ t)) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e' τ̂ Ω')).
Proof.
  intros Hv Hcc Hc Hfd Hb Hgr Hpk HΘ [Hsa Hsf] Hout [Hrd Hreg] Hlocs Hfr.
  destruct (subst_fresh DD FD t Θ Γ Σ C Ω Ω' e τ̂ Θc S M E r fd sup Hv Hcc Hc Hfd Hb Hgr Hpk HΘ
    ltac:(by rewrite Hfr) Hsa Hsf Hout Hrd Hreg Hlocs e' Hfr) as (H1 & H2 & Ω2 & Ω2' & H3 & H4 & H5).
  split_and!; [done|done|]. rewrite H3. simpl. by split_and!.
Qed.

(** The source's own reading: the derivation's [Θ] is the configuration's.
    Freshen is parameterized by the ambient transition, [dom Θ] included
    (socal-design, the dynamic freshness convention), and lem:subst-fresh's
    derivation is read at that configuration; its caller
    (lem:preservation-ap) types the body at the configuration's [Θ]. The
    domain condition of [lem_subst_fresh] then holds by reflexivity. The
    general theorem keeps the two environments apart, and its extra
    hypothesis is what that generalization requires; it is not a defect
    of the source. *)
Corollary lem_subst_fresh_same_theta DD FD t Θ Γ Σ C Ω e τ̂ Ω' S M E r fd sup e' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ̂ Ω') →
  fd ∈ FD → fd_body fd = e →
  Grounded (MkTyCtx Γ Σ C) Ω M (fill E r) FD →
  FreshPicks Θ S M E r FD sup →
  SFScope e → SFOutputs (MkTyCtx Γ Σ C) Ω e τ̂ Ω' → SFRegs (MkTyCtx Γ Σ C) Ω e τ̂ Ω' → SFLocs Γ Σ →
  freshen sup e = Some e' →
  TValid DD FD (subst_fresh_tree sup Γ e Θ t) ∧ ClauseComplete (subst_fresh_tree sup Γ e Θ t) ∧
  JudgEq (tconcl (subst_fresh_tree sup Γ e Θ t)) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e' τ̂ Ω')).
Proof.
  intros Hv Hcc Hc Hfd Hb Hgr Hpk. exact (lem_subst_fresh DD FD t Θ Γ Σ C Ω e τ̂ Ω' Θ S M E r fd sup e' Hv Hcc Hc Hfd Hb Hgr
    Hpk (λ R H, H)).
Qed.

(** ** The D-App interface *)

(** D-App's Freshen stage ([dapp_stage1]), at the step's own supply. The
    step supplies:
    - the declaration ([FunctionLookup]): the body is a declaration's own;
    - the supply's freshness and distinctness ([FreshPicks]) for the
      configuration [S; M; E[f [locs] vs]];
    - the exact Freshen output [e₁].

    The obligations, for D-App preservation to discharge:
    - a clause-complete derivation of the body at the call;
    - its groundedness for the call's configuration;
    - [dom Θ ⊆ dom Θ_c] (trivial at the source's one environment);
    - sf:scope, sf:outputs, sf:regs, sf:locs.

    Not claimed: σ ([dapp_stage2]), the parameter substitution
    ([dapp_stage3]), or any typing of the whole contractum. *)
Corollary dapp_stage1_typed DD FD t Θ Γ Σ C Ω τ̂ Ω' Θc S M E fn locs vs ts xs e sup e1 :
  FunctionLookup FD fn ts xs e → FreshPicks Θc S M E (EApp fn locs vs) FD sup → dapp_stage1 sup e = Some e1 →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ̂ Ω') →
  Grounded (MkTyCtx Γ Σ C) Ω M (fill E (EApp fn locs vs)) FD →
  (∀ R, is_Some (Θ !! R) → is_Some (Θc !! R)) →
  SFScope e → SFOutputs (MkTyCtx Γ Σ C) Ω e τ̂ Ω' → SFRegs (MkTyCtx Γ Σ C) Ω e τ̂ Ω' → SFLocs Γ Σ →
  TValid DD FD (subst_fresh_tree sup Γ e Θ t) ∧ ClauseComplete (subst_fresh_tree sup Γ e Θ t) ∧
  JudgEq (tconcl (subst_fresh_tree sup Γ e Θ t)) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e1 τ̂ Ω')).
Proof.
  intros (fd & Hfd & _ & _ & _ & Hb & _) Hpk Hs Hv Hcc Hc Hgr HΘ Hsc Hout Hreg Hlocs.
  by eapply (lem_subst_fresh DD FD t Θ Γ Σ C Ω e τ̂ Ω' Θc S M E (EApp fn locs vs) fd sup e1).
Qed.

(** ** Node correspondence, at the source's hypotheses *)

Section corr.
  Context (DD : Decls) (FD : list FunDecl) (t : rtree TLabel) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv)
    (Ω Ω' : AlCtx) (e : Expr) (τ̂ : LTy) (Θc : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) (fd : FunDecl)
    (sup : list Name) (e' : Expr).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ̂ Ω'))
    (Hfd : fd ∈ FD) (Hb : fd_body fd = e) (Hgr : Grounded (MkTyCtx Γ Σ C) Ω M (fill E r) FD)
    (Hpk : FreshPicks Θc S M E r FD sup) (HΘ : ∀ R, is_Some (Θ !! R) → is_Some (Θc !! R))
    (Hsc : SFScope e) (Hout : SFOutputs (MkTyCtx Γ Σ C) Ω e τ̂ Ω') (Hreg : SFRegs (MkTyCtx Γ Σ C) Ω e τ̂ Ω')
    (Hlocs : SFLocs Γ Σ) (Hfr : freshen sup e = Some e').

  (** Nodes, roles and rules are kept; each node's label is the original's
      renamed by the three maps. *)
  Corollary lem_subst_fresh_nodes p :
    (IsNode (subst_fresh_tree sup Γ e Θ t) p ↔ IsNode t p) ∧ role_at (subst_fresh_tree sup Γ e Θ t) p = role_at t p ∧
    ∀ lab, label_at t p = Some lab → ∃ Θp st,
      label_at (subst_fresh_tree sup Γ e Θ t) p =
        Some (vlab st (am_lab (sf_atoms sup e) (rg_lab (sf_regions sup e) Θp lab))) ∧
      VInv st (lconcl (am_lab (sf_atoms sup e) (rg_lab (sf_regions sup e) Θp lab))).
  Proof.
    destruct Hsc as [Hsa Hsf], Hreg as [Hrd Hrg].
    exact (subst_fresh_nodes DD FD t Θ Γ Σ C Ω Ω' e τ̂ Θc S M E r fd sup Hv Hcc Hc Hfd Hb Hgr Hpk HΘ
      ltac:(by rewrite Hfr) Hsa Hsf Hout Hrd Hrg Hlocs p).
  Qed.

  (** The keyed positions move by [g = rg_pos (sf_regions sup e)]. *)
  Corollary lem_subst_fresh_keyed p lab :
    label_at t p = Some lab →
    ∃ lab', label_at (subst_fresh_tree sup Γ e Θ t) p = Some lab' ∧
      lrule lab' = am_rule (sf_atoms sup e) (rg_rule (sf_regions sup e) (lrule lab)) ∧
      ∀ Θ0 G0 Ω0 e0 τ0 Ω0', lconcl lab = JExp (MkEJ Θ0 G0 Ω0 e0 τ0 Ω0') →
        ∃ Θ1 G1 Ω1 e1 Ω1', lconcl lab' = JExp (MkEJ Θ1 G1 Ω1 e1 (am_lty (sf_atoms sup e) (rg_lty (sf_regions sup e) τ0)) Ω1') ∧
          SubjCorr e sup e0 e1.
  Proof.
    destruct Hsc as [Hsa Hsf], Hreg as [Hrd Hrg].
    exact (subst_fresh_keyed DD FD t Θ Γ Σ C Ω Ω' e τ̂ Θc S M E r fd sup Hv Hcc Hc Hfd Hb Hgr Hpk HΘ
      ltac:(by rewrite Hfr) Hsa Hsf Hout Hrd Hrg Hlocs p lab).
  Qed.
End corr.
