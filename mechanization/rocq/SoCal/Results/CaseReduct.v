(** * D-Case's exact reduct: binders, scope, adequacy, containment

    Lean [Results/CaseSingly.lean] ([SinglyBound.caseReduct]) and
    [Results/PreservationCA.lean] ([caseReduct_adeq], [Adequate.reduct],
    [caseReduct_regions], [ca_grounded]). TeX: the paragraphs "Binder
    discipline", "Environment-name containment" and "Region typing
    environment" of lem:preservation-ca's proof.

    The reduct is the exact [r = vsub θ (rn (case_ren bs Lfs) eκ)], not an
    α-variant ([dcase_reduct_typed] relates it to the step's [osub]). The
    clause-local [case_ren] is not a step renaming.

    - [case_reduct_binders]: [r]'s binders are [eκ]'s, literally: neither [rn]
      nor [vsub] moves a binder.
    - [case_singly]: def:singlybound for [r]. Binder uniqueness makes [case_ren]
      textual on [eκ] ([case_reduct_textual]); it is injective on [eκ]'s names,
      the targets being fresh for the redex. The discarded clauses only remove
      binders, and the values substituted name [Lfs] and the scrutinee's region,
      which no binder of [eκ] names.
    - [case_reduct_adq], [case_adequate]: adequacy reads positions alone, so
      the atom renaming is invisible to it, and each value substituted stands
      in the scrutinee's region. No typing premise is needed.
    - [case_reduct_names]: every name of [r] is the redex's or a fresh atom;
      [case_reduct_regions]: [eκ]'s regions stay in [r].
    - [case_grounded] ([case_grounded_gen] generally): def:grounded at [fill E r], although the scrutinee and the
      unselected clauses disappear. A scrutinee name is [M]'s (swf:complete); a
      clause atom is [M]'s, and a clause region is [M]'s or names the selected
      clause too ([lem_name_census]), at a binder (the scrutinee's region) or in
      the body, which [r] keeps.
    - [case_new_loc_names], [case_new_loc_local]: rp:local's facts about the
      fresh locations. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Resolve Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename
  Results.Rename Subst Results.Subst CASubst Results.CASubst Prepare Results.Prepare Admission Results.Admission
  Coherent Results.Coherent Alloc StoreWF Dynamic Results.Dynamic AtomMap Results.AtomMap Results.AtomEquiv
  Results.AllocDomain Results.OutputAtoms Results.Inversion Results.SubstBridge Results.BinderScope
  Results.PendingOut Results.CallCensus Results.ScopeTransport Results.LSBridge Results.ReductSingly
  Results.ReductAdequacy Results.PreservationLS Results.MapFresh Results.NameCensus Results.StoreCase Package.

Local Notation AtomOnly Γ := (Forall (λ ab : Name * Name, ∃ a b, ab = (NAtom a, NAtom b)) Γ).

(** ** D-Case's renaming moves atoms only *)

Lemma case_ren_atoms bs Lfs : AtomOnly (case_ren bs Lfs).
Proof.
  apply Forall_forall. intros [a b] Hab. unfold case_ren in Hab.
  apply elem_of_zip_l in Hab as Ha'. apply elem_of_zip_r in Hab as Hb'.
  apply elem_of_list_fmap in Ha' as (a0 & -> & _). apply elem_of_list_fmap in Hb' as (b0 & -> & _). by exists a0, b0.
Qed.

Lemma cr_shadow_atoms ns (Γ : Ren) : AtomOnly Γ → AtomOnly (shadow ns Γ).
Proof.
  rewrite !Forall_forall. intros H ab Hab. unfold shadow in Hab. apply elem_of_list_filter in Hab as [_ Hab]. by apply H.
Qed.

(** ** The renaming and the substitution keep adequacy *)

Section adq.
  Context (DD : Decls).

  Lemma cr_adq_rn :
    (∀ e Γ Θ, AtomOnly Γ → ExprAdq DD Θ e → ExprAdq DD Θ (rn Γ e)) ∧
    (∀ p Γ Θ, AtomOnly Γ → PatAdq DD Θ p → PatAdq DD Θ (rn_pat Γ p)).
  Proof.
    apply (Expr_mutind (λ e, ∀ Γ Θ, AtomOnly Γ → ExprAdq DD Θ e → ExprAdq DD Θ (rn Γ e))
                       (λ p, ∀ Γ Θ, AtomOnly Γ → PatAdq DD Θ p → PatAdq DD Θ (rn_pat Γ p)));
      cbn [rn rn_pat ExprAdq PatAdq].
    - intros v Γ Θ HA H. rewrite (ren_val_atoms Γ HA). by apply ValAdq_am.
    - intros g locs args Γ Θ HA [Hl Ha]. rewrite Forall_forall in Hl. rewrite Forall_forall in Ha. split; apply Forall_fmap; apply Forall_forall.
      + intros l Hin. change (LocAdq DD Θ (ren_loc Γ l)). rewrite (ren_loc_atoms Γ HA). by apply LocAdq_am, Hl.
      + intros v Hin. change (ValAdq DD Θ (ren_val Γ v)). rewrite (ren_val_atoms Γ HA). by apply ValAdq_am, Ha.
    - intros K l args Γ Θ HA [Hl Ha]. rewrite Forall_forall in Ha. split.
      + rewrite (ren_loc_atoms Γ HA). by apply LocAdq_am.
      + apply Forall_fmap, Forall_forall. intros v Hin. change (ValAdq DD Θ (ren_val Γ v)).
        rewrite (ren_val_atoms Γ HA). by apply ValAdq_am, Ha.
    - intros x t e1 e2 IH1 IH2 Γ Θ HA (Ht & H1 & H2). split_and!.
      + rewrite (ren_lty_atoms Γ HA). by apply LtyAdq_am.
      + by apply IH1.
      + apply IH2; [by apply cr_shadow_atoms|done].
    - intros l le e IH Γ Θ HA (Hl & Hle & He). split_and!.
      + rewrite (ren_pos_atoms Γ HA). exact Hl.
      + rewrite (ren_le_atoms Γ HA). by apply LeAdq_am.
      + apply IH; [by apply cr_shadow_atoms|done].
    - intros R τ e IH Γ Θ HA (HR & Hd & He). split_and!; [done|done|]. apply IH; [by apply cr_shadow_atoms|done].
    - intros v pats IH Γ Θ HA [Hv Hps]. split.
      + rewrite (ren_val_atoms Γ HA). by apply ValAdq_am.
      + clear Hv. induction IH as [|p ps Hp _ IHps]; [done|]. destruct Hps as [Hp0 Hps]. split; [by apply Hp|by apply IHps].
    - intros K bs e IH Γ Θ HA [Hbs He]. split.
      + apply Forall_fmap. rewrite Forall_forall in Hbs |- *. intros b Hb.
        change (LtyAdq DD Θ (rn_binder Γ b).2). unfold rn_binder. cbn [fst snd]. rewrite (ren_pos_atoms Γ HA).
        exact (Hbs b Hb).
      + apply IH; [by apply cr_shadow_atoms|done].
  Qed.

  Lemma cr_adq_mono Θ R τ v : Θ !! R = None → ValAdq DD Θ v → ValAdq DD (<[R := τ]> Θ) v.
  Proof.
    intros HR Hv. destruct v as [x|l]; [done|]. destruct Hv as (τ0 & Hτ0 & Hd). exists τ0. split; [|done].
    rewrite lookup_insert_ne; [done|]. intros ->. congruence.
  Qed.

  Lemma cr_adq_sv θ Θ v : (∀ x u, θ !! x = Some u → ValAdq DD Θ u) → ValAdq DD Θ v → ValAdq DD Θ (sv θ v).
  Proof.
    intros Hθ Hv. destruct v as [x|l]; simpl; [|done]. destruct (θ !! x) as [u|] eqn:E; simpl; [|done]. by apply (Hθ x).
  Qed.

  Lemma cr_adq_vsub :
    (∀ e θ Θ, (∀ x u, θ !! x = Some u → ValAdq DD Θ u) → ExprAdq DD Θ e → ExprAdq DD Θ (vsub θ e)) ∧
    (∀ p θ Θ, (∀ x u, θ !! x = Some u → ValAdq DD Θ u) → PatAdq DD Θ p → PatAdq DD Θ (vsub_pat θ p)).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ θ Θ, (∀ x u, θ !! x = Some u → ValAdq DD Θ u) → ExprAdq DD Θ e → ExprAdq DD Θ (vsub θ e))
      (λ p, ∀ θ Θ, (∀ x u, θ !! x = Some u → ValAdq DD Θ u) → PatAdq DD Θ p → PatAdq DD Θ (vsub_pat θ p)));
      cbn [vsub vsub_pat ExprAdq PatAdq].
    - intros v θ Θ Hθ H. by apply cr_adq_sv.
    - intros g locs args θ Θ Hθ [Hl Ha]. split; [done|]. rewrite Forall_forall in Ha. apply Forall_fmap, Forall_forall.
      intros v Hin. apply cr_adq_sv; [done|by apply Ha].
    - intros K l args θ Θ Hθ [Hl Ha]. split; [done|]. rewrite Forall_forall in Ha. apply Forall_fmap, Forall_forall.
      intros v Hin. apply cr_adq_sv; [done|by apply Ha].
    - intros x t e1 e2 IH1 IH2 θ Θ Hθ (Ht & H1 & H2). split_and!; [done|by apply IH1|].
      apply IH2; [|done]. intros y u Hy. apply lookup_delete_Some in Hy as [_ Hy]. by apply (Hθ y).
    - intros l le e IH θ Θ Hθ (Hl & Hle & He). split_and!; [done|done|by apply IH].
    - intros R τ e IH θ Θ Hθ (HR & Hd & He). split_and!; [done|done|]. apply IH; [|done].
      intros y u Hy. apply cr_adq_mono; [done|by apply (Hθ y)].
    - intros v pats IH θ Θ Hθ [Hv Hps]. split; [by apply cr_adq_sv|]. clear Hv.
      induction IH as [|p ps Hp _ IHps]; [done|]. destruct Hps as [Hp0 Hps]. split; [by apply Hp|by apply IHps].
    - intros K bs e IH θ Θ Hθ [Hbs He]. split; [done|]. apply IH; [|done]. intros y u Hy.
      rewrite lookup_foldr_delete in Hy. destruct (decide _); [done|]. by apply (Hθ y).
  Qed.

  Lemma cr_case_pat_adq Θ v pats κ p : pats !! κ = Some p → ExprAdq DD Θ (ECase v pats) → PatAdq DD Θ p.
  Proof.
    intros Hκ [_ Hps]. revert κ Hκ. induction pats as [|q ps IH]; intros [|κ] Hκ; simpl in Hκ; try done.
    - injection Hκ as <-. by destruct Hps.
    - destruct Hps as [_ Hps]. by apply (IH Hps κ).
  Qed.
End adq.

(** ** The substitution's values *)

Lemma case_theta_vals xs Lfs ρs K m n θ x u :
  vec_subst xs (case_vals Lfs (case_poss ρs K m n)) = Some θ → θ !! x = Some u →
  ∃ h L, Lfs !! h = Some L ∧ h < n ∧ u = VLoc (MkLoc L (case_pos ρs K m (S h))).
Proof.
  unfold vec_subst. destruct (decide _) as [_|]; [|discriminate]. intros [= <-] Hx.
  apply elem_of_list_to_map_2, elem_of_zip_r, elem_of_list_lookup in Hx as (h & Hh).
  unfold case_vals in Hh. apply lookup_zip_with_Some in Hh as (L & ρ & -> & HL & Hρ).
  apply case_poss_lookup in Hρ as [Hlt ->]. by exists h, L.
Qed.

Lemma case_subnamed xs Lfs ρs K m n θ a :
  vec_subst xs (case_vals Lfs (case_poss ρs K m n)) = Some θ → SubNamed θ a →
  (∃ L, L ∈ Lfs ∧ a = NAtom L) ∨ a = NRegion (pos_region ρs).
Proof.
  intros Hθ (x & u & Hx & Ha). destruct (case_theta_vals _ _ _ _ _ _ _ _ _ Hθ Hx) as (h & L & HL & _ & ->).
  apply elem_of_loc_names in Ha as [->| ->].
  - left. exists L. split; [by eapply elem_of_list_lookup_2|done].
  - right. simpl. by rewrite case_pos_region.
Qed.

(** ** The fresh locations (rp:local) *)

Lemma case_new_loc Lfs ρs K m n l :
  l ∈ (list_to_set (zip_with MkLoc Lfs (case_poss ρs K m n)) : LocSet) →
  ∃ h L, Lfs !! h = Some L ∧ h < n ∧ l = MkLoc L (case_pos ρs K m (S h)).
Proof.
  intros Hl. apply elem_of_list_to_set, elem_of_lookup_zip_with in Hl as (h & L & ρ & -> & HL & Hρ).
  apply case_poss_lookup in Hρ as [Hlt ->]. by exists h, L.
Qed.

Theorem case_new_loc_names Lfs ρs K m n l :
  l ∈ (list_to_set (zip_with MkLoc Lfs (case_poss ρs K m n)) : LocSet) →
  loc_atom l ∈ Lfs ∧ pos_region (loc_pos l) = pos_region ρs.
Proof.
  intros (h & L & HL & _ & ->)%case_new_loc. split; [by eapply elem_of_list_lookup_2|]. apply case_pos_region.
Qed.

(** ** Adequacy of the reduct *)

Theorem case_reduct_adq DD Θ ls pats κ K bs eκ Lfs m n θ :
  pats !! κ = Some (PClause K bs eκ) →
  vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
  ExprAdq DD Θ (ECase (VLoc ls) pats) → ExprAdq DD Θ (vsub θ (rn (case_ren bs Lfs) eκ)).
Proof.
  intros Hκ Hθ Hadq. pose proof (cr_case_pat_adq DD _ _ _ _ _ Hκ Hadq) as [_ Hb].
  apply (proj1 (cr_adq_vsub DD)).
  - intros x u Hx. destruct (case_theta_vals _ _ _ _ _ _ _ _ _ Hθ Hx) as (h & L & _ & _ & ->).
    destruct Hadq as [(τ & Hτ & Hd) _]. exists τ. simpl. by rewrite case_pos_region.
  - apply (proj1 (cr_adq_rn DD)); [apply case_ren_atoms|done].
Qed.

(** ** The reduct's binders *)

Theorem case_reduct_binders θ bs Lfs eκ : expr_binders (vsub θ (rn (case_ren bs Lfs) eκ)) = expr_binders eκ.
Proof. rewrite (proj1 (proj1 vsub_binders_calls _ _)). exact (proj1 (proj1 rn_binders_calls _ _)). Qed.

Lemma cr_omap_sub {A B} (g : A → option B) (l k : list A) : l `sublist_of` k → omap g l `sublist_of` omap g k.
Proof.
  induction 1 as [|x l k _ IH|x l k _ IH]; simpl; [constructor| |].
  - destruct (g x); [by apply sublist_skip|done].
  - destruct (g x); [by apply sublist_cons|done].
Qed.

Lemma cr_atoms_sub l k : l `sublist_of` k → atoms_of l `sublist_of` atoms_of k.
Proof. apply cr_omap_sub. Qed.

Lemma cr_regions_sub l k : l `sublist_of` k → regions_of l `sublist_of` regions_of k.
Proof. apply cr_omap_sub. Qed.

Lemma cr_NoDup_sub {A} (l k : list A) : l `sublist_of` k → NoDup k → NoDup l.
Proof.
  induction 1 as [|x l k Hs IH|x l k Hs IH]; intros Hnd; [constructor| |].
  - apply NoDup_cons in Hnd as [Hx Hnd]. constructor; [|by apply IH]. intros Hin. apply Hx.
    eapply elem_of_submseteq; [exact Hin|by apply sublist_submseteq].
  - apply NoDup_cons in Hnd as [_ Hnd]. by apply IH.
Qed.

Lemma cr_pat_sub v pats κ p : pats !! κ = Some p → pat_binders_names p `sublist_of` expr_binders (ECase v pats).
Proof.
  cbn [expr_binders]. revert κ. induction pats as [|q ps IH]; intros [|κ] H; simpl in H; try done; simpl.
  - injection H as <-. by apply sublist_inserts_r.
  - apply sublist_inserts_l. by apply (IH κ).
Qed.

Lemma cr_body_sub K bs e : expr_binders e `sublist_of` pat_binders_names (PClause K bs e).
Proof. cbn [pat_binders_names]. by apply sublist_inserts_l. Qed.

Lemma cr_clause_sub v pats κ K bs e : pats !! κ = Some (PClause K bs e) → expr_binders e `sublist_of` expr_binders (ECase v pats).
Proof. intros Hκ. etrans; [apply (cr_body_sub K bs)|by apply (cr_pat_sub v pats κ)]. Qed.

(** The clause's annotation atoms are no binders of its body. *)
Lemma case_binder_free v pats κ K bs eκ FD Lb Rb :
  pats !! κ = Some (PClause K bs eκ) → SinglyBoundAgainst (ECase v pats) FD Lb Rb →
  ∀ L, L ∈ binder_atoms bs → NAtom L ∉ expr_binders eκ.
Proof.
  intros Hκ (Ha & _) L HL Hb. unfold sb_atoms in Ha. apply NoDup_app in Ha as (Ha & _ & _).
  assert (H : NoDup (atoms_of (pat_binders_names (PClause K bs eκ)))).
  { eapply cr_NoDup_sub; [apply cr_atoms_sub, (cr_pat_sub v pats κ), Hκ|exact Ha]. }
  cbn [pat_binders_names] in H. rewrite atoms_of_app in H. apply NoDup_app in H as (_ & Hdis & _).
  apply (Hdis L); apply elem_of_atoms_of; [|done].
  unfold binder_atoms in HL. apply elem_of_list_fmap in HL as (b & -> & Hbm). apply elem_of_list_join.
  exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))]. split; [set_solver|]. apply elem_of_list_fmap. by exists b.
Qed.

(** With the annotation atoms no binders of the body, the lexical renaming is textual. *)
Theorem case_reduct_textual bs Lfs eκ :
  (∀ L, L ∈ binder_atoms bs → NAtom L ∉ expr_binders eκ) → length Lfs = length bs →
  rn (case_ren bs Lfs) eκ = am_expr (ren_atom (case_ren bs Lfs)) eκ.
Proof.
  intros Hfree Hlen. apply (rn_atoms_textual _ (case_ren_atoms bs Lfs)). intros nb Hnb. unfold case_ren.
  rewrite fst_zip by (rewrite !length_fmap; unfold binder_atoms; rewrite length_fmap; lia).
  intros (L & -> & HL)%elem_of_list_fmap. exact (Hfree L HL Hnb).
Qed.

Lemma case_ren_on bs Lfs a :
  NoDup (binder_atoms bs) → length Lfs = length bs → a ∈ binder_atoms bs → ren_atom (case_ren bs Lfs) a ∈ Lfs.
Proof.
  intros Hnd Hlen Ha. assert (Hl : length (binder_atoms bs) = length bs) by (unfold binder_atoms; apply length_fmap).
  apply elem_of_list_lookup in Ha as (i & Hi). destruct (lookup_lt_is_Some_2 Lfs i) as [Lf HLf].
  { apply lookup_lt_Some in Hi. lia. }
  unfold case_ren. rewrite (ren_atom_zip_on _ Lfs i a Lf Hnd ltac:(lia) Hi HLf). by eapply elem_of_list_lookup_2.
Qed.

Lemma case_ren_off bs Lfs a : length Lfs = length bs → a ∉ binder_atoms bs → ren_atom (case_ren bs Lfs) a = a.
Proof.
  intros Hlen Ha. assert (Hl : length (binder_atoms bs) = length bs) by (unfold binder_atoms; apply length_fmap).
  unfold case_ren. apply ren_atom_zip_off; [lia|done].
Qed.

(** Every name of the reduct is the redex's or a fresh atom. *)
Theorem case_reduct_names ls pats κ K bs eκ Lfs m n θ a :
  pats !! κ = Some (PClause K bs eκ) → length Lfs = length bs → NoDup (binder_atoms bs) →
  (∀ L, L ∈ binder_atoms bs → NAtom L ∉ expr_binders eκ) →
  vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
  a ∈ expr_names (vsub θ (rn (case_ren bs Lfs) eκ)) →
  a ∈ expr_names (ECase (VLoc ls) pats) ∨ ∃ L, L ∈ Lfs ∧ a = NAtom L.
Proof.
  intros Hκ Hlen Hnd Hfree Hθ Ha.
  assert (Hsub : ∀ x, x ∈ expr_names eκ → x ∈ expr_names (ECase (VLoc ls) pats)).
  { intros x Hx. apply (pat_names_case _ _ κ (PClause K bs eκ)); [done|]. cbn [pat_names]. apply elem_of_app. by right. }
  destruct (proj1 vsub_names _ θ a Ha) as [H|H].
  - rewrite (case_reduct_textual bs Lfs eκ Hfree Hlen), (proj1 (names_amf _)) in H.
    apply elem_of_list_fmap in H as (a0 & -> & Ha0). destruct a0 as [L|R|x]; simpl; [|left; by apply Hsub|left; by apply Hsub].
    destruct (decide (L ∈ binder_atoms bs)) as [HL|HL].
    + right. exists (ren_atom (case_ren bs Lfs) L). split; [by apply case_ren_on|done].
    + left. rewrite case_ren_off by done. by apply Hsub.
  - destruct (case_subnamed _ _ _ _ _ _ _ _ Hθ H) as [HL| ->]; [by right|left].
    cbn [expr_names]. apply elem_of_app. left. apply loc_region_name.
Qed.

(** ** def:singlybound for the reduct (Lean [SinglyBound.caseReduct]) *)

Theorem case_singly Θ S M E ls pats κ K bs eκ FD Lb Rb Lfs m n θ :
  pats !! κ = Some (PClause K bs eκ) →
  FreshPicks Θ S M E (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) →
  length Lfs = length bs → NoDup (binder_atoms bs) →
  vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
  SinglyBoundAgainst (ECase (VLoc ls) pats) FD Lb Rb →
  SinglyBoundAgainst (vsub θ (rn (case_ren bs Lfs) eκ)) FD Lb Rb.
Proof.
  intros Hκ Hfp Hlen Hnd Hθ Hsb.
  pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as HSD.
  pose proof (case_binder_free _ _ _ _ _ _ _ _ _ Hκ Hsb) as Hfree.
  pose proof (case_reduct_textual bs Lfs eκ Hfree Hlen) as Htext.
  destruct (case_picks _ _ _ _ _ _ _ Hfp) as [HndF _].
  assert (Hfr : ∀ L, L ∈ Lfs → NAtom L ∉ expr_names (ECase (VLoc ls) pats) ∧ NAtom L ∉ fundecls_names FD).
  { intros L HL. destruct Hfp as [_ Hf]. rewrite Forall_forall in Hf.
    destruct (Hf (NAtom L) ltac:(by apply elem_of_list_fmap_1)) as [Hf' _].
    split; intros Hin; apply Hf'; unfold transition_names; rewrite !elem_of_app; right; right; [left; by apply expr_names_fill|by right]. }
  assert (Hsub : ∀ x, x ∈ expr_names eκ → x ∈ expr_names (ECase (VLoc ls) pats)).
  { intros x Hx. apply (pat_names_case _ _ κ (PClause K bs eκ)); [done|]. cbn [pat_names]. apply elem_of_app. by right. }
  assert (HLs : ∀ L, L ∈ binder_atoms bs → NAtom L ∈ expr_names (ECase (VLoc ls) pats)).
  { intros L HL. apply (pat_names_case _ _ κ (PClause K bs eκ)); [done|]. cbn [pat_names]. apply elem_of_app. left.
    unfold binder_atoms in HL. apply elem_of_list_fmap in HL as (b & -> & Hb).
    apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split; [right; by left|].
    apply elem_of_list_fmap. by exists b. }
  assert (Hdisj : ∀ a, a ∈ Lfs → a ∉ binder_atoms bs) by (intros a Ha HaL; exact (proj1 (Hfr a Ha) (HLs a HaL))).
  assert (Hlb : length (binder_atoms bs) = length Lfs) by (unfold binder_atoms; rewrite length_fmap; lia).
  (* the renaming is injective on the body's names *)
  assert (HI : AInj (ren_atom (case_ren bs Lfs)) (expr_names eκ)).
  { intros [a|R|x] [b|R'|y] Ha Hb Heq; simpl in Heq; try discriminate; [|done|done]. injection Heq as Heq.
    assert (Haf : a ∉ Lfs) by (intros H; exact (proj1 (Hfr a H) (Hsub _ Ha))).
    assert (Hbf : b ∉ Lfs) by (intros H; exact (proj1 (Hfr b H) (Hsub _ Hb))).
    unfold case_ren in Heq. rewrite <-(fwd_ren _ Lfs a Hnd HndF Hlb Hdisj Haf), <-(fwd_ren _ Lfs b Hnd HndF Hlb Hdisj Hbf) in Heq.
    f_equal. by eapply fwd_inj. }
  (* scope discipline *)
  destruct (scope_case_pat _ _ _ _ HSD Hκ) as [HSκ _].
  destruct HSD as (_ & Hval & _).
  assert (HS1 : ScopeDisc (rn (case_ren bs Lfs) eκ)) by (rewrite Htext; by apply (proj1 (ScopeDisc_am _))).
  assert (HS2 : ScopeDisc (vsub θ (rn (case_ren bs Lfs) eκ))).
  { apply (proj1 vsub_scope); [done|]. intros nb Hnb. rewrite (proj1 (proj1 rn_binders_calls _ _)) in Hnb. intros Hsn.
    apply scope_elem_of_ar in Hnb as [Hb Hs].
    destruct (case_subnamed _ _ _ _ _ _ _ _ Hθ Hsn) as [(L & HL & ->)| ->].
    - exact (proj1 (Hfr L HL) (Hsub _ (expr_binders_names _ _ Hb))).
    - refine (Hval κ _ Hκ _ _ (loc_region_name ls)). apply scope_elem_of_ar. split; [by apply nc_pat_body|done]. }
  destruct Hsb as (Ha & Hr & _ & Hd).
  split_and!.
  - unfold sb_atoms in *. rewrite case_reduct_binders. eapply cr_NoDup_sub; [|exact Ha].
    apply sublist_app; [apply cr_atoms_sub, (cr_clause_sub _ pats κ K bs), Hκ|done].
  - unfold sb_regions in *. rewrite case_reduct_binders. eapply cr_NoDup_sub; [|exact Hr].
    apply sublist_app; [apply cr_regions_sub, (cr_clause_sub _ pats κ K bs), Hκ|done].
  - by apply ScopeDisc_MainScope_main.
  - apply (DeclScope_replace _ _ FD Hd). intros a Ha' _.
    destruct (case_reduct_names _ _ _ _ _ _ _ _ _ _ _ Hκ Hlen Hnd Hfree Hθ Ha') as [H|(L & HL & ->)]; [by left|right].
    exact (proj2 (Hfr L HL)).
Qed.

(** ** The reduct keeps the body's regions *)

Section erase.
  Local Notation c := (λ _ : Atom, MkAtom 0).

  (** Under a constant atom map, an atom-only renaming is invisible. *)
  Lemma cr_rn_erase :
    (∀ e Γ, AtomOnly Γ → am_expr c (rn Γ e) = am_expr c e) ∧
    (∀ p Γ, AtomOnly Γ → am_pat c (rn_pat Γ p) = am_pat c p).
  Proof.
    assert (Hv : ∀ Γ v, AtomOnly Γ → am_val c (ren_val Γ v) = am_val c v).
    { intros Γ v HA. rewrite (ren_val_atoms Γ HA). by destruct v. }
    assert (Hl : ∀ Γ l, AtomOnly Γ → am_loc c (ren_loc Γ l) = am_loc c l).
    { intros Γ l HA. by rewrite (ren_loc_atoms Γ HA). }
    assert (Ht : ∀ Γ t, AtomOnly Γ → am_lty c (ren_lty Γ t) = am_lty c t).
    { intros Γ t HA. by rewrite (ren_lty_atoms Γ HA). }
    assert (Hb : ∀ Γ b, AtomOnly Γ → am_binder c (rn_binder Γ b) = am_binder c b).
    { intros Γ [x t] HA. unfold rn_binder, am_binder, am_lty, am_loc. simpl. by rewrite (ren_pos_atoms Γ HA). }
    apply (Expr_mutind (λ e, ∀ Γ, AtomOnly Γ → am_expr c (rn Γ e) = am_expr c e)
                       (λ p, ∀ Γ, AtomOnly Γ → am_pat c (rn_pat Γ p) = am_pat c p));
      cbn [rn rn_pat am_expr am_pat].
    - intros v Γ HA. by rewrite Hv.
    - intros g locs args Γ HA. f_equal; rewrite <-list_fmap_compose; apply list_fmap_ext; intros i x _; simpl; [by apply Hl|by apply Hv].
    - intros K l args Γ HA. rewrite Hl by done. f_equal. rewrite <-list_fmap_compose. apply list_fmap_ext. intros i x _. simpl. by apply Hv.
    - intros x t e1 e2 IH1 IH2 Γ HA. rewrite Ht, IH1, IH2 by (done || by apply cr_shadow_atoms). done.
    - intros l le e IH Γ HA. rewrite IH by (by apply cr_shadow_atoms). f_equal.
      + unfold am_loc. simpl. by rewrite (ren_pos_atoms Γ HA).
      + rewrite (ren_le_atoms Γ HA). by destruct le.
    - intros R τ e IH Γ HA. rewrite IH by (by apply cr_shadow_atoms). done.
    - intros v pats IH Γ HA. rewrite Hv by done. f_equal. induction IH as [|p ps Hp _ IHps]; [done|]. simpl.
      by rewrite Hp, IHps.
    - intros K bs e IH Γ HA. rewrite IH by (by apply cr_shadow_atoms). f_equal.
      rewrite <-list_fmap_compose. apply list_fmap_ext. intros i x _. simpl. by apply Hb.
  Qed.

  Lemma cr_rn_region Γ e R : AtomOnly Γ → NRegion R ∈ expr_names e → NRegion R ∈ expr_names (rn Γ e).
  Proof.
    intros HA H. assert (H' : NRegion R ∈ expr_names (am_expr c e)).
    { rewrite (proj1 (names_amf c)). apply elem_of_list_fmap. by exists (NRegion R). }
    rewrite <-(proj1 cr_rn_erase e Γ HA), (proj1 (names_amf c)) in H'.
    apply elem_of_list_fmap in H' as ([a|R'|x] & Heq & Hin); simpl in Heq; try discriminate. by injection Heq as <-.
  Qed.
End erase.

Lemma cr_sv_keep θ w a : sort_of a ≠ 2 → a ∈ val_names w → a ∈ val_names (sv θ w).
Proof. intros Hs Ha. apply sv_names_b; [done|]. intros x ->. by destruct Hs. Qed.

Lemma cr_args_keep θ args a : sort_of a ≠ 2 → a ∈ mjoin (val_names <$> args) → a ∈ mjoin (val_names <$> (sv θ <$> args)).
Proof.
  intros Hs. rewrite !elem_of_mjoin_fmap. intros (v & Hv & Ha). exists (sv θ v). split; [by apply elem_of_list_fmap_1|].
  by apply cr_sv_keep.
Qed.

(** A substitution drops no atom or region. *)
Lemma cr_vsub_keep :
  (∀ e θ a, sort_of a ≠ 2 → a ∈ expr_names e → a ∈ expr_names (vsub θ e)) ∧
  (∀ p θ a, sort_of a ≠ 2 → a ∈ pat_names p → a ∈ pat_names (vsub_pat θ p)).
Proof.
  apply (Expr_mutind (λ e, ∀ θ a, sort_of a ≠ 2 → a ∈ expr_names e → a ∈ expr_names (vsub θ e))
                     (λ p, ∀ θ a, sort_of a ≠ 2 → a ∈ pat_names p → a ∈ pat_names (vsub_pat θ p)));
    cbn [vsub vsub_pat expr_names pat_names].
  - intros v θ a Hs Ha. by apply cr_sv_keep.
  - intros g locs args θ a Hs Ha. rewrite elem_of_cons, elem_of_app in Ha |- *. destruct Ha as [H|[H|H]]; [by left|by right; left|].
    right; right. by apply cr_args_keep.
  - intros K l args θ a Hs Ha. rewrite elem_of_app in Ha |- *. destruct Ha as [H|H]; [by left|right]. by apply cr_args_keep.
  - intros x t e1 e2 IH1 IH2 θ a Hs Ha. rewrite elem_of_cons, !elem_of_app in Ha |- *.
    destruct Ha as [H|[H|[H|H]]]; [by left|by right; left|right; right; left; by apply IH1|right; right; right; by apply IH2].
  - intros l le e IH θ a Hs Ha. rewrite !elem_of_app in Ha |- *.
    destruct Ha as [H|[H|H]]; [by left|by right; left|right; right; by apply IH].
  - intros R τ e IH θ a Hs Ha. rewrite elem_of_cons in Ha |- *. destruct Ha as [H|H]; [by left|right; by apply IH].
  - intros v pats IH θ a Hs Ha. rewrite elem_of_app in Ha |- *. destruct Ha as [H|H]; [left; by apply cr_sv_keep|right].
    apply elem_of_list_join in H as (ns & Hn & Hl). apply elem_of_list_In, in_map_iff in Hl as (p & <- & Hp).
    rewrite Forall_forall in IH. apply elem_of_list_join. exists (pat_names (vsub_pat θ p)).
    split; [apply (IH p); [by apply elem_of_list_In|done|done]|]. apply elem_of_list_In. rewrite map_map.
    apply (in_map (λ q, pat_names (vsub_pat θ q))). done.
  - intros K bs e IH θ a Hs Ha. rewrite elem_of_app in Ha |- *. destruct Ha as [H|H]; [by left|right; by apply IH].
Qed.

Theorem case_reduct_regions θ bs Lfs eκ R :
  NRegion R ∈ expr_names eκ → NRegion R ∈ expr_names (vsub θ (rn (case_ren bs Lfs) eκ)).
Proof.
  intros H. apply (proj1 cr_vsub_keep); [done|]. apply cr_rn_region; [apply case_ren_atoms|done].
Qed.

(** ** The frame's adequacy (Lean [Adequate.reduct]) *)

Theorem case_adequate DD Θ G Ω ls pats S M FD b κ K bs eκ Lfs m n cj f θ :
  pats !! κ = Some (PClause K bs eκ) →
  vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
  Adequate DD Θ (judg_frame G Ω None (Some (ECase (VLoc ls) pats)) S M FD b) →
  Adequate DD Θ (judg_frame
    (MkTyCtx (tc_G G) (tc_S G ∪ list_to_set (zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n))) (tc_C G)) Ω None
    (Some (vsub θ (rn (case_ren bs Lfs) eκ))) S
    (list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M) FD b).
Proof.
  intros Hκ Hθ Hadq.
  assert (Hred : ExprAdq DD Θ (ECase (VLoc ls) pats)).
  { destruct Hadq as (_ & _ & H3 & _). simpl in H3. by apply Forall_cons in H3 as [? _]. }
  assert (Hls : ∃ τ, Θ !! pos_region (loc_pos ls) = Some τ ∧ Declared DD τ) by (by destruct Hred).
  apply (adequate_ext DD Θ G Ω _ Ω (ECase (VLoc ls) pats) _ S M _ FD b Hadq).
  - intros R [HR|HR].
    + destruct HR as [H|[H|[H|H]]]; simpl in H.
      * left. by left.
      * apply elem_of_locset_names in H as (l & Hl & Hn). apply elem_of_union in Hl as [Hl|Hl].
        -- left. right; left. by eapply nc_loc_in.
        -- right; right. destruct (case_new_loc_names _ _ _ _ _ _ Hl) as [_ Hr].
           apply elem_of_loc_names in Hn as [[=]|[= ->]]. by rewrite Hr.
      * left. right; right; left. done.
      * left. right; right; right. done.
    + apply elem_of_menv_names in HR as (l & c & Hl & Hn).
      destruct (case_map_cases _ _ _ _ _ _ _ _ _ _ Hl) as [Ho|(h & L & _ & -> & _)].
      * right; left. apply elem_of_menv_names. by exists l, c.
      * right; right. apply elem_of_loc_names in Hn as [[=]|[= ->]]. simpl. by rewrite case_pos_region.
  - intros p Hp. by left.
  - intros t [Ht|Ht]; [by left|by right].
  - exact (case_reduct_adq DD Θ ls pats κ K bs eκ Lfs m n θ Hκ Hθ Hred).
Qed.

(** ** rp:local at the fresh locations *)

Theorem case_new_loc_local ls pats Lfs fr K m n l :
  l ∈ (list_to_set (zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n)) : LocSet) →
  LocLocal (ECase (VLoc ls) pats) Lfs fr l.
Proof.
  intros [Ha Hr]%case_new_loc_names. split; [by right|left]. rewrite Hr. cbn [expr_names]. apply elem_of_app. left.
  apply loc_region_name.
Qed.

(** ** Environment-name containment (Lean [ca_grounded]) *)

Section grounded.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The general form, as Lean's: [M''] extends [M], a new location's atom is
      [M'']'s and its region the scrutinee's, and [e''] keeps the body's regions. *)
  Theorem case_grounded_gen tr Θ G Ω ls pats t Ω' M S E κ K bs eκ M'' Σ'' e'' :
    TValid DD FD tr → ClauseComplete tr → tconcl tr = JExp (MkEJ Θ G Ω (ECase (VLoc ls) pats) t Ω') →
    StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S →
    AOfSort DD Θ (ac_A Ω) →
    (∀ y s, tc_G G !! y = Some s → lty_loc s ∈ tc_S G) →
    Grounded G Ω M (fill E (ECase (VLoc ls) pats)) FD →
    pats !! κ = Some (PClause K bs eκ) →
    (∀ l c, M !! l = Some c → M'' !! l = Some c) →
    (∀ l, l ∈ Σ'' → l ∈ tc_S G ∨ (NAtom (loc_atom l) ∈ menv_names M'' ∧ pos_region (loc_pos l) = pos_region (loc_pos ls))) →
    (∀ R, NRegion R ∈ expr_names eκ → NRegion R ∈ expr_names e'') →
    Grounded (MkTyCtx (tc_G G) Σ'' (tc_C G)) Ω M'' (fill E e'') FD.
  Proof.
    intros Hv Hcc Hc Hswf Hsort HΓ Hgr Hκ HMM HΣ He a Ho Hs.
    pose proof (lem_name_census DD FD tr Θ G Ω (VLoc ls) pats t Ω' M S Hv Hcc Hc Hswf Hsort HΓ) as Hcensus.
    assert (Hmono : ∀ n, n ∈ menv_names M → n ∈ menv_names M'').
    { intros n (l & c & Hl & Hn)%elem_of_menv_names. apply elem_of_menv_names. exists l, c. split; [by apply HMM|done]. }
    (* the scrutinee, its names [M]'s; the selected clause's binders, in its region *)
    destruct G as [Γ Σ C]. simpl in *.
    destruct (tinv_case tr _ _ _ _ _ _ _ Hv Hc) as (s & ks & Htr & _ & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hcl).
    apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & _ & _ & _).
    destruct (tinv_concloc k0 _ _ _ _ _ _ Hv0 Hc0) as (_ & Hcl0). simpl in Hcl0.
    destruct Hcl0 as (Hsl & HlsΣ & _).
    destruct Hswf as (Hcomp & _).
    assert (HlM : ∀ n, n ∈ loc_names ls → n ∈ menv_names M).
    { intros n Hn. destruct (Hcomp ls HlsΣ) as (c & Hm & _). by eapply (nc_mres (DD := DD) (Θ := Θ)). }
    assert (Hbreg : ∀ b, b ∈ bs → pos_region (loc_pos (lty_loc b.2)) = pos_region (loc_pos ls)).
    { intros b Hb. apply elem_of_list_lookup in Hb as [h Hh].
      destruct (lookup_lt_is_Some_2 ks (Datatypes.S κ)) as [kc Hkc]; [rewrite Hlen; apply lookup_lt_Some in Hκ; lia|].
      destruct (Hcl κ _ kc Hκ Hkc) as (Hvc & Hpc).
      apply PatPrem_inv in Hpc as (Gc & Ac & Nc & Uc & Oc & Hcc' & <- & _).
      destruct (tinv_pattern kc _ _ _ _ _ _ _ _ _ _ _ Hvc Hcc') as (_ & _ & Hrp & _).
      simpl in Hrp. destruct Hrp as (_ & _ & _ & _ & _ & Hposp).
      rewrite (Hposp h b Hh). rewrite Hsl. destruct (decide _); simpl; [|done]. by destruct (loc_pos (lty_loc s)). }
    (* a new location's names are [M'']'s; otherwise the old components *)
    assert (Hstat : a ∈ menv_names M'' ∨ StaticOcc (MkTyCtx Γ Σ C) Ω a).
    { destruct Hs as [H|[H|[H|H]]]; simpl in H.
      - right. by left.
      - apply elem_of_locset_names in H as (l & Hl & Hn). destruct (HΣ l Hl) as [HS|[Hat Hr]].
        + right. right; left. by eapply nc_loc_in.
        + left. apply elem_of_loc_names in Hn as [->| ->]; [done|]. rewrite Hr. apply Hmono, HlM, loc_region_name.
      - right. right; right; left. done.
      - right. right; right; right. done. }
    rewrite !elem_of_app.
    destruct Hstat as [HM|Hstat]; [by left|].
    pose proof (Hgr a Ho Hstat) as Hg. rewrite !elem_of_app in Hg.
    destruct Hg as [Hg|[Hg|Hg]]; [left; by apply Hmono| |by right; right].
    destruct (fill_names_inv E _ e'' a Hg) as [H|H]; [by right; left|].
    apply nc_case_names_inv in H as [H|(j & p & Hj & H)]; [left; by apply Hmono, HlM|].
    destruct (Hcensus j p Hj) as [Hat Hre].
    destruct a as [L|R|x].
    - left. by apply Hmono, Hat.
    - destruct (Hre R Hstat H) as [HM|(Hall & _ & _)]; [left; by apply Hmono|].
      pose proof (Hall κ _ Hκ) as Hin. apply nc_pat_names in Hin as [Hin|(b & Hb & [Hn|Hn])].
      + right; left. by apply expr_names_fill, He.
      + discriminate.
      + left. apply Hmono, HlM. apply elem_of_loc_names in Hn as [[=]|[= ->]]. rewrite (Hbreg b Hb). apply loc_region_name.
    - by destruct Ho.
  Qed.

  (** At the step's own [M''], [Σ''] and exact reduct. [E] is the context
      containment is read in; [E0] the step's. *)
  Theorem case_grounded tr Θ G Ω ls pats t Ω' M S S0 E0 E κ K bs eκ Lfs m n cj f θ :
    TValid DD FD tr → ClauseComplete tr → tconcl tr = JExp (MkEJ Θ G Ω (ECase (VLoc ls) pats) t Ω') →
    StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S →
    AOfSort DD Θ (ac_A Ω) →
    (∀ y s, tc_G G !! y = Some s → lty_loc s ∈ tc_S G) →
    Grounded G Ω M (fill E (ECase (VLoc ls) pats)) FD →
    pats !! κ = Some (PClause K bs eκ) → length Lfs = n →
    FreshPicks Θ S0 M E0 (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) →
    Grounded
      (MkTyCtx (tc_G G) (tc_S G ∪ list_to_set (zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n))) (tc_C G)) Ω
      (list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M)
      (fill E (vsub θ (rn (case_ren bs Lfs) eκ))) FD.
  Proof.
    intros Hv Hcc Hc Hswf Hsort HΓ Hgr Hκ HLn Hfp.
    destruct (case_picks _ _ _ _ _ _ _ Hfp) as [HndF HfrM].
    eapply case_grounded_gen; [exact Hv|exact Hcc|exact Hc|exact Hswf|exact Hsort|exact HΓ|exact Hgr|exact Hκ| | |].
    - intros l c Hl. by apply case_map_old.
    - intros l [Hl|Hl]%elem_of_union; [by left|right].
      destruct (case_new_loc _ _ _ _ _ _ Hl) as (h & L & HL & _ & ->). simpl. rewrite case_pos_region. split; [|done].
      exact (menv_key_atom _ (MkLoc L (case_pos (loc_pos ls) K m (Datatypes.S h))) (case_start cj f m (Datatypes.S h))
        (case_map_new _ _ _ _ _ _ _ M h L HLn HndF HL)).
    - apply case_reduct_regions.
  Qed.
End grounded.
