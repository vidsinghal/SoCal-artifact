(** * Typing transport under a relocation

    A relocation satisfying the contract of [SoCal.Relocate] carries a
    valid, clause-complete derivation to a valid one at the relocated
    variable environment, complete-location set, subject and result type,
    with every other component and every output kept ([relocate]). The
    tree is the same node for node ([rl_tree] is a tree map): addresses,
    rule names, child order and roles are kept, and clause-completeness is
    preserved ([ClauseComplete_rl]).

    The relocation need not be injective. The negative premises survive
    because they never compare two relocated locations as such:
    - the [letloc] rules' and T-Pattern's result disequality: the bound
      atom is neither moved nor a target, so a relocated result equal to
      the bound location was the bound location ([res_ne_rl], with
      [RelOut]'s result facts);
    - the freshness of a binder: neither moved nor a target, its atom is
      in a relocated context only if in the original
      ([FreshCtx_atom_rl]); a bound region is not moved and no image of a
      moved position ([FreshCtx_region_rl]);
    - the pending-set exclusions and the position comparisons at
      T-DataConstructor and T-App read [N], [U] and [A], whose locations
      are fixed, and [C], which is kept and read only at locations built
      from fixed members of [N] and [U]; positions are compared through
      [g], which is one function.

    Each node is read at its own [Θ]: under a [letregion] binding [R] the
    type preservation is carried to [Θ[R ↦ τ]] ([RelTy_extend], Lean's
    [Reloc.extend]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs Results.Envs Traversal
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms Results.AllocDomain
  Results.Inversion Results.Rename Results.RegionSupport Subst Results.Subst LocAction Results.LocAction CallSplit Results.CallSplit
  Relocate.

Section helpers.
  Context (f : Loc → Loc) (g : Pos → Pos) (MA TA : Atom → Prop) (MR : Region → Prop).
  Context (HR : IsRelocation f g MA TA MR).
  (** The moved sets are decidable (no excluded middle is assumed). *)
  Context (MAdec : ∀ a, Decision (MA a)) (MRdec : ∀ r, Decision (MR r)).

  Lemma fixed_eq l : Fixed MA MR l → f l = l.
  Proof. intros [Ha Hr]. by apply (rel_fix _ _ _ _ _ HR). Qed.

  Lemma lm_tenv_insert Γ x t : lm_tenv f (<[x := t]> Γ) = <[x := lm_lty f t]> (lm_tenv f Γ).
  Proof. unfold lm_tenv. by rewrite fmap_insert. Qed.

  Lemma lm_tenv_lookup Γ x t : Γ !! x = Some t → lm_tenv f Γ !! x = Some (lm_lty f t).
  Proof. intros H. unfold lm_tenv. by rewrite lookup_fmap, H. Qed.

  Lemma lm_locset_elem (X : LocSet) l : l ∈ X → f l ∈ lm_locset f X.
  Proof. intros H. unfold lm_locset. apply elem_of_map. by exists l. Qed.

  Lemma lm_locset_union_singleton (X : LocSet) l : lm_locset f (X ∪ {[l]}) = lm_locset f X ∪ {[f l]}.
  Proof. unfold lm_locset. apply set_eq. intros y. rewrite elem_of_union, !elem_of_map. set_solver. Qed.

  Lemma lm_locset_fixed_elem (X : LocSet) l : l ∈ X → Fixed MA MR l → l ∈ lm_locset f X.
  Proof. intros H Hf. rewrite <-(fixed_eq l Hf) at 1. by apply lm_locset_elem. Qed.

  (** The relocated atom of a location: kept, or a target. *)
  Lemma rl_atom_cases l : (¬ MA (loc_atom l) ∧ loc_atom (f l) = loc_atom l) ∨ (MA (loc_atom l) ∧ TA (loc_atom (f l))).
  Proof.
    destruct (decide (MA (loc_atom l))) as [H|H]; [right; split; [done|by apply (rel_tgt _ _ _ _ _ HR)]|].
    left. split; [done|by apply (rel_atom _ _ _ _ _ HR)].
  Qed.

  (** An atom neither moved nor a target is the relocated atom only of
      locations already on it. *)
  Lemma rl_atom_back a l : ¬ TA a → loc_atom (f l) = a → loc_atom l = a.
  Proof. intros Hta He. destruct (rl_atom_cases l) as [[_ Hk]|[_ Ht]]; [congruence|]. by rewrite He in Ht. Qed.

  (** A region bound by the subject is the relocated region only of
      locations already at it. *)
  Lemma rl_region_back R ρ : RelBound g MR R → pos_region (g ρ) = R → pos_region ρ = R.
  Proof.
    intros [HnR Hg] He. destruct (decide (MR (pos_region ρ))) as [Hm|Hm]; [by destruct (Hg ρ Hm)|].
    by rewrite (rel_fixpos _ _ _ _ _ HR ρ Hm) in He.
  Qed.

  Lemma FreshCtx_atom_rl a G Ω : ¬ MA a → ¬ TA a → FreshCtx (NAtom a) G Ω → FreshCtx (NAtom a) (rl_tyctx f G) Ω.
  Proof.
    intros Hma Hta (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
    - intros (x & t & Hx & Hn)%elem_of_tenv_names. unfold rl_tyctx, lm_tenv in Hx. simpl in Hx.
      rewrite lookup_fmap in Hx. destruct (tc_G G !! x) as [t0|] eqn:E; [|done]. injection Hx as <-.
      destruct Hn as [Hn|Hn]; [discriminate|]. apply atom_loc_names in Hn.
      apply H1, elem_of_tenv_names. exists x, t0. split; [done|right]. apply atom_loc_names.
      symmetry. by apply (rl_atom_back a (lty_loc t0)).
    - intros (l & Hl & Hn)%elem_of_locset_names. unfold rl_tyctx, lm_locset in Hl. simpl in Hl.
      apply elem_of_map in Hl as (l0 & -> & Hl0). apply atom_loc_names in Hn.
      apply H2, elem_of_locset_names. exists l0. split; [done|]. apply atom_loc_names.
      symmetry. by apply (rl_atom_back a l0).
  Qed.

  Lemma FreshCtx_region_rl R G Ω : RelBound g MR R → FreshCtx (NRegion R) G Ω → FreshCtx (NRegion R) (rl_tyctx f G) Ω.
  Proof.
    intros HB (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
    - intros (x & t & Hx & Hn)%elem_of_tenv_names. unfold rl_tyctx, lm_tenv in Hx. simpl in Hx.
      rewrite lookup_fmap in Hx. destruct (tc_G G !! x) as [t0|] eqn:E; [|done]. injection Hx as <-.
      destruct Hn as [Hn|Hn]; [discriminate|]. apply region_loc_names in Hn.
      apply H1, elem_of_tenv_names. exists x, t0. split; [done|right]. apply region_loc_names.
      symmetry. apply (rl_region_back R (loc_pos (lty_loc t0)) HB). simpl in Hn.
      by rewrite <-(rel_pos _ _ _ _ _ HR).
    - intros (l & Hl & Hn)%elem_of_locset_names. unfold rl_tyctx, lm_locset in Hl. simpl in Hl.
      apply elem_of_map in Hl as (l0 & -> & Hl0). apply region_loc_names in Hn.
      apply H2, elem_of_locset_names. exists l0. split; [done|]. apply region_loc_names.
      symmetry. apply (rl_region_back R (loc_pos l0) HB). by rewrite <-(rel_pos _ _ _ _ _ HR).
  Qed.

  (** The result disequality at a binder: the bound atom is neither moved
      nor a target, and the result on it stands at an unmoved region. *)
  Lemma res_ne_rl t l : ¬ MA (loc_atom l) → ¬ TA (loc_atom l) →
    (loc_atom (lty_loc t) = loc_atom l → ¬ MR (pos_region (loc_pos (lty_loc t)))) →
    lty_loc t ≠ l → lty_loc (lm_lty f t) ≠ l.
  Proof.
    intros Hma Hta Hres Hne. unfold lm_lty. simpl. intros He. apply Hne.
    assert (Ha : loc_atom (lty_loc t) = loc_atom l) by (apply (rl_atom_back _ _ Hta); by rewrite He).
    rewrite <-He. symmetry. apply fixed_eq. split; [by rewrite Ha|by apply Hres].
  Qed.

  Lemma TyAt_rl DD Θ l τ : RelTy DD g Θ → TyAt DD Θ (loc_pos l) τ → TyAt DD Θ (loc_pos (f l)) τ.
  Proof.
    intros Hty (τR & HR0 & Hτ). rewrite (rel_pos _ _ _ _ _ HR). destruct (Hty _ _ _ HR0 Hτ) as (τR' & H1 & H2).
    by exists τR'.
  Qed.

  (** Type preservation under a [letregion] binding a region outside
      [dom Θ] that is not moved (Lean's [Reloc.extend]). *)
  Lemma RelTy_extend DD Θ R τ : RelTy DD g Θ → ¬ MR R → Θ !! R = None → RelTy DD g (<[R := τ]> Θ).
  Proof.
    intros Hty HnR HΘ ρ τR τ' Hρ Hτ. destruct (decide (pos_region ρ = R)) as [He|Hne].
    - assert (Hg : g ρ = ρ) by (apply (rel_fixpos _ _ _ _ _ HR); by rewrite He). rewrite Hg. by exists τR.
    - rewrite lookup_insert_ne in Hρ by congruence. destruct (Hty _ _ _ Hρ Hτ) as (τR' & H1 & H2). exists τR'.
      split; [|done]. rewrite lookup_insert_ne; [done|]. intros He. rewrite <-He in H1. congruence.
  Qed.

  Lemma AUnmoved_proper A1 A2 : AEnvEq A1 A2 → AUnmoved MA MR A1 → AUnmoved MA MR A2.
  Proof.
    intros Heq H R st Hst. specialize (Heq R). rewrite Hst in Heq.
    destruct (A1 !! R) as [st1|] eqn:E1; [|done]. destruct (H R st1 E1) as [HnR Hf]. split; [done|].
    intros h π a -> Hh. destruct st1 as [|h1]; [done|]. simpl in Heq. apply (Hf h1 π a eq_refl). by rewrite Heq.
  Qed.

  Lemma AUnmoved_insert A R st :
    AUnmoved MA MR A → ¬ MR R → (∀ h π a, st = Started h → h π = Some a → ¬ MA a) → AUnmoved MA MR (<[R := st]> A).
  Proof.
    intros H HnR Hst R0 st0 Hs. apply lookup_insert_Some in Hs as [[<- <-]|[_ Hs]]; [by split|by apply H].
  Qed.

  Lemma AUnmoved_delete A R : AUnmoved MA MR A → AUnmoved MA MR (delete R A).
  Proof. intros H R0 st Hs. apply lookup_delete_Some in Hs as [_ Hs]. by apply H. Qed.
End helpers.

(** ** The premises and the contract under the rules' updates *)

Section transport_lemmas.
  Context (f : Loc → Loc) (g : Pos → Pos) (MA TA : Atom → Prop) (MR : Region → Prop).
  Context (HR : IsRelocation f g MA TA MR).
  Context (DD : Decls) (LetA PatA : Atom → Prop).

  Lemma rl_tree_node lab ks : rl_tree f (RNode lab ks) = RNode (rl_lab f lab) (rl_tree f <$> ks).
  Proof. done. Qed.

  Lemma tconcl_rl t : tconcl (rl_tree f t) = rl_judg f (tconcl t).
  Proof. by destruct t. Qed.

  Lemma ExpPrem_rl Θ PG PA PN PU e t PO PG' c :
    ExpPrem Θ PG PA PN PU e t PO c → (∀ G, PG G → PG' (rl_tyctx f G)) →
    ExpPrem Θ PG' PA PN PU (lm_expr f e) (lm_lty f t) PO (rl_judg f c).
  Proof.
    intros (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%ExpPrem_inv H. by apply ExpPrem_intro; [apply H|..].
  Qed.

  Lemma PatPrem_rl Θ s PG PA PN PU p t PO PG' c :
    PatPrem Θ s PG PA PN PU p t PO c → (∀ G, PG G → PG' (rl_tyctx f G)) →
    PatPrem Θ (lm_lty f s) PG' PA PN PU (lm_pat f p) (lm_lty f t) PO (rl_judg f c).
  Proof.
    intros (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%PatPrem_inv H. by apply PatPrem_intro; [apply H|..].
  Qed.

  Lemma lm_lty_fixed t : f (lty_loc t) = lty_loc t → lm_lty f t = t.
  Proof. destruct t as [τ l]. unfold lm_lty. simpl. by intros ->. Qed.

  Lemma RelIn_A G A1 A2 N U : AEnvEq A1 A2 →
    RelIn MA MR LetA PatA G (MkAlCtx A1 N U) → RelIn MA MR LetA PatA G (MkAlCtx A2 N U).
  Proof.
    intros Heq [HN HU HA HSL]. split; try done. simpl in *. by apply (AUnmoved_proper MA MR A1).
  Qed.

  Lemma RelIn_eq G Ω A0 N0 U0 : AEnvEq (ac_A Ω) A0 → ac_N Ω = N0 → ac_U Ω = U0 →
    RelIn MA MR LetA PatA G Ω → RelIn MA MR LetA PatA G (MkAlCtx A0 N0 U0).
  Proof. destruct Ω as [A N U]. simpl. intros HA <- <-. by apply RelIn_A. Qed.

  Lemma RelOut_eq S Ω1 Ω2 t : AlCtxEq Ω1 Ω2 → RelOut MA MR LetA PatA S Ω2 t → RelOut MA MR LetA PatA S Ω1 t.
  Proof.
    destruct Ω1 as [A1 N1 U1], Ω2 as [A2 N2 U2]. intros (HA & HN & HU) [H1 H2 H3 H4 H5]. simpl in *. subst.
    split; try done. simpl. apply (AUnmoved_proper MA MR A2); [by symmetry|done].
  Qed.

  Lemma AUnmoved_start Θ A R L A' :
    AUnmoved MA MR A → ¬ MR R → ¬ MA L → opt_rel AEnvEq (a_start DD Θ A R L) (Some A') → AUnmoved MA MR A'.
  Proof.
    intros H HR' HL Hs. destruct (a_start DD Θ A R L) as [A0|] eqn:E; [|done]. simpl in Hs.
    apply (AUnmoved_proper MA MR A0); [done|]. apply a_start_Some in E as (τR & _ & ->).
    apply AUnmoved_insert; [done|done|]. intros h π a [= <-] Hh. apply fam_const_Some in Hh as [-> _]. done.
  Qed.

  Lemma AUnmoved_desc Θ A R π L A' :
    AUnmoved MA MR A → ¬ MA L → opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A') → AUnmoved MA MR A'.
  Proof.
    intros H HL Hs. destruct (a_desc DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl in Hs.
    apply (AUnmoved_proper MA MR A0); [done|]. apply a_desc_Some in E as (τR & h0 & _ & _ & Hh0 & ->).
    destruct (H R _ Hh0) as [HnR Hv]. apply AUnmoved_insert; [done|done|]. intros h π' a [= <-] Hh.
    unfold fam_desc in Hh. destruct (decide _); [by injection Hh as <-|]. by apply (Hv h0 π' a eq_refl).
  Qed.

  Lemma AUnmoved_point Θ A R π L A' :
    AUnmoved MA MR A → ¬ MA L → opt_rel AEnvEq (a_point DD Θ A R π L) (Some A') → AUnmoved MA MR A'.
  Proof.
    intros H HL Hs. destruct (a_point DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl in Hs.
    apply (AUnmoved_proper MA MR A0); [done|]. apply a_point_Some in E as (τR & h0 & _ & _ & Hh0 & ->).
    destruct (H R _ Hh0) as [HnR Hv]. apply AUnmoved_insert; [done|done|]. intros h π' a [= <-] Hh.
    unfold fam_point in Hh. destruct (decide _); [by injection Hh as <-|]. by apply (Hv h0 π' a eq_refl).
  Qed.

  Lemma AUnmoved_insert_opt A R A' :
    AUnmoved MA MR A → ¬ MR R → opt_rel AEnvEq (a_insert A R) (Some A') → AUnmoved MA MR A'.
  Proof.
    intros H HR' Hs. destruct (a_insert A R) as [A0|] eqn:E; [|done]. simpl in Hs.
    apply (AUnmoved_proper MA MR A0); [done|]. apply a_insert_Some in E as [_ ->].
    by apply AUnmoved_insert.
  Qed.

  (** An observation reads a key of [A], so its region is not moved. *)
  Lemma obs_unmoved Θ A ρ o : AUnmoved MA MR A → ObsAt DD Θ A ρ o → ¬ MR (pos_region ρ).
  Proof. intros H (τR & _ & _ & [[HA _]|(h & L & HA & _ & _)]); by destruct (H _ _ HA). Qed.

  (** An observed location is fixed. *)
  Lemma obs_fixed Θ A ρ l : AUnmoved MA MR A → ObsAt DD Θ A ρ (OLoc l) → Fixed MA MR l.
  Proof.
    intros H (τR & _ & _ & [[_ [=]]|(h & L & HA & Hh & [= ->])]). destruct (H _ _ HA) as [HnR Hv].
    split; [by apply (Hv h (pos_path ρ) L eq_refl)|done].
  Qed.

  Lemma lm_bind_vars Γ bs : lm_tenv f (bind_vars Γ bs) = bind_vars (lm_tenv f Γ) ((λ b : Var * LTy, (b.1, lm_lty f b.2)) <$> bs).
  Proof.
    revert Γ. induction bs as [|[x t] bs IH]; intros Γ; [done|]. simpl.
    change (lm_tenv f (bind_vars (<[x := t]> Γ) bs) = bind_vars (<[x := lm_lty f t]> (lm_tenv f Γ))
      ((λ b : Var * LTy, (b.1, lm_lty f b.2)) <$> bs)).
    by rewrite IH, lm_tenv_insert.
  Qed.

  Lemma lm_bind_locs Σ bs : lm_locset f (bind_locs Σ bs) = bind_locs (lm_locset f Σ) ((λ b : Var * LTy, (b.1, lm_lty f b.2)) <$> bs).
  Proof.
    unfold bind_locs, lm_locset. apply set_eq. intros x. rewrite elem_of_union, !elem_of_map. split.
    - intros (y & -> & [Hy|Hy]%elem_of_union).
      + left. by exists y.
      + right. apply elem_of_list_to_set, elem_of_list_fmap in Hy as (b & -> & Hb).
        apply elem_of_list_to_set, elem_of_list_fmap. exists (b.1, lm_lty f b.2). split; [done|].
        apply elem_of_list_fmap. by exists b.
    - intros [(y & -> & Hy)|Hx].
      + exists y. split; [done|]. apply elem_of_union. by left.
      + apply elem_of_list_to_set, elem_of_list_fmap in Hx as (b' & -> & (b & -> & Hb)%elem_of_list_fmap).
        exists (lty_loc b.2). split; [done|]. apply elem_of_union. right.
        apply elem_of_list_to_set, elem_of_list_fmap. by exists b.
  Qed.
End transport_lemmas.

(** ** The transport *)

Section transport.
  Context (f : Loc → Loc) (g : Pos → Pos) (MA TA : Atom → Prop) (MR : Region → Prop).
  Context (HR : IsRelocation f g MA TA MR).
  Context (MAdec : ∀ a, Decision (MA a)) (MRdec : ∀ r, Decision (MR r)).
  Context (DD : Decls) (FD : list FunDecl) (LetA PatA : Atom → Prop).
  (** The two binder atom sets are disjoint, and neither moved nor targets. *)
  Context (hLP : ∀ a, LetA a → ¬ PatA a).
  Context (hfr : ∀ a, LetA a ∨ PatA a → ¬ MA a ∧ ¬ TA a).

  Notation Fx := (Fixed MA MR).
  Notation RI := (RelIn MA MR LetA PatA).
  Notation RO := (RelOut MA MR LetA PatA).
  Notation JI := (JRelInv DD g MA MR LetA PatA).
  Notation JO := (JRelOut MA MR LetA PatA).

  Ltac rlab := unfold rl_lab, rl_judg, rl_ej, rl_pj, rl_tyctx; cbn [lrule lconcl rl_rule rl_judg rl_ej rl_pj rl_tyctx ej_theta ej_ty ej_in ej_e ej_t
    ej_out pj_theta pj_scrut pj_ty pj_in pj_pat pj_t pj_out tc_G tc_S tc_C ac_A ac_N ac_U lm_expr lm_pat lm_val lm_le].

  Notation SO := (RelSubj g MR LetA PatA).
  Notation SOP := (RelSubjPat g MR LetA PatA).

  Lemma fixed_id l : Fx l → f l = l.
  Proof. by apply (fixed_eq f g MA TA MR HR). Qed.

  Lemma SO_val v : SO (EVal v).
  Proof. split_and!; intros ? []%elem_of_nil. Qed.

  (** A premise at the node's typing context and inputs inherits the
      invariant. *)
  Lemma prem_inv Θ G Ω e t PO c :
    RelTy DD g Θ → RI G Ω → SO e → ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) e t PO c → JI c.
  Proof.
    intros Hty HI HS (G0 & A0 & N0 & U0 & O0 & -> & <- & HA0 & <- & <- & _)%ExpPrem_inv. simpl.
    split_and!; [done| |done]. by apply (RelIn_eq MA MR LetA PatA G Ω A0 (ac_N Ω) (ac_U Ω)).
  Qed.

  Lemma prem_inv_pat Θ s G Ω p t PO c :
    RelTy DD g Θ → RI G Ω → SOP p → PatPrem Θ s (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) p t PO c → JI c.
  Proof.
    intros Hty HI HS (G0 & A0 & N0 & U0 & O0 & -> & <- & HA0 & <- & <- & _)%PatPrem_inv. simpl.
    split_and!; [done| |done]. by apply (RelIn_eq MA MR LetA PatA G Ω A0 (ac_N Ω) (ac_U Ω)).
  Qed.

  (** A premise ending at the node's outputs passes its result facts on. *)
  Lemma prem_out Θ G PA PN PU e t Ω' c : ExpPrem Θ (eq G) PA PN PU e t (AlCtxEq Ω') c → JO c → RO (tc_S G) Ω' t.
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & <- & _ & _ & _ & HO)%ExpPrem_inv HJ. simpl in HJ.
    by apply (RelOut_eq MA MR LetA PatA _ _ O0).
  Qed.

  Lemma prem_out_pat Θ s G PA PN PU p t Ω' c : PatPrem Θ s (eq G) PA PN PU p t (AlCtxEq Ω') c → JO c → RO (tc_S G) Ω' t.
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & <- & _ & _ & _ & HO)%PatPrem_inv HJ. simpl in HJ.
    by apply (RelOut_eq MA MR LetA PatA _ _ O0).
  Qed.

  (** *** T-App: the result location is in [N], so fixed; the actual
      locations are relocated, their positions through [g]. *)
  Lemma Rule_App_rl ts xs ef Θ Γ Σ C A N U fn locs args t A' N' U' :
    RI (MkTyCtx Γ Σ C) (MkAlCtx A N U) →
    Rule_App DD FD ts xs ef (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp fn locs args) t (MkAlCtx A' N' U')) →
    Rule_App DD FD ts xs ef (MkEJ Θ (rl_tyctx f (MkTyCtx Γ Σ C)) (MkAlCtx A N U)
      (EApp fn (f <$> locs) (lm_val f <$> args)) (lm_lty f t) (MkAlCtx A' N' U')) ∧
    RO Σ (MkAlCtx A' N' U') t.
  Proof.
    intros HI Hr. simpl in Hr.
    destruct Hr as (Hlk & Hsf & Hla & Hll & Hcons & Hty & Hout & HTy & HN & HFL & Hobs & Hfam & HA' & HN' & HU').
    destruct (ri_N _ _ _ _ _ _ HI _ HN) as [Hfx HnP].
    rewrite (lm_lty_fixed f t (fixed_id _ Hfx)). split.
    - simpl. split_and!; try done.
      + by rewrite length_fmap.
      + by rewrite !length_fmap.
      + intros i k qi qk li lk Hqi Hqk Hli Hlk' Heq. rewrite list_lookup_fmap in Hli, Hlk'.
        apply fmap_Some in Hli as (li0 & Hli & ->). apply fmap_Some in Hlk' as (lk0 & Hlk' & ->).
        rewrite !(rel_pos _ _ _ _ _ HR). f_equal. by apply (Hcons i k qi qk).
      + rewrite length_fmap, list_lookup_fmap, Hout. simpl. by rewrite (fixed_id _ Hfx).
    - subst U'. split; simpl.
      + intros x Hx. apply HN' in Hx as [Hx _]. by apply (ri_N _ _ _ _ _ _ HI).
      + intros x [Hx| ->%elem_of_singleton]%elem_of_union; [by apply (ri_U _ _ _ _ _ _ HI)|done].
      + apply (AUnmoved_proper MA MR A); [by symmetry|apply (ri_A _ _ _ _ _ _ HI)].
      + intros _. apply Hfx.
      + by intros Hp.
  Qed.

  (** *** T-DataConstructor: the destination is in [N] and every premise
      location in [U], so all are fixed. *)
  Lemma Rule_Data_rl τs Ls Ls' Θ Γ Σ C A N U K l args t A' N' U' :
    RI (MkTyCtx Γ Σ C) (MkAlCtx A N U) →
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')) →
    f l = l ∧ lm_lty f t = t ∧
    (∀ jj, 1 ≤ jj → jj ≤ num_factored τs (lty_ty t) →
       f (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) = MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) ∧
    (∀ tt a, Ls' !! tt = Some a → f (MkLoc a (loc_pos l)) = MkLoc a (loc_pos l)) ∧
    Rule_Data DD τs Ls Ls' (MkEJ Θ (rl_tyctx f (MkTyCtx Γ Σ C)) (MkAlCtx A N U) (EData K l (lm_val f <$> args)) t
      (MkAlCtx A' N' U')) ∧
    RO Σ (MkAlCtx A' N' U') t.
  Proof.
    intros HI Hr. simpl in Hr.
    destruct Hr as (Hlt & Hct & HTy & Hlen & HLs & HLs' & Hch & Htg & Haf & HN & HFL & HLN & Hπ & Hp1 & Hp0 & HU1 & HU2 &
      Hdesc & HN' & HU').
    destruct (ri_N _ _ _ _ _ _ HI _ HN) as [Hfx HnP].
    split_and!.
    - by apply fixed_id.
    - apply lm_lty_fixed. rewrite Hlt. by apply fixed_id.
    - intros jj H1 H2. apply fixed_id, (ri_U _ _ _ _ _ _ HI). by apply HU1.
    - intros tt a Ha. apply fixed_id, (ri_U _ _ _ _ _ _ HI). by apply (HU2 tt).
    - simpl. rewrite length_fmap. split_and!; assumption.
    - split; simpl.
      + intros x Hx. apply HN' in Hx as [Hx _]. by apply (ri_N _ _ _ _ _ _ HI).
      + intros x [[Hx _]| ->]%HU'; [by apply (ri_U _ _ _ _ _ _ HI)|done].
      + apply (AUnmoved_desc MA MR DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l) A'); [apply (ri_A _ _ _ _ _ _ HI)|apply Hfx|done].
      + intros _. rewrite Hlt. apply Hfx.
      + rewrite Hlt. by intros Hp.
  Qed.

  (** *** Clause binders *)

  Lemma fresh_locset_atom a G Ω l : FreshCtx (NAtom a) G Ω → l ∈ tc_S G → loc_atom l ≠ a.
  Proof.
    intros (_ & H2 & _) Hl Ha. apply H2, elem_of_locset_names. exists l. split; [done|]. by apply atom_loc_names.
  Qed.

  Lemma bind_locs_cases Σ bs l : l ∈ bind_locs Σ bs → l ∈ Σ ∨ ∃ i b, bs !! i = Some b ∧ l = lty_loc b.2.
  Proof.
    unfold bind_locs. intros [Hl|Hl]%elem_of_union; [by left|right].
    apply elem_of_list_to_set, elem_of_list_fmap in Hl as (b & -> & Hb). apply elem_of_list_lookup_1 in Hb as (i & Hb).
    by exists i, b.
  Qed.

  (** Two binders on one atom are one binder. *)
  Lemma binder_atom_eq (bs : list (Var * LTy)) i j bi bj :
    NoDup ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs) → bs !! i = Some bi → bs !! j = Some bj →
    loc_atom (lty_loc bi.2) = loc_atom (lty_loc bj.2) → bi = bj.
  Proof.
    intros Hnd Hi Hj Ha. assert (i = j) as <-; [|congruence].
    apply (NoDup_lookup _ i j (loc_atom (lty_loc bi.2)) Hnd); rewrite list_lookup_fmap; [by rewrite Hi|by rewrite Hj, Ha].
  Qed.

  Lemma rl_binder (bs : list (Var * LTy)) i b' :
    ((λ b : Var * LTy, (b.1, lm_lty f b.2)) <$> bs) !! i = Some b' → ∃ b, bs !! i = Some b ∧ b' = (b.1, lm_lty f b.2).
  Proof. rewrite list_lookup_fmap. intros (b & Hb & ->)%fmap_Some. by exists b. Qed.

  (** The clause's invariant: binders on clause-bound atoms, fresh for the
      context, pairwise on distinct atoms. *)
  Lemma RI_bind Γ Σ C Ω (bs : list (Var * LTy)) :
    RI (MkTyCtx Γ Σ C) Ω →
    (∀ i b, bs !! i = Some b → PatA (loc_atom (lty_loc b.2))) →
    (∀ i b, bs !! i = Some b → FreshCtx (NAtom (loc_atom (lty_loc b.2))) (MkTyCtx Γ Σ C) Ω) →
    NoDup ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs) →
    RI (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C) Ω.
  Proof.
    intros [HN HU HA HSL] HbP Hfr Hnd. split; simpl in *; try done.
    intros l [Hl|(i & b & Hb & ->)]%bind_locs_cases; [by apply HSL|]. intros HL. by destruct (hLP _ HL (HbP i b Hb)).
  Qed.

  Lemma pat_con_rl pats : pat_con <$> List.map (lm_pat f) pats = pat_con <$> pats.
  Proof. induction pats as [|[] pats IH]; [done|]. simpl. by f_equal. Qed.

  Lemma SO_pats v pats i p : SO (ECase v pats) → pats !! i = Some p → SOP p.
  Proof.
    intros (Hl & Hp & Hr) Hi.
    assert (Hin : ∀ {X} (h : Pat → list X) x, x ∈ h p → x ∈ mjoin (List.map h pats)).
    { intros X h x Hx. apply elem_of_list_join. exists (h p). split; [done|]. apply elem_of_list_In, in_map_iff.
      exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2. }
    split_and!; intros ? ?; [apply Hl|apply Hp|apply Hr]; simpl; by apply Hin.
  Qed.

  (** *** The [letloc] rules: the bound location is fixed, and so are the
      locations its expression names. *)

  Lemma prem_inv_gen Θ G PA PN PU e t PO c :
    RelTy DD g Θ → SO e → (∀ A0 N0 U0, PA A0 → PN N0 → PU U0 → RI G (MkAlCtx A0 N0 U0)) →
    ExpPrem Θ (eq G) PA PN PU e t PO c → JI c.
  Proof.
    intros Hty HS HI (G0 & A0 & N0 & U0 & O0 & -> & <- & HA0 & HN0 & HU0 & _)%ExpPrem_inv. simpl.
    split_and!; [done|by apply HI|done].
  Qed.

  Lemma RI_letloc Γ Σ C A N U l le A0 N0 :
    RI (MkTyCtx Γ Σ C) (MkAlCtx A N U) → LetA (loc_atom l) → Fx l →
    AUnmoved MA MR A0 → (∀ x, x ∈ N0 → x ∈ N ∨ (loc_atom x = loc_atom l ∧ ¬ MR (pos_region (loc_pos x)))) →
    RI (MkTyCtx Γ Σ (<[l := le]> C)) (MkAlCtx A0 N0 U).
  Proof.
    intros [HN HU HA HSL] HlL Hfl HA0 HN0. split; simpl in *; try done.
    - intros x Hx. destruct (HN0 x Hx) as [Hx'|[Ha Hr]]; [by apply HN|].
      split; [split; [rewrite Ha; apply Hfl|done]|rewrite Ha; by apply hLP].
  Qed.

  Lemma SO_letloc l le e : SO (ELetLoc l le e) → LetA (loc_atom l) ∧ SO e.
  Proof.
    intros (HSl & HSp & HSr). split; [apply HSl; simpl; set_solver|].
    split_and!; intros ? ?; [apply HSl|apply HSp|apply HSr]; simpl; set_solver.
  Qed.

  Theorem relocate t :
    TValid DD FD t → ClauseComplete t → JI (tconcl t) → JO (tconcl t) ∧ TValid DD FD (rl_tree f t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc HI.
    assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → JI (tconcl k) → JO (tconcl k) ∧ TValid DD FD (rl_tree f k)).
    { intros i k Hk Hvk HIk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|done|
        by eapply ClauseComplete_child|done]. }
    rewrite rl_tree_node. unfold tconcl in HI |- *.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. destruct HI as (Hty & HI & _).
      apply adequacy_Var in Hv as [Hr ->]. simpl in Hr.
      destruct e as [[x|l]| | | | | |]; try done. destruct Hr as (Hx & HS & HT & (HA' & HN' & HU')). cbn in HA', HN', HU'. subst N' U'.
      split.
      + split; [apply (ri_N _ _ _ _ _ _ HI)|apply (ri_U _ _ _ _ _ _ HI)| |intros Ha; by apply (ri_SgLet _ _ _ _ _ _ HI)|done].
        apply (AUnmoved_proper MA MR A); [by symmetry|apply (ri_A _ _ _ _ _ _ HI)].
      + rlab. apply adequacy_Var. split; [|done]. simpl. split_and!.
        * by apply lm_tenv_lookup.
        * by apply lm_locset_elem.
        * by apply (TyAt_rl f g MA TA MR HR).
        * done.
    - (* T-Concrete-Loc *)
      destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. destruct HI as (Hty & HI & _).
      apply adequacy_ConcLoc in Hv as [Hr ->]. simpl in Hr.
      destruct e as [[x|l]| | | | | |]; try done. destruct Hr as (Hl & HS & HT & (HA' & HN' & HU')). cbn in HA', HN', HU'. subst N' U'.
      split.
      + split; [apply (ri_N _ _ _ _ _ _ HI)|apply (ri_U _ _ _ _ _ _ HI)| |intros Ha; rewrite Hl in Ha |- *;
          by apply (ri_SgLet _ _ _ _ _ _ HI)|intros _; by rewrite Hl].
        apply (AUnmoved_proper MA MR A); [by symmetry|apply (ri_A _ _ _ _ _ _ HI)].
      + rlab. apply adequacy_ConcLoc. split; [|done]. simpl. split_and!.
        * by rewrite <-Hl.
        * by apply lm_locset_elem.
        * by apply (TyAt_rl f g MA TA MR HR).
        * done.
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      destruct HI as (Hty & HI & HS). apply adequacy_App in Hv as (Hr & Hlen & Hks).
      destruct (Rule_App_rl ts xs ef Θ Γ Σ C A N U fn locs args t A' N' U' HI Hr) as (Hr' & HO).
      split; [exact HO|].
      rlab. apply adequacy_App. split_and!; [exact Hr'|by rewrite !length_fmap|].
      intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite list_lookup_fmap in Hk. apply fmap_Some in Hvi as (v0 & Hvi & ->).
      apply fmap_Some in Hk as (k0 & Hk & ->). destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & a & l' & Ha & Hl' & Hp).
      split.
      + apply (IHk i k0 Hk Hv0). exact (prem_inv _ _ _ _ _ _ _ Hty HI (SO_val v0) Hp).
      + exists a, (f l'). split_and!; [done|by rewrite list_lookup_fmap, Hl'|]. rewrite tconcl_rl.
        apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ Hp). by intros ? <-.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->).
      destruct HI as (Hty & HI & HS). apply adequacy_Data in Hv as (Hr & Hlen & Hks).
      destruct (Rule_Data_rl τs Ls Ls' Θ Γ Σ C A N U K l args t A' N' U' HI Hr) as (Hfl & Hft & Hf1 & Hf2 & Hr' & HO).
      split; [exact HO|].
      rlab.
      rewrite Hfl, Hft. apply adequacy_Data. split_and!; [exact Hr'|by rewrite !length_fmap|].
      intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite list_lookup_fmap in Hk. apply fmap_Some in Hvi as (v0 & Hvi & ->).
      apply fmap_Some in Hk as (k0 & Hk & ->). destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & H1 & H2).
      split_and!.
      + apply (IHk i k0 Hk Hv0). destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
        * destruct (H1 Hi) as (τj & _ & Hp). exact (prem_inv _ _ _ _ _ _ _ Hty HI (SO_val v0) Hp).
        * destruct (H2 ltac:(lia)) as (a & _ & Hp). exact (prem_inv _ _ _ _ _ _ _ Hty HI (SO_val v0) Hp).
      + intros Hi. destruct (H1 Hi) as (τj & Hτj & Hp). exists τj. split; [done|]. rewrite tconcl_rl.
        pose proof (ExpPrem_rl f _ _ _ _ _ _ _ _ (eq (rl_tyctx f (MkTyCtx Γ Σ C))) _ Hp ltac:(by intros ? <-)) as Hp'.
        unfold lm_lty in Hp'. simpl in Hp'. rewrite (Hf1 (S i)) in Hp' by lia. exact Hp'.
      + intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. rewrite tconcl_rl.
        pose proof (ExpPrem_rl f _ _ _ _ _ _ _ _ (eq (rl_tyctx f (MkTyCtx Γ Σ C))) _ Hp ltac:(by intros ? <-)) as Hp'.
        unfold lm_lty in Hp'. simpl in Hp'. rewrite (Hf2 _ _ Ha) in Hp'. exact Hp'.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      destruct HI as (Hty & HI & (HSl & HSp & HSr)).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      assert (HS1 : SO e1) by (split_and!; intros ? ?; [apply HSl|apply HSp|apply HSr]; simpl; set_solver).
      assert (HS2 : SO e2) by (split_and!; intros ? ?; [apply HSl|apply HSp|apply HSr]; simpl; set_solver).
      destruct (IHk 0 k0 eq_refl Hv0 (prem_inv _ _ _ _ _ _ _ Hty HI HS1 H0)) as [HO0 Hv0'].
      pose proof (prem_out _ _ _ _ _ _ _ _ _ H0 HO0) as HRO0. simpl in HRO0.
      assert (HI1 : RI (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) mid).
      { destruct HRO0 as [HN0 HU0 HA0 HL0 HP0]. destruct HI as [HN HU HA HSL]. split; simpl in *; try done.
        intros l [Hl| ->%elem_of_singleton]%elem_of_union; [by apply HSL|done]. }
      destruct (IHk 1 k1 eq_refl Hv1 (prem_inv _ _ _ _ _ _ _ Hty HI1 HS2 H1)) as [HO1 Hv1'].
      pose proof (prem_out _ _ _ _ _ _ _ _ _ H1 HO1) as HRO1. simpl in HRO1.
      split.
      + destruct HRO0 as [_ _ _ _ HP0]. destruct HRO1 as [HN1 HU1 HA1 HL1 HP1]. split; try done.
        intros Hp. destruct (proj1 (elem_of_union _ _ _) (HP1 Hp)) as [Hl|Hl%elem_of_singleton]; [done|].
        rewrite Hl in Hp |- *. by apply HP0.
      + rlab. apply adequacy_Let. exists (rl_tree f k0), (rl_tree f k1). split_and!; [done|done|done| |].
        * rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ H0). by intros ? <-.
        * rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ H1). intros ? <-. unfold rl_tyctx. simpl.
          by rewrite lm_tenv_insert, (lm_locset_union_singleton f g MA TA MR HR).
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      destruct HI as (Hty & HI & (HSl & HSp & HSr)).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp).
      assert (HS : SO e) by (split_and!; intros ? ?; [apply HSl|apply HSp|apply HSr]; simpl; set_solver).
      assert (HbP : ∀ i b, bs !! i = Some b → PatA (loc_atom (lty_loc b.2))).
      { intros i b Hb. apply HSp. simpl. apply elem_of_app. left. apply elem_of_list_fmap. exists b.
        split; [done|]. by eapply elem_of_list_lookup_2. }
      pose proof Hr as (Hct & Hfr & Hnd & Hndv & Hne & Hpos).
      pose proof (RI_bind Γ Σ C Ω bs HI HbP Hfr Hnd) as HIb.
      destruct (IHk 0 k eq_refl Hvk (prem_inv _ _ _ _ _ _ _ Hty HIb HS Hp)) as [HOk Hvk'].
      pose proof (prem_out _ _ _ _ _ _ _ _ _ Hp HOk) as HRO. simpl in HRO.
      split.
      + destruct HRO as [HN1 HU1 HA1 HL1 HP1]. split; try done.
        intros HpA. destruct (bind_locs_cases _ _ _ (HP1 HpA)) as [Hl|(i & b & Hb & Hl)]; [done|].
        by destruct (Hne i b Hb).
      + rlab. apply adequacy_Pattern. split.
        * set (bs' := (λ b : Var * LTy, (b.1, lm_lty f b.2)) <$> bs).
          assert (Hτ : (λ b : Var * LTy, lty_ty b.2) <$> bs' = (λ b : Var * LTy, lty_ty b.2) <$> bs).
          { subst bs'. rewrite <-list_fmap_compose. by apply list_fmap_ext. }
          assert (Hat : (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs' = (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs).
          { subst bs'. rewrite <-list_fmap_compose. apply list_fmap_ext. intros i b Hb. simpl.
            apply (rel_atom _ _ _ _ _ HR). apply (hfr _ (or_intror (HbP i b Hb))). }
          assert (Hvs : fst <$> bs' = fst <$> bs) by (subst bs'; rewrite <-list_fmap_compose; by apply list_fmap_ext).
          unfold Rule_Pattern. cbn [lty_ty lm_lty]. rewrite Hτ, Hat, Hvs. split_and!; [done| |done|done| |].
          -- intros i b' (b & Hb & ->)%rl_binder. cbn [snd lm_lty lty_loc].
             destruct (hfr _ (or_intror (HbP i b Hb))) as [Hma Hta].
             rewrite (rel_atom _ _ _ _ _ HR) by done.
             by apply (FreshCtx_atom_rl f g MA TA MR HR MAdec _ (MkTyCtx Γ Σ C)); [..|apply (Hfr i b)].
          -- intros i b' (b & Hb & ->)%rl_binder. cbn [snd lm_lty lty_loc]. intros He.
             destruct (hfr _ (or_intror (HbP i b Hb))) as [Hma Hta].
             assert (Hab : loc_atom (f (lty_loc b.2)) = loc_atom (lty_loc b.2)) by by apply (rel_atom _ _ _ _ _ HR).
             assert (Hat' : loc_atom (lty_loc t) = loc_atom (lty_loc b.2)).
             { apply (rl_atom_back f g MA TA MR HR MAdec); [done|by rewrite He]. }
             destruct HRO as [_ _ _ _ HP1].
             destruct (bind_locs_cases _ _ _ (HP1 ltac:(rewrite Hat'; apply (HbP i b Hb)))) as [Hl|(j & b2 & Hb2 & Hl)].
             ++ by apply (fresh_locset_atom _ (MkTyCtx Γ Σ C) Ω (lty_loc t) (Hfr i b Hb) Hl).
             ++ assert (b2 = b) as -> by (apply (binder_atom_eq bs j i b2 b Hnd Hb2 Hb); by rewrite <-Hl).
                by apply (Hne i b Hb).
          -- intros i b' (b & Hb & ->)%rl_binder. cbn [snd lm_lty lty_loc].
             rewrite !(rel_pos _ _ _ _ _ HR), (Hpos i b Hb). destruct (decide _); [apply (rel_ext _ _ _ _ _ HR)|done].
        * exists (rl_tree f k). split_and!; [done|done|]. rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ Hp).
          intros ? <-. unfold rl_tyctx. simpl. by rewrite (lm_bind_vars f), (lm_bind_locs f).
    - (* T-Case *)
      destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      destruct HI as (Hty & HI & HS).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks).
      apply ClauseComplete_node in Hcc as [Hn _]. specialize (Hn (length pats) eq_refl).
      assert (IHc : ∀ i p k, pats !! i = Some p → ks !! S i = Some k → JO (tconcl k) ∧ TValid DD FD (rl_tree f k)).
      { intros i p k Hp Hk. destruct (Hks i p k Hp Hk) as (Hv1 & H1).
        exact (IHk (S i) k Hk Hv1 (prem_inv_pat _ _ _ _ _ _ _ _ Hty HI (SO_pats _ _ _ _ HS Hp) H1)). }
      split.
      + destruct (lookup_lt_is_Some_2 pats 0) as [p0 Hp0]; [lia|].
        destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [lia|].
        destruct (Hks 0 p0 k1 Hp0 Hk1) as (_ & H1).
        exact (prem_out_pat _ _ _ _ _ _ _ _ _ _ H1 (proj1 (IHc 0 p0 k1 Hp0 Hk1))).
      + rlab. apply adequacy_Case. split_and!.
        * unfold Rule_Case. cbn [ej_e lty_ty lm_lty]. rewrite pat_con_rl. exact Hr.
        * by rewrite length_fmap, length_map.
        * exists (rl_tree f k0). split_and!; [by rewrite list_lookup_fmap, Hk0| |].
          -- exact (proj2 (IHk 0 k0 Hk0 Hv0 (prem_inv _ _ _ _ _ _ _ Hty HI (SO_val v) H0))).
          -- rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ H0). by intros ? <-.
        * intros i p k Hp Hk. rewrite list_lookup_map_std in Hp. rewrite list_lookup_fmap in Hk.
          apply fmap_Some in Hp as (p0 & Hp & ->). apply fmap_Some in Hk as (k1 & Hk & ->).
          destruct (Hks i p0 k1 Hp Hk) as (Hv1 & H1). split; [exact (proj2 (IHc i p0 k1 Hp Hk))|].
          rewrite tconcl_rl. apply (PatPrem_rl f _ _ _ _ _ _ _ _ _ _ _ H1). by intros ? <-.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R0 & τ & e & t & Ω' & ->).
      destruct HI as (Hty & HI & (HlL & HS)%SO_letloc).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp).
      destruct (hfr _ (or_introl HlL)) as [Hma Hta].
      pose proof Hr as (Hpos & Hobs & HΘ & Hfr & HlN' & Hne).
      assert (HR0 : ¬ MR R0) by exact (obs_unmoved MA MR DD Θ A (MkPos R0 []) OPhi (ri_A _ _ _ _ _ _ HI) Hobs).
      assert (Hfx : Fx l) by (split; [done|by rewrite Hpos]).
      destruct (IHk 0 k eq_refl Hvk) as [HOk Hvk'].
      { refine (prem_inv_gen _ _ _ _ _ _ _ _ _ Hty HS _ Hp). intros A0 N0 U0 HA0 HN0 <-.
        apply (RI_letloc Γ Σ C A N U l _ A0 N0 HI HlL Hfx); [|].
        - exact (AUnmoved_start MA MR DD Θ A R0 (loc_atom l) A0 (ri_A _ _ _ _ _ _ HI) HR0 Hma HA0).
        - intros x [Hx|(π & _ & ->)]%HN0; [by left|right]. by split. }
      pose proof (prem_out _ _ _ _ _ _ _ _ _ Hp HOk) as HRO. simpl in HRO.
      split; [exact HRO|].
      rlab. rewrite (fixed_id l Hfx). apply adequacy_Start. split.
      + simpl. split_and!; try done.
        * by apply (FreshCtx_atom_rl f g MA TA MR HR MAdec _ (MkTyCtx Γ Σ C)).
        * apply (res_ne_rl f g MA TA MR HR MAdec); [done|done| |done]. intros Ha.
          apply (ro_tLet _ _ _ _ _ _ _ HRO). by rewrite Ha.
      + exists (rl_tree f k). split_and!; [done|done|]. rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ Hp).
        by intros ? <-.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      destruct HI as (Hty & HI & (HlL & HS)%SO_letloc).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp).
      destruct (hfr _ (or_introl HlL)) as [Hma Hta].
      pose proof Hr as (Hpos & Hobs & Hl'N & Hch & HCR & Hπ & Hfr & HlN' & Hne).
      assert (Hfx' : Fx l') by exact (proj1 (ri_N _ _ _ _ _ _ HI _ Hl'N)).
      assert (Hfx : Fx l) by (split; [done|rewrite <-Hpos; apply Hfx']).
      destruct (IHk 0 k eq_refl Hvk) as [HOk Hvk'].
      { refine (prem_inv_gen _ _ _ _ _ _ _ _ _ Hty HS _ Hp). intros A0 N0 U0 HA0 HN0 <-.
        apply (RI_letloc Γ Σ C A N U l _ A0 N0 HI HlL Hfx); [|].
        - exact (AUnmoved_desc MA MR DD Θ A _ _ (loc_atom l) A0 (ri_A _ _ _ _ _ _ HI) Hma HA0).
        - intros x Hx. apply HN0 in Hx as [[Hx|(q & _ & ->)] _]; [by left|right]. split; [done|apply Hfx]. }
      pose proof (prem_out _ _ _ _ _ _ _ _ _ Hp HOk) as HRO. simpl in HRO.
      split; [exact HRO|].
      rlab. rewrite (fixed_id l Hfx), (fixed_id l' Hfx'). apply adequacy_Tags. split.
      + simpl. split_and!; try done.
        * by apply (FreshCtx_atom_rl f g MA TA MR HR MAdec _ (MkTyCtx Γ Σ C)).
        * apply not_eq_sym, (res_ne_rl f g MA TA MR HR MAdec); [done|done| |by apply not_eq_sym]. intros Ha.
          apply (ro_tLet _ _ _ _ _ _ _ HRO). by rewrite Ha.
      + exists (rl_tree f k). split_and!; [done|done|]. rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ Hp).
        by intros ? <-.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      destruct HI as (Hty & HI & (HlL & HS)%SO_letloc).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp).
      destruct (hfr _ (or_introl HlL)) as [Hma Hta].
      pose proof Hr as (Hpos & Hpt0 & Hobs & Hl'N & Ht0S & Ht0U & HTF & Hch & Hfr & HlN' & Hne).
      assert (Hfx' : Fx l') by exact (proj1 (ri_N _ _ _ _ _ _ HI _ Hl'N)).
      assert (Hft0 : Fx (lty_loc t0)) by exact (proj1 (ri_U _ _ _ _ _ _ HI _ Ht0U)).
      assert (Hfx : Fx l) by (split; [done|rewrite <-Hpos; apply Hfx']).
      destruct (IHk 0 k eq_refl Hvk) as [HOk Hvk'].
      { refine (prem_inv_gen _ _ _ _ _ _ _ _ _ Hty HS _ Hp). intros A0 N0 U0 HA0 <- <-.
        apply (RI_letloc Γ Σ C A N U l _ A0 _ HI HlL Hfx); [|].
        - exact (AUnmoved_point MA MR DD Θ A _ _ (loc_atom l) A0 (ri_A _ _ _ _ _ _ HI) Hma HA0).
        - intros x [Hx| ->%elem_of_singleton]%elem_of_union; [by left|right]. split; [done|apply Hfx]. }
      pose proof (prem_out _ _ _ _ _ _ _ _ _ Hp HOk) as HRO. simpl in HRO.
      split; [exact HRO|].
      rlab. rewrite (fixed_id l Hfx), (fixed_id l' Hfx'), (lm_lty_fixed f t0 (fixed_id _ Hft0)). apply adequacy_Field. split.
      + simpl. split_and!; try done.
        * by apply (lm_locset_fixed_elem f g MA TA MR HR).
        * by apply (FreshCtx_atom_rl f g MA TA MR HR MAdec _ (MkTyCtx Γ Σ C)).
        * apply not_eq_sym, (res_ne_rl f g MA TA MR HR MAdec); [done|done| |by apply not_eq_sym]. intros Ha.
          apply (ro_tLet _ _ _ _ _ _ _ HRO). by rewrite Ha.
      + exists (rl_tree f k). split_and!; [done|done|]. rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ Hp).
        by intros ? <-.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      destruct HI as (Hty & HI & (HlL & HS)%SO_letloc).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp).
      destruct (hfr _ (or_introl HlL)) as [Hma Hta].
      pose proof Hr as (Hpos & Hobs & HS' & HTy & HU' & HnN & Hroot & Hdesc & Hfr & HlN' & Hne).
      assert (Hft' : Fx (lty_loc t')) by exact (proj1 (ri_U _ _ _ _ _ _ HI _ HU')).
      assert (Hfx : Fx l) by (split; [done|rewrite <-Hpos; apply Hft']).
      destruct (IHk 0 k eq_refl Hvk) as [HOk Hvk'].
      { refine (prem_inv_gen _ _ _ _ _ _ _ _ _ Hty HS _ Hp). intros A0 N0 U0 HA0 HN0 <-.
        apply (RI_letloc Γ Σ C A N U l _ A0 N0 HI HlL Hfx); [|].
        - exact (AUnmoved_desc MA MR DD Θ A _ _ (loc_atom l) A0 (ri_A _ _ _ _ _ _ HI) Hma HA0).
        - intros x [Hx|(q & _ & ->)]%HN0; [by left|right]. split; [done|apply Hfx]. }
      pose proof (prem_out _ _ _ _ _ _ _ _ _ Hp HOk) as HRO. simpl in HRO.
      split; [exact HRO|].
      rlab. rewrite (fixed_id l Hfx), (lm_lty_fixed f t' (fixed_id _ Hft')). apply adequacy_After. split.
      + simpl. split_and!; try done.
        * by apply (lm_locset_fixed_elem f g MA TA MR HR).
        * by apply (FreshCtx_atom_rl f g MA TA MR HR MAdec _ (MkTyCtx Γ Σ C)).
        * apply not_eq_sym, (res_ne_rl f g MA TA MR HR MAdec); [done|done| |by apply not_eq_sym]. intros Ha.
          apply (ro_tLet _ _ _ _ _ _ _ HRO). by rewrite Ha.
      + exists (rl_tree f k). split_and!; [done|done|]. rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ Hp).
        by intros ? <-.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
      destruct HI as (Hty & HI & (HSl & HSp & HSr)).
      assert (HS : SO e) by (split_and!; intros ? ?; [apply HSl|apply HSp|apply HSr]; simpl; set_solver).
      assert (HB : RelBound g MR R0) by (apply HSr; simpl; set_solver).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp).
      pose proof Hr as (HΘ & Hfr & HRt & HN'R & HU2 & HA' & HU').
      pose proof Hp as (G0 & A0 & N0 & U0 & O0 & Hc & <- & HA0 & <- & <- & (HO1 & HO2 & HO3))%ExpPrem_inv.
      destruct (IHk 0 k eq_refl Hvk) as [HOk Hvk'].
      { rewrite Hc. split_and!; [|apply (RelIn_eq MA MR LetA PatA G (MkAlCtx A0 N U)); [done..|]|done].
        - exact (RelTy_extend f g MA TA MR HR DD Θ R0 τa Hty (proj1 HB) HΘ).
        - destruct HI as [HN HU HA HSL]. split; try done. simpl in *.
          exact (AUnmoved_insert_opt MA MR A R0 A0 HA (proj1 HB) HA0). }
      rewrite Hc in HOk. simpl in HOk.
      split.
      + destruct HOk as [HN1 HU1 HA1 HL1 HP1]. simpl in *. subst. split; try done; simpl.
        * intros x Hx. apply elem_of_filter in Hx as [_ Hx]. by apply HU1.
        * apply (AUnmoved_proper MA MR (a_remove A2 R0)); [by symmetry|]. apply AUnmoved_delete.
          by apply (AUnmoved_proper MA MR (ac_A O0)).
      + rlab. apply adequacy_LetRegion. split.
        * simpl. split_and!; try done.
          -- exact (FreshCtx_region_rl f g MA TA MR HR MRdec R0 G _ HB Hfr).
          -- rewrite (rel_pos _ _ _ _ _ HR). intros He. apply HRt. symmetry.
             apply (rl_region_back f g MA TA MR HR MRdec R0 _ HB). by symmetry.
        * exists (rl_tree f k). split_and!; [done|done|]. rewrite tconcl_rl. apply (ExpPrem_rl f _ _ _ _ _ _ _ _ _ _ Hp).
          by intros ? <-.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End transport.

(** ** Shape: the same nodes, rules, roles and region typing environments *)

Section shape.
  Context (f : Loc → Loc).

  Lemma rule_name_rl lab : rule_name (lrule (rl_lab f lab)) = rule_name (lrule lab).
  Proof. destruct lab as [[] J]; done. Qed.

  Lemma child_role_rl lab i : child_role (rl_lab f lab) i = child_role lab i.
  Proof. destruct lab as [r J]. unfold child_role, rl_lab. destruct r; simpl; try done. by destruct J. Qed.

  Lemma judg_theta_rl lab : judg_theta (lconcl (rl_lab f lab)) = judg_theta (lconcl lab).
  Proof. destruct lab as [r [[]|[]| |]]; done. Qed.

  Lemma role_at_rl t p : role_at (rl_tree f t) p = role_at t p.
  Proof.
    unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [j|]; [|done].
    unfold rl_tree. rewrite label_at_tmap. destruct (label_at t _) as [lab|]; simpl; [|done]. by rewrite child_role_rl.
  Qed.

  Lemma case_clauses_rl lab : case_clauses (rl_lab f lab) = case_clauses lab.
  Proof.
    destruct lab as [r J]. unfold case_clauses, rl_lab. destruct r; simpl; try done.
    destruct J as [[Θ G Ω e t Ω']|[]| |]; simpl; try done. destruct e; simpl; try done. by rewrite length_map.
  Qed.

  Lemma ClauseComplete_rl t : ClauseComplete (rl_tree f t) ↔ ClauseComplete t.
  Proof.
    unfold ClauseComplete, rl_tree. split.
    - intros H p lab n Hl Hn. apply (H p (rl_lab f lab) n); [by rewrite label_at_tmap, Hl|by rewrite case_clauses_rl].
    - intros H p lab' n Hl Hn. rewrite label_at_tmap in Hl. destruct (label_at t p) as [lab|] eqn:E; [|done].
      simpl in Hl. injection Hl as <-. rewrite case_clauses_rl in Hn. by apply (H p lab n).
  Qed.

  (** The node correspondence. *)
  Theorem relocate_nodes t p :
    (IsNode (rl_tree f t) p ↔ IsNode t p) ∧ role_at (rl_tree f t) p = role_at t p ∧
    label_at (rl_tree f t) p = rl_lab f <$> label_at t p ∧
    ∀ lab, label_at t p = Some lab →
      rule_name (lrule (rl_lab f lab)) = rule_name (lrule lab) ∧
      judg_theta (lconcl (rl_lab f lab)) = judg_theta (lconcl lab).
  Proof.
    split_and!; [apply IsNode_tmap|apply role_at_rl|apply label_at_tmap|].
    intros lab _. split; [apply rule_name_rl|apply judg_theta_rl].
  Qed.
End shape.

(** ** Typing transport at an expression judgment *)

(** The relocated derivation is valid, clause-complete, and concludes
    exactly the relocated judgment: [Γ], [Σ], the subject and the result
    relocated; [Θ], [C], [A], [N], [U] and the outputs kept. *)
Theorem relocate_exp f g MA TA MR DD FD LetA PatA t Θ Γ Σ C Ω e τ Ω' :
  IsRelocation f g MA TA MR → (∀ a, Decision (MA a)) → (∀ r, Decision (MR r)) →
  (∀ a, LetA a → ¬ PatA a) → (∀ a, LetA a ∨ PatA a → ¬ MA a ∧ ¬ TA a) →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
  RelTy DD g Θ → RelIn MA MR LetA PatA (MkTyCtx Γ Σ C) Ω → RelSubj g MR LetA PatA e →
  TValid DD FD (rl_tree f t) ∧ ClauseComplete (rl_tree f t) ∧
  tconcl (rl_tree f t) = JExp (MkEJ Θ (MkTyCtx (lm_tenv f Γ) (lm_locset f Σ) C) Ω (lm_expr f e) (lm_lty f τ) Ω') ∧
  RelOut MA MR LetA PatA Σ Ω' τ.
Proof.
  intros HR MAdec MRdec hLP hfr Hv Hcc Hc Hty HI HS.
  assert (HJ : JRelInv DD g MA MR LetA PatA (tconcl t)) by (rewrite Hc; by split_and!).
  destruct (relocate f g MA TA MR HR MAdec MRdec DD FD LetA PatA hLP hfr t Hv Hcc HJ) as [HO Hv'].
  split_and!; [done|by apply ClauseComplete_rl|by rewrite tconcl_rl, Hc|by rewrite Hc in HO].
Qed.

(** ** The subject's binders under a location map *)

Section binders.
  Context (h : Loc → Loc).

  Lemma region_binders_lm : (∀ e, region_binders (lm_expr h e) = region_binders e) ∧
                            (∀ p, region_binders_pat (lm_pat h p) = region_binders_pat p).
  Proof.
    apply (Expr_mutind (λ e, region_binders (lm_expr h e) = region_binders e)
      (λ p, region_binders_pat (lm_pat h p) = region_binders_pat p)); cbn [lm_expr lm_pat region_binders region_binders_pat].
    all: intros; try congruence.
    rewrite map_map. f_equal. by apply map_ext_Forall.
  Qed.

  (** A map keeping the atoms of [Q] keeps the binder atoms, when they are
      all in [Q]. *)
  Lemma binders_lm (Q : Atom → Prop) : (∀ l, Q (loc_atom l) → loc_atom (h l) = loc_atom l) →
    (∀ e, (∀ a, a ∈ ll_atoms e ++ pb_atoms e → Q a) →
       ll_atoms (lm_expr h e) = ll_atoms e ∧ pb_atoms (lm_expr h e) = pb_atoms e) ∧
    (∀ p, (∀ a, a ∈ ll_atoms_pat p ++ pb_atoms_pat p → Q a) →
       ll_atoms_pat (lm_pat h p) = ll_atoms_pat p ∧ pb_atoms_pat (lm_pat h p) = pb_atoms_pat p).
  Proof.
    intros Hh.
    apply (Expr_mutind
      (λ e, (∀ a, a ∈ ll_atoms e ++ pb_atoms e → Q a) →
         ll_atoms (lm_expr h e) = ll_atoms e ∧ pb_atoms (lm_expr h e) = pb_atoms e)
      (λ p, (∀ a, a ∈ ll_atoms_pat p ++ pb_atoms_pat p → Q a) →
         ll_atoms_pat (lm_pat h p) = ll_atoms_pat p ∧ pb_atoms_pat (lm_pat h p) = pb_atoms_pat p));
      cbn [lm_expr lm_pat ll_atoms ll_atoms_pat pb_atoms pb_atoms_pat].
    1-3: done.
    - intros x t e1 e2 IH1 IH2 HQ.
      destruct IH1 as [-> ->]; [intros a Ha; apply HQ; set_solver|].
      destruct IH2 as [-> ->]; [intros a Ha; apply HQ; set_solver|]. done.
    - intros l le e IH HQ. rewrite Hh by (apply HQ; set_solver).
      destruct IH as [-> ->]; [intros a Ha; apply HQ; set_solver|done].
    - intros R τ e IH HQ. by apply IH.
    - intros v pats IH HQ.
      assert (Hall : Forall (λ p, ll_atoms_pat (lm_pat h p) = ll_atoms_pat p ∧ pb_atoms_pat (lm_pat h p) = pb_atoms_pat p) pats).
      { rewrite Forall_forall in IH |- *. intros p Hp. apply IH; [done|]. intros a Ha. apply HQ.
        assert (Hin : ∀ (k : Pat → list Atom), a ∈ k p → a ∈ mjoin (List.map k pats)).
        { intros k Hk. apply elem_of_list_join. exists (k p). split; [done|]. apply elem_of_list_In, in_map_iff.
          exists p. split; [done|]. by apply elem_of_list_In. }
        apply elem_of_app in Ha as [Ha|Ha]; apply elem_of_app; [left|right]; by apply Hin. }
      rewrite !map_map. split; f_equal; apply map_ext_Forall; (eapply Forall_impl; [exact Hall|]); by intros p [H1 H2].
    - intros K bs e IH HQ. destruct IH as [-> ->]; [intros a Ha; apply HQ; set_solver|]. split; [done|]. f_equal.
      rewrite <-list_fmap_compose. apply list_fmap_ext. intros i b Hb. simpl. apply Hh, HQ.
      apply elem_of_app. right. apply elem_of_app. left. apply elem_of_list_fmap. exists b. split; [done|].
      by eapply elem_of_list_lookup_2.
  Qed.
End binders.

(** The [letloc]- and clause-bound atoms are binders, each counted no more
    often than [expr_binders] counts it; the bound regions are binders. *)
Lemma ll_pb_binders : (∀ e, NAtom <$> (ll_atoms e ++ pb_atoms e) ⊆+ expr_binders e) ∧
                      (∀ p, NAtom <$> (ll_atoms_pat p ++ pb_atoms_pat p) ⊆+ pat_binders_names p).
Proof.
  apply (Expr_mutind (λ e, NAtom <$> (ll_atoms e ++ pb_atoms e) ⊆+ expr_binders e)
    (λ p, NAtom <$> (ll_atoms_pat p ++ pb_atoms_pat p) ⊆+ pat_binders_names p));
    cbn [ll_atoms ll_atoms_pat pb_atoms pb_atoms_pat expr_binders pat_binders_names].
  1-3: intros; apply submseteq_nil_l.
  - intros x t e1 e2 IH1 IH2. apply submseteq_cons.
    etrans; [|by apply submseteq_app]. rewrite <-fmap_app. apply fmap_submseteq, Permutation_submseteq. solve_Permutation.
  - intros l le e IH. simpl. by apply submseteq_skip.
  - intros R τ e IH. by apply submseteq_cons.
  - intros v pats IH. induction IH as [|p ps Hp _ IHps]; [apply submseteq_nil_l|]. simpl.
    etrans; [|by apply submseteq_app]. rewrite <-fmap_app. apply fmap_submseteq, Permutation_submseteq. solve_Permutation.
  - intros K bs e IH.
    assert (Hb : NAtom <$> ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs) ⊆+
      mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs)).
    { clear. induction bs as [|b bs IH]; [apply submseteq_nil_l|]. simpl. apply submseteq_cons. by apply submseteq_skip. }
    etrans; [|by apply submseteq_app]. rewrite <-fmap_app. apply fmap_submseteq, Permutation_submseteq. solve_Permutation.
Qed.

Lemma region_binders_names : (∀ e R, R ∈ region_binders e → NRegion R ∈ expr_binders e) ∧
                             (∀ p R, R ∈ region_binders_pat p → NRegion R ∈ pat_binders_names p).
Proof.
  apply (Expr_mutind (λ e, ∀ R, R ∈ region_binders e → NRegion R ∈ expr_binders e)
    (λ p, ∀ R, R ∈ region_binders_pat p → NRegion R ∈ pat_binders_names p));
    cbn [region_binders region_binders_pat expr_binders pat_binders_names].
  all: try (intros; set_solver).
  all: intros v pats IH R (k & Hk & Hin)%elem_of_list_join. apply elem_of_list_In, in_map_iff in Hin as (p & <- & Hp).
    apply elem_of_list_In in Hp. rewrite Forall_forall in IH. apply elem_of_list_join.
    exists (pat_binders_names p). split; [by apply IH|]. apply elem_of_list_In, in_map_iff. exists p.
    split; [done|]. by apply elem_of_list_In.
Qed.

Corollary ll_pb_NoDup e : NoDup (expr_binders e) → NoDup (ll_atoms e ++ pb_atoms e).
Proof.
  intros H. apply (NoDup_fmap_1 NAtom). destruct (submseteq_Permutation _ _ (proj1 ll_pb_binders e)) as [k Hk].
  rewrite Hk in H. by apply NoDup_app in H as [? _].
Qed.

Corollary ll_pb_binder e a : a ∈ ll_atoms e ++ pb_atoms e → NAtom a ∈ expr_binders e.
Proof. intros Ha. eapply elem_of_submseteq; [|apply ll_pb_binders]. by apply elem_of_list_fmap_1. Qed.
