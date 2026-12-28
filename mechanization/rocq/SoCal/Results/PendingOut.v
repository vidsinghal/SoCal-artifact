(** * The output pending set of a declaration body

    lem:preservation-ap's [N_b' = ∅], and what it rests on, on the
    original body derivation (Lean [Results/PendingOut.lean]):
    - [pending_census] (lem:pair-conditions's census): in a
      clause-complete derivation, a member of a judgment's output pending
      set is a member of its input one or stands on an atom its subject
      binds;
    - [fam_closed]: along a clause-complete derivation whose subject does
      not bind [L], the members of [L]'s family below [R.π_f] absent from
      the pending set stay closed under extension. Every subtraction a
      rule makes removes a subtree of the family or, at
      T-DataConstructor, the destination with its premise emptying the
      subtree beneath it; every addition is on another atom.
      lem:family-retired is its corollary ([lem_family_retired]);
    - [bound_not_pending]: under uniqueness of the subject's atom binders,
      no member of a clause-complete derivation's output pending set
      stands on an atom the subject binds, at every judgment form: T-Let's
      first premise through the census at the second, sibling clauses
      through the shared output, the [letloc] families through
      [fam_closed] at the continuation;
    - [fun_body_pending_empty]: at a valid, clause-complete T-FunctionDef
      node, its body child's output pending set is empty.

    The atom binders of a subject are [atoms_of (expr_binders e)], in
    binder order (Lean's [atomBinders.map Prod.fst]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Traversal Decide Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain
  Results.OutputAtoms.

(** ** Atom binders *)

Notation ab e := (atoms_of (expr_binders e)).
Notation abp p := (atoms_of (pat_binders_names p)).

Lemma atoms_of_app (l k : list Name) : atoms_of (l ++ k) = atoms_of l ++ atoms_of k.
Proof. unfold atoms_of. apply omap_app. Qed.

Lemma ab_let x t e1 e2 : ab (ELet x t e1 e2) = ab e1 ++ ab e2.
Proof. cbn [expr_binders]. by rewrite <-atoms_of_app. Qed.

Lemma ab_letloc l le e : ab (ELetLoc l le e) = loc_atom l :: ab e.
Proof. done. Qed.

Lemma ab_letregion R τ e : ab (ELetRegion R τ e) = ab e.
Proof. done. Qed.

Lemma ab_case v pats : ab (ECase v pats) = mjoin (List.map (λ p, abp p) pats).
Proof.
  cbn [expr_binders]. induction pats as [|p pats IH]; [done|].
  change (atoms_of (pat_binders_names p ++ mjoin (List.map pat_binders_names pats)) =
    abp p ++ mjoin (List.map (λ p, abp p) pats)). by rewrite atoms_of_app, IH.
Qed.

Lemma abp_clause K bs e :
  abp (PClause K bs e) = ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs) ++ ab e.
Proof.
  cbn [pat_binders_names]. rewrite atoms_of_app. f_equal.
  induction bs as [|b bs IH]; [done|].
  change (atoms_of ([NVar b.1; NAtom (loc_atom (lty_loc b.2))] ++
    mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs)) =
    loc_atom (lty_loc b.2) :: ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs)).
  by rewrite atoms_of_app, IH.
Qed.

Lemma abp_case_sub v pats i p : pats !! i = Some p → ∀ a, a ∈ abp p → a ∈ ab (ECase v pats).
Proof.
  intros Hp a Ha. rewrite ab_case. apply elem_of_list_join. exists (abp p). split; [done|].
  apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

Lemma abp_case_NoDup v pats i p : pats !! i = Some p → NoDup (ab (ECase v pats)) → NoDup (abp p).
Proof.
  rewrite ab_case. revert i. induction pats as [|q pats IH]; intros i Hp Hnd; [done|]. simpl in Hnd.
  apply NoDup_app in Hnd as (H1 & _ & H2). destruct i as [|i]; simpl in Hp; [by injection Hp as <-|]. by eapply IH.
Qed.

(** ** The census *)

Definition Census (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ _ Ω e _ Ω') => ∀ l, l ∈ ac_N Ω' → l ∈ ac_N Ω ∨ loc_atom l ∈ ab e
  | JPat (MkPJ _ _ _ Ω p _ Ω') => ∀ l, l ∈ ac_N Ω' → l ∈ ac_N Ω ∨ loc_atom l ∈ abp p
  | _ => True
  end.

Section census.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A premise ending at [Ω'] read off its root, its input from the
      node's. *)
  Lemma prem_census Θ PG PA PN PU e t Ω' c :
    ExpPrem Θ PG PA PN PU e t (AlCtxEq Ω') c → Census c →
    ∃ N0 : LocSet, PN N0 ∧ ∀ l, l ∈ ac_N Ω' → l ∈ N0 ∨ loc_atom l ∈ ab e.
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & _ & _ & HN0 & _ & HO)%ExpPrem_inv HC. simpl in HC.
    exists N0. split; [done|]. intros l Hl. apply HC. destruct HO as (_ & <- & _). done.
  Qed.

  Lemma prem_census_pat Θ s PG PA PN PU p t Ω' c :
    PatPrem Θ s PG PA PN PU p t (AlCtxEq Ω') c → Census c →
    ∃ N0 : LocSet, PN N0 ∧ ∀ l, l ∈ ac_N Ω' → l ∈ N0 ∨ loc_atom l ∈ abp p.
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & _ & _ & HN0 & _ & HO)%PatPrem_inv HC. simpl in HC.
    exists N0. split; [done|]. intros l Hl. apply HC. destruct HO as (_ & <- & _). done.
  Qed.

  Theorem pending_census t : TValid DD FD t → ClauseComplete t → Census (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    assert (IHk : ∀ i k, ks !! i = Some k → Census (tconcl k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|
        by eapply ClauseComplete_child]. }
    unfold tconcl. simpl.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_Var in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & (_ & HN & _)).
      intros l Hl. left. by rewrite <-HN.
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l']| | | | | |]; try done. destruct Hr as (_ & _ & _ & (_ & HN & _)).
      intros l Hl. left. by rewrite <-HN.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _).
      intros l Hl. left. by apply HN' in Hl as [? _].
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l0 & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _).
      intros l Hl. left. by apply HN' in Hl as [? _].
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
      destruct (prem_census _ _ _ _ _ _ _ _ _ H0 (IHk 0 k0 eq_refl)) as (N0 & <- & HC0).
      destruct (prem_census _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 eq_refl)) as (N1 & <- & HC1).
      intros l Hl. rewrite ab_let. destruct (HC1 l Hl) as [Hm|Ha]; [|right; set_solver].
      destruct (HC0 l Hm) as [Hn|Ha]; [by left|right; set_solver].
    - destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_census _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (N0 & <- & HC).
      intros l Hl. rewrite abp_clause. destruct (HC l Hl) as [Hn|Ha]; [by left|right; set_solver].
    - destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & _ & Hks).
      apply ClauseComplete_node in Hcc as [Hn _]. specialize (Hn (length pats) eq_refl).
      destruct (lookup_lt_is_Some_2 pats 0) as [p0 Hp0]; [lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [lia|].
      destruct (Hks 0 p0 k1 Hp0 Hk1) as (_ & H1).
      destruct (prem_census_pat _ _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 Hk1)) as (N0 & <- & HC).
      intros l Hl. destruct (HC l Hl) as [Hn'|Ha]; [by left|right]. by eapply abp_case_sub.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & R0 & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_census _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (N0 & HN0 & HC).
      intros l Hl. rewrite ab_letloc. destruct (HC l Hl) as [Hn|Ha]; [|right; set_solver].
      apply HN0 in Hn as [Hn|(π & _ & ->)]; [by left|right; set_solver].
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l0 & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_census _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (N0 & HN0 & HC).
      intros l Hl. rewrite ab_letloc. destruct (HC l Hl) as [Hn|Ha]; [|right; set_solver].
      apply HN0 in Hn as [[Hn|(q & _ & ->)] _]; [by left|right; set_solver].
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_census _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (N0 & <- & HC).
      intros l Hl. rewrite ab_letloc. destruct (HC l Hl) as [Hn|Ha]; [|right; set_solver].
      apply elem_of_union in Hn as [Hn| ->%elem_of_singleton]; [by left|right; set_solver].
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & _ & Hp).
      destruct (prem_census _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl)) as (N0 & HN0 & HC).
      intros l Hl. rewrite ab_letloc. destruct (HC l Hl) as [Hn|Ha]; [|right; set_solver].
      apply HN0 in Hn as [Hn|(q & _ & ->)]; [by left|right; set_solver].
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (_ & k & -> & _ & Hp).
      apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & _ & _ & <- & _ & (_ & HO & _)).
      pose proof (IHk 0 k eq_refl) as HC. rewrite Hc in HC. simpl in HC, HO. subst N'.
      intros l Hl. rewrite ab_letregion. by apply HC.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End census.

(** ** Families closed under extension *)

Section fam.
  Context {DD : Decls} {FD : list FunDecl} (L : Atom) (R : Region) (τR : Ty) (πf : Path).

  (** A position of region [R] at a path of [τ_R] extending [π_f]. *)
  Definition FamMem (p : Pos) : Prop := pos_region p = R ∧ πf `prefix_of` pos_path p ∧ PathOf DD τR (pos_path p).

  (** The family's members on [L] absent from [N] are closed under
      extension. *)
  Definition FamClosed (N : LocSet) : Prop :=
    ∀ p q, FamMem p → FamMem q → pos_path p `prefix_of` pos_path q → MkLoc L p ∉ N → MkLoc L q ∉ N.

  Lemma fc_same N N' : (∀ p, MkLoc L p ∈ N' ↔ MkLoc L p ∈ N) → FamClosed N → FamClosed N'.
  Proof. intros Heq H p q Hp Hq Hpq Hn. rewrite Heq in Hn |- *. by apply (H p q). Qed.

  Lemma fc_diff N N' (Y : Pos → Prop) :
    (∀ p q, FamMem p → FamMem q → pos_path p `prefix_of` pos_path q → Y p → Y q) →
    (∀ p, MkLoc L p ∈ N' ↔ MkLoc L p ∈ N ∧ ¬ Y p) → FamClosed N → FamClosed N'.
  Proof.
    intros HY Heq H p q Hp Hq Hpq Hn. rewrite Heq in Hn |- *. intros [HqN HqY].
    destruct (decide (MkLoc L p ∈ N)) as [HpN|HpN].
    - apply Hn. split; [done|]. intros Hy. by apply HqY, (HY p q).
    - by apply (H p q Hp Hq Hpq HpN).
  Qed.

  (** A family member below a typed position [ρ] of [R] continues by a path
      of [ρ]'s type. *)
  Lemma fam_below Θ ρ τ π' : Θ !! R = Some τR → TyAt DD Θ ρ τ → pos_region ρ = R →
    PathOf DD τR (pos_path ρ ++ π') → PathOf DD τ π'.
  Proof.
    intros HΘ (τR' & HR' & Ht) Hr Hp. rewrite Hr, HΘ in HR'. injection HR' as <-.
    apply PathOf_app_inv in Hp as (τ0 & Ht0 & Hp0). by rewrite (TypeAt_functional _ _ _ _ Ht Ht0).
  Qed.

  Lemma pos_eq (p q : Pos) : pos_region p = pos_region q → pos_path p = pos_path q → p = q.
  Proof. destruct p, q. simpl. by intros -> ->. Qed.

  (** A subtree below a typed position is closed under extension. *)
  Lemma sub_closed Θ ρ τ (P : Path → Prop) :
    Θ !! R = Some τR → TyAt DD Θ ρ τ →
    (∀ π' π2, P π' → PathOf DD τ (π' ++ π2) → P (π' ++ π2)) →
    ∀ p q, FamMem p → FamMem q → pos_path p `prefix_of` pos_path q →
      (∃ π', P π' ∧ p = pos_extend ρ π') → ∃ π', P π' ∧ q = pos_extend ρ π'.
  Proof.
    intros HΘ Hty HP p q [Hpr _] [Hqr [_ Hqp]] [π2 Hpq] (π' & HPp & ->). simpl in Hpr, Hpq.
    rewrite <-app_assoc in Hpq. exists (π' ++ π2). split.
    - apply HP; [done|]. apply (fam_below Θ ρ τ); [done|done|done|]. by rewrite <-Hpq.
    - apply pos_eq; simpl; [by rewrite Hqr|done].
  Qed.

  Definition FC (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ Θ _ Ω e _ Ω') => Θ !! R = Some τR → L ∉ ab e → FamClosed (ac_N Ω) → FamClosed (ac_N Ω')
    | JPat (MkPJ Θ _ _ Ω p _ Ω') => Θ !! R = Some τR → L ∉ abp p → FamClosed (ac_N Ω) → FamClosed (ac_N Ω')
    | _ => True
    end.

  Lemma prem_fc Θ G PA PN PU e t PO c :
    ExpPrem Θ (eq G) PA PN PU e t PO c → FC c → Θ !! R = Some τR → L ∉ ab e →
    (∀ N0, PN N0 → FamClosed N0) → ∃ O0, PO O0 ∧ FamClosed (ac_N O0).
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & _ & _ & HN0 & _ & HO)%ExpPrem_inv HF HΘ HL HN.
    exists O0. split; [done|]. by apply HF, HN.
  Qed.

  Lemma prem_fc_pat Θ s G PA PN PU p t PO c :
    PatPrem Θ s (eq G) PA PN PU p t PO c → FC c → Θ !! R = Some τR → L ∉ abp p →
    (∀ N0, PN N0 → FamClosed N0) → ∃ O0, PO O0 ∧ FamClosed (ac_N O0).
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & _ & _ & HN0 & _ & HO)%PatPrem_inv HF HΘ HL HN.
    exists O0. split; [done|]. by apply HF, HN.
  Qed.

  Lemma fc_eqN (N N' : LocSet) : N = N' → FamClosed N → FamClosed N'.
  Proof. by intros ->. Qed.

  Theorem fam_closed t : TValid DD FD t → ClauseComplete t → FC (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    assert (IHk : ∀ i k, ks !! i = Some k → FC (tconcl k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|
        by eapply ClauseComplete_child]. }
    unfold tconcl. simpl.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_Var in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & (_ & HN & _)).
      intros _ _. by apply fc_eqN.
    - destruct j as [Θ [Γ Σ C] Ω e τ Ω']. apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr.
      destruct e as [[x|l']| | | | | |]; try done. destruct Hr as (_ & _ & _ & (_ & HN & _)).
      intros _ _. by apply fc_eqN.
    - (* T-App: the output's family is subtracted, a subtree *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & HTy & _ & _ & _ & _ & _ & HN' & _).
      intros HΘ _. simpl. apply (fc_diff N N' (λ p, L = loc_atom (lty_loc t) ∧
        ∃ π'', PathOf DD (lty_ty t) π'' ∧ p = pos_extend (loc_pos (lty_loc t)) π'')).
      + intros p q Hp Hq Hpq [HL Hπ]. split; [done|].
        destruct (sub_closed Θ (loc_pos (lty_loc t)) (lty_ty t) (PathOf DD (lty_ty t)) HΘ HTy
          (λ π' π2 _ H, H) p q Hp Hq Hpq) as (π' & ? & ?); [done|]. by exists π'.
      + intros p. rewrite HN'. split.
        * intros [Hn Hno]. split; [done|]. intros [-> (π'' & Hp & ->)]. apply Hno. exists π''. split; [done|].
          by destruct (lty_loc t).
        * intros [Hn Hno]. split; [done|]. intros (π'' & Hp & He). apply Hno. injection He as -> ->.
          split; [done|]. exists π''. split; [done|]. by destruct (loc_pos (lty_loc t)).
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l0 & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (Hlt & _ & HTy & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbelow & _ & _ & _ & _ & _ & HN' & _).
      intros HΘ _ HF. simpl. intros p q Hp Hq Hpq Hn HqN. pose proof HqN as HqN0.
      apply HN' in HqN as (HqN & Hql & Hqa & Hqo).
      destruct (decide (MkLoc L p ∈ N)) as [HpN|HpN]; [|by apply (HF p q Hp Hq Hpq HpN)].
      destruct (decide (p = loc_pos l0)) as [->|Hpρ].
      + destruct Hpq as [π2 Hπ2]. destruct π2 as [|κ π2].
        * apply Hn. rewrite app_nil_r in Hπ2. assert (q = loc_pos l0) as <-.
          { apply pos_eq; [by rewrite (proj1 Hq), (proj1 Hp)|done]. } done.
        * assert (Hq' : q = pos_extend (loc_pos l0) (κ :: π2)).
          { apply pos_eq; [by rewrite (proj1 Hq), <-(proj1 Hp)|done]. }
          assert (Hpo : PathOf DD (lty_ty t) (κ :: π2)).
          { apply (fam_below Θ (loc_pos l0) (lty_ty t)); [done|done|apply Hp|]. rewrite <-Hπ2. apply Hq. }
          rewrite Hq' in HqN. destruct (Hbelow (κ :: π2) L Hpo ltac:(done) HqN) as (-> & K' & j' & π'' & [= -> ->] & HK').
          apply Hqo. exists K', j', π''. split_and!; [done|done|]. by rewrite Hq'.
      + (* [p] was subtracted in the other-constructor subtree, which is closed *)
        apply Hn, HN'. split_and!; [done| | |].
        * intros He. apply Hpρ. by rewrite <-He.
        * intros a _ He. apply Hpρ. by injection He as _ ->.
        * intros (K' & j' & π' & Hpo & HK' & He). injection He as -> ->. apply Hqo.
          destruct (sub_closed Θ (loc_pos l0) (lty_ty t)
            (λ π, ∃ K'' j'' π'', π = MkKey K'' j'' :: π'' ∧ PathOf DD (lty_ty t) π ∧ K'' ≠ K) HΘ HTy
            ltac:(intros π0 π2 (K'' & j'' & π'' & -> & _ & HK) Hp2; exists K'', j'', (π'' ++ π2); split_and!; done)
            _ q Hp Hq Hpq ltac:(exists (MkKey K' j' :: π'); split; [by exists K', j', π'|done]))
            as (π0 & (K'' & j'' & π'' & -> & Hpo' & HK'') & ->).
          exists K'', j'', π''. split_and!; done.
    - (* T-Let: through the intermediate state *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
      intros HΘ HL HF. rewrite ab_let in HL.
      destruct (prem_fc _ _ _ _ _ _ _ _ _ H0 (IHk 0 k0 eq_refl) HΘ ltac:(set_solver) ltac:(by intros ? <-))
        as (O0 & (_ & HNm & _) & HF0).
      destruct (prem_fc _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 eq_refl) HΘ ltac:(set_solver) ltac:(intros ? <-; by rewrite HNm))
        as (O1 & (_ & HN1 & _) & HF1).
      simpl. by rewrite HN1.
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & _ & Hp). intros HΘ HL HF. rewrite abp_clause in HL.
      destruct (prem_fc _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) HΘ ltac:(set_solver) ltac:(by intros ? <-))
        as (O0 & (_ & HN0 & _) & HF0).
      simpl. by rewrite HN0.
    - (* T-Case: the first clause's output *)
      destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & _ & Hks).
      apply ClauseComplete_node in Hcc as [Hn _]. specialize (Hn (length pats) eq_refl).
      destruct (lookup_lt_is_Some_2 pats 0) as [p0 Hp0]; [lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [lia|].
      destruct (Hks 0 p0 k1 Hp0 Hk1) as (_ & H1). intros HΘ HL HF.
      destruct (prem_fc_pat _ _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 Hk1) HΘ
        ltac:(intros Ha; apply HL; by eapply abp_case_sub) ltac:(by intros ? <-)) as (O0 & (_ & HN0 & _) & HF0).
      simpl. by rewrite HN0.
    - (* T-LetLoc-Start: an addition on another atom *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & R0 & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (_ & k & -> & _ & Hp). intros HΘ HL HF. rewrite ab_letloc in HL.
      destruct (prem_fc _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) HΘ ltac:(set_solver)) as (O0 & (_ & HN0 & _) & HF0).
      + intros N0 HN0. apply (fc_same N); [|done]. intros p. rewrite HN0. split; [|by left].
        intros [Hn|(π & _ & He)]; [done|]. injection He as -> _. set_solver.
      + simpl. by rewrite HN0.
    - (* T-LetLoc-Advance-Tags: an addition on another atom, a subtraction of a subtree *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l0 & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & _ & Hp). intros HΘ HL HF. rewrite ab_letloc in HL.
      destruct (prem_fc _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) HΘ ltac:(set_solver)) as (O0 & (_ & HN0 & _) & HF0).
      + intros N0 HN0. apply (fc_diff N N0 (λ p, L = L0 ∧ ∃ κ π', PathsAt DD Θ (loc_pos l0) (κ :: π') ∧ kcon κ ≠ K ∧
          p = pos_extend (loc_pos l0) (κ :: π'))); [|intros p; rewrite HN0|done].
        * intros p q Hpm Hqm Hpq [-> (κ & π' & (τ1 & Hty1 & Hpo1) & HK & ->)]. split; [done|].
          destruct (sub_closed Θ (loc_pos l0) τ1 (λ π, ∃ κ' π'', π = κ' :: π'' ∧ PathOf DD τ1 π ∧ kcon κ' ≠ K) HΘ Hty1
            ltac:(intros π0 π2 (κ' & π'' & -> & _ & HK') Hp2; exists κ', (π'' ++ π2); split_and!; done)
            _ q Hpm Hqm Hpq ltac:(exists (κ :: π'); split; [by exists κ, π'|done]))
            as (π0 & (κ' & π'' & -> & Hpo' & HK') & ->).
          exists κ', π''. split_and!; [by exists τ1|done|done].
        * split.
          -- intros [[Hn|(q & _ & He)] Hno]; [|injection He as -> _; set_solver]. split; [done|].
             intros [-> (κ & π' & Hpa & HK & ->)]. apply Hno. by exists κ, π'.
          -- intros [Hn Hno]. split; [by left|]. intros (κ & π' & Hpa & HK & He). injection He as -> ->.
             apply Hno. split; [done|]. by exists κ, π'.
      + simpl. by rewrite HN0.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & _ & Hp). intros HΘ HL HF. rewrite ab_letloc in HL.
      destruct (prem_fc _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) HΘ ltac:(set_solver)) as (O0 & (_ & HN0 & _) & HF0).
      + intros N0 <-. apply (fc_same N); [|done]. intros p. rewrite elem_of_union. split; [|by left].
        intros [Hn|He%elem_of_singleton]; [done|]. subst l0. simpl in HL. set_solver.
      + simpl. by rewrite HN0.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & _ & Hp). intros HΘ HL HF. rewrite ab_letloc in HL.
      destruct (prem_fc _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) HΘ ltac:(set_solver)) as (O0 & (_ & HN0 & _) & HF0).
      + intros N0 HN0. apply (fc_same N); [|done]. intros p. rewrite HN0. split; [|by left].
        intros [Hn|(q & _ & He)]; [done|]. injection He as -> _. set_solver.
      + simpl. by rewrite HN0.
    - (* T-LetRegion: the body at the extended Θ *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & _ & Hp). destruct Hr as (HR0 & _).
      intros HΘ HL HF. rewrite ab_letregion in HL.
      assert (HΘ' : <[R0 := τa]> Θ !! R = Some τR) by (rewrite lookup_insert_ne; [done|congruence]).
      destruct (prem_fc _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) HΘ' HL ltac:(by intros ? <-)) as (O0 & (_ & HN0 & _) & HF0).
      simpl in HN0 |- *. by rewrite <-HN0.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End fam.

(** ** lem:family-retired, and the families a [letloc] seeds *)

Section retired.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma FC_exp L R τR πf t Θ G Ω e τ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → Θ !! R = Some τR → L ∉ ab e →
    FamClosed (DD := DD) L R τR πf (ac_N Ω) → FamClosed (DD := DD) L R τR πf (ac_N Ω').
  Proof. intros Hv Hcc Hc. pose proof (fam_closed (FD := FD) L R τR πf t Hv Hcc) as H. rewrite Hc in H. exact H. Qed.

  (** lem:family-retired (Lean [lem_family_retired]): the whole family
      below [R.π] in the input pending set, its root absent from the
      output, [L] bound nowhere: no member of the family in the output.
      The source's hypothesis that no location on [L] is in the input
      consumable set is not needed. *)
  Theorem lem_family_retired t Θ G Ω e τ Ω' L R τR τp π :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    Θ !! R = Some τR → TypeAt DD τR π τp →
    (∀ π', PathOf DD τp π' → MkLoc L (MkPos R (π ++ π')) ∈ ac_N Ω) →
    L ∉ ab e → MkLoc L (MkPos R π) ∉ ac_N Ω' →
    ∀ π', PathOf DD τp π' → MkLoc L (MkPos R (π ++ π')) ∉ ac_N Ω'.
  Proof.
    intros Hv Hcc Hc HΘ Ht Hfam HL Hroot π' Hπ'.
    apply (FC_exp L R τR π t Θ G Ω e τ Ω' Hv Hcc Hc HΘ HL) with (p := MkPos R π); simpl.
    - intros p q (Hpr & (π0 & Hp) & Hpo) _ _ Hn _. apply Hn. destruct p as [r pp]. simpl in *. subst r pp.
      apply Hfam. apply PathOf_app_inv in Hpo as (τ0 & Ht0 & Hp0). by rewrite (TypeAt_functional _ _ _ _ Ht Ht0).
    - split_and!; [done|by exists []; rewrite app_nil_r|by eapply TypeAt_PathOf].
    - split_and!; [done|by exists π'|by eapply PathOf_app].
    - by exists π'.
    - done.
  Qed.

  (** T-LetLoc-Advance-Tags's subtracted subtree is closed under
      extension. *)
  Lemma tags_sub_closed (L L0 : Atom) (R : Region) (τR : Ty) (πf : Path) (Θ : Theta) (ρ : Pos) (K : Con) :
    Θ !! R = Some τR →
    ∀ p q, FamMem (DD := DD) R τR πf p → FamMem (DD := DD) R τR πf q → pos_path p `prefix_of` pos_path q →
    (L = L0 ∧ ∃ κ π', PathsAt DD Θ ρ (κ :: π') ∧ kcon κ ≠ K ∧ p = pos_extend ρ (κ :: π')) →
    L = L0 ∧ ∃ κ π', PathsAt DD Θ ρ (κ :: π') ∧ kcon κ ≠ K ∧ q = pos_extend ρ (κ :: π').
  Proof.
    intros HΘ p q Hpm Hqm Hpq [-> (κ & π' & (τ1 & Hty1 & Hpo1) & HK & ->)]. split; [done|].
    destruct (sub_closed R τR πf Θ ρ τ1 (λ π, ∃ κ' π'', π = κ' :: π'' ∧ PathOf DD τ1 π ∧ kcon κ' ≠ K) HΘ Hty1
      ltac:(intros π0 π2 (κ' & π'' & -> & _ & HK') Hp2; exists κ', (π'' ++ π2); split_and!; done)
      _ q Hpm Hqm Hpq ltac:(exists (κ :: π'); split; [by exists κ, π'|done]))
      as (π0 & (κ' & π'' & -> & Hpo' & HK') & ->).
    exists κ', π''. split_and!; [by exists τ1|done|done].
  Qed.
End retired.

(** ** No output pending location on a bound atom *)

Definition BNP (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ _ _ e _ Ω') => NoDup (ab e) → ∀ l, l ∈ ac_N Ω' → loc_atom l ∉ ab e
  | JPat (MkPJ _ _ _ _ p _ Ω') => NoDup (abp p) → ∀ l, l ∈ ac_N Ω' → loc_atom l ∉ abp p
  | _ => True
  end.

Lemma fresh_notin a (X : LocSet) x : Fresh (NAtom a) (locset_names X) → loc_atom x = a → x ∉ X.
Proof.
  intros Hf Ha Hx. apply Hf, elem_of_locset_names. exists x. split; [done|]. by apply atom_loc_names.
Qed.

Section bnp.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma prem_bnp Θ PG PA PN PU e t Ω' c :
    ExpPrem Θ PG PA PN PU e t (AlCtxEq Ω') c → BNP c → NoDup (ab e) → ∀ l, l ∈ ac_N Ω' → loc_atom l ∉ ab e.
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & _ & _ & _ & _ & (_ & HO & _))%ExpPrem_inv HB Hnd l Hl. simpl in HB.
    apply (HB Hnd). by rewrite <-HO.
  Qed.

  Lemma prem_bnp_pat Θ s PG PA PN PU p t Ω' c :
    PatPrem Θ s PG PA PN PU p t (AlCtxEq Ω') c → BNP c → NoDup (abp p) → ∀ l, l ∈ ac_N Ω' → loc_atom l ∉ abp p.
  Proof.
    intros (G0 & A0 & N0 & U0 & O0 & -> & _ & _ & _ & _ & (_ & HO & _))%PatPrem_inv HB Hnd l Hl. simpl in HB.
    apply (HB Hnd). by rewrite <-HO.
  Qed.

  (** The letloc rules' continuation: its root, read off the premise. *)
  Lemma letloc_cont Θ G PA PN U e t Ω' c :
    ExpPrem Θ (eq G) PA PN (eq U) e t (AlCtxEq Ω') c →
    ∃ A0 N0 O0, c = JExp (MkEJ Θ G (MkAlCtx A0 N0 U) e t O0) ∧ PA A0 ∧ PN N0 ∧ AlCtxEq Ω' O0.
  Proof. intros (G0 & A0 & N0 & U0 & O0 & -> & <- & HA & HN & <- & HO)%ExpPrem_inv. by exists A0, N0, O0. Qed.

  Lemma census_at t Θ G Ω e τ Ω' : TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    ∀ l, l ∈ ac_N Ω' → l ∈ ac_N Ω ∨ loc_atom l ∈ ab e.
  Proof. intros Hv Hcc Hc. pose proof (pending_census (FD := FD) t Hv Hcc) as H. rewrite Hc in H. exact H. Qed.

  Theorem bound_not_pending t : TValid DD FD t → ClauseComplete t → BNP (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    assert (IHk : ∀ i k, ks !! i = Some k → BNP (tconcl k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|
        by eapply ClauseComplete_child]. }
    assert (Hvk : ∀ i k, ks !! i = Some k → TValid DD FD k) by (intros i k Hk; by eapply TValid_child).
    assert (Hcck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros i k Hk; by eapply ClauseComplete_child).
    unfold tconcl. simpl.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - destruct j as [Θ G Ω e τ Ω']. apply adequacy_Var in Hv as [Hr _]. destruct G as [Γ Σ C]. simpl in Hr.
      destruct e as [[x|l]| | | | | |]; try done. intros _ l _ Ha. simpl in Ha. set_solver.
    - destruct j as [Θ G Ω e τ Ω']. apply adequacy_ConcLoc in Hv as [Hr _]. destruct G as [Γ Σ C]. simpl in Hr.
      destruct e as [[x|l']| | | | | |]; try done. intros _ l _ Ha. simpl in Ha. set_solver.
    - destruct Hs as (ts & xs & ef & Θ & G & Ω & fn & locs & args & t & Ω' & ->). intros _ l _ Ha. simpl in Ha. set_solver.
    - destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l0 & args & t & Ω' & ->). intros _ l _ Ha. simpl in Ha. set_solver.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      intros Hnd l Hl. rewrite ab_let in Hnd |- *. apply NoDup_app in Hnd as (Hnd1 & Hdis & Hnd2).
      pose proof (prem_census _ _ _ _ _ _ _ _ _ H1 (pending_census (FD := FD) k1 Hv1 (Hcck 1 k1 eq_refl)))
        as (N1 & <- & HC1).
      intros [Ha|Ha]%elem_of_app.
      + destruct (HC1 l Hl) as [Hm|Ha2]; [|by apply (Hdis _ Ha Ha2)].
        apply (prem_bnp _ _ _ _ _ _ _ _ _ H0 (IHk 0 k0 eq_refl) Hnd1 l Hm Ha).
      + apply (prem_bnp _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 eq_refl) Hnd2 l Hl Ha).
    - (* T-Pattern: a binder atom is fresh for the input *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk' & Hp). destruct Hr as (_ & Hfr & _).
      intros Hnd l Hl. rewrite abp_clause in Hnd |- *. apply NoDup_app in Hnd as (_ & Hdis & Hnd2).
      pose proof (prem_census _ _ _ _ _ _ _ _ _ Hp (pending_census (FD := FD) k Hvk' (Hcck 0 k eq_refl)))
        as (N0 & <- & HC).
      intros [Ha|Ha]%elem_of_app.
      + destruct (HC l Hl) as [Hn|Ha2]; [|by apply (Hdis _ Ha Ha2)].
        apply elem_of_list_fmap in Ha as (b & Hbl & Hb). apply elem_of_list_lookup_1 in Hb as (i & Hb).
        destruct (Hfr i b Hb) as (_ & _ & _ & _ & HfN & _). by apply (fresh_notin _ _ l HfN).
      + apply (prem_bnp _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) Hnd2 l Hl Ha).
    - (* T-Case: the clause binding the atom concludes at the shared output *)
      destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & _ & Hks).
      intros Hnd l Hl Ha. rewrite ab_case in Ha.
      apply elem_of_list_join in Ha as (ap & Ha & Hin). apply elem_of_list_In, in_map_iff in Hin as (p & <- & Hp).
      apply elem_of_list_In, elem_of_list_lookup_1 in Hp as (i & Hp).
      destruct (lookup_lt_is_Some_2 ks (S i)) as [k Hk]; [apply lookup_lt_Some in Hp; lia|].
      destruct (Hks i p k Hp Hk) as (_ & H1).
      apply (prem_bnp_pat _ _ _ _ _ _ _ _ _ _ H1 (IHk (S i) k Hk) (abp_case_NoDup v pats i p Hp Hnd) l Hl Ha).
    - (* T-LetLoc-Start: the seeded family, its root refused *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & R0 & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk' & Hp). destruct Hr as (Hpos & _ & HΘ & Hfr & HlN' & _).
      destruct (letloc_cont _ _ _ _ _ _ _ _ _ Hp) as (A0 & N0 & O0 & Hc & _ & HN0 & (_ & HO & _)).
      intros Hnd l Hl. rewrite ab_letloc in Hnd |- *. apply NoDup_cons in Hnd as [Hl0 Hnd'].
      intros [Ha|Ha]%elem_of_cons; [|by apply (prem_bnp _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) Hnd' l Hl Ha)].
      simpl in HO, HlN'. rewrite HO in Hl, HlN'.
      destruct (census_at k _ _ _ _ _ _ Hvk' (Hcck 0 k eq_refl) Hc l Hl) as [Hn|Ha2]; [|by rewrite Ha in Ha2].
      destruct Hfr as (_ & _ & _ & _ & HfN & _).
      apply HN0 in Hn as [Hn|(π & (τ' & HΘ' & Hπ) & ->)]; [by apply (fresh_notin _ N l HfN)|].
      rewrite HΘ in HΘ'. injection HΘ' as <-.
      assert (Hfc : FamClosed (DD := DD) (loc_atom l0) R0 τ [] (ac_N O0)).
      { apply (FC_exp (loc_atom l0) R0 τ [] k Θ _ _ e t O0 Hvk' (Hcck 0 k eq_refl) Hc HΘ Hl0).
        intros p q (Hpr & _ & Hpo) _ _ Hn _. apply Hn, HN0. right. exists (pos_path p).
        split; [by exists τ|]. destruct p as [r pp]. simpl in *. by subst r. }
      apply (Hfc (MkPos R0 []) (MkPos R0 π)); [split_and!; [done|by exists []|constructor]|
        split_and!; [done|by exists π|done]|by exists π| |done].
      destruct l0 as [a0 ρ0]. simpl in Hpos. subst ρ0. done.
    - (* T-LetLoc-Advance-Tags: the descendant family less a closed subtree *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l0 & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk' & Hp). destruct Hr as (_ & _ & _ & _ & _ & _ & Hfr & HlN' & _).
      destruct (letloc_cont _ _ _ _ _ _ _ _ _ Hp) as (A0 & N0 & O0 & Hc & _ & HN0 & (_ & HO & _)).
      intros Hnd l Hl. rewrite ab_letloc in Hnd |- *. apply NoDup_cons in Hnd as [Hl0 Hnd'].
      intros [Ha|Ha]%elem_of_cons; [|by apply (prem_bnp _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) Hnd' l Hl Ha)].
      simpl in HO, HlN'. rewrite HO in Hl, HlN'.
      destruct (census_at k _ _ _ _ _ _ Hvk' (Hcck 0 k eq_refl) Hc l Hl) as [Hn|Ha2]; [|by rewrite Ha in Ha2].
      destruct Hfr as (_ & _ & _ & _ & HfN & _).
      apply HN0 in Hn as [[Hn|(q & (τR & HR & (τ1 & πc & Ht & Hpo & ->)) & ->)] _];
        [by apply (fresh_notin _ N l HfN)|].
      set (ρ := loc_pos l0) in *.
      assert (Hfc : FamClosed (DD := DD) (loc_atom l0) (pos_region ρ) τR (pos_path ρ) (ac_N O0)).
      { apply (FC_exp (loc_atom l0) (pos_region ρ) τR (pos_path ρ) k Θ _ _ e t O0 Hvk' (Hcck 0 k eq_refl) Hc HR Hl0).
        intros p q Hpm Hqm Hpq Hn Hq. apply HN0 in Hq as [_ Hqs]. apply Hn, HN0. split.
        - right. exists (pos_path p). destruct Hpm as (Hpr & (π' & Hpp) & Hpo').
          split; [|destruct p as [r pp]; simpl in *; by subst r].
          exists τR. split; [done|]. rewrite Hpp in Hpo'. apply PathOf_app_inv in Hpo' as (τ0 & Ht0 & Hp0).
          by exists τ0, π'.
        - intros (κ & π' & Hpa & HK & He). injection He as HL0 Hpe. apply Hqs.
          destruct (tags_sub_closed (loc_atom l0) L0 _ τR (pos_path ρ) Θ ρ K HR p q Hpm Hqm Hpq
            (conj HL0 (ex_intro _ κ (ex_intro _ π' (conj Hpa (conj HK Hpe))))))
            as (HL0' & κ' & π'' & Hpa' & HK' & ->).
          exists κ', π''. split_and!; [done|done|by rewrite HL0']. }
      apply (Hfc ρ (MkPos (pos_region ρ) (pos_path ρ ++ πc)));
        [split_and!; [done|by exists []; rewrite app_nil_r|by eapply TypeAt_PathOf]|
         split_and!; [done|by exists πc|by eapply PathOf_app]|by exists πc| |done].
      subst ρ. by destruct l0.
    - (* T-LetLoc-Advance-Field: the bound location alone *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk' & Hp).
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & Hfr & HlN' & _).
      destruct (letloc_cont _ _ _ _ _ _ _ _ _ Hp) as (A0 & N0 & O0 & Hc & _ & <- & (_ & HO & _)).
      intros Hnd l Hl. rewrite ab_letloc in Hnd |- *. apply NoDup_cons in Hnd as [Hl0 Hnd'].
      intros [Ha|Ha]%elem_of_cons; [|by apply (prem_bnp _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) Hnd' l Hl Ha)].
      simpl in HO, HlN'. rewrite HO in Hl, HlN'.
      destruct (census_at k _ _ _ _ _ _ Hvk' (Hcck 0 k eq_refl) Hc l Hl) as [Hn|Ha2]; [|by rewrite Ha in Ha2].
      destruct Hfr as (_ & _ & _ & _ & HfN & _).
      apply elem_of_union in Hn as [Hn| ->%elem_of_singleton]; [by apply (fresh_notin _ N l HfN)|done].
    - (* T-LetLoc-After: the descendant family *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l0 & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk' & Hp).
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & Hfr & HlN' & _).
      destruct (letloc_cont _ _ _ _ _ _ _ _ _ Hp) as (A0 & N0 & O0 & Hc & _ & HN0 & (_ & HO & _)).
      intros Hnd l Hl. rewrite ab_letloc in Hnd |- *. apply NoDup_cons in Hnd as [Hl0 Hnd'].
      intros [Ha|Ha]%elem_of_cons; [|by apply (prem_bnp _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) Hnd' l Hl Ha)].
      simpl in HO, HlN'. rewrite HO in Hl, HlN'.
      destruct (census_at k _ _ _ _ _ _ Hvk' (Hcck 0 k eq_refl) Hc l Hl) as [Hn|Ha2]; [|by rewrite Ha in Ha2].
      destruct Hfr as (_ & _ & _ & _ & HfN & _).
      apply HN0 in Hn as [Hn|(q & (τR & HR & (τ1 & πc & Ht & Hpo & ->)) & ->)]; [by apply (fresh_notin _ N l HfN)|].
      set (ρ := loc_pos l0) in *.
      assert (Hfc : FamClosed (DD := DD) (loc_atom l0) (pos_region ρ) τR (pos_path ρ) (ac_N O0)).
      { apply (FC_exp (loc_atom l0) (pos_region ρ) τR (pos_path ρ) k Θ _ _ e t O0 Hvk' (Hcck 0 k eq_refl) Hc HR Hl0).
        intros p q Hpm _ _ Hn _. apply Hn, HN0. right. exists (pos_path p). destruct Hpm as (Hpr & (π' & Hpp) & Hpo').
        split; [|destruct p as [r pp]; simpl in *; by subst r].
        exists τR. split; [done|]. rewrite Hpp in Hpo'. apply PathOf_app_inv in Hpo' as (τ0 & Ht0 & Hp0).
        by exists τ0, π'. }
      apply (Hfc ρ (MkPos (pos_region ρ) (pos_path ρ ++ πc)));
        [split_and!; [done|by exists []; rewrite app_nil_r|by eapply TypeAt_PathOf]|
         split_and!; [done|by exists πc|by eapply PathOf_app]|by exists πc| |done].
      subst ρ. by destruct l0.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (_ & k & -> & _ & Hp).
      apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & _ & _ & _ & _ & (_ & HO & _)).
      pose proof (IHk 0 k eq_refl) as HB. rewrite Hc in HB. simpl in HB, HO |- *. subst N'.
      exact HB.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End bnp.

(** ** The declaration body's output pending set is empty *)

Section body.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma BNP_exp t Θ G Ω e τ Ω' : TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    NoDup (ab e) → ∀ l, l ∈ ac_N Ω' → loc_atom l ∉ ab e.
  Proof. intros Hv Hcc Hc. pose proof (bound_not_pending (FD := FD) t Hv Hcc) as H. rewrite Hc in H. exact H. Qed.

  (** lem:preservation-ap's [N_b' = ∅], at the actual T-FunctionDef node:
      its rule datum [N_b'] is empty, and its one child, the body
      derivation, is valid and clause-complete at the six components
      T-FunctionDef builds, its outputs [A_b] (up to pointwise equality),
      [∅] and [{L^R}]. *)
  Theorem fun_body_pending_empty Θ fd Nb ks :
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
    NoDup (ab (fd_body fd)) →
    let res := lty_loc (sch_res (fd_scheme fd)) in
    let R := pos_region (loc_pos res) in let L := loc_atom res in
    Nb = ∅ ∧ ∃ k, ks = [k] ∧ TValid DD FD k ∧ ClauseComplete k ∧
      ∃ A0 N0 Oc, tconcl k = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) (fd_body fd) (sch_res (fd_scheme fd)) Oc) ∧
        StartedOnly DD Θ R L A0 ∧ SeedSet DD Θ R L N0 ∧
        StartedOnly DD Θ R L (ac_A Oc) ∧ AEnvEq (ac_A Oc) A0 ∧ ac_N Oc = ∅ ∧ ac_U Oc = {[res]}.
  Proof.
    intros Hv Hcc Hnd res R L. pose proof Hv as Hv'.
    apply adequacy_FunDef in Hv' as (Hr & k & -> & Hvk & Hp). destruct Hr as (_ & _ & _ & _ & _ & Hdisch).
    apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & Oc & Hc & <- & HA0 & HN0 & <- & (HAo & HNo & HUo)).
    assert (Hcck : ClauseComplete k) by (by eapply (ClauseComplete_child _ _ 0)).
    assert (HNb : Nb = ∅).
    { apply set_eq. intros x. split; [|set_solver]. intros Hx. exfalso. rewrite <-HNo in Hx.
      destruct (census_at (FD := FD) k _ _ _ _ _ _ Hvk Hcck Hc x Hx) as [Hn|Ha].
      - apply (Hdisch x); [by rewrite <-HNo|]. by apply HN0.
      - by apply (BNP_exp k _ _ _ _ _ _ Hvk Hcck Hc Hnd x Hx). }
    split; [done|]. exists k. split_and!; [done|done|done|]. exists A0, N0, Oc. split_and!; try done.
    - destruct HA0 as (τR & HR & HA0). destruct HAo as (τR' & HR' & HAo). rewrite HR in HR'. injection HR' as <-.
      rewrite HAo, HA0. done.
    - by rewrite HNo.
  Qed.
End body.
