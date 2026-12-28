(** * The runtime map and store across D-LetLoc-Advance-Tags

    Lean [Results/StoreTags.lean] ([tags_mres_new], [tags_mres_intro],
    [Cursor.proj_tagNext_ne], [StoreWF.tags]) and the tags item of
    [Results/AllocPosStep.lean] ([lem_allocpos_step]). TeX: the paragraphs
    "Formation" through "The remaining items beneath R.π" of
    lem:preservation-lt's proof, and lem:allocpos-step, item allocstep:tags.

    D-LetLoc-Advance-Tags at [ρ = R.π], argument [L'^ρ] (the allocation
    entry there, pending), constructor [K], chain root [L_0], fresh atom
    [L_f], [c = M(L'^ρ)]: [M'' = M[L_f^ρ ↦ tagNext(c)]]; [S], [Θ], [Σ] and
    [U] do not move. The components become [C[L_f^ρ ↦ advanceTags L'^ρ K]],
    the descendant override [A''] of [A] at [Desc(R, π)] (up to [AEnvEq];
    other positions of [R] and other regions keep their entries), and
    [N''], [N] with [L_f]'s family beneath [ρ], less the rule's [N_r] (by
    membership).

    - Resolutions ([tags_mres_*]): a resolution on [L_f] is the projection
      of [tagNext(c)] along a path [π_c] of [τ_p = typeAt(τ_R, π)], at
      [ρ.π_c]; every resolution on another atom is [M]'s. The root index
      moves ([tags_root_idx]: [tagNext(c)(ε) = c(ε) + 1]); every non-empty
      projection is [c]'s ([tags_proj_ne]). The two are kept apart
      throughout.
    - lem:allocpos-step, item tags ([lem_allocpos_step_tags]): the
      allocated positions do not move, the new key's cone being [L'^ρ]'s
      already. No formation is used. The write log carries over
      ([tags_wlog]).
    - Formation ([tags_mwf]): [tagNext(c)] is a cursor of [τ_p].
    - The fourteen clauses ([storewf_tags]), one lemma each, at the
      concrete override [A0] ([a_desc] itself), then moved to [A''] by
      [StoreWF_proper]. Off the family's positions [ρ.π_c] every clause
      reads [M], [N], [A] and [C] as before. At [ρ] the members are [N]'s
      and [L_f^ρ]; the input clauses read at the input entry [L'^ρ] bound
      every old member by [c] (entry-max, member-front), and [tagNext(c)]
      stands one above [c] at [ε] and equal to it elsewhere. Strictly
      beneath [ρ] the only member of [N''] is [L_f]'s (the occupancy
      premise and [N_r]), and the two bound hypotheses answer: the family
      frontier puts every non-empty projection of [c] above the store's
      mark there, and the advance claim bound compares each consumable end
      with [c]. Member-front exhibits its boundary and frontier
      (the new entry is pending, [Front_pending]) and shows the inequality
      at every witness; no frontier totality is used.

    Hypotheses of [storewf_tags]: the location map's formation, the old
    store well-formedness, the rule's entry, pendency, type, occupancy and
    argument binding, the descendant override, the six freshness
    conditions on [L_f], [L_0 ≠ L_f], [N''] by membership, and the two
    bounds derived at the root (lem:family-frontier,
    lem:advance-claim-below parts 1 and 3). Neither [⊢data] nor the write
    log is used, and neither is a hypothesis. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax Names
  Decide Envs Results.Envs Resolve Results.Resolve StoreView Traversal Results.VWFMeta Typing Chains Results.Chains
  Alloc Results.Alloc StoreWF Results.StoreWF Results.AllocPosCone Results.MapFresh.

(** ** The tag advance *)

(** The root index moves by one ... *)
Lemma tags_root_idx c : cur_idx (tag_next c) = S (cur_idx c).
Proof. done. Qed.

(** ... and every non-empty projection is [c]'s. *)
Lemma tags_proj_ne c πc : πc ≠ [] → proj (tag_next c) πc = proj c πc.
Proof. destruct πc as [|κ π]; [done|]. intros _. apply proj_tag_next_cons. Qed.

Lemma root_at_tag_next_ne c π : π ≠ [] → root_at (tag_next c) π = root_at c π.
Proof. intros Hne. apply root_at_proj. by apply tags_proj_ne. Qed.

(** [c(π) ≤ tagNext(c)(π)], both defined where either is. *)
Lemma root_at_tag_next_le c π k : root_at c π = Some k → ∃ k', root_at (tag_next c) π = Some k' ∧ k ≤ k'.
Proof. exact (CurLe_at _ _ _ _ (CurLe_tag_next c)). Qed.

Lemma root_at_tag_next_ge c π k : root_at (tag_next c) π = Some k → ∃ k', root_at c π = Some k' ∧ k' ≤ k.
Proof.
  destruct π as [|κ π].
  - intros [= <-]. exists (cur_idx c). split; [done|lia].
  - intros Hk. exists k. split; [|lia]. by rewrite <-(root_at_tag_next_ne c (κ :: π)).
Qed.

(** ** Resolutions, allocated positions, the write log, formation *)

Section tags.
  Context {DD : Decls} {Θ : Theta}.

  (** Projecting a resolution along a path of its position's type resolves
      the descendant; no formation is read. *)
  Lemma MRes_extend_path M L ρ c τ π2 c2 :
    MRes DD Θ M (MkLoc L ρ) c → TyAt DD Θ ρ τ → PathOf DD τ π2 → proj c π2 = Some c2 →
    MRes DD Θ M (MkLoc L (pos_extend ρ π2)) c2.
  Proof.
    intros (π0 & π1 & τR & τ0 & d & Hd & Hp & HΘ & Ht & Hpo & Hc) (τR' & HΘ' & Ht') Hp2 Hc2. simpl in *.
    rewrite HΘ in HΘ'. injection HΘ' as <-. exists π0, (π1 ++ π2), τR, τ0, d. simpl. split_and!; try done.
    - by rewrite Hp, app_assoc.
    - rewrite Hp in Ht'. destruct (TypeAt_app_inv _ _ _ _ Ht') as (τ0' & H0 & H1).
      rewrite (TypeAt_functional _ _ _ _ H0 Ht) in H1. by eapply PathOf_app.
    - by rewrite proj_app, Hc.
  Qed.

  Lemma pos_extend_inj ρ π1 π2 : pos_extend ρ π1 = pos_extend ρ π2 → π1 = π2.
  Proof. intros H%(f_equal pos_path). simpl in H. by apply app_inv_head in H. Qed.

  (** A resolution on the fresh atom: the projection of [tagNext(c)] along
      a path of [τ_p], below [ρ]. *)
  Theorem tags_mres_new M Lf ρ τp c q c' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp →
    MRes DD Θ (<[MkLoc Lf ρ := tag_next c]> M) (MkLoc Lf q) c' ↔
    ∃ πc, q = pos_extend ρ πc ∧ PathOf DD τp πc ∧ proj (tag_next c) πc = Some c'.
  Proof.
    intros HM (τR & HR & Ht). pose proof (MRes_insert_new (DD := DD) (Θ := Θ) M (MkLoc Lf ρ) (tag_next c) q c'
      (AtomFresh_names M Lf HM)) as E. simpl in E. rewrite E. split.
    - intros (Hr & π1 & τR' & τ0 & Hp & HΘ & Ht' & Hpo & Hc). rewrite HR in HΘ. injection HΘ as <-.
      rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hpo. exists π1. split_and!; [|done|done].
      destruct q as [qr qp]. unfold pos_extend. simpl in *. by subst.
    - intros (πc & -> & Hpo & Hc). split; [done|]. exists πc, τR, τp. by split_and!.
  Qed.

  Lemma tags_mres_at M Lf ρ τp c πc c' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp →
    MRes DD Θ (<[MkLoc Lf ρ := tag_next c]> M) (MkLoc Lf (pos_extend ρ πc)) c' ↔
    PathOf DD τp πc ∧ proj (tag_next c) πc = Some c'.
  Proof.
    intros HM HT. rewrite (tags_mres_new M Lf ρ τp c _ c' HM HT). split.
    - intros (πc' & Heq & Hp & Hc). apply pos_extend_inj in Heq as ->. done.
    - intros [Hp Hc]. by exists πc.
  Qed.

  (** The new key resolves to [tagNext(c)] ... *)
  Theorem tags_mres_root M Lf ρ τp c :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp → MRes DD Θ (<[MkLoc Lf ρ := tag_next c]> M) (MkLoc Lf ρ) (tag_next c).
  Proof.
    intros HM HT. pose proof (proj2 (tags_mres_at M Lf ρ τp c [] (tag_next c) HM HT) (conj (PathOf_nil _ _) eq_refl)) as H.
    by rewrite pos_extend_nil in H.
  Qed.

  (** ... and each strict descendant to [c]'s own projection. *)
  Theorem tags_mres_desc M Lf ρ τp c πc c' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp → πc ≠ [] → PathOf DD τp πc → proj c πc = Some c' →
    MRes DD Θ (<[MkLoc Lf ρ := tag_next c]> M) (MkLoc Lf (pos_extend ρ πc)) c'.
  Proof. intros HM HT Hne Hp Hc. apply (tags_mres_at M Lf ρ τp c πc c' HM HT). by rewrite tags_proj_ne. Qed.

  (** Every resolution on another atom is [M]'s. *)
  Theorem tags_mres_old M Lf ρ c l c' :
    loc_atom l ≠ Lf → MRes DD Θ (<[MkLoc Lf ρ := tag_next c]> M) l c' ↔ MRes DD Θ M l c'.
  Proof. intros Hl. by apply (MRes_off (λ a, a = Lf) M); [apply MAgreeOff_insert|]. Qed.

  (** lem:allocpos-step, item allocstep:tags: the allocated positions do
      not move. A new resolution at [ρ.π_c] projects [tagNext(c)], so [c]
      projects there too ([c] itself at [ε]), and [L'] resolves it. *)
  Theorem lem_allocpos_step_tags M Lf L' ρ τp c ρ' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp → MRes DD Θ M (MkLoc L' ρ) c →
    AllocPos DD Θ (<[MkLoc Lf ρ := tag_next c]> M) ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros HM HT Hc. split; [|apply AllocPos_insert_mono, AtomFresh_names, HM].
    intros (Lx & c' & Hm). destruct (decide (Lx = Lf)) as [->|HL].
    - apply (tags_mres_new M Lf ρ τp c ρ' c' HM HT) in Hm as (πc & -> & Hp & Hc').
      destruct πc as [|κ π'].
      + exists L', c. by rewrite pos_extend_nil.
      + exists L', c'. apply (MRes_extend_path M L' ρ c τp); [done|done|done|by rewrite <-proj_tag_next_cons].
    - exists Lx, c'. by rewrite <-(tags_mres_old M Lf ρ c (MkLoc Lx ρ') c' HL).
  Qed.

  (** Hence the write log carries over. *)
  Theorem tags_wlog M S Lf ρ c :
    NAtom Lf ∉ menv_names M → WLog (AllocPos DD Θ M) S → WLog (AllocPos DD Θ (<[MkLoc Lf ρ := tag_next c]> M)) S.
  Proof. intros HM. exact (WLog_insert M (MkLoc Lf ρ) (tag_next c) S (AtomFresh_names M Lf HM)). Qed.

  (** Formation: [c] is a cursor of [τ_p], and so is [tagNext(c)]. *)
  Theorem tags_mwf M Lf L' ρ τp c :
    MWF DD Θ M → TyAt DD Θ ρ τp → MRes DD Θ M (MkLoc L' ρ) c → NAtom Lf ∉ menv_names M →
    MWF DD Θ (<[MkLoc Lf ρ := tag_next c]> M).
  Proof.
    intros Hwf (τR & HR & Ht) Hc HM. destruct (MRes_typed M _ c (proj1 Hwf) Hc) as (τR' & τ' & HR' & Ht' & Hcur).
    simpl in *. rewrite HR in HR'. injection HR' as <-. rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hcur.
    destruct ρ as [R π].
    exact (MWF_extend M Lf R π (tag_next c) τR τp Hwf (AtomFresh_names M Lf HM) HR Ht (tag_next_IsCursor _ _ Hcur)).
  Qed.
End tags.

(** ** A constraint environment extended by one non-field entry *)

(** [C'] adds at a fresh key an entry that is not an [advanceField] form:
    field predecessors, field chains, field links and chain roots are
    [C]'s. *)
Section ctags.
  Context (C : CEnv) (k : Loc) (le : LocExpr) (Hk : C !! k = None)
    (Hle : ∀ l K j t, le ≠ LAdvField l K j t).

  Local Notation C' := (<[k := le]> C).

  Lemma ctags_old l le' : C !! l = Some le' → C' !! l = Some le'.
  Proof. intros Hl. rewrite lookup_insert_ne; [done|]. intros <-. by rewrite Hk in Hl. Qed.

  Lemma ctags_field l l' K j t : C' !! l = Some (LAdvField l' K j t) ↔ C !! l = Some (LAdvField l' K j t).
  Proof.
    split; [|apply ctags_old]. intros [[_ E]|[_ H]]%lookup_insert_Some; [|done]. exfalso. by apply (Hle l' K j t).
  Qed.

  Lemma FieldPred_ctags a b : FieldPred C' a b ↔ FieldPred C a b.
  Proof. unfold FieldPred. by setoid_rewrite ctags_field. Qed.

  Lemma FieldPosChain_ctags ρ ls : FieldPosChain C' ρ ls ↔ FieldPosChain C ρ ls.
  Proof.
    unfold FieldPosChain, PosChain. split; intros [(Hne & Hf & _) Hl]; split_and!; try done; intros i a b Ha Hb.
    - apply FieldPred_Pred, FieldPred_ctags. by apply (Hl i).
    - apply FieldPred_ctags. by apply (Hl i).
    - apply FieldPred_Pred, FieldPred_ctags. by apply (Hl i).
    - apply FieldPred_ctags. by apply (Hl i).
  Qed.

  Lemma FieldJoined_ctags ρ x y : FieldJoined C' ρ x y ↔ FieldJoined C ρ x y.
  Proof. unfold FieldJoined. by setoid_rewrite FieldPosChain_ctags. Qed.

  Lemma InFieldLinks_ctags l : InFieldLinks C' l ↔ InFieldLinks C l.
  Proof. unfold InFieldLinks. by setoid_rewrite ctags_field. Qed.

  Lemma ChainRoot_ctags l r : ChainRoot C' l r ↔ ChainRoot C l r.
  Proof.
    split; induction 1 as [l Hn|l l' K j t r Hl Hp _ IH].
    - apply CR_base. by rewrite <-InFieldLinks_ctags.
    - apply (CR_step _ l l' K j t r); [by apply ctags_field|done|done].
    - apply CR_base. by rewrite InFieldLinks_ctags.
    - apply (CR_step _ l l' K j t r); [by apply ctags_field|done|done].
  Qed.
End ctags.

(** A field chain with distinct ends has a link leaving its head and one
    arriving at its last entry. *)
Lemma FieldPosChain_end_links C ρ ls l0 lk :
  FieldPosChain C ρ ls → head ls = Some l0 → last ls = Some lk → l0 ≠ lk →
  (∃ b, FieldPred C l0 b) ∧ (∃ a, FieldPred C a lk).
Proof.
  intros [_ Hl] H0 Hk Hne. rewrite head_lookup in H0. rewrite last_lookup in Hk.
  destruct ls as [|x [|y t]]; [done|simpl in H0, Hk; congruence|]. split.
  - exists y. by apply (Hl 0).
  - destruct (lookup_lt_is_Some_2 (x :: y :: t) (length t)) as [a Ha]; [simpl; lia|].
    exists a. by apply (Hl (length t)).
Qed.

(** ** The fourteen clauses *)

Section clauses.
  Context {DD : Decls} {Θ : Theta}.
  Context (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store)
    (L' L0 Lf : Atom) (K : Con) (ρ : Pos) (τR τp : Ty) (c : cursor) (A0 : AEnv) (N'' : LocSet).
  Context (HMwf : MWF DD Θ M) (HR : Θ !! pos_region ρ = Some τR) (Hτp : TypeAt DD τR (pos_path ρ) τp)
    (HAo : ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ))) (HL'N : MkLoc L' ρ ∈ N) (Hc : MRes DD Θ M (MkLoc L' ρ) c)
    (Hocc : ∀ κ π' Lx, PathsAt DD Θ ρ (κ :: π') → MkLoc Lx (pos_extend ρ (κ :: π')) ∈ N → Lx = L0 ∧ kcon κ ≠ K)
    (HA0 : a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf = Some A0)
    (HM : NAtom Lf ∉ menv_names M) (HΣ : NAtom Lf ∉ locset_names Σ) (HC : NAtom Lf ∉ cenv_names C)
    (HA : ¬ AEnvOcc A (NAtom Lf)) (HN : NAtom Lf ∉ locset_names N) (HU : NAtom Lf ∉ locset_names U)
    (HL0 : L0 ≠ Lf)
    (HN'' : ∀ x, x ∈ N'' ↔
       (x ∈ N ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc Lf (MkPos (pos_region ρ) q)) ∧
       ¬ ∃ κ π', PathsAt DD Θ ρ (κ :: π') ∧ kcon κ ≠ K ∧ x = MkLoc L0 (pos_extend ρ (κ :: π')))
    (Hff : ∀ πc, PathOf DD τp πc → πc ≠ [] →
       ∃ k, root_at c πc = Some k ∧ (Z.of_nat k > max_idx S (pos_extend ρ πc))%Z)
    (Hacb : ∀ πd Lu, PathOf DD τp πd → πd ≠ [] → MkLoc Lu (pos_extend ρ πd) ∈ U →
       ∃ κ, πd = [κ] ∧ ∀ ce τκ πe, EndOf DD Θ S M (MkLoc Lu (pos_extend ρ πd)) ce →
         TypeAt DD τp πd τκ → PathOf DD τκ πe →
         ∃ a b, root_at ce πe = Some a ∧ root_at c (πd ++ πe) = Some b ∧ a ≤ b)
    (Hawf : AllocWF DD Θ S M A N) (Hemax : EntryMax DD Θ A M N) (Hmf : MemberFront DD Θ S A M N U)
    (Hcent : ChainsEntry DD Θ C A N) (Hwalk : ClaimsWalk DD Θ S M U).

  Local Notation M'' := (<[MkLoc Lf ρ := tag_next c]> M).
  Local Notation C'' := (<[MkLoc Lf ρ := LAdvTags (MkLoc L' ρ) K]> C).

  (** *** Readings at the new state *)

  Lemma tt_ρ : MkPos (pos_region ρ) (pos_path ρ) = ρ.
  Proof. by destruct ρ. Qed.

  Lemma tt_tyat : TyAt DD Θ ρ τp.
  Proof. by exists τR. Qed.

  Lemma tt_agree : MAgreeOff (λ a, a = Lf) M M''.
  Proof. by apply MAgreeOff_insert. Qed.

  Lemma tt_old l : loc_atom l ≠ Lf → ∀ c', MRes DD Θ M'' l c' ↔ MRes DD Θ M l c'.
  Proof. exact (MRes_off _ _ _ tt_agree l). Qed.

  Lemma tt_mwf : MWF DD Θ M''.
  Proof. exact (tags_mwf M Lf L' ρ τp c HMwf tt_tyat Hc HM). Qed.

  Lemma tt_fun l c1 c2 : MRes DD Θ M'' l c1 → MRes DD Θ M'' l c2 → c1 = c2.
  Proof. exact (MRes_functional _ _ _ _ (proj2 tt_mwf)). Qed.

  Lemma tt_fun_old l c1 c2 : MRes DD Θ M l c1 → MRes DD Θ M l c2 → c1 = c2.
  Proof. exact (MRes_functional _ _ _ _ (proj2 HMwf)). Qed.

  Lemma tt_new_loc l c' : loc_atom l = Lf →
    MRes DD Θ M'' l c' ↔ ∃ πc, loc_pos l = pos_extend ρ πc ∧ PathOf DD τp πc ∧ proj (tag_next c) πc = Some c'.
  Proof. destruct l as [La q]. simpl. intros ->. exact (tags_mres_new M Lf ρ τp c q c' HM tt_tyat). Qed.

  Lemma tt_at πc c' : MRes DD Θ M'' (MkLoc Lf (pos_extend ρ πc)) c' ↔ PathOf DD τp πc ∧ proj (tag_next c) πc = Some c'.
  Proof. exact (tags_mres_at M Lf ρ τp c πc c' HM tt_tyat). Qed.

  Lemma tt_root : MRes DD Θ M'' (MkLoc Lf ρ) (tag_next c).
  Proof. exact (tags_mres_root M Lf ρ τp c HM tt_tyat). Qed.

  Lemma tt_cursor : IsCursor DD τp c.
  Proof.
    destruct (MRes_typed M _ c (proj1 HMwf) Hc) as (τR' & τ' & HR' & Ht' & Hcur). simpl in *.
    rewrite HR in HR'. injection HR' as <-. by rewrite (TypeAt_functional _ _ _ _ Ht' Hτp) in Hcur.
  Qed.

  Lemma tt_proj πc : PathOf DD τp πc →
    ∃ c', proj (tag_next c) πc = Some c' ∧ MRes DD Θ M'' (MkLoc Lf (pos_extend ρ πc)) c'.
  Proof.
    intros Hp. destruct (proj2 (proj_defined_iff _ _ πc (tag_next_IsCursor _ _ tt_cursor)) Hp) as [c' Hc'].
    exists c'. split; [done|]. by apply tt_at.
  Qed.

  Lemma tt_L' : L' ≠ Lf.
  Proof. exact (aenv_fresh_observe DD Θ A Lf _ _ _ HA HAo). Qed.

  Lemma tt_ne_root κ π' : pos_extend ρ (κ :: π') ≠ ρ.
  Proof. intros H. rewrite <-(pos_extend_nil ρ) in H at 2. apply pos_extend_inj in H. discriminate. Qed.

  Lemma tt_tyat_below πc τ : TyAt DD Θ (pos_extend ρ πc) τ → TypeAt DD τp πc τ.
  Proof.
    intros (τR' & HR' & Ht). simpl in HR', Ht. rewrite HR in HR'. injection HR' as <-.
    destruct (TypeAt_app_inv _ _ _ _ Ht) as (τ0 & H0 & H1). by rewrite (TypeAt_functional _ _ _ _ H0 Hτp) in H1.
  Qed.

  Lemma tt_tyat_fam πc τ : TypeAt DD τp πc τ → TyAt DD Θ (pos_extend ρ πc) τ.
  Proof. intros Ht. exists τR. split; [done|]. simpl. by apply (TypeAt_app _ _ τp). Qed.

  (** awf:above-mark of the input at its entry [L'^ρ]: [c(ε) > MaxIdx(ρ)]. *)
  Lemma tt_hi : (Z.of_nat (cur_idx c) > max_idx S ρ)%Z.
  Proof.
    destruct (proj2 Hawf _ _ _ HAo) as (c0 & τ0 & Hc0 & _ & _ & Hpd). rewrite (tt_fun_old _ _ _ Hc0 Hc) in Hpd.
    specialize (Hpd HL'N). unfold EntryPending in Hpd. by rewrite tt_ρ in Hpd.
  Qed.

  Lemma tt_written_root i : i ∈ written_at S ρ → i < cur_idx c.
  Proof. intros Hi. pose proof (max_idx_upper S ρ i Hi). pose proof tt_hi. lia. Qed.

  (** Every resolution of the family stands above the store's mark at its
      position: at [ε] by [tagNext(c)(ε) = c(ε) + 1], beneath by the
      family frontier. *)
  Lemma tt_above πc c' : PathOf DD τp πc → proj (tag_next c) πc = Some c' →
    (Z.of_nat (cur_idx c') > max_idx S (pos_extend ρ πc))%Z.
  Proof.
    destruct πc as [|κ π'].
    - intros _ [= <-]. rewrite pos_extend_nil, tags_root_idx. pose proof tt_hi. lia.
    - intros Hp Hc'. rewrite proj_tag_next_cons in Hc'. destruct (Hff _ Hp ltac:(discriminate)) as (k & Hk & Hgt).
      unfold root_at in Hk. rewrite Hc' in Hk. simpl in Hk. by injection Hk as ->.
  Qed.

  Lemma tt_unwritten πc c' : PathOf DD τp πc → proj (tag_next c) πc = Some c' →
    cur_idx c' ∉ written_at S (pos_extend ρ πc).
  Proof. intros Hp Hc' Hi. apply max_idx_upper in Hi. pose proof (tt_above πc c' Hp Hc'). lia. Qed.

  Lemma tt_root_lower π k i : root_at (tag_next c) π = Some k → i ∈ written_at S (Below ρ π) → i < k →
    ∃ k', root_at c π = Some k' ∧ i < k'.
  Proof.
    destruct π as [|κ π].
    - intros _ Hi _. exists (cur_idx c). split; [done|]. unfold Below in Hi. rewrite pos_extend_nil in Hi.
      by apply tt_written_root.
    - intros Hk _ Hlt. exists k. split; [|done]. by rewrite <-(root_at_tag_next_ne c (κ :: π)).
  Qed.

  Lemma tt_Σ l : l ∈ Σ → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma tt_N l : l ∈ N → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma tt_U l : l ∈ U → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma tt_ckey l le : C !! l = Some le → loc_atom l ≠ Lf.
  Proof. by apply cenv_fresh_key. Qed.
  Lemma tt_csrc l le l' : C !! l = Some le → le_source le = Some l' → loc_atom l' ≠ Lf.
  Proof. by apply cenv_fresh_source. Qed.
  Lemma tt_obs_old R' π' E : Observe DD Θ A R' π' (OLoc E) → loc_atom E ≠ Lf.
  Proof. by apply aenv_fresh_observe. Qed.

  (** *** The pending set [N''] *)

  Lemma tt_descat q : DescAt DD Θ ρ q ↔ ∃ πc, PathOf DD τp πc ∧ q = pos_path ρ ++ πc.
  Proof.
    split.
    - intros (τR' & HR' & τ & πc & Ht & Hp & ->). rewrite HR in HR'. injection HR' as <-.
      rewrite (TypeAt_functional _ _ _ _ Ht Hτp) in Hp. by exists πc.
    - intros (πc & Hp & ->). exists τR. split; [done|]. by exists τp, πc.
  Qed.

  (** On [L_f]: exactly the family beneath [ρ]. *)
  Lemma tt_N''_Lf x : loc_atom x = Lf → x ∈ N'' ↔ ∃ πc, PathOf DD τp πc ∧ loc_pos x = pos_extend ρ πc.
  Proof.
    intros Hx. rewrite HN''. split.
    - intros [[Hn|(q & Hq & ->)] _]; [exfalso; by apply (tt_N x Hn)|]. apply tt_descat in Hq as (πc & Hp & ->).
      by exists πc.
    - intros (πc & Hp & Hpos). split.
      + right. exists (pos_path ρ ++ πc). split; [apply tt_descat; by exists πc|].
        destruct x as [La q]. simpl in *. by subst.
      + intros (κ & π' & _ & _ & ->). simpl in Hx. by apply HL0.
  Qed.

  (** On any other atom, a member of [N]. *)
  Lemma tt_N''_old x : loc_atom x ≠ Lf → x ∈ N'' → x ∈ N.
  Proof. intros Hx Hn. apply HN'' in Hn as [[?|(q & _ & ->)] _]; [done|]. by destruct Hx. Qed.

  (** Off the family's positions, [N]'s members. *)
  Lemma tt_N''_off x : ¬ (∃ πc, PathOf DD τp πc ∧ loc_pos x = pos_extend ρ πc) → x ∈ N'' ↔ x ∈ N.
  Proof.
    intros Hx. rewrite HN''. split.
    - intros [[?|(q & Hq & ->)] _]; [done|]. exfalso. apply Hx. apply tt_descat in Hq as (πc & Hp & ->).
      by exists πc.
    - intros Hn. split; [by left|]. intros (κ & π' & (τ & HT & Hp) & _ & ->). apply Hx. exists (κ :: π').
      split; [|done]. by rewrite (TyAt_functional _ _ _ HT tt_tyat) in Hp.
  Qed.

  (** At [ρ] itself, [N]'s members on old atoms: [N_r] stands only
      strictly beneath. *)
  Lemma tt_N''_root x : loc_pos x = ρ → loc_atom x ≠ Lf → x ∈ N'' ↔ x ∈ N.
  Proof.
    intros Hp Hx. rewrite HN''. split; [intros [[?|(q & _ & ->)] _]; [done|by destruct Hx]|].
    intros Hn. split; [by left|]. intros (κ & π' & _ & _ & ->). simpl in Hp. by apply (tt_ne_root κ π').
  Qed.

  (** Strictly beneath [ρ] only [L_f] stands in [N'']: the occupancy
      premise allows there only [L_0] under a key of a constructor other
      than [K], and [N_r] is exactly that set. *)
  Lemma tt_sole πc x : PathOf DD τp πc → πc ≠ [] → x ∈ N'' → loc_pos x = pos_extend ρ πc → loc_atom x = Lf.
  Proof.
    destruct x as [La q]. simpl. intros Hp Hne Hx ->. apply HN'' in Hx as [[Hn|(q & _ & [= -> _])] Hnr]; [|done].
    destruct πc as [|κ π']; [done|]. exfalso.
    destruct (Hocc κ π' La (ex_intro _ τp (conj tt_tyat Hp)) Hn) as [-> Hk].
    apply Hnr. exists κ, π'. split_and!; [exact (ex_intro _ τp (conj tt_tyat Hp))|done|done].
  Qed.

  (** *** The allocation environment [A0] *)

  Lemma tt_A0 : ∃ f, A !! pos_region ρ = Some (Started f) ∧
    A0 = <[pos_region ρ := Started (fam_desc DD τR (pos_path ρ) Lf f)]> A.
  Proof.
    apply a_desc_Some in HA0 as (τR' & f & HR' & _ & Hf & ->). rewrite HR in HR'. injection HR' as <-. by exists f.
  Qed.

  (** An observation of [A0]: [L_f] at a family position, or [A]'s own
      elsewhere. *)
  Lemma tt_obs_cases R' π' E : Observe DD Θ A0 R' π' (OLoc E) →
    (∃ πc, PathOf DD τp πc ∧ MkPos R' π' = pos_extend ρ πc ∧ E = MkLoc Lf (pos_extend ρ πc)) ∨
    (¬ (∃ πc, PathOf DD τp πc ∧ MkPos R' π' = pos_extend ρ πc) ∧ Observe DD Θ A R' π' (OLoc E)).
  Proof.
    intros Ho. destruct (decide (R' = pos_region ρ)) as [->|Hne].
    - destruct (decide (Desc DD τR (pos_path ρ) π')) as [Hd|Hd].
      + left. pose proof (a_desc_observe_in _ _ _ _ _ π' HA0) as Hin. rewrite HR in Hin. simpl in Hin.
        specialize (Hin Hd). pose proof (Observe_functional _ _ _ _ _ Ho Hin) as [= ->].
        destruct Hd as (τ & πc & Ht & Hp & ->). rewrite (TypeAt_functional _ _ _ _ Ht Hτp) in Hp.
        exists πc. by split_and!.
      + right. split.
        * intros (πc & Hp & Hq). apply Hd. apply (f_equal pos_path) in Hq. simpl in Hq. subst π'.
          by exists τp, πc.
        * pose proof (a_desc_observe_out _ _ _ _ _ π' (OLoc E) HA0) as Hout. rewrite HR in Hout. simpl in Hout.
          by apply Hout.
    - right. split.
      + intros (πc & _ & Hq). apply Hne. by apply (f_equal pos_region) in Hq.
      + by apply (a_desc_other _ _ _ _ _ R' π' _ HA0 Hne).
  Qed.

  Lemma tt_unstarted R' : A0 !! R' = Some Unstarted → R' ≠ pos_region ρ ∧ A !! R' = Some Unstarted.
  Proof.
    destruct tt_A0 as (f & _ & ->). destruct (decide (R' = pos_region ρ)) as [->|Hne]; [by rewrite lookup_insert|].
    rewrite lookup_insert_ne by exact (not_eq_sym Hne). done.
  Qed.

  (** *** The input clauses at the input entry *)

  Lemma tt_front_fam πc cf : Front DD Θ S M'' N'' (MkLoc Lf (pos_extend ρ πc)) cf → proj (tag_next c) πc = Some cf.
  Proof.
    intros (c0 & Hm & [[Hn _]|[_ ->]]).
    - exfalso. apply Hn. apply (tt_N''_Lf (MkLoc Lf (pos_extend ρ πc)) eq_refl). apply tt_at in Hm as [Hp _]. by exists πc.
    - by apply tt_at in Hm as [_ ?].
  Qed.

  (** swf:entry-max of the input at [L'^ρ]: every member of [N] at [ρ] is
      at or below [c(ε)]. *)
  Lemma tt_entrymax_root x cx : x ∈ N → loc_pos x = ρ → MRes DD Θ M x cx → cur_idx cx ≤ cur_idx c.
  Proof. intros Hx Hp Hm. apply (Hemax _ _ _ x cx c HAo Hx); [by rewrite Hp, tt_ρ|done|done]. Qed.

  (** swf:member-front of the input at [L'^ρ], whose frontier is [c]. *)
  Lemma tt_mf_root x cb τ π' : x ∈ N ∪ U → loc_pos x = ρ → MemBoundary DD Θ S M N U x cb → TyAt DD Θ ρ τ →
    PathOf DD τ π' → ∃ kb kf, root_at cb π' = Some kb ∧ root_at c π' = Some kf ∧ kb ≤ kf.
  Proof.
    intros Hx Hp Hb HT Hπ. assert (Hd : MDef DD Θ M x) by (destruct Hb as [[_ ?]|[_ (c0 & _ & ? & _)]]; by eexists).
    destruct (Hmf _ _ _ x HAo Hx ltac:(by rewrite Hp, tt_ρ) Hd) as [_ Hall].
    apply (Hall cb c τ π' Hb); [by apply Front_pending|by rewrite tt_ρ|done].
  Qed.

  Lemma tt_boundary_old lx cb : loc_atom lx ≠ Lf → MemBoundary DD Θ S M'' N'' U lx cb → MemBoundary DD Θ S M N U lx cb.
  Proof.
    intros Hx [[Hn Hm]|[Hu He]].
    - left. split; [by apply tt_N''_old|by apply (tt_old lx Hx)].
    - right. split; [done|by apply (EndOf_off _ _ _ tt_agree S lx Hx)].
  Qed.

  (** Two resolved members of [N''] at one position, one on [L_f]: the
      position is [ρ], and the other member is [N]'s. *)
  Lemma tt_pair_root x y cx cy : loc_atom x = Lf → loc_atom y ≠ Lf → x ∈ N'' → y ∈ N'' → loc_pos x = loc_pos y →
    MRes DD Θ M'' x cx → MRes DD Θ M'' y cy → loc_pos x = ρ ∧ cx = tag_next c ∧ y ∈ N ∧ MRes DD Θ M y cy.
  Proof.
    intros Hax Hay Hx Hy Hp Hmx Hmy. apply (tt_N''_Lf x Hax) in Hx as (πc & Hπ & Hq).
    destruct πc as [|κ π'].
    - rewrite pos_extend_nil in Hq. assert (Hxe : x = MkLoc Lf ρ) by (destruct x; simpl in *; by subst). subst x.
      split_and!; [done|exact (tt_fun _ _ _ Hmx tt_root)|by apply tt_N''_old|by apply (tt_old y Hay)].
    - exfalso. apply Hay. apply (tt_sole (κ :: π') y Hπ); [done|done|by rewrite <-Hp].
  Qed.

  (** *** The constraint environment [C''] *)

  Lemma tt_C_none : C !! MkLoc Lf ρ = None.
  Proof. by apply (cenv_fresh_lookup C Lf). Qed.

  Lemma tt_le l K' j t : LAdvTags (MkLoc L' ρ) K ≠ LAdvField l K' j t.
  Proof. discriminate. Qed.

  Lemma tt_fieldpred_atoms a b : FieldPred C a b → loc_atom a ≠ Lf ∧ loc_atom b ≠ Lf.
  Proof. intros [_ (K' & j & t & Hb)]. split; [by apply (tt_csrc b _ a Hb)|by apply (tt_ckey b _ Hb)]. Qed.

  (** No field chain with distinct ends reaches [L_f]. *)
  Lemma tt_join_atoms ρ' x y : FieldJoined C'' ρ' x y → x ≠ y → loc_atom x ≠ Lf ∧ loc_atom y ≠ Lf.
  Proof.
    rewrite (FieldJoined_ctags C _ _ tt_C_none tt_le). intros (ls & l0 & lk & Hc' & H0 & Hk & Hxy) Hne.
    destruct (FieldPosChain_end_links C ρ' ls l0 lk Hc' H0 Hk) as [(b & Hb) (a & Ha)];
      [intros <-; by destruct Hxy as [[-> ->]|[-> ->]]|].
    apply tt_fieldpred_atoms in Hb as [Hb _]. apply tt_fieldpred_atoms in Ha as [_ Ha].
    by destruct Hxy as [[-> ->]|[-> ->]].
  Qed.

  (** *** The clauses *)

  (** swf:complete, at [Σ] (no member on [L_f]). *)
  Lemma tags_complete : Complete DD Θ S M Σ → Complete DD Θ S M'' Σ.
  Proof.
    intros H l Hl. destruct (H l Hl) as (c' & Hm & Hrest). exists c'. split; [|done].
    by rewrite (tt_old l (tt_Σ l Hl)).
  Qed.

  (** swf:constraints: the new entry asks [M''(L_f^ρ) = tagNext(M''(L'^ρ))],
      the binding itself; every old entry as before. *)
  Lemma tags_creal : CReal DD Θ S C M → CReal DD Θ S C'' M''.
  Proof.
    intros H l le Hl. apply lookup_insert_Some in Hl as [[<- <-]|[_ Hl]].
    - apply Realizes_Tags_iff. split; [done|]. exists (tag_next c), c.
      split_and!; [exact tt_root|by apply (tt_old (MkLoc L' ρ) tt_L')|done].
    - rewrite (Realizes_off (λ a, a = Lf) M M'' tt_agree S l le (tt_ckey l le Hl) (λ l' Hs, tt_csrc l le l' Hl Hs)).
      by apply H.
  Qed.

  (** def:allocwf: awf:unstarted reads no family position ([R] is started
      at both states); awf:entry at the family reaches awf:above-mark only. *)
  Lemma tags_allocwf : AllocWF DD Θ S M'' A0 N''.
  Proof.
    split.
    - intros R' HR' (Lx & π & c' & Hp & Hm). destruct (tt_unstarted R' HR') as [Hne HA'].
      destruct (decide (Lx = Lf)) as [->|HL].
      + apply (tt_new_loc (MkLoc Lf _) c' eq_refl) in Hm as (πc & Hq & _). apply Hne.
        by apply (f_equal pos_region) in Hq.
      + apply (proj1 Hawf R' HA'). exists Lx, π, c'. split; [done|]. by rewrite <-(tt_old (MkLoc Lx (MkPos R' π)) HL).
    - intros R' π' E Ho. destruct (tt_obs_cases R' π' E Ho) as [(πc & Hp & Hq & ->)|(Hnf & Ho')].
      + destruct (tt_proj πc Hp) as (c' & Hc' & Hm). destruct (PathOf_TypeAt _ _ Hp) as [τ' Ht].
        exists c', τ'. rewrite Hq. split_and!; [done|by apply tt_tyat_fam| |].
        * intros Hn. exfalso. apply Hn. apply (tt_N''_Lf (MkLoc Lf (pos_extend ρ πc)) eq_refl). by exists πc.
        * intros _. unfold EntryPending. by apply (tt_above πc c').
      + destruct (proj2 Hawf R' π' E Ho') as (c' & τ' & Hm & Ht & Hw & Hpd). pose proof (tt_obs_old R' π' E Ho') as HE.
        pose proof (f_equal loc_pos (Observe_loc _ _ _ _ Ho')) as HEp. simpl in HEp.
        assert (HNE : E ∈ N'' ↔ E ∈ N) by (apply tt_N''_off; by rewrite HEp).
        exists c', τ'. rewrite (tt_old E HE). split_and!; [done|done| |].
        * intros Hn. apply Hw. by rewrite <-HNE.
        * intros Hn. apply Hpd. by rewrite <-HNE.
  Qed.

  (** swf:nursery: each family member resolves to a cell above the store's
      mark, so unwritten. *)
  Lemma tags_nursery : Nursery DD Θ S M N → Nursery DD Θ S M'' N''.
  Proof.
    intros Hnur x Hx. destruct (decide (loc_atom x = Lf)) as [HL|HL].
    - apply (tt_N''_Lf x HL) in Hx as (πc & Hp & Hq). destruct x as [La q]. simpl in HL, Hq. subst La q.
      destruct (tt_proj πc Hp) as (c' & Hc' & Hm). exists c'. split; [done|]. by apply (tt_unwritten πc c').
    - apply (tt_N''_old x HL) in Hx. destruct (Hnur x Hx) as (c' & Hm & Hw). exists c'. by rewrite (tt_old x HL).
  Qed.

  (** swf:claims-walk, at [U]. *)
  Lemma tags_walk : ClaimsWalk DD Θ S M'' U.
  Proof.
    intros l Hl. destruct (Hwalk l Hl) as (c' & Hm & Hrest). exists c'. split; [|done].
    by rewrite (tt_old l (tt_U l Hl)).
  Qed.

  (** swf:claims-cover: the allocated positions have not moved. *)
  Lemma tags_cover : ClaimsCover DD Θ S M U → ClaimsCover DD Θ S M'' U.
  Proof.
    intros H ρ' i Ha Hi. apply (lem_allocpos_step_tags M Lf L' ρ τp c ρ' HM tt_tyat Hc) in Ha.
    destruct (H ρ' i Ha Hi) as (lu & π' & τ' & c' & ce & k1 & k2 & Hu & Ht & Hpth & Hρ & Hm & He & H1 & H2 & Hk).
    pose proof (tt_U lu Hu) as HL. exists lu, π', τ', c', ce, k1, k2.
    rewrite (tt_old lu HL), (EndOf_off _ _ _ tt_agree S lu HL). split_and!; try done; lia.
  Qed.

  (** swf:claims-disjoint: the same read sets. *)
  Lemma tags_disjoint : ClaimsDisjoint DD Θ S M U → ClaimsDisjoint DD Θ S M'' U.
  Proof.
    intros H l1 l2 X1 X2 H1 H2 Hne Hr1 Hr2.
    rewrite (MemberReads_off _ _ _ tt_agree S l1 (tt_U l1 H1)) in Hr1.
    rewrite (MemberReads_off _ _ _ tt_agree S l2 (tt_U l2 H2)) in Hr2.
    by apply (H l1 l2).
  Qed.

  (** swf:chains, first conjunct: a pair with [L_f^ρ] fails on both sides
      (index [c(ε) + 1] against members at or below [c(ε)]; no field link
      reaches [L_f]); strictly beneath [ρ] one member per position. *)
  Lemma tags_roots : ChainsRoots DD Θ C M N → ChainsRoots DD Θ C'' M'' N''.
  Proof.
    intros H x y cx cy Hx Hy Hp Hmx Hmy.
    destruct (decide (loc_atom x = Lf)) as [Hax|Hax]; destruct (decide (loc_atom y = Lf)) as [Hay|Hay].
    - assert (x = y) by (destruct x, y; simpl in *; by subst). subst y. rewrite (tt_fun _ _ _ Hmx Hmy).
      split; [intros _; by apply FieldJoined_refl|done].
    - destruct (tt_pair_root x y cx cy Hax Hay Hx Hy Hp Hmx Hmy) as (Hq & -> & HyN & Hmy').
      pose proof (tt_entrymax_root y cy HyN ltac:(by rewrite <-Hp) Hmy'). split.
      + intros He. rewrite tags_root_idx in He. lia.
      + intros Hj. exfalso. destruct (tt_join_atoms _ x y Hj) as [Hx' _]; [|done]. intros ->. by apply Hay.
    - destruct (tt_pair_root y x cy cx Hay Hax Hy Hx (eq_sym Hp) Hmy Hmx) as (Hq & -> & HxN & Hmx').
      pose proof (tt_entrymax_root x cx HxN ltac:(by rewrite Hp) Hmx'). split.
      + intros He. rewrite tags_root_idx in He. lia.
      + intros Hj. exfalso. destruct (tt_join_atoms _ x y Hj) as [_ Hy']; [|done]. intros ->. by apply Hax.
    - rewrite (tt_old x Hax) in Hmx. rewrite (tt_old y Hay) in Hmy.
      rewrite (FieldJoined_ctags C _ _ tt_C_none tt_le).
      apply (H x y cx cy); [by apply (tt_N''_old x Hax)|by apply (tt_N''_old y Hay)|done|done|done].
  Qed.

  (** swf:chains, second conjunct: the new entry names [L'^ρ], which no
      entry of [C] names (the input's third conjunct at [L'^ρ]). *)
  Lemma tags_uses : ChainsUses C N → ChainsUses C'' N''.
  Proof.
    intros H x l1 l2 le1 le2 Hx H1 H2 Hs1 Hs2.
    destruct (decide (l1 = MkLoc Lf ρ)) as [->|Hn1]; destruct (decide (l2 = MkLoc Lf ρ)) as [->|Hn2]; [done| | |].
    - exfalso. rewrite lookup_insert in H1. injection H1 as <-. simpl in Hs1. injection Hs1 as <-.
      rewrite lookup_insert_ne in H2 by exact (not_eq_sym Hn2). apply (Hcent _ _ _ HAo HL'N). by exists l2, le2.
    - exfalso. rewrite lookup_insert in H2. injection H2 as <-. simpl in Hs2. injection Hs2 as <-.
      rewrite lookup_insert_ne in H1 by exact (not_eq_sym Hn1). apply (Hcent _ _ _ HAo HL'N). by exists l1, le1.
    - rewrite lookup_insert_ne in H1 by exact (not_eq_sym Hn1). rewrite lookup_insert_ne in H2 by exact (not_eq_sym Hn2).
      apply (H x l1 l2 le1 le2); try done. apply (tt_N''_old x); [exact (tt_csrc l1 le1 x H1 Hs1)|done].
  Qed.

  (** swf:chains, third conjunct: no source is on [L_f]; the new source
      [L'^ρ] stands at a family position. *)
  Lemma tags_entry : ChainsEntry DD Θ C'' A0 N''.
  Proof.
    intros R' π' E Ho HE (l1 & le & Hl1 & Hs). destruct (tt_obs_cases R' π' E Ho) as [(πc & Hp & Hq & ->)|(Hnf & Ho')].
    - destruct (decide (l1 = MkLoc Lf ρ)) as [->|Hn].
      + rewrite lookup_insert in Hl1. injection Hl1 as <-. simpl in Hs. apply tt_L'. injection Hs.
        by intros.
      + rewrite lookup_insert_ne in Hl1 by exact (not_eq_sym Hn). exact (tt_csrc l1 le _ Hl1 Hs eq_refl).
    - pose proof (f_equal loc_pos (Observe_loc _ _ _ _ Ho')) as HEp. simpl in HEp.
      assert (HEN : E ∈ N) by (apply (tt_N''_off E); [by rewrite HEp|done]).
      destruct (decide (l1 = MkLoc Lf ρ)) as [->|Hn].
      + rewrite lookup_insert in Hl1. injection Hl1 as <-. simpl in Hs. injection Hs as <-. simpl in HEp.
        apply Hnf. exists []. split; [constructor|]. by rewrite pos_extend_nil.
      + rewrite lookup_insert_ne in Hl1 by exact (not_eq_sym Hn). apply (Hcent R' π' E Ho' HEN). by exists l1, le.
  Qed.

  Lemma tags_chains : Chains DD Θ C A M N → Chains DD Θ C'' A0 M'' N''.
  Proof. intros (H1 & H2 & H3). split_and!; [by apply tags_roots|by apply tags_uses|apply tags_entry]. Qed.

  (** swf:entry-max: at [ρ] the old members are at or below [c(ε)] and the
      entry at [c(ε) + 1]; strictly beneath, the member is the entry. *)
  Lemma tags_entrymax : EntryMax DD Θ A0 M'' N''.
  Proof.
    intros R' π' E x cx cE Ho Hx Hp Hmx HmE. destruct (tt_obs_cases R' π' E Ho) as [(πc & Hπ & Hq & ->)|(Hnf & Ho')].
    - apply tt_at in HmE as [_ HcE]. rewrite Hq in Hp.
      destruct (decide (loc_atom x = Lf)) as [Hax|Hax].
      + assert (x = MkLoc Lf (pos_extend ρ πc)) as -> by (destruct x; simpl in *; by subst).
        apply tt_at in Hmx as [_ Hcx]. rewrite Hcx in HcE. injection HcE as ->. lia.
      + destruct πc as [|κ π'']; [|exfalso; apply Hax; by apply (tt_sole (κ :: π'') x Hπ)].
        simpl in HcE. injection HcE as <-. rewrite pos_extend_nil in Hp. rewrite (tt_old x Hax) in Hmx.
        pose proof (tt_entrymax_root x cx (tt_N''_old x Hax Hx) Hp Hmx). rewrite tags_root_idx. lia.
    - pose proof (tt_obs_old R' π' E Ho') as HEa.
      assert (HxN : x ∈ N) by (apply (tt_N''_off x); [by rewrite Hp|done]).
      pose proof (tt_N x HxN) as Hax.
      rewrite (tt_old x Hax) in Hmx. rewrite (tt_old E HEa) in HmE. exact (Hemax R' π' E x cx cE Ho' HxN Hp Hmx HmE).
  Qed.

  (** swf:node-order, at [U]. *)
  Lemma tags_nodeorder : NodeOrder DD Θ S M U → NodeOrder DD Θ S M'' U.
  Proof.
    intros H lu c' τ' c'' t t' Hu Hm. rewrite (tt_old lu (tt_U lu Hu)) in Hm. exact (H lu c' τ' c'' t t' Hu Hm).
  Qed.

  (** swf:cursor-cut: at [L_f^ρ] the instance is the input's at [L'^ρ]
      (the lower side widens only by the unwritten index [c(ε)], the upper
      side narrows); strictly beneath, the upper side is empty (the family
      frontier). *)
  Lemma tags_cut : CursorCut DD Θ S M N U → CursorCut DD Θ S M'' N'' U.
  Proof.
    intros H lx cb τ π1 π3 k1 k2 i1 i2 Hx Hb Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2.
    destruct (decide (loc_atom lx = Lf)) as [HL|HL].
    - destruct Hb as [[Hn Hm]|[Hu _]]; [|exfalso; by apply (tt_U lx Hu)].
      apply (tt_N''_Lf lx HL) in Hn as (πc & Hπ & Hq).
      assert (lx = MkLoc Lf (pos_extend ρ πc)) as -> by (destruct lx; simpl in *; by subst).
      apply tt_at in Hm as [_ Hcb]. simpl in Ht, Hi1, Hi2 |- *.
      destruct πc as [|κ π'].
      + simpl in Hcb. injection Hcb as <-. rewrite pos_extend_nil in Ht, Hi1, Hi2 |- *.
        destruct (tt_root_lower π1 k1 i1 Hk1 Hi1 Hlt1) as (k1' & Hk1' & Hlt1').
        destruct (root_at_tag_next_ge c (π1 ++ π3) k2 Hk2) as (k2' & Hk2' & Hle').
        apply (H (MkLoc L' ρ) c τ π1 π3 k1' k2' i1 i2);
          [apply elem_of_union; by left|left; by split|done|done|done|done|done|done|done|done|lia].
      + exfalso. rewrite proj_tag_next_cons in Hcb.
        pose proof (tt_tyat_below _ _ Ht) as Hτ. pose proof (PathOf_app _ _ _ _ Hτ Hp3) as Hp.
        destruct (Hff ((κ :: π') ++ π1 ++ π3) Hp ltac:(discriminate)) as (k & Hk & Hgt).
        rewrite root_at_app, Hcb in Hk. simpl in Hk. rewrite Hk2 in Hk. injection Hk as <-.
        unfold Below in Hi2. rewrite pos_extend_app in Hi2. apply max_idx_upper in Hi2. lia.
    - assert (Hx' : lx ∈ N ∪ U).
      { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply (tt_N''_old lx HL)|by right]. }
      exact (H lx cb τ π1 π3 k1 k2 i1 i2 Hx' (tt_boundary_old lx cb HL Hb) Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2).
  Qed.

  (** swf:straddler: at the family the only spanning member is [L_f]'s,
      the entry, its own chain root (no field link is on [L_f]). *)
  Lemma tags_straddler : Straddler DD Θ C A N → Straddler DD Θ C'' A0 N''.
  Proof.
    intros H R' π' E x Ho Hx Hp Hs. rewrite (ChainRoot_ctags C _ _ tt_C_none tt_le).
    destruct (tt_obs_cases R' π' E Ho) as [(πc & Hπ & Hq & ->)|(Hnf & Ho')].
    - assert (Hax : loc_atom x = Lf).
      { destruct πc as [|κ π'']; [|by apply (tt_sole (κ :: π'') x Hπ); [done|done|by rewrite Hp]].
        rewrite pos_extend_nil in Hq. destruct Hs as (π3 & τ & Hne & HT & Hp3 & Hm). rewrite Hq in HT, Hm.
        rewrite (TyAt_functional _ _ _ HT tt_tyat) in Hp3.
        exact (tt_sole π3 _ Hp3 Hne Hm eq_refl). }
      assert (x = MkLoc Lf (pos_extend ρ πc)) as ->.
      { destruct x as [La q]. simpl in Hax, Hp. subst La q. by rewrite Hq. }
      apply CR_base. intros (l' & K' & j & t & Hl). by apply (tt_ckey _ _ Hl).
    - assert (HxN : x ∈ N) by (apply (tt_N''_off x); [by rewrite Hp|done]).
      pose proof (tt_N x HxN) as Hax.
      apply (H R' π' E x Ho' HxN Hp). destruct Hs as (π3 & τ & Hne & HT & Hp3 & Hm). exists π3, τ.
      split_and!; [done|done|done|]. exact (tt_N''_old (MkLoc (loc_atom x) (Below (MkPos R' π') π3)) Hax Hm).
  Qed.

  (** swf:member-front, universal. At the family the frontier is the new
      entry's own binding (it is pending). At [ρ] an old member's boundary
      is below [c] (the input clause at [L'^ρ]), and [c ≤ tagNext(c)]. Strictly
      beneath, the members are the entry (an identity) and consumable ones,
      compared by the advance claim bound. Elsewhere boundaries and
      frontiers are [M]'s. *)
  Lemma tags_memberfront : MemberFront DD Θ S A0 M'' N'' U.
  Proof.
    intros R' π' E lx Ho Hx Hp Hd.
    destruct (tt_obs_cases R' π' E Ho) as [(πc & Hπ & Hq & ->)|(Hnf & Ho')].
    - rewrite Hq in Hp |- *. destruct (tt_proj πc Hπ) as (cE & HcE & HmE).
      assert (HEN : MkLoc Lf (pos_extend ρ πc) ∈ N'') by (apply (tt_N''_Lf (MkLoc Lf (pos_extend ρ πc)) eq_refl); by exists πc).
      assert (Hf : ∀ cf, Front DD Θ S M'' N'' (MkLoc Lf (pos_extend ρ πc)) cf → cf = cE).
      { intros cf Hf. apply tt_front_fam in Hf. rewrite HcE in Hf. by injection Hf as ->. }
      destruct (decide (loc_atom lx = Lf)) as [HL|HL].
      + assert (lx = MkLoc Lf (pos_extend ρ πc)) as -> by (destruct lx; simpl in *; by subst).
        assert (Hb : ∀ cb, MemBoundary DD Θ S M'' N'' U (MkLoc Lf (pos_extend ρ πc)) cb → cb = cE).
        { intros cb [[_ Hm]|[Hu _]]; [exact (tt_fun _ _ _ Hm HmE)|exfalso; by apply (tt_U _ Hu)]. }
        split.
        * exists cE, cE. split; [left; by split|by apply Front_pending].
        * intros cb cf τ π'' Hb' Hf' HT Hp''. rewrite (Hb cb Hb'), (Hf cf Hf'). apply tt_tyat_below in HT.
          destruct (IsCursor_proj _ _ _ _ (tag_next_IsCursor _ _ tt_cursor) HT) as (d & Hd' & Hcur).
          rewrite HcE in Hd'. injection Hd' as <-.
          destruct (root_at_defined _ _ _ Hcur Hp'') as [k Hk]. exists k, k. split_and!; [done|done|lia].
      + destruct πc as [|κ π''].
        * simpl in HcE. injection HcE as <-.
          assert (Hx' : lx ∈ N ∪ U).
          { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply (tt_N''_old lx HL)|by right]. }
          assert (Hp0 : loc_pos lx = ρ) by (by rewrite Hp, pos_extend_nil).
          assert (HNx : lx ∈ N'' ↔ lx ∈ N) by (by apply tt_N''_root).
          assert (EB : ∀ cb, MemBoundary DD Θ S M'' N'' U lx cb ↔ MemBoundary DD Θ S M N U lx cb).
          { intros cb. exact (MemBoundary_off _ _ _ tt_agree S N N'' U U lx cb HL HNx (iff_refl _)). }
          rewrite (MDef_off _ _ _ tt_agree lx HL) in Hd.
          destruct (Hmf _ _ _ lx HAo Hx' ltac:(by rewrite Hp0, tt_ρ) Hd) as [(cb & cf0 & Hb & _) _].
          split.
          -- exists cb, (tag_next c). split; [by apply EB|by apply Front_pending].
          -- intros cb' cf τ π3 Hb' Hf' HT Hp3. rewrite (Hf cf Hf'). apply EB in Hb'.
             rewrite pos_extend_nil in HT.
             destruct (tt_mf_root lx cb' τ π3 Hx' Hp0 Hb' HT Hp3) as (kb & kf & Hkb & Hkf & Hle).
             destruct (root_at_tag_next_le c π3 kf Hkf) as (kf' & Hkf' & Hle'). exists kb, kf'. split_and!; [done|done|lia].
        * assert (HxN : lx ∉ N'') by (intros Hn; apply HL; by apply (tt_sole (κ :: π'') lx Hπ)).
          assert (HxU : lx ∈ U) by (apply elem_of_union in Hx as [Hx|Hx]; [done|done]).
          assert (EB : ∀ cb, MemBoundary DD Θ S M'' N'' U lx cb ↔ EndOf DD Θ S M lx cb).
          { intros cb. rewrite <-(EndOf_off _ _ _ tt_agree S lx HL cb). split; [by intros [[? _]|[_ ?]]|].
            intros ?. right. by split. }
          rewrite proj_tag_next_cons in HcE.
          assert (Hlx : lx = MkLoc (loc_atom lx) (pos_extend ρ (κ :: π''))) by (destruct lx; simpl in *; by subst).
          destruct (Hacb (κ :: π'') (loc_atom lx) Hπ ltac:(discriminate) ltac:(by rewrite <-Hlx)) as (κ' & _ & Hab).
          split.
          -- destruct (EndOf_defined _ _ _ _ Hwalk HxU) as [ce Hce]. exists ce, cE.
             split; [by apply EB|by apply Front_pending].
          -- intros cb cf τ π3 Hb Hf' HT Hp3. rewrite (Hf cf Hf'). apply EB in Hb. apply tt_tyat_below in HT.
             rewrite Hlx in Hb. destruct (Hab cb τ π3 Hb HT Hp3) as (a & b & Ha & Hb' & Hab'). exists a, b.
             split_and!; [done| |done]. rewrite root_at_app, HcE in Hb'. exact Hb'.
    - pose proof (tt_obs_old R' π' E Ho') as HEa.
      pose proof (f_equal loc_pos (Observe_loc _ _ _ _ Ho')) as HEp. simpl in HEp.
      assert (HNE : E ∈ N'' ↔ E ∈ N) by (apply tt_N''_off; by rewrite HEp).
      assert (Hax : loc_atom lx ≠ Lf).
      { intros Hax. apply elem_of_union in Hx as [Hx|Hx]; [|by apply (tt_U lx Hx)].
        apply (tt_N''_Lf lx Hax) in Hx as (πc & Hπ & Hq). apply Hnf. exists πc. split; [done|]. by rewrite <-Hp. }
      assert (HNx : lx ∈ N'' ↔ lx ∈ N) by (apply tt_N''_off; by rewrite Hp).
      assert (Hx' : lx ∈ N ∪ U).
      { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply HNx|by right]. }
      assert (EB : ∀ cb, MemBoundary DD Θ S M'' N'' U lx cb ↔ MemBoundary DD Θ S M N U lx cb).
      { intros cb. exact (MemBoundary_off _ _ _ tt_agree S N N'' U U lx cb Hax HNx (iff_refl _)). }
      assert (EF : ∀ cf, Front DD Θ S M'' N'' E cf ↔ Front DD Θ S M N E cf).
      { intros cf. exact (Front_off _ _ _ tt_agree S N N'' E cf HEa HNE). }
      rewrite (MDef_off _ _ _ tt_agree lx Hax) in Hd.
      destruct (Hmf R' π' E lx Ho' Hx' Hp Hd) as [(cb & cf & Hb & Hf) H2]. split.
      + exists cb, cf. by rewrite EB, EF.
      + intros cb' cf' τ' π'' Hb' Hf'. rewrite EB in Hb'. rewrite EF in Hf'. exact (H2 cb' cf' τ' π'' Hb' Hf').
  Qed.

  (** swf:nursery-cross: a pair with [L_f^ρ] is settled by the pointwise
      bound [M(L_x) ≤ c ≤ tagNext(c)]; strictly beneath, one member per
      position. *)
  Lemma tags_cross : NurseryCross DD Θ M N → NurseryCross DD Θ M'' N''.
  Proof.
    intros H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hmx Hmy Ht Hp1 Hp3 H1 H2 H3 H4 Hlt.
    destruct (decide (loc_atom x = Lf)) as [Hax|Hax]; destruct (decide (loc_atom y = Lf)) as [Hay|Hay].
    - exfalso. assert (x = y) by (destruct x, y; simpl in *; by subst). subst y.
      rewrite (tt_fun _ _ _ Hmx Hmy) in H1. rewrite H1 in H2. injection H2 as <-. lia.
    - exfalso. destruct (tt_pair_root x y cx cy Hax Hay Hx Hy Hp Hmx Hmy) as (Hq & -> & HyN & Hmy').
      rewrite Hq in Ht.
      destruct (tt_mf_root y cy τ π1 ltac:(apply elem_of_union; by left) ltac:(by rewrite <-Hp) ltac:(left; by split)
        Ht Hp1) as (kb & kf & Hkb & Hkf & Hle).
      destruct (root_at_tag_next_le c π1 kf Hkf) as (kf' & Hkf' & Hle').
      rewrite Hkb in H2. rewrite Hkf' in H1. injection H1 as ->. injection H2 as ->. lia.
    - destruct (tt_pair_root y x cy cx Hay Hax Hy Hx (eq_sym Hp) Hmy Hmx) as (Hq & -> & HxN & Hmx').
      rewrite Hp, Hq in Ht.
      destruct (tt_mf_root x cx τ (π1 ++ π3) ltac:(apply elem_of_union; by left) ltac:(by rewrite Hp)
        ltac:(left; by split) Ht Hp3) as (kb & kf & Hkb & Hkf & Hle).
      destruct (root_at_tag_next_le c (π1 ++ π3) kf Hkf) as (kf' & Hkf' & Hle').
      rewrite Hkb in H3. rewrite Hkf' in H4. injection H3 as ->. injection H4 as ->. lia.
    - rewrite (tt_old x Hax) in Hmx. rewrite (tt_old y Hay) in Hmy.
      apply (H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2); try done; [by apply (tt_N''_old x Hax)|by apply (tt_N''_old y Hay)].
  Qed.
End clauses.

(** ** lem:preservation-lt, the store paragraphs *)

(** def:storewf at the post-state of D-LetLoc-Advance-Tags. *)
Theorem storewf_tags {DD : Decls} {Θ : Theta} Σ C A A'' N U M S L' L0 Lf K ρ τp c N'' :
  MWF DD Θ M → StoreWF DD Θ Σ C A N U M S →
  ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) → MkLoc L' ρ ∈ N → TyAt DD Θ ρ τp →
  (∀ κ π' Lx, PathsAt DD Θ ρ (κ :: π') → MkLoc Lx (pos_extend ρ (κ :: π')) ∈ N → Lx = L0 ∧ kcon κ ≠ K) →
  MRes DD Θ M (MkLoc L' ρ) c →
  opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf) (Some A'') →
  NAtom Lf ∉ menv_names M → NAtom Lf ∉ locset_names Σ → NAtom Lf ∉ cenv_names C →
  ¬ AEnvOcc A (NAtom Lf) → NAtom Lf ∉ locset_names N → NAtom Lf ∉ locset_names U → L0 ≠ Lf →
  (∀ x, x ∈ N'' ↔
     (x ∈ N ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc Lf (MkPos (pos_region ρ) q)) ∧
     ¬ ∃ κ π', PathsAt DD Θ ρ (κ :: π') ∧ kcon κ ≠ K ∧ x = MkLoc L0 (pos_extend ρ (κ :: π'))) →
  (∀ πc, PathOf DD τp πc → πc ≠ [] →
     ∃ k, root_at c πc = Some k ∧ (Z.of_nat k > max_idx S (pos_extend ρ πc))%Z) →
  (∀ πd Lu, PathOf DD τp πd → πd ≠ [] → MkLoc Lu (pos_extend ρ πd) ∈ U →
     ∃ κ, πd = [κ] ∧ ∀ ce τκ πe, EndOf DD Θ S M (MkLoc Lu (pos_extend ρ πd)) ce →
       TypeAt DD τp πd τκ → PathOf DD τκ πe →
       ∃ a b, root_at ce πe = Some a ∧ root_at c (πd ++ πe) = Some b ∧ a ≤ b) →
  StoreWF DD Θ Σ (<[MkLoc Lf ρ := LAdvTags (MkLoc L' ρ) K]> C) A'' N'' U (<[MkLoc Lf ρ := tag_next c]> M) S.
Proof.
  intros Hwf (H1 & H2 & H3 & H4 & H5 & H6 & H7 & (H8a & H8b & H8c) & H9 & H10 & H11 & H12 & H13 & H14)
    HAo HL'N (τR & HR & Hτp) Hocc Hc HA'' HM HΣ HC HA HN HU HL0 HN'' Hff Hacb.
  destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf) as [A0|] eqn:HA0; [|done]. simpl in HA''.
  apply (StoreWF_proper _ _ A0); [done|].
  unfold StoreWF. split_and!.
  - eapply tags_complete; eassumption.
  - eapply tags_creal; eassumption.
  - eapply tags_allocwf; eassumption.
  - eapply tags_nursery; eassumption.
  - eapply tags_walk; eassumption.
  - eapply tags_cover; eassumption.
  - eapply tags_disjoint; eassumption.
  - eapply tags_chains; [eassumption..|split_and!; eassumption].
  - eapply tags_entrymax; eassumption.
  - eapply tags_nodeorder; eassumption.
  - eapply tags_cut; eassumption.
  - eapply tags_straddler; eassumption.
  - eapply tags_memberfront; eassumption.
  - eapply tags_cross; eassumption.
Qed.
