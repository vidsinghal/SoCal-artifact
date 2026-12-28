(** * The runtime map and store across D-LetLoc-Advance-Field

    Lean [Results/StoreField.lean] ([upd_mres_new], [upd_mres_intro],
    [replace_ix_ge], [IsCursor.replace], [VWF.end_isCursor],
    [aobs_famUpdate], [StoreWF.field]) and the field item of
    [Results/AllocPosStep.lean] ([lem_allocpos_step]). TeX: the paragraphs
    "The traversal is the one C'''s new entry requires" through "Clause
    cursor-cut at the member the seeding adds" of lem:preservation-lf's
    proof, and lem:allocpos-step, item allocstep:field.

    D-LetLoc-Advance-Field at [ρ = R.π], argument [L'^ρ] (the allocation
    entry there, pending), constructor [K], field index [j], key
    [κ = (K,j)], annotation [τ'@L_0^{ρ.κ}], fresh atom [L_f], [c = M(L'^ρ)],
    [c_K = c↓κ] and the traversal [S ⊢^{ρ.κ} c_K : τ' ⇝ g]:
    [M'' = M[L_f^ρ ↦ c[κ := g]]]; [S], [Θ], [Σ] and [U] do not move. The
    components become [C[L_f^ρ ↦ advanceField L'^ρ K j τ'@L_0^{ρ.κ}]], the
    point update [A''] of [A] at [ρ] (up to [AEnvEq]) and [N ∪ {L_f^ρ}].

    - The replacement ([field_root_*], [field_proj_*]): the root index does
      not move; every path outside [κ]'s sub-vector reads [c]'s index (a
      non-empty one [c]'s projection), every path inside it reads [g]. The
      two are kept apart throughout
      ([field_path_split]). The replacement stands forward of [c] with the
      same projection domain ([field_curle]: [c_K ≤ g] by the traversal).
    - Resolutions ([field_mres_*]): a resolution on [L_f] is the projection
      of [c[κ := g]] along a path of [τ_p = typeAt(τ_R, π)], at [ρ.π_c];
      every resolution on another atom is [M]'s.
    - The field value ([field_value_mres], [field_endof]):
      [M(L_0^{ρ.κ}) = c_K], so [EndOf(L_0^{ρ.κ}) = g]. [M] resolves
      [L_0^ρ]: at [j = 1] the chain is [L_0^ρ = L'^ρ], with no link; at
      [j ≥ 2] its first link names [L_0^ρ], which realization resolves. The
      links replace only the keys [(K,1) … (K,j-1)], so the projection at
      [κ] is carried to [c] ([proj_preserved]). The type there is [τ'] by
      [TypeOfField(K,j) = τ'] at the key [c] carries. [EndOf] is a
      relation: no uniqueness of traversals and no [⊢data] is used.
    - lem:allocpos-step, item field ([lem_allocpos_step_field]): the
      allocated positions do not move, the new key's cone being [L'^ρ]'s
      already (the replacement has [c]'s projection domain). No formation
      is used. The write log carries over ([field_wlog]).
    - Formation ([field_mwf]): [c[κ := g]] is a cursor of [τ_p], [g] being
      a cursor of [τ'] ([VWF_sorts]) and [τ' = TypeOfField(K,j)].
    - The constraint environment. The new entry adds one [advanceField]
      link, from [L'^ρ] to [L_f^ρ] ([fld_fieldpred]); no link leaves a
      location on [L_f] ([fld_no_out]). [L'^ρ] is outside [Sources(C)] (the
      input's third chains conjunct at the pending entry), so it ends every
      field chain of [C] ([fld_L'_end]). A chain of [C''] joining [L_f^ρ] to
      an old member is a chain of [C] joining [L'^ρ] to it, extended by the
      link ([fld_joined_new]); a chain between old members is [C]'s
      ([fld_joined_old]). [ChainRoot(C'', L_f^ρ) = ChainRoot(C, L'^ρ)],
      taking the new link first ([field_straddler]). Field index [1] needs
      no separate case here: the joining and root arguments read the links
      only.
    - The fourteen clauses ([storewf_field]), one lemma each, at the
      concrete point update [A0] ([a_point] itself), then moved to [A''] by
      [StoreWF_proper]. Off [ρ] every clause reads [M], [N], [A] and [C] as
      before. At [ρ] the members are [N]'s and [L_f^ρ], whose root index is
      [c]'s. Entry-max, nursery and above-mark read the input at [L'^ρ];
      member-front exhibits its boundary and frontier ([Front_pending] at
      the new pending entry) and shows the inequality at every witness, the
      input's bound by [c] moved forward along [field_curle]; no frontier
      totality is used. Nursery-cross at [L_f^ρ] follows from the same
      bound. Cursor-cut at [L_f^ρ] splits on [π_1]: outside [κ]'s
      sub-vector the instance is the input's at [L'^ρ] (the upper side by
      [field_curle]); inside it, the input's at the field value
      [L_0^{ρ.κ} ∈ U] with boundary [g].

    Hypotheses of [storewf_field]: the location map's formation, the old
    store well-formedness, the rule's entry, its pendency, the annotation
    location in [U], [TyAt], [TypeOfField], the field chain, the argument
    binding, the projection and the traversal, the point update, and the
    six freshness conditions on [L_f]. Neither [⊢data], the write log, nor
    the annotation location's membership in [Σ] is used, and none is a
    hypothesis. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax Names
  Decide Envs Results.Envs Resolve Results.Resolve StoreView Traversal Results.Traversal Results.VWFMeta Typing
  Chains Results.Chains Alloc Results.Alloc StoreWF Results.StoreWF Results.AllocPosCone Results.MapFresh
  Results.ChainForward Results.StoreTags.

(** ** The replacement cursor *)

(** The root index does not move ... *)
Lemma field_root_idx c κ g : cur_idx (replace c κ g) = cur_idx c.
Proof. apply replace_idx. Qed.

(** ... every non-empty path outside [κ]'s sub-vector projects as in
    [c] (at [ε] the projection is the whole cursor, which differs; its root
    index does not, [field_root_out]) ... *)
Lemma field_proj_out c κ g π : π ≠ [] → (∀ β, π ≠ κ :: β) → proj (replace c κ g) π = proj c π.
Proof.
  destruct π as [|κ' β]; [done|]. intros _ Hout. apply proj_replace_ne. intros ->. by apply (Hout β).
Qed.

(** ... and every path inside it reads [g]. *)
Lemma field_proj_in c κ g β : proj (replace c κ g) (κ :: β) = proj g β.
Proof. apply proj_replace_eq. Qed.

(** At every path outside [κ]'s sub-vector, [ε] included, the root index
    is [c]'s. *)
Lemma field_root_out c κ g π : (∀ β, π ≠ κ :: β) → root_at (replace c κ g) π = root_at c π.
Proof.
  destruct π as [|κ' β]; [done|]. intros H. apply root_at_proj. by apply field_proj_out.
Qed.

Lemma field_root_in c κ g β : root_at (replace c κ g) (κ :: β) = root_at g β.
Proof. apply root_at_proj, field_proj_in. Qed.

(** A path lies inside [κ]'s sub-vector or outside it. *)
Lemma field_path_split (κ : Key) π : (∃ β, π = κ :: β) ∨ ∀ β, π ≠ κ :: β.
Proof.
  destruct π as [|κ' β]; [right; intros β; discriminate|].
  destruct (decide (κ' = κ)) as [->|Hne]; [left; by exists β|]. right. intros β' [= ? _]. done.
Qed.

(** The replacement stands forward of [c], with the same projection
    domain: [c_K ≤ g] by the traversal. *)
Lemma field_curle {DD : Decls} S ρ c κ cK τ' g :
  proj c [κ] = Some cK → VWF DD S ρ cK τ' g → CurLe c (replace c κ g).
Proof.
  intros HcK Hv. apply (CurLe_replace c κ cK); [by rewrite <-proj_single|].
  exact (proj1 (vwf_curle _ _ _ _ _ Hv)).
Qed.

(** Read backward: where the later cursor is defined, so is the earlier,
    at or below. *)
Lemma fld_curle_back c c' π i' : CurLe c c' → root_at c' π = Some i' → ∃ i, root_at c π = Some i ∧ i ≤ i'.
Proof.
  intros H Hi'. destruct (H π) as [D L].
  assert (Hs : is_Some (root_at c π)) by (apply root_at_is_Some, D, root_at_is_Some; by eexists).
  destruct Hs as [i Hi]. exists i. split; [done|]. by apply L.
Qed.

(** ** Field chains, read link by link *)

Lemma fld_fpc_iff C1 ρ' ls : FieldPosChain C1 ρ' ls ↔
  ls ≠ [] ∧ Forall (λ l, loc_pos l = ρ') ls ∧ ∀ i a b, ls !! i = Some a → ls !! S i = Some b → FieldPred C1 a b.
Proof.
  unfold FieldPosChain, PosChain. split; [intros [(Hne & Hf & _) Hl]; by split_and!|].
  intros (Hne & Hf & Hl). split_and!; try done. intros i a b Ha Hb. apply FieldPred_Pred. by apply (Hl i).
Qed.

Lemma fld_fpc_prefix C1 ρ' ls b : FieldPosChain C1 ρ' (ls ++ [b]) → ls ≠ [] → FieldPosChain C1 ρ' ls.
Proof.
  intros Hc Hne. apply fld_fpc_iff in Hc as (_ & Hf & Hl). apply fld_fpc_iff.
  split_and!; [done|by apply Forall_app in Hf as [? _]|].
  intros i a b' Ha Hb. apply (Hl i); rewrite lookup_app_l; try done; by eapply lookup_lt_Some.
Qed.

(** The last link of a chain extended by [b] arrives at [b]. *)
Lemma fld_last_link C1 ρ' ls b a : FieldPosChain C1 ρ' (ls ++ [b]) → last ls = Some a → FieldPred C1 a b.
Proof.
  intros [_ Hl] Ha. apply last_Some in Ha as (ls' & ->). apply (Hl (length ls')).
  - rewrite <-app_assoc, lookup_app_r by lia. by rewrite Nat.sub_diag.
  - rewrite lookup_app_r by (rewrite length_app; simpl; lia).
    by replace (S (length ls') - length (ls' ++ [a])) with 0 by (rewrite length_app; simpl; lia).
Qed.

(** An entry with no successor is the last. *)
Lemma fld_last_at (ls : list Loc) i a : ls !! i = Some a → ls !! S i = None → last ls = Some a.
Proof.
  intros Ha Hn. pose proof (lookup_lt_Some _ _ _ Ha). apply lookup_ge_None in Hn. rewrite last_lookup.
  by replace (pred (length ls)) with i by lia.
Qed.

Lemma fld_joined_sym C1 ρ' x y : FieldJoined C1 ρ' x y → FieldJoined C1 ρ' y x.
Proof. intros (ls & l0 & lk & Hc & H0 & Hk & Hxy). exists ls, l0, lk. split_and!; [done|done|done|tauto]. Qed.

Lemma fld_joined_sym_iff C1 ρ' x y : FieldJoined C1 ρ' x y ↔ FieldJoined C1 ρ' y x.
Proof. split; apply fld_joined_sym. Qed.

(** ** Resolutions, the field value, allocated positions, formation *)

Section field.
  Context {DD : Decls} {Θ : Theta}.

  (** A resolution on the fresh atom: the projection of [c[κ := g]] along
      a path of [τ_p], below [ρ]. *)
  Theorem field_mres_new M Lf ρ τp c κ g q c' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp →
    MRes DD Θ (<[MkLoc Lf ρ := replace c κ g]> M) (MkLoc Lf q) c' ↔
    ∃ πc, q = pos_extend ρ πc ∧ PathOf DD τp πc ∧ proj (replace c κ g) πc = Some c'.
  Proof.
    intros HM (τR & HR & Ht). pose proof (MRes_insert_new (DD := DD) (Θ := Θ) M (MkLoc Lf ρ) (replace c κ g) q c'
      (AtomFresh_names M Lf HM)) as E. simpl in E. rewrite E. split.
    - intros (Hr & π1 & τR' & τ0 & Hp & HΘ & Ht' & Hpo & Hc). rewrite HR in HΘ. injection HΘ as <-.
      rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hpo. exists π1. split_and!; [|done|done].
      destruct q as [qr qp]. unfold pos_extend. simpl in *. by subst.
    - intros (πc & -> & Hpo & Hc). split; [done|]. exists πc, τR, τp. by split_and!.
  Qed.

  Lemma field_mres_at M Lf ρ τp c κ g πc c' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp →
    MRes DD Θ (<[MkLoc Lf ρ := replace c κ g]> M) (MkLoc Lf (pos_extend ρ πc)) c' ↔
    PathOf DD τp πc ∧ proj (replace c κ g) πc = Some c'.
  Proof.
    intros HM HT. rewrite (field_mres_new M Lf ρ τp c κ g _ c' HM HT). split.
    - intros (πc' & Heq & Hp & Hc). apply pos_extend_inj in Heq as ->. done.
    - intros [Hp Hc]. by exists πc.
  Qed.

  (** The new key resolves to the replacement. *)
  Theorem field_mres_root M Lf ρ τp c κ g :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp →
    MRes DD Θ (<[MkLoc Lf ρ := replace c κ g]> M) (MkLoc Lf ρ) (replace c κ g).
  Proof.
    intros HM HT. pose proof (proj2 (field_mres_at M Lf ρ τp c κ g [] (replace c κ g) HM HT)
      (conj (PathOf_nil _ _) eq_refl)) as H.
    by rewrite pos_extend_nil in H.
  Qed.

  (** Every resolution on another atom is [M]'s. *)
  Theorem field_mres_old M Lf ρ c κ g l c' :
    loc_atom l ≠ Lf → MRes DD Θ (<[MkLoc Lf ρ := replace c κ g]> M) l c' ↔ MRes DD Θ M l c'.
  Proof. intros Hl. by apply (MRes_off (λ a, a = Lf) M); [apply MAgreeOff_insert|]. Qed.

  (** A resolved cursor at [ρ] is a cursor of [τ_p]. *)
  Lemma field_cursor M L ρ τp c : MWF DD Θ M → TyAt DD Θ ρ τp → MRes DD Θ M (MkLoc L ρ) c → IsCursor DD τp c.
  Proof.
    intros Hwf (τR & HR & Ht) Hc. destruct (MRes_typed M _ c (proj1 Hwf) Hc) as (τR' & τ0 & HR' & Ht' & Hcur).
    simpl in *. rewrite HR in HR'. injection HR' as <-. by rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hcur.
  Qed.

  (** The key [c] carries is a factored position of [τ_p] ... *)
  Lemma field_infac τp c κ cK : IsCursor DD τp c → proj c [κ] = Some cK → InFac DD τp κ.
  Proof. intros Hcur HcK. apply (IsCursor_dom _ _ _ Hcur). rewrite <-proj_single, HcK. by eexists. Qed.

  (** ... so the type at [ρ.κ] is [τ' = TypeOfField(K,j)]. *)
  Lemma field_tyat_child ρ τp K j τ' :
    TyAt DD Θ ρ τp → InFac DD τp (MkKey K j) → TypeOfField DD K j τ' → TyAt DD Θ (pos_child ρ (MkKey K j)) τ'.
  Proof.
    intros (τR & HR & Ht) Hf Htf. exists τR. unfold pos_child, pos_extend. simpl. split; [done|].
    apply (TypeAt_app _ _ τp); [done|]. eapply TypeAt_cons; [exact Hf|exact Htf|apply TypeAt_nil].
  Qed.

  (** The replacement is a cursor of [τ_p]: [g] is a cursor of [τ'], the
      traversal's own type, and [τ' = TypeOfField(K,j)]. *)
  Lemma field_IsCursor S ρ τp c K j cK τ' g :
    IsCursor DD τp c → TypeOfField DD K j τ' → proj c [MkKey K j] = Some cK → VWF DD S ρ cK τ' g →
    IsCursor DD τp (replace c (MkKey K j) g).
  Proof.
    intros Hcur Htf HcK Hv.
    exact (replace_IsCursor _ _ _ _ _ Hcur (field_infac _ _ _ _ Hcur HcK) Htf (proj2 (VWF_sorts _ _ _ _ _ Hv))).
  Qed.

  (** The field value: [M(L_0^{ρ.κ}) = c↓κ]. *)
  Theorem field_value_mres M S C L0 L' ρ τp K j τ' c cK :
    MWF DD Θ M → CReal DD Θ S C M → TyAt DD Θ ρ τp → TypeOfField DD K j τ' →
    FieldChain DD C (MkLoc L0 ρ) K j (MkLoc L' ρ) → MRes DD Θ M (MkLoc L' ρ) c → proj c [MkKey K j] = Some cK →
    MRes DD Θ M (MkLoc L0 (pos_child ρ (MkKey K j))) cK.
  Proof.
    intros Hwf Hcr HT Htf (Hj & _ & Ls & Hlen & H0 & Hj1 & Hlinks) Hc HcK. cbn [loc_atom loc_pos] in *.
    set (ls := λ i, default L0 (Ls !! i)).
    assert (Hls : ∀ i a, Ls !! i = Some a → ls i = a) by (intros i a Ha; unfold ls; by rewrite Ha).
    (* [M] resolves [L_0^ρ]: at [j = 1] it is [L'^ρ]; else the first link
       names it. *)
    assert (Hx0 : ∃ c0, MRes DD Θ M (MkLoc L0 ρ) c0).
    { destruct (decide (j = 1)) as [->|Hne].
      - simpl in Hj1. rewrite H0 in Hj1. injection Hj1 as <-. by exists c.
      - destruct (Hlinks 1 ltac:(lia) ltac:(lia)) as (a1 & a0 & τ1 & _ & Ha0 & _ & Hc1). simpl in Ha0.
        rewrite H0 in Ha0. injection Ha0 as <-.
        apply Hcr, Realizes_Field_iff in Hc1 as (_ & _ & c' & _ & _ & _ & Hm & _). by exists c'. }
    destruct Hx0 as [c0 Hc0].
    pose proof (field_cursor M L' ρ τp c Hwf HT Hc) as Hcur.
    pose proof (field_infac τp c _ cK Hcur HcK) as Hf.
    destruct (proj2 (IsCursor_dom _ _ (MkKey K j) (field_cursor M L0 ρ τp c0 Hwf HT Hc0)) Hf) as [cκ Hcκ].
    rewrite <-proj_single in Hcκ.
    (* The links replace only the keys [(K,1) … (K,j-1)]. *)
    assert (Hl : ∀ i, 1 ≤ i → i ≤ j - 1 →
      ∃ ki t, ki ≠ j ∧ C !! MkLoc (ls i) ρ = Some (LAdvField (MkLoc (ls (i - 1)) ρ) K ki t)).
    { intros i Hi1 Hi2. destruct (Hlinks i Hi1 Hi2) as (a & b & τi & Ha & Hb & _ & Hci).
      exists i, (MkLTy τi (MkLoc L0 (pos_extend ρ [MkKey K i]))). split; [lia|]. by rewrite (Hls _ _ Ha), (Hls _ _ Hb). }
    assert (Hl0 : MRes DD Θ M (MkLoc (ls 0) ρ) c0) by (by rewrite (Hls _ _ H0)).
    destruct (proj_preserved S C M ρ K j ls (j - 1) c0 cκ (proj2 Hwf) Hcr Hl Hl0 Hcκ (j - 1) ltac:(lia))
      as (ci & Hci & Hpi).
    rewrite (Hls _ _ Hj1) in Hci. rewrite (MRes_functional _ _ _ _ (proj2 Hwf) Hci Hc), HcK in Hpi.
    injection Hpi as <-. unfold pos_child. apply (MRes_extend_path M L0 ρ c0 τp); [done|done| |done].
    eapply PathOf_cons; [exact Hf|exact Htf|apply PathOf_nil].
  Qed.

  (** The field value's end cursor is [g]. *)
  Theorem field_endof M S C L0 L' ρ τp K j τ' c cK g :
    MWF DD Θ M → CReal DD Θ S C M → TyAt DD Θ ρ τp → TypeOfField DD K j τ' →
    FieldChain DD C (MkLoc L0 ρ) K j (MkLoc L' ρ) → MRes DD Θ M (MkLoc L' ρ) c → proj c [MkKey K j] = Some cK →
    VWF DD S (pos_child ρ (MkKey K j)) cK τ' g →
    EndOf DD Θ S M (MkLoc L0 (pos_child ρ (MkKey K j))) g.
  Proof.
    intros Hwf Hcr HT Htf Hch Hc HcK Hv. exists cK, τ'. split_and!; [|cbn [loc_pos]|exact Hv].
    - exact (field_value_mres M S C L0 L' ρ τp K j τ' c cK Hwf Hcr HT Htf Hch Hc HcK).
    - apply (field_tyat_child ρ τp K j τ' HT); [|done].
      exact (field_infac τp c _ cK (field_cursor M L' ρ τp c Hwf HT Hc) HcK).
  Qed.

  (** lem:allocpos-step, item allocstep:field: the allocated positions do
      not move. A new resolution at [ρ.π_c] projects [c[κ := g]], so [c]
      projects there too (the same projection domain), and [L'] resolves
      it. *)
  Theorem lem_allocpos_step_field M S Lf L' ρ τp c κ cK τ' g ρ' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp → MRes DD Θ M (MkLoc L' ρ) c →
    proj c [κ] = Some cK → VWF DD S (pos_child ρ κ) cK τ' g →
    AllocPos DD Θ (<[MkLoc Lf ρ := replace c κ g]> M) ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros HM HT Hc HcK Hv. split; [|apply AllocPos_insert_mono, AtomFresh_names, HM].
    intros (Lx & c' & Hm). destruct (decide (Lx = Lf)) as [->|HL].
    - apply (field_mres_new M Lf ρ τp c κ g ρ' c' HM HT) in Hm as (πc & -> & Hp & Hc').
      destruct (proj2 (proj1 (field_curle S _ c κ cK τ' g HcK Hv πc)) (ex_intro _ c' Hc')) as [c2 Hc2].
      exists L', c2. by apply (MRes_extend_path M L' ρ c τp).
    - exists Lx, c'. by rewrite <-(field_mres_old M Lf ρ c κ g (MkLoc Lx ρ') c' HL).
  Qed.

  (** Hence the write log carries over. *)
  Theorem field_wlog M S Lf ρ c κ g :
    NAtom Lf ∉ menv_names M → WLog (AllocPos DD Θ M) S →
    WLog (AllocPos DD Θ (<[MkLoc Lf ρ := replace c κ g]> M)) S.
  Proof. intros HM. exact (WLog_insert M (MkLoc Lf ρ) (replace c κ g) S (AtomFresh_names M Lf HM)). Qed.

  (** Formation: [c[κ := g]] is a cursor of [τ_p]. *)
  Theorem field_mwf M S Lf L' ρ τp c K j cK τ' g :
    MWF DD Θ M → TyAt DD Θ ρ τp → MRes DD Θ M (MkLoc L' ρ) c → TypeOfField DD K j τ' →
    proj c [MkKey K j] = Some cK → VWF DD S (pos_child ρ (MkKey K j)) cK τ' g → NAtom Lf ∉ menv_names M →
    MWF DD Θ (<[MkLoc Lf ρ := replace c (MkKey K j) g]> M).
  Proof.
    intros Hwf HT Hc Htf HcK Hv HM. pose proof (field_cursor M L' ρ τp c Hwf HT Hc) as Hcur.
    destruct HT as (τR & HR & Ht). destruct ρ as [R π].
    exact (MWF_extend M Lf R π _ τR τp Hwf (AtomFresh_names M Lf HM) HR Ht
      (field_IsCursor _ _ _ _ _ _ _ _ _ Hcur Htf HcK Hv)).
  Qed.
End field.

(** ** The fourteen clauses *)

Section clauses.
  Context {DD : Decls} {Θ : Theta}.
  Context (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store)
    (L' L0 Lf : Atom) (K : Con) (j : nat) (ρ : Pos) (τR τp τ' : Ty) (c cK g : cursor) (A0 : AEnv).
  Context (HMwf : MWF DD Θ M) (HR : Θ !! pos_region ρ = Some τR) (Hτp : TypeAt DD τR (pos_path ρ) τp)
    (HAo : ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ))) (HL'N : MkLoc L' ρ ∈ N)
    (HU0 : MkLoc L0 (pos_child ρ (MkKey K j)) ∈ U) (Htf : TypeOfField DD K j τ')
    (Hch : FieldChain DD C (MkLoc L0 ρ) K j (MkLoc L' ρ)) (Hc : MRes DD Θ M (MkLoc L' ρ) c)
    (HcK : proj c [MkKey K j] = Some cK) (Hv : VWF DD S (pos_child ρ (MkKey K j)) cK τ' g)
    (HA0 : a_point DD Θ A (pos_region ρ) (pos_path ρ) Lf = Some A0)
    (HM : NAtom Lf ∉ menv_names M) (HΣ : NAtom Lf ∉ locset_names Σ) (HC : NAtom Lf ∉ cenv_names C)
    (HA : ¬ AEnvOcc A (NAtom Lf)) (HN : NAtom Lf ∉ locset_names N) (HU : NAtom Lf ∉ locset_names U)
    (Hcr : CReal DD Θ S C M) (Hawf : AllocWF DD Θ S M A N) (Hemax : EntryMax DD Θ A M N)
    (Hmf : MemberFront DD Θ S A M N U) (Hcent : ChainsEntry DD Θ C A N).

  Local Notation M'' := (<[MkLoc Lf ρ := replace c (MkKey K j) g]> M).
  Local Notation C'' :=
    (<[MkLoc Lf ρ := LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))]> C).
  Local Notation N'' := (N ∪ {[MkLoc Lf ρ]}).

  (** *** Readings at the new state *)

  Lemma fld_ρ : MkPos (pos_region ρ) (pos_path ρ) = ρ.
  Proof. by destruct ρ. Qed.

  Lemma fld_tyat : TyAt DD Θ ρ τp.
  Proof. by exists τR. Qed.

  Lemma fld_agree : MAgreeOff (λ a, a = Lf) M M''.
  Proof. by apply MAgreeOff_insert. Qed.

  Lemma fld_old l : loc_atom l ≠ Lf → ∀ c', MRes DD Θ M'' l c' ↔ MRes DD Θ M l c'.
  Proof. exact (MRes_off _ _ _ fld_agree l). Qed.

  Lemma fld_cursor : IsCursor DD τp c.
  Proof. exact (field_cursor M L' ρ τp c HMwf fld_tyat Hc). Qed.

  Lemma fld_rcursor : IsCursor DD τp (replace c (MkKey K j) g).
  Proof. exact (field_IsCursor S _ τp c K j cK τ' g fld_cursor Htf HcK Hv). Qed.

  Lemma fld_mwf : MWF DD Θ M''.
  Proof. exact (field_mwf M S Lf L' ρ τp c K j cK τ' g HMwf fld_tyat Hc Htf HcK Hv HM). Qed.

  Lemma fld_fun l c1 c2 : MRes DD Θ M'' l c1 → MRes DD Θ M'' l c2 → c1 = c2.
  Proof. exact (MRes_functional _ _ _ _ (proj2 fld_mwf)). Qed.

  Lemma fld_fun_old l c1 c2 : MRes DD Θ M l c1 → MRes DD Θ M l c2 → c1 = c2.
  Proof. exact (MRes_functional _ _ _ _ (proj2 HMwf)). Qed.

  Lemma fld_root : MRes DD Θ M'' (MkLoc Lf ρ) (replace c (MkKey K j) g).
  Proof. exact (field_mres_root M Lf ρ τp c _ g HM fld_tyat). Qed.

  Lemma fld_root_fun c' : MRes DD Θ M'' (MkLoc Lf ρ) c' → c' = replace c (MkKey K j) g.
  Proof. intros Hm. exact (fld_fun _ _ _ Hm fld_root). Qed.

  Lemma fld_curle : CurLe c (replace c (MkKey K j) g).
  Proof. exact (field_curle S _ c _ cK τ' g HcK Hv). Qed.

  Lemma fld_tyat_child : TyAt DD Θ (pos_child ρ (MkKey K j)) τ'.
  Proof. exact (field_tyat_child ρ τp K j τ' fld_tyat (field_infac τp c _ cK fld_cursor HcK) Htf). Qed.

  Lemma fld_endof : EndOf DD Θ S M (MkLoc L0 (pos_child ρ (MkKey K j))) g.
  Proof. exact (field_endof M S C L0 L' ρ τp K j τ' c cK g HMwf Hcr fld_tyat Htf Hch Hc HcK Hv). Qed.

  (** A path of [τ_p] inside [κ]'s sub-vector continues by a path of [τ']. *)
  Lemma fld_path_in β : PathOf DD τp (MkKey K j :: β) → PathOf DD τ' β.
  Proof. intros (_ & τj & Hj & Hβ)%PathOf_cons_inv. by rewrite (TypeOfField_functional _ _ _ _ Hj Htf) in Hβ. Qed.

  Lemma fld_L' : L' ≠ Lf.
  Proof. exact (aenv_fresh_observe DD Θ A Lf _ _ _ HA HAo). Qed.

  Lemma fld_Σ l : l ∈ Σ → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma fld_N l : l ∈ N → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma fld_U l : l ∈ U → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma fld_ckey l le : C !! l = Some le → loc_atom l ≠ Lf.
  Proof. by apply cenv_fresh_key. Qed.
  Lemma fld_csrc l le l' : C !! l = Some le → le_source le = Some l' → loc_atom l' ≠ Lf.
  Proof. by apply cenv_fresh_source. Qed.
  Lemma fld_obs_old R' π' E : Observe DD Θ A R' π' (OLoc E) → loc_atom E ≠ Lf.
  Proof. by apply aenv_fresh_observe. Qed.

  (** awf:above-mark of the input at its entry [L'^ρ]: [c(ε) > MaxIdx(ρ)]. *)
  Lemma fld_hi : (Z.of_nat (cur_idx c) > max_idx S ρ)%Z.
  Proof.
    destruct (proj2 Hawf _ _ _ HAo) as (c0 & τ0 & Hc0 & _ & _ & Hpd). rewrite (fld_fun_old _ _ _ Hc0 Hc) in Hpd.
    specialize (Hpd HL'N). unfold EntryPending in Hpd. by rewrite fld_ρ in Hpd.
  Qed.

  (** *** The pending set [N''] *)

  Lemma fld_N''_old x : loc_atom x ≠ Lf → x ∈ N'' ↔ x ∈ N.
  Proof.
    intros Hx. rewrite elem_of_union, elem_of_singleton. split; [intros [?| ->]; [done|by destruct Hx]|by left].
  Qed.

  Lemma fld_N''_Lf x : loc_atom x = Lf → x ∈ N'' ↔ x = MkLoc Lf ρ.
  Proof.
    intros Hx. rewrite elem_of_union, elem_of_singleton.
    split; [intros [Hn|?]; [exfalso; by apply (fld_N x Hn)|done]|by right].
  Qed.

  Lemma fld_N''_off x : loc_pos x ≠ ρ → x ∈ N'' ↔ x ∈ N.
  Proof.
    intros Hx. rewrite elem_of_union, elem_of_singleton. split; [intros [?| ->]; [done|by destruct Hx]|by left].
  Qed.

  (** *** The allocation environment [A0] *)

  Lemma fld_obs_new : Observe DD Θ A0 (pos_region ρ) (pos_path ρ) (OLoc (MkLoc Lf ρ)).
  Proof. pose proof (a_point_observe_at _ _ _ _ _ HA0) as H. by rewrite fld_ρ in H. Qed.

  (** An observation of [A0]: [L_f^ρ] at [ρ], or [A]'s own elsewhere. *)
  Lemma fld_obs_cases R' π' E : Observe DD Θ A0 R' π' (OLoc E) →
    (MkPos R' π' = ρ ∧ E = MkLoc Lf ρ) ∨ (MkPos R' π' ≠ ρ ∧ Observe DD Θ A R' π' (OLoc E)).
  Proof.
    intros Ho. destruct (decide (MkPos R' π' = ρ)) as [Hq|Hq].
    - left. split; [done|]. assert (R' = pos_region ρ) as -> by (by rewrite <-Hq).
      assert (π' = pos_path ρ) as -> by (by rewrite <-Hq).
      by injection (Observe_functional _ _ _ _ _ Ho fld_obs_new).
    - right. split; [done|]. destruct (decide (R' = pos_region ρ)) as [->|HR'].
      + assert (Hπ : π' ≠ pos_path ρ) by (intros ->; apply Hq, fld_ρ).
        exact (proj1 (a_point_observe_ne _ _ _ _ _ π' _ HA0 Hπ) Ho).
      + exact (proj1 (a_point_other _ _ _ _ _ R' π' _ HA0 HR') Ho).
  Qed.

  Lemma fld_unstarted R' : A0 !! R' = Some Unstarted → R' ≠ pos_region ρ ∧ A !! R' = Some Unstarted.
  Proof.
    apply a_point_Some in HA0 as (τR' & f & _ & _ & _ & ->).
    destruct (decide (R' = pos_region ρ)) as [->|Hne]; [by rewrite lookup_insert|].
    rewrite lookup_insert_ne by exact (not_eq_sym Hne). done.
  Qed.

  (** *** The input clauses at the input entry *)

  (** The frontier at the new entry is its own binding (it is pending). *)
  Lemma fld_front cf : Front DD Θ S M'' N'' (MkLoc Lf ρ) cf → cf = replace c (MkKey K j) g.
  Proof.
    intros (c0 & Hm & [[Hn _]|[_ ->]]).
    - exfalso. apply Hn. apply elem_of_union. right. by apply elem_of_singleton.
    - exact (fld_root_fun c0 Hm).
  Qed.

  Lemma fld_front_new : Front DD Θ S M'' N'' (MkLoc Lf ρ) (replace c (MkKey K j) g).
  Proof. apply Front_pending; [set_solver|exact fld_root]. Qed.

  (** swf:entry-max of the input at [L'^ρ]: every member of [N] at [ρ] is
      at or below [c(ε)]. *)
  Lemma fld_entrymax_root x cx : x ∈ N → loc_pos x = ρ → MRes DD Θ M x cx → cur_idx cx ≤ cur_idx c.
  Proof. intros Hx Hp Hm. apply (Hemax _ _ _ x cx c HAo Hx); [by rewrite Hp, fld_ρ|done|done]. Qed.

  (** swf:member-front of the input at [L'^ρ], whose frontier is [c]. *)
  Lemma fld_mf_root x cb τ π' : x ∈ N ∪ U → loc_pos x = ρ → MemBoundary DD Θ S M N U x cb → TyAt DD Θ ρ τ →
    PathOf DD τ π' → ∃ kb kf, root_at cb π' = Some kb ∧ root_at c π' = Some kf ∧ kb ≤ kf.
  Proof.
    intros Hx Hp Hb HT Hπ. assert (Hd : MDef DD Θ M x) by (destruct Hb as [[_ ?]|[_ (c0 & _ & ? & _)]]; by eexists).
    destruct (Hmf _ _ _ x HAo Hx ltac:(by rewrite Hp, fld_ρ) Hd) as [_ Hall].
    apply (Hall cb c τ π' Hb); [by apply Front_pending|by rewrite fld_ρ|done].
  Qed.

  Lemma fld_boundary_old lx cb : loc_atom lx ≠ Lf → MemBoundary DD Θ S M'' N'' U lx cb → MemBoundary DD Θ S M N U lx cb.
  Proof.
    intros Hx [[Hn Hm]|[Hu He]].
    - left. split; [by apply (fld_N''_old lx Hx)|by apply (fld_old lx Hx)].
    - right. split; [done|by apply (EndOf_off _ _ _ fld_agree S lx Hx)].
  Qed.

  (** *** The constraint environment [C''] *)

  Lemma fld_C_none : C !! MkLoc Lf ρ = None.
  Proof. by apply (cenv_fresh_lookup C Lf). Qed.

  Lemma fld_C_old l le : C !! l = Some le → C'' !! l = Some le.
  Proof. intros Hl. rewrite lookup_insert_ne; [done|]. intros <-. by rewrite fld_C_none in Hl. Qed.

  (** [L'^ρ] is no source of [C]: the input's third chains conjunct at
      the pending entry. *)
  Lemma fld_L'_nosrc : ¬ InSources C (MkLoc L' ρ).
  Proof. exact (Hcent _ _ _ HAo HL'N). Qed.

  (** The links of [C'']: [C]'s and the new one, from [L'^ρ] to [L_f^ρ]. *)
  Lemma fld_fieldpred a b : FieldPred C'' a b ↔ FieldPred C a b ∨ (a = MkLoc L' ρ ∧ b = MkLoc Lf ρ).
  Proof.
    unfold FieldPred. split.
    - intros [Hp (K' & k & t & Hb)]. apply lookup_insert_Some in Hb as [[<- [= <- _ _ _]]|[_ Hb]].
      + by right.
      + left. split; [done|]. eauto.
    - intros [[Hp (K' & k & t & Hb)]|[-> ->]].
      + split; [done|]. exists K', k, t. by apply fld_C_old.
      + split; [done|]. eexists _, _, _. by rewrite lookup_insert.
  Qed.

  (** No link leaves a location on [L_f]. *)
  Lemma fld_no_out a b : loc_atom a = Lf → ¬ FieldPred C'' a b.
  Proof.
    intros Ha Hp. apply fld_fieldpred in Hp as [[_ (K' & k & t & Hb)]|[-> _]].
    - exact (fld_csrc b _ a Hb eq_refl Ha).
    - by apply fld_L'.
  Qed.

  Lemma fld_Lf_end ρ' ls i a : FieldPosChain C'' ρ' ls → ls !! i = Some a → loc_atom a = Lf → ls !! Datatypes.S i = None.
  Proof.
    intros [_ Hl] Hi Ha. destruct (ls !! Datatypes.S i) as [b|] eqn:Hb; [|done]. exfalso.
    by apply (fld_no_out a b Ha), (Hl i).
  Qed.

  (** [L'^ρ] ends every field chain of [C]. *)
  Lemma fld_L'_end ρ' ls i : FieldPosChain C ρ' ls → ls !! i = Some (MkLoc L' ρ) → ls !! Datatypes.S i = None.
  Proof.
    intros [_ Hl] Hi. destruct (ls !! Datatypes.S i) as [b|] eqn:Hb; [|done]. exfalso.
    destruct (Hl i _ _ Hi Hb) as [_ (K' & k & t & Hb')]. apply fld_L'_nosrc. by exists b, (LAdvField (MkLoc L' ρ) K' k t).
  Qed.

  Lemma fld_chain_old ρ' ls : FieldPosChain C'' ρ' ls → MkLoc Lf ρ ∉ ls → FieldPosChain C ρ' ls.
  Proof.
    intros Hc' Hno. apply fld_fpc_iff in Hc' as (Hne & Hf & Hl). apply fld_fpc_iff. split_and!; [done|done|].
    intros i a b Ha Hb. destruct (proj1 (fld_fieldpred a b) (Hl i a b Ha Hb)) as [?|[_ ->]]; [done|].
    exfalso. apply Hno. by eapply elem_of_list_lookup_2.
  Qed.

  Lemma fld_chain_new ρ' ls : FieldPosChain C ρ' ls → FieldPosChain C'' ρ' ls.
  Proof.
    intros Hc'. apply fld_fpc_iff in Hc' as (Hne & Hf & Hl). apply fld_fpc_iff. split_and!; [done|done|].
    intros i a b Ha Hb. apply fld_fieldpred. left. by apply (Hl i).
  Qed.

  (** A chain of [C] ending at [L'^ρ], extended by the new link. *)
  Lemma fld_chain_snoc ls : FieldPosChain C ρ ls → last ls = Some (MkLoc L' ρ) →
    FieldPosChain C'' ρ (ls ++ [MkLoc Lf ρ]).
  Proof.
    intros Hc' Hlast. apply fld_fpc_iff in Hc' as (Hne & Hf & Hl). apply fld_fpc_iff. split_and!.
    - intros H. apply app_eq_nil in H as [_ H]. discriminate.
    - apply Forall_app. split; [done|]. by apply Forall_singleton.
    - intros i a b Ha Hb. apply fld_fieldpred. pose proof (lookup_lt_Some _ _ _ Hb) as Hlt.
      rewrite length_app in Hlt. simpl in Hlt.
      destruct (decide (Datatypes.S i < length ls)) as [Hi|Hi].
      + left. rewrite lookup_app_l in Ha by lia. rewrite lookup_app_l in Hb by lia. by apply (Hl i).
      + right. rewrite lookup_app_l in Ha by lia. rewrite lookup_app_r in Hb by lia.
        replace (Datatypes.S i - length ls) with 0 in Hb by lia. simpl in Hb. injection Hb as <-. split; [|done].
        rewrite last_lookup in Hlast. replace (pred (length ls)) with i in Hlast by lia. congruence.
  Qed.

  (** A chain between two locations on old atoms does not reach [L_f]: it
      stands only last in a chain. *)
  Lemma fld_joined_old ρ' x y : loc_atom x ≠ Lf → loc_atom y ≠ Lf → FieldJoined C'' ρ' x y ↔ FieldJoined C ρ' x y.
  Proof.
    intros Hx Hy. split; intros (ls & l0 & lk & Hc' & H0 & Hk & Hxy); exists ls, l0, lk; split_and!; try done.
    - apply fld_chain_old; [done|]. intros Hin. apply elem_of_list_lookup_1 in Hin as [i Hi].
      rewrite (fld_last_at ls i _ Hi (fld_Lf_end ρ' ls i _ Hc' Hi eq_refl)) in Hk. injection Hk as <-.
      destruct Hxy as [[_ <-]|[_ <-]]; [by destruct Hy|by destruct Hx].
    - by apply fld_chain_new.
  Qed.

  (** A chain of [C''] joining [L_f^ρ] to an old location is a chain of [C]
      joining [L'^ρ] to it, extended by the new link; at [y = L'^ρ] the
      one-link chain. *)
  Lemma fld_joined_new y : loc_atom y ≠ Lf → FieldJoined C'' ρ (MkLoc Lf ρ) y ↔ FieldJoined C ρ (MkLoc L' ρ) y.
  Proof.
    intros Hy. split.
    - intros (ls & l0 & lk & Hc' & H0 & Hk & Hxy). rewrite head_lookup in H0.
      assert (Hends : l0 = y ∧ lk = MkLoc Lf ρ).
      { destruct Hxy as [[-> ->]|[-> ->]]; [|by split]. exfalso. apply Hy.
        rewrite (fld_last_at ls 0 _ H0 (fld_Lf_end ρ ls 0 _ Hc' H0 eq_refl)) in Hk. by injection Hk as <-. }
      destruct Hends as [-> ->]. apply last_Some in Hk as (ls' & ->).
      assert (Hne : ls' ≠ []).
      { intros ->. simpl in H0. injection H0 as <-. by destruct Hy. }
      assert (Hlen : 0 < length ls') by (destruct ls'; [done|simpl; lia]).
      destruct (last ls') as [a|] eqn:Ha; [|by apply last_None in Ha].
      pose proof (fld_last_link _ _ _ _ _ Hc' Ha) as Hlink.
      apply fld_fieldpred in Hlink as [[_ (K' & k & t & Hb)]|[-> _]]; [by rewrite fld_C_none in Hb|].
      exists ls', y, (MkLoc L' ρ). split_and!.
      + apply fld_chain_old; [by apply (fld_fpc_prefix _ _ _ (MkLoc Lf ρ))|]. intros Hin.
        apply elem_of_list_lookup_1 in Hin as [i Hi]. pose proof (lookup_lt_Some _ _ _ Hi).
        assert (Hn := fld_Lf_end ρ _ i _ Hc' ltac:(rewrite lookup_app_l by lia; exact Hi) eq_refl).
        apply lookup_ge_None in Hn. rewrite length_app in Hn. simpl in Hn. lia.
      + rewrite head_lookup. by rewrite lookup_app_l in H0 by lia.
      + done.
      + right. by split.
    - intros (ls & l0 & lk & Hc' & H0 & Hk & Hxy). rewrite head_lookup in H0.
      assert (Hends : l0 = y ∧ lk = MkLoc L' ρ).
      { destruct Hxy as [[-> ->]|[-> ->]]; [|by split].
        rewrite (fld_last_at ls 0 _ H0 (fld_L'_end ρ ls 0 Hc' H0)) in Hk. injection Hk as <-. by split. }
      destruct Hends as [-> ->]. exists (ls ++ [MkLoc Lf ρ]), y, (MkLoc Lf ρ). split_and!.
      + by apply fld_chain_snoc.
      + pose proof (lookup_lt_Some _ _ _ H0). rewrite head_lookup, lookup_app_l by lia. done.
      + apply last_snoc.
      + right. by split.
  Qed.

  (** Chain roots of [C] from a location on an old atom are [C'']'s: the
      sources of [C] are not on [L_f]. *)
  Lemma fld_chainroot l r : ChainRoot C l r → loc_atom l ≠ Lf → ChainRoot C'' l r.
  Proof.
    induction 1 as [l Hn|l l1 K' k t r Hl Hp _ IH]; intros Ha.
    - apply CR_base. intros (l' & K' & k & t & Hl). apply lookup_insert_Some in Hl as [[<- _]|[_ Hl]].
      + by destruct Ha.
      + apply Hn. by exists l', K', k, t.
    - apply (CR_step _ l l1 K' k t r); [by apply fld_C_old|done|]. apply IH. exact (fld_csrc l _ l1 Hl eq_refl).
  Qed.

  (** *** The clauses *)

  (** swf:complete, at [Σ] (no member on [L_f]). *)
  Lemma field_complete : Complete DD Θ S M Σ → Complete DD Θ S M'' Σ.
  Proof.
    intros H l Hl. destruct (H l Hl) as (c' & Hm & Hrest). exists c'. split; [|done].
    by rewrite (fld_old l (fld_Σ l Hl)).
  Qed.

  (** swf:constraints: the new entry asks
      [M''(L_f^ρ) = M''(L'^ρ)[κ := g]], [g] the end of the traversal from
      [M''(L'^ρ)↓κ] at [ρ.κ] and [τ']: the binding itself; every old entry
      as before. *)
  Lemma field_creal : CReal DD Θ S C'' M''.
  Proof.
    intros l le Hl. apply lookup_insert_Some in Hl as [[<- <-]|[_ Hl]].
    - apply Realizes_Field_iff. split; [done|]. exists (replace c (MkKey K j) g), c, cK, g.
      split_and!; [exact fld_root|by apply (fld_old (MkLoc L' ρ) fld_L')|done|exact Hv|done].
    - rewrite (Realizes_off (λ a, a = Lf) M M'' fld_agree S l le (fld_ckey l le Hl) (λ l' Hs, fld_csrc l le l' Hl Hs)).
      by apply Hcr.
  Qed.

  (** def:allocwf: awf:unstarted reads no position of [ρ]'s region ([R] is
      started at both states); awf:entry at [ρ] reaches awf:above-mark
      only, at [c]'s root index. *)
  Lemma field_allocwf : AllocWF DD Θ S M'' A0 N''.
  Proof.
    split.
    - intros R' HR' (Lx & π & c' & Hp & Hm). destruct (fld_unstarted R' HR') as [Hne HA'].
      destruct (decide (Lx = Lf)) as [->|HL].
      + apply (field_mres_new M Lf ρ τp c _ g _ c' HM fld_tyat) in Hm as (πc & Hq & _). apply Hne.
        by apply (f_equal pos_region) in Hq.
      + apply (proj1 Hawf R' HA'). exists Lx, π, c'. split; [done|].
        by rewrite <-(fld_old (MkLoc Lx (MkPos R' π)) HL).
    - intros R' π' E Ho. destruct (fld_obs_cases R' π' E Ho) as [[Hq ->]|[Hq Ho']].
      + exists (replace c (MkKey K j) g), τp. rewrite Hq. split_and!; [exact fld_root|exact fld_tyat| |].
        * intros Hn. exfalso. apply Hn. set_solver.
        * intros _. unfold EntryPending. rewrite field_root_idx. exact fld_hi.
      + destruct (proj2 Hawf R' π' E Ho') as (c' & τ'' & Hm & Ht & Hw & Hpd). pose proof (fld_obs_old R' π' E Ho') as HE.
        pose proof (f_equal loc_pos (Observe_loc _ _ _ _ Ho')) as HEp. simpl in HEp.
        assert (HNE : E ∈ N'' ↔ E ∈ N) by (apply fld_N''_off; by rewrite HEp).
        exists c', τ''. rewrite (fld_old E HE). split_and!; [done|done| |].
        * intros Hn. apply Hw. by rewrite <-HNE.
        * intros Hn. apply Hpd. by rewrite <-HNE.
  Qed.

  (** swf:nursery: the new member's root cell is [L'^ρ]'s, unwritten. *)
  Lemma field_nursery : Nursery DD Θ S M N → Nursery DD Θ S M'' N''.
  Proof.
    intros Hnur x Hx. destruct (decide (loc_atom x = Lf)) as [HL|HL].
    - apply (fld_N''_Lf x HL) in Hx as ->. destruct (Hnur _ HL'N) as (c0 & Hm & Hw).
      rewrite (fld_fun_old _ _ _ Hm Hc) in Hw. exists (replace c (MkKey K j) g). split; [exact fld_root|].
      cbn [loc_pos] in *. by rewrite field_root_idx.
    - apply (fld_N''_old x HL) in Hx. destruct (Hnur x Hx) as (c' & Hm & Hw). exists c'. by rewrite (fld_old x HL).
  Qed.

  (** swf:claims-walk, at [U]. *)
  Lemma field_walk : ClaimsWalk DD Θ S M U → ClaimsWalk DD Θ S M'' U.
  Proof.
    intros H l Hl. destruct (H l Hl) as (c' & Hm & Hrest). exists c'. split; [|done].
    by rewrite (fld_old l (fld_U l Hl)).
  Qed.

  (** swf:claims-cover: the allocated positions have not moved. *)
  Lemma field_cover : ClaimsCover DD Θ S M U → ClaimsCover DD Θ S M'' U.
  Proof.
    intros H ρ' i Ha Hi. apply (lem_allocpos_step_field M S Lf L' ρ τp c _ cK τ' g ρ' HM fld_tyat Hc HcK Hv) in Ha.
    destruct (H ρ' i Ha Hi) as (lu & π' & τ'' & c' & ce & k1 & k2 & Hu & Ht & Hpth & Hρ & Hm & He & H1 & H2 & Hk).
    pose proof (fld_U lu Hu) as HL. exists lu, π', τ'', c', ce, k1, k2.
    rewrite (fld_old lu HL), (EndOf_off _ _ _ fld_agree S lu HL). split_and!; try done; lia.
  Qed.

  (** swf:claims-disjoint: the same read sets. *)
  Lemma field_disjoint : ClaimsDisjoint DD Θ S M U → ClaimsDisjoint DD Θ S M'' U.
  Proof.
    intros H l1 l2 X1 X2 H1 H2 Hne Hr1 Hr2.
    rewrite (MemberReads_off _ _ _ fld_agree S l1 (fld_U l1 H1)) in Hr1.
    rewrite (MemberReads_off _ _ _ fld_agree S l2 (fld_U l2 H2)) in Hr2.
    by apply (H l1 l2).
  Qed.

  (** swf:chains, first conjunct. A pair with [L_f^ρ]: its root index is
      [c]'s, and its chains are those of [L'^ρ] extended by the new link,
      so the input's conjunct at [L'^ρ] answers. Other pairs are the
      input's: no chain between them reaches [L_f]. *)
  Lemma field_roots : ChainsRoots DD Θ C M N → ChainsRoots DD Θ C'' M'' N''.
  Proof.
    intros H x y cx cy Hx Hy Hp Hmx Hmy.
    destruct (decide (loc_atom x = Lf)) as [Hax|Hax]; destruct (decide (loc_atom y = Lf)) as [Hay|Hay].
    - apply (fld_N''_Lf x Hax) in Hx as ->. apply (fld_N''_Lf y Hay) in Hy as ->. rewrite (fld_fun _ _ _ Hmx Hmy).
      split; [intros _; by apply FieldJoined_refl|done].
    - apply (fld_N''_Lf x Hax) in Hx as ->. apply (fld_N''_old y Hay) in Hy. rewrite (fld_old y Hay) in Hmy.
      rewrite (fld_root_fun cx Hmx), field_root_idx. cbn [loc_pos] in Hp |- *.
      rewrite fld_joined_new by done. exact (H _ _ _ _ HL'N Hy Hp Hc Hmy).
    - apply (fld_N''_Lf y Hay) in Hy as ->. apply (fld_N''_old x Hax) in Hx. rewrite (fld_old x Hax) in Hmx.
      rewrite (fld_root_fun cy Hmy), field_root_idx. cbn [loc_pos] in Hp |- *. rewrite Hp.
      pose proof (H x (MkLoc L' ρ) cx c Hx HL'N Hp Hmx Hc) as E. rewrite Hp in E.
      transitivity (FieldJoined C ρ x (MkLoc L' ρ)); [exact E|].
      rewrite (fld_joined_sym_iff C), (fld_joined_sym_iff C''). symmetry. by apply fld_joined_new.
    - rewrite (fld_old x Hax) in Hmx. rewrite (fld_old y Hay) in Hmy. rewrite fld_joined_old by done.
      apply (H x y cx cy); [by apply (fld_N''_old x Hax)|by apply (fld_N''_old y Hay)|done|done|done].
  Qed.

  (** swf:chains, second conjunct: the new entry names [L'^ρ], which no
      entry of [C] names (the input's third conjunct at [L'^ρ]). *)
  Lemma field_uses : ChainsUses C N → ChainsUses C'' N''.
  Proof.
    intros H x l1 l2 le1 le2 Hx H1 H2 Hs1 Hs2.
    destruct (decide (l1 = MkLoc Lf ρ)) as [->|Hn1]; destruct (decide (l2 = MkLoc Lf ρ)) as [->|Hn2]; [done| | |].
    - exfalso. rewrite lookup_insert in H1. injection H1 as <-. simpl in Hs1. injection Hs1 as <-.
      rewrite lookup_insert_ne in H2 by exact (not_eq_sym Hn2). apply fld_L'_nosrc. by exists l2, le2.
    - exfalso. rewrite lookup_insert in H2. injection H2 as <-. simpl in Hs2. injection Hs2 as <-.
      rewrite lookup_insert_ne in H1 by exact (not_eq_sym Hn1). apply fld_L'_nosrc. by exists l1, le1.
    - rewrite lookup_insert_ne in H1 by exact (not_eq_sym Hn1). rewrite lookup_insert_ne in H2 by exact (not_eq_sym Hn2).
      apply (H x l1 l2 le1 le2); try done. by apply (fld_N''_old x (fld_csrc l1 le1 x H1 Hs1)).
  Qed.

  (** swf:chains, third conjunct: no source is on [L_f]; the new source
      [L'^ρ] stands at [ρ], whose entry is now [L_f^ρ]. *)
  Lemma field_entry : ChainsEntry DD Θ C'' A0 N''.
  Proof.
    intros R' π' E Ho HE (l1 & le & Hl1 & Hs). destruct (fld_obs_cases R' π' E Ho) as [[Hq ->]|[Hq Ho']].
    - apply lookup_insert_Some in Hl1 as [[<- <-]|[_ Hl1]].
      + simpl in Hs. apply fld_L'. congruence.
      + exact (fld_csrc l1 le _ Hl1 Hs eq_refl).
    - pose proof (f_equal loc_pos (Observe_loc _ _ _ _ Ho')) as HEp. simpl in HEp.
      assert (HEN : E ∈ N) by (apply (fld_N''_off E); [by rewrite HEp|done]).
      apply lookup_insert_Some in Hl1 as [[<- <-]|[_ Hl1]].
      + simpl in Hs. injection Hs as <-. simpl in HEp. apply Hq. by rewrite HEp.
      + apply (Hcent R' π' E Ho' HEN). by exists l1, le.
  Qed.

  Lemma field_chains : Chains DD Θ C A M N → Chains DD Θ C'' A0 M'' N''.
  Proof. intros (H1 & H2 & H3). split_and!; [by apply field_roots|by apply field_uses|apply field_entry]. Qed.

  (** swf:entry-max: at [ρ] the old members are at or below [c(ε)], the
      new entry's root index. *)
  Lemma field_entrymax : EntryMax DD Θ A0 M'' N''.
  Proof.
    intros R' π' E x cx cE Ho Hx Hp Hmx HmE. destruct (fld_obs_cases R' π' E Ho) as [[Hq ->]|[Hq Ho']].
    - rewrite (fld_root_fun cE HmE), field_root_idx. rewrite Hq in Hp.
      destruct (decide (loc_atom x = Lf)) as [Hax|Hax].
      + apply (fld_N''_Lf x Hax) in Hx as ->. rewrite (fld_root_fun cx Hmx), field_root_idx. lia.
      + rewrite (fld_old x Hax) in Hmx. exact (fld_entrymax_root x cx (proj1 (fld_N''_old x Hax) Hx) Hp Hmx).
    - pose proof (fld_obs_old R' π' E Ho') as HEa.
      assert (HxN : x ∈ N) by (apply (fld_N''_off x); [by rewrite Hp|done]).
      rewrite (fld_old x (fld_N x HxN)) in Hmx. rewrite (fld_old E HEa) in HmE.
      exact (Hemax R' π' E x cx cE Ho' HxN Hp Hmx HmE).
  Qed.

  (** swf:node-order, at [U]. *)
  Lemma field_nodeorder : NodeOrder DD Θ S M U → NodeOrder DD Θ S M'' U.
  Proof.
    intros H lu c' τ'' c'' t t' Hu Hm. rewrite (fld_old lu (fld_U lu Hu)) in Hm. exact (H lu c' τ'' c'' t t' Hu Hm).
  Qed.

  (** swf:cursor-cut: at [L_f^ρ], split on [π_1]. Outside [κ]'s
      sub-vector the lower side is [c]'s and the upper side narrows
      ([field_curle]): the input's instance at [L'^ρ]. Inside it, both
      sides read [g]: the input's instance at the field value
      [L_0^{ρ.κ} ∈ U], whose boundary is [g]. *)
  Lemma field_cut : CursorCut DD Θ S M N U → CursorCut DD Θ S M'' N'' U.
  Proof.
    intros H lx cb τ π1 π3 k1 k2 i1 i2 Hx Hb Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2.
    destruct (decide (loc_atom lx = Lf)) as [HL|HL].
    - destruct Hb as [[Hn Hm]|[Hu _]]; [|exfalso; by apply (fld_U lx Hu)].
      apply (fld_N''_Lf lx HL) in Hn as ->. rewrite (fld_root_fun cb Hm) in Hk1, Hk2.
      cbn [loc_pos] in Ht, Hi1, Hi2 |- *. rewrite (TyAt_functional _ _ _ Ht fld_tyat) in Hp1, Hp3.
      destruct (field_path_split (MkKey K j) π1) as [(β & ->)|Hout].
      + rewrite field_root_in in Hk1. rewrite <-app_comm_cons in Hp3, Hk2. rewrite field_root_in in Hk2.
        assert (E1 : Below ρ (MkKey K j :: β) = Below (pos_child ρ (MkKey K j)) β)
          by (unfold Below, pos_child; by rewrite pos_extend_app).
        assert (E2 : Below ρ ((MkKey K j :: β) ++ π3) = Below (pos_child ρ (MkKey K j)) (β ++ π3))
          by (unfold Below, pos_child; by rewrite pos_extend_app).
        rewrite E1 in Hi1 |- *. rewrite E2 in Hi2 |- *.
        exact (H (MkLoc L0 (pos_child ρ (MkKey K j))) g τ' β π3 k1 k2 i1 i2
          ltac:(set_solver) (or_intror (conj HU0 fld_endof)) fld_tyat_child (fld_path_in β Hp1) (fld_path_in _ Hp3)
          Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2).
      + rewrite (field_root_out _ _ _ _ Hout) in Hk1.
        destruct (fld_curle_back _ _ _ _ fld_curle Hk2) as (k2' & Hk2' & Hle').
        apply (H (MkLoc L' ρ) c τp π1 π3 k1 k2' i1 i2);
          [set_solver|left; by split|exact fld_tyat|done|done|done|done|done|done|done|lia].
    - assert (Hx' : lx ∈ N ∪ U).
      { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply (fld_N''_old lx HL)|by right]. }
      exact (H lx cb τ π1 π3 k1 k2 i1 i2 Hx' (fld_boundary_old lx cb HL Hb) Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2).
  Qed.

  (** swf:straddler: at [ρ] no member on [L_f] spans; a spanning old member
      is [L'^ρ]'s chain root (the input clause), and
      [ChainRoot(C'', L_f^ρ) = ChainRoot(C, L'^ρ)] through the new link. *)
  Lemma field_straddler : Straddler DD Θ C A N → Straddler DD Θ C'' A0 N''.
  Proof.
    intros H R' π' E x Ho Hx Hp Hs. destruct (fld_obs_cases R' π' E Ho) as [[Hq ->]|[Hq Ho']].
    - rewrite Hq in Hp, Hs.
      assert (Hax : loc_atom x ≠ Lf).
      { intros Hax. destruct Hs as (π3 & τ & Hne & _ & _ & Hm). rewrite Hax in Hm.
        apply (fld_N''_Lf (MkLoc Lf (Below ρ π3)) eq_refl) in Hm. apply (f_equal loc_pos) in Hm.
        cbn [loc_pos] in Hm. apply Hne.
        unfold Below in Hm. rewrite <-(pos_extend_nil ρ) in Hm at 2. by apply pos_extend_inj in Hm. }
      assert (HxN : x ∈ N) by (by apply (fld_N''_old x Hax)).
      assert (HsN : Spans DD Θ N (loc_atom x) ρ).
      { destruct Hs as (π3 & τ & Hne & HT & Hp3 & Hm). exists π3, τ. split_and!; try done.
        exact (proj1 (fld_N''_old (MkLoc (loc_atom x) (Below ρ π3)) Hax) Hm). }
      pose proof (H _ _ _ x HAo HxN ltac:(by rewrite Hp, fld_ρ) ltac:(by rewrite fld_ρ)) as Hr.
      apply (CR_step _ _ (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j)))) x);
        [by rewrite lookup_insert|done|].
      apply fld_chainroot; [done|exact fld_L'].
    - assert (HxN : x ∈ N) by (apply (fld_N''_off x); [by rewrite Hp|done]).
      pose proof (fld_N x HxN) as Hax.
      apply fld_chainroot; [|exact (fld_obs_old R' π' E Ho')].
      apply (H R' π' E x Ho' HxN Hp). destruct Hs as (π3 & τ & Hne & HT & Hp3 & Hm). exists π3, τ.
      split_and!; [done|done|done|]. exact (proj1 (fld_N''_old (MkLoc (loc_atom x) (Below (MkPos R' π') π3)) Hax) Hm).
  Qed.

  (** swf:member-front, universal. At [ρ] the frontier is the new entry's
      own binding (it is pending): [L_f^ρ]'s boundary is the same cursor,
      and an old member's boundary is below [c] (the input clause at
      [L'^ρ]), which is below the replacement ([field_curle]). Elsewhere
      boundaries and frontiers are [M]'s. *)
  Lemma field_memberfront : MemberFront DD Θ S A0 M'' N'' U.
  Proof.
    intros R' π' E lx Ho Hx Hp Hd.
    destruct (fld_obs_cases R' π' E Ho) as [[Hq ->]|[Hq Ho']].
    - rewrite Hq in Hp |- *.
      destruct (decide (loc_atom lx = Lf)) as [HL|HL].
      + assert (lx = MkLoc Lf ρ) as ->.
        { apply elem_of_union in Hx as [Hx|Hx]; [by apply (fld_N''_Lf lx HL)|exfalso; by apply (fld_U lx Hx)]. }
        assert (Hb : ∀ cb, MemBoundary DD Θ S M'' N'' U (MkLoc Lf ρ) cb → cb = replace c (MkKey K j) g).
        { intros cb [[_ Hm]|[Hu _]]; [exact (fld_root_fun cb Hm)|exfalso; by apply (fld_U _ Hu)]. }
        split.
        * exists (replace c (MkKey K j) g), (replace c (MkKey K j) g).
          split; [left; split; [set_solver|exact fld_root]|exact fld_front_new].
        * intros cb cf τ π'' Hb' Hf' HT Hp''. rewrite (Hb cb Hb'), (fld_front cf Hf').
          rewrite (TyAt_functional _ _ _ HT fld_tyat) in Hp''.
          destruct (root_at_defined _ _ _ fld_rcursor Hp'') as [k Hk]. exists k, k. split_and!; [done|done|lia].
      + assert (Hx' : lx ∈ N ∪ U).
        { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply (fld_N''_old lx HL)|by right]. }
        assert (EB : ∀ cb, MemBoundary DD Θ S M'' N'' U lx cb ↔ MemBoundary DD Θ S M N U lx cb).
        { intros cb. exact (MemBoundary_off _ _ _ fld_agree S N N'' U U lx cb HL (fld_N''_old lx HL) (iff_refl _)). }
        rewrite (MDef_off _ _ _ fld_agree lx HL) in Hd.
        destruct (Hmf _ _ _ lx HAo Hx' ltac:(by rewrite Hp, fld_ρ) Hd) as [(cb & _ & Hb & _) _].
        split.
        * exists cb, (replace c (MkKey K j) g). split; [by apply EB|exact fld_front_new].
        * intros cb' cf τ π3 Hb' Hf' HT Hp3. rewrite (fld_front cf Hf'). apply EB in Hb'.
          destruct (fld_mf_root lx cb' τ π3 Hx' Hp Hb' HT Hp3) as (kb & kf & Hkb & Hkf & Hle).
          destruct (CurLe_at _ _ _ _ fld_curle Hkf) as (kf' & Hkf' & Hle'). exists kb, kf'. split_and!; [done|done|lia].
    - pose proof (fld_obs_old R' π' E Ho') as HEa.
      assert (HNE : E ∈ N'' ↔ E ∈ N) by (apply fld_N''_old, HEa).
      assert (Hax : loc_atom lx ≠ Lf).
      { intros Hax. apply elem_of_union in Hx as [Hx|Hx]; [|by apply (fld_U lx Hx)].
        apply (fld_N''_Lf lx Hax) in Hx as ->. cbn [loc_pos] in Hp. apply Hq. by rewrite Hp. }
      assert (HNx : lx ∈ N'' ↔ lx ∈ N) by (apply fld_N''_old, Hax).
      assert (Hx' : lx ∈ N ∪ U).
      { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply HNx|by right]. }
      assert (EB : ∀ cb, MemBoundary DD Θ S M'' N'' U lx cb ↔ MemBoundary DD Θ S M N U lx cb).
      { intros cb. exact (MemBoundary_off _ _ _ fld_agree S N N'' U U lx cb Hax HNx (iff_refl _)). }
      assert (EF : ∀ cf, Front DD Θ S M'' N'' E cf ↔ Front DD Θ S M N E cf).
      { intros cf. exact (Front_off _ _ _ fld_agree S N N'' E cf HEa HNE). }
      rewrite (MDef_off _ _ _ fld_agree lx Hax) in Hd.
      destruct (Hmf R' π' E lx Ho' Hx' Hp Hd) as [(cb & cf & Hb & Hf) H2]. split.
      + exists cb, cf. by rewrite EB, EF.
      + intros cb' cf' τ1 π'' Hb' Hf'. rewrite EB in Hb'. rewrite EF in Hf'. exact (H2 cb' cf' τ1 π'' Hb' Hf').
  Qed.

  (** swf:nursery-cross: a pair with [L_f^ρ] is settled by the pointwise
      bound [M(L_x) ≤ c ≤ c[κ := g]] at every path (the input's
      member-front at [L'^ρ] and [field_curle]); other pairs are the
      input's. *)
  Lemma field_cross : NurseryCross DD Θ M N → NurseryCross DD Θ M'' N''.
  Proof.
    intros H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hmx Hmy Ht Hp1 Hp3 H1 H2 H3 H4 Hlt.
    destruct (decide (loc_atom x = Lf)) as [Hax|Hax]; destruct (decide (loc_atom y = Lf)) as [Hay|Hay].
    - exfalso. apply (fld_N''_Lf x Hax) in Hx as ->. apply (fld_N''_Lf y Hay) in Hy as ->.
      rewrite (fld_fun _ _ _ Hmx Hmy) in H1. rewrite H1 in H2. injection H2 as <-. lia.
    - exfalso. apply (fld_N''_Lf x Hax) in Hx as ->. rewrite (fld_root_fun cx Hmx) in H1.
      apply (fld_N''_old y Hay) in Hy. rewrite (fld_old y Hay) in Hmy. cbn [loc_pos] in Hp, Ht.
      destruct (fld_mf_root y cy τ π1 ltac:(set_solver) ltac:(by rewrite <-Hp) ltac:(left; by split) Ht Hp1)
        as (kb & kf & Hkb & Hkf & Hle).
      destruct (CurLe_at _ _ _ _ fld_curle Hkf) as (kf' & Hkf' & Hle').
      rewrite Hkb in H2. rewrite Hkf' in H1. injection H1 as ->. injection H2 as ->. lia.
    - apply (fld_N''_Lf y Hay) in Hy as ->. rewrite (fld_root_fun cy Hmy) in H2, H4.
      apply (fld_N''_old x Hax) in Hx. rewrite (fld_old x Hax) in Hmx. cbn [loc_pos] in Hp. rewrite Hp in Ht.
      destruct (fld_mf_root x cx τ (π1 ++ π3) ltac:(set_solver) Hp ltac:(left; by split) Ht Hp3)
        as (kb & kf & Hkb & Hkf & Hle).
      destruct (CurLe_at _ _ _ _ fld_curle Hkf) as (kf' & Hkf' & Hle').
      rewrite Hkb in H3. rewrite Hkf' in H4. injection H3 as ->. injection H4 as ->. lia.
    - rewrite (fld_old x Hax) in Hmx. rewrite (fld_old y Hay) in Hmy.
      apply (H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2); try done; [by apply (fld_N''_old x Hax)|by apply (fld_N''_old y Hay)].
  Qed.
End clauses.

(** ** lem:preservation-lf, the store paragraphs *)

(** def:storewf at the post-state of D-LetLoc-Advance-Field. *)
Theorem storewf_field {DD : Decls} {Θ : Theta} Σ C A A'' N U M S L' L0 Lf K j ρ τp τ' c cK g :
  MWF DD Θ M → StoreWF DD Θ Σ C A N U M S →
  ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) → MkLoc L' ρ ∈ N → MkLoc L0 (pos_child ρ (MkKey K j)) ∈ U →
  TyAt DD Θ ρ τp → TypeOfField DD K j τ' → FieldChain DD C (MkLoc L0 ρ) K j (MkLoc L' ρ) →
  MRes DD Θ M (MkLoc L' ρ) c → proj c [MkKey K j] = Some cK → VWF DD S (pos_child ρ (MkKey K j)) cK τ' g →
  opt_rel AEnvEq (a_point DD Θ A (pos_region ρ) (pos_path ρ) Lf) (Some A'') →
  NAtom Lf ∉ menv_names M → NAtom Lf ∉ locset_names Σ → NAtom Lf ∉ cenv_names C →
  ¬ AEnvOcc A (NAtom Lf) → NAtom Lf ∉ locset_names N → NAtom Lf ∉ locset_names U →
  StoreWF DD Θ Σ (<[MkLoc Lf ρ := LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))]> C) A''
    (N ∪ {[MkLoc Lf ρ]}) U (<[MkLoc Lf ρ := replace c (MkKey K j) g]> M) S.
Proof.
  intros Hwf (H1 & H2 & H3 & H4 & H5 & H6 & H7 & (H8a & H8b & H8c) & H9 & H10 & H11 & H12 & H13 & H14)
    HAo HL'N HU0 (τR & HR & Hτp) Htf Hch Hc HcK Hv HA'' HM HΣ HC HA HN HU.
  destruct (a_point DD Θ A (pos_region ρ) (pos_path ρ) Lf) as [A0|] eqn:HA0; [|done]. simpl in HA''.
  apply (StoreWF_proper _ _ A0); [done|].
  unfold StoreWF. split_and!.
  - eapply field_complete; eassumption.
  - eapply field_creal; eassumption.
  - eapply field_allocwf; eassumption.
  - eapply field_nursery; eassumption.
  - eapply field_walk; eassumption.
  - eapply field_cover; eassumption.
  - eapply field_disjoint; eassumption.
  - eapply field_chains; [eassumption..|split_and!; eassumption].
  - eapply field_entrymax; eassumption.
  - eapply field_nodeorder; eassumption.
  - eapply field_cut; eassumption.
  - eapply field_straddler; eassumption.
  - eapply field_memberfront; eassumption.
  - eapply field_cross; eassumption.
Qed.
