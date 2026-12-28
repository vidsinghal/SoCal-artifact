(** * Allocation well-formedness, realization, members and frontiers: results

    - Realization: [Realizes_*_iff] (inversion, one per branch);
      [AllZero_iff_IsZeroCursor] (Start's all-zero condition is the zero
      cursor exactly for a cursor of the type).
    - Chains: [PosChain_singleton], [FieldJoined_refl], [FieldPred_Pred],
      [PosChain_cons].
    - Allocation: [VWF_root_written] (a traversal reads its root cell);
      [EntryWritten_iff_prose] (the displayed disjunction is the prose's
      "a traversal exists, or none exists and the cell is unwritten");
      [AllocWF_proper] (invariance under pointwise equality of [A]);
      [AllocWF_entry_unique] (under distinct key atoms the entry
      conditions hold at every resolution of [E]).
    - Members:
      - the resolved starting cursor is unique under distinct key atoms
        ([MRes_functional]);
      - the end cursor is unique under [⊢data] and distinct key atoms
        ([EndOf_functional]; write-once follows from the traversal), and so
        is the tree
        ([MemberReads_tree_unique]);
      - the read set does not depend on the valid witness
        ([MemberReads_functional]);
      - [Nursery_ClaimsWalk_disjoint]: pending and consumable members are
        disjoint, derived from those two clauses;
      - domains: [EndOf_defined], [MemberReads_defined], [MemBoundary_defined];
      - [MemBoundary_functional], [Front_functional];
      - [Front] is total at a pending location, and at a nonpending one
        with a traversal ([Front_pending], [Front_traversal],
        [Front_failed]). Totality in general needs a decision of traversal
        existence: [Front_total_of_decision] is stated at a supplied
        decision of the one instance, and [SoCal.Results.TraversalDecide]
        constructs it. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Typing Chains Alloc.

Section realization.
  Context {DD : Decls} {Θ : Theta}.

  Lemma Realizes_Start_iff S M l R τ :
    Realizes DD Θ S M l (LStart R τ) ↔ (∃ c, MRes DD Θ M l c ∧ AllZero c) ∧ pos_region (loc_pos l) = R.
  Proof. split; [inversion 1; split; [by eexists|done]|]. intros ((c & ? & ?) & ?). by econstructor. Qed.

  Lemma Realizes_Tags_iff S M l l' K :
    Realizes DD Θ S M l (LAdvTags l' K) ↔
    loc_pos l' = loc_pos l ∧ ∃ c c', MRes DD Θ M l c ∧ MRes DD Θ M l' c' ∧ c = tag_next c'.
  Proof. split; [inversion 1; subst; split; [done|by eexists _, _]|]. intros (? & c & c' & ? & ? & ?). by econstructor. Qed.

  Lemma Realizes_After_iff S M l τ' l' :
    Realizes DD Θ S M l (LAfter (MkLTy τ' l')) ↔
    loc_pos l' = loc_pos l ∧ ∃ c c', MRes DD Θ M l c ∧ MRes DD Θ M l' c' ∧ VWF DD S (loc_pos l) c' τ' c.
  Proof. split; [inversion 1; subst; split; [done|by eexists _, _]|]. intros (? & c & c' & ? & ? & ?). by econstructor. Qed.

  (** Advance-Field: the annotation [t0] contributes [lty_ty t0] only. *)
  Lemma Realizes_Field_iff S M l l' K j t0 :
    Realizes DD Θ S M l (LAdvField l' K j t0) ↔
    loc_pos l' = loc_pos l ∧ ∃ c c' cj g, MRes DD Θ M l c ∧ MRes DD Θ M l' c' ∧
      proj c' [MkKey K j] = Some cj ∧ VWF DD S (pos_extend (loc_pos l) [MkKey K j]) cj (lty_ty t0) g ∧
      c = replace c' (MkKey K j) g.
  Proof.
    split; [inversion 1; subst; split; [done|by eexists _, _, _, _]|].
    intros (? & c & c' & cj & g & ? & ? & ? & ? & ?). by econstructor.
  Qed.

  (** Realization reads the annotation's location nowhere: two annotations
      of one type realize alike. *)
  Lemma Realizes_Field_annotation S M l l' K j τ' l0 l0' :
    Realizes DD Θ S M l (LAdvField l' K j (MkLTy τ' l0)) ↔ Realizes DD Θ S M l (LAdvField l' K j (MkLTy τ' l0')).
  Proof. rewrite !Realizes_Field_iff. done. Qed.

  (** Start's condition is the zero cursor exactly, for a cursor of the
      type; it is not a typed judgment by itself. *)
  Lemma AllZero_iff_IsZeroCursor τ c : IsCursor DD τ c → AllZero c ↔ IsZeroCursor DD τ c.
  Proof.
    intros Hc. rewrite IsZeroCursor_iff. split.
    - intros Hz. split; [done|]. intros π Hp. destruct (proj2 (proj_defined_iff _ _ π Hc) Hp) as [c' Hc'].
      unfold root_at. rewrite Hc'. simpl. by rewrite (Hz π c' Hc').
    - intros [_ Hr] π c' Hp. assert (Hpo : PathOf DD τ π) by (apply (proj_defined_iff _ _ π Hc); by eexists).
      specialize (Hr π Hpo). unfold root_at in Hr. rewrite Hp in Hr. by injection Hr.
  Qed.
End realization.

(** ** Chains *)

Lemma FieldPred_Pred C l l' : FieldPred C l l' → Pred C l l'.
Proof. intros [Hp H]. split; [done|]. by right; right. Qed.

Lemma PosChain_singleton C ρ l : loc_pos l = ρ → PosChain C ρ [l].
Proof. intros Hp. split_and!; [done|by constructor|]. intros [|i] a b _ Hb; simpl in Hb; [done|by destruct i]. Qed.

Lemma FieldPosChain_singleton C ρ l : loc_pos l = ρ → FieldPosChain C ρ [l].
Proof. intros Hp. split; [by apply PosChain_singleton|]. intros [|i] a b _ Hb; simpl in Hb; [done|by destruct i]. Qed.

Lemma FieldJoined_refl C ρ x : loc_pos x = ρ → FieldJoined C ρ x x.
Proof. intros Hp. exists [x], x, x. split_and!; [by apply FieldPosChain_singleton|done|done|by left]. Qed.

(** A chain extends at its front by a predecessor. *)
Lemma PosChain_cons C ρ l l' ls :
  loc_pos l = ρ → Pred C l l' → PosChain C ρ (l' :: ls) → PosChain C ρ (l :: l' :: ls).
Proof.
  intros Hp Hpr (_ & Hall & Hs). split_and!; [done|by constructor|]. intros [|i] a b Ha Hb; simpl in Ha, Hb.
  - by injection Ha as <-; injection Hb as <-.
  - by apply (Hs i).
Qed.

(** ** Allocation well-formedness *)

Lemma elem_of_written_at S ρ i : i ∈ written_at S ρ ↔ MkAddr ρ i ∈ addrs S.
Proof.
  unfold written_at. rewrite elem_of_list_to_set, elem_of_list_omap. split.
  - intros ([ρ' i'] & Ha & He). simpl in He. destruct (decide (ρ' = ρ)) as [->|]; [|done]. by injection He as ->.
  - intros Ha. exists (MkAddr ρ i). split; [done|]. simpl. by rewrite decide_True.
Qed.

Section allocation.
  Context {DD : Decls} {Θ : Theta}.

  (** A traversal reads its root cell: its first rule instance has
      [S(ρ)(i) = K]. *)
  Lemma VWF_root_written S ρ c τ c' : VWF DD S ρ c τ c' → cur_idx c ∈ written_at S ρ.
  Proof.
    intros ([r kids] & Hv & Hc)%VWF_iff_tree. apply Valid_inv in Hv as (Hok & _ & _).
    simpl in Hc. unfold vi_concl in Hc. injection Hc as Hp Hi _ _. destruct Hok as [[_ (n & Hn)]].
    apply elem_of_written_at. rewrite <-Hi. simpl. rewrite <-Hp. apply elem_of_list_fmap.
    exists (MkAddr (vi_pos r) (vi_i r), vi_con r). split; [done|]. by eapply elem_of_list_lookup_2.
  Qed.

  (** The displayed condition is the prose's. *)
  Lemma EntryWritten_iff_prose S ρ c τ :
    EntryWritten DD S ρ c τ ↔ (∃ c', VWF DD S ρ c τ c') ∨ ((¬ ∃ c', VWF DD S ρ c τ c') ∧ cur_idx c ∉ written_at S ρ).
  Proof.
    unfold EntryWritten. split.
    - intros [H|H]; [by left|]. right. split; [|done]. intros (c' & Hv). exact (H (VWF_root_written S ρ c τ c' Hv)).
    - intros [H|[_ H]]; [by left|by right].
  Qed.

  Lemma AEnvEq_unstarted A A' R : AEnvEq A A' → A !! R = Some Unstarted → A' !! R = Some Unstarted.
  Proof.
    intros Heq HR. specialize (Heq R). rewrite HR in Heq. destruct (A' !! R) as [[|f]|]; simpl in Heq; done.
  Qed.

  Theorem AllocWF_proper S M A A' N : AEnvEq A A' → AllocWF DD Θ S M A N ↔ AllocWF DD Θ S M A' N.
  Proof.
    intros Heq. assert (Heq' : AEnvEq A' A) by (by symmetry). unfold AllocWF. split.
    - intros [H1 H2]. split.
      + intros R HR. apply H1. by apply (AEnvEq_unstarted _ _ _ Heq').
      + intros R π E Ho. apply H2. by apply (Observe_proper _ _ _ _ _ Heq').
    - intros [H1 H2]. split.
      + intros R HR. apply H1. by apply (AEnvEq_unstarted _ _ _ Heq).
      + intros R π E Ho. apply H2. by apply (Observe_proper _ _ _ _ _ Heq).
  Qed.

  (** Under distinct key atoms the entry conditions hold at every
      resolution of the entry. *)
  Lemma AllocWF_entry_unique S M A N R π E c :
    MAtomsUnique M → AllocWF DD Θ S M A N → Observe DD Θ A R π (OLoc E) → MRes DD Θ M E c →
    ∃ τ, TyAt DD Θ (MkPos R π) τ ∧ (E ∉ N → EntryWritten DD S (MkPos R π) c τ) ∧ (E ∈ N → EntryPending S (MkPos R π) c).
  Proof.
    intros Hu [_ H2] Ho Hc. destruct (H2 R π E Ho) as (c0 & τ & Hc0 & HT & Hw & Hp).
    rewrite (MRes_functional _ _ _ _ Hu Hc Hc0). by exists τ.
  Qed.

  Lemma AllocWF_unstarted S M A N R : AllocWF DD Θ S M A N → A !! R = Some Unstarted →
    ∀ Lx π c, PathsReg DD Θ R π → ¬ MRes DD Θ M (MkLoc Lx (MkPos R π)) c.
  Proof. intros [H1 _] HR Lx π c Hp Hr. apply (H1 R HR). by exists Lx, π, c. Qed.
End allocation.

(** A traversal is read at a write-once store: [VWF] reads tags through
    [TagAt]. *)
Lemma Valid_WO {DD} S t : Valid DD S t → WriteOnce S.
Proof. destruct t as [r kids]. intros Hv. apply Valid_inv in Hv as (Hok & _ & _). by destruct Hok as [[? _]]. Qed.

Lemma VWF_WO {DD} S ρ c τ c' : VWF DD S ρ c τ c' → WriteOnce S.
Proof. intros ([r kids] & Hv & _)%VWF_iff_tree. apply Valid_inv in Hv as (Hok & _ & _). by destruct Hok as [[? _]]. Qed.

(** ** Realization at every resolution, and the cursor signatures *)

Section realization_more.
  Context {DD : Decls} {Θ : Theta}.

  (** Under distinct key atoms, each branch's condition holds at every
      resolution of the locations it names. *)
  Lemma Realizes_forall S M l le :
    MAtomsUnique M → Realizes DD Θ S M l le →
    match le with
    | LStart _ _ => ∀ c, MRes DD Θ M l c → AllZero c
    | LAdvTags l' _ => ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' → c = tag_next c'
    | LAfter t' => ∀ c c', MRes DD Θ M l c → MRes DD Θ M (lty_loc t') c' → VWF DD S (loc_pos l) c' (lty_ty t') c
    | LAdvField l' K j t0 => ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' →
        ∃ cj g, proj c' [MkKey K j] = Some cj ∧ VWF DD S (pos_extend (loc_pos l) [MkKey K j]) cj (lty_ty t0) g ∧
          c = replace c' (MkKey K j) g
    end.
  Proof.
    intros Hu Hr. destruct Hr as [R τ c0 H0 Hz|l' K c0 c0' _ H0 H0' Heq|τ' l' c0 c0' _ H0 H0' Hv|l' K j t0 c0 c0' cj g _ H0 H0' Hp Hv Heq].
    - intros c Hc. by rewrite (MRes_functional _ _ _ _ Hu Hc H0).
    - intros c c' Hc Hc'. by rewrite (MRes_functional _ _ _ _ Hu Hc H0), (MRes_functional _ _ _ _ Hu Hc' H0').
    - intros c c' Hc Hc'. simpl in *. by rewrite (MRes_functional _ _ _ _ Hu Hc H0), (MRes_functional _ _ _ _ Hu Hc' H0').
    - intros c c' Hc Hc'. rewrite (MRes_functional _ _ _ _ Hu Hc H0), (MRes_functional _ _ _ _ Hu Hc' H0').
      by exists cj, g.
  Qed.

  (** The cursor operations' signatures (def:cursor-ops) at Advance-Field
      follow from a typed map: [c'] is a cursor of the type at its position,
      [(K,j)] is factored there, and [g] is a cursor of the annotation's
      type. That the annotation's type is [TypeOfField(K,j)] is not a
      realization condition (the typing rule states it). *)
  Lemma Realizes_Field_signature S M l l' K j t0 :
    MKeysTyped DD Θ M → Realizes DD Θ S M l (LAdvField l' K j t0) →
    ∃ c' τρ cj g τj, MRes DD Θ M l' c' ∧ TyAt DD Θ (loc_pos l') τρ ∧ IsCursor DD τρ c' ∧
      InFac DD τρ (MkKey K j) ∧ proj c' [MkKey K j] = Some cj ∧
      TypeOfField DD K j τj ∧ IsCursor DD τj g ∧ IsCursor DD (lty_ty t0) g ∧
      VWF DD S (pos_extend (loc_pos l) [MkKey K j]) cj (lty_ty t0) g.
  Proof.
    intros Hty Hr. apply Realizes_Field_iff in Hr as (Hpl & c & c' & cj & g & Hc & Hc' & Hp & Hv & Heq).
    destruct (MRes_typed _ _ _ Hty Hc') as (τR & τρ & HL & Ht & Hcur).
    (* [M(l) = c'[(K,j) := g]] is typed too; its entry at [(K,j)] is [g], at
       the field's type. *)
    destruct (MRes_typed _ _ _ Hty Hc) as (τR' & τρ' & HL' & Ht' & Hcur').
    rewrite Hpl in HL, Ht. rewrite HL in HL'. injection HL' as <-.
    rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hcur'. rewrite Heq in Hcur'.
    inversion Hcur' as [τ0 i s fty Hdom Hfty Hsub]; subst.
    assert (Hg : <[MkKey K j := g]> (cur_sub c') !! MkKey K j = Some g) by apply lookup_insert.
    exists c', τρ, cj, g, (fty (MkKey K j)). split_and!.
    - done.
    - exists τR. by rewrite Hpl.
    - done.
    - apply (proj1 (IsCursor_dom _ _ _ Hcur)). rewrite proj_single in Hp. by eexists.
    - done.
    - exact (Hfty _ _ Hg).
    - exact (Hsub _ _ Hg).
    - apply VWF_iff_tree in Hv as (tr & Hvt & Hct). destruct (Valid_sorts _ _ Hvt) as [_ Hout].
      by rewrite Hct in Hout.
    - done.
  Qed.

  (** At Advance-Tags, [tagNext] keeps a cursor of the type. *)
  Lemma Realizes_Tags_signature S M l l' K :
    MKeysTyped DD Θ M → Realizes DD Θ S M l (LAdvTags l' K) →
    ∃ c' τρ, MRes DD Θ M l' c' ∧ TyAt DD Θ (loc_pos l') τρ ∧ IsCursor DD τρ c' ∧ IsCursor DD τρ (tag_next c').
  Proof.
    intros Hty Hr. apply Realizes_Tags_iff in Hr as (_ & c & c' & _ & Hc' & _).
    destruct (MRes_typed _ _ _ Hty Hc') as (τR & τρ & HL & Ht & Hcur).
    exists c', τρ. split_and!; [done|by exists τR|done|by apply tag_next_IsCursor].
  Qed.
End realization_more.

(** ** Members and frontiers *)

Section members.
  Context {DD : Decls} {Θ : Theta}.

  Lemma TyAt_functional ρ τ1 τ2 : TyAt DD Θ ρ τ1 → TyAt DD Θ ρ τ2 → τ1 = τ2.
  Proof. intros (τR & H & Ht) (τR' & H' & Ht'). rewrite H in H'. injection H' as <-. by eapply TypeAt_functional. Qed.

  (** Pending and consumable members are disjoint, from swf:nursery and
      swf:claims-walk, under distinct key atoms. *)
  Theorem Nursery_ClaimsWalk_disjoint S M N U l :
    MAtomsUnique M → Nursery DD Θ S M N → ClaimsWalk DD Θ S M U → l ∈ N → l ∉ U.
  Proof.
    intros Hu Hn Hw HN HU. destruct (Hn l HN) as (c & Hc & Hun). destruct (Hw l HU) as (c' & Hc' & Hwr & _).
    rewrite (MRes_functional _ _ _ _ Hu Hc Hc') in Hun. done.
  Qed.

  Theorem EndOf_defined S M U l : ClaimsWalk DD Θ S M U → l ∈ U → ∃ c', EndOf DD Θ S M l c'.
  Proof. intros Hw HU. destruct (Hw l HU) as (c & Hc & _ & τ & c' & HT & Hv). by exists c', c, τ. Qed.

  Theorem EndOf_functional S M l c1 c2 :
    WfDecl DD → MAtomsUnique M → EndOf DD Θ S M l c1 → EndOf DD Θ S M l c2 → c1 = c2.
  Proof.
    intros Hwf Hu (c & τ & Hc & HT & Hv) (c' & τ' & Hc' & HT' & Hv'). pose proof (VWF_WO _ _ _ _ _ Hv) as Hwo.
    rewrite (MRes_functional _ _ _ _ Hu Hc' Hc) in Hv'. rewrite (TyAt_functional _ _ _ HT' HT) in Hv'.
    by eapply lem_vwf_fun_functional_VWF.
  Qed.

  Theorem MemberReads_defined S M U l : ClaimsWalk DD Θ S M U → l ∈ U → ∃ X, MemberReads DD Θ S M l X.
  Proof.
    intros Hw HU. destruct (Hw l HU) as (c & Hc & _ & τ & c' & HT & Hv). apply VWF_iff_tree in Hv as (t & Hvt & Hct).
    by exists (reads t), c, τ, c', t.
  Qed.

  (** The tree a member's read set is read from is unique. *)
  Theorem MemberReads_tree_unique S M l c1 c2 τ1 τ2 c1' c2' t1 t2 :
    WfDecl DD → MAtomsUnique M →
    MRes DD Θ M l c1 → TyAt DD Θ (loc_pos l) τ1 → Valid DD S t1 → vconcl t1 = VJ (loc_pos l) c1 τ1 c1' →
    MRes DD Θ M l c2 → TyAt DD Θ (loc_pos l) τ2 → Valid DD S t2 → vconcl t2 = VJ (loc_pos l) c2 τ2 c2' →
    t1 = t2.
  Proof.
    intros Hwf Hu Hc1 HT1 Hv1 Hk1 Hc2 HT2 Hv2 Hk2. pose proof (Valid_WO _ _ Hv1) as Hwo.
    rewrite (MRes_functional _ _ _ _ Hu Hc2 Hc1) in Hk2. rewrite (TyAt_functional _ _ _ HT2 HT1) in Hk2.
    by destruct (lem_vwf_fun_functional _ _ _ _ _ _ _ _ Hwf Hwo Hv1 Hk1 Hv2 Hk2).
  Qed.

  (** The read set does not depend on the valid witness chosen. *)
  Theorem MemberReads_functional S M l X1 X2 :
    WfDecl DD → MAtomsUnique M → MemberReads DD Θ S M l X1 → MemberReads DD Θ S M l X2 → X1 = X2.
  Proof.
    intros Hwf Hu (c1 & τ1 & c1' & t1 & Hc1 & HT1 & Hv1 & Hk1 & ->) (c2 & τ2 & c2' & t2 & Hc2 & HT2 & Hv2 & Hk2 & ->).
    by rewrite (MemberReads_tree_unique _ _ _ _ _ _ _ _ _ _ _ Hwf Hu Hc1 HT1 Hv1 Hk1 Hc2 HT2 Hv2 Hk2).
  Qed.

  Theorem MemBoundary_defined S M N U l :
    Nursery DD Θ S M N → ClaimsWalk DD Θ S M U → l ∈ N ∪ U → ∃ c, MemBoundary DD Θ S M N U l c.
  Proof.
    intros Hn Hw [HN|HU]%elem_of_union.
    - destruct (Hn l HN) as (c & Hc & _). exists c. by left.
    - destruct (EndOf_defined _ _ _ _ Hw HU) as [c Hc]. exists c. by right.
  Qed.

  (** Functional at every location, the two cases being disjoint by
      swf:nursery and swf:claims-walk. *)
  Theorem MemBoundary_functional S M N U l c1 c2 :
    WfDecl DD → MAtomsUnique M → Nursery DD Θ S M N → ClaimsWalk DD Θ S M U →
    MemBoundary DD Θ S M N U l c1 → MemBoundary DD Θ S M N U l c2 → c1 = c2.
  Proof.
    intros Hwf Hu Hn Hw [[HN H1]|[HU H1]] [[HN' H2]|[HU' H2]].
    - by eapply MRes_functional.
    - by destruct (Nursery_ClaimsWalk_disjoint _ _ _ _ _ Hu Hn Hw HN).
    - by destruct (Nursery_ClaimsWalk_disjoint _ _ _ _ _ Hu Hn Hw HN').
    - by eapply EndOf_functional.
  Qed.

  Theorem Front_functional S M N l c1 c2 :
    WfDecl DD → MAtomsUnique M → Front DD Θ S M N l c1 → Front DD Θ S M N l c2 → c1 = c2.
  Proof.
    intros Hwf Hu (d1 & Hd1 & H1) (d2 & Hd2 & H2). rewrite (MRes_functional _ _ _ _ Hu Hd2 Hd1) in H2.
    destruct H1 as [(HN1 & τ1 & HT1 & Hv1)|([HN1|[_ Hno1]] & ->)], H2 as [(HN2 & τ2 & HT2 & Hv2)|([HN2|[_ Hno2]] & ->)];
      try done.
    - rewrite (TyAt_functional _ _ _ HT2 HT1) in Hv2. eapply lem_vwf_fun_functional_VWF; [done|by eapply VWF_WO|done|done].
    - exfalso. apply Hno2. by exists τ1, c1.
    - exfalso. apply Hno1. by exists τ2, c2.
  Qed.

  (** Totality where it needs no decision: at a pending location; at a
      nonpending one with a traversal; at one with a proof that none
      exists. *)
  Lemma Front_pending S M N l c : l ∈ N → MRes DD Θ M l c → Front DD Θ S M N l c.
  Proof. intros HN Hc. exists c. split; [done|]. right. split; [by left|done]. Qed.

  Lemma Front_traversal S M N l c τ c' :
    l ∉ N → MRes DD Θ M l c → TyAt DD Θ (loc_pos l) τ → VWF DD S (loc_pos l) c τ c' → Front DD Θ S M N l c'.
  Proof. intros HN Hc HT Hv. exists c. split; [done|]. left. split; [done|]. by exists τ. Qed.

  Lemma Front_failed S M N l c :
    WriteOnce S → MRes DD Θ M l c → (¬ ∃ τ c1, TyAt DD Θ (loc_pos l) τ ∧ VWF DD S (loc_pos l) c τ c1) →
    Front DD Θ S M N l c.
  Proof. intros Hwo Hc Hno. exists c. split; [done|]. right. split; [by right|done]. Qed.

  (** Off write-once stores the fallback is reached only through [l ∈ N]. *)
  Lemma Front_nonWO S M N l c : ¬ WriteOnce S → Front DD Θ S M N l c → l ∈ N ∧ MRes DD Θ M l c.
  Proof.
    intros Hn (c0 & Hc0 & [(_ & τ & HT & Hv)|([HN|[Hwo _]] & ->)]); [|done|done].
    exfalso. apply Hn. by eapply VWF_WO.
  Qed.

  (** Totality at a resolved location, given a decision of that one
      traversal question. The decision is constructed in
      [SoCal.Results.TraversalDecide] ([TyAt_VWF_dec]), which derives
      [Front_total] from this lemma. *)
  Lemma Front_total_of_decision S M N l c :
    WriteOnce S → MRes DD Θ M l c →
    Decision (∃ τ c1, TyAt DD Θ (loc_pos l) τ ∧ VWF DD S (loc_pos l) c τ c1) →
    ∃ c', Front DD Θ S M N l c'.
  Proof.
    intros Hwo Hc [(τ & c1 & HT & Hv)|Hno].
    - destruct (decide (l ∈ N)) as [HN|HN]; [exists c; by apply Front_pending|].
      exists c1. by eapply Front_traversal.
    - exists c. by apply Front_failed.
  Qed.
End members.
