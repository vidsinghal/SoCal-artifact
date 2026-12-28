(** * lem:chain-forward and lem:field-projection

    The Rocq counterparts of Lean's [lem_chain_forward]
    ([Results/ChainForward.lean]) and [lem_field_projection]
    ([Results/Cursor.lean]).

    - [succ_index_le]: one successor link ([Pred C l l']): at every path
      [π] of the position's type, both resolutions project to [π] and the
      successor's index there is at or above the predecessor's. Realization
      reads the three forms: [advanceTags] (the root index rises by one,
      every entry carried), [after] (a traversal's end, lem:vwf-forward),
      [advanceField] (only the entry at [(K,j)] is replaced, by a
      traversal's end from the projection there). The paths of the
      position's type are carried to the traversal's own type through the
      cursor both share ([proj_defined_iff]): the two types are never
      equated.
    - [lem_chain_forward]: (1) the successor statement, [M] defined at both
      links; (2) any two links of one position chain, the earlier at or
      below the later. [chain_links_defined]: realization resolves every
      link of a chain of two or more.
    - [proj_preserved]: along [advanceField] links at keys other than
      [(K,j)], the projection at [(K,j)] is carried unchanged: only the
      selected later field's sub-cursor, not the whole cursor.
    - [lem_field_projection]: with [E = A(R.π₀)], [L_x^{R.π₀}] its chain
      root, the chain root's sequence of [advanceField] links all at [DC]
      with indices below [j], and [M] defined at [E] and at
      [L_x^{R.π₀.(DC,j)}]: [M(E)↓(DC,j)] is defined and is
      [M(L_x^{R.π₀.(DC,j)})], at the resolutions given and at every
      resolution. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Syntax Decide Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Chains Results.Chains Typing Results.Typing
  Alloc Results.Alloc.

Section forward.
  Context {DD : Decls} {Θ : Theta}.

  (** A cursor shared by two types: the same paths. *)
  Lemma PathOf_transfer τ τ' c π : IsCursor DD τ c → IsCursor DD τ' c → PathOf DD τ π → PathOf DD τ' π.
  Proof. intros H H' Hp. by apply (proj_defined_iff τ' c π H'), (proj_defined_iff τ c π H). Qed.

  Lemma root_at_of_proj c π c0 : proj c π = Some c0 → root_at c π = Some (cur_idx c0).
  Proof. intros H. unfold root_at. by rewrite H. Qed.

  Lemma proj_one c κ c1 : proj c [κ] = Some c1 → ∀ π, proj c (κ :: π) = proj c1 π.
  Proof.
    intros H π. rewrite proj_cons. rewrite proj_cons in H. destruct (cur_sub c !! κ) as [c2|]; simpl in *; [|done].
    by injection H as ->.
  Qed.

  (** One successor link. *)
  Theorem succ_index_le St C M l l' τ π c c' :
    WriteOnce St → CReal DD Θ St C M → MWF DD Θ M → Pred C l l' →
    TyAt DD Θ (loc_pos l) τ → PathOf DD τ π → MRes DD Θ M l c → MRes DD Θ M l' c' →
    ∃ i i', root_at c π = Some i ∧ root_at c' π = Some i' ∧ i ≤ i'.
  Proof.
    intros Hwo Hcr [Hty Hu] (Hpos & Hform) (τR & HΘ & Ht) Hπ Hc Hc'.
    destruct (MRes_typed M l c Hty Hc) as (τR' & τ1 & HΘ' & Ht1 & Hcur). rewrite HΘ in HΘ'. injection HΘ' as <-.
    rewrite (TypeAt_functional _ _ _ _ Ht1 Ht) in Hcur.
    destruct (proj2 (proj_defined_iff τ c π Hcur) Hπ) as [cπ Hcπ].
    destruct Hform as [(K & Hk)|[(τ0 & Hk)|(K & k & t0 & Hk)]]; pose proof (Hcr _ _ Hk) as Hre; inversion Hre; subst.
    - (* advanceTags: [M(l') = tag_next M(l)] *)
      match goal with H1 : MRes _ _ _ l' (tag_next ?a), H2 : MRes _ _ _ l ?a |- _ =>
        rewrite (MRes_functional _ _ _ _ Hu Hc' H1); rewrite (MRes_functional _ _ _ _ Hu Hc H2) in Hcπ |- * end.
      exists (cur_idx cπ). destruct π as [|κ π'].
      + simpl in Hcπ. injection Hcπ as <-. exists (cur_idx (tag_next c'0)). rewrite !root_at_nil, tag_next_idx.
        split_and!; [done|done|lia].
      + exists (cur_idx cπ). split_and!; [by apply root_at_of_proj|apply root_at_of_proj; by rewrite proj_tag_next_cons|done].
    - (* after: a traversal from [M(l)] to [M(l')] *)
      match goal with H1 : MRes _ _ _ l' ?a, H2 : MRes _ _ _ l ?b, HV : VWF _ _ _ ?b _ ?a |- _ =>
        rewrite (MRes_functional _ _ _ _ Hu Hc' H1); rewrite (MRes_functional _ _ _ _ Hu Hc H2) in Hcur |- *;
        destruct (VWF_sorts _ _ _ _ _ HV) as [Hs _];
        exact (proj1 (lem_vwf_forward _ _ _ _ _ Hwo HV) π (PathOf_transfer _ _ _ _ Hcur Hs Hπ)) end.
    - (* advanceField: only the entry at [(K,k)] is replaced *)
      match goal with H1 : MRes _ _ _ l' (replace ?a _ ?g), H2 : MRes _ _ _ l ?a,
                      Hj : proj ?a [_] = Some ?cj, HV : VWF _ _ _ ?cj _ ?g |- _ =>
        rewrite (MRes_functional _ _ _ _ Hu Hc' H1); rewrite (MRes_functional _ _ _ _ Hu Hc H2) in Hcπ, Hcur |- *;
        rename Hj into Hpj; rename HV into HVf end.
      destruct π as [|κ π'].
      + exists (cur_idx c'0), (cur_idx c'0). rewrite !root_at_nil. split_and!; [done|done|lia].
      + destruct (decide (κ = MkKey K k)) as [->|Hne].
        * rewrite (proj_one _ _ _ Hpj) in Hcπ. destruct (VWF_sorts _ _ _ _ _ HVf) as [Hs _].
          assert (Hp' : PathOf DD (lty_ty t0) π') by (apply (proj_defined_iff _ _ _ Hs); by eexists).
          destruct (proj1 (lem_vwf_forward _ _ _ _ _ Hwo HVf) π' Hp') as (i & i' & Hi & Hi' & Hle).
          exists i, i'. split_and!; [|rewrite (root_at_proj _ g _ π'); [done|by rewrite proj_replace_eq]|done].
          rewrite (root_at_proj _ cj _ π'); [done|]. by apply proj_one.
        * exists (cur_idx cπ), (cur_idx cπ). split_and!; [by apply root_at_of_proj| |done].
          apply root_at_of_proj. by rewrite proj_replace_ne.
  Qed.

  (** Realization resolves both ends of a successor link. *)
  Lemma Pred_defined St C M l l' : CReal DD Θ St C M → Pred C l l' → MDef DD Θ M l ∧ MDef DD Θ M l'.
  Proof.
    intros Hcr (_ & [(K & Hk)|[(τ0 & Hk)|(K & k & t0 & Hk)]]); pose proof (Hcr _ _ Hk) as Hre; inversion Hre; subst;
      split; eexists; eassumption.
  Qed.

  (** Every link of a position chain of two or more is resolved. *)
  Lemma chain_links_defined St C M ρ ls : CReal DD Θ St C M → PosChain C ρ ls → 2 ≤ length ls →
    ∀ i a, ls !! i = Some a → MDef DD Θ M a.
  Proof.
    intros Hcr (_ & _ & Hl) Hlen [|i] a Ha.
    - destruct (lookup_lt_is_Some_2 ls 1) as [b Hb]; [lia|]. exact (proj1 (Pred_defined St C M a b Hcr (Hl 0 a b Ha Hb))).
    - destruct (lookup_lt_is_Some_2 ls i) as [b Hb]; [apply lookup_lt_Some in Ha; lia|].
      exact (proj2 (Pred_defined St C M b a Hcr (Hl i b a Hb Ha))).
  Qed.

  (** lem:chain-forward: (1) at a successor link with [M] defined at both
      ends; (2) at any two links of one position chain, the earlier at or
      below the later. At every path of the position's type both indices
      are defined. *)
  Theorem lem_chain_forward St C M :
    WriteOnce St → CReal DD Θ St C M → MWF DD Θ M →
    (∀ l l', Pred C l l' → MDef DD Θ M l → MDef DD Θ M l' →
       ∀ τ, TyAt DD Θ (loc_pos l) τ → ∀ π, PathOf DD τ π →
       ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' →
         ∃ i i', root_at c π = Some i ∧ root_at c' π = Some i' ∧ i ≤ i') ∧
    (∀ ρ ls, PosChain C ρ ls → ∀ τ, TyAt DD Θ ρ τ → ∀ π, PathOf DD τ π →
       ∀ i j a b, i ≤ j → ls !! i = Some a → ls !! j = Some b →
       ∀ c c', MRes DD Θ M a c → MRes DD Θ M b c' →
         ∃ k k', root_at c π = Some k ∧ root_at c' π = Some k' ∧ k ≤ k').
  Proof.
    intros Hwo Hcr HM. split.
    { intros l l' Hp _ _ τ HT π Hπ c c' Hc Hc'. exact (succ_index_le St C M l l' τ π c c' Hwo Hcr HM Hp HT Hπ Hc Hc'). }
    intros ρ ls Hch τ HT π Hπ i j a b Hij Ha. revert b. induction Hij as [|j Hij IH]; intros b Hb c c' Hc Hc'.
    - rewrite Ha in Hb. injection Hb as <-. rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc).
      destruct Hch as (_ & Hall & _). pose proof (proj1 (Forall_lookup _ _) Hall _ _ Ha) as Hpa. simpl in Hpa.
      destruct (MRes_typed M a c (proj1 HM) Hc) as (τR & τ1 & HΘ & Ht1 & Hcur).
      destruct HT as (τR' & HΘ' & Ht'). rewrite Hpa in HΘ, Ht1. rewrite HΘ in HΘ'. injection HΘ' as <-.
      rewrite (TypeAt_functional _ _ _ _ Ht1 Ht') in Hcur.
      destruct (proj2 (proj_defined_iff _ _ _ Hcur) Hπ) as [cπ Hcπ].
      exists (cur_idx cπ), (cur_idx cπ). split_and!; [by apply root_at_of_proj|by apply root_at_of_proj|done].
    - destruct (lookup_lt_is_Some_2 ls j) as [m Hm]; [apply lookup_lt_Some in Hb; lia|].
      pose proof Hch as (_ & Hall & Hl). pose proof (Hl j m b Hm Hb) as Hp.
      destruct (Pred_defined St C M m b Hcr Hp) as [[cm Hcm] _].
      destruct (IH m Hm c cm Hc Hcm) as (k & km & Hk & Hkm & Hle1).
      assert (HTm : TyAt DD Θ (loc_pos m) τ) by (by rewrite (proj1 (Forall_lookup _ _) Hall _ _ Hm)).
      destruct (succ_index_le St C M m b τ π cm c' Hwo Hcr HM Hp HTm Hπ Hcm Hc') as (km' & k' & Hkm' & Hk' & Hle2).
      rewrite Hkm in Hkm'. injection Hkm' as <-. exists k, k'. split_and!; [done|done|lia].
  Qed.

  (** Along [advanceField] links at [K]'s other field indices, the
      projection at [(K,j)] is carried: the earlier fields' replacements
      leave the selected later field's sub-cursor, not the whole cursor. *)
  Lemma proj_preserved St C M ρ K j (ls : nat → Atom) k c0 cκ :
    MAtomsUnique M → CReal DD Θ St C M →
    (∀ i, 1 ≤ i → i ≤ k → ∃ ki t, ki ≠ j ∧ C !! MkLoc (ls i) ρ = Some (LAdvField (MkLoc (ls (i - 1)) ρ) K ki t)) →
    MRes DD Θ M (MkLoc (ls 0) ρ) c0 → proj c0 [MkKey K j] = Some cκ →
    ∀ i, i ≤ k → ∃ ci, MRes DD Θ M (MkLoc (ls i) ρ) ci ∧ proj ci [MkKey K j] = Some cκ.
  Proof.
    intros Hu Hcr Hlinks H0 Hκ. induction i as [|i IH]; intros Hi; [by exists c0|].
    destruct (IH ltac:(lia)) as (ci & Hci & Hpi).
    destruct (Hlinks (S i) ltac:(lia) Hi) as (ki & t & Hne & Hk). simpl in Hk. rewrite Nat.sub_0_r in Hk.
    pose proof (Hcr _ _ Hk) as Hre. inversion Hre; subst.
    match goal with H1 : MRes _ _ _ (MkLoc (ls (S i)) ρ) (replace ?a _ ?g), H2 : MRes _ _ _ (MkLoc (ls i) ρ) ?a |- _ =>
      rewrite <-(MRes_functional _ _ _ _ Hu Hci H2) in H1; exists (replace ci (MkKey K ki) g); split; [exact H1|] end.
    rewrite proj_replace_ne; [done|]. intros [=]. congruence.
  Qed.

  (** [M(L^{ρ.κ})] is [M(L^ρ)↓κ]. *)
  Lemma MRes_child M L ρ κ c0 c1 : MWF DD Θ M →
    MRes DD Θ M (MkLoc L ρ) c0 → MRes DD Θ M (MkLoc L (pos_extend ρ [κ])) c1 → proj c0 [κ] = Some c1.
  Proof.
    intros [Hty Hu] H0 H1. destruct (MRes_typed M _ c1 Hty H1) as (τR & τ1 & HΘ & Ht1 & _). simpl in HΘ, Ht1.
    destruct (TypeAt_app_inv _ _ _ _ Ht1) as (τ0 & Ht0 & Hκ).
    destruct ρ as [R π]. simpl in *.
    destruct (MRes_proj M L R π c0 τR τ0 [κ] Hty H0 HΘ Ht0 (TypeAt_PathOf _ _ _ Hκ)) as (c2 & Hc2 & Hr2).
    by rewrite (MRes_functional _ _ _ _ Hu Hr2 H1) in Hc2.
  Qed.

  (** lem:field-projection. *)
  Theorem lem_field_projection St C A (N : LocSet) M R π0 DC j E Lx :
    WriteOnce St → AOfSort DD Θ A → MWF DD Θ M → CReal DD Θ St C M →
    Observe DD Θ A R π0 (OLoc E) → ChainRoot C E (MkLoc Lx (MkPos R π0)) →
    MkLoc Lx (MkPos R (π0 ++ [MkKey DC j])) ∈ N →
    MDef DD Θ M E → MDef DD Θ M (MkLoc Lx (MkPos R (π0 ++ [MkKey DC j]))) →
    (∃ (k : nat) (ls : nat → Atom), ls 0 = Lx ∧ ls k = loc_atom E ∧
       ∀ i, 1 ≤ i → i ≤ k → ∃ ki t, ki < j ∧
         C !! MkLoc (ls i) (MkPos R π0) = Some (LAdvField (MkLoc (ls (i - 1)) (MkPos R π0)) DC ki t)) →
    (∃ cE cx, MRes DD Θ M E cE ∧ MRes DD Θ M (MkLoc Lx (MkPos R (π0 ++ [MkKey DC j]))) cx ∧
       proj cE [MkKey DC j] = Some cx) ∧
    ∀ cE cx, MRes DD Θ M E cE → MRes DD Θ M (MkLoc Lx (MkPos R (π0 ++ [MkKey DC j]))) cx →
      proj cE [MkKey DC j] = Some cx.
  Proof.
    intros _ _ HM Hcr HE _ _ [cE HcE] [cx Hcx] (k & ls & H0 & Hk & Hlinks).
    assert (HEp : E = MkLoc (ls k) (MkPos R π0)).
    { rewrite Hk. pose proof HE as (τR & f & L & _ & _ & _ & _ & HEe)%Observe_loc_iff. by rewrite HEe. }
    assert (Hall : ∀ cE cx, MRes DD Θ M E cE → MRes DD Θ M (MkLoc Lx (MkPos R (π0 ++ [MkKey DC j]))) cx →
      proj cE [MkKey DC j] = Some cx).
    { intros cE' cx' HcE' Hcx'.
      assert (Hx0 : ∃ c0, MRes DD Θ M (MkLoc (ls 0) (MkPos R π0)) c0).
      { destruct k as [|k].
        - exists cE'. rewrite <-HEp. done.
        - destruct (Hlinks 1 ltac:(lia) ltac:(lia)) as (k1 & t & _ & Hc1). simpl in Hc1.
          assert (Hp : Pred C (MkLoc (ls 0) (MkPos R π0)) (MkLoc (ls 1) (MkPos R π0))) by (split; [done|right; right; eauto]).
          exact (proj1 (Pred_defined St C M _ _ Hcr Hp)). }
      destruct Hx0 as [c0 Hc0]. rewrite H0 in Hc0.
      pose proof (MRes_child M Lx (MkPos R π0) (MkKey DC j) c0 cx' HM Hc0 Hcx') as Hκ.
      rewrite <-H0 in Hc0.
      destruct (proj_preserved St C M (MkPos R π0) DC j ls k c0 cx' (proj2 HM) Hcr
        ltac:(intros i Hi1 Hi2; destruct (Hlinks i Hi1 Hi2) as (ki & t & Hlt & Hc); exists ki, t; split; [lia|done])
        Hc0 Hκ k ltac:(lia)) as (ck & Hck & Hpk).
      rewrite <-HEp in Hck. by rewrite (MRes_functional _ _ _ _ (proj2 HM) HcE' Hck). }
    split; [|exact Hall]. exists cE, cx. split_and!; [done|done|by apply Hall].
  Qed.
End forward.
