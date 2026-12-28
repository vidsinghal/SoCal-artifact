(** * lem:max-stamp: the maximal violating-cell witness

    The Rocq counterpart of Lean's [lem_max_stamp] ([Results/MaxStamp.lean]).

    - [Violating St ρ τ c π₀ π' i]: a written cell of [S(ρ.π')] at an index
      at or above [c(π')], at a path [π'] of [τ] having [π₀] as a prefix;
      relative to the fixed cursor [c] and base path [π₀].
    - [viol_stamp]: "some violating cell has stamp [n]", decided from the
      store's [n]-th event alone ([viol_stamp_dec]): its address's region
      and path (the path past [ρ]'s by [strip_prefix]), the prefix,
      [paths(τ)], the written set, and [c]'s projection there. No
      occurrence in a function-valued family is decided.
    - [greatest_below]: a greatest [n < N] satisfying a decidable predicate,
      by search; [max_violating]: the violating cell of greatest stamp,
      over every eligible path at once. Stamps, not indices, are compared.
    - [max_stamp_core]: the selected cell is the root cell of an actual
      consumable member [L_w^{ρ.π_b} ∈ U], with its resolution, at the
      clauses the proof reads; [lem_max_stamp] at the source's hypotheses
      (swf:claims-disjoint is not read). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Alloc Results.Alloc Typing StoreWF LocAction Results.LocAction
  Results.ReadAddress Results.DeepExtent.

Section viol.
  Context {DD : Decls}.

  Definition Violating (St : Store) (ρ : Pos) (τ : Ty) (c : cursor) (π0 π' : Path) (i : nat) : Prop :=
    π0 `prefix_of` π' ∧ PathOf DD τ π' ∧ i ∈ written_at St (pos_extend ρ π') ∧
    ∃ k, root_at c π' = Some k ∧ k ≤ i.

  Definition viol_stamp (St : Store) (ρ : Pos) (τ : Ty) (c : cursor) (π0 : Path) (n : nat) : Prop :=
    ∃ π' i, Violating St ρ τ c π0 π' i ∧ Stamp St (MkAddr (pos_extend ρ π') i) n.

  #[local] Instance Violating_dec St ρ τ c π0 π' i : Decision (Violating St ρ τ c π0 π' i).
  Proof.
    unfold Violating. destruct (root_at c π') as [k|].
    - destruct (decide (k ≤ i)) as [Hk|Hk].
      + assert (Decision (∃ k', Some k = Some k' ∧ k' ≤ i)) as Hd by (left; by exists k).
        apply _.
      + assert (Decision (∃ k', Some k = Some k' ∧ k' ≤ i)) as Hd by (right; by intros (k' & [= <-] & ?)).
        apply _.
    - assert (Decision (∃ k', (None : option nat) = Some k' ∧ k' ≤ i)) as Hd by (right; by intros (? & ? & _)).
      apply _.
  Defined.

  (** Decided from the [n]-th event's own data. *)
  Lemma viol_stamp_dec St ρ τ c π0 n : {viol_stamp St ρ τ c π0 n} + {¬ viol_stamp St ρ τ c π0 n}.
  Proof.
    destruct (St !! n) as [[[q i] K]|] eqn:Hn.
    - destruct (decide (pos_region q = pos_region ρ)) as [Hr|Hr].
      + destruct (strip_prefix (pos_path ρ) (pos_path q)) as [π'|] eqn:Hs.
        * apply strip_prefix_Some in Hs.
          destruct (decide (Violating St ρ τ c π0 π' i)) as [Hv|Hv].
          -- left. exists π', i. split; [done|]. exists K. rewrite Hn. f_equal. f_equal. f_equal.
             destruct q, ρ. unfold pos_extend. simpl in *. by subst.
          -- right. intros (π'' & i' & Hv' & K' & Hn'). rewrite Hn in Hn'. injection Hn' as Hq -> ->.
             apply Hv. assert (π'' = π') as -> ; [|done].
             rewrite Hq in Hs. unfold pos_extend in Hs. simpl in Hs. by apply app_inv_head in Hs.
        * right. intros (π'' & i' & _ & K' & Hn'). rewrite Hn in Hn'. injection Hn' as Hq _ _.
          rewrite Hq in Hs. unfold pos_extend in Hs. simpl in Hs. by rewrite strip_prefix_app in Hs.
      + right. intros (π'' & i' & _ & K' & Hn'). rewrite Hn in Hn'. injection Hn' as Hq _ _.
        apply Hr. rewrite Hq. done.
    - right. intros (π'' & i' & _ & K' & Hn'). by rewrite Hn in Hn'.
  Qed.
End viol.

(** A greatest [n < N] satisfying a decidable predicate. *)
Lemma greatest_below (P : nat → Prop) (Pdec : ∀ n, {P n} + {¬ P n}) N :
  (∃ n, n < N ∧ P n) → ∃ n, n < N ∧ P n ∧ ∀ n', n' < N → P n' → n' ≤ n.
Proof.
  induction N as [|N IH]; intros (n & Hn & HP); [lia|].
  destruct (Pdec N) as [HN|HN].
  - exists N. split_and!; [lia|done|]. intros n' ? _. lia.
  - destruct (IH ltac:(exists n; split; [|done]; destruct (decide (n = N)) as [->|]; [done|lia]))
      as (m & Hm & HPm & Hmax).
    exists m. split_and!; [lia|done|]. intros n' Hn' HP'. destruct (decide (n' = N)) as [->|]; [done|].
    apply Hmax; [lia|done].
Qed.

Section select.
  Context {DD : Decls}.

  (** The violating cell of greatest stamp, over every eligible path. *)
  Lemma max_violating St ρ τ c π0 :
    (∃ π' i, Violating (DD := DD) St ρ τ c π0 π' i) →
    ∃ πb kb nb, Violating (DD := DD) St ρ τ c π0 πb kb ∧ Stamp St (MkAddr (pos_extend ρ πb) kb) nb ∧
      ∀ π' i n, Violating (DD := DD) St ρ τ c π0 π' i → Stamp St (MkAddr (pos_extend ρ π') i) n → n ≤ nb.
  Proof.
    intros (π1 & i1 & Hv1).
    pose proof Hv1 as (_ & _ & Hw1 & _). apply written_at_spec, Stamp_iff_addrs in Hw1 as (n1 & Hn1).
    destruct (greatest_below (viol_stamp (DD := DD) St ρ τ c π0) (viol_stamp_dec St ρ τ c π0) (length St)
      ltac:(exists n1; split; [exact (Stamp_lt _ _ _ Hn1)|by exists π1, i1]))
      as (nb & Hnb & (πb & kb & Hvb & Hsb) & Hmax).
    exists πb, kb, nb. split_and!; [done|done|]. intros π' i n Hv Hs.
    apply Hmax; [exact (Stamp_lt _ _ _ Hs)|by exists π', i].
  Qed.
End select.

(** ** The classification *)

Lemma root_cell_concl t ρ c τ c' : vconcl t = VJ ρ c τ c' → root_cell t = MkAddr ρ (cur_idx c).
Proof. destruct t as [r kids]. unfold vconcl, vi_concl, vi_in. simpl. intros [= <- <- _ _]. done. Qed.

Lemma Stamp_written St a n : Stamp St a n → addr_idx a ∈ written_at St (addr_pos a).
Proof. intros (K & HK). apply written_at_spec, elem_of_addrs. exists K. destruct a. by eapply elem_of_list_lookup_2. Qed.

Lemma written_Stamp St ρ i : i ∈ written_at St ρ → ∃ n, Stamp St (MkAddr ρ i) n.
Proof. intros H. apply written_at_spec, Stamp_iff_addrs in H. done. Qed.

Section maxstamp.
  Context {DD : Decls} {Θ : Theta}.

  (** A member-boundary cursor is a cursor of the member's type. *)
  Lemma MemBoundary_cursor St M N U lx c τ :
    MWF DD Θ M → MemBoundary DD Θ St M N U lx c → TyAt DD Θ (loc_pos lx) τ → IsCursor DD τ c.
  Proof.
    intros [Hty _] [[_ Hc]|[_ (c0 & τ0 & Hc0 & HT0 & HV)]] HT.
    - destruct (MRes_typed M lx c Hty Hc) as (τR & τ1 & HΘ & Ht1 & Hcur).
      destruct HT as (τR' & HΘ' & Ht'). rewrite HΘ in HΘ'. injection HΘ' as <-.
      by rewrite (TypeAt_functional _ _ _ _ Ht1 Ht') in Hcur.
    - assert (τ0 = τ) as -> by (eapply TyAt_functional; eauto). exact (proj2 (VWF_sorts _ _ _ _ _ HV)).
  Qed.

  Theorem max_stamp_core St M N U lx c τ π0 :
    WfDecl DD → WLog (AllocPos DD Θ M) St → MWF DD Θ M →
    ClaimsWalk DD Θ St M U → ClaimsCover DD Θ St M U → NodeOrder DD Θ St M U → CursorCut DD Θ St M N U →
    lx ∈ N ∪ U → MemBoundary DD Θ St M N U lx c → TyAt DD Θ (loc_pos lx) τ → PathOf DD τ π0 →
    (∀ i k, i ∈ written_at St (pos_extend (loc_pos lx) π0) → root_at c π0 = Some k → i < k) →
    (∃ π' i, Violating (DD := DD) St (loc_pos lx) τ c π0 π' i) →
    ∃ πb kb nb, Violating (DD := DD) St (loc_pos lx) τ c π0 πb kb ∧
      Stamp St (MkAddr (pos_extend (loc_pos lx) πb) kb) nb ∧
      (∀ π' i n, Violating (DD := DD) St (loc_pos lx) τ c π0 π' i →
         Stamp St (MkAddr (pos_extend (loc_pos lx) π') i) n → n ≤ nb) ∧
      ∃ lw cw, lw ∈ U ∧ loc_pos lw = pos_extend (loc_pos lx) πb ∧ MRes DD Θ M lw cw ∧ cur_idx cw = kb.
  Proof.
    intros Hwf [Hlog Hwo] HM Hwalk Hcover Hno Hcut Hmem Hb HT Hπ0 Hnone Hsome.
    set (ρ := loc_pos lx) in *.
    pose proof (MemBoundary_cursor St M N U lx c τ HM Hb HT) as Hcurc.
    (* A. the greatest stamp *)
    destruct (max_violating St ρ τ c π0 Hsome) as (πb & kb & nb & Hvb & Hsb & Hmax).
    exists πb, kb, nb. split_and!; [done|done|done|].
    pose proof Hvb as (Hpre & Hπb & Hkb & kc & Hkc & Hge).
    assert (Hne0 : πb ≠ π0) by (intros ->; specialize (Hnone kb kc Hkb Hkc); lia).
    (* B. what covers [b] *)
    assert (Halloc : AllocPos DD Θ M (pos_extend ρ πb)).
    { destruct Hsb as (K & HK). exact (Hlog _ (elem_of_list_lookup_2 _ _ _ HK)). }
    destruct (Hcover _ _ Halloc Hkb) as (lu & π2 & τ' & cu & ce & k1 & k2 & Hlu & HTu & Hπ2 & Hpos & Hcu & Hce & Hk1 & Hk2
      & Hk12).
    destruct (Hwalk lu Hlu) as (cw & Hcw & Hcww & τw & cw' & HTw & HVw).
    assert (τw = τ') as -> by (eapply TyAt_functional; eauto).
    rewrite (MRes_functional _ _ _ _ (proj2 HM) Hcu Hcw) in Hk1.
    assert (Hce' : ce = cw').
    { destruct Hce as (c0 & τ0 & Hc0 & HT0 & HV0). rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc0 Hcw) in HV0.
      assert (τ0 = τ') as -> by (eapply TyAt_functional; eauto). exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf Hwo HV0 HVw). }
    subst ce.
    destruct (proj1 (VWF_iff_tree _ _ _ _ _) HVw) as (t & Hvt & Hct).
    destruct (deep_core St t Hvt π2 ltac:(by rewrite Hct)) as (i0 & e0 & Hi0 & He0 & _ & _ & Hall).
    rewrite Hct in Hi0, He0, Hall. simpl in Hi0, He0, Hall.
    rewrite Hi0 in Hk1. injection Hk1 as ->. rewrite He0 in Hk2. injection Hk2 as ->.
    assert (Hbread : ReadAt t (MkAddr (pos_extend ρ πb) kb) π2) by (unfold Below in Hpos; rewrite Hpos; apply Hall; lia).
    pose proof (root_cell_concl t _ _ _ _ Hct) as Hroot.
    (* positions: one region, [path(L_w) ++ π₂ = path(ρ) ++ π_b] *)
    unfold Below in Hpos.
    assert (Hreg : pos_region (loc_pos lu) = pos_region ρ) by (apply (f_equal pos_region) in Hpos; done).
    assert (Hpath : pos_path (loc_pos lu) ++ π2 = pos_path ρ ++ πb) by (apply (f_equal pos_path) in Hpos; done).
    assert (caseC : ∀ s, pos_path (loc_pos lu) = (pos_path ρ ++ π0) ++ s →
      ∃ lw cw, lw ∈ U ∧ loc_pos lw = pos_extend ρ πb ∧ MRes DD Θ M lw cw ∧ cur_idx cw = kb).
    { intros s Hs.
      (* C. the covering value stands at a descendant of [ρ.π₀] *)
      set (δ := π0 ++ s).
      assert (Hlupos : loc_pos lu = pos_extend ρ δ).
      { destruct (loc_pos lu) as [R1 p1] eqn:E, ρ as [R0 p0]. unfold pos_extend, δ. simpl in *. subst. by rewrite app_assoc. }
      assert (Hδb : δ ++ π2 = πb).
      { rewrite Hlupos in Hpath. unfold pos_extend in Hpath. simpl in Hpath. rewrite <-app_assoc in Hpath.
        by apply app_inv_head in Hpath. }
      destruct (decide (π2 = [] ∧ kb = cur_idx cw)) as [(-> & Hkw)|Hgood].
      { exists lu, cw. split_and!; [done| |done|done]. rewrite Hlupos, <-Hδb. by rewrite app_nil_r. }
      exfalso.
      (* [b] is read by [L_w]'s traversal and is not its root cell: node-order *)
      assert (Hbne : MkAddr (pos_extend ρ πb) kb ≠ root_cell t).
      { rewrite Hroot. intros Heq. injection Heq as Hp Hk. apply Hgood. split; [|done].
        rewrite Hpos in Hp. apply (f_equal pos_path) in Hp. unfold pos_extend in Hp. simpl in Hp.
        rewrite <-(app_nil_r (pos_path (loc_pos lu))) in Hp at 2. by apply app_inv_head in Hp. }
      destruct (Hno lu cw τ' cw' t t Hlu Hcw HTu Hvt Hct (occ_subtrees t [] t eq_refl) _ (ReadAt_reads _ _ _ Hbread) Hbne)
        as (n0 & nb' & Hn0 & Hnb' & Hlt).
      rewrite (Stamp_unique _ _ _ _ Hwo Hnb' Hsb) in Hlt.
      fold (root_cell t) in Hn0. rewrite Hroot, Hlupos in Hn0.
      assert (HPδ : PathOf DD τ δ).
      { rewrite <-Hδb in Hπb. destruct (PathOf_app_inv _ _ _ Hπb) as (τ0 & Ht0 & _). by eapply TypeAt_PathOf. }
      destruct (proj2 (proj_defined_iff _ _ _ Hcurc) HPδ) as [cδ Hcδ].
      assert (Hkδ : root_at c δ = Some (cur_idx cδ)) by (unfold root_at; by rewrite Hcδ).
      assert (Hwδ : cur_idx cw ∈ written_at St (pos_extend ρ δ)) by (by rewrite <-Hlupos).
      destruct (decide (cur_idx cδ ≤ cur_idx cw)) as [Hw|Hw].
      + (* the covering value's root cell is itself violating, of a greater stamp *)
        pose proof (Hmax δ (cur_idx cw) n0 ltac:(split_and!; [by exists s|done|done|by exists (cur_idx cδ)]) Hn0). lia.
      + (* swf:cursor-cut puts it below [b] *)
        destruct (Hcut lx c τ δ π2 (cur_idx cδ) kc (cur_idx cw) kb Hmem Hb HT HPδ ltac:(by rewrite Hδb) Hkδ
          ltac:(by rewrite Hδb) Hwδ ltac:(lia) ltac:(by rewrite Hδb) ltac:(lia)) as (n1 & n2 & Hn1 & Hn2 & Hlt').
        unfold Below in Hn1, Hn2. rewrite Hδb in Hn2.
        rewrite (Stamp_unique _ _ _ _ Hwo Hn1 Hn0) in Hlt'. rewrite (Stamp_unique _ _ _ _ Hwo Hn2 Hsb) in Hlt'. lia. }
    destruct (prefix_weak_total (pos_path ρ ++ π0) (pos_path (loc_pos lu)) (pos_path ρ ++ πb))
      as [(s & Hs)|(α & Hα)].
    { by apply prefix_app. }
    { exists π2. by rewrite Hpath. }
    { exact (caseC s Hs). }
    destruct α as [|κα α'].
    { apply (caseC []). by rewrite Hα, !app_nil_r. }
    (* D. the covering value stands above [ρ.π₀]: its use at [π_α] has [b] below it *)
    exfalso. set (α := κα :: α') in *.
    destruct Hpre as (r & Hr). destruct r as [|κ πr]; [by rewrite app_nil_r in Hr|].
    assert (Hπ2e : π2 = α ++ κ :: πr).
    { rewrite Hr, app_assoc, Hα, <-app_assoc in Hpath. by apply app_inv_head in Hpath. }
    rewrite Hπ2e in Hbread. destruct κ as [Kκ jκ].
    destruct (lem_read_address t _ α Kκ jκ πr Hbread) as (aN & tN & HUN & HoN & _ & _ & _ & _ & HrN & _).
    pose proof (UseAt_pos St t aN α tN Hvt HUN HoN) as HpN. rewrite Hct in HpN. simpl in HpN.
    assert (HpN' : vi_pos (vt_inst tN) = pos_extend ρ π0).
    { rewrite HpN.
      destruct (loc_pos lu) as [R1 p1], ρ as [R0 p0]. unfold pos_extend. simpl in *. subst. by rewrite Hα. }
    assert (HrootN : root_cell tN = MkAddr (pos_extend ρ π0) (vi_i (vt_inst tN))).
    { unfold root_cell. by rewrite HpN'. }
    assert (HbneN : MkAddr (pos_extend ρ πb) kb ≠ root_cell tN).
    { rewrite HrootN. intros Heq. injection Heq as Hp _. apply app_inv_head in Hp. by apply Hne0. }
    destruct (Hno lu cw τ' cw' t tN Hlu Hcw HTu Hvt Hct (occ_subtrees _ _ _ HoN) _ HrN HbneN)
      as (n0 & nb' & Hn0 & Hnb' & Hlt).
    rewrite (Stamp_unique _ _ _ _ Hwo Hnb' Hsb) in Hlt.
    fold (root_cell tN) in Hn0. rewrite HrootN in Hn0.
    pose proof (Stamp_written _ _ _ Hn0) as HwN. simpl in HwN.
    destruct (proj2 (proj_defined_iff _ _ _ Hcurc) Hπ0) as [c0 Hc0].
    assert (Hk0 : root_at c π0 = Some (cur_idx c0)) by (unfold root_at; by rewrite Hc0).
    destruct (decide (cur_idx c0 ≤ vi_i (vt_inst tN))) as [Hw|Hw].
    - specialize (Hnone _ _ HwN Hk0). lia.
    - destruct (Hcut lx c τ π0 (MkKey Kκ jκ :: πr) (cur_idx c0) kc (vi_i (vt_inst tN)) kb Hmem Hb HT Hπ0
        ltac:(by rewrite <-Hr) Hk0 ltac:(by rewrite <-Hr) HwN ltac:(lia) ltac:(by rewrite <-Hr) ltac:(lia))
        as (n1 & n2 & Hn1 & Hn2 & Hlt').
      unfold Below in Hn1, Hn2. rewrite <-Hr in Hn2.
      rewrite (Stamp_unique _ _ _ _ Hwo Hn1 Hn0) in Hlt'. rewrite (Stamp_unique _ _ _ _ Hwo Hn2 Hsb) in Hlt'. lia.
  Qed.
End maxstamp.

(** lem:max-stamp, as stated: ⊢data, a write log at the allocated
    positions, [M] of its sort, swf:claims-walk, swf:claims-cover,
    swf:claims-disjoint, swf:node-order and swf:cursor-cut; a pending or
    consumable member [L_x^ρ] resolved by [M], its member-boundary cursor
    [c] (either reading of [MemBoundary]: no nursery or [N]/[U]
    disjointness is asked to choose), [τ] the type at [ρ], [π₀ ∈ paths(τ)]
    with no violating cell there, and some violating cell. swf:claims-disjoint
    and the resolution hypothesis are not read ([max_stamp_core]). *)
Theorem lem_max_stamp {DD : Decls} {Θ : Theta} St M N U lx c τ π0 :
  WfDecl DD → WLog (AllocPos DD Θ M) St → MWF DD Θ M →
  ClaimsWalk DD Θ St M U → ClaimsCover DD Θ St M U → ClaimsDisjoint DD Θ St M U → NodeOrder DD Θ St M U →
  CursorCut DD Θ St M N U →
  lx ∈ N ∪ U → MDef DD Θ M lx → MemBoundary DD Θ St M N U lx c → TyAt DD Θ (loc_pos lx) τ → PathOf DD τ π0 →
  (∀ i k, i ∈ written_at St (pos_extend (loc_pos lx) π0) → root_at c π0 = Some k → i < k) →
  (∃ π' i, Violating (DD := DD) St (loc_pos lx) τ c π0 π' i) →
  ∃ πb kb nb, Violating (DD := DD) St (loc_pos lx) τ c π0 πb kb ∧
    Stamp St (MkAddr (pos_extend (loc_pos lx) πb) kb) nb ∧
    (∀ π' i n, Violating (DD := DD) St (loc_pos lx) τ c π0 π' i →
       Stamp St (MkAddr (pos_extend (loc_pos lx) π') i) n → n ≤ nb) ∧
    ∃ lw cw, lw ∈ U ∧ loc_pos lw = pos_extend (loc_pos lx) πb ∧ MRes DD Θ M lw cw ∧ cur_idx cw = kb.
Proof.
  intros Hwf Hlog HM Hwalk Hcover _ Hno Hcut Hmem _ Hb HT Hπ0 Hnone Hsome.
  exact (max_stamp_core St M N U lx c τ π0 Hwf Hlog HM Hwalk Hcover Hno Hcut Hmem Hb HT Hπ0 Hnone Hsome).
Qed.
