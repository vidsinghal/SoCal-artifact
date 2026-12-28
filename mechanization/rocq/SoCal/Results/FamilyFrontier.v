(** * lem:family-frontier: the family-wide allocation-frontier bound (core)

    The Rocq counterpart of the core of Lean's [lem_family_frontier]
    ([Results/FamilyFrontier.lean]), parts A–E of the source's proof, with
    lem:advance-claim-below's bound (parts 1 and 3) taken as a hypothesis.

    - [front_boundary_pending], [front_boundary_consumable]: the head of the
      proof, [f = front(E) = memFront(E)]: for a pending [E] (the frontier
      and the boundary are both [M(E)]) and for a consumable non-pending [E]
      (both are the end of [E]'s traversal). [front_exists_pending],
      [front_exists_consumable]: such an [f] exists.
    - [family_frontier_core]: if [f(ε)] stands past every written cell at
      [ρ], then [f(π_c)] stands past every written cell at [ρ.π_c], for every
      non-empty path [π_c] of [ρ]'s type. [MaxIdx] is an integer, [-1] where
      nothing is written (A). The failure of the conclusion is the failure
      of a decided integer comparison ([Z_lt_dec]); its witness is the
      written index attaining [MaxIdx] (A), covered by a consumable member
      (B, swf:claims-cover, at an allocated position by the write log's
      condition 1) standing at a prefix of [ρ.π_c] (C). At [ρ]
      swf:member-front contradicts it (D1); strictly below [ρ] the advance
      bound does (D2); strictly above [ρ], lem:deep-extent and
      lem:read-address find the node whose tag cell at [ρ] precedes the
      covered cell by swf:node-order and follows it by swf:cursor-cut (E). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Alloc Results.Alloc Typing StoreWF Results.StoreWF
  Results.ReadAddress Results.DeepExtent Results.MaxStamp.

Section boundary.
  Context {DD : Decls} {Θ : Theta}.

  (** A pending [E]: the frontier is [M(E)], the member boundary's first
      case. *)
  Lemma front_boundary_pending St M N U E f :
    E ∈ N → Front DD Θ St M N E f → MemBoundary DD Θ St M N U E f.
  Proof. intros HN (c0 & Hc0 & [(HN' & _)|(_ & ->)]); [done|by left]. Qed.

  Lemma front_exists_pending St M N U E c :
    E ∈ N → MRes DD Θ M E c → Front DD Θ St M N E c ∧ MemBoundary DD Θ St M N U E c.
  Proof. intros HN Hc. split; [by apply Front_pending|by left]. Qed.

  (** A consumable, non-pending [E]: the frontier is the end of [E]'s
      traversal, the member boundary's second case. *)
  Lemma front_boundary_consumable St M N U E f :
    WfDecl DD → MAtomsUnique M → ClaimsWalk DD Θ St M U → E ∈ U → E ∉ N →
    Front DD Θ St M N E f → MemBoundary DD Θ St M N U E f.
  Proof.
    intros Hwf Hu Hw HU HN Hf. destruct (Hw E HU) as (c & Hc & _ & τ & c' & HT & Hv).
    rewrite (Front_functional St M N E f c' Hwf Hu Hf (Front_traversal St M N E c τ c' HN Hc HT Hv)).
    right. split; [done|]. by exists c, τ.
  Qed.

  Lemma front_exists_consumable St M N U E :
    ClaimsWalk DD Θ St M U → E ∈ U → E ∉ N → ∃ f, Front DD Θ St M N E f ∧ MemBoundary DD Θ St M N U E f.
  Proof.
    intros Hw HU HN. destruct (Hw E HU) as (c & Hc & _ & τ & c' & HT & Hv). exists c'. split.
    - by eapply Front_traversal.
    - right. split; [done|]. by exists c, τ.
  Qed.
End boundary.

Section ff.
  Context {DD : Decls} {Θ : Theta}.
  Context (St : Store) (M : MEnv) (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet).
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St) (HM : MWF DD Θ M)
    (Hswf : StoreWF DD Θ Σ C A N U M St).

  (** lem:family-frontier, parts A–E, the advance bound given. *)
  Theorem family_frontier_core ρ τ E f :
    TyAt DD Θ ρ τ → ObsAt DD Θ A ρ (OLoc E) → loc_pos E = ρ →
    MemBoundary DD Θ St M N U E f → Front DD Θ St M N E f →
    (∀ πd Lu, PathOf DD τ πd → πd ≠ [] → MkLoc Lu (pos_extend ρ πd) ∈ U →
       ∃ κ, πd = [κ] ∧ ∀ ce τκ πe, EndOf DD Θ St M (MkLoc Lu (pos_extend ρ πd)) ce →
         TypeAt DD τ πd τκ → PathOf DD τκ πe →
         ∃ a b, root_at ce πe = Some a ∧ root_at f (πd ++ πe) = Some b ∧ a ≤ b) →
    (Z.of_nat (cur_idx f) > max_idx St ρ)%Z →
    ∀ πc, PathOf DD τ πc → πc ≠ [] →
      ∃ k, root_at f πc = Some k ∧ (Z.of_nat k > max_idx St (pos_extend ρ πc))%Z.
  Proof.
    intros HT HO HEp Hb Hf HB Hroot πc Hπc Hne.
    pose proof Hwl as [Hlog Hwo]. pose proof HM as [Hty Hu].
    pose proof Hswf as (_ & _ & _ & _ & Hwalk & Hcover & _ & _ & _ & Hno & Hcut & _ & Hmf & _).
    assert (HTE : TyAt DD Θ (loc_pos E) τ) by (by rewrite HEp).
    assert (Hmem : E ∈ N ∪ U) by (destruct Hb as [[? _]|[? _]]; set_solver).
    (* [f] is a cursor of [τ], so defined at [π_c]. *)
    destruct (root_at_defined _ _ _ (MemBoundary_cursor St M N U E f τ HM Hb HTE) Hπc) as [k Hk].
    exists k. split; [done|].
    destruct (Z_lt_dec (max_idx St (pos_extend ρ πc)) (Z.of_nat k)) as [Hlt|Hge]; [lia|exfalso].
    (* A. [MaxIdx] is [-1] or a written index [b]; [-1] is below [k]. *)
    destruct (max_idx_attained St (pos_extend ρ πc)) as [Hm|(b & Hbw & Hbm)]; [lia|].
    assert (Hkb : k ≤ b) by lia.
    (* B. coverage of [b], at an allocated position (write log, condition 1). *)
    assert (Hal : AllocPos DD Θ M (pos_extend ρ πc)).
    { pose proof Hbw as Hbw'. apply written_at_spec, elem_of_addrs in Hbw' as (K & HK). exact (Hlog _ HK). }
    destruct (Hcover _ b Hal Hbw)
      as (lu & π' & τu & cu & ce & k1 & k2 & HU & HTu & Hπ' & Hpos & Hcu & Hce & Hk1 & Hk2 & Hb12).
    (* C. the covering member stands at a prefix of [ρ.π_c]. *)
    destruct lu as [Lu [R1 p1]]. destruct ρ as [R p]. unfold Below, pos_extend in Hpos. simpl in Hpos.
    injection Hpos as HR Hpp. subst R1.
    (* D. at [ρ] or below it. *)
    assert (HD : ∀ πd, p1 = p ++ πd → πc = πd ++ π' → False).
    { intros πd -> ->. destruct (decide (πd = [])) as [->|Hd0].
      - (* D1: swf:member-front at [ρ], the member [L_u]. *)
        simpl in *. rewrite app_nil_r in HU, HTu, Hcu, Hce.
        destruct (Hmf R p E (MkLoc Lu (MkPos R p)) HO ltac:(set_solver) eq_refl ltac:(by exists cu))
          as (_ & Hall).
        destruct (Hall ce f τ π' (or_intror (conj HU Hce)) Hf HT Hπc) as (kb & kf & Hkb' & Hkf & Hle).
        assert (kb = k2) by congruence. assert (kf = k) by congruence. lia.
      - (* D2: the advance bound at [π_d]. *)
        destruct (PathOf_app_inv _ _ _ Hπc) as (τκ & Hτκ & Hπe).
        destruct (HB πd Lu (TypeAt_PathOf _ _ _ Hτκ) Hd0 HU) as (κ & _ & Hall).
        destruct (Hall ce τκ π' Hce Hτκ Hπe) as (a & b' & Ha & Hb' & Hab).
        assert (a = k2) by congruence. assert (b' = k) by congruence. lia. }
    destruct (app_eq_app _ _ _ _ Hpp) as (α & [[Hp1 Hπ'1]|[Hp1 Hπ'1]]); [|exact (HD α Hp1 Hπ'1)].
    destruct α as [|κ0 α'].
    { apply (HD []); [by rewrite Hp1, !app_nil_r|simpl in *; by subst π']. }
    (* E. strictly above [ρ]: [p = p1.α], [π'' = α.π_c], [α ≠ ε]. *)
    set (α := κ0 :: α') in *. subst p π'.
    destruct (Hwalk _ HU) as (c0 & Hc0 & _ & τ0 & c0' & HT0 & Hv0).
    rewrite (MRes_functional _ _ _ _ Hu Hc0 Hcu) in Hv0. rewrite (TyAt_functional _ _ _ HT0 HTu) in Hv0.
    assert (ce = c0') as <- by (eapply EndOf_functional; [done|done|exact Hce|by exists cu, τu]).
    apply VWF_iff_tree in Hv0 as (t & Hvt & Hct).
    (* E1. [b] is read by [L_u]'s traversal at [π'']. *)
    destruct (lem_deep_extent St t _ cu τu ce _ Hwo Hvt Hct Hπ') as (i & e & Hi & He & _ & _ & H3 & H4).
    rewrite Hk1 in Hi. injection Hi as <-. rewrite Hk2 in He. injection He as <-.
    assert (Hrd : ReadAt t (MkAddr (pos_extend (MkPos R p1) (α ++ πc)) b) (α ++ πc)).
    { destruct (H3 b ltac:(lia) ltac:(lia)) as [->|Hr]; [apply H4; [done|lia]|done]. }
    (* E2. the use reading the parent tag at [ρ], and its own tag cell. *)
    destruct πc as [|[K j] πr]; [done|].
    destruct (lem_read_address t _ α K j πr Hrd) as (aN & tN & HUN & HoN & HK & Hj1 & Hj2 & Hrj & Hrn & _).
    pose proof (read_address_not_root St t _ α K j πr aN tN Hvt HUN HoN HK Hj1 Hj2 Hrj) as Hneq.
    pose proof (UseAt_pos St t aN α tN Hvt HUN HoN) as HpN. rewrite Hct in HpN.
    unfold vconcl, vi_concl, pos_extend in HpN. simpl in HpN.
    assert (Htw : vi_i (vt_inst tN) ∈ written_at St (MkPos R (p1 ++ α))).
    { apply written_at_spec. rewrite <-HpN. apply (reads_in_addrs (DD := DD) St tN); [by eapply occ_valid|].
      exact (ReadAt_reads tN _ [] (root_read tN)). }
    (* E3. swf:node-order at that node. *)
    destruct (Hno _ cu τu ce t tN HU Hcu HTu Hvt Hct (occ_subtrees _ _ _ HoN) _ Hrn Hneq)
      as (n0 & n & Hs0 & Hs & Hlt0).
    (* E4. swf:cursor-cut at [E], paths [ε] and [π_c]. *)
    assert (Htw' : vi_i (vt_inst tN) ∈ written_at St (Below (loc_pos E) [])).
    { rewrite HEp. unfold Below. by rewrite pos_extend_nil. }
    assert (Hlt' : vi_i (vt_inst tN) < cur_idx f).
    { pose proof (max_idx_upper _ _ _ Htw). lia. }
    assert (Hbw' : b ∈ written_at St (Below (loc_pos E) ([] ++ MkKey K j :: πr))) by (by rewrite HEp).
    destruct (Hcut E f τ [] (MkKey K j :: πr) (cur_idx f) k (vi_i (vt_inst tN)) b Hmem Hb HTE
      (PathOf_nil _ _) Hπc (root_at_nil f) Hk Htw' Hlt' Hbw' Hkb) as (n1 & n2 & Hs1 & Hs2 & Hlt12).
    rewrite HEp in Hs1, Hs2. unfold Below in Hs1, Hs2. rewrite pos_extend_nil in Hs1.
    assert (Hx : pos_extend (MkPos R p1) (α ++ MkKey K j :: πr) = pos_extend (MkPos R (p1 ++ α)) (MkKey K j :: πr)).
    { unfold pos_extend. cbn [pos_region pos_path]. by rewrite app_assoc. }
    rewrite Hx in Hs. simpl in Hs2.
    rewrite <-HpN in Hs1.
    pose proof (Stamp_unique _ _ _ _ Hwo Hs0 Hs1). pose proof (Stamp_unique _ _ _ _ Hwo Hs Hs2). lia.
  Qed.
End ff.
