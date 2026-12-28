(** * The runtime map and store across D-LetLoc-After

    Lean [Results/StoreAfter.lean] ([la_dagger_root], [la_dagger_deep],
    [StoreWF.after]) and the after item of [Results/AllocPosStep.lean]. TeX:
    the paragraphs from "The cursor the
    contraction binds" through "Every position outside the overridden ones"
    of lem:preservation-la's proof, and lem:allocpos-step, item
    allocstep:after.

    D-LetLoc-After at [ρ = R.π], argument [L'^ρ] (the allocation entry
    there, complete, consumable and not pending), annotation [τ_p], fresh
    atom [L_f], [c = M(L'^ρ)], the actual traversal [S ⊢^ρ c : τ_p ⇝ c']:
    [M'' = M[L_f^ρ ↦ c']]; [S], [Θ], [Σ] and [U] do not move. The components
    become [C[L_f^ρ ↦ after τ_p@L'^ρ]], the descendant override [A''] of [A]
    (up to [AEnvEq]), and [N''], [N] with [L_f]'s family beneath [ρ], by
    membership, with no subtraction.

    - Resolutions ([after_mres_*]): a resolution on [L_f] is the projection
      of [c'] along a path of [τ_p], at [ρ.π_c]; every resolution on another
      atom is [M]'s.
    - [after_end_front]: [c'] is both [EndOf(L'^ρ)] and [Front(L'^ρ)], the
      witnesses explicit.
    - lem:allocpos-step, item after ([lem_allocpos_step_after]): the
      allocated positions do not move, the new key's cone being [L'^ρ]'s.
      The write log carries over ([after_wlog]).
    - Formation ([after_mwf]): [c'] is a cursor of [τ_p], the traversal's own
      sort ([VWF_sorts]); [⊢data] is not read.
    - The written-index bound (†) at [ρ], [c'(ε) > MaxIdx(ρ)]:
      [la_dagger_root] at [π = ε] by lem:front-witness, [la_dagger_deep] at
      [π = π₀.κ] by the TeX's contradiction through swf:node-order and
      swf:cursor-cut at the parent entry.
    - The fourteen clauses ([storewf_after]), one lemma each, at the concrete
      override [A0] ([a_desc] itself), then moved to [A''] by
      [StoreWF_proper].

    The new entry's effect, audited. It is an [after] form, so no field link
    arrives or leaves: field predecessors, field chains, [FieldLinks] and
    chain roots are [C]'s ([ctags], [Results/StoreTags.v]). It names [L'^ρ],
    which is outside [N] and [N''], so the second conjunct of swf:chains is
    not reached there. [Sources(C'') = Sources(C) ∪ {L'^ρ}], and the third
    conjunct holds since the entries at overridden positions stand on [L_f],
    and the positions off the family are not [ρ]. [ChainRoot C'' (L_f^ρ) =
    L_f^ρ], the witnessing sequence of length zero.

    At [ρ] the frontier is [c'] at both states: [Front_pending] at the new
    entry, [Front_traversal] at the input entry. Retained members'
    comparisons are the input's; each is exhibited and the inequality shown
    at every witness, with no frontier totality. Cursor-cut at [L_f^ρ] is the
    input's instance at [L'^ρ ∈ U], boundary [c'] both ways. Strictly beneath
    [ρ] no member of [N] stands (the sole-occupancy premise) and the two
    bound hypotheses answer, as in [Results/StoreTags.v]; the family frontier
    here includes the empty path, which is (†) at the root.

    Hypotheses of [storewf_after]: the location map's formation, the old
    store well-formedness, the rule's entry, non-pendency, consumability,
    type, occupancy and argument binding, the actual traversal, the
    descendant override, the six freshness conditions on [L_f], [N''] by
    membership, and the two bounds derived at the root ([la_root_bounds]). Neither
    [⊢data] nor the write log is used, and neither is a hypothesis. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax Names
  Decide Envs Results.Envs Resolve Results.Resolve StoreView Traversal Results.Traversal Results.VWFMeta Typing
  Chains Results.Chains CallOutput Alloc Results.Alloc StoreWF Results.StoreWF Results.AllocPosCone Results.MapFresh
  Results.ReadAddress Results.DeepExtent Results.FrontWitness Results.StoreTags.

(** ** Resolutions, frontier, allocated positions, the write log, formation *)

Section after.
  Context {DD : Decls} {Θ : Theta}.

  (** A resolution on the fresh atom: the projection of [c'] along a path of
      [τ_p], below [ρ]. *)
  Theorem after_mres_new M Lf ρ τp c' q c0 :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp →
    MRes DD Θ (<[MkLoc Lf ρ := c']> M) (MkLoc Lf q) c0 ↔
    ∃ πc, q = pos_extend ρ πc ∧ PathOf DD τp πc ∧ proj c' πc = Some c0.
  Proof.
    intros HM (τR & HR & Ht). pose proof (MRes_insert_new (DD := DD) (Θ := Θ) M (MkLoc Lf ρ) c' q c0
      (AtomFresh_names M Lf HM)) as E. simpl in E. rewrite E. split.
    - intros (Hr & π1 & τR' & τ0 & Hp & HΘ & Ht' & Hpo & Hc). rewrite HR in HΘ. injection HΘ as <-.
      rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hpo. exists π1. split_and!; [|done|done].
      destruct q as [qr qp]. unfold pos_extend. simpl in *. by subst.
    - intros (πc & -> & Hpo & Hc). split; [done|]. exists πc, τR, τp. by split_and!.
  Qed.

  Lemma after_mres_at M Lf ρ τp c' πc c0 :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp →
    MRes DD Θ (<[MkLoc Lf ρ := c']> M) (MkLoc Lf (pos_extend ρ πc)) c0 ↔
    PathOf DD τp πc ∧ proj c' πc = Some c0.
  Proof.
    intros HM HT. rewrite (after_mres_new M Lf ρ τp c' _ c0 HM HT). split.
    - intros (πc' & Heq & Hp & Hc). apply pos_extend_inj in Heq as ->. done.
    - intros [Hp Hc]. by exists πc.
  Qed.

  (** The new key resolves to [c']. *)
  Theorem after_mres_root M Lf ρ τp c' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp → MRes DD Θ (<[MkLoc Lf ρ := c']> M) (MkLoc Lf ρ) c'.
  Proof.
    intros HM HT. pose proof (proj2 (after_mres_at M Lf ρ τp c' [] c' HM HT) (conj (PathOf_nil _ _) eq_refl)) as H.
    by rewrite pos_extend_nil in H.
  Qed.

  (** Every resolution on another atom is [M]'s. *)
  Theorem after_mres_old M Lf ρ c' l c0 :
    loc_atom l ≠ Lf → MRes DD Θ (<[MkLoc Lf ρ := c']> M) l c0 ↔ MRes DD Θ M l c0.
  Proof. intros Hl. by apply (MRes_off (λ a, a = Lf) M); [apply MAgreeOff_insert|]. Qed.

  (** [c'] is the input entry's end cursor and, the entry standing outside
      [N] with that traversal, its frontier. *)
  Theorem after_end_front S M N L' ρ τp c c' :
    TyAt DD Θ ρ τp → MRes DD Θ M (MkLoc L' ρ) c → VWF DD S ρ c τp c' → MkLoc L' ρ ∉ N →
    EndOf DD Θ S M (MkLoc L' ρ) c' ∧ Front DD Θ S M N (MkLoc L' ρ) c'.
  Proof.
    intros HT Hc Hv HN. split; [by exists c, τp|]. by apply (Front_traversal _ _ _ _ c τp).
  Qed.

  (** lem:allocpos-step, item allocstep:after: the allocated positions do not
      move. A new resolution at [ρ.π_c] names a path of [τ_p], at which [c]
      projects too, and [L'] resolves it. *)
  Theorem lem_allocpos_step_after M S Lf L' ρ τp c c' ρ' :
    NAtom Lf ∉ menv_names M → TyAt DD Θ ρ τp → MRes DD Θ M (MkLoc L' ρ) c → VWF DD S ρ c τp c' →
    AllocPos DD Θ (<[MkLoc Lf ρ := c']> M) ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros HM HT Hc Hv. split; [|apply AllocPos_insert_mono, AtomFresh_names, HM].
    intros (Lx & c0 & Hm). destruct (decide (Lx = Lf)) as [->|HL].
    - apply (after_mres_new M Lf ρ τp c' ρ' c0 HM HT) in Hm as (πc & -> & Hp & _).
      destruct (proj2 (proj_defined_iff _ _ πc (proj1 (VWF_sorts _ _ _ _ _ Hv))) Hp) as [d Hd].
      exists L', d. by apply (MRes_extend_path M L' ρ c τp).
    - exists Lx, c0. by rewrite <-(after_mres_old M Lf ρ c' (MkLoc Lx ρ') c0 HL).
  Qed.

  (** Hence the write log carries over. *)
  Theorem after_wlog M S Lf ρ c' :
    NAtom Lf ∉ menv_names M → WLog (AllocPos DD Θ M) S → WLog (AllocPos DD Θ (<[MkLoc Lf ρ := c']> M)) S.
  Proof. intros HM. exact (WLog_insert M (MkLoc Lf ρ) c' S (AtomFresh_names M Lf HM)). Qed.

  (** Formation: [c'] is a cursor of [τ_p], the traversal's own sort. *)
  Theorem after_mwf M S Lf ρ τp c c' :
    MWF DD Θ M → TyAt DD Θ ρ τp → VWF DD S ρ c τp c' → NAtom Lf ∉ menv_names M →
    MWF DD Θ (<[MkLoc Lf ρ := c']> M).
  Proof.
    intros Hwf (τR & HR & Ht) Hv HM. destruct ρ as [R π].
    exact (MWF_extend M Lf R π c' τR τp Hwf (AtomFresh_names M Lf HM) HR Ht (proj2 (VWF_sorts _ _ _ _ _ Hv))).
  Qed.
End after.

(** ** The written-index bound at [ρ] (the TeX's (†)) *)

Section dagger.
  Context {DD : Decls} {Θ : Theta}.

  (** Where [π = ε]: lem:front-witness at the input, whose only prefix split
      of [ε] is [ε.ε], so the entry it names is [L'^R]. [Front] is relational,
      so identifying its frontier with [c'] reads [Front_functional]. *)
  Theorem la_dagger_root Σ C A N U M S L' ρ c' :
    MWF DD Θ M → StoreWF DD Θ Σ C A N U M S → WfDecl DD → WLog (AllocPos DD Θ M) S → AOfSort DD Θ A →
    ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) → pos_path ρ = [] → Front DD Θ S M N (MkLoc L' ρ) c' →
    (Z.of_nat (cur_idx c') > max_idx S ρ)%Z.
  Proof.
    intros Hmw (_ & _ & Ha & _ & Hw & Hcov & _ & _ & _ & _ & _ & _ & Hmf & _) Hwf Hwl Hs Ho Hπ Hf.
    destruct ρ as [R π]. simpl in Hπ. subst π.
    destruct (lem_front_witness S M A N U R [] _ Hwf Hwl (proj2 Hmw) Hs Hw Hcov Hmf (AllocWF_entry _ _ _ _ Ha) Ho)
      as (π0 & π1 & E & cf & k & Heq & HoE & Hfr & Hk & Hgt).
    symmetry in Heq. apply app_eq_nil in Heq as [-> ->].
    pose proof (Observe_functional _ _ _ _ _ HoE Ho) as [= ->].
    rewrite (Front_functional _ _ _ _ _ _ Hwf (proj2 Hmw) Hfr Hf) in Hk.
    rewrite root_at_nil in Hk. injection Hk as <-. exact Hgt.
  Qed.

  (** Where [π = π₀.κ], by contradiction: a written [b ≥ c'(ε)] at [ρ] is
      covered by a consumable member. On the empty path swf:member-front
      refuses it. Otherwise the member's traversal reads [b] inside factored
      field [κ] of a use at the parent position (lem:deep-extent,
      lem:read-address), whose tag cell is stamped above [b]
      (swf:node-order); swf:cursor-cut at the parent entry [E ∈ N] stamps it
      below, by [f_E(κ) = M(L_v^ρ)(ε) ≤ M(L'^ρ)(ε) < c'(ε) ≤ b]. *)
  Theorem la_dagger_deep Σ C A N U M S L' Lv ρ τp c c' π0 κ E :
    StoreWF DD Θ Σ C A N U M S → MWF DD Θ M →
    ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) → TyAt DD Θ ρ τp → MkLoc L' ρ ∉ N →
    MRes DD Θ M (MkLoc L' ρ) c → VWF DD S ρ c τp c' → pos_path ρ = π0 ++ [κ] →
    ObsAt DD Θ A (MkPos (pos_region ρ) π0) (OLoc E) → E ∈ N → MkLoc Lv ρ ∈ N →
    (∀ cE cx, MRes DD Θ M E cE → MRes DD Θ M (MkLoc Lv ρ) cx → proj cE [κ] = Some cx) →
    (Z.of_nat (cur_idx c') > max_idx S ρ)%Z.
  Proof.
    intros (_ & _ & Ha & Hnur & _ & Hcov & _ & _ & Hemax & Hno & Hcut & _ & Hmf & _) Hmw Ho HT HN Hc Hv Hπ HoE HEN HLv Hpr.
    destruct (Z.lt_ge_cases (max_idx S ρ) (Z.of_nat (cur_idx c'))) as [Hgt|Hle]; [lia|exfalso].
    pose proof (proj2 (vwf_curle _ _ _ _ _ Hv)) as Hlt.
    pose proof (VWF_WO _ _ _ _ _ Hv) as Hwo.
    destruct (max_idx_attained S ρ) as [Hm|(b & Hb & Hbm)]; [lia|].
    assert (Hbge : cur_idx c' ≤ b) by lia.
    destruct (Hcov ρ b (ex_intro _ L' (ex_intro _ c Hc)) Hb)
      as (lu & π2 & τu & cu & ce & k1 & k2 & HU & HTu & Hp2 & Hρ & Hcu & Hce & Hk1 & Hk2 & Hk).
    induction π2 as [|κ' α _] using rev_ind.
    - (* the empty path: swf:member-front at [ρ], against [Front(L'^ρ) = c'] *)
      unfold Below in Hρ. rewrite pos_extend_nil in Hρ.
      assert (Hρ' : MkPos (pos_region ρ) (pos_path ρ) = ρ) by (by destruct ρ).
      destruct (Hmf (pos_region ρ) (pos_path ρ) (MkLoc L' ρ) lu Ho ltac:(apply elem_of_union; by right)
        ltac:(by rewrite Hρ', Hρ) ltac:(by exists cu)) as [_ Hall].
      destruct (Hall ce c' τp [] ltac:(right; by split) (proj2 (after_end_front S M N L' ρ τp c c' HT Hc Hv HN))
        ltac:(by rewrite Hρ') (PathOf_nil _ _)) as (kb & kf & Hkb & Hkf & Hbf).
      rewrite Hk2 in Hkb. injection Hkb as <-. rewrite root_at_nil in Hkf. injection Hkf as <-. lia.
    - (* a non-empty path: the parent position *)
      destruct lu as [Lu [Ru πu]]. destruct ρ as [R π]. unfold Below, pos_extend in Hρ. simpl in *.
      injection Hρ as -> ->. rewrite app_assoc in Hπ. apply app_inj_tail in Hπ as [<- <-].
      (* the covering traversal, as a tree *)
      destruct Hce as (c0 & τ0 & Hc0 & HT0 & Hvu).
      rewrite (MRes_functional _ _ _ _ (proj2 Hmw) Hc0 Hcu) in Hvu. rewrite (TyAt_functional _ _ _ HT0 HTu) in Hvu.
      apply VWF_iff_tree in Hvu as (t & Hvt & Hct).
      (* [b] is read at [α.κ], in the factored field of a use at [α] *)
      destruct (lem_deep_extent S t (MkPos Ru πu) cu τu ce (α ++ [κ']) Hwo Hvt Hct Hp2)
        as (i & e & Hi & He & _ & _ & Hrd & Hrd0).
      rewrite Hk1 in Hi. injection Hi as <-. rewrite Hk2 in He. injection He as <-.
      assert (Hread : ReadAt t (MkAddr (pos_extend (MkPos Ru πu) (α ++ [κ'])) b) (α ++ [κ'])).
      { destruct (Hrd b ltac:(lia) ltac:(lia)) as [Hb0|Hr]; [|done]. rewrite Hb0. apply Hrd0; [by destruct α|lia]. }
      destruct κ' as [K j].
      destruct (lem_read_address t _ α K j [] Hread) as (aN & tN & HUN & HoN & HK & Hj1 & Hj2 & Hkid & Hxr & _).
      pose proof (read_address_not_root S t _ α K j [] aN tN Hvt HUN HoN HK Hj1 Hj2 Hkid) as Hnr.
      (* swf:node-order at the use: the tag cell is stamped above [b] *)
      destruct (Hno (MkLoc Lu (MkPos Ru πu)) cu τu ce t tN HU Hcu HTu Hvt Hct ltac:(by eapply occ_subtrees) _ Hxr Hnr)
        as (n0 & n & Hs0 & Hs & Hnn).
      pose proof (UseAt_pos S t aN α tN Hvt HUN HoN) as Hpos. rewrite Hct in Hpos.
      change (vi_pos (vt_inst tN) = MkPos Ru (πu ++ α)) in Hpos.
      (* the parent entry, pending, and its projection *)
      pose proof (Observe_loc _ _ _ _ HoE) as HE. destruct E as [Ea Ep]. simpl in HE. injection HE as ->.
      destruct (proj2 Ha Ru (πu ++ α) _ HoE) as (cE & τE & HcE & HTE & _ & Hpd).
      specialize (Hpd HEN). unfold EntryPending in Hpd.
      destruct (Hnur _ HLv) as (cx & Hcx & _).
      pose proof (Hpr cE cx HcE Hcx) as HEx. change (proj cE [MkKey K j] = Some cx) in HEx.
      pose proof (Hemax Ru (πu ++ α ++ [MkKey K j]) (MkLoc L' _) (MkLoc Lv _) cx c Ho HLv eq_refl Hcx Hc) as Hxc.
      (* [κ] is a path of the entry's type *)
      assert (Hκ : PathOf DD τE [MkKey K j]).
      { destruct HT as (τR & HR & Ht). destruct HTE as (τR' & HR' & Ht'). simpl in *. rewrite HR in HR'.
        injection HR' as <-. rewrite app_assoc in Ht. destruct (TypeAt_app_inv _ _ _ _ Ht) as (τ1 & H0 & H1).
        rewrite (TypeAt_functional _ _ _ _ H0 Ht') in H1. by eapply TypeAt_PathOf. }
      assert (HrEk : root_at cE [MkKey K j] = Some (cur_idx cx)) by (unfold root_at; by rewrite HEx).
      assert (E1 : Below (MkPos Ru (πu ++ α)) [] = vi_pos (vt_inst tN)).
      { rewrite Hpos. unfold Below, pos_extend. simpl. by rewrite app_nil_r. }
      assert (E2 : Below (MkPos Ru (πu ++ α)) ([] ++ [MkKey K j]) = pos_extend (MkPos Ru πu) (α ++ [MkKey K j])).
      { unfold Below, pos_extend. simpl. by rewrite app_assoc. }
      assert (Hw0 : vi_i (vt_inst tN) ∈ written_at S (vi_pos (vt_inst tN))).
      { rewrite written_at_spec, Stamp_iff_addrs. by exists n0. }
      assert (Hw2 : b ∈ written_at S (Below (MkPos Ru (πu ++ α)) ([] ++ [MkKey K j]))).
      { rewrite E2, written_at_spec, Stamp_iff_addrs. by exists n. }
      pose proof (max_idx_upper S _ _ Hw0) as Hup. rewrite Hpos in Hup.
      (* swf:cursor-cut at [E ∈ N], at [ε] and [κ]: the tag cell is stamped below [b] *)
      destruct (Hcut (MkLoc Ea (MkPos Ru (πu ++ α))) cE τE [] [MkKey K j] (cur_idx cE) (cur_idx cx)
        (vi_i (vt_inst tN)) b ltac:(apply elem_of_union; by left) ltac:(left; by split) HTE (PathOf_nil _ _) Hκ
        eq_refl HrEk ltac:(simpl; by rewrite E1) ltac:(lia) Hw2 ltac:(lia)) as (n1 & n2 & Hs1 & Hs2 & Hn12).
      assert (Hs1' : Stamp S (MkAddr (vi_pos (vt_inst tN)) (vi_i (vt_inst tN))) n1) by (rewrite <-E1; exact Hs1).
      assert (Hs2' : Stamp S (MkAddr (pos_extend (MkPos Ru πu) (α ++ [MkKey K j])) b) n2) by (rewrite <-E2; exact Hs2).
      rewrite (Stamp_unique _ _ _ _ Hwo Hs1' Hs0), (Stamp_unique _ _ _ _ Hwo Hs2' Hs) in Hn12. lia.
  Qed.
End dagger.

(** ** The fourteen clauses *)

Section clauses.
  Context {DD : Decls} {Θ : Theta}.
  Context (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store)
    (L' Lf : Atom) (ρ : Pos) (τR τp : Ty) (c c' : cursor) (A0 : AEnv) (N'' : LocSet).
  Context (HMwf : MWF DD Θ M) (HR : Θ !! pos_region ρ = Some τR) (Hτp : TypeAt DD τR (pos_path ρ) τp)
    (HAo : ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ))) (HL'N : MkLoc L' ρ ∉ N) (HL'U : MkLoc L' ρ ∈ U)
    (Hocc : ∀ πc Lx, PathsAt DD Θ ρ πc → πc ≠ [] → MkLoc Lx (pos_extend ρ πc) ∉ N)
    (Hc : MRes DD Θ M (MkLoc L' ρ) c) (Hv : VWF DD S ρ c τp c')
    (HA0 : a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf = Some A0)
    (HM : NAtom Lf ∉ menv_names M) (HΣ : NAtom Lf ∉ locset_names Σ) (HC : NAtom Lf ∉ cenv_names C)
    (HA : ¬ AEnvOcc A (NAtom Lf)) (HN : NAtom Lf ∉ locset_names N) (HU : NAtom Lf ∉ locset_names U)
    (HN'' : ∀ x, x ∈ N'' ↔ x ∈ N ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc Lf (MkPos (pos_region ρ) q))
    (Hff : ∀ πc, PathOf DD τp πc → ∃ k, root_at c' πc = Some k ∧ (Z.of_nat k > max_idx S (pos_extend ρ πc))%Z)
    (Hacb : ∀ πd Lu, PathOf DD τp πd → πd ≠ [] → MkLoc Lu (pos_extend ρ πd) ∈ U →
       ∃ κ, πd = [κ] ∧ ∀ ce τκ πe, EndOf DD Θ S M (MkLoc Lu (pos_extend ρ πd)) ce →
         TypeAt DD τp πd τκ → PathOf DD τκ πe →
         ∃ a b, root_at ce πe = Some a ∧ root_at c' (πd ++ πe) = Some b ∧ a ≤ b)
    (Hawf : AllocWF DD Θ S M A N) (Hemax : EntryMax DD Θ A M N) (Hmf : MemberFront DD Θ S A M N U)
    (Hcent : ChainsEntry DD Θ C A N) (Hwalk : ClaimsWalk DD Θ S M U).

  Local Notation M'' := (<[MkLoc Lf ρ := c']> M).
  Local Notation C'' := (<[MkLoc Lf ρ := LAfter (MkLTy τp (MkLoc L' ρ))]> C).

  (** *** Readings at the new state *)

  Lemma aft_ρ : MkPos (pos_region ρ) (pos_path ρ) = ρ.
  Proof. by destruct ρ. Qed.

  Lemma aft_tyat : TyAt DD Θ ρ τp.
  Proof. by exists τR. Qed.

  Lemma aft_agree : MAgreeOff (λ a, a = Lf) M M''.
  Proof. by apply MAgreeOff_insert. Qed.

  Lemma aft_old l : loc_atom l ≠ Lf → ∀ c0, MRes DD Θ M'' l c0 ↔ MRes DD Θ M l c0.
  Proof. exact (MRes_off _ _ _ aft_agree l). Qed.

  Lemma aft_mwf : MWF DD Θ M''.
  Proof. exact (after_mwf M S Lf ρ τp c c' HMwf aft_tyat Hv HM). Qed.

  Lemma aft_fun l c1 c2 : MRes DD Θ M'' l c1 → MRes DD Θ M'' l c2 → c1 = c2.
  Proof. exact (MRes_functional _ _ _ _ (proj2 aft_mwf)). Qed.

  Lemma aft_new_loc l c0 : loc_atom l = Lf →
    MRes DD Θ M'' l c0 ↔ ∃ πc, loc_pos l = pos_extend ρ πc ∧ PathOf DD τp πc ∧ proj c' πc = Some c0.
  Proof. destruct l as [La q]. simpl. intros ->. exact (after_mres_new M Lf ρ τp c' q c0 HM aft_tyat). Qed.

  Lemma aft_at πc c0 : MRes DD Θ M'' (MkLoc Lf (pos_extend ρ πc)) c0 ↔ PathOf DD τp πc ∧ proj c' πc = Some c0.
  Proof. exact (after_mres_at M Lf ρ τp c' πc c0 HM aft_tyat). Qed.

  Lemma aft_root : MRes DD Θ M'' (MkLoc Lf ρ) c'.
  Proof. exact (after_mres_root M Lf ρ τp c' HM aft_tyat). Qed.

  Lemma aft_cursor : IsCursor DD τp c'.
  Proof. exact (proj2 (VWF_sorts _ _ _ _ _ Hv)). Qed.

  (** The traversal moves the root strictly. *)
  Lemma aft_lt : cur_idx c < cur_idx c'.
  Proof. exact (proj2 (vwf_curle _ _ _ _ _ Hv)). Qed.

  Lemma aft_end : EndOf DD Θ S M (MkLoc L' ρ) c'.
  Proof. exact (proj1 (after_end_front S M N L' ρ τp c c' aft_tyat Hc Hv HL'N)). Qed.

  Lemma aft_front : Front DD Θ S M N (MkLoc L' ρ) c'.
  Proof. exact (proj2 (after_end_front S M N L' ρ τp c c' aft_tyat Hc Hv HL'N)). Qed.

  Lemma aft_proj πc : PathOf DD τp πc → ∃ c0, proj c' πc = Some c0 ∧ MRes DD Θ M'' (MkLoc Lf (pos_extend ρ πc)) c0.
  Proof.
    intros Hp. destruct (proj2 (proj_defined_iff _ _ πc aft_cursor) Hp) as [c0 Hc0].
    exists c0. split; [done|]. by apply aft_at.
  Qed.

  Lemma aft_L' : L' ≠ Lf.
  Proof. exact (aenv_fresh_observe DD Θ A Lf _ _ _ HA HAo). Qed.

  Lemma aft_tyat_below πc τ : TyAt DD Θ (pos_extend ρ πc) τ → TypeAt DD τp πc τ.
  Proof.
    intros (τR' & HR' & Ht). simpl in HR', Ht. rewrite HR in HR'. injection HR' as <-.
    destruct (TypeAt_app_inv _ _ _ _ Ht) as (τ0 & H0 & H1). by rewrite (TypeAt_functional _ _ _ _ H0 Hτp) in H1.
  Qed.

  Lemma aft_tyat_fam πc τ : TypeAt DD τp πc τ → TyAt DD Θ (pos_extend ρ πc) τ.
  Proof. intros Ht. exists τR. split; [done|]. simpl. by apply (TypeAt_app _ _ τp). Qed.

  (** Every resolution of the family stands above the store's mark at its
      position: the family frontier, the empty path included. *)
  Lemma aft_above πc c0 : PathOf DD τp πc → proj c' πc = Some c0 →
    (Z.of_nat (cur_idx c0) > max_idx S (pos_extend ρ πc))%Z.
  Proof.
    intros Hp Hc0. destruct (Hff _ Hp) as (k & Hk & Hgt).
    unfold root_at in Hk. rewrite Hc0 in Hk. simpl in Hk. by injection Hk as ->.
  Qed.

  Lemma aft_unwritten πc c0 : PathOf DD τp πc → proj c' πc = Some c0 →
    cur_idx c0 ∉ written_at S (pos_extend ρ πc).
  Proof. intros Hp Hc0 Hi. apply max_idx_upper in Hi. pose proof (aft_above πc c0 Hp Hc0). lia. Qed.

  Lemma aft_Σ l : l ∈ Σ → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma aft_N l : l ∈ N → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma aft_U l : l ∈ U → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma aft_ckey l le : C !! l = Some le → loc_atom l ≠ Lf.
  Proof. by apply cenv_fresh_key. Qed.
  Lemma aft_csrc l le l' : C !! l = Some le → le_source le = Some l' → loc_atom l' ≠ Lf.
  Proof. by apply cenv_fresh_source. Qed.
  Lemma aft_obs_old R' π' E : Observe DD Θ A R' π' (OLoc E) → loc_atom E ≠ Lf.
  Proof. by apply aenv_fresh_observe. Qed.

  (** *** The pending set [N''] *)

  Lemma aft_descat q : DescAt DD Θ ρ q ↔ ∃ πc, PathOf DD τp πc ∧ q = pos_path ρ ++ πc.
  Proof.
    split.
    - intros (τR' & HR' & τ & πc & Ht & Hp & ->). rewrite HR in HR'. injection HR' as <-.
      rewrite (TypeAt_functional _ _ _ _ Ht Hτp) in Hp. by exists πc.
    - intros (πc & Hp & ->). exists τR. split; [done|]. by exists τp, πc.
  Qed.

  (** On [L_f]: exactly the family beneath [ρ]. *)
  Lemma aft_N''_Lf x : loc_atom x = Lf → x ∈ N'' ↔ ∃ πc, PathOf DD τp πc ∧ loc_pos x = pos_extend ρ πc.
  Proof.
    intros Hx. rewrite HN''. split.
    - intros [Hn|(q & Hq & ->)]; [exfalso; by apply (aft_N x Hn)|]. apply aft_descat in Hq as (πc & Hp & ->).
      by exists πc.
    - intros (πc & Hp & Hpos). right. exists (pos_path ρ ++ πc). split; [apply aft_descat; by exists πc|].
      destruct x as [La q]. simpl in *. by subst.
  Qed.

  (** On any other atom, exactly [N]: no subtraction. *)
  Lemma aft_N''_iff x : loc_atom x ≠ Lf → x ∈ N'' ↔ x ∈ N.
  Proof.
    intros Hx. rewrite HN''. split; [|by left]. intros [?|(q & _ & ->)]; [done|]. by destruct Hx.
  Qed.

  (** Off the family's positions, [N]'s members. *)
  Lemma aft_N''_off x : ¬ (∃ πc, PathOf DD τp πc ∧ loc_pos x = pos_extend ρ πc) → x ∈ N'' ↔ x ∈ N.
  Proof.
    intros Hx. rewrite HN''. split; [|by left]. intros [?|(q & Hq & ->)]; [done|]. exfalso. apply Hx.
    apply aft_descat in Hq as (πc & Hp & ->). by exists πc.
  Qed.

  (** The added entry's argument stands outside [N''] as outside [N]. *)
  Lemma aft_L'_N'' : MkLoc L' ρ ∉ N''.
  Proof. rewrite aft_N''_iff; [done|exact aft_L']. Qed.

  (** Strictly beneath [ρ] only [L_f] stands in [N'']: the occupancy premise. *)
  Lemma aft_sole πc x : PathOf DD τp πc → πc ≠ [] → x ∈ N'' → loc_pos x = pos_extend ρ πc → loc_atom x = Lf.
  Proof.
    destruct x as [La q]. simpl. intros Hp Hne Hx ->. apply HN'' in Hx as [Hn|(q & _ & [= -> _])]; [|done].
    exfalso. exact (Hocc πc La (ex_intro _ τp (conj aft_tyat Hp)) Hne Hn).
  Qed.

  (** *** The allocation environment [A0] *)

  Lemma aft_A0 : ∃ f, A !! pos_region ρ = Some (Started f) ∧
    A0 = <[pos_region ρ := Started (fam_desc DD τR (pos_path ρ) Lf f)]> A.
  Proof.
    apply a_desc_Some in HA0 as (τR' & f & HR' & _ & Hf & ->). rewrite HR in HR'. injection HR' as <-. by exists f.
  Qed.

  (** An observation of [A0]: [L_f] at a family position, or [A]'s own
      elsewhere. *)
  Lemma aft_obs_cases R' π' E : Observe DD Θ A0 R' π' (OLoc E) →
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

  Lemma aft_unstarted R' : A0 !! R' = Some Unstarted → R' ≠ pos_region ρ ∧ A !! R' = Some Unstarted.
  Proof.
    destruct aft_A0 as (f & _ & ->). destruct (decide (R' = pos_region ρ)) as [->|Hne]; [by rewrite lookup_insert|].
    rewrite lookup_insert_ne by exact (not_eq_sym Hne). done.
  Qed.

  (** *** The input clauses at the input entry *)

  Lemma aft_front_fam πc cf : Front DD Θ S M'' N'' (MkLoc Lf (pos_extend ρ πc)) cf → proj c' πc = Some cf.
  Proof.
    intros (c0 & Hm & [[Hn _]|[_ ->]]).
    - exfalso. apply Hn. apply (aft_N''_Lf (MkLoc Lf (pos_extend ρ πc)) eq_refl). apply aft_at in Hm as [Hp _]. by exists πc.
    - by apply aft_at in Hm as [_ ?].
  Qed.

  (** swf:entry-max of the input at [L'^ρ]: every member of [N] at [ρ] is at
      or below [c(ε)]. *)
  Lemma aft_entrymax_root x cx : x ∈ N → loc_pos x = ρ → MRes DD Θ M x cx → cur_idx cx ≤ cur_idx c.
  Proof. intros Hx Hp Hm. apply (Hemax _ _ _ x cx c HAo Hx); [by rewrite Hp, aft_ρ|done|done]. Qed.

  (** swf:member-front of the input at [L'^ρ], whose frontier is [c'], read
      at the boundary given. *)
  Lemma aft_mf_root x cb τ π' : x ∈ N ∪ U → loc_pos x = ρ → MemBoundary DD Θ S M N U x cb → TyAt DD Θ ρ τ →
    PathOf DD τ π' → ∃ kb kf, root_at cb π' = Some kb ∧ root_at c' π' = Some kf ∧ kb ≤ kf.
  Proof.
    intros Hx Hp Hb HT Hπ. assert (Hd : MDef DD Θ M x) by (destruct Hb as [[_ ?]|[_ (c0 & _ & ? & _)]]; by eexists).
    destruct (Hmf _ _ _ x HAo Hx ltac:(by rewrite Hp, aft_ρ) Hd) as [_ Hall].
    apply (Hall cb c' τ π' Hb); [exact aft_front|by rewrite aft_ρ|done].
  Qed.

  Lemma aft_boundary_old lx cb : loc_atom lx ≠ Lf → MemBoundary DD Θ S M'' N'' U lx cb → MemBoundary DD Θ S M N U lx cb.
  Proof.
    intros Hx [[Hn Hm]|[Hu He]].
    - left. split; [by apply aft_N''_iff|by apply (aft_old lx Hx)].
    - right. split; [done|by apply (EndOf_off _ _ _ aft_agree S lx Hx)].
  Qed.

  (** Two resolved members of [N''] at one position, one on [L_f]: the
      position is [ρ], and the other member is [N]'s. *)
  Lemma aft_pair_root x y cx cy : loc_atom x = Lf → loc_atom y ≠ Lf → x ∈ N'' → y ∈ N'' → loc_pos x = loc_pos y →
    MRes DD Θ M'' x cx → MRes DD Θ M'' y cy → loc_pos x = ρ ∧ cx = c' ∧ y ∈ N ∧ MRes DD Θ M y cy.
  Proof.
    intros Hax Hay Hx Hy Hp Hmx Hmy. apply (aft_N''_Lf x Hax) in Hx as (πc & Hπ & Hq).
    destruct πc as [|κ π'].
    - rewrite pos_extend_nil in Hq. assert (Hxe : x = MkLoc Lf ρ) by (destruct x; simpl in *; by subst). subst x.
      split_and!; [done|exact (aft_fun _ _ _ Hmx aft_root)|by apply aft_N''_iff|by apply (aft_old y Hay)].
    - exfalso. apply Hay. apply (aft_sole (κ :: π') y Hπ); [done|done|by rewrite <-Hp].
  Qed.

  (** *** The constraint environment [C''] *)

  Lemma aft_C_none : C !! MkLoc Lf ρ = None.
  Proof. by apply (cenv_fresh_lookup C Lf). Qed.

  Lemma aft_le l K' j t : LAfter (MkLTy τp (MkLoc L' ρ)) ≠ LAdvField l K' j t.
  Proof. discriminate. Qed.

  Lemma aft_fieldpred_atoms a b : FieldPred C a b → loc_atom a ≠ Lf ∧ loc_atom b ≠ Lf.
  Proof. intros [_ (K' & j & t & Hb)]. split; [by apply (aft_csrc b _ a Hb)|by apply (aft_ckey b _ Hb)]. Qed.

  (** No field chain with distinct ends reaches [L_f]. *)
  Lemma aft_join_atoms ρ' x y : FieldJoined C'' ρ' x y → x ≠ y → loc_atom x ≠ Lf ∧ loc_atom y ≠ Lf.
  Proof.
    rewrite (FieldJoined_ctags C _ _ aft_C_none aft_le). intros (ls & l0 & lk & Hc' & H0 & Hk & Hxy) Hne.
    destruct (FieldPosChain_end_links C ρ' ls l0 lk Hc' H0 Hk) as [(b & Hb) (a & Ha)];
      [intros <-; by destruct Hxy as [[-> ->]|[-> ->]]|].
    apply aft_fieldpred_atoms in Hb as [Hb _]. apply aft_fieldpred_atoms in Ha as [_ Ha].
    by destruct Hxy as [[-> ->]|[-> ->]].
  Qed.

  (** *** The clauses *)

  (** swf:complete, at [Σ] (no member on [L_f]). *)
  Lemma after_complete : Complete DD Θ S M Σ → Complete DD Θ S M'' Σ.
  Proof.
    intros H l Hl. destruct (H l Hl) as (c0 & Hm & Hrest). exists c0. split; [|done].
    by rewrite (aft_old l (aft_Σ l Hl)).
  Qed.

  (** swf:constraints: the new entry asks a traversal from [M''(L'^ρ)] at
      [τ_p] ending at [M''(L_f^ρ)], the contraction's own premise read back. *)
  Lemma after_creal : CReal DD Θ S C M → CReal DD Θ S C'' M''.
  Proof.
    intros H l le Hl. apply lookup_insert_Some in Hl as [[<- <-]|[_ Hl]].
    - apply Realizes_After_iff. split; [done|]. exists c', c.
      split_and!; [exact aft_root|by apply (aft_old (MkLoc L' ρ) aft_L')|exact Hv].
    - rewrite (Realizes_off (λ a, a = Lf) M M'' aft_agree S l le (aft_ckey l le Hl) (λ l' Hs, aft_csrc l le l' Hl Hs)).
      by apply H.
  Qed.

  (** def:allocwf: awf:unstarted reads no family position ([R] is started at
      both states); awf:entry at the family reaches awf:above-mark only. *)
  Lemma after_allocwf : AllocWF DD Θ S M'' A0 N''.
  Proof.
    split.
    - intros R' HR' (Lx & π & c0 & Hp & Hm). destruct (aft_unstarted R' HR') as [Hne HA'].
      destruct (decide (Lx = Lf)) as [->|HL].
      + apply (aft_new_loc (MkLoc Lf _) c0 eq_refl) in Hm as (πc & Hq & _). apply Hne.
        by apply (f_equal pos_region) in Hq.
      + apply (proj1 Hawf R' HA'). exists Lx, π, c0. split; [done|]. by rewrite <-(aft_old (MkLoc Lx (MkPos R' π)) HL).
    - intros R' π' E Ho. destruct (aft_obs_cases R' π' E Ho) as [(πc & Hp & Hq & ->)|(Hnf & Ho')].
      + destruct (aft_proj πc Hp) as (c0 & Hc0 & Hm). destruct (PathOf_TypeAt _ _ Hp) as [τ' Ht].
        exists c0, τ'. rewrite Hq. split_and!; [done|by apply aft_tyat_fam| |].
        * intros Hn. exfalso. apply Hn. apply (aft_N''_Lf (MkLoc Lf (pos_extend ρ πc)) eq_refl). by exists πc.
        * intros _. unfold EntryPending. by apply (aft_above πc c0).
      + destruct (proj2 Hawf R' π' E Ho') as (c0 & τ' & Hm & Ht & Hw & Hpd). pose proof (aft_obs_old R' π' E Ho') as HE.
        assert (HNE : E ∈ N'' ↔ E ∈ N) by (by apply aft_N''_iff).
        exists c0, τ'. rewrite (aft_old E HE). split_and!; [done|done| |].
        * intros Hn. apply Hw. by rewrite <-HNE.
        * intros Hn. apply Hpd. by rewrite <-HNE.
  Qed.

  (** swf:nursery: each family member resolves to a cell above the store's
      mark, so unwritten. *)
  Lemma after_nursery : Nursery DD Θ S M N → Nursery DD Θ S M'' N''.
  Proof.
    intros Hnur x Hx. destruct (decide (loc_atom x = Lf)) as [HL|HL].
    - apply (aft_N''_Lf x HL) in Hx as (πc & Hp & Hq). destruct x as [La q]. simpl in HL, Hq. subst La q.
      destruct (aft_proj πc Hp) as (c0 & Hc0 & Hm). exists c0. split; [done|]. by apply (aft_unwritten πc c0).
    - apply (aft_N''_iff x HL) in Hx. destruct (Hnur x Hx) as (c0 & Hm & Hw). exists c0. by rewrite (aft_old x HL).
  Qed.

  (** swf:claims-walk, at [U]. *)
  Lemma after_walk : ClaimsWalk DD Θ S M'' U.
  Proof.
    intros l Hl. destruct (Hwalk l Hl) as (c0 & Hm & Hrest). exists c0. split; [|done].
    by rewrite (aft_old l (aft_U l Hl)).
  Qed.

  (** swf:claims-cover: the allocated positions have not moved. *)
  Lemma after_cover : ClaimsCover DD Θ S M U → ClaimsCover DD Θ S M'' U.
  Proof.
    intros H ρ' i Ha Hi. apply (lem_allocpos_step_after M S Lf L' ρ τp c c' ρ' HM aft_tyat Hc Hv) in Ha.
    destruct (H ρ' i Ha Hi) as (lu & π' & τ' & c0 & ce & k1 & k2 & Hu & Ht & Hpth & Hρ & Hm & He & H1 & H2 & Hk).
    pose proof (aft_U lu Hu) as HL. exists lu, π', τ', c0, ce, k1, k2.
    rewrite (aft_old lu HL), (EndOf_off _ _ _ aft_agree S lu HL). split_and!; try done; lia.
  Qed.

  (** swf:claims-disjoint: the same read sets. *)
  Lemma after_disjoint : ClaimsDisjoint DD Θ S M U → ClaimsDisjoint DD Θ S M'' U.
  Proof.
    intros H l1 l2 X1 X2 H1 H2 Hne Hr1 Hr2.
    rewrite (MemberReads_off _ _ _ aft_agree S l1 (aft_U l1 H1)) in Hr1.
    rewrite (MemberReads_off _ _ _ aft_agree S l2 (aft_U l2 H2)) in Hr2.
    by apply (H l1 l2).
  Qed.

  (** swf:chains, first conjunct: a pair with [L_f^ρ] fails on both sides
      (index [c'(ε)] strictly above every retained member; no field link
      reaches [L_f]); strictly beneath [ρ] one member per position. *)
  Lemma after_roots : ChainsRoots DD Θ C M N → ChainsRoots DD Θ C'' M'' N''.
  Proof.
    pose proof aft_lt as Hlt. intros H x y cx cy Hx Hy Hp Hmx Hmy.
    destruct (decide (loc_atom x = Lf)) as [Hax|Hax]; destruct (decide (loc_atom y = Lf)) as [Hay|Hay].
    - assert (x = y) by (destruct x, y; simpl in *; by subst). subst y. rewrite (aft_fun _ _ _ Hmx Hmy).
      split; [intros _; by apply FieldJoined_refl|done].
    - destruct (aft_pair_root x y cx cy Hax Hay Hx Hy Hp Hmx Hmy) as (Hq & -> & HyN & Hmy').
      pose proof (aft_entrymax_root y cy HyN ltac:(by rewrite <-Hp) Hmy'). split.
      + intros He. lia.
      + intros Hj. exfalso. destruct (aft_join_atoms _ x y Hj) as [Hx' _]; [|done]. intros ->. by apply Hay.
    - destruct (aft_pair_root y x cy cx Hay Hax Hy Hx (eq_sym Hp) Hmy Hmx) as (Hq & -> & HxN & Hmx').
      pose proof (aft_entrymax_root x cx HxN ltac:(by rewrite Hp) Hmx'). split.
      + intros He. lia.
      + intros Hj. exfalso. destruct (aft_join_atoms _ x y Hj) as [_ Hy']; [|done]. intros ->. by apply Hax.
    - rewrite (aft_old x Hax) in Hmx. rewrite (aft_old y Hay) in Hmy.
      rewrite (FieldJoined_ctags C _ _ aft_C_none aft_le).
      apply (H x y cx cy); [by apply (aft_N''_iff x Hax)|by apply (aft_N''_iff y Hay)|done|done|done].
  Qed.

  (** swf:chains, second conjunct: the new entry names [L'^ρ], which is
      outside [N'']; at every member the count is [C]'s. *)
  Lemma after_uses : ChainsUses C N → ChainsUses C'' N''.
  Proof.
    intros H x l1 l2 le1 le2 Hx H1 H2 Hs1 Hs2.
    destruct (decide (l1 = MkLoc Lf ρ)) as [->|Hn1]; destruct (decide (l2 = MkLoc Lf ρ)) as [->|Hn2]; [done| | |].
    - exfalso. rewrite lookup_insert in H1. injection H1 as <-. simpl in Hs1. injection Hs1 as <-. by apply aft_L'_N''.
    - exfalso. rewrite lookup_insert in H2. injection H2 as <-. simpl in Hs2. injection Hs2 as <-. by apply aft_L'_N''.
    - rewrite lookup_insert_ne in H1 by exact (not_eq_sym Hn1). rewrite lookup_insert_ne in H2 by exact (not_eq_sym Hn2).
      apply (H x l1 l2 le1 le2); try done. apply (aft_N''_iff x); [exact (aft_csrc l1 le1 x H1 Hs1)|done].
  Qed.

  (** swf:chains, third conjunct: no source is on [L_f]; the new source
      [L'^ρ] stands at a family position. *)
  Lemma after_entry : ChainsEntry DD Θ C'' A0 N''.
  Proof.
    intros R' π' E Ho HE (l1 & le & Hl1 & Hs). destruct (aft_obs_cases R' π' E Ho) as [(πc & Hp & Hq & ->)|(Hnf & Ho')].
    - destruct (decide (l1 = MkLoc Lf ρ)) as [->|Hn].
      + rewrite lookup_insert in Hl1. injection Hl1 as <-. simpl in Hs. apply aft_L'. injection Hs.
        by intros.
      + rewrite lookup_insert_ne in Hl1 by exact (not_eq_sym Hn). exact (aft_csrc l1 le _ Hl1 Hs eq_refl).
    - pose proof (f_equal loc_pos (Observe_loc _ _ _ _ Ho')) as HEp. simpl in HEp.
      assert (HEN : E ∈ N) by (apply (aft_N''_off E); [by rewrite HEp|done]).
      destruct (decide (l1 = MkLoc Lf ρ)) as [->|Hn].
      + rewrite lookup_insert in Hl1. injection Hl1 as <-. simpl in Hs. injection Hs as <-. simpl in HEp.
        apply Hnf. exists []. split; [constructor|]. by rewrite pos_extend_nil.
      + rewrite lookup_insert_ne in Hl1 by exact (not_eq_sym Hn). apply (Hcent R' π' E Ho' HEN). by exists l1, le.
  Qed.

  Lemma after_chains : Chains DD Θ C A M N → Chains DD Θ C'' A0 M'' N''.
  Proof. intros (H1 & H2 & H3). split_and!; [by apply after_roots|by apply after_uses|apply after_entry]. Qed.

  (** swf:entry-max: at [ρ] the old members are at or below [c(ε) < c'(ε)];
      strictly beneath, the member is the entry. *)
  Lemma after_entrymax : EntryMax DD Θ A0 M'' N''.
  Proof.
    pose proof aft_lt as Hlt.
    intros R' π' E x cx cE Ho Hx Hp Hmx HmE. destruct (aft_obs_cases R' π' E Ho) as [(πc & Hπ & Hq & ->)|(Hnf & Ho')].
    - apply aft_at in HmE as [_ HcE]. rewrite Hq in Hp.
      destruct (decide (loc_atom x = Lf)) as [Hax|Hax].
      + assert (x = MkLoc Lf (pos_extend ρ πc)) as -> by (destruct x; simpl in *; by subst).
        apply aft_at in Hmx as [_ Hcx]. rewrite Hcx in HcE. injection HcE as ->. lia.
      + destruct πc as [|κ π'']; [|exfalso; apply Hax; by apply (aft_sole (κ :: π'') x Hπ)].
        simpl in HcE. injection HcE as <-. rewrite pos_extend_nil in Hp. rewrite (aft_old x Hax) in Hmx.
        pose proof (aft_entrymax_root x cx (proj1 (aft_N''_iff x Hax) Hx) Hp Hmx). lia.
    - pose proof (aft_obs_old R' π' E Ho') as HEa.
      assert (HxN : x ∈ N) by (apply (aft_N''_off x); [by rewrite Hp|done]).
      pose proof (aft_N x HxN) as Hax.
      rewrite (aft_old x Hax) in Hmx. rewrite (aft_old E HEa) in HmE. exact (Hemax R' π' E x cx cE Ho' HxN Hp Hmx HmE).
  Qed.

  (** swf:node-order, at [U]. *)
  Lemma after_nodeorder : NodeOrder DD Θ S M U → NodeOrder DD Θ S M'' U.
  Proof.
    intros H lu c0 τ' c1 t t' Hu Hm. rewrite (aft_old lu (aft_U lu Hu)) in Hm. exact (H lu c0 τ' c1 t t' Hu Hm).
  Qed.

  (** swf:cursor-cut: at [L_f^ρ] the instance is the input's at [L'^ρ ∈ U],
      boundary [EndOf(L'^ρ) = c']: one cursor, one position, one store.
      Strictly beneath, the upper side is empty (the family frontier). *)
  Lemma after_cut : CursorCut DD Θ S M N U → CursorCut DD Θ S M'' N'' U.
  Proof.
    intros H lx cb τ π1 π3 k1 k2 i1 i2 Hx Hb Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2.
    destruct (decide (loc_atom lx = Lf)) as [HL|HL].
    - destruct Hb as [[Hn Hm]|[Hu _]]; [|exfalso; by apply (aft_U lx Hu)].
      apply (aft_N''_Lf lx HL) in Hn as (πc & Hπ & Hq).
      assert (lx = MkLoc Lf (pos_extend ρ πc)) as -> by (destruct lx; simpl in *; by subst).
      apply aft_at in Hm as [_ Hcb]. simpl in Ht, Hi1, Hi2 |- *.
      destruct πc as [|κ π'].
      + simpl in Hcb. injection Hcb as <-. rewrite pos_extend_nil in Ht, Hi1, Hi2 |- *.
        apply (H (MkLoc L' ρ) c' τ π1 π3 k1 k2 i1 i2);
          [apply elem_of_union; by right|right; split; [done|exact aft_end]|done..].
      + exfalso.
        pose proof (aft_tyat_below _ _ Ht) as Hτ. pose proof (PathOf_app _ _ _ _ Hτ Hp3) as Hp.
        destruct (Hff ((κ :: π') ++ π1 ++ π3) Hp) as (k & Hk & Hgt).
        rewrite root_at_app, Hcb in Hk. simpl in Hk. rewrite Hk2 in Hk. injection Hk as <-.
        unfold Below in Hi2. rewrite pos_extend_app in Hi2. apply max_idx_upper in Hi2. lia.
    - assert (Hx' : lx ∈ N ∪ U).
      { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply (aft_N''_iff lx HL)|by right]. }
      exact (H lx cb τ π1 π3 k1 k2 i1 i2 Hx' (aft_boundary_old lx cb HL Hb) Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2).
  Qed.

  (** swf:straddler: at the family the only spanning member is [L_f]'s, the
      entry, its own chain root (the new entry is an [after] form and no field
      link is on [L_f]). *)
  Lemma after_straddler : Straddler DD Θ C A N → Straddler DD Θ C'' A0 N''.
  Proof.
    intros H R' π' E x Ho Hx Hp Hs. rewrite (ChainRoot_ctags C _ _ aft_C_none aft_le).
    destruct (aft_obs_cases R' π' E Ho) as [(πc & Hπ & Hq & ->)|(Hnf & Ho')].
    - assert (Hax : loc_atom x = Lf).
      { destruct πc as [|κ π'']; [|by apply (aft_sole (κ :: π'') x Hπ); [done|done|by rewrite Hp]].
        rewrite pos_extend_nil in Hq. destruct Hs as (π3 & τ & Hne & HT & Hp3 & Hm). rewrite Hq in HT, Hm.
        rewrite (TyAt_functional _ _ _ HT aft_tyat) in Hp3.
        exact (aft_sole π3 _ Hp3 Hne Hm eq_refl). }
      assert (x = MkLoc Lf (pos_extend ρ πc)) as ->.
      { destruct x as [La q]. simpl in Hax, Hp. subst La q. by rewrite Hq. }
      apply CR_base. intros (l' & K' & j & t & Hl). by apply (aft_ckey _ _ Hl).
    - assert (HxN : x ∈ N) by (apply (aft_N''_off x); [by rewrite Hp|done]).
      pose proof (aft_N x HxN) as Hax.
      apply (H R' π' E x Ho' HxN Hp). destruct Hs as (π3 & τ & Hne & HT & Hp3 & Hm). exists π3, τ.
      split_and!; [done|done|done|]. exact (proj1 (aft_N''_iff (MkLoc (loc_atom x) (Below (MkPos R' π') π3)) Hax) Hm).
  Qed.

  (** swf:member-front, universal. At the family the frontier is the new
      entry's own binding (it is pending). At [ρ] the frontier is [c'] at both
      states, so an old member's comparison is the input's. Strictly beneath,
      the members are the entry (an identity) and consumable ones, compared by
      the advance claim bound. Elsewhere boundaries and frontiers are [M]'s. *)
  Lemma after_memberfront : MemberFront DD Θ S A0 M'' N'' U.
  Proof.
    intros R' π' E lx Ho Hx Hp Hd.
    destruct (aft_obs_cases R' π' E Ho) as [(πc & Hπ & Hq & ->)|(Hnf & Ho')].
    - rewrite Hq in Hp |- *. destruct (aft_proj πc Hπ) as (cE & HcE & HmE).
      assert (HEN : MkLoc Lf (pos_extend ρ πc) ∈ N'') by (apply (aft_N''_Lf (MkLoc Lf (pos_extend ρ πc)) eq_refl); by exists πc).
      assert (Hf : ∀ cf, Front DD Θ S M'' N'' (MkLoc Lf (pos_extend ρ πc)) cf → cf = cE).
      { intros cf Hf. apply aft_front_fam in Hf. rewrite HcE in Hf. by injection Hf as ->. }
      destruct (decide (loc_atom lx = Lf)) as [HL|HL].
      + assert (lx = MkLoc Lf (pos_extend ρ πc)) as -> by (destruct lx; simpl in *; by subst).
        assert (Hb : ∀ cb, MemBoundary DD Θ S M'' N'' U (MkLoc Lf (pos_extend ρ πc)) cb → cb = cE).
        { intros cb [[_ Hm]|[Hu _]]; [exact (aft_fun _ _ _ Hm HmE)|exfalso; by apply (aft_U _ Hu)]. }
        split.
        * exists cE, cE. split; [left; by split|by apply Front_pending].
        * intros cb cf τ π'' Hb' Hf' HT Hp''. rewrite (Hb cb Hb'), (Hf cf Hf'). apply aft_tyat_below in HT.
          destruct (IsCursor_proj _ _ _ _ aft_cursor HT) as (d & Hd' & Hcur).
          rewrite HcE in Hd'. injection Hd' as <-.
          destruct (root_at_defined _ _ _ Hcur Hp'') as [k Hk]. exists k, k. split_and!; [done|done|lia].
      + destruct πc as [|κ π''].
        * simpl in HcE. injection HcE as <-.
          assert (Hx' : lx ∈ N ∪ U).
          { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply (aft_N''_iff lx HL)|by right]. }
          assert (Hp0 : loc_pos lx = ρ) by (by rewrite Hp, pos_extend_nil).
          assert (HNx : lx ∈ N'' ↔ lx ∈ N) by (by apply aft_N''_iff).
          assert (EB : ∀ cb, MemBoundary DD Θ S M'' N'' U lx cb ↔ MemBoundary DD Θ S M N U lx cb).
          { intros cb. exact (MemBoundary_off _ _ _ aft_agree S N N'' U U lx cb HL HNx (iff_refl _)). }
          rewrite (MDef_off _ _ _ aft_agree lx HL) in Hd.
          destruct (Hmf _ _ _ lx HAo Hx' ltac:(by rewrite Hp0, aft_ρ) Hd) as [(cb & cf0 & Hb & _) _].
          split.
          -- exists cb, c'. split; [by apply EB|by apply Front_pending].
          -- intros cb' cf τ π3 Hb' Hf' HT Hp3. rewrite (Hf cf Hf'). apply EB in Hb'.
             rewrite pos_extend_nil in HT. exact (aft_mf_root lx cb' τ π3 Hx' Hp0 Hb' HT Hp3).
        * assert (HxN : lx ∉ N'') by (intros Hn; apply HL; by apply (aft_sole (κ :: π'') lx Hπ)).
          assert (HxU : lx ∈ U) by (apply elem_of_union in Hx as [Hx|Hx]; [done|done]).
          assert (EB : ∀ cb, MemBoundary DD Θ S M'' N'' U lx cb ↔ EndOf DD Θ S M lx cb).
          { intros cb. rewrite <-(EndOf_off _ _ _ aft_agree S lx HL cb). split; [by intros [[? _]|[_ ?]]|].
            intros ?. right. by split. }
          assert (Hlx : lx = MkLoc (loc_atom lx) (pos_extend ρ (κ :: π''))) by (destruct lx; simpl in *; by subst).
          destruct (Hacb (κ :: π'') (loc_atom lx) Hπ ltac:(discriminate) ltac:(by rewrite <-Hlx)) as (κ' & _ & Hab).
          split.
          -- destruct (EndOf_defined _ _ _ _ Hwalk HxU) as [ce Hce]. exists ce, cE.
             split; [by apply EB|by apply Front_pending].
          -- intros cb cf τ π3 Hb Hf' HT Hp3. rewrite (Hf cf Hf'). apply EB in Hb. apply aft_tyat_below in HT.
             rewrite Hlx in Hb. destruct (Hab cb τ π3 Hb HT Hp3) as (a & b & Ha & Hb' & Hab'). exists a, b.
             split_and!; [done| |done]. rewrite root_at_app, HcE in Hb'. exact Hb'.
    - pose proof (aft_obs_old R' π' E Ho') as HEa.
      pose proof (f_equal loc_pos (Observe_loc _ _ _ _ Ho')) as HEp. simpl in HEp.
      assert (HNE : E ∈ N'' ↔ E ∈ N) by (apply aft_N''_off; by rewrite HEp).
      assert (Hax : loc_atom lx ≠ Lf).
      { intros Hax. apply elem_of_union in Hx as [Hx|Hx]; [|by apply (aft_U lx Hx)].
        apply (aft_N''_Lf lx Hax) in Hx as (πc & Hπ & Hq). apply Hnf. exists πc. split; [done|]. by rewrite <-Hp. }
      assert (HNx : lx ∈ N'' ↔ lx ∈ N) by (apply aft_N''_off; by rewrite Hp).
      assert (Hx' : lx ∈ N ∪ U).
      { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply HNx|by right]. }
      assert (EB : ∀ cb, MemBoundary DD Θ S M'' N'' U lx cb ↔ MemBoundary DD Θ S M N U lx cb).
      { intros cb. exact (MemBoundary_off _ _ _ aft_agree S N N'' U U lx cb Hax HNx (iff_refl _)). }
      assert (EF : ∀ cf, Front DD Θ S M'' N'' E cf ↔ Front DD Θ S M N E cf).
      { intros cf. exact (Front_off _ _ _ aft_agree S N N'' E cf HEa HNE). }
      rewrite (MDef_off _ _ _ aft_agree lx Hax) in Hd.
      destruct (Hmf R' π' E lx Ho' Hx' Hp Hd) as [(cb & cf & Hb & Hf) H2]. split.
      + exists cb, cf. by rewrite EB, EF.
      + intros cb' cf' τ' π'' Hb' Hf'. rewrite EB in Hb'. rewrite EF in Hf'. exact (H2 cb' cf' τ' π'' Hb' Hf').
  Qed.

  (** swf:nursery-cross: a pair with [L_f^ρ] is settled by the pointwise bound
      [M(L_x) ≤ c'] (member-front at the input); strictly beneath, one member
      per position. *)
  Lemma after_cross : NurseryCross DD Θ M N → NurseryCross DD Θ M'' N''.
  Proof.
    intros H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hmx Hmy Ht Hp1 Hp3 H1 H2 H3 H4 Hlt.
    destruct (decide (loc_atom x = Lf)) as [Hax|Hax]; destruct (decide (loc_atom y = Lf)) as [Hay|Hay].
    - exfalso. assert (x = y) by (destruct x, y; simpl in *; by subst). subst y.
      rewrite (aft_fun _ _ _ Hmx Hmy) in H1. rewrite H1 in H2. injection H2 as <-. lia.
    - exfalso. destruct (aft_pair_root x y cx cy Hax Hay Hx Hy Hp Hmx Hmy) as (Hq & -> & HyN & Hmy').
      rewrite Hq in Ht.
      destruct (aft_mf_root y cy τ π1 ltac:(apply elem_of_union; by left) ltac:(by rewrite <-Hp) ltac:(left; by split)
        Ht Hp1) as (kb & kf & Hkb & Hkf & Hle).
      rewrite Hkb in H2. rewrite Hkf in H1. injection H1 as ->. injection H2 as ->. lia.
    - destruct (aft_pair_root y x cy cx Hay Hax Hy Hx (eq_sym Hp) Hmy Hmx) as (Hq & -> & HxN & Hmx').
      rewrite Hp, Hq in Ht.
      destruct (aft_mf_root x cx τ (π1 ++ π3) ltac:(apply elem_of_union; by left) ltac:(by rewrite Hp)
        ltac:(left; by split) Ht Hp3) as (kb & kf & Hkb & Hkf & Hle).
      rewrite Hkb in H3. rewrite Hkf in H4. injection H3 as ->. injection H4 as ->. lia.
    - rewrite (aft_old x Hax) in Hmx. rewrite (aft_old y Hay) in Hmy.
      apply (H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2); try done; [by apply (aft_N''_iff x Hax)|by apply (aft_N''_iff y Hay)].
  Qed.
End clauses.

(** ** lem:preservation-la, the store paragraphs *)

(** def:storewf at the post-state of D-LetLoc-After. *)
Theorem storewf_after {DD : Decls} {Θ : Theta} Σ C A A'' N U M S L' Lf ρ τp c c' N'' :
  MWF DD Θ M → StoreWF DD Θ Σ C A N U M S →
  ObsAt DD Θ A ρ (OLoc (MkLoc L' ρ)) → MkLoc L' ρ ∉ N → MkLoc L' ρ ∈ U → TyAt DD Θ ρ τp →
  (∀ πc Lx, PathsAt DD Θ ρ πc → πc ≠ [] → MkLoc Lx (pos_extend ρ πc) ∉ N) →
  MRes DD Θ M (MkLoc L' ρ) c → VWF DD S ρ c τp c' →
  opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf) (Some A'') →
  NAtom Lf ∉ menv_names M → NAtom Lf ∉ locset_names Σ → NAtom Lf ∉ cenv_names C →
  ¬ AEnvOcc A (NAtom Lf) → NAtom Lf ∉ locset_names N → NAtom Lf ∉ locset_names U →
  (∀ x, x ∈ N'' ↔ x ∈ N ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc Lf (MkPos (pos_region ρ) q)) →
  (∀ πc, PathOf DD τp πc → ∃ k, root_at c' πc = Some k ∧ (Z.of_nat k > max_idx S (pos_extend ρ πc))%Z) →
  (∀ πd Lu, PathOf DD τp πd → πd ≠ [] → MkLoc Lu (pos_extend ρ πd) ∈ U →
     ∃ κ, πd = [κ] ∧ ∀ ce τκ πe, EndOf DD Θ S M (MkLoc Lu (pos_extend ρ πd)) ce →
       TypeAt DD τp πd τκ → PathOf DD τκ πe →
       ∃ a b, root_at ce πe = Some a ∧ root_at c' (πd ++ πe) = Some b ∧ a ≤ b) →
  StoreWF DD Θ Σ (<[MkLoc Lf ρ := LAfter (MkLTy τp (MkLoc L' ρ))]> C) A'' N'' U (<[MkLoc Lf ρ := c']> M) S.
Proof.
  intros Hwf (H1 & H2 & H3 & H4 & H5 & H6 & H7 & (H8a & H8b & H8c) & H9 & H10 & H11 & H12 & H13 & H14)
    HAo HL'N HL'U (τR & HR & Hτp) Hocc Hc Hv HA'' HM HΣ HC HA HN HU HN'' Hff Hacb.
  destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) Lf) as [A0|] eqn:HA0; [|done]. simpl in HA''.
  apply (StoreWF_proper _ _ A0); [done|].
  (* where [N] is not fixed by the goal, [eassumption] must meet [HN] before [HU] *)
  move HN after HU.
  unfold StoreWF. split_and!.
  - eapply after_complete; eassumption.
  - eapply after_creal; eassumption.
  - eapply after_allocwf; eassumption.
  - eapply after_nursery; eassumption.
  - eapply after_walk; eassumption.
  - eapply after_cover; eassumption.
  - eapply after_disjoint; eassumption.
  - eapply after_chains; try eassumption. split_and!; eassumption.
  - eapply after_entrymax; eassumption.
  - eapply after_nodeorder; eassumption.
  - eapply after_cut; eassumption.
  - eapply after_straddler; eassumption.
  - eapply after_memberfront; eassumption.
  - eapply after_cross; eassumption.
Qed.
