(** * lem:writeonce-datacon: pending locations remain unwritten after construction

    The Rocq counterpart of Lean's [posChain_follows] and
    [lem_writeonce_datacon] ([Results/WriteOnceDatacon.lean]), read in
    [Results/DCStoreWF1.lean] for swf:nursery at the constructor's store.

    The setting is the one fixed before the lemma in [socal-design.tex]: a
    T-DataConstructor instance [J] at [Θ], destination [L^{R.π}], building
    [K]; [S] and [M] of its sort at [Θ]; store well-formedness at [J]'s
    input components; [N'] [J]'s own output pending set; [i] the root index
    of [M(L^{R.π})]; [S⁺ = S · (R.π[i], K)] ([SoCal.Results.DCStep]).

    - [wo_follows] (Lean [posChain_follows]): a field-only position chain
      starting at the head of a sequence of pending locations, each linked
      to the next by an entry of [C] and the last the source of no
      [advanceField] entry, follows the sequence, by swf:chains' uniqueness
      conjunct.
    - [lem_writeonce_datacon_core]: the lemma at the clauses it reads:
      swf:nursery and swf:chains' three conjuncts at the input components,
      [J]'s [Rule_Data] and a resolution [M(l) = ⟨i⟩ CF]. The conclusion is
      at [J]'s exact [N'] (three subtractions; the third, [N_r], is not
      used).
    - [lem_writeonce_datacon]: the lemma at the source's hypotheses: [J] the
      root of a valid derivation, [M] of its sort ([MWF]), full [StoreWF]
      at [J]'s input components, [S] a write log at [AllocPos M]; [i] is
      the root index of the destination's unique resolution, derived.

    Route (the source's): only [R.π[i]] is new in [addrs S⁺]; a member
    naming it stands at [R.π] with root index [i], so swf:chains' first
    conjunct joins it to [L^{R.π}] by a field-only chain; none arrives at
    the destination ([¬ InFieldLinks C l]); the chain leaving it follows
    [L_0 … L_m] ([wo_follows], the [advanceTags] link where [p > 0] and the
    entry where [p = 0] closing it); and [J] subtracts all of those.

    Unused hypotheses and deviations.
    - The core needs no [MWF]: the destination's resolution is given and
      swf:chains' first conjunct reads any two resolutions. The source
      wrapper uses [MWF] for the resolution's uniqueness only.
    - Of [StoreWF], the wrapper reads swf:nursery and swf:chains' three
      conjuncts, nothing else.
    - The write-log hypothesis is the TeX's; it is unused (Lean drops it).
      It is kept in [lem_writeonce_datacon] to match the source.
    - The TeX writes the conclusion at [J]'s own [i]; Rocq's wrapper states
      it at the unique resolution it derives, and the core at any
      resolution. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Syntax Envs Resolve Results.Resolve Traversal
  Deriv Typing Chains Alloc Results.Alloc StoreWF Results.ChainWalk Results.CallSafety Results.Inversion
  Results.DCStep.

Section writeonce.
  Context {DD : Decls} {Θ : Theta}.

  (** Lean [posChain_follows]: a chain [ls] of [advanceField] links from
      the head of [sq] stays on [sq]. Every [sq_j] is pending and the source
      of an entry at [sq_{j+1}]; by swf:chains' uniqueness that entry is the
      only one naming [sq_j], so the chain's next link is it; and no
      [advanceField] entry names the last of [sq]. *)
  Lemma wo_follows C N (sq ls : list Loc) :
    ChainsUses C N →
    (∀ j a, sq !! j = Some a → a ∈ N) →
    (∀ j a b, sq !! j = Some a → sq !! S j = Some b → ∃ le, C !! b = Some le ∧ le_source le = Some a) →
    (∀ am, last sq = Some am → ∀ l1 K k t, C !! l1 ≠ Some (LAdvField am K k t)) →
    (∀ j a b, ls !! j = Some a → ls !! S j = Some b → FieldPred C a b) →
    ls !! 0 = sq !! 0 →
    ∀ k a, ls !! k = Some a → sq !! k = Some a.
  Proof.
    intros Huse HN Hnext Hend Hls H0 k. induction k as [|k IH]; intros a Ha; [by rewrite <-H0|].
    destruct (lookup_lt_is_Some_2 ls k) as [a' Ha']; [apply lookup_lt_Some in Ha; lia|].
    pose proof (IH a' Ha') as Hsq. destruct (Hls k a' a Ha' Ha) as (_ & K & k0 & t0 & HC).
    destruct (sq !! S k) as [b|] eqn:Hb.
    - destruct (Hnext k a' b Hsq Hb) as (le & HCb & Hsrc).
      assert (a = b) as -> by (eapply (Huse a'); [by eapply HN|apply HC|apply HCb|done|done]). done.
    - exfalso. apply lookup_ge_None in Hb. apply lookup_lt_Some in Hsq as Hlt.
      assert (Hk : k = length sq - 1) by lia.
      eapply (Hend a'); [|apply HC]. rewrite last_lookup. by replace (pred (length sq)) with k by lia.
  Qed.

  (** lem:writeonce-datacon at the clauses it reads. *)
  Theorem lem_writeonce_datacon_core τs Ls Ls' Γ Σ C A N U K l vs t A' N' U' St M i CF :
    Nursery DD Θ St M N → ChainsRoots DD Θ C M N → ChainsUses C N → ChainsEntry DD Θ C A N →
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U')) →
    MRes DD Θ M l (CMk i CF) →
    ∀ x, x ∈ N' → ∃ c, MRes DD Θ M x c ∧
      MkAddr (loc_pos x) (cur_idx c) ∉ addrs (snoc St (MkAddr (loc_pos l) i) K).
  Proof.
    intros Hnur Hroots Huse Hentry Hr Hc x Hx.
    pose proof Hx as (HxN & Hxl & _ & _)%(dc_N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr).
    destruct (Hnur x HxN) as (cx & Hcx & Hun). exists cx. split; [done|].
    intros [Hold|Hnew]%dc_append_addrs; [by apply Hun, written_at_spec|].
    injection Hnew as Hpos Hidx.
    pose proof (dc_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as (_ & _ & _ & HLs & _).
    pose proof (dc_dest_N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as HlN.
    pose proof (dc_chain_N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as HchN.
    (* [x] and the destination are joined by a field-only chain *)
    assert (Hj : FieldJoined C (loc_pos x) x l).
    { apply (Hroots x l cx (CMk i CF) HxN HlN Hpos Hcx Hc). by rewrite Hidx. }
    destruct Hj as (ls & l0 & lk & Hch & Hh & Hl & Hends).
    destruct (FieldPosChain_ends C _ ls l0 lk Hch Hh Hl) as [<-|[_ Hlk]].
    { destruct Hends as [[-> ->]|[-> ->]]; by apply Hxl. }
    destruct Hends as [[-> ->]|[-> ->]].
    { (* no field link arrives at the destination *)
      by apply (dc_dest_not_fieldlink _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr). }
    (* the chain leaving the destination follows [L_0 … L_m] *)
    set (sq := (λ a, MkLoc a (loc_pos l)) <$> (loc_atom l :: Ls)).
    assert (Hsq : ∀ j a, sq !! j = Some a → ∃ aj, (loc_atom l :: Ls) !! j = Some aj ∧ a = MkLoc aj (loc_pos l)).
    { intros j a Ha. unfold sq in Ha. rewrite list_lookup_fmap in Ha.
      destruct ((loc_atom l :: Ls) !! j) as [aj|] eqn:Haj; [|done]. injection Ha as <-. by exists aj. }
    assert (Hlen : length sq = S (num_factored τs (lty_ty t))) by (unfold sq; rewrite length_fmap; simpl; lia).
    assert (Hfol : ∀ k a, ls !! k = Some a → sq !! k = Some a).
    { apply (wo_follows C N sq ls Huse).
      - intros j a (aj & Haj & ->)%Hsq. by apply (HchN j).
      - intros j a b (aj1 & Haj1 & ->)%Hsq (aj & Haj & ->)%Hsq.
        assert (Hjm : S j ≤ (num_factored τs (lty_ty t))) by (apply lookup_lt_Some in Haj; simpl in Haj; lia).
        destruct (dc_field_links _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr (S j) ltac:(lia) Hjm)
          as (bj & bj1 & τj & Hbj & Hbj1 & _ & HC).
        replace (S j - 1) with j in Hbj1 by lia.
        rewrite Haj in Hbj. rewrite Haj1 in Hbj1. injection Hbj as <-. injection Hbj1 as <-.
        by eexists.
      - intros am Hlast l1 K1 k1 t1 HC.
        rewrite last_lookup, Hlen in Hlast. simpl in Hlast.
        apply Hsq in Hlast as (aj & Haj & ->).
        destruct (decide (length τs - (num_factored τs (lty_ty t)) = 0)) as [Hp0|Hp0].
        + (* [p = 0]: [L_m^ρ] is the entry, the source of no entry *)
          destruct (proj2 (dc_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) Hp0) as (a & Ha & Hobs & HaN).
          rewrite Haj in Ha. injection Ha as <-.
          apply (Hentry (pos_region (loc_pos l)) (pos_path (loc_pos l)) (MkLoc aj (loc_pos l)) Hobs HaN).
          by exists l1, (LAdvField (MkLoc aj (loc_pos l)) K1 k1 t1).
        + (* [p > 0]: the one entry naming [L_m^ρ] is the [advanceTags] at [L'^ρ_0] *)
          destruct (dc_tags_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr ltac:(lia)) as (a0 & am & _ & Ham & HCt).
          rewrite Haj in Ham. injection Ham as <-.
          assert (l1 = MkLoc a0 (loc_pos l)) as ->.
          { eapply (Huse (MkLoc aj (loc_pos l)));
              [by apply (HchN (num_factored τs (lty_ty t)))|apply HC|apply HCt|done|done]. }
          rewrite HCt in HC. done.
      - intros j a b Ha Hb. by apply (proj2 Hch j).
      - rewrite <-head_lookup, Hh. unfold sq. simpl. by rewrite cw_loc_eta. }
    (* so [x], the chain's last, is some [L_j^ρ], all subtracted *)
    rewrite last_lookup in Hl. apply Hfol, Hsq in Hl as (aj & Haj & ->).
    by apply (dc_chain_not_N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr _ aj Haj).
  Qed.
End writeonce.

(** lem:writeonce-datacon at the source's hypotheses. *)
Theorem lem_writeonce_datacon {DD : Decls} {FD : list FunDecl} (tr : rtree TLabel) Θ G Ω K l vs τ̂ Ω' S M :
  TValid DD FD tr → tconcl tr = JExp (MkEJ Θ G Ω (EData K l vs) τ̂ Ω') →
  MWF DD Θ M → StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S →
  WLog (AllocPos DD Θ M) S →
  ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
    ∀ x, x ∈ ac_N Ω' → ∃ c, MRes DD Θ M x c ∧
      MkAddr (loc_pos x) (cur_idx c) ∉ addrs (snoc S (MkAddr (loc_pos l) i) K).
Proof.
  intros Hv Hc HM Hswf _.
  destruct (tinv_data tr Θ G Ω K l vs τ̂ Ω' Hv Hc) as (τs & Ls & Ls' & _ & _ & Hr & _).
  destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. cbn [tc_S tc_C ac_A ac_N ac_U] in Hswf |- *.
  destruct Hswf as (_ & _ & _ & Hnur & _ & _ & _ & (Hroots & Huse & Hentry) & _).
  destruct (dc_dest_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr S M HM Hnur) as (i & CF & Hres & Huniq & _).
  exists i, CF. split_and!; [done|done|].
  exact (lem_writeonce_datacon_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hnur Hroots Huse Hentry Hr Hres).
Qed.
