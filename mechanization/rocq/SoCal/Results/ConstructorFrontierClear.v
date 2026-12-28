(** * lem:constructor-frontier-clear and cor:constructor-frontier-clear-post

    The Rocq counterparts of Lean's [lem_constructor_frontier_clear]
    ([Results/ConstructorFrontierClear.lean]) and
    [cor_constructor_frontier_clear_post]
    ([Results/ConstructorFrontierPost.lean]).

    The setting is lem:root-clear's without [p > 0] ([Results.RootClear],
    section [rcl], which is lem:parent-node-clear's [pnc] and
    lem:constructor-claim-below's [ccb]): lem:claim-descends's, read at the
    root input only, with a T-DataConstructor [J] of [t] at [pJ] whose [C],
    [A] (pointwise), [N] and [U] are the root's, at destination [L^{R.π}].
    The destination's resolution [M(L^{R.π}) = ⟨i⟩CF] is exhibited
    (unique), [S⁺ = S · (R.π[i], K)], and [f] is lem:chain-walk's result
    cursor over [S⁺]; every traversal over [S⁺] from [⟨i⟩CF] at a type of
    [R.π] ends at [f] (lem:vwf-fun (1)).

    The Θ paragraph: [J]'s [Θ_J] is never assumed equal to the root's. The
    destination's type and the rule's entry premise are read at the root's
    [Θ] through [cw_facts] (so [pnc_ty], [rs_entry]), which read [J]'s own
    premises through [cw_theta]'s agreement at [R].

    - [cfc_maxidx_unwritten], [cfc_maxidx_of_bound]: the [MaxIdx] form;
      with no written index at a position [MaxIdx] is [−1], below every
      [k ≥ 0]; otherwise it is attained by a written index.
    - [cfc_entry] (A): [E = A(R.π)] stands at [R.π], is a member
      ([E ∈ N ∪ U]) resolved by [M], and its member boundary [c] is its
      frontier. [p = 0]: [E = L_m^{R.π} ∈ N], [c = M(E) = d_m] of root
      index [i], and the constructor's end is [tagNext(d_m)]. [p > 0]:
      [E = L'^{R.π}_{p-1} ∈ U], [c = EndOf(E)] is the constructor's end.
      By lem:entry-front-identity, [c] and the end agree at every nonempty
      path.
    - [cfc_root] (B): every written index of [S(R.π)] is below [c(ε)]:
      lem:root-clear ([rcl_bound]) where [p > 0]; awf:above-mark at
      [E ∈ N] where [p = 0].
    - [cfc_root_le] (C): [c(ε) ≤ f(ε)], strict where [p = 0].
    - [cfc_bound] (D and E): no cell is violating (lem:max-stamp at [E],
      base [ε]; the greatest violating cell is [M(L_u)]'s root cell for some
      [L_u^{R.π.π_b} ∈ U] with [π_b ≠ ε] by B, and
      lem:constructor-claim-below at [π_b] puts it below [f(π_b) = c(π_b)]);
      then at every path [π'] of [τ], [f(π')] is defined and bounds every
      written index of [S(R.π.π')], [c(ε) ≤ f(ε)] closing the root.
    - [lem_constructor_frontier_clear]: the witnesses exhibited, the bound
      and its [MaxIdx] form; the same at every resolution and traversal.
    - [cfc_post], [cor_constructor_frontier_clear_post]: at the append
      [S⁺]: [R.π[i] ∉ addrs S] (derived from swf:nursery), [S⁺] a write
      log, [TagAt S⁺ R.π i K]; [written_at] and [MaxIdx] unchanged away
      from [R.π]; [i < f(ε)] (lem:vwf-forward, strict at [ε]); and
      [f(π') > MaxIdx(R.π.π', S⁺)] at every path.
    - [cfc_post_step]: the same at the store of an actual D-DataConstructor
      step [K(l, v⃗)] at the root's [Θ] and [M] ([dc_step]: the same
      [l], [M] and [i]).

    Deviations. A reads [rs_entry] (the entry, its two shapes and
    the end's uniqueness) rather than re-deriving them from lem:chain-walk;
    C's [i < f(ε)] in the corollary is read off [vwf_curle] on the given
    traversal, not along the self-recursive premises. Not assumed: a
    written-index bound, frontier totality, a traversal-existence
    decision, default projections, restoration, lem:ancestor-clear. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Results.MaxStamp Deriv Typing Dynamic Results.Typing
  Admission Alloc Results.Alloc StoreWF Results.StoreWF Results.ChainWalk Results.ConstructorClaimBelow
  Results.ReadySurvivor Results.ParentNodeClear Results.RootClear Results.DCStep Results.EntryFollows.

(** ** The [MaxIdx] form *)

(** No written index at [ρ']: [MaxIdx(ρ', S) = −1], below every index. *)
Lemma cfc_maxidx_unwritten S ρ' :
  (∀ n, n ∉ written_at S ρ') → max_idx S ρ' = (-1)%Z ∧ ∀ k, (Z.of_nat k > max_idx S ρ')%Z.
Proof.
  intros Hno. assert (He : max_idx S ρ' = (-1)%Z) by (apply max_idx_empty_iff; set_solver).
  split; [done|]. intros k. rewrite He. lia.
Qed.

Lemma cfc_maxidx_of_bound S ρ' k :
  (∀ n, n ∈ written_at S ρ' → n < k) → (Z.of_nat k > max_idx S ρ')%Z.
Proof.
  intros Hb. destruct (max_idx_attained S ρ') as [->|(n & Hn & ->)]; [lia|].
  pose proof (Hb n Hn). lia.
Qed.

(** ** The setting *)

Section cfc.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (Lb : Atom) (Rb : Region).
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St) (Hsort : AOfSort DD Θ (ac_A Ω)) (HM : MWF DD Θ M)
    (Hswf : StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St)
    (Hsb : SinglyBoundAgainst e FD Lb Rb) (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []).
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (tJ : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at t pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) tJ ΩJ'))))
    (HCJ : tc_C GJ = tc_C G) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω).
  Context (E0 : Loc) (HE0 : Observe DD Θ (ac_A Ω) (pos_region (loc_pos l)) [] (OLoc E0)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty tJ).
  Local Notation p := (length τs - num_factored τs (lty_ty tJ)).
  Local Notation Sp i := (snoc St (MkAddr (loc_pos l) i) K).

  Lemma cfc_cr : CReal DD Θ St (tc_C G) M. Proof. apply Hswf. Qed.
  Lemma cfc_nur : Nursery DD Θ St M (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma cfc_walk : ClaimsWalk DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma cfc_cover : ClaimsCover DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma cfc_disj : ClaimsDisjoint DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma cfc_order : NodeOrder DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma cfc_cut : CursorCut DD Θ St M (ac_N Ω) (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma cfc_awf : AllocWF DD Θ St M (ac_A Ω) (ac_N Ω). Proof. apply Hswf. Qed.

  (** The destination's type, at the root's [Θ]. *)
  Lemma cfc_ty : TyAt DD Θ ρ τ.
  Proof. exact (pnc_ty t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ). Qed.

  (** ** A. The member whose boundary cursor is read *)

  Lemma cfc_entry i CF :
    MRes DD Θ M l (CMk i CF) →
    ∃ E c fc, ObsAt DD Θ (ac_A Ω) ρ (OLoc E) ∧ loc_pos E = ρ ∧ E ∈ ac_N Ω ∪ ac_U Ω ∧ MDef DD Θ M E ∧
      MemBoundary DD Θ St M (ac_N Ω) (ac_U Ω) E c ∧ Front DD Θ St M (ac_N Ω) E c ∧
      VWF DD (Sp i) ρ (CMk i CF) τ fc ∧ (∀ fc', VWF DD (Sp i) ρ (CMk i CF) τ fc' → fc' = fc) ∧
      (p = 0 → E ∈ ac_N Ω ∧ cur_idx c = i ∧ fc = tag_next c) ∧ (0 < p → E ∈ ac_U Ω ∧ c = fc) ∧
      ∀ π', PathOf DD τ π' → π' ≠ [] → root_at c π' = root_at fc π'.
  Proof.
    intros Hcl.
    destruct (rs_entry t Θ G Ω e τ̂ Ω' Hv Hc St M HM cfc_cr cfc_nur cfc_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ'
      HJ HCJ HAJ HNJ HUJ Hwf Hwl i CF Hcl) as (E & fc & HE & Hfc & Huniq & H0 & Hpos).
    pose proof (ObsAt_loc_pos _ _ _ _ HE) as HEpos.
    assert (Hshape : ∃ c, E ∈ ac_N Ω ∪ ac_U Ω ∧ MDef DD Θ M E ∧ MemBoundary DD Θ St M (ac_N Ω) (ac_U Ω) E c ∧
      Front DD Θ St M (ac_N Ω) E c ∧ (p = 0 → E ∈ ac_N Ω ∧ cur_idx c = i ∧ fc = tag_next c) ∧
      (0 < p → E ∈ ac_U Ω ∧ c = fc)).
    { destruct (decide (p = 0)) as [Hp0|Hp0].
      - destruct (H0 Hp0) as (dm & HEN & Hdm & Hdi & Hfcd & Hfr).
        exists dm. split_and!; [by apply elem_of_union_l|by exists dm|by left|by apply Hfr|by intros _|intros; lia].
      - destruct (Hpos ltac:(lia)) as (HEN & HEU & Hfr & cE & HcE & HvE).
        exists fc. split_and!; [by apply elem_of_union_r|by exists cE| |by apply Hfr|intros; lia|by intros _].
        right. split; [done|]. exists cE, τ. rewrite HEpos. split_and!; [exact HcE|exact cfc_ty|exact HvE]. }
    destruct Hshape as (c & Hmem & Hdef & Hmb & Hfr & Hc0 & Hcp).
    exists E, c, fc. split_and!; try done.
    intros π' Hπ' Hne.
    destruct (lem_entry_front_identity t Θ G Ω e τ̂ Ω' Hv Hc St M HM cfc_cr cfc_nur cfc_walk pJ τs Ls Ls' ΘJ GJ ΩJ
      K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ i CF E Hwf Hwl Hcl HE) as [_ Hid].
    destruct (Hid fc c Hfc Hfr π' Hπ' Hne) as (x & Hx1 & Hx2).
    apply root_at_proj. by rewrite Hx1, Hx2.
  Qed.

  (** ** B. The root path *)

  Lemma cfc_root i CF E c :
    MRes DD Θ M l (CMk i CF) → ObsAt DD Θ (ac_A Ω) ρ (OLoc E) →
    MemBoundary DD Θ St M (ac_N Ω) (ac_U Ω) E c →
    (p = 0 → E ∈ ac_N Ω ∧ cur_idx c = i) →
    (0 < p → ∀ fc, VWF DD (Sp i) ρ (CMk i CF) τ fc → c = fc) →
    ∀ n, n ∈ written_at St ρ → n < cur_idx c.
  Proof.
    intros Hcl HE Hmb H0 Hpos n Hn.
    destruct (decide (p = 0)) as [Hp0|Hp0].
    - (* awf:above-mark at [E = L_m^{R.π} ∈ N] *)
      destruct (H0 Hp0) as [HEN Hci].
      destruct (proj2 cfc_awf (pos_region ρ) (pos_path ρ) E HE) as (c0 & τ0 & Hc0 & _ & _ & Hpend).
      assert (Hcc0 : c = c0).
      { destruct Hmb as [[_ Hc1]|[HEU _]]; [exact (MRes_functional _ _ _ _ (proj2 HM) Hc1 Hc0)|].
        by destruct (Nursery_ClaimsWalk_disjoint _ _ _ _ _ (proj2 HM) cfc_nur cfc_walk HEN). }
      subst c0. specialize (Hpend HEN). unfold EntryPending in Hpend.
      replace (MkPos (pos_region ρ) (pos_path ρ)) with ρ in Hpend by (by destruct ρ).
      pose proof (max_idx_upper _ _ _ Hn). lia.
    - (* lem:root-clear *)
      destruct (lem_chain_walk t Θ G Ω e τ̂ Ω' Hv Hc St M HM cfc_cr cfc_nur cfc_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args
        tJ ΩJ' HJ HCJ HAJ HNJ HUJ i CF Hwl Hcl) as (_ & _ & _ & _ & _ & _ & f & _ & Hf & _).
      rewrite (Hpos ltac:(lia) f Hf).
      exact (proj2 (rcl_bound t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs Ls Ls' ΘJ GJ ΩJ
        K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 ltac:(lia) i CF τ f Hcl cfc_ty Hf) n Hn).
  Qed.

  (** ** C. The root index of [c] *)

  Lemma cfc_root_le c fc :
    (p = 0 → fc = tag_next c) → (0 < p → c = fc) →
    cur_idx c ≤ cur_idx fc ∧ (p = 0 → cur_idx c < cur_idx fc).
  Proof.
    intros H0 Hpos. destruct (decide (p = 0)) as [Hp0|Hp0].
    - rewrite (H0 Hp0), tag_next_idx. lia.
    - rewrite (Hpos ltac:(lia)). split; [done|lia].
  Qed.

  (** ** D and E. The bound *)

  Theorem cfc_bound i CF τ' f :
    MRes DD Θ M l (CMk i CF) → TyAt DD Θ ρ τ' → VWF DD (Sp i) ρ (CMk i CF) τ' f →
    ∀ π', PathOf DD τ' π' → ∃ k, root_at f π' = Some k ∧ ∀ n, n ∈ written_at St (pos_extend ρ π') → n < k.
  Proof.
    intros Hcl HT' Hf.
    assert (τ' = τ) as -> by exact (TyAt_functional _ _ _ HT' cfc_ty).
    destruct (cfc_entry i CF Hcl) as (E & c & fc & HE & HEpos & Hmem & Hdef & Hmb & _ & Hfc & Huniq & H0 & Hpos & Hid).
    rewrite <-(Huniq f Hf) in H0, Hpos, Hid.
    (* B *)
    assert (Hroot : ∀ n, n ∈ written_at St ρ → n < cur_idx c).
    { apply (cfc_root i CF E c Hcl HE Hmb).
      - intros Hp0. by destruct (H0 Hp0) as (? & ? & _).
      - intros Hp f' Hf'. rewrite (Huniq f' Hf'), <-(Huniq f Hf). exact (proj2 (Hpos Hp)). }
    (* C *)
    destruct (cfc_root_le c f ltac:(intros Hp0; exact (proj2 (proj2 (H0 Hp0))))
      ltac:(intros Hp; exact (proj2 (Hpos Hp)))) as [Hle _].
    (* D: no violating cell, at base [ε] *)
    assert (Hnv : ¬ ∃ π' n, Violating (DD := DD) St ρ τ c [] π' n).
    { intros Hsome.
      assert (Hbase : ∀ n k, n ∈ written_at St (pos_extend (loc_pos E) []) → root_at c [] = Some k → n < k).
      { intros n k Hn Hk. rewrite pos_extend_nil, HEpos in Hn. rewrite root_at_nil in Hk. injection Hk as <-.
        by apply Hroot. }
      assert (HTE : TyAt DD Θ (loc_pos E) τ) by (rewrite HEpos; exact cfc_ty).
      rewrite <-HEpos in Hsome.
      destruct (lem_max_stamp St M (ac_N Ω) (ac_U Ω) E c τ [] Hwf Hwl HM cfc_walk cfc_cover cfc_disj cfc_order cfc_cut
        Hmem Hdef Hmb HTE (PathOf_nil _ _) Hbase Hsome)
        as (πb & kb & nb & Hvb & _ & _ & lw & cw & HU & Hlw & Hcw & Hkb).
      rewrite HEpos in Hvb, Hlw. destruct Hvb as (_ & Hπb & Hw & k & Hk & Hkle).
      destruct (decide (πb = [])) as [->|Hne].
      { rewrite root_at_nil in Hk. injection Hk as <-. rewrite pos_extend_nil in Hw. pose proof (Hroot kb Hw). lia. }
      assert (HU' : MkLoc (loc_atom lw) (pos_extend ρ πb) ∈ ac_U Ω) by (by rewrite <-Hlw, cw_loc_eta).
      destruct (lem_constructor_claim_below t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs
        Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 i CF πb (loc_atom lw) Hcl Hπb Hne HU')
        as (_ & τκ & cx & ce & fc' & _ & _ & Hcx & _ & Hfc' & (iκ & Hiκ & Hlt) & _).
      rewrite <-Hlw, cw_loc_eta in Hcx.
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hcx Hcw) in Hlt.
      rewrite (Huniq fc' Hfc'), <-(Huniq f Hf), <-(Hid πb Hπb Hne), Hk in Hiκ. injection Hiκ as <-. lia. }
    (* E: from [c] to [f] *)
    intros π' Hπ'.
    destruct (root_at_defined τ f π' (proj2 (VWF_sorts _ _ _ _ _ Hf)) Hπ') as (k & Hk).
    exists k. split; [done|]. intros n Hn.
    destruct (decide (π' = [])) as [->|Hne].
    - rewrite root_at_nil in Hk. injection Hk as <-. rewrite pos_extend_nil in Hn. pose proof (Hroot n Hn). lia.
    - destruct (decide (k ≤ n)) as [Hkn|]; [|lia]. exfalso. apply Hnv. exists π', n.
      split_and!; [apply prefix_nil|done|done|]. exists k. split; [|done]. by rewrite (Hid π' Hπ' Hne).
  Qed.

  (** The [MaxIdx] form. *)
  Corollary cfc_maxidx i CF τ' f :
    MRes DD Θ M l (CMk i CF) → TyAt DD Θ ρ τ' → VWF DD (Sp i) ρ (CMk i CF) τ' f →
    ∀ π', PathOf DD τ' π' → ∃ k, root_at f π' = Some k ∧ (Z.of_nat k > max_idx St (pos_extend ρ π'))%Z.
  Proof.
    intros Hcl HT' Hf π' Hπ'. destruct (cfc_bound i CF τ' f Hcl HT' Hf π' Hπ') as (k & Hk & Hb).
    exists k. split; [done|]. by apply cfc_maxidx_of_bound.
  Qed.

  (** ** lem:constructor-frontier-clear, with its witnesses *)

  (** The destination's resolution [⟨i⟩CF] (unique), lem:chain-walk's
      traversal over [S⁺] from it at [τ] with its tree, and its unique end
      [f]: at every path [π'] of [τ], [f(π')] is defined and every written
      index of the original [S(R.π.π')] is below it; equivalently
      [f(π') > MaxIdx(R.π.π', S)]. The same at every resolution and every
      traversal over [S⁺] at a type of [R.π]. *)
  Theorem lem_constructor_frontier_clear :
    (∃ i CF f tr, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
       VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
       Valid DD (Sp i) tr ∧ vconcl tr = VJ ρ (CMk i CF) τ f ∧ ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' tr ∧
       ∀ π', PathOf DD τ π' → ∃ k, root_at f π' = Some k ∧
         (∀ n, n ∈ written_at St (pos_extend ρ π') → n < k) ∧ (Z.of_nat k > max_idx St (pos_extend ρ π'))%Z) ∧
    ∀ i CF τ' f, MRes DD Θ M l (CMk i CF) → TyAt DD Θ ρ τ' → VWF DD (Sp i) ρ (CMk i CF) τ' f →
      ∀ π', PathOf DD τ' π' → ∃ k, root_at f π' = Some k ∧
        (∀ n, n ∈ written_at St (pos_extend ρ π') → n < k) ∧ (Z.of_nat k > max_idx St (pos_extend ρ π'))%Z.
  Proof.
    assert (Hall : ∀ i CF τ' f, MRes DD Θ M l (CMk i CF) → TyAt DD Θ ρ τ' → VWF DD (Sp i) ρ (CMk i CF) τ' f →
      ∀ π', PathOf DD τ' π' → ∃ k, root_at f π' = Some k ∧
        (∀ n, n ∈ written_at St (pos_extend ρ π') → n < k) ∧ (Z.of_nat k > max_idx St (pos_extend ρ π'))%Z).
    { intros i CF τ' f Hcl HT' Hf π' Hπ'. destruct (cfc_bound i CF τ' f Hcl HT' Hf π' Hπ') as (k & Hk & Hb).
      exists k. split_and!; [done|done|by apply cfc_maxidx_of_bound]. }
    split; [|exact Hall].
    destruct (chain_walk_dest t Θ Ω Hv St M HM cfc_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    destruct (lem_chain_walk t Θ G Ω e τ̂ Ω' Hv Hc St M HM cfc_cr cfc_nur cfc_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ
      ΩJ' HJ HCJ HAJ HNJ HUJ i CF Hwl Hcl) as (_ & _ & _ & _ & _ & _ & f & tr & Hf & Htr & Hctr & _ & Hct).
    destruct (cfc_entry i CF Hcl) as (E & c & fc & _ & _ & _ & _ & _ & _ & _ & Huniq & _).
    exists i, CF, f, tr. split_and!; try done.
    - intros f' Hf'. by rewrite (Huniq f' Hf'), (Huniq f Hf).
    - exact (Hall i CF τ f Hcl cfc_ty Hf).
  Qed.

  (** ** cor:constructor-frontier-clear-post *)

  (** At the append [S⁺ = S · (R.π[i], K)] at the destination's
      resolution: the new address is fresh (swf:nursery, not a hypothesis),
      [S⁺] is a write log tagging it [K]; away from [R.π] the written sets
      and [MaxIdx] are unchanged, at [R.π] the one index [i] is added;
      [i < f(ε)]; and [f(π') > MaxIdx(R.π.π', S⁺)] at every path. *)
  Theorem cfc_post i CF τ' f :
    MRes DD Θ M l (CMk i CF) → TyAt DD Θ ρ τ' → VWF DD (Sp i) ρ (CMk i CF) τ' f →
    MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) (Sp i) ∧ TagAt (Sp i) ρ i K ∧
    written_at (Sp i) ρ = {[i]} ∪ written_at St ρ ∧ max_idx (Sp i) ρ = Z.max (max_idx St ρ) (Z.of_nat i) ∧
    (∀ ρ', ρ' ≠ ρ → written_at (Sp i) ρ' = written_at St ρ' ∧ max_idx (Sp i) ρ' = max_idx St ρ') ∧
    (∃ k, root_at f [] = Some k ∧ i < k) ∧
    ∀ π', PathOf DD τ' π' → ∃ k, root_at f π' = Some k ∧
      (∀ n, n ∈ written_at (Sp i) (pos_extend ρ π') → n < k) ∧ (Z.of_nat k > max_idx (Sp i) (pos_extend ρ π'))%Z.
  Proof.
    intros Hcl HT' Hf.
    destruct (chain_walk_append t Θ Ω Hv St M HM cfc_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ i CF Hwl Hcl)
      as (Hun & _ & Hwl' & _ & _ & Htag).
    assert (Hother : ∀ ρ', ρ' ≠ ρ → written_at (Sp i) ρ' = written_at St ρ' ∧ max_idx (Sp i) ρ' = max_idx St ρ').
    { intros ρ' Hne. split; [by apply dc_append_written_other|]. apply max_idx_snoc_other. simpl. congruence. }
    assert (Hi : i < cur_idx f) by exact (proj2 (vwf_curle _ _ _ _ _ Hf)).
    split_and!; [by rewrite <-written_at_spec|done|done|apply dc_append_written_at|apply max_idx_snoc_same|done| |].
    - exists (cur_idx f). by rewrite root_at_nil.
    - intros π' Hπ'. destruct (cfc_bound i CF τ' f Hcl HT' Hf π' Hπ') as (k & Hk & Hb).
      assert (Hb' : ∀ n, n ∈ written_at (Sp i) (pos_extend ρ π') → n < k).
      { destruct (decide (π' = [])) as [->|Hne].
        - rewrite root_at_nil in Hk. injection Hk as <-. rewrite pos_extend_nil, dc_append_written_at.
          intros n [->%elem_of_singleton|Hn]%elem_of_union; [lia|]. apply Hb. by rewrite pos_extend_nil.
        - assert (Hρ' : pos_extend ρ π' ≠ ρ).
          { intros Heq. apply Hne. apply (pnc_extend_inj ρ). by rewrite Heq, pos_extend_nil. }
          rewrite (proj1 (Hother _ Hρ')). exact Hb. }
      exists k. split_and!; [done|done|by apply cfc_maxidx_of_bound].
  Qed.

  (** The corollary with its witnesses: the destination's unique
      resolution, and the bound over [S⁺] at every traversal over [S⁺]
      from it at a type of [R.π]. *)
  Corollary cor_constructor_frontier_clear_post :
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) (Sp i) ∧ TagAt (Sp i) ρ i K ∧
      (∀ ρ', ρ' ≠ ρ → written_at (Sp i) ρ' = written_at St ρ' ∧ max_idx (Sp i) ρ' = max_idx St ρ') ∧
      ∀ τ' f, TyAt DD Θ ρ τ' → VWF DD (Sp i) ρ (CMk i CF) τ' f →
        (∃ k, root_at f [] = Some k ∧ i < k) ∧
        ∀ π', PathOf DD τ' π' → ∃ k, root_at f π' = Some k ∧ (Z.of_nat k > max_idx (Sp i) (pos_extend ρ π'))%Z.
  Proof.
    destruct (chain_walk_dest t Θ Ω Hv St M HM cfc_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    destruct (lem_chain_walk t Θ G Ω e τ̂ Ω' Hv Hc St M HM cfc_cr cfc_nur cfc_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ
      ΩJ' HJ HCJ HAJ HNJ HUJ i CF Hwl Hcl) as (_ & _ & _ & _ & _ & _ & f & _ & Hf & _).
    destruct (cfc_post i CF τ f Hcl cfc_ty Hf) as (Hfr & Hwl' & Htag & _ & _ & Hother & _).
    exists i, CF. split_and!; try done.
    intros τ' f' HT' Hf'.
    destruct (cfc_post i CF τ' f' Hcl HT' Hf') as (_ & _ & _ & _ & _ & _ & Hroot & Hb).
    split; [done|]. intros π' Hπ'. destruct (Hb π' Hπ') as (k & Hk & _ & Hmax). by exists k.
  Qed.

  (** The static/dynamic tie: an actual D-DataConstructor step at [K(l, v⃗)]
      at the root's [Θ] and [M] contracts to [S⁺] at the destination's
      resolution ([dc_step]), and its result cursor [f] over that
      store satisfies the corollary's bound there. *)
  Theorem cfc_post_step Ec vs Θ' S' M' r' :
    BasicStep DD FD Θ St M Ec (EData K l vs) Θ' S' M' r' →
    ∃ i CF f, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ S' = Sp i ∧
      MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) S' ∧ TagAt S' ρ i K ∧
      VWF DD S' ρ (CMk i CF) τ f ∧ (∀ τ' f', TyAt DD Θ ρ τ' → VWF DD S' ρ (CMk i CF) τ' f' → f' = f) ∧
      (∃ k, root_at f [] = Some k ∧ i < k) ∧
      ∀ π', PathOf DD τ π' → ∃ k, root_at f π' = Some k ∧ (Z.of_nat k > max_idx S' (pos_extend ρ π'))%Z.
  Proof.
    intros Hst.
    destruct (chain_walk_dest t Θ Ω Hv St M HM cfc_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    destruct (dc_step Θ St M Ec K l vs Θ' S' M' r' i CF HM Hcl Hst) as (-> & -> & -> & ->).
    destruct (lem_chain_walk t Θ G Ω e τ̂ Ω' Hv Hc St M HM cfc_cr cfc_nur cfc_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ
      ΩJ' HJ HCJ HAJ HNJ HUJ i CF Hwl Hcl) as (_ & _ & _ & _ & _ & _ & f & _ & Hf & _).
    destruct (cfc_entry i CF Hcl) as (E & c & fc & _ & _ & _ & _ & _ & _ & _ & Huniq & _).
    destruct (cfc_post i CF τ f Hcl cfc_ty Hf) as (Hfr & Hwl' & Htag & _ & _ & _ & Hroot & Hb).
    exists i, CF, f. split_and!; try done.
    - intros τ' f' HT' Hf'. assert (τ' = τ) as -> by exact (TyAt_functional _ _ _ HT' cfc_ty).
      by rewrite (Huniq f' Hf'), (Huniq f Hf).
    - intros π' Hπ'. destruct (Hb π' Hπ') as (k & Hk & _ & Hmax). by exists k.
  Qed.
End cfc.
