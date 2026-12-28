(** * lem:ready-survivor-family: constructor-family bound for retained consumable values

    The Rocq counterpart of Lean's [lem_ready_survivor_family]
    ([Results/ReadySurvivorFamily.lean]).

    The setting is lem:constructor-claim-below's ([Results.ConstructorClaimBelow],
    section [ccb], copied): lem:claim-descends's, read at the root input
    only, with a T-DataConstructor [J] of [t] at [pJ] whose [C], [A]
    (pointwise), [N] and [U] are the root's, at destination [L^{R.π}]. The
    destination's resolution [M(L^{R.π}) = ⟨i⟩CF] is exhibited (unique,
    swf:nursery at [J]'s own [L^{R.π} ∈ N] premise), [S⁺ = S · (R.π[i], K)],
    and [f] is lem:chain-walk's result cursor over [S⁺] (exhibited, unique
    by lem:vwf-fun (1)). [L_u]'s own traversal, its end [e_u = EndOf(L_u)]
    and its tree [t_u] are over the original [S].

    The Θ paragraph: [J]'s [Θ_J] is never assumed equal to the root's.
    [J]'s premises are read at the root's [Θ] through [ccb_facts]
    ([cw_facts], agreement at [R] by [cw_theta]) and, for the field type
    [τ_κ] at [R.π.κ], through lem:constructor-claim-below, which reads the
    consuming constructor at the root's [Θ] by [ccb_theta]. In the
    corollary, [τ_κ] is identified by [TyAt_functional] at the same
    position and [TypeAt_functional], never from cursor layouts or
    datatype names.

    - [rsf_root] (item 2): [cur_idx e_u ≤ c(κ)], by contradiction on the
      decidable [nat] comparison. lem:ctor-advance-read at [π_x = κ] puts
      every index of [I = [c(κ), f(κ))] of [S(R.π.κ)] in the read set of
      some [L_c ∈ C_J], [L_c ∈ U], [L_c ∉ U']; [L_u ∈ U'], so [L_u ≠ L_c],
      and swf:claims-disjoint keeps [I] out of [reads t_u]. [w = M(L_u)(ε)],
      [t_u]'s root cell, is read, so [w ∉ I]; [w < e_u(ε) ≤ f(κ)] (vwf_curle
      and part 3 of lem:constructor-claim-below at [π_e = ε]) gives
      [w < c(κ)]; lem:deep-extent item 3 at [ε] makes [c(κ) ∈ [w, e_u(ε))]
      either [w] or a read of [t_u] in [I].
    - [rsf_below] (item 3, [π_e ≠ ε]): every read of [t_u] at [π_e] lies
      below [c(κ.π_e) = i_κ(π_e)]: otherwise swf:cursor-cut at the pending
      destination ([MemBoundary]'s first case, [M(l) = ⟨i⟩CF]) with
      [π₁ = κ], [π₃ = π_e], [i₁ = w] (< [c(κ)] by item 2 and vwf_curle),
      [i₂] the read, gives [stamp(w-cell) < stamp(read)], and
      swf:node-order at [L_u] and [t_u]'s own root node the reverse; the
      two cells stand at distinct positions. Then lem:deep-extent items 1,
      3 and 4 make [[M(L_u)(π_e), e_u(π_e))] non-empty and read
      throughout, so [e_u(π_e) − 1 < i_κ(π_e)].
    - [lem_ready_survivor_family]: the three items with the destination's
      resolution, [f], [κ], [τ_κ], [M(L_u)], [e_u], [t_u] and
      [i_κ = ⟨i⟩CF↓κ] exhibited, each unique; item 3 only at paths where
      [t_u] reads a cell.
    - [ready_survivor_family_all]: the same at every resolution of [l],
      every [EndOf(L_u)] and every valid tree over [S] from [M(L_u)] at a
      type of its position, derived from the exhibited witnesses by
      uniqueness.

    Deviations. Item 2 follows Lean's route (one contradiction) rather than
    the TeX's division on [c(κ) = f(κ)]; the TeX's equal case is subsumed,
    [I] being empty there. [w ∈ dom S(R.π.κ)] is read off [t_u]'s root
    cell ([reads_in_addrs]) rather than swf:claims-walk's written conjunct;
    the read [n]'s cell is written the same way (def:storeview). The
    projection composing ([root_at_app]) identifies [c(κ.π_e)] with
    [i_κ(π_e)]. The read-path condition of item 3 is kept; no all-path
    form is stated (lem:ctor-out-consumable's).

    Store clauses read: swf:constraints, swf:nursery, swf:claims-walk
    (through lem:chain-walk, lem:ctor-advance-read and
    lem:constructor-claim-below), swf:claims-disjoint, swf:cursor-cut and
    swf:node-order directly; swf:member-front and the others only inside
    lem:constructor-claim-below. Section hypotheses not read here
    directly (passed to lem:constructor-claim-below, which reads them):
    [Hcc], [Hsort], [Hsb], [Hout], [HE0]. Not assumed: a written-index
    bound, frontier totality, a post-state invariant, store or allocation
    well-formedness of [J]'s outputs, restoration. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission
  Results.Admission Alloc Results.Alloc StoreWF Results.StoreWF Results.ReadAddress Results.DeepExtent
  Results.ChainWalk Results.CtorAdvanceRead Results.ConstructorClaimBelow.

(** ** The setting *)

Section rsf.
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
  Local Notation Sp i := (snoc St (MkAddr (loc_pos l) i) K).

  Lemma rsf_cr : CReal DD Θ St (tc_C G) M. Proof. apply Hswf. Qed.
  Lemma rsf_nur : Nursery DD Θ St M (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma rsf_walk : ClaimsWalk DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma rsf_disj : ClaimsDisjoint DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma rsf_order : NodeOrder DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma rsf_cut : CursorCut DD Θ St M (ac_N Ω) (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma rsf_wo : WriteOnce St. Proof. apply Hwl. Qed.

  (** The destination's type and its pending membership, at the root's [Θ]
      and components ([ccb_facts]). *)
  Lemma rsf_ty : TyAt DD Θ ρ τ ∧ l ∈ ac_N Ω.
  Proof.
    destruct (ccb_facts t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
      as (_ & HT & _ & _ & _ & _ & _ & HlN & _). done.
  Qed.

  (** A tree's root cell is its conclusion's position at its input's root
      index, and is read. *)
  Lemma rsf_root_cell tr ρ' c τ' c' :
    vconcl tr = VJ ρ' c τ' c' → root_cell tr = MkAddr ρ' (cur_idx c) ∧ MkAddr ρ' (cur_idx c) ∈ reads tr.
  Proof.
    intros Hct.
    assert (Hp' : vi_pos (vt_inst tr) = ρ') by exact (f_equal vj_pos Hct).
    assert (Hi' : vi_i (vt_inst tr) = cur_idx c) by exact (f_equal (λ J, cur_idx (vj_in J)) Hct).
    assert (Hr : root_cell tr = MkAddr ρ' (cur_idx c)) by (unfold root_cell; by rewrite Hp', Hi').
    split; [done|]. rewrite <-Hr. exact (ReadAt_reads _ _ _ (root_read tr)).
  Qed.

  (** ** Item 2: the bound at [κ]'s own position *)

  Lemma rsf_root i CF fc κ iκ Lu cu τκ eu tu :
    MRes DD Θ M l (CMk i CF) → VWF DD (Sp i) ρ (CMk i CF) τ fc → PathOf DD τ [κ] →
    proj (CMk i CF) [κ] = Some iκ →
    MkLoc Lu (pos_extend ρ [κ]) ∈ ac_U Ω → MkLoc Lu (pos_extend ρ [κ]) ∈ ac_U ΩJ' →
    MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cu → TyAt DD Θ (pos_extend ρ [κ]) τκ →
    Valid DD St tu → vconcl tu = VJ (pos_extend ρ [κ]) cu τκ eu →
    (∃ b, root_at fc [κ] = Some b ∧ cur_idx eu ≤ b) →
    cur_idx eu ≤ cur_idx iκ.
  Proof.
    intros Hcl Hfc Hκ Hiκ HU HU' Hcu HTκ Hvt Hct (b & Hb & Heb).
    destruct (decide (cur_idx eu ≤ cur_idx iκ)) as [?|Hgt]; [done|exfalso].
    (* the reads of [C_J] cover [I = [c(κ), f(κ))], and [L_u] reads none of them *)
    assert (Hfree : ∀ n, cur_idx iκ ≤ n → n < b → MkAddr (pos_extend ρ [κ]) n ∉ reads tu).
    { intros n H1 H2 Hn.
      destruct (lem_ctor_advance_read t Θ G Ω e τ̂ Ω' Hv Hc St M HM rsf_cr rsf_nur rsf_walk pJ τs Ls Ls' ΘJ GJ ΩJ K
        l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ Hwf Hwl i CF Hcl τ fc [κ] n (cur_idx iκ) b Hfc (proj1 rsf_ty) Hκ
        ltac:(unfold root_at; by rewrite Hiκ) Hb H1 H2 ltac:(done))
        as (lc & clc & τlc & elc & tlc & _ & HlcU & HlcU' & _ & _ & _ & _ & Hread & _ & HXc & _ & _).
      assert (HXu : MemberReads DD Θ St M (MkLoc Lu (pos_extend ρ [κ])) (reads tu))
        by (exists cu, τκ, eu, tu; split_and!; done).
      assert (Hne : MkLoc Lu (pos_extend ρ [κ]) ≠ lc) by (intros Heq; apply HlcU'; rewrite <-Heq; exact HU').
      pose proof (rsf_disj _ _ _ _ HU HlcU Hne HXu HXc) as Hdisj.
      assert (Hin : MkAddr (pos_extend ρ [κ]) n ∈ reads tu ∩ reads tlc) by (apply elem_of_intersection; done).
      rewrite Hdisj in Hin. by apply not_elem_of_empty in Hin. }
    (* [w], [t_u]'s root cell, lies below [I] *)
    destruct (rsf_root_cell tu _ _ _ _ Hct) as [_ Hroot].
    pose proof (VWF_of_tree St tu Hvt) as Hvu. rewrite Hct in Hvu. simpl in Hvu.
    destruct (vwf_curle _ _ _ _ _ Hvu) as [_ Hwe].
    assert (Hwc : cur_idx cu < cur_idx iκ).
    { destruct (decide (cur_idx cu < cur_idx iκ)) as [?|Hge]; [done|exfalso].
      apply (Hfree (cur_idx cu)); [lia|lia|exact Hroot]. }
    (* then [c(κ)] is read by [t_u], and lies in [I] *)
    destruct (lem_deep_extent St tu (pos_extend ρ [κ]) cu τκ eu [] rsf_wo Hvt Hct (PathOf_nil _ _))
      as (i0 & e0 & Hi0 & He0 & _ & _ & H3 & _).
    rewrite root_at_nil in Hi0, He0. injection Hi0 as <-. injection He0 as <-.
    destruct (H3 (cur_idx iκ) ltac:(lia) ltac:(lia)) as [Heq|Hr]; [lia|].
    rewrite pos_extend_nil in Hr.
    exact (Hfree (cur_idx iκ) ltac:(lia) ltac:(lia) (ReadAt_reads _ _ _ Hr)).
  Qed.

  (** ** Item 3: the bound beneath [κ], at a read path *)

  Lemma rsf_below i CF fc κ iκ Lu cu τκ eu tu πe x :
    MRes DD Θ M l (CMk i CF) → VWF DD (Sp i) ρ (CMk i CF) τ fc → PathOf DD τ [κ] → TypeAt DD τ [κ] τκ →
    proj (CMk i CF) [κ] = Some iκ →
    MkLoc Lu (pos_extend ρ [κ]) ∈ ac_U Ω →
    MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cu → TyAt DD Θ (pos_extend ρ [κ]) τκ →
    Valid DD St tu → vconcl tu = VJ (pos_extend ρ [κ]) cu τκ eu →
    cur_idx eu ≤ cur_idx iκ → PathOf DD τκ πe → πe ≠ [] → ReadAt tu x πe →
    ∃ a b, root_at eu πe = Some a ∧ root_at iκ πe = Some b ∧ a ≤ b.
  Proof.
    intros Hcl Hfc Hκ HTyκ Hiκ HU Hcu HTκ Hvt Hct Hroot2 Hπe Hne Hx.
    pose proof (PathOf_app _ _ _ _ HTyκ Hπe) as Hπ2.
    destruct (root_at_of_IsCursor _ _ _ (proj1 (VWF_sorts _ _ _ _ _ Hfc)) Hπ2) as (k2 & Hk2).
    assert (Hk2' : root_at iκ πe = Some k2) by (rewrite root_at_app, Hiκ in Hk2; exact Hk2).
    destruct (rsf_root_cell tu _ _ _ _ Hct) as [Hrc Hroot].
    pose proof (VWF_of_tree St tu Hvt) as Hvu. rewrite Hct in Hvu. simpl in Hvu.
    destruct (vwf_curle _ _ _ _ _ Hvu) as [_ Hwe].
    assert (Hww : cur_idx cu ∈ written_at St (Below ρ [κ])).
    { apply written_at_spec. exact (reads_in_addrs St tu _ Hvt Hroot). }
    (* every read at [π_e] is below [c(κ.π_e)] *)
    assert (Hbound : ∀ n, ReadAt tu (MkAddr (pos_extend (pos_extend ρ [κ]) πe) n) πe → n < k2).
    { intros n Hn. destruct (decide (n < k2)) as [?|Hge]; [done|exfalso].
      pose proof (ReadAt_reads _ _ _ Hn) as Hnr.
      assert (Hnw : n ∈ written_at St (Below ρ ([κ] ++ πe))).
      { apply written_at_spec. unfold Below. rewrite <-pos_extend_app. exact (reads_in_addrs St tu _ Hvt Hnr). }
      (* swf:cursor-cut at the pending destination *)
      destruct (rsf_cut l (CMk i CF) τ [κ] πe (cur_idx iκ) k2 (cur_idx cu) n
        ltac:(apply elem_of_union_l; exact (proj2 rsf_ty)) ltac:(left; split; [exact (proj2 rsf_ty)|exact Hcl])
        (proj1 rsf_ty) Hκ Hπ2 ltac:(unfold root_at; by rewrite Hiκ) Hk2 Hww ltac:(lia) Hnw ltac:(lia))
        as (n1 & n2 & Hs1 & Hs2 & Hlt).
      (* swf:node-order at [L_u]'s root node: the reverse *)
      assert (Hneq : MkAddr (pos_extend (pos_extend ρ [κ]) πe) n ≠ root_cell tu).
      { rewrite Hrc. intros Heq. injection Heq as Heq _.
        apply (f_equal length) in Heq. rewrite !List.length_app in Heq. destruct πe; [done|simpl in Heq; lia]. }
      destruct (rsf_order _ cu τκ eu tu tu HU Hcu HTκ Hvt Hct ltac:(destruct tu; simpl; apply elem_of_list_here) _ Hnr Hneq)
        as (n0 & n' & Hs0 & Hs' & Hlt').
      change (Stamp St (root_cell tu) n0) in Hs0. rewrite Hrc in Hs0.
      rewrite (Stamp_unique _ _ _ _ rsf_wo Hs0 Hs1) in Hlt'.
      unfold Below in Hs2. rewrite <-pos_extend_app in Hs2.
      rewrite (Stamp_unique _ _ _ _ rsf_wo Hs' Hs2) in Hlt'. lia. }
    (* the interval [[M(L_u)(π_e), e_u(π_e))] is read throughout *)
    destruct (lem_deep_extent St tu (pos_extend ρ [κ]) cu τκ eu πe rsf_wo Hvt Hct Hπe)
      as (i0 & e0 & Hi0 & He0 & H1 & _ & H3 & H4).
    destruct (H1 x Hx) as (_ & Hx1 & Hx2).
    exists e0, k2. split_and!; [done|done|].
    destruct (decide (e0 ≤ k2)) as [?|Hgt]; [done|exfalso].
    destruct (H3 (e0 - 1) ltac:(lia) ltac:(lia)) as [Heq|Hr].
    - pose proof (Hbound i0 (H4 Hne ltac:(lia))). lia.
    - pose proof (Hbound (e0 - 1) Hr). lia.
  Qed.

  (** ** The lemma *)

  (** lem:ready-survivor-family. For a non-empty [π' ∈ paths(τ)] and
      [L_u^{R.π.π'}] in [J]'s input and output consumable-value sets: the
      destination's resolution [⟨i⟩CF] and lem:chain-walk's end [f] over
      [S⁺] exhibited and unique; (1) [π'] is one factored key [κ]; the
      field type [τ_κ], [M(L_u)], [L_u]'s traversal tree [t_u] over [S]
      (unique) and its end [e_u = EndOf(L_u)]; [i_κ = ⟨i⟩CF↓κ]; (2)
      [e_u(ε) ≤ i_κ(ε)]; (3) at every [π_e] of [τ_κ] where [t_u] reads a
      cell, [e_u(π_e) ≤ i_κ(π_e)]. *)
  Theorem lem_ready_survivor_family π' Lu :
    PathOf DD τ π' → π' ≠ [] →
    MkLoc Lu (pos_extend ρ π') ∈ ac_U Ω → MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
    ∃ i CF f κ K2 jj τs2 τκ cu eu tu iκ,
      MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
      π' = [κ] ∧ κ = MkKey K2 jj ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ ∧
      TypeAt DD τ [κ] τκ ∧ TyAt DD Θ (pos_extend ρ [κ]) τκ ∧
      MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cu ∧
      Valid DD St tu ∧ vconcl tu = VJ (pos_extend ρ [κ]) cu τκ eu ∧
      (∀ t' c0 τ0 e0, MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) c0 → TyAt DD Θ (pos_extend ρ [κ]) τ0 →
         Valid DD St t' → vconcl t' = VJ (pos_extend ρ [κ]) c0 τ0 e0 → t' = tu) ∧
      EndOf DD Θ St M (MkLoc Lu (pos_extend ρ [κ])) eu ∧
      proj (CMk i CF) [κ] = Some iκ ∧
      cur_idx eu ≤ cur_idx iκ ∧
      ∀ πe, PathOf DD τκ πe → (∃ x, ReadAt tu x πe) →
        ∃ a b, root_at eu πe = Some a ∧ root_at iκ πe = Some b ∧ a ≤ b.
  Proof.
    intros Hπ Hne HU HU'.
    destruct (chain_walk_dest t Θ Ω Hv St M HM rsf_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    destruct (lem_constructor_claim_below t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs
      Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 i CF π' Lu Hcl Hπ Hne HU)
      as ((K2 & jj & τs2 & -> & HK2 & Hj1 & Hj2) & τκ & cu & eu & fc & HTyκ & HTκ & Hcu & Hvu & Hfc & _ & Hb).
    destruct (chain_walk_append t Θ Ω Hv St M HM rsf_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ i CF Hwl Hcl)
      as (_ & _ & Hwl'' & _).
    assert (Hfuniq : ∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = fc)
      by (intros f' Hf'; exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf (proj2 Hwl'') Hf' Hfc)).
    destruct (IsCursor_proj _ _ _ _ (proj1 (VWF_sorts _ _ _ _ _ Hfc)) HTyκ) as (iκ & Hiκ & _).
    pose proof (TypeAt_PathOf _ _ _ HTyκ) as Hκ.
    apply VWF_iff_tree in Hvu as (tu & Hvt & Hct).
    assert (Hfb : ∃ b, root_at fc [MkKey K2 jj] = Some b ∧ cur_idx eu ≤ b).
    { destruct (Hb [] (PathOf_nil _ _)) as (a & b & Ha & Hb' & Hab).
      rewrite root_at_nil in Ha. injection Ha as <-. rewrite app_nil_r in Hb'. by exists b. }
    pose proof (rsf_root i CF fc _ iκ Lu cu τκ eu tu Hcl Hfc Hκ Hiκ HU HU' Hcu HTκ Hvt Hct Hfb) as Hroot2.
    exists i, CF, fc, (MkKey K2 jj), K2, jj, τs2, τκ, cu, eu, tu, iκ.
    split_and!; try done.
    - intros t' c0 τ0 e0 Hc0 HT0 Hv' Hc'.
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc0 Hcu), (TyAt_functional _ _ _ HT0 HTκ) in Hc'.
      exact (proj2 (lem_vwf_fun_functional St _ _ _ _ _ t' tu Hwf rsf_wo Hv' Hc' Hvt Hct)).
    - exists cu, τκ. split_and!; [exact Hcu|exact HTκ|]. pose proof (VWF_of_tree St tu Hvt) as H.
      rewrite Hct in H. exact H.
    - intros πe Hπe (x & Hx). destruct (decide (πe = [])) as [->|Hne'].
      + exists (cur_idx eu), (cur_idx iκ). rewrite !root_at_nil. done.
      + exact (rsf_below i CF fc _ iκ Lu cu τκ eu tu πe x Hcl Hfc Hκ HTyκ Hiκ HU Hcu HTκ Hvt Hct Hroot2 Hπe Hne' Hx).
  Qed.

  (** The same at every witness: every resolution [c] of [l], every
      [EndOf(L_u)] [e'], and every valid tree over [S] from [M(L_u)] at a
      type of [L_u]'s position (each is the exhibited one, by resolution,
      [TyAt] and lem:vwf-fun (1) being functional). *)
  Corollary ready_survivor_family_all π' Lu :
    PathOf DD τ π' → π' ≠ [] →
    MkLoc Lu (pos_extend ρ π') ∈ ac_U Ω → MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
    ∃ κ K2 jj τs2, π' = [κ] ∧ κ = MkKey K2 jj ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ ∧
      ∀ c e' iκ, MRes DD Θ M l c → EndOf DD Θ St M (MkLoc Lu (pos_extend ρ [κ])) e' → proj c [κ] = Some iκ →
        cur_idx e' ≤ cur_idx iκ ∧
        ∀ t' c0 τ0 e0, MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) c0 → TyAt DD Θ (pos_extend ρ [κ]) τ0 →
          Valid DD St t' → vconcl t' = VJ (pos_extend ρ [κ]) c0 τ0 e0 →
          ∀ πe, PathOf DD τ0 πe → (∃ x, ReadAt t' x πe) →
            ∃ a b, root_at e' πe = Some a ∧ root_at iκ πe = Some b ∧ a ≤ b.
  Proof.
    intros Hπ Hne HU HU'.
    destruct (lem_ready_survivor_family π' Lu Hπ Hne HU HU')
      as (i & CF & f & κ & K2 & jj & τs2 & τκ & cu & eu & tu & iκ & Hcl & Hcuniq & _ & _ & Hπ' & Hκ & HK2 & Hj1
        & Hj2 & _ & HTκ & _ & _ & _ & Htuniq & Heu & Hiκ & Hroot2 & Hbelow).
    exists κ, K2, jj, τs2. split_and!; try done.
    intros c e' iκ' Hc' He' Hiκ'.
    rewrite (Hcuniq c Hc'), Hiκ in Hiκ'. injection Hiκ' as <-.
    rewrite (EndOf_functional _ _ _ _ _ Hwf (proj2 HM) He' Heu).
    split; [exact Hroot2|].
    intros t' c0 τ0 e0 Hc0 HT0 Hv' Hct' πe Hπe Hr.
    pose proof (Htuniq t' c0 τ0 e0 Hc0 HT0 Hv' Hct') as ->.
    rewrite (TyAt_functional _ _ _ HT0 HTκ) in Hπe.
    exact (Hbelow πe Hπe Hr).
  Qed.
End rsf.
