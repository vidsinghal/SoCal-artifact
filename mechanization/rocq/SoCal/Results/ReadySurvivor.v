(** * lem:ready-survivor: constructor bound for retained consumable values

    The Rocq counterpart of Lean's [lem_ready_survivor] and
    [lem_ready_survivor_cursors] ([Results/ReadySurvivor.lean]).

    The setting is lem:chain-walk's, as in [Results/CtorAdvanceRead.v]: an
    expression derivation [D] at [Θ], [M] of its sort ([MWF]), clauses
    swf:constraints, swf:nursery and swf:claims-walk at [D]'s own input
    components, and a T-DataConstructor node [J] of [D], at address [pJ],
    whose input components are [D]'s ([HCJ], [HAJ] pointwise, [HNJ],
    [HUJ]); [J]'s [Θ_J] is not assumed equal to [Θ] (lem:chain-walk reads
    it at the destination's region, [cw_theta]). Besides: [⊢data], [S] a
    write log at [AllocPos M], swf:claims-disjoint and swf:member-front at
    [D]'s input. No configuration well-formedness, preservation result,
    frontier totality or post-state invariant is assumed. [d] is the root
    index [i] of [M(L^ρ) = ⟨i⟩ CF], which is exhibited (swf:nursery at
    [J]'s own [L^ρ ∈ N] premise), not assumed. The end of [L_u] is read
    over the original [S].

    - [rs_entry]: at [E = A(ρ)] (the rule's own entry premise), the
      constructor's unique end [fc] over [S⁺ = S · (ρ[i], K)], and the two
      shapes. [p = 0]: [E = L_m^ρ ∈ N], [Front E = M(E) = d_m] (def:front's
      second case) whose root index is [i] (the factored advances leave the
      root alone; read off lem:vwf-inv with the tag and field vector
      unique), and [fc = tagNext(d_m)]. [p > 0]: [E = L'^ρ_{p-1} ∈ U],
      [E ∉ N], [Front E = fc] (def:front's first case and lem:vwf-fun (1),
      inside [entry_front_cases]), and [M(E)] has a traversal over [S] at
      [τ] ending at [fc].
    - [rs_front_bound] (B): swf:member-front's universal clause at [ε],
      with [MemBoundary = EndOf] for a consumable member: [e_u ≤ Front E].
    - [rs_bound_p0] (C): where [p = 0], [e_u ≤ i] from B alone; neither
      swf:claims-disjoint nor [L_u ∈ U'] is read.
    - [rs_bound] (A and D): [d < y] (lem:vwf-interval on [L_u]'s own
      traversal, [ρ[i]] unwritten by swf:nursery), then lem:ctor-advance-read
      at [π_x = ε], [n = y] gives a member [L_c ∈ C_J] whose read set over
      [S] holds [ρ[y]], the cell [L_u]'s own root tag premise reads; [L_u ∈
      U'] and [L_c ∉ U'] make them distinct members, and
      swf:claims-disjoint is contradicted. Uniform in [p > 0].
    - [lem_ready_survivor_core]: the lemma at the node, with both cursors
      exhibited and unique, and the universal form over every resolution
      of [L^ρ] and every [EndOf(L_u)].
    - [lem_ready_survivor_p0]: the [p = 0] instance without
      swf:claims-disjoint and without [L_u ∈ U'].
    - [rs_entry_m0_p0]: where [m = 0] and [p = 0] (in particular for a
      nullary constructor) the entry is the destination itself.
    - [lem_ready_survivor]: the source's hypotheses exactly.
    - [lem_ready_survivor_root]: Lean's form, [J] the root of a valid
      derivation ([D = J]).

    Deviations and unused hypotheses.
    - Step A reads [d < y] off lem:vwf-interval ([vwf_written]) on [L_u]'s
      own traversal; the TeX reads lem:vwf-forward and lem:deep-extent
      item 2. Both put [[y, e_u)] in [dom S(ρ)].
    - B reads swf:member-front's universal clause only: its existence
      conjunct is not needed, the boundary [EndOf(L_u)] coming from
      swf:claims-walk and the frontier of [E] from lem:chain-walk
      ([entry_front_cases]). No frontier totality is assumed.
    - In D the TeX identifies [Front E] with [f_p] through lem:vwf-fun (1)
      on the [p]-th self-recursive premise; [entry_front_cases] does the
      same identification, at the constructor's end [fc = f_p].
    - [m = 0] does not enter the argument: in C the thread is then the
      identity and [d_m = d_0 = M(L^ρ)]; D never reads [m].
    - The sort of [D]'s input allocation environment ([AOfSort]) is a
      hypothesis of [lem_ready_survivor], as the source states it, and is
      not used; [args] is the label's only. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs
  Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta Deriv Typing Alloc Results.Alloc StoreWF
  Results.ReadAddress Results.ChainWalk Results.DCStep Results.Inversion Results.CtorAdvanceRead.

Section rs.
  Context {DD : Decls} {FD : list FunDecl}.
  (** The derivation [D] and the runtime state (lem:chain-walk's). *)
  Context (D : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (HvD : TValid DD FD D) (HcD : tconcl D = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M)
    (Hcr : CReal DD Θ St (tc_C G) M) (Hnur : Nursery DD Θ St M (ac_N Ω)) (Hwalk : ClaimsWalk DD Θ St M (ac_U Ω)).
  (** The T-DataConstructor node [J] at [pJ], its inputs [D]'s. *)
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (t : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at D pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) t ΩJ'))))
    (HCJ : tc_C GJ = tc_C G) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω).
  (** [⊢data], the write log, swf:claims-disjoint and swf:member-front. *)
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St).
  Context (Hdis : ClaimsDisjoint DD Θ St M (ac_U Ω)) (Hmf : MemberFront DD Θ St (ac_A Ω) M (ac_N Ω) (ac_U Ω)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).
  Local Notation m := (num_factored τs (lty_ty t)).
  Local Notation p := (length τs - num_factored τs (lty_ty t)).
  Local Notation Sp i := (snoc St (MkAddr (loc_pos l) i) K).

  (** The allocation entry [E = A(ρ)], the constructor's end over [S⁺],
      and the frontier of [E] in each shape. *)
  Lemma rs_entry i CF :
    MRes DD Θ M l (CMk i CF) →
    ∃ E fc, ObsAt DD Θ (ac_A Ω) ρ (OLoc E) ∧ VWF DD (Sp i) ρ (CMk i CF) τ fc ∧
      (∀ fc', VWF DD (Sp i) ρ (CMk i CF) τ fc' → fc' = fc) ∧
      (p = 0 → ∃ dm, E ∈ ac_N Ω ∧ MRes DD Θ M E dm ∧ cur_idx dm = i ∧ fc = tag_next dm ∧
         ∀ cf, Front DD Θ St M (ac_N Ω) E cf ↔ cf = dm) ∧
      (0 < p → E ∉ ac_N Ω ∧ E ∈ ac_U Ω ∧ (∀ cf, Front DD Θ St M (ac_N Ω) E cf ↔ cf = fc) ∧
         ∃ cE, MRes DD Θ M E cE ∧ VWF DD St ρ cE τ fc).
  Proof.
    intros Hc.
    destruct (entry_front_entry D Θ G Ω e τ̂ Ω' HvD HcD St M Hnur pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ'
      HJ HCJ HAJ HNJ HUJ) as [E HE].
    destruct (entry_front_cases D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ'
      HJ HCJ HAJ HNJ HUJ i CF E Hwf Hwl Hc HE) as (fc & Hv & Huniq & (cf0 & Hcf0) & H0 & Hp).
    destruct (cw_facts D Θ G Ω e τ̂ Ω' HvD HcD St M Hnur pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ HCJ HAJ HNJ HUJ)
      as (HK & HT & _ & _ & _ & _ & _ & _ & _ & HAp & _ & HLsU).
    destruct (chain_walk_append D Θ Ω HvD St M HM Hnur pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ HNJ i CF Hwl Hc)
      as (_ & _ & Hwl' & _ & _ & Htag).
    exists E, fc. split_and!; [exact HE|exact Hv|exact Huniq| |].
    - (* C: [E = L_m^ρ], pending; [d_m] keeps the root index [i] *)
      intros Hp0. destruct (H0 Hp0) as (dm & Hdm & HEN & Hfc & Hfr).
      assert (Hwo : WriteOnce (Sp i)) by apply Hwl'.
      destruct (lem_vwf_inv _ _ _ _ _ _ Hwf Hwo Hv)
        as (_ & K' & τs' & d & g & f & _ & HtagU & _ & HKU & _ & _ & Hidx & Hf0 & _ & Hout).
      assert (K' = K) as -> by (symmetry; exact (HtagU K Htag)).
      assert (τs' = τs) as -> by (symmetry; exact (HKU τs HK)).
      rewrite Hp0 in Hout. destruct (Hidx _ (le_n _)) as [Hdi _].
      exists dm. split_and!; [exact HEN|exact Hdm| |exact Hfc|].
      + assert (E1 : cur_idx fc = cur_idx (d m) + 1) by (by rewrite Hout, Hf0, tag_next_idx).
        rewrite Hfc, tag_next_idx in E1. lia.
      + intros cf. split; [apply Hfr|intros ->; by apply Front_pending].
    - (* D: [E = L'^ρ_{p-1}], consumable; its frontier is the constructor's end *)
      intros Hp'. destruct (Hp Hp') as [HEN Hfr].
      destruct (HAp ltac:(lia)) as (a & Ha & Ho).
      assert (E = MkLoc a ρ) as -> by (by injection (Observe_functional _ _ _ _ _ HE Ho)).
      pose proof (HLsU _ _ Ha) as HEU.
      assert (Hfc : Front DD Θ St M (ac_N Ω) (MkLoc a ρ) fc) by (rewrite <-(Hfr cf0 Hcf0); exact Hcf0).
      split_and!; [exact HEN|exact HEU| |].
      + intros cf. split; [apply Hfr|intros ->; exact Hfc].
      + destruct Hfc as (c0 & Hc0 & [(_ & τ' & HT' & Hv')|([HN'|[_ Hno]] & _)]).
        * exists c0. split; [exact Hc0|]. cbn [loc_pos] in HT', Hv'. by rewrite <-(TyAt_functional _ _ _ HT' HT).
        * by destruct HEN.
        * exfalso. destruct (Hwalk _ HEU) as (c1 & Hc1 & _ & τ1 & c1' & HT1 & Hv1). apply Hno. exists τ1, c1'.
          by rewrite <-(MRes_functional _ _ _ _ (proj2 HM) Hc1 Hc0).
  Qed.

  (** B: swf:member-front at [ε], the boundary of a consumable member being
      its [EndOf]: [e_u ≤ Front(E)(ε)]. *)
  Lemma rs_front_bound E lu cu τu eu cf :
    ObsAt DD Θ (ac_A Ω) ρ (OLoc E) → loc_pos lu = ρ → lu ∈ ac_U Ω →
    MRes DD Θ M lu cu → TyAt DD Θ ρ τu → VWF DD St ρ cu τu eu → Front DD Θ St M (ac_N Ω) E cf →
    cur_idx eu ≤ cur_idx cf.
  Proof.
    intros HE Hlu HU Hcu HTu Hvu Hcf.
    assert (Hρ : loc_pos lu = MkPos (pos_region ρ) (pos_path ρ)) by (rewrite Hlu; by destruct (loc_pos l)).
    destruct (Hmf (pos_region ρ) (pos_path ρ) E lu HE ltac:(by apply elem_of_union_r) Hρ ltac:(by exists cu))
      as [_ Hall].
    assert (Hb : MemBoundary DD Θ St M (ac_N Ω) (ac_U Ω) lu eu).
    { right. split; [exact HU|]. exists cu, τu. by rewrite Hlu. }
    destruct (Hall eu cf τu [] Hb Hcf ltac:(by rewrite <-Hρ, Hlu) ltac:(constructor)) as (kb & kf & Hkb & Hkf & Hle).
    rewrite root_at_nil in Hkb, Hkf. injection Hkb as <-. injection Hkf as <-. exact Hle.
  Qed.

  (** C, [p = 0]: [Front(E) = M(E) = d_m] of root index [i]. *)
  Lemma rs_bound_p0 i CF lu cu τu eu :
    MRes DD Θ M l (CMk i CF) → p = 0 → loc_pos lu = ρ → lu ∈ ac_U Ω →
    MRes DD Θ M lu cu → TyAt DD Θ ρ τu → VWF DD St ρ cu τu eu → cur_idx eu ≤ i.
  Proof.
    intros Hc Hp0 Hlu HU Hcu HTu Hvu.
    destruct (rs_entry i CF Hc) as (E & fc & HE & _ & _ & H0 & _).
    destruct (H0 Hp0) as (dm & _ & _ & Hdi & _ & Hfr).
    rewrite <-Hdi. exact (rs_front_bound E lu cu τu eu dm HE Hlu HU Hcu HTu Hvu (proj2 (Hfr dm) eq_refl)).
  Qed.

  (** lem:ready-survivor at a retained [L_u ∈ U ∩ U'], its traversal over
      [S] given: C where [p = 0]; A and D where [p > 0]. *)
  Lemma rs_bound i CF lu cu τu eu :
    MRes DD Θ M l (CMk i CF) → loc_pos lu = ρ → lu ∈ ac_U Ω → lu ∈ ac_U ΩJ' →
    MRes DD Θ M lu cu → TyAt DD Θ ρ τu → VWF DD St ρ cu τu eu → cur_idx eu ≤ i.
  Proof.
    intros Hc Hlu HU HU' Hcu HTu Hvu.
    destruct (decide (cur_idx eu ≤ i)) as [?|Hlt]; [done|exfalso].
    destruct (decide (p = 0)) as [Hp0|Hp0].
    { apply Hlt. exact (rs_bound_p0 i CF lu cu τu eu Hc Hp0 Hlu HU Hcu HTu Hvu). }
    destruct (rs_entry i CF Hc) as (E & fc & HE & Hv & _ & _ & Hpos).
    destruct (Hpos ltac:(lia)) as (_ & _ & Hfr & _).
    pose proof (rs_front_bound E lu cu τu eu fc HE Hlu HU Hcu HTu Hvu (proj2 (Hfr fc) eq_refl)) as Hle.
    destruct (car_cw D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ'
      HJ HCJ HAJ HNJ HUJ Hwl i CF Hc) as (HT & Hun & _).
    destruct (vwf_curle _ _ _ _ _ Hvu) as [_ Hyu].
    (* A: [d < y], [ρ[i]] being unwritten in [S] and [[y, e_u)] written *)
    assert (Hy : i < cur_idx cu).
    { destruct (decide (i < cur_idx cu)) as [?|Hge]; [done|exfalso].
      apply Hun. apply (vwf_written _ _ _ _ _ Hvu); lia. }
    (* D: a [C_J] member reads [ρ[y]] over [S] *)
    destruct (lem_ctor_advance_read D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l args
      t ΩJ' HJ HCJ HAJ HNJ HUJ Hwf Hwl i CF Hc τ fc [] (cur_idx cu) i (cur_idx fc) Hv HT ltac:(constructor)
      (root_at_nil _) (root_at_nil _) ltac:(lia) ltac:(lia) ltac:(intros _; lia))
      as (lc & clc & τlc & elc & tlc & _ & HlcU & HlcU' & _ & _ & _ & _ & Hread & _ & HXc & _ & _).
    rewrite pos_extend_nil in Hread.
    (* so does [L_u]'s own root tag premise *)
    apply VWF_iff_tree in Hvu as (tu & Hvt & Hkt).
    assert (HXu : MemberReads DD Θ St M lu (reads tu)) by (exists cu, τu, eu, tu; by rewrite Hlu).
    assert (Hroot : MkAddr ρ (cur_idx cu) ∈ reads tu).
    { assert (Hp' : vi_pos (vt_inst tu) = ρ) by exact (f_equal vj_pos Hkt).
      assert (Hi' : vi_i (vt_inst tu) = cur_idx cu) by exact (f_equal (λ J, cur_idx (vj_in J)) Hkt).
      pose proof (ReadAt_reads _ _ _ (root_read tu)) as H. unfold root_cell in H. by rewrite Hp', Hi' in H. }
    (* two distinct members of [U] sharing a read *)
    assert (Hne : lu ≠ lc) by (intros ->; exact (HlcU' HU')).
    pose proof (Hdis lu lc (reads tu) (reads tlc) HU HlcU Hne HXu HXc) as Hdisj.
    assert (Hin : MkAddr ρ (cur_idx cu) ∈ reads tu ∩ reads tlc) by (apply elem_of_intersection; split; done).
    rewrite Hdisj in Hin. by apply not_elem_of_empty in Hin.
  Qed.

  (** lem:ready-survivor. For [L_u^ρ] in [J]'s input and output
      consumable-value sets: [M(L^ρ) = ⟨i⟩ CF] (unique), [L_u]'s traversal
      over [S] from [M(L_u)] at the type of [ρ] ending at [EndOf(L_u)]
      (unique), and the root index of [EndOf(L_u)] at most [i]; the same
      at every resolution of [L^ρ] and every [EndOf(L_u)]. *)
  Theorem lem_ready_survivor_core lu :
    loc_pos lu = ρ → lu ∈ ac_U ΩJ → lu ∈ ac_U ΩJ' →
    ∃ i CF cu τu eu,
      MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      MRes DD Θ M lu cu ∧ TyAt DD Θ ρ τu ∧ VWF DD St ρ cu τu eu ∧
      EndOf DD Θ St M lu eu ∧ (∀ ce, EndOf DD Θ St M lu ce → ce = eu) ∧
      cur_idx eu ≤ i ∧
      (∀ c ce, MRes DD Θ M l c → EndOf DD Θ St M lu ce → cur_idx ce ≤ cur_idx c).
  Proof.
    intros Hlu HU HU'. rewrite HUJ in HU.
    destruct (chain_walk_dest D Θ Ω HvD St M HM Hnur pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ HNJ)
      as (i & CF & Hc & Hcuniq & _).
    destruct (Hwalk lu HU) as (cu & Hcu & _ & τu & eu & HTu & Hvu). rewrite Hlu in HTu, Hvu.
    assert (He : EndOf DD Θ St M lu eu) by (exists cu, τu; by rewrite Hlu).
    pose proof (rs_bound i CF lu cu τu eu Hc Hlu HU HU' Hcu HTu Hvu) as Hb.
    exists i, CF, cu, τu, eu. split_and!; [exact Hc|exact Hcuniq|exact Hcu|exact HTu|exact Hvu|exact He| |exact Hb|].
    - intros ce Hce. exact (EndOf_functional _ _ _ _ _ Hwf (proj2 HM) Hce He).
    - intros c ce Hc' Hce. rewrite (Hcuniq c Hc'), (EndOf_functional _ _ _ _ _ Hwf (proj2 HM) Hce He). exact Hb.
  Qed.

  (** ** Degenerate shapes *)

  (** [p = 0]: the bound holds at every [L_u^ρ] of [J]'s input [U], read
      from swf:member-front alone (no swf:claims-disjoint, no [L_u ∈ U']). *)
  Corollary lem_ready_survivor_p0 lu :
    p = 0 → loc_pos lu = ρ → lu ∈ ac_U ΩJ →
    ∀ c ce, MRes DD Θ M l c → EndOf DD Θ St M lu ce → cur_idx ce ≤ cur_idx c.
  Proof.
    intros Hp0 Hlu HU c ce Hc' (cu & τu & Hcu & HTu & Hvu). rewrite HUJ in HU. rewrite Hlu in HTu, Hvu.
    destruct (chain_walk_dest D Θ Ω HvD St M HM Hnur pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ HNJ)
      as (i & CF & Hc & Hcuniq & _).
    rewrite (Hcuniq c Hc'). exact (rs_bound_p0 i CF lu cu τu ce Hc Hp0 Hlu HU Hcu HTu Hvu).
  Qed.

  (** [m = 0] and [p = 0] (a nullary constructor among them): the entry
      at [ρ] is the destination [L^ρ] itself. *)
  Lemma rs_entry_m0_p0 : m = 0 → p = 0 → ObsAt DD Θ (ac_A Ω) ρ (OLoc l).
  Proof.
    intros Hm0 Hp0.
    destruct (cw_facts D Θ G Ω e τ̂ Ω' HvD HcD St M Hnur pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ HCJ HAJ HNJ HUJ)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA0 & _).
    destruct (HA0 Hp0) as (a & Ha & Ho & _). rewrite Hm0 in Ha. injection Ha as <-. by rewrite cw_loc_eta in Ho.
  Qed.
End rs.

(** ** The source's statement *)

(** lem:ready-survivor with the source's hypotheses: [⊢data], the write
    log, the valid derivation [D] and its conclusion, [D]'s input
    allocation environment and [M] of their sorts, swf:constraints,
    swf:nursery, swf:claims-walk, swf:claims-disjoint and swf:member-front
    at [D]'s input, and the T-DataConstructor node [J] with [D]'s input
    environments. The sort of [A] is not used. *)
Theorem lem_ready_survivor {DD : Decls} {FD : list FunDecl} (D : rtree TLabel) Θ G Ω e τ̂ Ω' St M
    pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' lu :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD D → tconcl D = JExp (MkEJ Θ G Ω e τ̂ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  CReal DD Θ St (tc_C G) M → Nursery DD Θ St M (ac_N Ω) → ClaimsWalk DD Θ St M (ac_U Ω) →
  ClaimsDisjoint DD Θ St M (ac_U Ω) → MemberFront DD Θ St (ac_A Ω) M (ac_N Ω) (ac_U Ω) →
  label_at D pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) t ΩJ'))) →
  tc_C GJ = tc_C G → AEnvEq (ac_A ΩJ) (ac_A Ω) → ac_N ΩJ = ac_N Ω → ac_U ΩJ = ac_U Ω →
  loc_pos lu = loc_pos l → lu ∈ ac_U ΩJ → lu ∈ ac_U ΩJ' →
  ∃ i CF cu τu eu,
    MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
    MRes DD Θ M lu cu ∧ TyAt DD Θ (loc_pos l) τu ∧ VWF DD St (loc_pos l) cu τu eu ∧
    EndOf DD Θ St M lu eu ∧ (∀ ce, EndOf DD Θ St M lu ce → ce = eu) ∧
    cur_idx eu ≤ i ∧
    (∀ c ce, MRes DD Θ M l c → EndOf DD Θ St M lu ce → cur_idx ce ≤ cur_idx c).
Proof.
  intros Hwf Hwl HvD HcD _ HM Hcr Hnur Hwalk Hdis Hmf HJ HCJ HAJ HNJ HUJ.
  exact (lem_ready_survivor_core D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ'
    HJ HCJ HAJ HNJ HUJ Hwf Hwl Hdis Hmf lu).
Qed.

(** ** [D = J]: Lean's form *)

(** [J] the root of a valid derivation at [Θ]; [⊢data], [M] of its sort,
    [S] a write log at [AllocPos M], swf:constraints, swf:nursery,
    swf:claims-walk, swf:claims-disjoint and swf:member-front at [J]'s
    input components; [L_u^ρ ∈ U ∩ U']. *)
Theorem lem_ready_survivor_root {DD : Decls} {FD : list FunDecl} (tr : rtree TLabel) Θ G Ω K l vs τ̂ Ω' St M lu :
  TValid DD FD tr → tconcl tr = JExp (MkEJ Θ G Ω (EData K l vs) τ̂ Ω') →
  WfDecl DD → MWF DD Θ M → WLog (AllocPos DD Θ M) St →
  CReal DD Θ St (tc_C G) M → Nursery DD Θ St M (ac_N Ω) → ClaimsWalk DD Θ St M (ac_U Ω) →
  ClaimsDisjoint DD Θ St M (ac_U Ω) → MemberFront DD Θ St (ac_A Ω) M (ac_N Ω) (ac_U Ω) →
  loc_pos lu = loc_pos l → lu ∈ ac_U Ω → lu ∈ ac_U Ω' →
  ∀ c ce, MRes DD Θ M l c → EndOf DD Θ St M lu ce → cur_idx ce ≤ cur_idx c.
Proof.
  intros Hv Hct Hwf HM Hwl Hcr Hnur Hwalk Hdis Hmf Hlu HU HU'.
  destruct (tinv_data tr Θ G Ω K l vs τ̂ Ω' Hv Hct) as (τs & Ls & Ls' & ks & -> & _).
  destruct (lem_ready_survivor_core _ Θ G Ω (EData K l vs) τ̂ Ω' Hv Hct St M HM Hcr Hnur Hwalk [] τs Ls Ls' Θ G Ω
    K l vs τ̂ Ω' eq_refl eq_refl (AEnvEq_of_eq _ _ eq_refl) eq_refl eq_refl Hwf Hwl Hdis Hmf lu Hlu HU HU')
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hall).
  exact Hall.
Qed.
