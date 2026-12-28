(** * lem:preservation-le: the continuation's T-App value restriction and the continuation carry

    lem:weaken-c's value restriction at the continuation: no entry the
    inner package adds over the let's [C] names, as its predecessor, a
    location at a non-root position of the output family of a T-App of
    [e₂] (lem-preservation-le.proof.tex, "Its value restriction …"; the
    production predicate [TAppNoPred DD C'' C D₂], SoCal.Results.LEKeyRestrict).
    Lean: [le_value_ok], [lem_preservation_le_cv] ([Results/LEValue.lean]).

    - [le_value_root] (the step-level restriction, Lean [le_value_ok]): at
      [PresHyps] for the actual T-Let [let x : t₁ = E'[r] in e₂] (general
      rooted: arbitrary [Γ], [Q], [p], [E_out]; no configuration
      well-formedness), for the contracted [r = letloc L^ρ = le in e₀], at
      every T-App of the continuation ([1 :: a] in [D_step]) and every valid
      non-empty path [π_c] of its output type, [le]'s predecessor is not
      [L_out^{ρ_out.π_c}]. A [start] names none. An advancing form's
      predecessor stands at [ρ] (the typing rule), so it would be
      [L_out^ρ] with [ρ = ρ_out.π_c] ([pos_path ρ ≠ []]). At D_root
      ([Results.LEValueRoot]): the call ([le_call_root]) and the redex
      ([le_redex_root]) are actual nodes, the redex subtree flows to the
      call ([le_first_before_second]), and [L_out] is bound by no [letloc]
      ([le_out_free]). The site lemmas ([Results.LEValueSite]) give a
      T-DataConstructor whose destination is pending at the root input:
      Advance-Field at [ρ] inside the redex's continuation (hence before the
      call), Advance-Tags at [ρ] comparable with the call, After at [ρ] or
      at the immediate parent [ρ = ρ'.κ] with destination atom [L_out]
      ([ρ' = ρ_out.(removelast π_c)], [pos_extend_eq_snoc]). [le_close]
      ([SoCal.Results.LEValueAscent]) refutes each, with [π_v := π_c] or
      [removelast π_c].
      Root store data come from [PresHyps] only: [WfDecl] ([ph_wf]),
      [WLog] ([ph_inv]), [MWF] ([ph_msort]), the root sort ([ph_root]),
      root store well-formedness, the subject singly bound and the root
      output's [U] at [ε] ([rooted_node], via [le_root_data]).
    - [le_linked_new_key]: factored from [le_carry_linked]'s proof — every
      key [C''] adds over [C] is [sd_bound sd], the contracted [letloc]'s
      own entry ([rpa_cenv_new] with [sd_ren_fix]: the redex's freshness
      against the let's [C]; [step_meta_bound]).
    - [le_tapp_nopred]: the production predicate on the actual continuation,
      every contraction covered: a step recording no entry adds no key, so
      the predicate is vacuous by the step's own metadata; a [letloc] step's
      one added entry is refused by [le_value_root].
    - [le_carry_rooted]: [le_carry_linked]'s conclusion without its
      [TAppNoPred] premise, discharged by [le_tapp_nopred]; [WfDecl],
      validity, clause-completeness, the subject singly bound and
      [Grounded] read from [PresHyps]. The inner package and [StepMeta] are
      explicit premises; no let package is assumed.

    The caveats of [SoCal.Results.LELinked] stand here: [Q'] is any set
    (the [le_Q] restriction is one instance; it is not fixed here), and
    the inner package's reduct [e₁''] and [D''] are linked to the step
    only through its step data and the shared [Θ''], [S''], [M''];
    [lem_preservation_le] takes [e₁'' = E'[r'']] as a premise (used by
    [le_link_inner]), and [lem_preservation_core] meets it by instantiating
    [e₁''] with [E'[r'']]. Allocation reconciliation, the restoration
    of [Q'], allocation transport and the let package are in later
    modules, assembled as [lem_preservation_le] ([SoCal.Results.LEOuter]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Prepare
  Results.Prepare Dynamic Results.Dynamic Package Traces Results.Traces Resolve StoreWF Results.StoreWF Chains
  Flow Results.Flow Results.ClaimFlow Results.Weaken Results.Restriction Results.Descent Results.Rooted
  Results.PreservationLV Results.LEScope Results.LECarry Results.LEKeyRestrict Results.StepMeta Results.LELinked
  Results.CallDisjoint Results.RootAtom Results.ClaimDescends Results.CallOutputStable Results.LEValueAscent Results.LEValueSite
  Results.LEValueRoot.

(** A T-DataConstructor node has boundaries. *)
Lemma DestAt_HasBnd {DD : Decls} {FD : list FunDecl} t c d : TValid DD FD t → DestAt (DD := DD) t c d → HasBnd t c.
Proof.
  intros Hv (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & Hl & _).
  apply (HasBnd_nonval t c _ _ Hv Hl eq_refl). intros v Hve. simpl in Hve. discriminate.
Qed.

(** ** The step-level value restriction *)

Section le_value.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {x : Var} {t1 : LTy} {E' : Ctx} {r e2 : Expr} {τ : LTy} {Ωo : AlCtx}
    {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 (fill E' r) e2) τ Ωo Ntgt Utgt).

  Theorem le_value_root L ρ le e0 : r = ELetLoc (MkLoc L ρ) le e0 →
    ∀ a ts xs ef ΘK GK ΩK f locs args τo ΩK',
      label_at Dstep (1 :: a) = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK'))) →
      ∀ πc, PathOf DD (lty_ty τo) πc → πc ≠ [] →
        le_source le ≠ Some (MkLoc (loc_atom (lty_loc τo)) (pos_extend (loc_pos (lty_loc τo)) πc)).
  Proof.
    intros Hr a ts xs ef ΘK GK ΩK f locs args τo ΩK' HK πc _ Hne Hsrc.
    (* D_root's data, from the rooted hypotheses only *)
    destruct (le_root_data H) as (Ωr & τr & Ωr' & Ω0 & Ω0' & Hc & Hv & Hcc & Hsb & Hout & Hsort & Hswf & _).
    pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsc.
    pose proof (ph_wf H) as Hwf.
    destruct (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & _).
    pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HM.
    (* the call and the redex in D_root, the order, the free output atom *)
    destruct (le_call_root H a ts xs ef ΘK GK ΩK f locs args τo ΩK' HK) as (_ & _ & _ & _ & _ & Happ & HbK).
    destruct (le_redex_root H) as (kR & ΩR & τR & ΩR' & _ & HvR & HcR & HlR).
    pose proof (le_out_free H a L ρ le e0 (lty_loc τo) _ Hr Hsrc Happ) as Hfree.
    pose proof (le_first_before_second H a HbK) as Hord.
    rewrite Hr in HcR.
    (* the predecessor stands at the key's position: ρ = ρ_out.π_c, off the empty path *)
    pose proof (letloc_source_pos kR Θ G ΩR (MkLoc L ρ) le e0 τR ΩR' _ HvR HcR Hsrc) as Hpos. cbn [loc_pos] in Hpos.
    subst ρ.
    assert (Hρ : pos_path (pos_extend (loc_pos (lty_loc τo)) πc) ≠ []).
    { unfold pos_extend. simpl. intros Hp. apply app_eq_nil in Hp as [_ ?]. done. }
    assert (HpR : (p ++ [0]) `prefix_of` (p ++ 0 :: ctx_addr E')) by (exists (ctx_addr E'); by rewrite <-app_assoc).
    pose proof (λ p0 a0 πv, le_close (DD := DD) (FD := FD) Droot Θ G Ωr _ τr Ωr' S M (b_atom b) (b_reg b)
      (p ++ 1 :: a) (lty_loc τo) p0 a0 πv Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout Happ Hfree) as Hclose.
    destruct le as [R0 τ0|l' K|[τ' l']|l' K j t0]; simpl in Hsrc; [discriminate| | |]; injection Hsrc as ->.
    - (* Advance-Tags *)
      assert (Hsub : ∀ bb, BndIn Droot bb → (p ++ 0 :: ctx_addr E') `prefix_of` b_addr bb →
        Flow Droot bb (MkBnd (p ++ 1 :: a) SIn)).
      { intros bb Hbb Hpre. apply Hord; [done|]. etrans; [exact HpR|exact Hpre]. }
      destruct (le_site_tags Droot Θ G Ωr _ τr Ωr' Hv Hcc Hc Hsc (p ++ 0 :: ctx_addr E') (rlabel kR) Θ G ΩR L
        (loc_atom (lty_loc τo)) (pos_extend (loc_pos (lty_loc τo)) πc) K e0 τR ΩR' (p ++ 1 :: a) Hout HlR HcR Hfree
        Hρ HbK Hsub) as (p0 & a0 & Hd & HN & Hcmp).
      exact (Hclose p0 a0 πc Hd HN Hcmp (or_introl Hne)).
    - (* After *)
      assert (HbR : HasBnd Droot (p ++ 0 :: ctx_addr E')).
      { apply (HasBnd_nonval Droot _ _ _ Hv HlR HcR). intros v Hve. simpl in Hve. discriminate. }
      destruct (le_site_after Droot Θ G Ωr _ τr Ωr' Hv Hcc Hc (p ++ 0 :: ctx_addr E') (rlabel kR) Θ G ΩR L
        (loc_atom (lty_loc τo)) (pos_extend (loc_pos (lty_loc τo)) πc) τ' e0 τR ΩR' (p ++ 1 :: a) Hout HlR HcR Hfree
        Hρ (Hord (MkBnd (p ++ 0 :: ctx_addr E') SIn) HbR HpR))
        as (p0 & a0 & ρ' & Hd & HN & Hcmp & [->|(-> & κ & Hκ)]).
      + (* the chain site: the constructor at ρ itself *)
        exact (Hclose p0 a0 πc Hd HN Hcmp (or_introl Hne)).
      + (* the factored site: at the immediate parent, on L_out *)
        pose proof (pos_extend_eq_snoc ρ' κ (loc_pos (lty_loc τo)) πc Hne (eq_sym Hκ)) as ->.
        exact (Hclose p0 (loc_atom (lty_loc τo)) (removelast πc) Hd HN Hcmp (or_intror eq_refl)).
    - (* Advance-Field *)
      destruct (le_site_field Droot Θ G Ωr _ τr Ωr' Hv Hcc Hc Hsc (p ++ 0 :: ctx_addr E') (rlabel kR) Θ G ΩR L
        (loc_atom (lty_loc τo)) (pos_extend (loc_pos (lty_loc τo)) πc) K j t0 e0 τR ΩR' HlR HcR Hfree)
        as (p0 & a0 & Hd & HN & Hpre).
      apply (Hclose p0 a0 πc Hd HN); [|by left]. left. apply Hord; [exact (DestAt_HasBnd Droot p0 _ Hv Hd)|].
      simpl. etrans; [exact HpR|]. etrans; [|exact Hpre]. by exists [0].
  Qed.
End le_value.

(** ** The production predicate and the carry *)

Section carry.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Factored from [le_carry_linked]: an entry the linked inner package
      adds over the let's [C] is the step's recorded one. *)
  Lemma le_linked_new_key b Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' Γ Σ C Ω τ̂ Ωo D sd
      Q' D1 Ωin O1 Ntgt Utgt e1'' Σ'' C'' A'' N'' U'' A''' V D'' :
    StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
    TValid DD FD D → ClauseComplete D →
    tconcl D = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) →
    ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
      Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
    ∀ l le, C'' !! l = Some le → C !! l = None →
      sd_bound sd = Some (l, le) ∧
      ∃ L e c, r = ELetLoc (MkLoc L (loc_pos l)) le e ∧ M !! l = None ∧ M'' = <[l := c]> M ∧ loc_atom l ∈ sd_atoms sd.
  Proof.
    intros Hmeta Hv Hcc Hc Hpkg l le H1 H2.
    destruct (le_let_parts DD FD D Θ Γ Σ C Ω x t1 (fill E' r) e2 τ̂ Ωo Hv Hcc Hc)
      as (mid0 & D10 & D20 & Ωin0 & O10 & Ω10 & Ωo20 & _ & Hv1 & _ & Hc10 & _).
    assert (Hfix : rn_locset (sd_ren sd) Σ = Σ ∧ rn_cenv (sd_ren sd) C = C).
    { apply (sd_ren_fix DD FD _ _ _ _ _ _ _ _ _ sd Σ C Hmeta).
      - intros L ρ le' e ->. destruct (le_redex_fresh_atom (DD := DD) (FD := FD) D10 Θ _ Ωin0 E' L ρ le' e t1 O10 Hv1 Hc10)
          as (_ & HΣ & HC & _). split; [exact HΣ|exact HC].
      - intros R τ e ->. destruct (le_redex_fresh_region (DD := DD) (FD := FD) D10 Θ _ Ωin0 E' R τ e t1 O10 Hv1 Hc10)
          as (_ & _ & HΣ & HC & _). split; [exact HΣ|exact HC]. }
    destruct Hfix as [_ HfC].
    pose proof (rpa_cenv_new _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hnew.
    simpl in Hnew. rewrite HfC in Hnew.
    pose proof (Hnew l le H1 H2) as Hb. split; [exact Hb|].
    exact (step_meta_bound DD FD _ _ _ _ _ _ _ _ _ _ _ _ Hmeta Hb).
  Qed.

  (** The production predicate on the actual continuation. *)
  Theorem le_tapp_nopred b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
      Θ'' S'' M'' r'' sd Q' D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D'' :
    PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
    StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
    subtree_at Dstep [0] = Some D1 → tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) →
    ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
      Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
    ∀ D2, subtree_at Dstep [1] = Some D2 → TAppNoPred DD C'' C D2.
  Proof.
    intros H Hmeta _ _ Hpkg D2 HD2 q lab Hl.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    destruct (ph_rooted_facts H) as (Hcc & _).
    assert (Hl' : label_at Dstep (1 :: q) = Some lab) by (rewrite <-Hl; exact (label_at_app Dstep [1] D2 q HD2)).
    destruct lab as [rr J]. destruct rr as [| |ts xs ef| | | | | | | | | | |]; cbn; try exact I.
    destruct J as [[Θn Gn Ωn en τn Ωn']|[]|[]|[]]; cbn; try exact I.
    destruct en as [|f locs args| | | | |]; cbn; try exact I.
    intros πc Hπ Hne k' le Hk' HCk'.
    destruct (le_linked_new_key b Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' Γ Σ C Ω τ̂ Ωo Dstep sd Q' D1 Ωin O1 Ntgt Utgt
      e1'' Σ'' C'' A'' N'' U'' A''' V D'' Hmeta Hv Hcc Hc Hpkg k' le Hk' HCk') as (_ & L & e & c & Hr & _).
    exact (le_value_root H L (loc_pos k') le e Hr q ts xs ef Θn Gn Ωn f locs args τn Ωn' Hl' πc Hπ Hne).
  Qed.

  (** [le_carry_linked] without its value-restriction premise. *)
  Theorem le_carry_rooted b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
      Θ'' S'' M'' r'' sd Q' D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D'' :
    (* the general rooted hypotheses at the actual T-Let *)
    PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
    (* the actual step at the whole expression, with its linked metadata *)
    StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
    (* the inner package at a restriction [rs_tree Q' D₁] of the actual first premise *)
    subtree_at Dstep [0] = Some D1 → tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) →
    ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
      Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
    ∃ k mid D1' D2 Ωin' O1' Ω1 Ωo2,
      StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
      (∀ l le, C'' !! l = Some le → C !! l = None →
         ∃ L e c, r = ELetLoc (MkLoc L (loc_pos l)) le e ∧ M !! l = None ∧ M'' = <[l := c]> M ∧ loc_atom l ∈ sd_atoms sd) ∧
      Dstep = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo))) [D1'; D2] ∧
      tconcl D1' = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin' (fill E' r) t1 O1') ∧
      tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
      AlCtxEq Ωin' Ω ∧ AlCtxEq Ω1 O1' ∧ AlCtxEq Ωo2 Ωo ∧
      let D2w := wk_tree (MkWk ∅ (Σ'' ∪ {[lty_loc t1]}) C'' ∅) (sr_tree k Θ'' D2) in
      TValid DD FD D2w ∧ ClauseComplete D2w ∧
      tconcl D2w = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'') (sr_alctx k Ω1) e2
                           (sr_lty k τ̂) (sr_alctx k Ωo2)) ∧
      (∀ q', W DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q) ∧
      (∀ q', W_all DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ W_all DD D2 q) ∧
      (∀ q', FirstRead DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ FirstRead DD D2 q) ∧
      (∀ q', MustAgree DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ MustAgree DD D2 q) ∧
      (∀ p, IsNode D2w p ↔ IsNode D2 p).
  Proof.
    intros H Hmeta HD1 Hc1 Hpkg.
    destruct (ph_rooted_facts H) as (Hcc & _).
    exact (le_carry_linked DD FD (ph_wf H) b Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' Γ Σ C Ω τ̂ Ωo Dstep
      (b_atom b) (b_reg b) sd Q' D1 Ωin O1 Ntgt Utgt e1'' Σ'' C'' A'' N'' U'' A''' V D'' Hmeta
      (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) Hcc (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
      (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) HD1 Hc1 Hpkg
      (le_tapp_nopred b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt Θ'' S'' M'' r'' sd Q' D1 Ωin O1
         e1'' Σ'' C'' A'' N'' U'' A''' V D'' H Hmeta HD1 Hc1 Hpkg)).
  Qed.
End carry.