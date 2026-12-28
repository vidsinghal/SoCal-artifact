(** * The continuation's call and the redex at D_root, their order, and the call's output atom

    lem:preservation-le's value restriction is argued at D_root
    (lem-preservation-le.proof.tex, "Its value restriction …", the
    paragraph on what holds at D_root). This file places its two actors in
    D_root and excludes binders of the call's output atom, in the general
    rooted setting: [PresHyps] at the actual T-Let
    [D_step : Θ; G; Ω ⊢ let x : t₁ = E'[r] in e₂ : τ ⊣ Ω_o], arbitrary [Γ],
    any inert set [Q], any descent address [p], any outer context [E_out];
    no configuration well-formedness is read. Lean: [Results/LEValueRoot.lean]
    and the V0/V1 part of [le_value_ok] ([Results/LEValue.lean]).

    Three trees are kept apart: [D_step] (the restricted tree), [D₀]
    (its unrestricted counterpart, [subtree_at D_root p = Some D₀]) and
    [D_root]. [D_step] is related to [rs_tree Q D₀] by [LabelEq] node by
    node; it is not a subtree of [D_root].

    - [le_root_data]: what D_root gives — its conclusion at [Θ] and [G]
      (D_step's own), validity and clause-completeness, the subject singly
      bound, its output [U] at empty paths (discharged outright), its input
      [A] of its sort, store well-formedness at its input (lem:inert-restore,
      from D_step's [ph_swf]), the descent and [D₀]'s conclusion, and the
      restriction.
    - [le_call_root] (V0): a T-App of the continuation, at [1 :: a] in
      [D_step], is a T-App of [D_root] at [p ++ 1 :: a] with the same rule
      data, [Θ], [G], subject and located type (only the allocation
      environments differ, by [Q]'s keys): [restriction_node] in both
      directions ([IsNode] and the label functional) and [LabelEq].
    - [le_redex_root] (V0): the redex at [p ++ 0 :: ctx_addr E'] of
      [D_root], subject [r], at D_root's [Θ] and [G] ([descent_node] at
      [D₀] through [let x = E' in e₂]). No equation between other nodes'
      [Θ]s is stated.
    - [le_first_before_second]: every boundary below [p ++ [0]] flows to the
      call's input: lem:uenv-flow-facts 3 at the first premise, T-Let's mid
      edge, lem:uenv-flow-facts 3 at the continuation.
    - [le_out_free] (V1): when the recorded entry's predecessor is on the
      call's output atom, no [letloc] of [D_root] binds that atom. Both the
      redex (its location expression) and the call (its location vector)
      name the atom outside their premises; scope discipline of D_root's
      subject puts each inside the binder's continuation ([scope_own]); the
      two addresses diverge right below [p], so the binder would stand
      strictly above [p] on the let path, a T-Let, which binds no atom
      ([letpath_rlet]). Derived, not assumed (Lean: [singlyBound_both_free]
      by occurrence counting).

    Standalone: [pos_extend_eq_snoc] (Lean [Pos.extend_eq_child]),
    [addr_split], [letpath_rlet], [letloc_source_pos] (an advancing entry's
    predecessor stands at its key's position, from the typing rule). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission Results.Admission Resolve StoreWF
  Results.StoreWF Results.AllocDomain Flow Results.Flow Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Results.BinderScope Results.RootAtom Results.Inversion Results.Restriction Results.Descent Results.Rooted
  Results.PreservationLV Results.CallOutputStable Results.LEKeyRestrict.

(** ** Standalone facts *)

(** One key up from a non-empty extension. *)
Lemma pos_extend_eq_snoc ρ' κ ρo πc :
  πc ≠ [] → pos_extend ρ' [κ] = pos_extend ρo πc → ρ' = pos_extend ρo (removelast πc).
Proof.
  intros Hne Heq. destruct πc as [|κ' π0 _] using rev_ind; [done|]. rewrite removelast_last.
  destruct ρ' as [R' π'], ρo as [Ro πo]. unfold pos_extend in *. simpl in *. injection Heq as -> Hp.
  rewrite app_assoc in Hp. apply app_inj_tail in Hp as [-> _]. done.
Qed.

(** Two addresses each followed by one more index. *)
Lemma addr_split (p q a b : NodeAddr) i j :
  p ++ i :: a = q ++ j :: b → (p = q ∧ i = j ∧ a = b) ∨ (∃ m, q = p ++ i :: m) ∨ (∃ m, p = q ++ j :: m).
Proof.
  revert q. induction p as [|k p IH]; intros q Heq; destruct q as [|k' q]; simpl in Heq.
  - injection Heq as -> ->. by left.
  - injection Heq as -> Heq. right; left. by exists q.
  - injection Heq as -> Heq. right; right. by exists p.
  - injection Heq as -> Heq. destruct (IH q Heq) as [(-> & -> & ->)|[(m & ->)|(m & ->)]].
    + by left.
    + right; left. by exists m.
    + right; right. by exists m.
Qed.

(** Every strict prefix of a let path is a T-Let node. *)
Lemma letpath_rlet t p : LetPath t p → ∀ q i m, p = q ++ i :: m → ∃ lab mid, label_at t q = Some lab ∧ lrule lab = RLet mid.
Proof.
  revert t. induction p as [|i0 p IH]; intros t Hp q i m Heq; [by destruct q|].
  destruct Hp as (-> & (mid & Hr) & k & Hk & Hp'). destruct q as [|i1 q].
  - exists (rlabel t), mid. split; [|done]. unfold label_at. by rewrite subtree_at_root.
  - simpl in Heq. injection Heq as <- Heq. destruct (IH k Hp' q i m Heq) as (lab & mid' & Hl & Hr').
    exists lab, mid'. split; [|done]. destruct t as [lab0 ks]. unfold label_at in *. cbn [rkids] in Hk.
    rewrite subtree_at_cons, Hk. simpl. exact Hl.
Qed.

(** An advancing [letloc]'s predecessor stands at its key's position
    (the first condition of T-LetLoc-Advance-Tags, -Advance-Field, -After). *)
Lemma letloc_source_pos {DD : Decls} {FD : list FunDecl} k Θ G Ω l le e0 τ Ω' s :
  TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (ELetLoc l le e0) τ Ω') → le_source le = Some s → loc_pos s = loc_pos l.
Proof.
  intros Hv Hc Hs. destruct G as [Γ Σ C], Ω as [A N U].
  destruct le as [R τ0|l' K|[τ' l']|l' K j t0]; simpl in Hs; [discriminate| | |]; injection Hs as <-.
  - destruct (tinv_tags k Θ Γ Σ C A N U l l' K e0 τ Ω' Hv Hc) as (τs & L0 & k' & _ & Hr & _).
    destruct Hr as [Hp _]. exact Hp.
  - destruct (tinv_after k Θ Γ Σ C A N U l (MkLTy τ' l') e0 τ Ω' Hv Hc) as (k' & _ & Hr & _).
    destruct Hr as [Hp _]. exact Hp.
  - destruct (tinv_field k Θ Γ Σ C A N U l l' K j t0 e0 τ Ω' Hv Hc) as (k' & _ & Hr & _).
    destruct Hr as [Hp _]. exact Hp.
Qed.

Section le_root.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {x : Var} {t1 : LTy} {E' : Ctx} {r e2 : Expr} {τ : LTy} {Ωo : AlCtx}
    {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 (fill E' r) e2) τ Ωo Ntgt Utgt).

  (** ** D_root's data *)

  Lemma le_root_data :
    ∃ Ωr τr Ωr' Ω0 Ω0',
      tconcl Droot = JExp (MkEJ Θ G Ωr (fill Eout (ELet x t1 (fill E' r) e2)) τr Ωr') ∧
      TValid DD FD Droot ∧ ClauseComplete Droot ∧
      SinglyBoundAgainst (fill Eout (ELet x t1 (fill E' r) e2)) FD (b_atom b) (b_reg b) ∧
      (∀ y, y ∈ ac_U Ωr' → pos_path (loc_pos y) = []) ∧
      AOfSort DD Θ (ac_A Ωr) ∧ StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ωr) (ac_N Ωr) (ac_U Ωr) M S ∧
      LetPath Droot p ∧ subtree_at Droot p = Some D0 ∧ TValid DD FD D0 ∧
      tconcl D0 = JExp (MkEJ Θ G Ω0 (ELet x t1 (fill E' r) e2) τ Ω0') ∧
      InertRestriction DD FD Q M Dstep D0.
  Proof.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HvR.
    pose proof (ph_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HccR.
    pose proof (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hrt.
    destruct (ph_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Gr & Ωr & τr & Ωr' & Hcr & Hsort).
    destruct (rooted_node b M Dstep Droot D0 Q p HvR HccR Hrt) as
      (Θ1 & G1 & Ωr1 & er & τr1 & Ωr1' & Ω0 & e0 & τ0 & Ω0' & Ω1 & Ω1' & Hcr1 & Hdis & Hsb & Hlp & Hs0 & Hv0 & _ &
       Hc0 & _ & _ & _ & _ & Hcs & _ & _ & _ & _ & _ & _ & Hsw & _).
    rewrite Hc in Hcs. injection Hcs as <- <- <- <- <- <-.
    rewrite Hcr in Hcr1. injection Hcr1 as HG HΩr Her Hτr HΩr'. subst Gr Ωr er τr Ωr'.
    pose proof Hrt as (_ & _ & Hir & _).
    exists Ωr1, τr1, Ωr1', Ω0, Ω0'. split_and!; try done.
    - exact (proj2 Hdis).
    - apply Hsw. exact (ph_swf H).
  Qed.

  (** ** V0: the continuation's call in D_root *)

  Lemma le_call_root a ts xs ef ΘK GK ΩK f locs args τo ΩK' :
    label_at Dstep (1 :: a) = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK'))) →
    ∃ ΩK0 ΩK0',
      label_at Droot (p ++ 1 :: a) = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK0 (EApp f locs args) τo ΩK0'))) ∧
      AlCtxEq ΩK (rs_al Q ΩK0) ∧ AlCtxEq ΩK' (rs_al Q ΩK0') ∧
      AppAt Droot (p ++ 1 :: a) (lty_loc τo) ∧ HasBnd Droot (p ++ 1 :: a).
  Proof.
    intros HK.
    destruct le_root_data as (Ωr & τr & Ωr' & Ω0 & Ω0' & _ & Hv & _ & _ & _ & _ & _ & _ & Hs0 & _ & _ & Hir).
    destruct (restriction_node Q M Dstep D0 (1 :: a) Hir) as [Hiff Hlab].
    assert (Hn0 : IsNode D0 (1 :: a)).
    { apply Hiff. unfold IsNode. unfold label_at in HK. destruct (subtree_at Dstep (1 :: a)); [done|discriminate]. }
    destruct (label_at D0 (1 :: a)) as [lab0|] eqn:Hl0;
      [|exfalso; destruct Hn0 as [s0 Hs0']; unfold label_at in Hl0; rewrite Hs0' in Hl0; discriminate].
    destruct (Hlab lab0 eq_refl) as (lab & Hl & Heq). rewrite HK in Hl. injection Hl as <-.
    destruct lab0 as [r0 J0]. destruct Heq as [HR HJ].
    destruct r0; cbn in HR; try discriminate. injection HR as <- <- <-.
    destruct J0 as [[Θ0 G0 Ωa e0 τ0 Ωb]|[]|[]|[]]; cbn in HJ; try contradiction.
    destruct HJ as (H1 & H2 & H3 & H4 & H5 & H6). cbn in H1, H2, H4, H5. subst Θ0 G0 e0 τ0.
    assert (HlR : label_at Droot (p ++ 1 :: a) =
      Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK Ωa (EApp f locs args) τo Ωb)))).
    { by rewrite (label_at_app Droot p D0 (1 :: a) Hs0), Hl0. }
    exists Ωa, Ωb. split_and!; [done|exact H3|exact H6| |].
    - eexists _, _, _, _, _, _, _, _, _, _, _. split; [exact HlR|done].
    - apply (HasBnd_nonval Droot _ _ _ Hv HlR eq_refl). intros v Hve. simpl in Hve. discriminate.
  Qed.

  (** ** V0: the redex in D_root *)

  Lemma le_redex_root :
    ∃ kR ΩR τR ΩR',
      subtree_at Droot (p ++ 0 :: ctx_addr E') = Some kR ∧ TValid DD FD kR ∧
      tconcl kR = JExp (MkEJ Θ G ΩR r τR ΩR') ∧ label_at Droot (p ++ 0 :: ctx_addr E') = Some (rlabel kR).
  Proof.
    destruct le_root_data as (Ωr & τr & Ωr' & Ω0 & Ω0' & _ & _ & _ & _ & _ & _ & _ & _ & Hs0 & Hv0 & Hc0 & _).
    destruct (descent_node (CLet x t1 E' e2) D0 Θ G Ω0 r τ Ω0' Hv0 Hc0) as (k & ΩR & τR & ΩR' & Hk & Hvk & Hck & _ & _).
    simpl in Hk.
    assert (Hk' : subtree_at Droot (p ++ 0 :: ctx_addr E') = Some k) by (by rewrite <-(subtree_at_sub Droot p D0 _ Hs0)).
    exists k, ΩR, τR, ΩR'. split_and!; [done|done|done|unfold label_at; by rewrite Hk'].
  Qed.

  (** ** The first premise before the continuation's nodes *)

  Lemma le_first_before_second a : HasBnd Droot (p ++ 1 :: a) →
    ∀ bb, BndIn Droot bb → (p ++ [0]) `prefix_of` b_addr bb → Flow Droot bb (MkBnd (p ++ 1 :: a) SIn).
  Proof.
    intros HK bb Hbb Hpre.
    destruct le_root_data as (Ωr & τr & Ωr' & Ω0 & Ω0' & _ & Hv & Hcc & _ & _ & _ & _ & _ & Hs0 & Hv0 & Hc0 & _).
    destruct G as [Γ Σ C].
    destruct (tinv_let D0 Θ Γ Σ C Ω0 x t1 (fill E' r) e2 τ Ω0' Hv0 Hc0) as (mid & k0 & k1 & HD0 & _ & _ & H0 & H1).
    apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hck0 & _).
    apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hck1 & _).
    assert (Hlp : label_at Droot p =
      Some (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω0 (ELet x t1 (fill E' r) e2) τ Ω0')))).
    { unfold label_at. by rewrite Hs0, HD0. }
    assert (Hchild : ∀ i k, [k0; k1] !! i = Some k → (∃ j, tconcl k = JExp j) → HasBnd Droot (p ++ [i])).
    { intros i k Hi [j Hj]. split.
      - exists (rlabel k). split; [|unfold tconcl in Hj; by rewrite Hj].
        rewrite (label_at_app Droot p D0 [i] Hs0), HD0. unfold label_at. by rewrite subtree_at_cons, Hi.
      - rewrite role_at_snoc, Hlp. simpl. by intros [=]. }
    assert (Hb0 : HasBnd Droot (p ++ [0])) by (apply (Hchild 0 k0); [done|by eexists]).
    assert (Hb1 : HasBnd Droot (p ++ [1])) by (apply (Hchild 1 k1); [done|by eexists]).
    assert (Hrn : rname_at Droot p = Some NLetR) by (unfold rname_at; by rewrite Hlp).
    assert (Hpre1 : (p ++ [1]) `prefix_of` b_addr (MkBnd (p ++ 1 :: a) SIn)).
    { exists a. simpl. by rewrite <-app_assoc. }
    destruct (sandwich_at Droot (p ++ [0]) bb Hv Hcc Hb0 Hbb Hpre) as [_ Hout].
    destruct (sandwich_at Droot (p ++ [1]) (MkBnd (p ++ 1 :: a) SIn) Hv Hcc Hb1 HK Hpre1) as [Hin _].
    eapply Flow_trans; [exact (Flow_Gen_r _ _ _ _ Hout (G_let_mid Droot p Hrn Hb0 Hb1))|exact Hin].
  Qed.

  (** ** V1: no letloc of D_root binds the call's output atom *)

  Lemma le_out_free a L ρ le e0 lout ρs :
    r = ELetLoc (MkLoc L ρ) le e0 → le_source le = Some (MkLoc (loc_atom lout) ρs) →
    AppAt Droot (p ++ 1 :: a) lout → FreeAtom Droot (loc_atom lout).
  Proof.
    intros Hr Hsrc Happ.
    destruct le_root_data as (Ωr & τr & Ωr' & Ω0 & Ω0' & Hc & Hv & _ & Hsb & _ & _ & _ & Hlp & _).
    destruct le_redex_root as (kR & ΩR & τR & ΩR' & _ & _ & HcR & HlR).
    pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsc.
    assert (HE : ExpClause (tconcl Droot)) by (by rewrite Hc).
    assert (Hj : jsubj (tconcl Droot) = Some (SExp (fill Eout (ELet x t1 (fill E' r) e2)))) by (by rewrite Hc).
    apply FreeAtom_intro. intros aB (labB & l & le' & HlB & HeB & Hat).
    (* the redex names the atom in its location expression *)
    assert (Hown1 : own_names (rlabel kR) (NAtom (loc_atom l))).
    { exists (SExp r). split; [unfold tconcl in HcR; by rewrite HcR|]. rewrite Hr. cbn [s_own].
      apply elem_of_app. right. apply (le_source_loc_names le _ Hsrc). rewrite Hat. unfold loc_names.
      apply elem_of_cons. by left. }
    destruct (scope_own (DD := DD) (FD := FD) aB Droot _ labB l le' _ (rlabel kR) Hv HE Hj Hsc HlB HeB HlR Hown1)
      as [r1 Hr1].
    (* the call names it in its location vector *)
    destruct Happ as (ts & xs & ef & ΘK & GK & ΩK & f & locs & args & τo & ΩK' & HlK & Hlo).
    assert (Hown2 : own_names (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK')))
      (NAtom (loc_atom l))).
    { exists (SExp (EApp f locs args)). split; [done|]. cbn [s_own]. apply elem_of_cons. right.
      pose proof (node_rule DD FD Droot _ _ Hv HlK) as Hru.
      destruct GK as [ΓK ΣK CK], ΩK as [AK NK UK], ΩK' as [AK' NK' UK']. simpl in Hru.
      destruct Hru as (_ & _ & _ & _ & _ & _ & Hloc & _).
      apply elem_of_list_join. exists (loc_names (lty_loc τo)). split.
      - rewrite Hat, <-Hlo. unfold loc_names. apply elem_of_cons. by left.
      - apply elem_of_list_fmap. exists (lty_loc τo). split; [done|]. by eapply elem_of_list_lookup_2. }
    destruct (scope_own (DD := DD) (FD := FD) aB Droot _ labB l le' _ _ Hv HE Hj Hsc HlB HeB HlK Hown2) as [r2 Hr2].
    (* the two addresses diverge right below p: the binder is strictly above p, on the let path *)
    destruct (addr_split p aB a r2 1 0 Hr2) as [(_ & ? & _)|[(m & ->)|(m & Hm)]]; [done| |].
    - rewrite <-app_assoc in Hr1. apply app_inv_head in Hr1. simpl in Hr1. discriminate.
    - destruct (letpath_rlet Droot p Hlp aB 0 m Hm) as (lab & mid & Hl & Hrl). rewrite HlB in Hl. injection Hl as <-.
      unfold letloc_entry in HeB. rewrite Hrl in HeB. discriminate.
  Qed.
End le_root.