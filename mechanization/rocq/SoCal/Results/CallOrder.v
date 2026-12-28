(** * lem:call-order (pending-location and allocation-entry evolution from a call boundary)

    TeX: [main-fragments/results/lem-call-order.tex] (+ [.proof.tex]). Lean:
    [Results/CallOrder.lean] ([call_order_prov], [call_order_removal],
    [call_order_entry], [call_order_pending_entry]);
    [Findings/CallOrder.lean] (the reading "no witnessing sequence of a
    pending entry falls in case (c)" is false).

    Each item is stated at an arbitrary boundary [b] ([call_order_*]) and,
    as the source states it, at [b = In(J)] for a T-App [J] of the
    derivation ([lem_call_order_*]). That [J] is a T-App is not read.
    - Item 1 ([call_order_prov]): the exclusion of [letloc] binders is
      local to the branch [S] and the interval: only a [letloc] whose input
      boundary is on [S] with [b ⪯ In(p) ⪯ b'] must not bind [L_x]. This is
      Lean's reading; a [letloc] enters [N] on its edge [In(p) ◁ In(p.0)].
      [pending_back] ([SoCal.Results.ClaimFlow]) asks instead that no
      [letloc] anywhere in the tree bind [L_x].
    - Item 2 ([call_order_removal]): lem:nursery-exit-branch's removing
      node [B] at an actual address, of one of the four removal forms
      ([RemovesAs]). Its input [In(B)] is on [S] after [b], with membership
      at every [c ∈ S], [b ⪯ c ⪯ In(B)]. The absence is at the boundary
      right after the removal, [PostN(B)], also on [S]. [PostN(B)] is the
      [⪯]-least boundary of [S] after [b] without the location, and its
      shape is exhibited:
      - [Out(B)] at a T-DataConstructor or a T-App;
      - at T-LetLoc-Advance-Tags, whose removal is lem:nursery-exit's
        fourth form (the [N_r] subtraction, which a T-DataConstructor
        also makes), the continuation's input [In(B.0)], with no edge from
        [In(B)] to [Out(B)].
    - Item 3 ([call_order_entry]): lem:entry-provenance at [In(J)] and
      [In(J')].
    - Item 4 ([call_order_pending_entry]): for every witnessing sequence of
      a pending entry [E'], [E' = E] or [E'] is built on the atom of a
      [letloc] standing between the two boundaries. The sequence itself may
      be in the constructor case: a constructor at [b'] itself replaces
      [E'] by itself (its predecessor is [E'], [repby_data_obs]). Such a
      replacement is dropped, by induction on the sequence. A constructor
      strictly before [b'] leaves its installed location out of its output
      [N] ([repby_data_out]), so the location re-entered [N] at a [letloc]
      edge between ([rtc_entry_edge], [Gen_N_step]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Decide Names Envs Results.Envs Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Flow Results.Flow Results.Nursery
  Results.OutputAtoms Results.ClaimFlow Results.NurseryClear Results.NurseryExit Results.NurseryExitBranch Traces
  Results.EntryFollows Results.EntryProvenance.

Section call_order.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A [letloc] standing between [K] and [K'] binds [a]. *)
  Definition LetlocBetween (t : rtree TLabel) (K K' : Bnd) (a : Atom) : Prop :=
    ∃ p l le, LetlocAt t p l le ∧ loc_atom l = a ∧ Flow t K (MkBnd p SIn) ∧ Flow t (MkBnd p SIn) K'.

  (** ** Item 1 *)

  Theorem call_order_prov t S b b' x :
    TValid DD FD t → Branch t S → b ∈ S → b' ∈ S → Flow t b b' → x ∈ BN t b' →
    (∀ p l le, LetlocAt t p l le → MkBnd p SIn ∈ S → Flow t b (MkBnd p SIn) → Flow t (MkBnd p SIn) b' →
       loc_atom l ≠ loc_atom x) →
    x ∈ BN t b.
  Proof.
    intros Hv HS Hb Hb' Hbb' Hx Hno. pose proof HS as [[HSin _] _].
    cut (∀ c, c ∈ S → Flow t b c → Flow t c b' → x ∈ BN t c → x ∈ BN t b).
    { intros H. apply (H b'); [done|done| |done]. by apply Flow_refl, HSin. }
    intros c. remember (rank t c) as n eqn:Hn. revert c Hn.
    induction n as [n IH] using lt_wf_ind. intros c -> Hc Hbc Hcb' Hxc.
    destruct (decide (b = c)) as [<-|Hne]; [done|].
    destruct (branch_pred t S b c HS Hb Hc Hbc Hne) as (c' & Hc' & Hbc' & Hg).
    assert (Hc'b' : Flow t c' b') by (eapply Flow_trans; [by apply Flow_of_Gen|done]).
    destruct (decide (x ∈ BN t c')) as [Hxc'|Hxc'].
    - exact (IH (rank t c') ltac:(by apply Gen_rank) c' eq_refl Hc' Hbc' Hc'b' Hxc').
    - destruct (Gen_N_step (DD := DD) (FD := FD) t c' c x Hv Hg Hxc' Hxc)
        as (p & l & le & Θ & G & Ω & τ & Ω' & -> & -> & Hl & _ & Hat & _).
      exfalso. exact (Hno p l le Hl Hc' Hbc' Hc'b' (eq_sym Hat)).
  Qed.

  (** ** Item 2 *)

  Theorem call_order_removal t S b x :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Branch t S → b ∈ S →
    x ∈ BN t b → x ∉ BN t (MkBnd [] SOut) →
    ∃ q lab, label_at t q = Some lab ∧ RemovesAs DD lab x ∧ MkBnd q SIn ∈ S ∧ Flow t b (MkBnd q SIn) ∧
      x ∈ BN t (MkBnd q SIn) ∧ x ∉ BN t (PostN lab q) ∧ Gen t (MkBnd q SIn) (PostN lab q) ∧ PostN lab q ∈ S ∧
      (∀ c, c ∈ S → Flow t b c → Flow t c (MkBnd q SIn) → x ∈ BN t c) ∧
      (∀ c, c ∈ S → Flow t b c → x ∉ BN t c → Flow t (PostN lab q) c) ∧
      (PostN lab q = MkBnd q SOut ∨
       (rule_name (lrule lab) = NTagsR ∧ PostN lab q = MkBnd (q ++ [0]) SIn ∧ ¬ Gen t (MkBnd q SIn) (MkBnd q SOut))).
  Proof.
    intros Hv Hcc HE HS Hb Hx Hout.
    destruct (lem_nursery_exit_branch (DD := DD) (FD := FD) t S b x Hv Hcc HE HS Hb Hx Hout)
      as (q & lab & Hl & Hrem & HqS & Hbq & Hxq & Hxp & Hg & HpS & Hall).
    pose proof HS as [[HSin HScmp] _].
    exists q, lab. split_and!; try done.
    - intros c Hc Hbc Hxc. destruct (HScmp c (MkBnd q SIn) Hc HqS) as [Hcq|Hqc].
      + exfalso. by apply Hxc, (Hall c Hc Hbc Hcq).
      + destruct Hqc as (Hq1 & Hc1 & Hr). apply rtc_inv in Hr as [Heq|(z & Hz & Hzc)].
        * exfalso. rewrite <-Heq in Hxc. done.
        * rewrite (Gen_from_removal DD t q lab x z Hl Hrem Hz) in Hzc. split_and!; [by apply HSin|done|done].
    - unfold PostN. destruct (lrule lab) eqn:Hr; try by left. right. split_and!; [done|done|].
      apply (Gen_tags_not_out t q lab Hl). by rewrite Hr.
  Qed.

  (** ** Item 3 *)

  Theorem call_order_entry t b b' ρ E E' :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Flow t b b' →
    ObsAt DD (judg_theta (tconcl t)) (BA t b) ρ (OLoc E) → ObsAt DD (judg_theta (tconcl t)) (BA t b') ρ (OLoc E') →
    (∃ ss, WitSeq DD t b b' ρ E ss E') ∧
    ∀ ss, WitSeq DD t b b' ρ E ss E' → ProvClass DD t b b' (judg_theta (tconcl t)) ρ E E' ss.
  Proof. intros. by apply (lem_entry_provenance (FD := FD)). Qed.

  (** ** Item 4 *)

  (** A constructor's replacement reads its predecessor at its own input,
      at the node's [Θ]. *)
  Lemma repby_data_obs t p lab ρ l' l :
    label_at t p = Some lab → rule_name (lrule lab) = NDataR → RepBy DD ρ l' l lab →
    ObsAt DD (judg_theta (lconcl lab)) (BA t (MkBnd p SIn)) ρ (OLoc l').
  Proof.
    intros Hl Hn Hr. unfold label_at in Hl. destruct (subtree_at t p) as [[lab0 ks]|] eqn:Hs; [|done].
    simpl in Hl. injection Hl as ->.
    destruct lab as [r J]. simpl in Hn. destruct r as [| | |τs Ls Ls'| | | | | | | | | |]; try discriminate.
    destruct J as [[Θn G Ω e τ Ω']| | |]; unfold RepBy in Hr; simpl in Hr; try contradiction.
    destruct e as [v|f locs args|Kc ld args|x0 t0 e1 e2|lb le e0|R0 τ1 e0|v pats]; simpl in Hr; try contradiction.
    erewrite (BA_at t p); [|exact Hs|reflexivity]. simpl.
    by destruct Hr as [(_ & _ & Ho)|(_ & _ & _ & _ & Ho)].
  Qed.

  (** A constructor's installed location is not in its output [N]. *)
  Lemma repby_data_out t p lab ρ l' l :
    TValid DD FD t → label_at t p = Some lab → rule_name (lrule lab) = NDataR → RepBy DD ρ l' l lab →
    loc_pos l = ρ → l ∉ BN t (MkBnd p SOut).
  Proof.
    intros Hv Hl Hn Hr Hpos. unfold label_at in Hl. destruct (subtree_at t p) as [[lab0 ks]|] eqn:Hs; [|done].
    simpl in Hl. injection Hl as ->. pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs.
    destruct lab as [r J]. simpl in Hn. destruct r as [| | |τs Ls Ls'| | | | | | | | | |]; try discriminate.
    destruct J as [[Θn [Γ Σ C] [A N U] e τ [A' N' U']]| | |]; unfold RepBy in Hr; simpl in Hr; try contradiction.
    destruct e as [v|f locs args|Kc ld args|x0 t0 e1 e2|lb le e0|R0 τ1 e0|v pats]; simpl in Hr; try contradiction.
    erewrite (BN_at t p); [|exact Hs|reflexivity]. simpl.
    apply adequacy_Data in Hvs as (Hrule & _). pose proof Hrule as Hr'. simpl in Hr'.
    destruct Hr' as (_ & _ & HT & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _).
    destruct Hr as [(Hp & Ha & _)|(Ha & Hreg & (π1 & Hπ1 & Hpath) & HD & _)].
    - intros Hx. apply HN' in Hx as (_ & Hx & _). apply Hx. destruct l, ld; simpl in *; by subst.
    - intros Hx. destruct (DescAt_extend DD Θn (loc_pos ld) (pos_path ρ) _ HD HT) as (πc & Hπc & Hpc).
      assert (Hne : πc ≠ []).
      { intros ->. apply Hπ1. rewrite Hpc, app_nil_r in Hpath. apply (f_equal length) in Hpath.
        rewrite length_app in Hpath. destruct π1; [done|simpl in Hpath; lia]. }
      apply (lem_constructor_nursery_clear DD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrule HT Hπc Hne Hx).
      rewrite Hpos. destruct ρ as [R π]. unfold pos_extend. simpl in *. by rewrite <-Hreg, Hpc.
  Qed.

  (** A location absent at [u] and present at [v] down a flow enters on
      one edge. *)
  Lemma rtc_entry_edge t u v x :
    rtc (Gen t) u v → x ∉ BN t u → x ∈ BN t v →
    ∃ u' v', rtc (Gen t) u u' ∧ Gen t u' v' ∧ rtc (Gen t) v' v ∧ x ∉ BN t u' ∧ x ∈ BN t v'.
  Proof.
    induction 1 as [u|u w v Huw Hwv IH]; intros Hu Hv; [done|].
    destruct (decide (x ∈ BN t w)) as [Hw|Hw].
    - exists u, w. split_and!; [apply rtc_refl|done|done|done|done].
    - destruct (IH Hw Hv) as (u' & v' & H1 & H2 & H3 & H4 & H5). exists u', v'.
      split_and!; [by eapply rtc_l|done|done|done|done].
  Qed.

  Theorem call_order_pending_entry t b b' ρ E E' :
    TValid DD FD t → IsExpOrPat (tconcl t) → ObsAt DD (judg_theta (tconcl t)) (BA t b') ρ (OLoc E') → E' ∈ BN t b' →
    ∀ ss, WitSeq DD t b b' ρ E ss E' → E' = E ∨ LetlocBetween t b b' (loc_atom E').
  Proof.
    intros Hv HE Ho HxE ss. induction ss as [|s ss IH] using rev_ind; intros Hss; [left; exact Hss|].
    apply WitSeq_snoc in Hss as (m & Hss & Hst & Heq). destruct s as [l p]. simpl in Heq. subst l.
    assert (HΘ : is_Some (judg_theta (tconcl t) !! pos_region ρ)) by (destruct Ho as (τR & HR & _); by exists τR).
    destruct (classify_step (FD := FD) t b b' ρ m E' p Hv HE HΘ Hst)
      as [(l0 & le & H1 & H2 & H3 & H4 & _)|(lab & ld & Hl & Hn & Hd & HEd & _ & _ & _ & _ & Hbp & Hpb')].
    { right. by exists p, l0, le. }
    destruct Hst as (Hpos & Hmpos & lab' & Hl' & Hr & _ & _). simpl in Hpos, Hl', Hr. rewrite Hl in Hl'. injection Hl' as <-.
    destruct (decide (MkBnd p SIn = b')) as [Hb'|Hne].
    - (* the constructor stands at [b'] itself: the replacement's predecessor is [E'] *)
      apply IH. replace E' with m; [exact Hss|].
      pose proof (repby_data_obs t p lab ρ m E' Hl Hn Hr) as Hom. rewrite Hb' in Hom.
      assert (Hsub : judg_theta (tconcl t) ⊆ judg_theta (lconcl lab)) by (by eapply (theta_grows (DD := DD) (FD := FD))).
      destruct HΘ as [τ0 HΘ0].
      assert (Heq : judg_theta (lconcl lab) !! pos_region ρ = judg_theta (tconcl t) !! pos_region ρ)
        by (rewrite HΘ0; exact (lookup_weaken _ _ _ _ HΘ0 Hsub)).
      unfold ObsAt in Hom. rewrite (Observe_theta DD _ _ _ _ _ _ Heq) in Hom.
      pose proof (Observe_functional _ _ _ _ _ Hom Ho) as Ho'. by injection Ho'.
    - (* the constructor stands strictly before: [E'] left [N] at its output and re-entered at a [letloc] *)
      pose proof Hpb' as (HpB & Hb'B & Hpr). apply rtc_inv in Hpr as [?|(z & Hz & Hzb)]; [done|].
      assert (Hrn : rname_at t p = Some NDataR) by (rewrite (rname_at_label t p lab Hl); by rewrite Hn).
      pose proof (Gen_from_in_data t p z Hz Hrn) as Hzo. subst z.
      pose proof (repby_data_out t p lab ρ m E' Hv Hl Hn Hr Hpos) as Hout.
      destruct (rtc_entry_edge t _ _ E' Hzb Hout HxE) as (u' & v' & Hou & Hg & Hvb & Hxu & Hxv).
      destruct (Gen_N_step (DD := DD) (FD := FD) t u' v' E' Hv Hg Hxu Hxv)
        as (p2 & l2 & le2 & Θ2 & G2 & Ω2 & τ2 & Ω2' & -> & -> & Hl2 & _ & Hat & _).
      right. exists p2, l2, le2. split_and!; [done|done| |].
      + destruct (Gen_BndIn _ _ _ Hg) as [Hb2 _]. pose proof Hbp as (HbB & _ & Hbr).
        split_and!; [done|done|]. eapply rtc_transitive; [exact Hbr|]. eapply rtc_l; [exact Hz|exact Hou].
      + split_and!; [by destruct (Gen_BndIn _ _ _ Hg)|done|]. eapply rtc_l; [exact Hg|exact Hvb].
  Qed.

  (** ** The source's statements, at a call's input boundary *)

  Theorem lem_call_order_prov t S pJ b' x :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → rname_at t pJ = Some NAppR → Branch t S →
    MkBnd pJ SIn ∈ S → b' ∈ S → Flow t (MkBnd pJ SIn) b' → x ∈ BN t b' →
    (∀ p l le, LetlocAt t p l le → MkBnd p SIn ∈ S → Flow t (MkBnd pJ SIn) (MkBnd p SIn) → Flow t (MkBnd p SIn) b' →
       loc_atom l ≠ loc_atom x) →
    x ∈ BN t (MkBnd pJ SIn).
  Proof. intros Hv _ _ _. by apply call_order_prov. Qed.

  Theorem lem_call_order_removal t S pJ x :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → rname_at t pJ = Some NAppR → Branch t S →
    MkBnd pJ SIn ∈ S → x ∈ BN t (MkBnd pJ SIn) → x ∉ BN t (MkBnd [] SOut) →
    ∃ q lab, label_at t q = Some lab ∧ RemovesAs DD lab x ∧ MkBnd q SIn ∈ S ∧ Flow t (MkBnd pJ SIn) (MkBnd q SIn) ∧
      x ∈ BN t (MkBnd q SIn) ∧ x ∉ BN t (PostN lab q) ∧ Gen t (MkBnd q SIn) (PostN lab q) ∧ PostN lab q ∈ S ∧
      (∀ c, c ∈ S → Flow t (MkBnd pJ SIn) c → Flow t c (MkBnd q SIn) → x ∈ BN t c) ∧
      (∀ c, c ∈ S → Flow t (MkBnd pJ SIn) c → x ∉ BN t c → Flow t (PostN lab q) c) ∧
      (PostN lab q = MkBnd q SOut ∨
       (rule_name (lrule lab) = NTagsR ∧ PostN lab q = MkBnd (q ++ [0]) SIn ∧ ¬ Gen t (MkBnd q SIn) (MkBnd q SOut))).
  Proof. intros Hv Hcc HE _. by apply call_order_removal. Qed.

  Theorem lem_call_order_entry t S pJ pJ' ρ E E' :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → rname_at t pJ = Some NAppR → Branch t S →
    MkBnd pJ SIn ∈ S → MkBnd pJ' SIn ∈ S → Flow t (MkBnd pJ SIn) (MkBnd pJ' SIn) →
    ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd pJ SIn)) ρ (OLoc E) →
    ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd pJ' SIn)) ρ (OLoc E') →
    (∃ ss, WitSeq DD t (MkBnd pJ SIn) (MkBnd pJ' SIn) ρ E ss E') ∧
    ∀ ss, WitSeq DD t (MkBnd pJ SIn) (MkBnd pJ' SIn) ρ E ss E' →
      ProvClass DD t (MkBnd pJ SIn) (MkBnd pJ' SIn) (judg_theta (tconcl t)) ρ E E' ss.
  Proof. intros Hv Hcc HE _ _ _ _. by apply call_order_entry. Qed.

  Theorem lem_call_order_pending_entry t S pJ pJ' ρ E E' :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → rname_at t pJ = Some NAppR → Branch t S →
    MkBnd pJ SIn ∈ S → MkBnd pJ' SIn ∈ S → Flow t (MkBnd pJ SIn) (MkBnd pJ' SIn) →
    ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd pJ SIn)) ρ (OLoc E) →
    ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd pJ' SIn)) ρ (OLoc E') → E' ∈ BN t (MkBnd pJ' SIn) →
    ∀ ss, WitSeq DD t (MkBnd pJ SIn) (MkBnd pJ' SIn) ρ E ss E' →
      E' = E ∨ LetlocBetween t (MkBnd pJ SIn) (MkBnd pJ' SIn) (loc_atom E').
  Proof.
    intros Hv _ HE _ _ _ _ _ _ Ho Hx. apply call_order_pending_entry; [done| |done|done]. by destruct (tconcl t).
  Qed.
End call_order.
