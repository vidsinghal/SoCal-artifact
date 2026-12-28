(** * The call-specific transport on actual derivations

    - [ex_cfg_transport]: the full configuration-level application
      [dapp_transport_cfgwf] at [prog_f]'s initial configuration
      ([Examples.StoreWF.ex_cfgwf_f], full [CfgWF]) and its actual D-App step
      [step_f]: the reduct [Leaf L_b^{R_b}]'s derivation carried to the
      caller's replacement state, pending input [N ∪ F] and output
      [N ∖ F], output allocation pointwise equal to the replacement. Nothing
      but [CfgWF] and the step is supplied.
    - [ex_case_transport]: [call_transport] on [tasym]
      ([Examples.TraceCase]), whose clauses write different sets
      ([Desc(R_b, ε)] and nothing), carried to a caller observing [L_b] at
      [R_b.ε] and another atom beneath it, with a second region and two
      pending members outside the output family — one at [R_b.ε] itself,
      on another atom — that survive to the output.

    The richer steps are in [Examples.CallTransportStep]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Subst Results.Subst LocAction Results.LocAction Rename Results.Rename Prepare Results.Prepare Admission
  Results.Admission Dynamic Results.Dynamic StoreWF Results.StoreWF Results.InitCfg Traces Results.Traces
  CallSplit Relocate Results.SimSubst Results.Weaken Results.CallStage Results.SigmaCarry Results.AllocDomain Results.TraceMap
  Results.DAppCfg Effects Results.Effects Results.DAppCensus Results.TransportDefs Results.Transport
  Results.PendingCensus Results.WritesIn Results.CallTransport Results.DAppTransport
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF
  Examples.DAppCfg Examples.TraceCase.

(** ** The full configuration *)

Theorem ex_cfg_transport :
  ∃ t G Ω l Ω' Ω0 F A1 t5 B,
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' ∧ AlCtxEq Ω0 Ω ∧
    (∀ x, x ∈ F ↔ OutFam DD (lr Lb) Tree x) ∧
    call_aenv (DD := DD) Θf (ac_A Ω0) (lr Lb) = Some A1 ∧
    TValid DD FDf t5 ∧ ClauseComplete t5 ∧
    tconcl t5 = JExp (MkEJ Θf G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) (EData Leaf (lr Lb) []) (MkLTy Tree (lr Lb))
      (MkAlCtx B (ac_N Ω0 ∖ F) ({[lr Lb]} ∪ ac_U Ω0))) ∧
    AEnvEq B A1.
Proof.
  destruct (dapp_transport_cfgwf DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree Θf [] Mf reduct_f ex_cfgwf_f step_f)
    as (_ & _ & _ & ts & xs & e & sup & e1 & θ & t & G & Ω & l & Ω' & ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & fd & Nb & k &
      Hw & Hfl & _ & _ & _ & Hr' & Hs & HΩ0 & _ & _ & _ & _ & _ & _ & _ & H).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl FunctionLookup_f) as (-> & -> & ->).
  cbv zeta in H. destruct H as (_ & _ & _ & F & As & As' & A1 & t5 & B & _ & _ & _ & HF & _ & _ & HA1 & Hv5 & Hcc5 & _ & Hc5 & HB).
  (* the call's output location *)
  assert (Ht0 : t0 = tT).
  { pose proof Hw as (_ & Hv & _). pose proof (TValid_subtree (DD := DD) (FD := FDf) _ _ _ Hv Hs) as Happ.
    destruct G, Ω0, Ωc. apply adequacy_App in Happ as (Hr & _). simpl in Hr.
    destruct Hr as (Hf0 & _ & _ & _ & _ & Hty & Hout & _). destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f)
      as (-> & _ & _). simpl in Hout, Hty. injection Hout as Hout.
    by destruct t0; simpl in *; subst. }
  subst t0. exists t, G, Ω, l, Ω', Ω0, F, A1, t5, B. rewrite Hc5, reduct_f_eq. by split_and!.
Qed.

(** ** Clauses with different write sets: [tasym] *)

Notation L7 := (MkAtom 40).
Notation L8 := (MkAtom 41).
Notation L9 := (MkAtom 42).
Notation pRf := (MkPos Rf []).

(** The caller's family at [R_b]: [L_b] at [R_b.ε], [L7] beneath it. *)
Definition gC : Family := λ π, if decide (π = []) then Some Lb else if decide (π = [κN1]) then Some L7 else None.
Definition AC : AEnv := <[Rb := Started gC]> {[Rf := Started (fam_const DD Tree L8)]}.
Definition NC : LocSet := {[lr Lb; lf; MkLoc L9 pR; MkLoc L8 pRf]}.

Lemma desc_pR_iff q : desc_set DD Θf pR q = true ↔ q = pR ∨ q = pRN.
Proof.
  rewrite (desc_set_out DD Θf pR Tree q ltac:(tyat)). split.
  - intros (πc & Hp & ->). apply paths_Tree in Hp as [->| ->]; [left|right]; reflexivity.
  - intros [->| ->]; [exists []; split; [constructor|reflexivity]|exists [κN1]; split; [apply PathOf_Tree_N1|reflexivity]].
Qed.

Lemma obs_AC_Rb π : PathOf DD Tree π → obs_at DD Θf AC (MkPos Rb π) = (λ L, OLoc (MkLoc L (MkPos Rb π))) <$> gC π.
Proof. intros Hp. apply (obs_at_started DD Θf AC Rb π Tree gC); [reflexivity|done|unfold AC; apply lookup_insert]. Qed.

Theorem ex_case_transport :
  W DD tasym pR ∧ ¬ W_all DD tasym pR ∧
  ∃ A1 t5 B, call_aenv (DD := DD) Θf AC (lr Lb) = Some A1 ∧
    TValid DD FDf t5 ∧ ClauseComplete t5 ∧ rtree_rel (TrLab (NC ∖ N0)) tasym t5 ∧
    tconcl t5 = JExp (MkEJ Θf Gk (MkAlCtx A1 (N0 ∪ (NC ∖ N0)) ∅) (ECase (VVar vy) [PClause Leaf [] (EData Leaf (lr Lb) []);
      PClause Node bsN main_f]) tT (MkAlCtx B (∅ ∪ (NC ∖ N0)) (∅ ∪ {[lr Lb]}))) ∧
    AEnvEq B A1 ∧
    (* the output family overridden, the rest of the caller's state kept *)
    obs_at DD Θf A1 pRN = Some (OLoc lf) ∧ obs_at DD Θf AC pRN = Some (OLoc (MkLoc L7 pRN)) ∧
    obs_at DD Θf A1 pRf = Some (OLoc (MkLoc L8 pRf)) ∧
    (* the pending members outside the family survive *)
    MkLoc L9 pR ∈ NC ∖ N0 ∧ MkLoc L8 pRf ∈ NC ∖ N0.
Proof.
  destruct ex_asym_W as (Hv & Hcc & HW & HnW & _).
  assert (HAin : ∀ q, desc_set DD Θf pR q = true → obs_at DD Θf (Ac Lb) q = Some (OLoc (MkLoc Lb q))).
  { intros q Hq. apply desc_pR_iff in Hq as [->| ->]; reflexivity. }
  assert (HAout : ∀ q, desc_set DD Θf pR q = false → obs_at DD Θf (Ac Lb) q = None).
  { intros q Hq. destruct (obs_at DD Θf (Ac Lb) q) as [o|] eqn:Ho; [|done]. exfalso.
    unfold obs_at in Ho. apply observe_spec in Ho as (τR & HΘ & Hp & [[HA _]|(f & L & HA & _)]);
      apply lookup_singleton_Some in HA as [HR HA2]; [discriminate HA2|].
    destruct q as [Rq πq]. simpl in *. subst Rq. injection HΘ as <-. apply not_true_iff_false in Hq. apply Hq.
    apply desc_pR_iff. apply paths_Tree in Hp as [->| ->]; [by left|by right]. }
  assert (HbN : ∀ l, l ∈ NC → NAtom (loc_atom l) ∉ expr_binders (ECase (VVar vy)
    [PClause Leaf [] (EData Leaf (lr Lb) []); PClause Node bsN main_f])).
  { intros l Hl. unfold NC in Hl. set_unfold in Hl. repeat destruct Hl as [Hl|Hl]; subst; by_decide. }
  destruct (call_transport (DD := DD) (FD := FDf) Θf Gk tasym (Ac Lb) (Ac Lb) N0 ∅ (∅ ∪ {[lr Lb]})
    (ECase (VVar vy) [PClause Leaf [] (EData Leaf (lr Lb) []); PClause Node bsN main_f]) tT AC NC (lr Lb) Tree
    Hv Hcc eq_refl HAin HAout ltac:(done)) as (A1 & t5 & B & HA1 & Hv5 & Hcc5 & Hrel & Hc5 & HB & _ & _).
  - intros R HR. destruct (decide (R = Rb)) as [->|Hne]; [by eexists|]. rewrite lookup_singleton_ne in HR by done.
    by destruct HR.
  - intros x. unfold N0. rewrite elem_of_union, !elem_of_singleton, desc_pR_iff. split.
    + intros [->| ->]; split; [done|by left|done|by right].
    + destruct x as [a q]. simpl. intros [-> [->| ->]]; [by left|by right].
  - intros R f Hf. unfold AC in Hf. apply lookup_insert_Some in Hf as [[<- Hf]|[_ Hf]].
    + injection Hf as <-. exists Tree. split; [done|]. intros π. unfold gC. split.
      * intros [L HL]. case_decide; [subst; constructor|]. case_decide; [subst; apply PathOf_Tree_N1|done].
      * intros Hp. apply paths_Tree in Hp as [->| ->]; [by eexists|]. rewrite decide_False by done. by eexists.
    + apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-. exists Tree. split; [done|]. intros π.
      unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
  - intros R HR. unfold AC in HR. rewrite lookup_insert_is_Some' in HR. destruct HR as [<-|HR]; [by eexists|].
    destruct (decide (R = Rf)) as [->|Hne]; [by eexists|]. rewrite lookup_singleton_ne in HR by done. by destruct HR.
  - etransitivity; [apply (obs_AC_Rb []); constructor|reflexivity].
  - tyat.
  - intros πc Hp Hne Lx HLx. apply paths_Tree in Hp as [->| ->]; [done|]. unfold NC in HLx. set_unfold in HLx.
    by repeat destruct HLx as [HLx|HLx]; simplify_eq.
  - intros l Hl. unfold NC in Hl. set_unfold in Hl.
    repeat destruct Hl as [Hl|Hl]; subst; [exists Tree|exists P|exists Tree|exists Tree]; tyat.
  - exact HbN.
  - intros q l Hq Hb. unfold obs_at in Hq. apply observe_spec in Hq as (τR & HΘ & Hp & [[_ Hc]|(f & L & HA & Hf & Hc)]);
      [done|]. injection Hc as ->. simpl in Hb. unfold AC in HA. apply lookup_insert_Some in HA as [[_ HA]|[_ HA]].
    + injection HA as <-. unfold gC in Hf. repeat case_decide; simplify_eq; revert Hb; by_decide.
    + apply lookup_singleton_Some in HA as [_ HA]. injection HA as <-. unfold fam_const in Hf. case_decide; [|done].
      simplify_eq. revert Hb. by_decide.
  - intros R Hb. simpl in Hb. revert Hb. by_decide.
  - split_and!; [done|done|]. exists A1, t5, B. split_and!; try done.
    + rewrite (call_aenv_in Θf AC (lr Lb) A1 pRN HA1 ltac:(apply desc_pR_iff; by right)). reflexivity.
    + rewrite (call_aenv_out Θf AC (lr Lb) A1 pRf HA1).
      * reflexivity.
      * apply not_true_iff_false. intros Hq. apply desc_pR_iff in Hq as [Hq|Hq]; discriminate.
Qed.
