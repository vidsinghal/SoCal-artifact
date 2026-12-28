(** * The reduct-side invariant facts at a configuration: an example

    - [ex_cfg_reduct_facts] (full configuration: [CfgWF] and an actual
      [BasicStep]): [Results.DAppReduct.dapp_reduct_facts] at [prog_f]'s
      initial configuration ([Examples.StoreWF.ex_cfgwf_f], full [CfgWF]
      from lem:initial-cfgwf) and its actual D-App step
      [Examples.DAppCfg.step_f]. Stated concretely: the reduct is
      [Leaf L_b^{R_b}]; the output family [F] is exactly [L_b]'s family at
      [R_b] for [Tree] and contains [L_b^{R_b}] and [L_b^{R_b.(Node,1)}];
      the transported reduct derivation [t₅] is valid, clause-complete and
      concludes at the replacement state [⟨A₁; N ∪ F; U⟩] with T-App's own
      output sets; [WfInv] holds at that state for the reduct; the whole
      reduct expression's frame is adequate; [Grounded] holds for the
      reduct; the reduct satisfies def:singlybound against [prog_f]'s
      declarations and the bootstrap [L_b, R_b]; the configuration root's
      output pending set holds no location on [L_b]; and [N ∪ F] is
      discharged against the root's output pair.

    Limitations: [prog_f]'s call is parameter-free ([θ = ∅]), happens in
    the empty context ([E = □], so [E[r'] = r']), and its body binds
    nothing (the empty supply, so the reduct's binders are trivially the
    supply and the singly-bound facts are about a binder-free
    expression). Richer instances of the scope and binder facts, step-level
    or syntactic, are in [Examples.ReductScope]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Subst Results.Subst LocAction Results.LocAction Rename Results.Rename Prepare Results.Prepare Admission
  Results.Admission Dynamic Results.Dynamic StoreWF Results.StoreWF Results.InitCfg Traces Results.Traces
  CallSplit Relocate Results.SimSubst Results.Weaken Results.CallStage Results.SigmaCarry Results.AllocDomain Results.TraceMap
  Results.DAppCfg Effects Results.Effects Results.DAppCensus Results.TransportDefs Results.Transport
  Results.PendingCensus Results.WritesIn Results.CallTransport Results.DAppTransport
  Results.ScopeTransport Results.ReductScope Results.ReductSingly Results.ReductAdequacy Results.DAppReduct
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF
  Examples.DAppCfg.

Theorem ex_cfg_reduct_facts :
  ∃ t G Ω l Ω' Ω0 F A1 t5 B,
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' ∧ AlCtxEq Ω0 Ω ∧
    (* the output family *)
    (∀ x, x ∈ F ↔ OutFam DD (lr Lb) Tree x) ∧ lr Lb ∈ F ∧ lf ∈ F ∧
    call_aenv (DD := DD) Θf (ac_A Ω0) (lr Lb) = Some A1 ∧
    (* rp:typing, rp:outputs, at the exact reduct *)
    TValid DD FDf t5 ∧ ClauseComplete t5 ∧
    tconcl t5 = JExp (MkEJ Θf G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) (EData Leaf (lr Lb) []) tT
      (MkAlCtx B (ac_N Ω0 ∖ F) ({[lr Lb]} ∪ ac_U Ω0))) ∧
    AEnvEq B A1 ∧
    (* rp:invariant *)
    WfInv DD FDf bN Θf G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) Mf [] (EData Leaf (lr Lb) []) ∧
    Adequate DD Θf (judg_frame G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) None (Some (EData Leaf (lr Lb) [])) [] Mf FDf
      (Some bN)) ∧
    (* rp:grounded *)
    Grounded G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) Mf (EData Leaf (lr Lb) []) FDf ∧
    (* rp:singly *)
    SinglyBoundAgainst (EData Leaf (lr Lb) []) FDf Lb Rb ∧
    (* rp:settled at the root's output pair *)
    (∀ x, x ∈ ac_N Ω' → loc_atom x ≠ Lb) ∧
    Discharged (ac_N Ω0 ∪ F) (ac_N Ω') (ac_U Ω').
Proof.
  destruct (dapp_reduct_facts DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree Θf [] Mf reduct_f ex_cfgwf_f step_f)
    as (_ & _ & _ & t & G & Ω & l & Ω' & ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & F & A1 & t5 & B &
      Hw & Hs & HΩ0 & HF & HA1 & Hv5 & Hcc5 & Hc5 & HB & _ & _ & _ & Hinv & Hadq & Hgr & Hsb1 & _ & Hroot & Hdis & _).
  (* the call's output type *)
  assert (Ht0 : t0 = tT).
  { pose proof Hw as (_ & Hv & _). pose proof (TValid_subtree (DD := DD) (FD := FDf) _ _ _ Hv Hs) as Happ.
    destruct G, Ω0, Ωc. apply adequacy_App in Happ as (Hr & _). simpl in Hr.
    destruct Hr as (Hf0 & _ & _ & _ & _ & Hty & Hout & _). destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f)
      as (-> & _ & _). simpl in Hout, Hty. injection Hout as Hout.
    by destruct t0; simpl in *; subst. }
  subst t0. simpl in HF, HA1, Hc5, Hroot. rewrite reduct_f_eq in Hc5, Hinv, Hadq, Hgr, Hsb1.
  exists t, G, Ω, l, Ω', Ω0, F, A1, t5, B. split_and!; try done.
  - apply HF. exists []. split; [constructor|reflexivity].
  - apply HF. exists [κN1]. split; [apply PathOf_Tree_N1|reflexivity].
Qed.
