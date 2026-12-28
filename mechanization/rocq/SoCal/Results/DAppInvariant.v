(** * D-App: allocation and store well-formedness of the reduct's replacement input state

    At a configuration [⟨Θ;S;M;E[f [L⃗] v⃗]⟩] satisfying [CfgWF] and an actual
    D-App step, [dapp_replacement_storewf] takes the transported derivation
    ([dapp_transport_cfgwf]) on its configuration witness and the call node
    descent selects there, and proves def:allocwf and def:storewf at the
    transported derivation's input state: the caller's [Σ] and [C], the
    replacement allocation environment [A₁ = call_aenv(A, L_out)], the
    pending set [N ∪ F], the caller's [U], and the unchanged [M] and [S].
    The call's facts are [ap_setup_cfg]'s (nothing assumed); the invariant
    is [rep_allocwf] and [rep_storewf].

    The output type is T-App's [lty_ty t₀], equal to the scheme's
    [lty_ty (sch_res ts)] the transport reads (Rule_App, with the function
    lookup functional).

    This is the replacement input state's allocation/store well-formedness
    only. Not established here: adequacy, groundedness and discharge at the
    reduct, binder and scope preservation, context reconstruction, the
    remaining reduct-package items, and configuration preservation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause Results.InitPrereq Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Results.DAppDisjoint Results.TraceMap Results.TraceChain
  Results.CrealWF Results.Adequacy Results.DAppCensus Results.DAppDisjoint Results.Descent Results.TraceMap
  Results.TraceDom Results.TraceChain Results.DAppCfg Results.TransportDefs Results.Transport Results.PendingCensus
  Results.WritesIn Results.CallTransport Effects Results.Effects Results.StoreWF Alloc Resolve Results.Resolve
  Results.DAppTransport Results.ApSetup Results.ApInvariant.

(** At a given witness and call node: [T-App]'s result type is the scheme's,
    and the replacement state is allocation/store well-formed. *)
Lemma replacement_storewf_at DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e ts0 xs0 ef0 ks Ω0 t0 Ωc F A1 :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  FunctionLookup FD fn ts xs e →
  subtree_at t (ctx_addr E) =
    Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) →
  AlCtxEq Ω0 Ω →
  (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty (sch_res ts)) x) →
  call_aenv (DD := DD) Θ (ac_A Ω0) (lty_loc t0) = Some A1 →
  lty_ty t0 = lty_ty (sch_res ts) ∧ AllocWF DD Θ S M A1 (ac_N Ω0 ∪ F) ∧
  StoreWF DD Θ (tc_S G) (tc_C G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) M S.
Proof.
  intros Hw Hfl Hs HΩ HF HA1.
  destruct (ap_setup_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' Hw)
    as (ts' & xs' & ef' & ks' & Ω0' & t0' & Ωc' & Hs' & _ & Hap).
  rewrite Hs in Hs'. injection Hs' as <- <- <- <- <- <- <-.
  assert (Hτ : lty_ty t0 = lty_ty (sch_res ts)).
  { pose proof Hw as (_ & Hv & _). pose proof (TValid_subtree _ _ _ Hv Hs) as Hvk.
    apply adequacy_App in Hvk as (Hr & _). destruct G as [Γc Σc C], Ω0 as [A0 N0 U0], Ωc as [A0' N0' U0'].
    unfold Rule_App in Hr. simpl in Hr. destruct Hr as (Hfl0 & _ & _ & _ & _ & Hty & _).
    destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl0 Hfl) as (-> & _ & _). done. }
  rewrite <-Hτ in HF. destruct t0 as [τ0 lout]. simpl in *.
  pose proof HΩ as (HA & HN & HU).
  pose proof (a_desc_proper (DD := DD) (Θ := Θ) (ac_A Ω0) (ac_A Ω) (pos_region (loc_pos lout))
    (pos_path (loc_pos lout)) (loc_atom lout) HA) as Hp.
  unfold call_aenv in HA1. rewrite HA1 in Hp. destruct (a_desc DD Θ (ac_A Ω) _ _ _) as [A1'|] eqn:HA1'; [|done].
  simpl in Hp.
  pose proof (rep_storewf _ _ _ _ _ _ _ _ _ Hap A1' HA1' F HF) as Hswf.
  rewrite <-HN, <-HU in Hswf. apply (StoreWF_proper _ _ A1' A1) in Hswf; [|by symmetry].
  split_and!; [done| |done]. exact (proj1 (proj2 (proj2 Hswf))).
Qed.

Theorem dapp_replacement_storewf DD FD b Θ S M E fn locs vs τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τr →
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ t G Ω l Ω' ts0 xs0 ef0 ks Ω0 t0 Ωc F A1 t5 B,
    CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' ∧
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) ∧
    AlCtxEq Ω0 Ω ∧
    (* [dapp_transport_cfgwf]'s derivation, at the replacement input state *)
    (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
    call_aenv (DD := DD) Θ (ac_A Ω0) (lty_loc t0) = Some A1 ∧
    TValid DD FD t5 ∧ ClauseComplete t5 ∧
    tconcl t5 = JExp (MkEJ Θ G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) r' t0
      (MkAlCtx B (ac_N Ω0 ∖ F) ({[lty_loc t0]} ∪ ac_U Ω0))) ∧
    AEnvEq B A1 ∧
    (* its allocation and store well-formedness *)
    AllocWF DD Θ S M A1 (ac_N Ω0 ∪ F) ∧
    StoreWF DD Θ (tc_S G) (tc_C G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) M S.
Proof.
  intros Hcfg Hst.
  destruct (dapp_transport_cfgwf DD FD b Θ S M E fn locs vs τr Θ' S' M' r' Hcfg Hst)
    as (-> & -> & -> & ts & xs & e & sup & e1 & θ & t & G & Ω & l & Ω' & ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc &
        fd & Nb & k & Hw & Hfl & _ & _ & _ & _ & Hs & HΩ & _ & _ & _ & _ & _ & _ & _ & H).
  cbv zeta in H. destruct H as (_ & _ & _ & F & As & As' & A1 & t5 & B & _ & _ & _ & HF & _ & _ & HA1 & Hv5 & Hcc5 &
    _ & Hc5 & HB).
  destruct (replacement_storewf_at DD FD b Θ S M E fn locs vs τr t G Ω l Ω' ts xs e ts0 xs0 ef0 ks Ω0 t0 Ωc F A1
    Hw Hfl Hs HΩ HF HA1) as (Hτ & Hal & Hswf).
  rewrite <-Hτ in HF, Hc5. destruct t0 as [τ0 lout]. simpl in *.
  do 3 (split; [done|]). exists t, G, Ω, l, Ω', ts0, xs0, ef0, ks, Ω0, (MkLTy τ0 lout), Ωc, F, A1, t5, B.
  by split_and!.
Qed.
