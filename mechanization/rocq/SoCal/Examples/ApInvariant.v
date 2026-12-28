(** * The replacement state's allocation and store well-formedness: examples

    - [ap_setup4] (store-level: a state satisfying the wrapper's
      hypotheses, no configuration claimed): the call's facts
      [ApSetup DD Θh ΣB0 CBr AB0 NB0 UB0 M4 St4 Lc3^ρ Tree] at
      [Examples.ClaimBelowWrapper]'s data ([ρ = R_o.(MkBox,1)], a nonempty
      output prefix). No field is assumed: the formation conditions and
      [storewf4], [wlog4] are [Examples.ClaimBelowWrapper]'s; T-App's
      premises are [app_facts] at [tCz]'s call node; [as_parta] is
      [lem_parta] ([Examples.PartA.ex_parta_source]); [as_cb] is
      [lem_claim_below]'s conclusion 2 at every consumable member beneath
      [ρ] (the only one is [L_o^{ρ.(Node,1)}], [ub4_beneath]); [as_Uout] is
      decided on [UB0].
    - [ex_rep_source] (store-level, the same state): [A₁ = call_aenv(AB0,
      Lc3^ρ)] and [F = {Lc3^ρ, Lc3^{ρ.(Node,1)}}] ([OutFam]):
      (a) [A₁] observes [Lc3] at [ρ] and [ρ.(Node,1)] (the family written
      beneath [R_o.(MkBox,1)]; [AB0] already observes [Lc3] there, so the
      change at this state is the pending set); (b) the same-region entries
      outside the subtree are kept: at [R_o.ε] ([L_o^{R_o}]) and at
      [R_o.(MkBox,2)] ([L_o^{R_o.(MkBox,2)}]) [A₁] observes what [AB0]
      does; (c) [Lc3^{ρ.(Node,1)} ∈ F ∖ NB0], strictly beneath [ρ].
      [rep_allocwf] and [rep_storewf] give [AllocWF] and all of [StoreWF]
      at [A₁], [NB0 ∪ F], [UB0]. Its member-front clause is applied at the
      new pending entry [ρ.(Node,1)] (observed [Lc3^{ρ.(Node,1)}]) with the
      consumable member [L_o^{ρ.(Node,1)} ∈ UB0]: the boundary is its
      [EndOf], the [MkP] traversal's end [⟨1⟩], and the frontier is
      [M4(Lc3^{ρ.(Node,1)}) = ⟨1⟩], the projection of [M4(Lc3^ρ) =
      ⟨2⟩(⟨1⟩)] at [(Node,1)]; both are the only ones ([EndOf_functional],
      [MRes_functional], [lem_vwf_fun_functional_VWF]), and the clause returns
      [k_b = 1 ≤ 1 = k_f] at [ε] of [P].
    - [ex_dapp_replacement_cfg] (full configuration: [CfgWF]):
      [dapp_replacement_storewf] at [prog_f]'s initial configuration
      ([Examples.StoreWF.ex_cfgwf_f]) and its actual D-App step [step_f]
      (the call [f [L_b^{R_b}] ()] at the empty context, output type
      [Tree]): the transported reduct [Leaf L_b^{R_b}]'s derivation at the
      replacement input state [A₁ = call_aenv(A, L_b^{R_b})], [N ∪ F], [U],
      with [F ∋ L_b^{R_b}, L_b^{R_b.(Node,1)}] (that the second is outside
      [N] is not stated: [Ω₀] is not computed; the output is at [R_b.ε], an
      empty prefix), and [AllocWF] and [StoreWF] there. The nonempty prefix
      and the strict pending extension are shown at the store level only. This is the
      replacement input state's allocation/store well-formedness only — not
      the full configuration invariant at the reduct, the reduct package,
      or preservation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Admission Results.Admission Coherent Alloc Results.Alloc StoreWF
  Results.StoreWF Results.InitCfg CallOutput Results.CallSafety Results.CallStage Dynamic Results.Dynamic
  Results.Descent Results.Inversion Results.CfgClause Results.PartA Effects Results.Effects Traces Results.TransportDefs
  Results.DAppCensus Results.CallTransport Results.DAppTransport Results.ApSetup Results.ApInvariant
  Results.DAppInvariant
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF
  Examples.DAppCfg.
From SoCal Require Import FinEnvs Results.FinEnvs Results.VWFMeta Results.Coherent Prepare Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimBelow
  Examples.Traversal Examples.ResultRoot Examples.Flow Examples.ClaimFlow Examples.ClaimDescends
  Examples.EntryFollows Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.PartA.

(** ** The call's facts at [tCz], [St4], [M4] *)

(** The only consumable member strictly beneath [ρ] is [L_o^{ρ.(Node,1)}]. *)
Lemma ub4_beneath Lx π : PathOf DD Tree π → π ≠ [] → MkLoc Lx (pos_extend ρB π) ∈ UB0 → Lx = Lo ∧ π = [κN1].
Proof.
  intros Hπ Hne Hx. apply paths_Tree in Hπ as [->| ->]; [done|]. split; [|done].
  unfold UB0 in Hx. set_unfold in Hx. destruct Hx as [[Hx|Hx]|Hx]; by injection Hx.
Qed.

Lemma ap_setup4 : ApSetup DD Θh ΣB0 CBr AB0 NB0 UB0 M4 St4 lc3 Tree.
Proof.
  destruct (app_facts (DD := DD) (FD := FDf) tCz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eCz tBx ΩBe [0] ts_f [] body_f Θh ΩB0 vf
    [lc3] [] (MkLTy Tree lc3) ΩBz lo0 valid_tCz eq_refl eq_refl ltac:(reflexivity) eq_refl
    ltac:(apply observe_spec; reflexivity)) as (HN & Hobs & HT & Hlink & Hlinks & Hoth).
  simpl in HN, Hobs, HT, Hlink, Hlinks, Hoth.
  refine {| as_wf := DD_wf; as_log := wlog4; as_M := M4_wf; as_sort := AOfSort_AB0; as_swf := storewf4;
    as_N := HN; as_obs := Hobs; as_T := HT; as_link := Hlink; as_links := Hlinks; as_others := Hoth;
    as_parta := proj1 ex_parta_source |}.
  - (* lem:call-disjoint's exclusion, decided on [UB0] *)
    intros π Hπ Hne. apply paths_Tree in Hπ as [->| ->]; [done|]. unfold UB0. by_decide.
  - (* lem:claim-below's conclusion 2, at every consumable member beneath [ρ] *)
    intros Lx π Hπ Hne HxU.
    exact (proj1 (proj2 (proj2 (lem_claim_below DD FDf tCz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eCz tBx ΩBe St4 M4
      (MkAtom 120) (MkRegion 120) [0] ts_f [] body_f Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 vf [lc3] [] (MkLTy Tree lc3) ΩBz
      lo0 Lx π DD_wf wlog4 valid_tCz cc_tCz eq_refl AOfSort_AB0 M4_wf storewf4 sb_eCz out_root_ΩBe
      ltac:(apply observe_spec; reflexivity) eq_refl eq_refl ltac:(reflexivity) eq_refl eq_refl Hπ Hne HxU)))).
Qed.

(** ** The replacement state *)

Definition F4 : LocSet := {[lc3; lc3N]}.

Lemma F4_spec x : x ∈ F4 ↔ OutFam DD lc3 Tree x.
Proof.
  unfold F4, OutFam. rewrite elem_of_union, !elem_of_singleton. split.
  - intros [->| ->]; [exists []; split; [constructor|reflexivity]|exists [κN1]; split; [apply PathOf_Tree_N1|reflexivity]].
  - intros (πc & Hp & ->). apply paths_Tree in Hp as [->| ->]; [left|right]; reflexivity.
Qed.

Lemma desc4_iff q : desc_set DD Θh ρB q = true ↔ q = ρB ∨ q = pN.
Proof.
  rewrite (desc_set_out DD Θh ρB Tree q ltac:(tyat)). split.
  - intros (πc & Hp & ->). apply paths_Tree in Hp as [->| ->]; [left|right]; reflexivity.
  - intros [->| ->]; [exists []; split; [constructor|reflexivity]|exists [κN1]; split; [apply PathOf_Tree_N1|reflexivity]].
Qed.

Lemma desc4_false q : q ≠ ρB → q ≠ pN → desc_set DD Θh ρB q = false.
Proof. intros H1 H2. apply not_true_iff_false. rewrite desc4_iff. tauto. Qed.

Example ex_rep_source :
  ApSetup DD Θh ΣB0 CBr AB0 NB0 UB0 M4 St4 lc3 Tree ∧
  ∃ A1, call_aenv (DD := DD) Θh AB0 lc3 = Some A1 ∧
    (* (a) the output family, written beneath [R_o.(MkBox,1)] *)
    obs_at DD Θh A1 ρB = Some (OLoc lc3) ∧ obs_at DD Θh A1 pN = Some (OLoc lc3N) ∧
    (* (b) same-region entries outside the subtree, kept *)
    obs_at DD Θh A1 (MkPos Ro []) = obs_at DD Θh AB0 (MkPos Ro []) ∧ obs_at DD Θh AB0 (MkPos Ro []) = Some (OLoc lo0) ∧
    obs_at DD Θh A1 pB2 = obs_at DD Θh AB0 pB2 ∧ obs_at DD Θh AB0 pB2 = Some (OLoc lpB) ∧
    (* (c) the pending extension, with a member strictly beneath [ρ] *)
    (∀ x, x ∈ F4 ↔ OutFam DD lc3 Tree x) ∧ lc3N ∈ F4 ∧ lc3N ∉ NB0 ∧
    (* the replacement state's allocation and store well-formedness *)
    AllocWF DD Θh St4 M4 A1 (NB0 ∪ F4) ∧ StoreWF DD Θh ΣB0 CBr A1 (NB0 ∪ F4) UB0 M4 St4 ∧
    (* member-front at the new entry [ρ.(Node,1)], member [L_o^{ρ.(Node,1)} ∈ UB0] *)
    Observe DD Θh A1 Ro [κB1; κN1] (OLoc lc3N) ∧ loutN ∈ UB0 ∧ loutN ∉ NB0 ∪ F4 ∧
    (∀ cb, MemBoundary DD Θh St4 M4 (NB0 ∪ F4) UB0 loutN cb ↔ cb = cP 1) ∧
    (∀ cf, Front DD Θh St4 M4 (NB0 ∪ F4) lc3N cf ↔ cf = cP 1) ∧
    proj (cTree 2 1) [κN1] = Some (cP 1) ∧
    (∀ cb cf τ π', MemBoundary DD Θh St4 M4 (NB0 ∪ F4) UB0 loutN cb → Front DD Θh St4 M4 (NB0 ∪ F4) lc3N cf →
       TyAt DD Θh pN τ → PathOf DD τ π' →
       ∃ kb kf, root_at cb π' = Some kb ∧ root_at cf π' = Some kf ∧ kb ≤ kf) ∧
    (∃ kb kf, root_at (cP 1) [] = Some kb ∧ root_at (cP 1) [] = Some kf ∧ kb ≤ kf ∧ kb = 1 ∧ kf = 1).
Proof.
  pose proof ap_setup4 as h.
  destruct (call_aenv_defined (DD := DD) Θh AB0 lc3 ltac:(apply obs_at_spec; exact (as_obs _ _ _ _ _ _ _ _ _ _ _ h)))
    as [A1 HA1].
  pose proof (rep_allocwf _ _ _ _ _ _ _ _ _ h A1 HA1 F4 F4_spec) as Hawf.
  pose proof (rep_storewf _ _ _ _ _ _ _ _ _ h A1 HA1 F4 F4_spec) as Hswf.
  assert (Ha1 : obs_at DD Θh A1 ρB = Some (OLoc lc3))
    by exact (call_aenv_in Θh AB0 lc3 A1 ρB HA1 ltac:(apply desc4_iff; by left)).
  assert (Ha2 : obs_at DD Θh A1 pN = Some (OLoc lc3N))
    by exact (call_aenv_in Θh AB0 lc3 A1 pN HA1 ltac:(apply desc4_iff; by right)).
  assert (HFN : lc3N ∈ NB0 ∪ F4) by (apply elem_of_union_r; unfold F4; set_solver).
  assert (HxNF : loutN ∉ NB0 ∪ F4) by (unfold NB0, F4; by_decide).
  assert (HxU : loutN ∈ UB0) by (unfold UB0; set_solver).
  assert (HE : Observe DD Θh A1 Ro [κB1; κN1] (OLoc lc3N)) by (apply obs_at_spec in Ha2; exact Ha2).
  (* the boundary: [EndOf(L_o^{ρ.(Node,1)})], the [MkP] traversal's end *)
  assert (HB : ∀ cb, MemBoundary DD Θh St4 M4 (NB0 ∪ F4) UB0 loutN cb ↔ cb = cP 1).
  { intros cb. split.
    - intros [[Hn _]|[_ He]]; [done|].
      assert (He' : EndOf DD Θh St4 M4 loutN (cP 1))
        by (exists (cP 0), P; split_and!; [exact M4_res_loutN|tyat|exact vwf_loutN]).
      exact (EndOf_functional _ _ _ _ _ DD_wf M4_unique He He').
    - intros ->. right. split; [done|]. exists (cP 0), P. split_and!; [exact M4_res_loutN|tyat|exact vwf_loutN]. }
  (* the frontier: [M4(Lc3^{ρ.(Node,1)})], pending in [NB0 ∪ F] *)
  assert (HF : ∀ cf, Front DD Θh St4 M4 (NB0 ∪ F4) lc3N cf ↔ cf = cP 1).
  { intros cf. split.
    - intros (c0 & Hc0 & [[Hn _]|[_ ->]]); [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc0 M4_res_lc3N).
    - intros ->. by apply Front_pending; [|exact M4_res_lc3N]. }
  pose proof Hswf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmf & _).
  destruct (Hmf Ro [κB1; κN1] lc3N loutN HE ltac:(by apply elem_of_union_r) eq_refl
    (ex_intro _ (cP 0) M4_res_loutN)) as [_ Hbd].
  split; [exact h|]. exists A1. split_and!.
  - exact HA1.
  - exact Ha1.
  - exact Ha2.
  - apply (call_aenv_out Θh AB0 lc3 A1 _ HA1). by apply desc4_false.
  - reflexivity.
  - apply (call_aenv_out Θh AB0 lc3 A1 _ HA1). by apply desc4_false.
  - reflexivity.
  - exact F4_spec.
  - unfold F4. set_solver.
  - unfold NB0. by_decide.
  - exact Hawf.
  - exact Hswf.
  - exact HE.
  - exact HxU.
  - exact HxNF.
  - exact HB.
  - exact HF.
  - reflexivity.
  - exact Hbd.
  - destruct (Hbd (cP 1) (cP 1) P [] (proj2 (HB _) eq_refl) (proj2 (HF _) eq_refl) ltac:(tyat) ltac:(constructor))
      as (kb & kf & Hkb & Hkf & Hle).
    injection Hkb as <-. injection Hkf as <-. exists 1, 1. done.
Qed.

(** ** The configuration: D-App at [prog_f]'s initial configuration *)

Theorem ex_dapp_replacement_cfg :
  ∃ t G Ω l Ω' Ω0 F A1 t5 B,
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' ∧ AlCtxEq Ω0 Ω ∧
    (∀ x, x ∈ F ↔ OutFam DD (lr Lb) Tree x) ∧ lr Lb ∈ F ∧ MkLoc Lb pRN ∈ F ∧
    call_aenv (DD := DD) Θf (ac_A Ω0) (lr Lb) = Some A1 ∧
    TValid DD FDf t5 ∧ ClauseComplete t5 ∧
    tconcl t5 = JExp (MkEJ Θf G (MkAlCtx A1 (ac_N Ω0 ∪ F) (ac_U Ω0)) (EData Leaf (lr Lb) []) tT
      (MkAlCtx B (ac_N Ω0 ∖ F) ({[lr Lb]} ∪ ac_U Ω0))) ∧
    AEnvEq B A1 ∧
    AllocWF DD Θf [] Mf A1 (ac_N Ω0 ∪ F) ∧
    StoreWF DD Θf (tc_S G) (tc_C G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) Mf [].
Proof.
  destruct (dapp_replacement_storewf DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree Θf [] Mf reduct_f ex_cfgwf_f step_f)
    as (_ & _ & _ & t & G & Ω & l & Ω' & ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & F & A1 & t5 & B &
      Hw & Hs & HΩ & HF & HA1 & Hv5 & Hcc5 & Hc5 & HB & Hawf & Hswf).
  (* the call's output location *)
  assert (Ht0 : t0 = tT).
  { pose proof Hw as (_ & Hv & _). pose proof (TValid_subtree (DD := DD) (FD := FDf) _ _ _ Hv Hs) as Happ.
    destruct G, Ω0, Ωc. apply adequacy_App in Happ as (Hr & _). simpl in Hr.
    destruct Hr as (Hf0 & _ & _ & _ & _ & Hty & Hout & _). destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f)
      as (-> & _ & _). simpl in Hout, Hty. injection Hout as Hout.
    by destruct t0; simpl in *; subst. }
  subst t0. simpl in HF, HA1.
  exists t, G, Ω, l, Ω', Ω0, F, A1, t5, B. split_and!.
  - exact Hw.
  - exact HΩ.
  - exact HF.
  - apply HF. exists []. split; [constructor|reflexivity].
  - apply HF. exists [κN1]. split; [apply PathOf_Tree_N1|reflexivity].
  - exact HA1.
  - exact Hv5.
  - exact Hcc5.
  - rewrite Hc5, reduct_f_eq. reflexivity.
  - exact HB.
  - exact Hawf.
  - exact Hswf.
Qed.
