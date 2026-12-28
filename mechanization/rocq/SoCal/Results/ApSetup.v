(** * The call's facts at a configuration's call node

    The Rocq counterpart of Lean's [ApSetup] ([Results/ApInvariant.lean]),
    with relational cursor readings ([MRes], [EndOf], [OutIdx], [root_at])
    in place of Lean's chosen [MGet], [endOf] and total [ix].

    [ApSetup] packages, at the caller's components [Σ, C, A, N, U], [M] and
    [S], and the call output [L_out] of type [τ]: the formation conditions
    (⊢data, the write log, [M]'s sort, [A]'s sort), store well-formedness,
    T-App's premises (pending, observation, typing, field links, sources,
    sole occupancy), and what three results give at the root derivation:
    lem:parta's written-index bound at every path, lem:call-disjoint's
    exclusion of proper descendants of [L_out] from [U], and lem:claim-below's
    traversal-end bounds at every further path.

    [ap_setup_cfg] constructs it at the T-App the descent selects at [E]'s
    address of a configuration [⟨Θ;S;M;E[f [L⃗] v⃗]⟩]: nothing it contains is
    assumed; [hparta] is [parta_cfg], [hcb] is [claim_below_cfg]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Names Envs Results.Envs
  Resolve Results.Resolve Traversal Results.Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Admission Results.Admission Alloc Results.Alloc StoreWF Results.StoreWF CallOutput Results.CallSafety
  Results.AllocDomain Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.CallDisjoint Results.Descent
  Results.Inversion Results.CfgClause Results.ClaimBelow Results.ClaimBelowCfg Results.PartA.

Record ApSetup (DD : Decls) (Θ : Theta) (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store)
    (lout : Loc) (τ : Ty) : Prop := {
  as_wf : WfDecl DD;
  as_log : WLog (AllocPos DD Θ M) S;
  as_M : MWF DD Θ M;
  as_sort : AOfSort DD Θ A;
  as_swf : StoreWF DD Θ Σ C A N U M S;
  as_N : lout ∈ N;
  as_obs : ObsAt DD Θ A (loc_pos lout) (OLoc lout);
  as_T : TyAt DD Θ (loc_pos lout) τ;
  as_link : ¬ InFieldLinks C lout;
  as_links : ∀ πc, PathOf DD τ πc → πc ≠ [] →
    ¬ InFieldLinks C (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc)) ∧
    ¬ InSources C (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc));
  as_others : ∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N → Lx = loc_atom lout;
  as_parta : ∀ π, PathOf DD τ π → WrittenIndexBound DD Θ S M lout π;
  as_Uout : ∀ π, PathOf DD τ π → π ≠ [] → MkLoc (loc_atom lout) (pos_extend (loc_pos lout) π) ∉ U;
  as_cb : ∀ Lx π, PathOf DD τ π → π ≠ [] → MkLoc Lx (pos_extend (loc_pos lout) π) ∈ U →
    ∀ ce co, EndOf DD Θ S M (MkLoc Lx (pos_extend (loc_pos lout) π)) ce → MRes DD Θ M lout co →
    ∀ τπ π'', TypeAt DD τ π τπ → PathOf DD τπ π'' →
      ∃ i i', root_at ce π'' = Some i ∧ root_at co (π ++ π'') = Some i' ∧ i ≤ i'
}.

(** The call's facts, constructed at a configuration's call node. *)
Theorem ap_setup_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  ∃ ts xs ef ks Ω0 t0 Ω0',
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ω0'))) ks) ∧
    AlCtxEq Ω0 Ω ∧
    ApSetup DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S (lty_loc t0) (lty_ty t0).
Proof.
  intros Hw. pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (EApp fn locs vs)) (τ := τr) t G Ω l Ω' Hw) as Hcc.
  pose proof Hw as (_ & Hv & Hc & Hdis & Hsb & _ & (Hlog & Hwf & Hswf & _) & _ & (Hty & Hu & Hsort & _)).
  destruct (parta_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' Hw) as (ts & xs & ef & ks & Ω0 & t0 & Ω0' & Hs & HΩ & Hparta).
  destruct (claim_below_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' Hw)
    as (ts' & xs' & ef' & ks' & Ω0'' & t0' & Ω0''' & Hs' & _ & _ & Hcb).
  rewrite Hs in Hs'. injection Hs' as <- <- <- <- <- <- <-.
  exists ts, xs, ef, ks, Ω0, t0, Ω0'. split_and!; [done|done|].
  assert (Hl : label_at t (ctx_addr E) = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ω0'))))
    by (unfold label_at; by rewrite Hs).
  pose proof HΩ as (HA & HNe & HUe).
  (* the observation at [R_out.ε] *)
  assert (HobsJ : ObsAt DD Θ (ac_A Ω0) (loc_pos (lty_loc t0)) (OLoc (lty_loc t0))).
  { pose proof (TValid_subtree _ _ _ Hv Hs) as Hvk. apply adequacy_App in Hvk as (Hr & _).
    destruct G as [Γc Σc C], Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0']. unfold Rule_App in Hr. simpl in Hr. tauto. }
  assert (HobsR : ObsAt DD Θ (ac_A Ω) (loc_pos (lty_loc t0)) (OLoc (lty_loc t0)))
    by (unfold ObsAt in *; by apply (Observe_proper_1 (ac_A Ω0))).
  destruct (observe_region_root DD Θ (ac_A Ω) _ _ _ Hsort HobsR) as (E0 & HE0).
  destruct (app_facts (DD := DD) (FD := FD) t Θ G Ω _ _ Ω' (ctx_addr E) ts xs ef Θ Ω0 fn locs vs t0 Ω0' E0 Hv Hc Hl HA
    HNe HE0) as (H1 & H2 & H3 & H4 & H5 & H6).
  (* lem:call-disjoint at the call node, its [U] the root's *)
  assert (HUout : ∀ π, PathOf DD (lty_ty t0) π → π ≠ [] →
    MkLoc (loc_atom (lty_loc t0)) (pos_extend (loc_pos (lty_loc t0)) π) ∉ ac_U Ω).
  { intros π Hπ Hne. rewrite <-HUe.
    assert (HG : G = MkTyCtx (tc_G G) (tc_S G) (tc_C G)) by (by destruct G).
    assert (HΩ0 : Ω0 = MkAlCtx (ac_A Ω0) (ac_N Ω0) (ac_U Ω0)) by (by destruct Ω0).
    assert (HΩ0' : Ω0' = MkAlCtx (ac_A Ω0') (ac_N Ω0') (ac_U Ω0')) by (by destruct Ω0').
    pose proof Hl as Hl2. rewrite HG, HΩ0, HΩ0' in Hl2.
    eapply call_disjoint_core; [exact Hv|exact Hcc|by rewrite Hc| |exact Hl2|by do 3 eexists|reflexivity|exact Hπ
      |exact Hne].
    intros y Hy. rewrite (BU_root_out t Θ G Ω (MkLTy τr l) Ω' ltac:(by rewrite Hc)) in Hy. destruct Hdis as [_ Hd].
    by apply Hd. }
  constructor; try done.
  - intros Lx π Hπ Hne HxU. exact (proj1 (proj2 (proj2 (Hcb Lx π Hπ Hne HxU)))).
Qed.
