(** * lem:parta: the call output's written-index bound at every path

    The Rocq counterpart of Lean's [lem_parta] ([Results/PartA.lean]).

    - [app_facts]: T-App's premises at a node whose six input components
      are the root's, read at the root's [Θ] (which agrees with the node's
      at [R_out], the root observing a location at [R_out.ε]) and at the
      root's [A] (pointwise equal): [L_out] pending, observed at [ρ_out],
      typed [τ], not a field link; its strict descendants neither field
      links nor sources; sole occupancy of [N] strictly beneath [ρ_out].
    - [lem_parta]: at every [π ∈ paths(τ)], [WrittenIndexBound]. The proof
      is constructive: lem:call-safety defines [i_π] first ([OutDefined]);
      the comparison [i_π > MaxIdx(ρ_out.π)] is decided; where it fails, the
      relational bound fails, lem:parta-shapes returns a consumable root at
      a non-empty [π_b] at or above [i_{π_b}], and lem:claim-below's
      conclusion 3 puts the same root strictly below [i_{π_b}].
    - [parta_cfg]: at a configuration, at the T-App the descent selects at
      [E]'s address, every hypothesis derived from the witness. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Names Envs Results.Envs
  Resolve Results.Resolve Traversal Results.Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Admission Results.Admission Alloc Results.Alloc StoreWF Results.StoreWF CallOutput Results.CallSafety
  Results.AllocDomain Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.Descent Results.Inversion Results.CfgClause Results.ClaimBelow
  Results.ClaimBelowCfg Results.MaxStamp Results.PartAShapes Results.EntryFollows.

Section facts.
  Context {DD : Decls} {FD : list FunDecl}.

  (** T-App's premises, at the root's [Θ] and components. *)
  Lemma app_facts t Θ G Ω e τ Ω' pJ ts xs ef ΘJ ΩJ f locs args τl ΩJ' E0 :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    label_at t pJ = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘJ G ΩJ (EApp f locs args) τl ΩJ'))) →
    AEnvEq (ac_A ΩJ) (ac_A Ω) → ac_N ΩJ = ac_N Ω →
    Observe DD Θ (ac_A Ω) (pos_region (loc_pos (lty_loc τl))) [] (OLoc E0) →
    let lout := lty_loc τl in let τo := lty_ty τl in
    lout ∈ ac_N Ω ∧ ObsAt DD Θ (ac_A Ω) (loc_pos lout) (OLoc lout) ∧ TyAt DD Θ (loc_pos lout) τo ∧
    ¬ InFieldLinks (tc_C G) lout ∧
    (∀ πc, PathOf DD τo πc → πc ≠ [] →
       ¬ InFieldLinks (tc_C G) (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc)) ∧
       ¬ InSources (tc_C G) (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc))) ∧
    (∀ πc, PathOf DD τo πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ ac_N Ω → Lx = loc_atom lout).
  Proof.
    intros Hv Hc Hl HAJ HNJ HE0. cbv zeta.
    pose proof Hl as Hl'. unfold label_at in Hl'. destruct (subtree_at t pJ) as [sJ|] eqn:HsJ; [|done].
    injection Hl' as HlJ. pose proof (TValid_subtree _ _ _ Hv HsJ) as HvJ. destruct sJ as [labJ ksJ].
    simpl in HlJ. subst labJ. apply adequacy_App in HvJ as (HrJ & _).
    destruct ΩJ as [AJ NJ UJ], ΩJ' as [AJ' NJ' UJ']. simpl in HAJ, HNJ. subst NJ.
    assert (HE : IsExpOrPat (tconcl t)) by (by rewrite Hc).
    assert (HΘJ : ΘJ !! pos_region (loc_pos (lty_loc τl)) = Θ !! pos_region (loc_pos (lty_loc τl))).
    { pose proof (theta_grows (DD := DD) (FD := FD) t pJ _ Hv HE Hl) as Hsub. rewrite Hc in Hsub. simpl in Hsub.
      exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE0). }
    destruct G as [Γ Σ C]. simpl in HrJ.
    destruct HrJ as (_ & _ & _ & _ & _ & _ & _ & HTJ & HoutN & HnF & HobsJ & Hoth & _).
    split_and!; [done| |by apply (TyAt_theta ΘJ)|done| |].
    - unfold ObsAt in *. apply (Observe_proper_1 AJ); [done|]. by apply (Observe_theta DD Θ ΘJ).
    - intros πc Hπc Hne. destruct (Hoth πc Hπc Hne) as (H1 & H2 & _). done.
    - intros πc Hπc Hne. exact (proj2 (proj2 (Hoth πc Hπc Hne))).
  Qed.
End facts.

(** lem:parta, as stated: lem:claim-below's hypotheses. *)
Theorem lem_parta DD FD t Θ G Ω e τ Ω' St M Lb Rb pJ ts xs ef ΘJ GJ ΩJ f locs args τl ΩJ' E0 :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
  Observe DD Θ (ac_A Ω) (pos_region (loc_pos (lty_loc τl))) [] (OLoc E0) →
  label_at t pJ = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘJ GJ ΩJ (EApp f locs args) τl ΩJ'))) →
  GJ = G → AEnvEq (ac_A ΩJ) (ac_A Ω) → ac_N ΩJ = ac_N Ω → ac_U ΩJ = ac_U Ω →
  ∀ π, PathOf DD (lty_ty τl) π → WrittenIndexBound DD Θ St M (lty_loc τl) π.
Proof.
  intros Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout HE0 Hl -> HAJ HNJ HUJ π Hπ.
  destruct (app_facts t Θ G Ω e τ Ω' pJ ts xs ef ΘJ ΩJ f locs args τl ΩJ' E0 Hv Hc Hl HAJ HNJ HE0)
    as (H1 & H2 & H3 & H4 & H5 & H6).
  destruct (lem_call_safety (DD := DD) (Θ := Θ) St M (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) (lty_loc τl)
    (lty_ty τl) Hwf Hlog HM Hswf H1 H2 H3 H4 H5 H6) as (_ & [_ Hdef] & _ & _).
  (* definedness first, then the decided comparison *)
  destruct (Hdef π Hπ) as (iπ & Hiπ).
  destruct (Z_gt_le_dec (Z.of_nat iπ) (max_idx St (pos_extend (loc_pos (lty_loc τl)) π))) as [Hgt|Hle].
  { intros i' Hi'. by rewrite (OutIdx_functional M (lty_loc τl) π i' iπ (proj2 HM) Hi' Hiπ). }
  exfalso.
  assert (Hfail : ¬ WrittenIndexBound DD Θ St M (lty_loc τl) π) by (intros Hw; specialize (Hw iπ Hiπ); lia).
  destruct (lem_parta_shapes (DD := DD) (Θ := Θ) St M (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) (lty_loc τl)
    (lty_ty τl) Hwf Hlog HM Hswf H1 H2 H3 H4 H5 H6 (ex_intro _ π (conj Hπ Hfail)))
    as (πb & Hne & Hπb & lw & cw & co & ib & nb & Hlw & Hpw & Hcw & Hco & Hib & _ & Hge & _ & _).
  (* claim-below's conclusion 3 at the same root and index *)
  assert (HlwU : MkLoc (loc_atom lw) (pos_extend (loc_pos (lty_loc τl)) πb) ∈ ac_U Ω) by (rewrite <-Hpw; by destruct lw).
  destruct (lem_claim_below DD FD t Θ G Ω e τ Ω' St M Lb Rb pJ ts xs ef ΘJ G ΩJ f locs args τl ΩJ' E0 (loc_atom lw) πb
    Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout HE0 Hl eq_refl HAJ HNJ HUJ Hπb Hne HlwU) as (_ & _ & _ & Hstrict).
  assert (Hcw' : MRes DD Θ M (MkLoc (loc_atom lw) (pos_extend (loc_pos (lty_loc τl)) πb)) cw)
    by (rewrite <-Hpw; by destruct lw).
  pose proof (Hstrict cw co ib Hcw' Hco (res_of_OutIdx M (lty_loc τl) co πb ib (proj2 HM) Hco Hib)). lia.
Qed.

(** lem:parta at a configuration's call node. *)
Theorem parta_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  ∃ ts xs ef ks Ω0 t0 Ω0',
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ω0'))) ks) ∧
    AlCtxEq Ω0 Ω ∧
    ∀ π, PathOf DD (lty_ty t0) π → WrittenIndexBound DD Θ S M (lty_loc t0) π.
Proof.
  intros Hw. pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (EApp fn locs vs)) (τ := τr) t G Ω l Ω' Hw) as Hcc.
  pose proof Hw as (_ & Hv & Hc & Hdis & Hsb & _ & (Hlog & Hwf & Hswf & _) & _ & (Hty & Hu & Hsort & _)).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (EApp fn locs vs) (MkLTy τr l) Ω' Hv Hc)
    as (k & Ω0 & t0 & Ω0' & Hs & Hvk & Hck & HΩ & _).
  destruct (tinv_app (DD := DD) (FD := FD) k Θ G Ω0 fn locs vs t0 Ω0' Hvk Hck) as (ts & xs & ef & ks & -> & Hr & _).
  exists ts, xs, ef, ks, Ω0, t0, Ω0'. split_and!; [done|done|].
  assert (HobsJ : ObsAt DD Θ (ac_A Ω0) (loc_pos (lty_loc t0)) (OLoc (lty_loc t0))).
  { destruct G as [Γc Σc C], Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0']. unfold Rule_App in Hr. simpl in Hr. tauto. }
  destruct HΩ as (HA & HNe & HUe).
  assert (HobsR : ObsAt DD Θ (ac_A Ω) (loc_pos (lty_loc t0)) (OLoc (lty_loc t0)))
    by (unfold ObsAt in *; by apply (Observe_proper_1 (ac_A Ω0))).
  destruct (observe_region_root DD Θ (ac_A Ω) _ _ _ Hsort HobsR) as (E0 & HE0).
  assert (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) by (destruct Hdis as [_ H]; exact H).
  exact (lem_parta DD FD t Θ G Ω (fill E (EApp fn locs vs)) (MkLTy τr l) Ω' S M (b_atom b) (b_reg b)
    (ctx_addr E) ts xs ef Θ G Ω0 fn locs vs t0 Ω0' E0 Hwf Hlog Hv Hcc Hc Hsort (conj Hty Hu) Hswf Hsb Hout HE0
    ltac:(unfold label_at; by rewrite Hs) eq_refl HA HNe HUe).
Qed.
