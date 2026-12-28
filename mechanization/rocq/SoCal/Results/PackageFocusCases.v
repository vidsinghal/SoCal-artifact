(** * The focused nodes of the packages proved so far

    Every contraction package proved so far is stated at the empty
    context: D-App ([lem_preservation_ap_package]), D-Let-Val
    ([lem_preservation_lv_package]), D-LetRegion
    ([lem_preservation_lr_package]) and D-LetLoc-Start
    ([lem_preservation_ls_package]). There the focused nodes are the two
    roots, and the pending update and the reduct's typing are read
    directly ([package_hole_root]). Three things are kept apart:
    - the step metadata: [DAppStepOf], [LetValStepOf], [LetRegionStepOf],
      [StartStepOf];
    - the contextual reduction: at the empty context, the basic step
      itself;
    - the typing trees and their focused occurrences.
    The packages proved later read [package_hole_root] beside their own
    theorems ([lt_focus], [lf_focus], [la_focus], [ca_focus], [dc_focus]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Envs Resolve Traversal Deriv Chains Typing
  Results.Typing Admission Coherent Alloc StoreWF Package Results.Descent Dynamic Results.PackageFocus
  Results.DAppPackage Results.Rooted Results.ApRooted Results.PreservationAP Results.PreservationLV
  Results.LRBridge Results.PreservationLR Results.LSBridge Results.PreservationLS.

(** A package at the empty context, read at its roots. *)
Corollary package_hole_root DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout sd :
  ReductPackage DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout CHole sd →
  ∃ N'' D'' jB'', TValid DD FD D'' ∧ subtree_at Dstep (ctx_addr CHole) = Some Dstep ∧
    subtree_at D'' (ctx_addr CHole) = Some D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = e'' ∧ ac_N (ej_in jB'') = N'' ∧
    PendUp DD (sd_row sd) Dstep N''.
Proof.
  intros (Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hpkg).
  destruct (package_focus_hole (DD := DD) (FD := FD) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg)
    as (H1 & H2 & HP & _).
  destruct (package_ctx_clauses (DD := DD) (FD := FD) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg)
    as (Hv & Hc & _ & _).
  eexists N'', D'', _. split_and!; [done|done|done|exact Hc|done|done|done].
Qed.

Corollary ap_focus DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt Θ' S' M' r' :
  APHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (EApp fn locs vs) Θ' S' M' r' →
  ∃ sd, DAppStepOf FD (EApp fn locs vs) r' sd ∧
    ∃ N'' D'' jB'', TValid DD FD D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
      PendUp DD (sd_row sd) Dstep N''.
Proof.
  intros H Hst. destruct (lem_preservation_ap_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (sd & Hsd & Hpkg).
  exists sd. split; [done|]. destruct (package_hole_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg)
    as (N'' & D'' & jB'' & Hv & _ & _ & Hc & He & HN & HP). by exists N'', D'', jB''.
Qed.

Corollary lv_focus DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω x t1 v e2 τ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 (EVal v) e2) τ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELet x t1 (EVal v) e2) Θ' S' M' r' →
  LetValStepOf FD Θ S M Eout (ELet x t1 (EVal v) e2) r' lv_sd ∧
  ∃ N'' D'' jB'', TValid DD FD D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
    PendUp DD PR_Same Dstep N''.
Proof.
  intros H Hst. destruct (lem_preservation_lv_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (Hsd & Hpkg). split; [done|].
  destruct (package_hole_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (N'' & D'' & jB'' & Hv & _ & _ & Hc & He & HN & HP).
  by exists N'', D'', jB''.
Qed.

Corollary lr_focus DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω R τ e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetRegion R τ e) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetRegion R τ e) Θ' S' M' r' →
  ∃ Rf, LetRegionStepOf Θ Θ' (ELetRegion R τ e) r' (lr_sd R Rf) ∧
    ∃ N'' D'' jB'', TValid DD FD D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
      PendUp DD PR_Same Dstep N''.
Proof.
  intros H Hst. destruct (lem_preservation_lr_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (Rf & Hsd & Hpkg).
  exists Rf. split; [done|].
  destruct (package_hole_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (N'' & D'' & jB'' & Hv & _ & _ & Hc & He & HN & HP).
  by exists N'', D'', jB''.
Qed.

Corollary ls_focus DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω L R τ e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) Θ' S' M' r' →
  (∀ x, x ∈ Ntgt → loc_atom x ≠ L) →
  (∀ Lf c, M !! MkLoc Lf (MkPos R []) = None → M' = <[MkLoc Lf (MkPos R []) := c]> M →
     ∀ x, x ∈ Ntgt → loc_atom x ≠ Lf) →
  ∃ Lf, StartStepOf M M' (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) r' (ls_sd L Lf R τ) ∧
    ∃ N'' D'' jB'', TValid DD FD D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = r' ∧ ac_N (ej_in jB'') = N'' ∧
      PendUp DD (PR_Start Lf R) Dstep N''.
Proof.
  intros H Hst HNL HNLf.
  destruct (lem_preservation_ls_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst HNL HNLf)
    as (Lf & Hsd & Hpkg).
  exists Lf. split; [done|].
  destruct (package_hole_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (N'' & D'' & jB'' & Hv & _ & _ & Hc & He & HN & HP).
  by exists N'', D'', jB''.
Qed.
