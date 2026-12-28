(** * lem:claim-below at a configuration's call node

    At a configuration [⟨Θ;S;M;E[f [L⃗] v⃗]⟩] with a full witness
    ([CfgWFAt]), the T-App the descent selects at [E]'s address has every
    hypothesis of [lem_claim_below] derived, none assumed:
    - ⊢data, the write log and store well-formedness from [WfInv];
    - clause completeness from [CfgWFAt_clause_complete];
    - [A] and [M] of their sorts from [CfgFormation];
    - binder uniqueness and scope from the witness;
    - the output [U] at [ε] from discharge ([DischargedOutright]);
    - the observation at [R_out.ε]: T-App's own premise observes [L_out]
      at [ρ_out], so [R_out] carries a family, defined at [ε] by [A]'s sort
      ([observe_region_root]);
    - the six input components: [Γ, Σ, C] are the root's by the descent,
      [A] pointwise and [N], [U] by its [AlCtxEq].

    [claim_below_cfg] exports the call output's position typing
    ([TyAt Θ ρ_out τ], [τ] the result type) and, for every consumable
    [L_x^{ρ_out.π}] below the call output in the configuration's [U], the
    three bounds at the configuration's own store and map: the content of
    the D-App call invariant's claim-below component (Lean [ApSetup]'s
    [hcb], stated there at the position's type, which [TyAt] links to [τ]). The invariant's all-path written-index bound
    ([ApSetup]'s [hparta], lem:parta) is not derived and not assumed here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Names Envs Results.Envs
  Resolve Results.Resolve Traversal Results.Traversal Deriv Results.Deriv Chains Typing Results.Typing Admission
  Results.Admission Coherent Alloc Results.Alloc StoreWF Results.StoreWF CallOutput Results.Descent
  Results.Inversion Results.CfgClause Results.ClaimBelow.

(** A region with a location observed somewhere is observed at its root,
    [A] being of its sort. *)
Lemma observe_region_root DD Θ A R π l :
  AOfSort DD Θ A → Observe DD Θ A R π (OLoc l) → ∃ E0, Observe DD Θ A R [] (OLoc E0).
Proof.
  intros Hs (τR & f & L & HΘ & Hp & HA & Hf & ->)%Observe_loc_iff.
  destruct (Hs R f HA) as (τR' & HΘ' & Hdom). rewrite HΘ in HΘ'. injection HΘ' as <-.
  destruct (proj2 (Hdom []) (PathOf_nil _ _)) as [L0 HL0].
  exists (MkLoc L0 (MkPos R [])). apply Observe_loc_iff. exists τR, f, L0. split_and!; try done. apply PathOf_nil.
Qed.

(** lem:claim-below at the configuration's call node. *)
Theorem claim_below_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  ∃ ts xs ef ks Ω0 t0 Ω0',
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ω0'))) ks) ∧
    AlCtxEq Ω0 Ω ∧ TyAt DD Θ (loc_pos (lty_loc t0)) (lty_ty t0) ∧
    ∀ Lx π, PathOf DD (lty_ty t0) π → π ≠ [] → MkLoc Lx (pos_extend (loc_pos (lty_loc t0)) π) ∈ ac_U Ω →
      (∃ DC j τs, π = [MkKey DC j] ∧ InCtors DD (lty_ty t0) DC τs ∧ 1 ≤ j ∧ j ≤ num_factored τs (lty_ty t0)) ∧
      (∃ cx τx ce co,
         MRes DD Θ M (MkLoc Lx (pos_extend (loc_pos (lty_loc t0)) π)) cx ∧
         TyAt DD Θ (pos_extend (loc_pos (lty_loc t0)) π) τx ∧
         VWF DD S (pos_extend (loc_pos (lty_loc t0)) π) cx τx ce ∧ MRes DD Θ M (lty_loc t0) co ∧
         (∀ τπ π'', TypeAt DD (lty_ty t0) π τπ → PathOf DD τπ π'' →
            ∃ i i', root_at ce π'' = Some i ∧ root_at co (π ++ π'') = Some i' ∧ i ≤ i') ∧
         ∃ iπ, root_at co π = Some iπ ∧ cur_idx cx < iπ) ∧
      (∀ ce co, EndOf DD Θ S M (MkLoc Lx (pos_extend (loc_pos (lty_loc t0)) π)) ce → MRes DD Θ M (lty_loc t0) co →
         ∀ τπ π'', TypeAt DD (lty_ty t0) π τπ → PathOf DD τπ π'' →
           ∃ i i', root_at ce π'' = Some i ∧ root_at co (π ++ π'') = Some i' ∧ i ≤ i') ∧
      (∀ cx co iπ, MRes DD Θ M (MkLoc Lx (pos_extend (loc_pos (lty_loc t0)) π)) cx → MRes DD Θ M (lty_loc t0) co →
         root_at co π = Some iπ → cur_idx cx < iπ).
Proof.
  intros Hw. pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (EApp fn locs vs)) (τ := τr) t G Ω l Ω' Hw) as Hcc.
  pose proof Hw as (_ & Hv & Hc & Hdis & Hsb & _ & (Hlog & Hwf & Hswf & _) & _ & (Hty & Hu & Hsort & _)).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (EApp fn locs vs) (MkLTy τr l) Ω' Hv Hc)
    as (k & Ω0 & t0 & Ω0' & Hs & Hvk & Hck & HΩ & _).
  destruct (tinv_app (DD := DD) (FD := FD) k Θ G Ω0 fn locs vs t0 Ω0' Hvk Hck) as (ts & xs & ef & ks & -> & Hr & _).
  exists ts, xs, ef, ks, Ω0, t0, Ω0'. split_and!; [done|done| |].
  { destruct G as [Γc Σc C], Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0']. unfold Rule_App in Hr. simpl in Hr. tauto. }
  intros Lx π Hπ Hne HxU.
  (* the observation at [R_out.ε] *)
  assert (HobsJ : ObsAt DD Θ (ac_A Ω0) (loc_pos (lty_loc t0)) (OLoc (lty_loc t0))).
  { destruct G as [Γc Σc C], Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0']. unfold Rule_App in Hr. simpl in Hr.
    tauto. }
  destruct HΩ as (HA & HNe & HUe).
  assert (HobsR : ObsAt DD Θ (ac_A Ω) (loc_pos (lty_loc t0)) (OLoc (lty_loc t0)))
    by (unfold ObsAt in *; by apply (Observe_proper_1 (ac_A Ω0))).
  destruct (observe_region_root DD Θ (ac_A Ω) _ _ _ Hsort HobsR) as (E0 & HE0).
  assert (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) by (destruct Hdis as [_ H]; exact H).
  apply (lem_claim_below DD FD t Θ G Ω (fill E (EApp fn locs vs)) (MkLTy τr l) Ω' S M (b_atom b) (b_reg b)
    (ctx_addr E) ts xs ef Θ G Ω0 fn locs vs t0 Ω0' E0 Lx π Hwf Hlog Hv Hcc Hc Hsort (conj Hty Hu) Hswf Hsb Hout HE0);
    [unfold label_at; by rewrite Hs|done|done|done|done|done|done|done].
Qed.
