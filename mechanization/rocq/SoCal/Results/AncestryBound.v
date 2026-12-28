(** * lem:ancestry-bound: construction ancestry bounds cursor indices

    The Rocq counterpart of Lean's [lem_ancestry_bound]
    ([Results/AncestryBound.lean]).

    Construction ancestry is [ConstrAncestor C ly lx] ([Package.v],
    def:construction-ancestry): a predecessor walk [rtc (λ a b, Pred C b a)
    lx la], each step from a location to the predecessor its own [C] entry
    names (so [L_anc,k] is a successor of [L_anc,k+1], the source's order),
    every link at [lx]'s position; then either [ly = la] or the one move to
    the location on [la]'s atom at a proper prefix position.

    Exports.
    - The shapes: [ConstrAncestor_refl] (zero links, no move),
      [ConstrAncestor_chain] (links, no move), [ConstrAncestor_prefix]
      (links, then the move); [ConstrAncestor_cases] (these are all).
    - [pred_walk_pos]: the walk stays at [lx]'s position;
      [pred_walk_resolved]: along a walk of one or more links, realization
      resolves every link, [lx] included, with no resolution hypothesis
      (zero links is [lx] alone).
    - A. [ancestry_chain_le]: the walk's far end's root index is at or below
      [M(L_x)]'s (lem:chain-forward, one link at a time, at [ε]).
    - B. [ancestry_prefix_eq]: the move is an equality of cursors:
      [M(L_y)↓π₁ = M(L_anc,n)] (def:mresolve's projection, at the one key of
      the atom). It takes the ancestor's resolution as a hypothesis:
      resolution at [L_anc,n^{R.π}] does not give it at [L_anc,n^{R.π₀}].
    - C. [ancestry_bound_core]: the composition, from swf:constraints
      ([CReal]), a write-once store and the location map's sort only;
      [ancestry_bound_proj]: the same read at any projection (the form
      def:writes-forward reads).
    - [lem_ancestry_bound]: source-facing, with the TeX's [⊢wfdecl] (unused),
      the write log and store well-formedness, [M] defined at both
      locations: the resolutions exhibited and the bound at every
      resolution.

    Not assumed: typing, a derivation, rootedness, a constructor or a
    configuration. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Syntax Envs Resolve Results.Resolve Traversal
  Typing Results.Typing Chains Alloc Results.Alloc StoreWF Package Results.ChainForward.

(** ** The shapes of construction ancestry *)

Section shapes.
  Context (C : CEnv).

  Lemma pred_walk_pos lx la : rtc (λ a b, Pred C b a) lx la → loc_pos la = loc_pos lx.
  Proof. induction 1 as [|a b c Hab _ IH]; [done|]. destruct Hab as [Hp _]. by rewrite IH, Hp. Qed.

  (** Zero links and no move: [L_x] is its own construction ancestor. *)
  Lemma ConstrAncestor_refl lx : ConstrAncestor C lx lx.
  Proof. exists lx. split; [apply rtc_refl|by left]. Qed.

  (** Same-position chain ancestry: the walk's far end. *)
  Lemma ConstrAncestor_chain lx la : rtc (λ a b, Pred C b a) lx la → ConstrAncestor C la lx.
  Proof. intros Hw. exists la. split; [done|by left]. Qed.

  (** Proper-prefix ancestry: the walk, then the one move. *)
  Lemma ConstrAncestor_prefix lx la ly π1 :
    rtc (λ a b, Pred C b a) lx la → loc_atom ly = loc_atom la → pos_region (loc_pos ly) = pos_region (loc_pos la) →
    π1 ≠ [] → pos_path (loc_pos la) = pos_path (loc_pos ly) ++ π1 → ConstrAncestor C ly lx.
  Proof. intros Hw Ha Hr Hne Hp. exists la. split; [done|]. right. split_and!; [done|done|]. by exists π1. Qed.

  (** Every construction ancestor has one of these shapes, its walk at
      [lx]'s position. *)
  Lemma ConstrAncestor_cases ly lx : ConstrAncestor C ly lx →
    ∃ la, rtc (λ a b, Pred C b a) lx la ∧ loc_pos la = loc_pos lx ∧
      (ly = la ∨ ∃ π1, π1 ≠ [] ∧ loc_atom ly = loc_atom la ∧ pos_region (loc_pos ly) = pos_region (loc_pos lx) ∧
                       pos_path (loc_pos lx) = pos_path (loc_pos ly) ++ π1).
  Proof.
    intros (la & Hw & [->|(Ha & Hr & π1 & Hne & Hp)]); exists la; pose proof (pred_walk_pos _ _ Hw) as Hpos;
      (split; [done|]); (split; [done|]); [by left|right].
    exists π1. rewrite <-Hpos. by split_and!.
  Qed.
End shapes.

Section bound.
  Context {DD : Decls} {Θ : Theta}.

  (** Along a walk of one or more links, realization resolves every link:
      the source's "[M] answers along the whole chain without further
      assumption". Zero links is [lx] alone. *)
  Lemma pred_walk_resolved St C M lx la :
    CReal DD Θ St C M → rtc (λ a b, Pred C b a) lx la → la = lx ∨ (MDef DD Θ M lx ∧ MDef DD Θ M la).
  Proof.
    intros Hcr Hw. induction Hw as [|a b c Hab Hw IH]; [by left|right].
    destruct (Pred_defined St C M b a Hcr Hab) as [Hb Ha]. split; [done|].
    destruct IH as [->|[_ Hc]]; done.
  Qed.

  (** A. The walk's far end's root index is at or below [M(L_x)]'s. *)
  Theorem ancestry_chain_le St C M lx la :
    WriteOnce St → CReal DD Θ St C M → MWF DD Θ M → rtc (λ a b, Pred C b a) lx la →
    ∀ cx ca, MRes DD Θ M lx cx → MRes DD Θ M la ca → cur_idx ca ≤ cur_idx cx.
  Proof.
    intros Hwo Hcr HM Hw. induction Hw as [a|a b c Hab Hw IH]; intros cx ca Hcx Hca.
    - by rewrite (MRes_functional _ _ _ _ (proj2 HM) Hca Hcx).
    - destruct (Pred_defined St C M b a Hcr Hab) as [[cb Hcb] _].
      pose proof (IH cb ca Hcb Hca) as H1.
      destruct (MRes_typed M b cb (proj1 HM) Hcb) as (τR & τb & HΘ & Hτb & _).
      destruct (succ_index_le St C M b a τb [] cb cx Hwo Hcr HM Hab ltac:(by exists τR) (PathOf_nil _ _) Hcb Hcx)
        as (i & i' & Hi & Hi' & Hle).
      rewrite root_at_nil in Hi, Hi'. injection Hi as <-. injection Hi' as <-. lia.
  Qed.

  (** B. The prefix move is an equality of cursors: both are positions of
      the one binding of the atom. *)
  Theorem ancestry_prefix_eq M la ly π1 ca cy :
    MWF DD Θ M → loc_atom ly = loc_atom la → pos_region (loc_pos ly) = pos_region (loc_pos la) →
    pos_path (loc_pos la) = pos_path (loc_pos ly) ++ π1 →
    MRes DD Θ M la ca → MRes DD Θ M ly cy → proj cy π1 = Some ca.
  Proof.
    intros [Hty Hu] Ha Hr Hp Hca Hcy.
    destruct (MRes_typed M la ca Hty Hca) as (τR & τa & HΘ & Hτa & _).
    rewrite Hp in Hτa. destruct (TypeAt_app_inv _ _ _ _ Hτa) as (τ0 & Ht0 & Ht1).
    destruct ly as [Ly [R πy]], la as [La [Ra πa]]. simpl in *. subst La Ra πa.
    destruct (MRes_proj M Ly R πy cy τR τ0 π1 Hty Hcy HΘ Ht0 (TypeAt_PathOf _ _ _ Ht1)) as (c2 & Hc2 & Hr2).
    by rewrite (MRes_functional _ _ _ _ Hu Hr2 Hca) in Hc2.
  Qed.

  (** C. The composition: lem:ancestry-bound from swf:constraints, a
      write-once store and the location map's sort. *)
  Theorem ancestry_bound_core St C M ly lx π1 cx cy :
    WriteOnce St → CReal DD Θ St C M → MWF DD Θ M →
    ConstrAncestor C ly lx → pos_path (loc_pos lx) = pos_path (loc_pos ly) ++ π1 →
    MRes DD Θ M lx cx → MRes DD Θ M ly cy →
    ∃ c1, proj cy π1 = Some c1 ∧ cur_idx c1 ≤ cur_idx cx.
  Proof.
    intros Hwo Hcr HM (la & Hw & Hcase) Hπ Hcx Hcy.
    pose proof (pred_walk_pos C _ _ Hw) as Hpos.
    destruct Hcase as [->|(Ha & Hr & π1' & _ & Hp)].
    - (* no move: [π₁ = ε] *)
      rewrite <-Hpos in Hπ. assert (π1 = []) as -> by (apply (app_inv_head (pos_path (loc_pos la)) π1 []);
        by rewrite app_nil_r, <-Hπ).
      exists cy. rewrite proj_nil. split; [done|]. exact (ancestry_chain_le St C M lx la Hwo Hcr HM Hw cx cy Hcx Hcy).
    - (* the move: [π₁] is the move's own suffix *)
      rewrite <-Hpos in Hπ. rewrite Hp in Hπ. apply app_inv_head in Hπ. subst π1'.
      assert (Hla : ∃ ca, MRes DD Θ M la ca).
      { destruct (pred_walk_resolved St C M lx la Hcr Hw) as [->|[_ Hd]]; [by exists cx|exact Hd]. }
      destruct Hla as [ca Hca].
      exists ca. split; [exact (ancestry_prefix_eq M la ly π1 ca cy HM Ha Hr Hp Hca Hcy)|].
      exact (ancestry_chain_le St C M lx la Hwo Hcr HM Hw cx ca Hcx Hca).
  Qed.

  (** The same at any projection of [M(L_y)] along [π₁]: the reading
      def:writes-forward quantifies over. *)
  Corollary ancestry_bound_proj St C M ly lx π1 cx cy c' :
    WriteOnce St → CReal DD Θ St C M → MWF DD Θ M →
    ConstrAncestor C ly lx → pos_path (loc_pos lx) = pos_path (loc_pos ly) ++ π1 →
    MRes DD Θ M lx cx → MRes DD Θ M ly cy → proj cy π1 = Some c' → cur_idx c' ≤ cur_idx cx.
  Proof.
    intros Hwo Hcr HM Hanc Hπ Hcx Hcy Hc'.
    destruct (ancestry_bound_core St C M ly lx π1 cx cy Hwo Hcr HM Hanc Hπ Hcx Hcy) as (c1 & Hc1 & Hle).
    rewrite Hc' in Hc1. by injection Hc1 as ->.
  Qed.

  (** lem:ancestry-bound, source-facing: the TeX's hypotheses ([⊢wfdecl]
      unused; of store well-formedness only swf:constraints is read; of the
      write log only write-once). The resolutions are exhibited and the
      bound holds at every resolution. *)
  Theorem lem_ancestry_bound St (Σ : LocSet) C A (N U : LocSet) M ly lx π1 :
    WfDecl DD → WLog (AllocPos DD Θ M) St → StoreWF DD Θ Σ C A N U M St → MWF DD Θ M →
    MDef DD Θ M lx → MDef DD Θ M ly → ConstrAncestor C ly lx →
    pos_path (loc_pos lx) = pos_path (loc_pos ly) ++ π1 →
    ∃ cx cy c1, MRes DD Θ M lx cx ∧ MRes DD Θ M ly cy ∧ proj cy π1 = Some c1 ∧ cur_idx c1 ≤ cur_idx cx ∧
      ∀ cx' cy', MRes DD Θ M lx cx' → MRes DD Θ M ly cy' →
        ∃ c1', proj cy' π1 = Some c1' ∧ cur_idx c1' ≤ cur_idx cx'.
  Proof.
    intros _ [_ Hwo] Hswf HM [cx Hcx] [cy Hcy] Hanc Hπ.
    pose proof (proj1 (proj2 Hswf)) as Hcr.
    destruct (ancestry_bound_core St C M ly lx π1 cx cy Hwo Hcr HM Hanc Hπ Hcx Hcy) as (c1 & Hc1 & Hle).
    exists cx, cy, c1. split_and!; [done|done|done|done|].
    intros cx' cy' Hcx' Hcy'. exact (ancestry_bound_core St C M ly lx π1 cx' cy' Hwo Hcr HM Hanc Hπ Hcx' Hcy').
  Qed.
End bound.
