(** * lem:parta-shapes: classification of call-output written-index violations

    The Rocq counterpart of Lean's [lem_parta_shapes] ([Results/PartA.lean]).
    Under lem:call-safety's hypotheses, failure of the written-index bound
    at some path of the result type yields a non-empty [π_b ∈ paths(τ)] and
    a consumable member [L_w^{ρ_out.π_b} ∈ U] whose root cell
    [ρ_out.π_b[M(L_w)(ε)]] is written at or above [i_{π_b}] and carries the
    greatest stamp among the written cells [ρ_out.π'[i]] with
    [π' ∈ paths(τ)] and [i ≥ i_{π'}].

    Definedness first: lem:call-safety gives [M(L_out)] and every [i_π]
    ([OutDefined]). The failed relational bound at [π] is then read at that
    [i_π] ([OutIdx] is functional): [i_π ≤ MaxIdx], and [MaxIdx] is attained
    at a written index ([max_idx_attained]), which is the violating cell.
    The bound at [ε] (lem:call-safety) leaves no violating cell at the base
    path [ε]; lem:max-stamp, at the member [L_out] with its [N] reading of
    the member boundary, classifies the greatest. Neither lem:claim-below
    nor lem:parta is read. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Resolve Results.Resolve
  Traversal Results.Traversal Chains Alloc Results.Alloc Typing StoreWF CallOutput Results.CallSafety
  Results.MaxStamp.

Section shapes.
  Context {DD : Decls} {Θ : Theta}.

  Lemma OutIdx_of_res M lout c π i : MRes DD Θ M lout c → root_at c π = Some i → OutIdx DD Θ M lout π i.
  Proof.
    intros Hc Hi. unfold root_at in Hi. destruct (proj c π) as [c'|] eqn:Hp; [|done]. injection Hi as <-.
    by exists c, c'.
  Qed.

  Lemma res_of_OutIdx M lout c π i : MAtomsUnique M → MRes DD Θ M lout c → OutIdx DD Θ M lout π i → root_at c π = Some i.
  Proof.
    intros Hu Hc (c1 & c1' & H1 & P1 & <-). rewrite (MRes_functional _ _ _ _ Hu H1 Hc) in P1.
    unfold root_at. by rewrite P1.
  Qed.

  (** lem:parta-shapes. *)
  Theorem lem_parta_shapes S M Σ C A N U lout τ :
    WfDecl DD → WLog (AllocPos DD Θ M) S → MWF DD Θ M → StoreWF DD Θ Σ C A N U M S →
    lout ∈ N → ObsAt DD Θ A (loc_pos lout) (OLoc lout) → TyAt DD Θ (loc_pos lout) τ → ¬ InFieldLinks C lout →
    (∀ πc, PathOf DD τ πc → πc ≠ [] →
       ¬ InFieldLinks C (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc)) ∧
       ¬ InSources C (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc))) →
    (∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N → Lx = loc_atom lout) →
    (∃ π, PathOf DD τ π ∧ ¬ WrittenIndexBound DD Θ S M lout π) →
    ∃ πb, πb ≠ [] ∧ PathOf DD τ πb ∧
      ∃ lw cw co ib nb, lw ∈ U ∧ loc_pos lw = pos_extend (loc_pos lout) πb ∧ MRes DD Θ M lw cw ∧
        MRes DD Θ M lout co ∧ OutIdx DD Θ M lout πb ib ∧
        cur_idx cw ∈ written_at S (pos_extend (loc_pos lout) πb) ∧ ib ≤ cur_idx cw ∧
        Stamp S (MkAddr (pos_extend (loc_pos lout) πb) (cur_idx cw)) nb ∧
        ∀ π' i i' n, PathOf DD τ π' → i ∈ written_at S (pos_extend (loc_pos lout) π') →
          OutIdx DD Θ M lout π' i' → i' ≤ i → Stamp S (MkAddr (pos_extend (loc_pos lout) π') i) n → n ≤ nb.
  Proof.
    intros Hwf Hlog HM Hswf H1 H2 H3 H4 H5 H6 (π & Hπ & Hf).
    destruct (lem_call_safety S M Σ C A N U lout τ Hwf Hlog HM Hswf H1 H2 H3 H4 H5 H6)
      as ([co Hco] & [_ Hdef] & Hwib & _).
    pose proof Hswf as (_ & _ & _ & _ & Hwalk & Hcover & _ & _ & _ & Hno & Hcut & _).
    (* no violating cell at the base path [ε] *)
    assert (Hnone : ∀ i k, i ∈ written_at S (pos_extend (loc_pos lout) []) → root_at co [] = Some k → i < k).
    { intros i k Hi Hk. pose proof (Hwib k (OutIdx_of_res M lout co [] k Hco Hk)) as Hw.
      pose proof (max_idx_upper S _ i Hi). lia. }
    (* the failed bound at [π], read at its defined [i_π] *)
    destruct (Hdef π Hπ) as (iπ & Hiπ).
    assert (Hle : (Z.of_nat iπ ≤ max_idx S (pos_extend (loc_pos lout) π))%Z).
    { destruct (Z_le_gt_dec (Z.of_nat iπ) (max_idx S (pos_extend (loc_pos lout) π))) as [?|Hgt]; [done|].
      exfalso. apply Hf. intros i' Hi'. by rewrite (OutIdx_functional M lout π i' iπ (proj2 HM) Hi' Hiπ). }
    destruct (max_idx_attained S (pos_extend (loc_pos lout) π)) as [Hm|(iw & Hiw & Hm)]; [lia|].
    assert (Hsome : ∃ π' i, Violating (DD := DD) S (loc_pos lout) τ co [] π' i).
    { exists π, iw. split_and!; [apply prefix_nil|done|done|]. exists iπ.
      split; [exact (res_of_OutIdx M lout co π iπ (proj2 HM) Hco Hiπ)|lia]. }
    destruct (max_stamp_core (DD := DD) (Θ := Θ) S M N U lout co τ [] Hwf Hlog HM Hwalk Hcover Hno Hcut
      ltac:(set_solver) (or_introl (conj H1 Hco)) H3 (PathOf_nil _ _) Hnone Hsome)
      as (πb & kb & nb & (_ & Hπb & Hkb & k & Hk & Hge) & Hsb & Hmax & lw & cw & Hlw & Hpw & Hcw & <-).
    assert (Hne : πb ≠ []) by (intros ->; specialize (Hnone _ _ Hkb Hk); lia).
    exists πb. split_and!; [done|done|].
    exists lw, cw, co, k, nb. split_and!; [done|done|done|done|exact (OutIdx_of_res M lout co πb k Hco Hk)|done|done|done|].
    intros π' i i' n Hπ' Hi Hi' Hii' Hs. apply (Hmax π' i n); [|done].
    split_and!; [apply prefix_nil|done|done|]. exists i'. split; [exact (res_of_OutIdx M lout co π' i' (proj2 HM) Hco Hi')|done].
  Qed.
End shapes.
