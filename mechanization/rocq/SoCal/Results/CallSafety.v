(** * Call-output cursor safety (lem:call-safety, lem:call-safety-b)

    The Rocq counterpart of Lean's [lem_call_safety] and
    [lem_call_safety_b] ([Results/Cursor.lean]), and of
    [writtenIndexBound_iff] ([Results/PartA.lean]), over
    [SoCal.CallOutput]'s relational bounds: no default cursor or index is
    read where resolution or projection is undefined.

    - [wib_iff], [wib_iff_defined]: the written-index bound at [π] holds
      exactly when every written index of [S(ρ_out.π)] is below [i_π];
      the second form with [i_π]'s existence explicit.
    - [call_out_cursor]: a resolution [c] of [L_out] at a typed position
      projects at every path [π] of its type, to a resolution of
      [L_out^{ρ_out.π}] itself (the coherent descendant projections later
      work reads).
    - [call_safety_core]: resolution, the projections, the root
      written-index bound and root pending separation, from the clauses
      they read: awf:entry (resolution, and (b) at the pending output),
      swf:entry-max, swf:chains' first and third conjuncts, the map's typed
      keys and distinct key atoms; and T-App's premises 1–4. Premise 5,
      swf:nursery and awf:entry-written are not read.
    - [call_safety_b_core]: separation at every nonempty path, from
      premise 6 alone.
    - [lem_call_safety], [lem_call_safety_b]: the source's statements, at
      [⊢data], a write log at the allocated positions, a location map of
      its sort, store well-formedness (whose clause swf:allocation is
      allocation well-formedness) and premises 1–6.
    - [call_safety_cfg]: at the T-App node lem:descent selects in a
      configuration witness, every hypothesis derived; the resolved output
      cursor, its descendant projections, the root written-index bound and
      separation at every path of the result type.

    Not claimed: the written-index bound at a nonempty path. It does not
    follow from root safety; it is lem:parta's. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Admission Coherent Alloc Results.Alloc StoreWF Results.StoreWF CallOutput
  Results.Descent Results.Inversion.

Section bounds.
  Context {DD : Decls} {Θ : Theta}.

  Lemma OutIdx_functional M lout π i1 i2 :
    MAtomsUnique M → OutIdx DD Θ M lout π i1 → OutIdx DD Θ M lout π i2 → i1 = i2.
  Proof.
    intros Hu (c1 & c1' & H1 & P1 & <-) (c2 & c2' & H2 & P2 & <-).
    rewrite (MRes_functional _ _ _ _ Hu H2 H1) in P2. congruence.
  Qed.

  Lemma OutIdx_nil M lout c i : MAtomsUnique M → MRes DD Θ M lout c → OutIdx DD Θ M lout [] i → i = cur_idx c.
  Proof.
    intros Hu Hc (c1 & c1' & H1 & P1 & <-). rewrite (MRes_functional _ _ _ _ Hu H1 Hc) in P1.
    simpl in P1. by injection P1 as <-.
  Qed.

  (** The bound at [π] is every written index of [S(ρ_out.π)] below [i_π]. *)
  Theorem wib_iff S M lout π :
    WrittenIndexBound DD Θ S M lout π ↔
    ∀ i, OutIdx DD Θ M lout π i → ∀ j, j ∈ written_at S (pos_extend (loc_pos lout) π) → j < i.
  Proof.
    split.
    - intros H i Hi j Hj. specialize (H i Hi). pose proof (max_idx_upper _ _ _ Hj). lia.
    - intros H i Hi. destruct (max_idx_attained S (pos_extend (loc_pos lout) π)) as [->|(j & Hj & ->)]; [lia|].
      specialize (H i Hi j Hj). lia.
  Qed.

  (** The same, with [i_π]'s existence explicit. *)
  Corollary wib_iff_defined S M lout π :
    MAtomsUnique M →
    (∃ i, OutIdx DD Θ M lout π i ∧ (Z.of_nat i > max_idx S (pos_extend (loc_pos lout) π))%Z) ↔
    (∃ i, OutIdx DD Θ M lout π i ∧ ∀ j, j ∈ written_at S (pos_extend (loc_pos lout) π) → j < i).
  Proof.
    intros Hu. split; intros (i & Hi & H); exists i; split; try done.
    - apply (proj1 (wib_iff S M lout π)); [|done].
      intros i' Hi'. by rewrite (OutIdx_functional _ _ _ _ _ Hu Hi' Hi).
    - apply (proj2 (wib_iff S M lout π)); [|done].
      intros i' Hi'. by rewrite (OutIdx_functional _ _ _ _ _ Hu Hi' Hi).
  Qed.

  (** A resolution at a typed position projects at every path of its type,
      to a resolution of the descendant position. *)
  Theorem call_out_cursor M lout τ c :
    MKeysTyped DD Θ M → MRes DD Θ M lout c → TyAt DD Θ (loc_pos lout) τ →
    ∀ π, PathOf DD τ π →
      ∃ c', proj c π = Some c' ∧ MRes DD Θ M (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) π)) c'.
  Proof.
    intros Hty Hc (τR & HΘ & Ht) π Hp. destruct lout as [L [R π0]]. simpl in *.
    by destruct (MRes_proj M L R π0 c τR τ π Hty Hc HΘ Ht Hp) as (c' & Hc' & Hr); exists c'.
  Qed.

  Lemma OutDefined_of_cursor M lout τ c :
    MKeysTyped DD Θ M → MRes DD Θ M lout c → TyAt DD Θ (loc_pos lout) τ → OutDefined DD Θ M lout τ.
  Proof.
    intros Hty Hc Hτ. split; [by exists c|]. intros π Hp.
    destruct (call_out_cursor M lout τ c Hty Hc Hτ π Hp) as (c' & Hc' & _). exists (cur_idx c'). by exists c, c'.
  Qed.
End bounds.

(** ** Field-only chains at a position *)

Lemma lookup_last {A} (l : list A) x : last l = Some x → l !! (length l - 1) = Some x.
Proof. intros H. rewrite last_lookup in H. by replace (length l - 1) with (pred (length l)) by lia. Qed.

(** A field-only chain's two ends are one location, or its first is a
    source and its last a field link. *)
Lemma FieldPosChain_ends C ρ ls l0 lk :
  FieldPosChain C ρ ls → head ls = Some l0 → last ls = Some lk →
  l0 = lk ∨ (InSources C l0 ∧ InFieldLinks C lk).
Proof.
  intros [[Hne [_ _]] Hf] Hh Hl. destruct ls as [|a [|b ls]]; [done| |].
  - simpl in Hh, Hl. injection Hh as <-. injection Hl as <-. by left.
  - right. simpl in Hh. injection Hh as <-. split.
    + destruct (Hf 0 a b eq_refl eq_refl) as (_ & K & k & t & HC). exists b, (LAdvField a K k t). by split.
    + apply lookup_last in Hl. set (n := length (a :: b :: ls)) in *.
      assert (Hn : n - 1 = S (n - 2)) by (unfold n; simpl; lia).
      destruct (lookup_lt_is_Some_2 (a :: b :: ls) (n - 2)) as [x Hx]; [unfold n; simpl; lia|].
      rewrite Hn in Hl. destruct (Hf _ x lk Hx Hl) as (_ & K & k & t & HC). by exists x, K, k, t.
Qed.

(** ** The two lemmas *)

Section safety.
  Context {DD : Decls} {Θ : Theta}.

  (** lem:call-safety's conclusions from the clauses they read. *)
  Theorem call_safety_core S M A N C lout τ :
    MKeysTyped DD Θ M → MAtomsUnique M →
    AllocEntry DD Θ S M A N → EntryMax DD Θ A M N → ChainsRoots DD Θ C M N → ChainsEntry DD Θ C A N →
    lout ∈ N → ObsAt DD Θ A (loc_pos lout) (OLoc lout) → TyAt DD Θ (loc_pos lout) τ → ¬ InFieldLinks C lout →
    (∃ c, MRes DD Θ M lout c ∧
       ∀ π, PathOf DD τ π →
         ∃ c', proj c π = Some c' ∧ MRes DD Θ M (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) π)) c') ∧
    OutDefined DD Θ M lout τ ∧ WrittenIndexBound DD Θ S M lout [] ∧ PendingSeparation DD Θ M N lout [].
  Proof.
    intros Hty Hu Hent Hmax Hroots Hentry H1 H2 H3 H4.
    destruct lout as [L [R π0]]. unfold ObsAt in H2. simpl in *.
    destruct (Hent R π0 _ H2) as (c & τ' & Hc & _ & _ & Hpend).
    specialize (Hpend H1). unfold EntryPending in Hpend.
    split_and!.
    - exists c. split; [done|]. exact (call_out_cursor M (MkLoc L (MkPos R π0)) τ c Hty Hc H3).
    - exact (OutDefined_of_cursor M (MkLoc L (MkPos R π0)) τ c Hty Hc H3).
    - intros i Hi. rewrite (OutIdx_nil M _ c i Hu Hc Hi). unfold pos_extend. simpl. by rewrite app_nil_r.
    - intros i [Lx q] cx Hi HxN Hq Hne Hcx. rewrite (OutIdx_nil M _ c i Hu Hc Hi).
      unfold pos_extend in Hq, Hne. simpl in Hq, Hne. rewrite app_nil_r in Hq, Hne. simpl in Hq. subst q.
      assert (Hle : cur_idx cx ≤ cur_idx c) by exact (Hmax R π0 (MkLoc L (MkPos R π0)) (MkLoc Lx (MkPos R π0)) cx c H2 HxN eq_refl Hcx Hc).
      destruct (decide (cur_idx cx < cur_idx c)) as [Hlt|Hge]; [done|exfalso].
      assert (Heq : cur_idx cx = cur_idx c) by lia.
      destruct (proj1 (Hroots (MkLoc Lx (MkPos R π0)) (MkLoc L (MkPos R π0)) cx c HxN H1 eq_refl Hcx Hc) Heq)
        as (ls & l0 & lk & Hch & Hh & Hl & Hends).
      destruct (FieldPosChain_ends C _ ls l0 lk Hch Hh Hl) as [<-|[Hs Hf]].
      + destruct Hends as [[E1 E2]|[E1 E2]]; apply Hne; congruence.
      + destruct Hends as [[-> ->]|[-> ->]].
        * by apply H4.
        * by apply (Hentry R π0 _ H2 H1).
  Qed.

  (** lem:call-safety-b's conclusion from premise 6 alone. *)
  Theorem call_safety_b_core M N lout τ :
    (∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N → Lx = loc_atom lout) →
    ∀ π, PathOf DD τ π → π ≠ [] → PendingSeparation DD Θ M N lout π.
  Proof.
    intros H6 π Hp Hne i [Lx q] cx _ HxN Hq Hneq _. simpl in Hq. subst q. exfalso. apply Hneq.
    by rewrite (H6 π Hp Hne Lx HxN).
  Qed.

  (** lem:call-safety, as stated. *)
  Theorem lem_call_safety S M Σ C A N U lout τ :
    WfDecl DD → WLog (AllocPos DD Θ M) S → MWF DD Θ M → StoreWF DD Θ Σ C A N U M S →
    (* T-App's premises *)
    lout ∈ N → ObsAt DD Θ A (loc_pos lout) (OLoc lout) → TyAt DD Θ (loc_pos lout) τ → ¬ InFieldLinks C lout →
    (∀ πc, PathOf DD τ πc → πc ≠ [] →
       ¬ InFieldLinks C (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc)) ∧
       ¬ InSources C (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc))) →
    (∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N → Lx = loc_atom lout) →
    MDef DD Θ M lout ∧ OutDefined DD Θ M lout τ ∧
    WrittenIndexBound DD Θ S M lout [] ∧ PendingSeparation DD Θ M N lout [].
  Proof.
    intros _ _ [Hty Hu] (_ & _ & [_ Hent] & _ & _ & _ & _ & [Hroots [_ Hentry]] & Hmax & _) H1 H2 H3 H4 _ _.
    destruct (call_safety_core S M A N C lout τ Hty Hu Hent Hmax Hroots Hentry H1 H2 H3 H4)
      as ((c & Hc & _) & Hd & Hw & Hs).
    split_and!; [by exists c|done|done|done].
  Qed.

  (** lem:call-safety-b, as stated. *)
  Theorem lem_call_safety_b S M Σ C A N U lout τ :
    WfDecl DD → WLog (AllocPos DD Θ M) S → MWF DD Θ M → StoreWF DD Θ Σ C A N U M S →
    lout ∈ N → ObsAt DD Θ A (loc_pos lout) (OLoc lout) → TyAt DD Θ (loc_pos lout) τ → ¬ InFieldLinks C lout →
    (∀ πc, PathOf DD τ πc → πc ≠ [] →
       ¬ InFieldLinks C (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc)) ∧
       ¬ InSources C (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) πc))) →
    (∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N → Lx = loc_atom lout) →
    ∀ π, PathOf DD τ π → π ≠ [] → PendingSeparation DD Θ M N lout π.
  Proof. intros _ _ _ _ _ _ _ _ _ H6. by apply call_safety_b_core. Qed.
End safety.

(** ** At a configuration's call node *)

(** At the T-App node lem:descent selects for the redex [f [locs] (vs)] of a
    configuration witness: the node's own premises, its input contexts those
    of the configuration, and every safety hypothesis derived ([CfgWFAt]'s
    store well-formedness and formation). *)
Theorem call_safety_cfg DD FD b Θ S M E fn locs vs τr t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  ∃ ts xs ef ks Ω0 t0 Ω0',
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ω0'))) ks) ∧
    AlCtxEq Ω0 Ω ∧ Rule_App DD FD ts xs ef (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ω0') ∧
    let lout := lty_loc t0 in let τ := lty_ty t0 in
    lout ∈ ac_N Ω ∧ ObsAt DD Θ (ac_A Ω) (loc_pos lout) (OLoc lout) ∧ TyAt DD Θ (loc_pos lout) τ ∧
    (∃ c, MRes DD Θ M lout c ∧
       ∀ π, PathOf DD τ π →
         ∃ c', proj c π = Some c' ∧ MRes DD Θ M (MkLoc (loc_atom lout) (pos_extend (loc_pos lout) π)) c') ∧
    OutDefined DD Θ M lout τ ∧ WrittenIndexBound DD Θ S M lout [] ∧
    ∀ π, PathOf DD τ π → PendingSeparation DD Θ M (ac_N Ω) lout π.
Proof.
  intros Hw. pose proof Hw as (_ & Hv & Hc & _ & _ & _ & (_ & _ & Hswf & _) & _ & (Hty & Hu & _)).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (EApp fn locs vs) (MkLTy τr l) Ω' Hv Hc)
    as (k & Ω0 & t0 & Ω0' & Hs & Hvk & Hck & HΩ & _).
  destruct (tinv_app (DD := DD) (FD := FD) k Θ G Ω0 fn locs vs t0 Ω0' Hvk Hck) as (ts & xs & ef & ks & -> & Hr & _).
  exists ts, xs, ef, ks, Ω0, t0, Ω0'. split_and!; [done|done|done|]. cbv zeta.
  destruct G as [Γc Σc C], Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0']. pose proof Hr as Hr'. unfold Rule_App in Hr'. simpl in Hr'.
  destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & Hτ & HN & HnF & Hobs & Hoth & _).
  destruct HΩ as (HA & HNe & _). simpl in HA, HNe, Hswf. rewrite HNe in HN, Hoth.
  destruct Hswf as (_ & _ & [_ Hent] & _ & _ & _ & _ & [Hroots [_ Hentry]] & Hmax & _).
  assert (Hobs' : ObsAt DD Θ (ac_A Ω) (loc_pos (lty_loc t0)) (OLoc (lty_loc t0)))
    by (unfold ObsAt in *; by apply (Observe_proper_1 A0)).
  destruct (call_safety_core S M (ac_A Ω) (ac_N Ω) C (lty_loc t0) (lty_ty t0) Hty Hu Hent Hmax Hroots Hentry HN Hobs'
    Hτ HnF) as (Hcur & Hd & Hwb & Hsp).
  split_and!; [done|done|done|done|done|done|].
  intros π Hp. destruct (decide (π = [])) as [->|Hne]; [done|].
  apply (call_safety_b_core M (ac_N Ω) (lty_loc t0) (lty_ty t0)); [|done|done].
  intros πc Hpc Hnc Lx HLx. exact (proj2 (proj2 (Hoth πc Hpc Hnc)) Lx HLx).
Qed.
