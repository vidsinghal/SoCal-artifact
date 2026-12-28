(** * An ancestor allocation entry bounds a position's written indices
    (lem:front-witness)

    The Rocq counterpart of Lean's [lem_front_witness]
    ([Results/FrontWitness.lean]). If [A(R.π)] is a location, there are
    [π = π₀.π₁], an entry [E = A(R.π₀)] and a frontier [Front(E)] whose
    root index at [π₁] exceeds [MaxIdx(R.π, S)]. Every observation,
    traversal, end cursor and frontier is read at the one state
    [S, M, A, N, U].

    [Front] is relational ([SoCal.Alloc]): its fallback needs a proof
    that no traversal exists. Its totality at write-once stores
    ([SoCal.Results.TraversalDecide.Front_total]) is not used here. The
    proof needs exactly two frontier witnesses, both supplied by the
    lemma's own hypotheses:
    - where nothing is written at [R.π], [Front(A(R.π))]
      ([front_at_entry_core]): the pending case reads the entry's
      resolution; otherwise awf:entry-written gives a traversal or an
      unwritten root cell, and an unwritten root excludes every traversal
      ([VWF_root_written]) at the write-once store a write log is;
    - where something is written, [Front(A(R.π_w))] as swf:member-front
      asserts it, at the consumable member claims-cover names.
    No decision of traversal existence and no classical principle is
    used. Lean's [front] is a total function (classical choice), so Lean
    needs neither witness.

    [front_witness_exact] reads write-once, the allocation environment of
    its sort (families total on their region's paths, as stated),
    claims-cover, member-front and awf:entry with its sub-items; not
    [⊢data], distinct key atoms or claims-walk (claims-cover asserts the
    member's resolution and end cursor itself, and member-front is read at
    that end cursor). The conditional forms read [⊢data] and distinct key
    atoms, to identify the end cursor member-front names.
    [lem_front_witness] is the source's statement: the four facts
    (claims-walk, claims-cover, member-front, awf:entry) and the
    conventions, nothing more.

    Member-front is read at every boundary and frontier witness, with
    their existence asserted ([SoCal.StoreWF.MemberFront]), as Lean reads
    it. Under existential member-front ([MemberFrontSome]: some boundary,
    some frontier) the proof goes through only where the consumable member
    claims-cover names is not pending: at a member in [N ∩ U] the boundary
    the clause names may be the member's resolution, which gives no strict
    bound. [front_witness_some] is that conditional result, and
    [front_witness_some_nursery] discharges the condition by swf:nursery,
    which is not among the source's four facts; the two readings agree
    under full store well-formedness ([MemberFront_iff]).

    [front_witness_cfg]: the source's statement at a configuration witness,
    every hypothesis derived. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv Chains Typing Results.Typing
  Admission Coherent Alloc Results.Alloc StoreWF Results.StoreWF CallOutput.

Section front_witness.
  Context {DD : Decls} {Θ : Theta}.

  (** awf:entry, read off allocation well-formedness. *)
  Lemma AllocWF_entry S M A N : AllocWF DD Θ S M A N → AllocEntry DD Θ S M A N.
  Proof. by intros [_ H]. Qed.

  (** Some frontier exists at every observed allocation entry, from
      awf:entry alone. *)
  Theorem front_at_entry_core S M A N R π E :
    WriteOnce S → AllocEntry DD Θ S M A N → Observe DD Θ A R π (OLoc E) → ∃ c, Front DD Θ S M N E c.
  Proof.
    intros Hwo Hent Ho. pose proof (Observe_loc _ _ _ _ Ho) as HE.
    destruct (Hent R π E Ho) as (c0 & τ & Hc0 & HT & Hw & _).
    assert (Hp : loc_pos E = MkPos R π) by (rewrite HE; done).
    destruct (decide (E ∈ N)) as [HN|HN]; [exists c0; by apply Front_pending|].
    destruct (Hw HN) as [(c' & Hv)|Hun].
    - exists c'. apply (Front_traversal _ _ _ _ c0 τ); [done|done|by rewrite Hp|by rewrite Hp].
    - exists c0. apply Front_failed; [done|done|]. intros (τ' & c1 & _ & Hv). apply Hun.
      rewrite <-Hp. by eapply VWF_root_written.
  Qed.

  (** A family total on its region's paths observes a location at every
      prefix of a path it observes one at. *)
  Lemma Observe_prefix A R π0 π1 E :
    AOfSort DD Θ A → Observe DD Θ A R (π0 ++ π1) (OLoc E) →
    ∃ L, Observe DD Θ A R π0 (OLoc (MkLoc L (MkPos R π0))).
  Proof.
    intros Hs (τR & HΘ & Hp & [(_ & [=])|(f & L & HR & Hf & _)]).
    destruct (Hs R f HR) as (τR' & HΘ' & Hdom). rewrite HΘ in HΘ'. injection HΘ' as <-.
    destruct (PathOf_app_inv _ _ _ Hp) as (τ0 & Ht0 & _).
    destruct (proj2 (Hdom π0) (TypeAt_PathOf _ _ _ Ht0)) as [L0 HL0].
    exists L0, τR. split_and!; [done|by eapply TypeAt_PathOf|]. right. by exists f, L0.
  Qed.

  (** Conditional: under existential member-front, where no consumable
      member is pending. *)
  Theorem front_witness_some S M A N U R π E0 :
    WfDecl DD → WriteOnce S → MAtomsUnique M → AOfSort DD Θ A →
    ClaimsCover DD Θ S M U → MemberFrontSome DD Θ S A M N U → AllocEntry DD Θ S M A N →
    (∀ l, l ∈ U → l ∉ N) →
    Observe DD Θ A R π (OLoc E0) →
    ∃ π0 π1 E cf k, π = π0 ++ π1 ∧ Observe DD Θ A R π0 (OLoc E) ∧ Front DD Θ S M N E cf ∧
      root_at cf π1 = Some k ∧ (Z.of_nat k > max_idx S (MkPos R π))%Z.
  Proof.
    intros Hwf Hwo Hu Hs Hcov Hmf Hent Hdisj Ho.
    destruct (max_idx_attained S (MkPos R π)) as [Hm|(m & Hm & Hmx)].
    - (* nothing written at [R.π]: the entry's own frontier, at [ε] *)
      destruct (front_at_entry_core S M A N R π E0 Hwo Hent Ho) as [cf Hcf].
      exists π, [], E0, cf, (cur_idx cf). rewrite app_nil_r. split_and!; [done|done|done|done|lia].
    - (* [m], the greatest written index, lies in a consumable member's interval *)
      assert (Halloc : AllocPos DD Θ M (MkPos R π)).
      { destruct (Hent R π E0 Ho) as (c0 & _ & Hc0 & _). rewrite (Observe_loc _ _ _ _ Ho) in Hc0.
        by exists (loc_atom E0), c0. }
      destruct (Hcov _ m Halloc Hm) as (lu & π' & τ & c & ce & k1 & k2 & HU & HT & Hp' & Hρ & Hc & Hce & Hk1 & Hk2 & Hk).
      destruct lu as [Lw [Rw πw]]. unfold Below, pos_extend in Hρ. simpl in *. injection Hρ as <- ->.
      (* the entry at the member's own position *)
      destruct (Observe_prefix A R πw π' E0 Hs Ho) as [L0 Ho0].
      destruct (Hmf R πw _ (MkLoc Lw (MkPos R πw)) Ho0 ltac:(set_solver) eq_refl ltac:(by exists c))
        as (cb & cf & Hb & Hf & Hle).
      destruct Hb as [[HN _]|[_ Hb]]; [by destruct (Hdisj _ HU HN)|].
      rewrite (EndOf_functional _ _ _ _ _ Hwf Hu Hb Hce) in Hle.
      destruct (Hle τ π' HT Hp') as (kb & kf & Hkb & Hkf & Hbf). rewrite Hk2 in Hkb. injection Hkb as <-.
      exists πw, π', (MkLoc L0 (MkPos R πw)), cf, kf. split_and!; [done|done|done|done|lia].
  Qed.

  (** Conditional, the condition discharged by swf:nursery. *)
  Theorem front_witness_some_nursery S M A N U R π E0 :
    WfDecl DD → WLog (AllocPos DD Θ M) S → MAtomsUnique M →
    AOfSort DD Θ A →
    ClaimsWalk DD Θ S M U → ClaimsCover DD Θ S M U → MemberFrontSome DD Θ S A M N U → AllocEntry DD Θ S M A N →
    Nursery DD Θ S M N →
    Observe DD Θ A R π (OLoc E0) →
    ∃ π0 π1 E cf k, π = π0 ++ π1 ∧ Observe DD Θ A R π0 (OLoc E) ∧ Front DD Θ S M N E cf ∧
      root_at cf π1 = Some k ∧ (Z.of_nat k > max_idx S (MkPos R π))%Z.
  Proof.
    intros Hwf [_ Hwo] Hu Hs Hw Hcov Hmf Hent Hn Ho.
    apply (front_witness_some S M A N U R π E0 Hwf Hwo Hu Hs Hcov Hmf Hent); [|done].
    intros l HU HN. by apply (Nursery_ClaimsWalk_disjoint _ _ _ _ _ Hu Hn Hw HN).
  Qed.

  (** lem:front-witness from the facts it reads, member-front read at every
      witness: no disjointness of [N] and [U] is needed. *)
  Theorem front_witness_exact S M A N U R π E0 :
    WriteOnce S → AOfSort DD Θ A →
    ClaimsCover DD Θ S M U → MemberFront DD Θ S A M N U → AllocEntry DD Θ S M A N →
    Observe DD Θ A R π (OLoc E0) →
    ∃ π0 π1 E cf k, π = π0 ++ π1 ∧ Observe DD Θ A R π0 (OLoc E) ∧ Front DD Θ S M N E cf ∧
      root_at cf π1 = Some k ∧ (Z.of_nat k > max_idx S (MkPos R π))%Z.
  Proof.
    intros Hwo Hs Hcov Hmf Hent Ho.
    destruct (max_idx_attained S (MkPos R π)) as [Hm|(m & Hm & Hmx)].
    - destruct (front_at_entry_core S M A N R π E0 Hwo Hent Ho) as [cf Hcf].
      exists π, [], E0, cf, (cur_idx cf). rewrite app_nil_r. split_and!; [done|done|done|done|lia].
    - assert (Halloc : AllocPos DD Θ M (MkPos R π)).
      { destruct (Hent R π E0 Ho) as (c0 & _ & Hc0 & _). rewrite (Observe_loc _ _ _ _ Ho) in Hc0.
        by exists (loc_atom E0), c0. }
      destruct (Hcov _ m Halloc Hm) as (lu & π' & τ & c & ce & k1 & k2 & HU & HT & Hp' & Hρ & Hc & Hce & Hk1 & Hk2 & Hk).
      destruct lu as [Lw [Rw πw]]. unfold Below, pos_extend in Hρ. simpl in *. injection Hρ as <- ->.
      destruct (Observe_prefix A R πw π' E0 Hs Ho) as [L0 Ho0].
      destruct (Hmf R πw _ (MkLoc Lw (MkPos R πw)) Ho0 ltac:(set_solver) eq_refl ltac:(by exists c))
        as ((_ & cf & _ & Hf) & Hall).
      (* the bound at the consumable reading, the end cursor claims-cover names *)
      destruct (Hall ce cf τ π' ltac:(by right) Hf HT Hp') as (kb & kf & Hkb & Hkf & Hbf).
      rewrite Hk2 in Hkb. injection Hkb as <-.
      exists πw, π', (MkLoc L0 (MkPos R πw)), cf, kf. split_and!; [done|done|done|done|lia].
  Qed.

  (** lem:front-witness, as stated: the four facts and the conventions. *)
  Theorem lem_front_witness S M A N U R π E0 :
    WfDecl DD → WLog (AllocPos DD Θ M) S → MAtomsUnique M →
    AOfSort DD Θ A →
    ClaimsWalk DD Θ S M U → ClaimsCover DD Θ S M U → MemberFront DD Θ S A M N U → AllocEntry DD Θ S M A N →
    Observe DD Θ A R π (OLoc E0) →
    ∃ π0 π1 E cf k, π = π0 ++ π1 ∧ Observe DD Θ A R π0 (OLoc E) ∧ Front DD Θ S M N E cf ∧
      root_at cf π1 = Some k ∧ (Z.of_nat k > max_idx S (MkPos R π))%Z.
  Proof. intros _ [_ Hwo] _ Hs _ Hcov Hmf Hent Ho. exact (front_witness_exact S M A N U R π E0 Hwo Hs Hcov Hmf Hent Ho). Qed.
End front_witness.

(** At a configuration witness: the input allocation environment's entries. *)
Theorem front_witness_cfg DD FD b Θ S M e τr t G Ω l Ω' R π E0 :
  CfgWFAt DD FD b Θ S M e τr t G Ω l Ω' → Observe DD Θ (ac_A Ω) R π (OLoc E0) →
  ∃ π0 π1 E cf k, π = π0 ++ π1 ∧ Observe DD Θ (ac_A Ω) R π0 (OLoc E) ∧ Front DD Θ S M (ac_N Ω) E cf ∧
    root_at cf π1 = Some k ∧ (Z.of_nat k > max_idx S (MkPos R π))%Z.
Proof.
  intros (_ & _ & _ & _ & _ & _ & (Hwl & Hwf & Hswf & _) & _ & (_ & Hu & Hs & _)) Ho.
  destruct Hswf as (_ & _ & Ha & _ & Hw & Hcov & _ & _ & _ & _ & _ & _ & Hmf & _).
  exact (lem_front_witness S M (ac_A Ω) (ac_N Ω) (ac_U Ω) R π E0 Hwf Hwl Hu Hs Hw Hcov Hmf (AllocWF_entry _ _ _ _ Ha) Ho).
Qed.
