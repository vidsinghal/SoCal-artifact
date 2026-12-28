(** * Store well-formedness and configuration well-formedness: results

    - **Frontier existence at allocation entries** ([front_at_entry]): at
      a write-once store, allocation well-formedness and an observed entry
      [E] give some [Front(E)]. The pending case uses [E]'s resolution. In
      the nonpending case, [EntryWritten] gives a traversal or an unwritten
      root; an unwritten root excludes a traversal at every type, since
      every traversal reads its root cell ([VWF_root_written]), so no
      uniqueness of the position's type is needed. This is totality at
      allocation entries only. General totality of [Front] at an
      arbitrary resolved location stays deferred.
      Uniqueness: [Front_functional] ([⊢data], distinct key atoms).
      Formation: [Front_IsCursor] (typed map).
    - **Domain lemmas**, showing that the relational clauses read the
      source's named cursors and read sets: [MemberFrontSome_iff], [MemberFront_iff],
      [ClaimsDisjoint_iff], [NodeOrder_intro], [root_at_defined],
      [MemBoundary_IsCursor].
    - **Transport** under pointwise equality of the allocation environment:
      [StoreWF_proper], [Adequate_frame_proper], [WfInv_proper] (and
      [AOfSort_proper], [SoCal.Results.Envs]).
    - **The output allocation environment is of its sort**
      ([output_aofsort]): a valid, clause-complete derivation whose input
      allocation environment is of its sort ends at an output of its
      sort. Clause-completeness is needed: a T-Case with no clause leaves
      its output unconstrained.
    - **Elimination**: [CfgWF_wfdecl], [CfgWF_funs], [CfgWFAt_wlog],
      [CfgWFAt_storewf], [CfgWFAt_boot], [CfgWFAt_formation]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Envs Results.Envs Resolve Results.Resolve StoreView Traversal Results.Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Admission Coherent Results.Coherent Alloc Results.Alloc StoreWF.

Section entry.
  Context {DD : Decls} {Θ : Theta}.

  Lemma Observe_loc A R π E : Observe DD Θ A R π (OLoc E) → E = MkLoc (loc_atom E) (MkPos R π).
  Proof. intros (τR & _ & _ & [(_ & [=])|(f & L & _ & _ & [= ->])]). done. Qed.

  (** Some frontier exists at every observed allocation entry. *)
  Theorem front_at_entry S M A N R π E :
    WriteOnce S → AllocWF DD Θ S M A N → Observe DD Θ A R π (OLoc E) → ∃ c, Front DD Θ S M N E c.
  Proof.
    intros Hwo [_ Hent] Ho. pose proof (Observe_loc _ _ _ _ Ho) as HE.
    destruct (Hent R π E Ho) as (c0 & τ & Hc0 & HT & Hw & _).
    assert (Hp : loc_pos E = MkPos R π) by (rewrite HE; done).
    destruct (decide (E ∈ N)) as [HN|HN]; [exists c0; by apply Front_pending|].
    destruct (Hw HN) as [(c' & Hv)|Hun].
    - exists c'. apply (Front_traversal _ _ _ _ c0 τ); [done|done|by rewrite Hp|by rewrite Hp].
    - exists c0. apply Front_failed; [done|done|]. intros (τ' & c1 & _ & Hv). apply Hun.
      rewrite <-Hp. by eapply VWF_root_written.
  Qed.

  (** A frontier is a cursor of the type at the location's position, under a
      typed map. *)
  Theorem Front_IsCursor S M N l c :
    MKeysTyped DD Θ M → Front DD Θ S M N l c → ∃ τ, TyAt DD Θ (loc_pos l) τ ∧ IsCursor DD τ c.
  Proof.
    intros Hty (c0 & Hc0 & [(_ & τ & HT & Hv)|(_ & ->)]).
    - exists τ. split; [done|]. apply VWF_iff_tree in Hv as (t & Hvt & Hct).
      destruct (Valid_sorts _ _ Hvt) as [_ Hout]. by rewrite Hct in Hout.
    - destruct (MRes_typed _ _ _ Hty Hc0) as (τR & τ & HL & Ht & Hcur). exists τ. split; [by exists τR|done].
  Qed.

  Theorem MemBoundary_IsCursor S M N U l c :
    MKeysTyped DD Θ M → MemBoundary DD Θ S M N U l c → ∃ τ, TyAt DD Θ (loc_pos l) τ ∧ IsCursor DD τ c.
  Proof.
    intros Hty [[_ Hc]|[_ (c0 & τ & Hc0 & HT & Hv)]].
    - destruct (MRes_typed _ _ _ Hty Hc) as (τR & τ & HL & Ht & Hcur). exists τ. split; [by exists τR|done].
    - exists τ. split; [done|]. apply VWF_iff_tree in Hv as (t & Hvt & Hct).
      destruct (Valid_sorts _ _ Hvt) as [_ Hout]. by rewrite Hct in Hout.
  Qed.

  (** A cursor of a type has a root index at every path of it. *)
  Lemma root_at_defined τ c π : IsCursor DD τ c → PathOf DD τ π → ∃ k, root_at c π = Some k.
  Proof.
    intros Hc Hp. destruct (proj2 (proj_defined_iff _ _ π Hc) Hp) as [c' Hc']. exists (cur_idx c').
    unfold root_at. by rewrite Hc'.
  Qed.
End entry.

(** ** Domain lemmas *)

Section domain.
  Context {DD : Decls} {Θ : Theta}.

  (** The existential reading of swf:member-front asserts some boundary and
      some frontier; given the clauses that make them unique, it is the
      same as reading the inequality at every boundary and frontier. *)
  Theorem MemberFrontSome_iff S A M N U :
    WfDecl DD → WriteOnce S → MWF DD Θ M → Nursery DD Θ S M N → ClaimsWalk DD Θ S M U → AllocWF DD Θ S M A N →
    MemberFrontSome DD Θ S A M N U ↔
    ∀ R π E lx cb cf τ π' kb kf, Observe DD Θ A R π (OLoc E) → lx ∈ N ∪ U → loc_pos lx = MkPos R π →
      MemBoundary DD Θ S M N U lx cb → Front DD Θ S M N E cf → TyAt DD Θ (MkPos R π) τ → PathOf DD τ π' →
      root_at cb π' = Some kb → root_at cf π' = Some kf → kb ≤ kf.
  Proof.
    intros Hwf Hwo [Hty Hu] Hn Hw Ha. split.
    - intros H R π E lx cb cf τ π' kb kf Ho Hlx Hp Hb Hf HT Hπ Hkb Hkf.
      destruct (MemBoundary_defined _ _ _ _ _ Hn Hw Hlx) as [cb0 Hb0].
      assert (Hdef : MDef DD Θ M lx).
      { destruct Hb0 as [[_ ?]|[_ (c0 & _ & ? & _)]]; by eexists. }
      destruct (H R π E lx Ho Hlx Hp Hdef) as (cb' & cf' & Hb' & Hf' & Hk).
      rewrite (MemBoundary_functional _ _ _ _ _ _ _ Hwf Hu Hn Hw Hb Hb') in Hkb.
      rewrite (Front_functional _ _ _ _ _ _ Hwf Hu Hf Hf') in Hkf.
      destruct (Hk τ π' HT Hπ) as (kb' & kf' & Hkb' & Hkf' & Hle). congruence.
    - intros H R π E lx Ho Hlx Hp _.
      destruct (MemBoundary_defined _ _ _ _ _ Hn Hw Hlx) as [cb Hb].
      destruct (front_at_entry _ _ _ _ _ _ _ Hwo Ha Ho) as [cf Hf].
      exists cb, cf. split_and!; [done|done|]. intros τ π' HT Hπ.
      destruct (MemBoundary_IsCursor _ _ _ _ _ _ Hty Hb) as (τb & HTb & Hcb). rewrite Hp in HTb.
      rewrite (TyAt_functional _ _ _ HTb HT) in Hcb.
      pose proof (Observe_loc _ _ _ _ Ho) as HE.
      destruct (Front_IsCursor _ _ _ _ _ Hty Hf) as (τf & HTf & Hcf). rewrite HE in HTf. simpl in HTf.
      rewrite (TyAt_functional _ _ _ HTf HT) in Hcf.
      destruct (root_at_defined _ _ _ Hcb Hπ) as [kb Hkb]. destruct (root_at_defined _ _ _ Hcf Hπ) as [kf Hkf].
      exists kb, kf. split_and!; [done|done|]. by apply (H R π E lx cb cf τ π').
  Qed.

  (** swf:member-front gives its existential reading, unconditionally. *)
  Lemma MemberFront_some S A M N U : MemberFront DD Θ S A M N U → MemberFrontSome DD Θ S A M N U.
  Proof.
    intros H R π E lx Ho Hlx Hp Hd. destruct (H R π E lx Ho Hlx Hp Hd) as ((cb & cf & Hb & Hf) & Hall).
    exists cb, cf. split_and!; [done|done|]. intros τ π' HT Hπ. exact (Hall cb cf τ π' Hb Hf HT Hπ).
  Qed.

  (** And conversely where the boundary and the frontier are unique: the
      two readings agree under ⊢data, write-once, the location map's
      formation, swf:nursery, swf:claims-walk and allocation
      well-formedness, all of which store well-formedness and its domain
      supply. *)
  Theorem MemberFront_iff S A M N U :
    WfDecl DD → WriteOnce S → MWF DD Θ M → Nursery DD Θ S M N → ClaimsWalk DD Θ S M U → AllocWF DD Θ S M A N →
    MemberFront DD Θ S A M N U ↔ MemberFrontSome DD Θ S A M N U.
  Proof.
    intros Hwf Hwo [Hty Hu] Hn Hw Ha. split; [apply MemberFront_some|].
    intros Hs R π E lx Ho Hlx Hp Hd. split.
    - destruct (Hs R π E lx Ho Hlx Hp Hd) as (cb & cf & Hb & Hf & _). by exists cb, cf.
    - intros cb cf τ π' Hb Hf HT Hπ.
      destruct (MemBoundary_IsCursor _ _ _ _ _ _ Hty Hb) as (τb & HTb & Hcb). rewrite Hp in HTb.
      rewrite (TyAt_functional _ _ _ HTb HT) in Hcb.
      pose proof (Observe_loc _ _ _ _ Ho) as HE.
      destruct (Front_IsCursor _ _ _ _ _ Hty Hf) as (τf & HTf & Hcf). rewrite HE in HTf. simpl in HTf.
      rewrite (TyAt_functional _ _ _ HTf HT) in Hcf.
      destruct (root_at_defined _ _ _ Hcb Hπ) as [kb Hkb]. destruct (root_at_defined _ _ _ Hcf Hπ) as [kf Hkf].
      exists kb, kf. split_and!; [done|done|].
      exact (proj1 (MemberFrontSome_iff S A M N U Hwf Hwo (conj Hty Hu) Hn Hw Ha) Hs R π E lx cb cf τ π' kb kf
        Ho Hlx Hp Hb Hf HT Hπ Hkb Hkf).
  Qed.

  (** swf:claims-disjoint reads each member's one read set. *)
  Theorem ClaimsDisjoint_iff S M U :
    WfDecl DD → MAtomsUnique M → ClaimsWalk DD Θ S M U →
    ClaimsDisjoint DD Θ S M U ↔
    ∀ l1 l2, l1 ∈ U → l2 ∈ U → l1 ≠ l2 →
      ∃ X1 X2, MemberReads DD Θ S M l1 X1 ∧ MemberReads DD Θ S M l2 X2 ∧ X1 ∩ X2 = ∅.
  Proof.
    intros Hwf Hu Hw. split.
    - intros H l1 l2 H1 H2 Hne.
      destruct (MemberReads_defined _ _ _ _ Hw H1) as [X1 HX1]. destruct (MemberReads_defined _ _ _ _ Hw H2) as [X2 HX2].
      exists X1, X2. split_and!; [done|done|]. by apply (H l1 l2).
    - intros H l1 l2 X1 X2 H1 H2 Hne HX1 HX2. destruct (H l1 l2 H1 H2 Hne) as (Y1 & Y2 & HY1 & HY2 & Hd).
      rewrite (MemberReads_functional _ _ _ _ _ Hwf Hu HX1 HY1), (MemberReads_functional _ _ _ _ _ Hwf Hu HX2 HY2).
      done.
  Qed.

  (** swf:node-order reads the one traversal: showing it at one tree per
      member suffices. *)
  Theorem NodeOrder_intro S M U :
    WfDecl DD → MAtomsUnique M →
    (∀ lu, lu ∈ U → ∃ c τ c' t, MRes DD Θ M lu c ∧ TyAt DD Θ (loc_pos lu) τ ∧ Valid DD S t ∧
       vconcl t = VJ (loc_pos lu) c τ c' ∧
       ∀ t' a, t' ∈ subtrees t → a ∈ reads t' → a ≠ MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')) →
         ∃ n0 n, Stamp S (MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t'))) n0 ∧ Stamp S a n ∧ n < n0) →
    NodeOrder DD Θ S M U.
  Proof.
    intros Hwf Hu H lu c τ c' t t' Hlu Hc HT Hv Hk Ht'. destruct (H lu Hlu) as (c0 & τ0 & c0' & t0 & Hc0 & HT0 & Hv0 & Hk0 & Hp).
    rewrite <-(MemberReads_tree_unique _ _ _ _ _ _ _ _ _ _ _ Hwf Hu Hc0 HT0 Hv0 Hk0 Hc HT Hv Hk) in Ht'.
    intros a Ha Hne. by apply (Hp t' a).
  Qed.
End domain.

(** ** Transport under pointwise equality of the allocation environment *)

Section transport.
  Context {DD : Decls} {Θ : Theta}.

  Theorem StoreWF_proper Σ C A A' N U M S :
    AEnvEq A A' → StoreWF DD Θ Σ C A N U M S → StoreWF DD Θ Σ C A' N U M S.
  Proof.
    intros Heq (H1 & H2 & H3 & H4 & H5 & H6 & H7 & (Hc1 & Hc2 & Hc3) & H9 & H10 & H11 & H12 & H13 & H14).
    assert (Ho : ∀ R π o, Observe DD Θ A' R π o → Observe DD Θ A R π o).
    { intros R π o. apply Observe_proper. by symmetry. }
    split_and!; try done.
    - by apply (AllocWF_proper _ _ _ _ _ Heq).
    - split_and!; [done|done|]. intros R π E HO. exact (Hc3 R π E (Ho _ _ _ HO)).
    - intros R π E x cx cE HO. apply (H9 R π E x cx cE), Ho, HO.
    - intros R π E x HO. apply (H12 R π E x), Ho, HO.
    - intros R π E lx HO. apply (H13 R π E lx), Ho, HO.
  Qed.

  Lemma StaticOcc_proper G A A' N U a : AEnvEq A A' → StaticOcc G (MkAlCtx A N U) a ↔ StaticOcc G (MkAlCtx A' N U) a.
  Proof.
    intros Heq. unfold StaticOcc. simpl. rewrite (AEnvOcc_proper _ _ _ Heq). done.
  Qed.

  Theorem Adequate_frame_proper G A A' N U res e S M FD b :
    AEnvEq A A' → Adequate DD Θ (judg_frame G (MkAlCtx A N U) res e S M FD b) →
    Adequate DD Θ (judg_frame G (MkAlCtx A' N U) res e S M FD b).
  Proof.
    intros Heq (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10). simpl in *.
    split_and!; try done.
    - intros R HR. apply H1. by rewrite (StaticOcc_proper _ _ _ _ _ _ Heq).
    - intros R HR. apply H9. by rewrite (StaticOcc_proper _ _ _ _ _ _ Heq).
  Qed.

  Theorem WfInv_proper FD b G A A' N U M S e :
    AEnvEq A A' → WfInv DD FD b Θ G (MkAlCtx A N U) M S e → WfInv DD FD b Θ G (MkAlCtx A' N U) M S e.
  Proof.
    intros Heq (H1 & H2 & H3 & H4). split_and!; [done|done| |by eapply Adequate_frame_proper].
    simpl in *. by eapply StoreWF_proper.
  Qed.
End transport.

(** ** Elimination *)

Section elim.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {τ : Ty}.

  Lemma CfgWF_wfdecl : CfgWF DD FD b Θ S M e τ → WfDecl DD.
  Proof. by intros [? _]. Qed.

  Lemma CfgWF_funs : CfgWF DD FD b Θ S M e τ → ∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ fd)).
  Proof. by intros (_ & ? & _). Qed.

  Lemma CfgWFAt_wlog t G Ω l Ω' : CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → WLog (AllocPos DD Θ M) S.
  Proof. by intros (_ & _ & _ & _ & _ & _ & (? & _) & _). Qed.

  Lemma CfgWFAt_domain t G Ω l Ω' : CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → StoreWFDomain DD Θ M S.
  Proof. by intros (_ & _ & _ & _ & _ & _ & (? & ? & _) & _). Qed.

  Lemma CfgWFAt_storewf t G Ω l Ω' :
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S.
  Proof. by intros (_ & _ & _ & _ & _ & _ & (_ & _ & ? & _) & _). Qed.

  Lemma CfgWFAt_boot t G Ω l Ω' : CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → MDef DD Θ M (loc_root (b_atom b) (b_reg b)).
  Proof. by intros (_ & _ & _ & _ & _ & _ & _ & ? & _). Qed.

  Lemma CfgWFAt_formation t G Ω l Ω' : CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → CfgFormation DD Θ M (ac_A Ω) (ac_A Ω').
  Proof. by intros (_ & _ & _ & _ & _ & _ & _ & _ & ?). Qed.
End elim.

(** ** The output allocation environment of a derivation is of its sort *)

Section output_sort.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma AOfSort_eq Θ A A' : AEnvEq A A' → AOfSort DD Θ A → AOfSort DD Θ A'.
  Proof. intros Heq. by apply AOfSort_proper. Qed.

  Lemma AOfSort_opt Θ A0 A : opt_rel AEnvEq A0 (Some A) → (∀ A1, A0 = Some A1 → AOfSort DD Θ A1) → AOfSort DD Θ A.
  Proof. intros Hr H. destruct A0 as [A1|]; [|done]. simpl in Hr. by eapply AOfSort_eq, H. Qed.

  (** A fresh region binder leaves the families' lookups unchanged. *)
  Lemma AOfSort_theta_insert Θ R τ A : Θ !! R = None → AOfSort DD Θ A → AOfSort DD (<[R := τ]> Θ) A.
  Proof.
    intros HR H R' f Hf. destruct (H R' f Hf) as (τR & HL & Hd). exists τR. split; [|done].
    rewrite lookup_insert_ne; [done|]. intros ->. congruence.
  Qed.

  Lemma AOfSort_theta_remove Θ R τ A : AOfSort DD (<[R := τ]> Θ) A → AOfSort DD Θ (a_remove A R).
  Proof.
    intros H R' f Hf. unfold a_remove in Hf. apply lookup_delete_Some in Hf as [Hne Hf].
    destruct (H R' f Hf) as (τR & HL & Hd). exists τR. split; [|done]. by rewrite lookup_insert_ne in HL.
  Qed.

  Definition OutSort (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ Θ _ Ω _ _ Ω') => AOfSort DD Θ (ac_A Ω) → AOfSort DD Θ (ac_A Ω')
    | JPat (MkPJ Θ _ _ Ω _ _ Ω') => AOfSort DD Θ (ac_A Ω) → AOfSort DD Θ (ac_A Ω')
    | _ => True
    end.

  Theorem output_aofsort t : TValid DD FD t → ClauseComplete t → OutSort (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    apply ClauseComplete_node in Hcc as [Hroot Hcck].
    assert (IHk : ∀ k, k ∈ ks → TValid DD FD k → OutSort (tconcl k)).
    { intros k Hk Hvk. rewrite Forall_forall in IH, Hcck. by apply IH, Hcck. }
    pose proof (TValid_shape _ _ Hv) as Hs.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - apply adequacy_Var in Hv as [Hr _]. destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] τ̂ Ω']; try done.
      destruct Hr as (_ & _ & _ & (HA & _)). simpl. intros H. by eapply AOfSort_eq.
    - apply adequacy_ConcLoc in Hv as [Hr _]. destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] τ̂ Ω']; try done.
      destruct Hr as (_ & _ & _ & (HA & _)). simpl. intros H. by eapply AOfSort_eq.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & f & locs & args & τ̂ & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & _). simpl. intros H.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _). eapply AOfSort_eq; [|exact H]. by symmetry.
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & τ̂ & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & _). simpl. intros H.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _).
      apply (AOfSort_opt _ _ _ HA). intros A1 HA1. by eapply AOfSort_desc.
    - destruct Hs as (mid & Θ & Γ & Σ & C & [A N U] & x & t1 & e1 & e2 & τ̂ & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). simpl. intros H.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _ & HA0 & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & _ & HA1 & _ & _ & HO1).
      pose proof (IHk k0 ltac:(set_solver) Hv0) as IH0. rewrite Hc0 in IH0.
      pose proof (IHk k1 ltac:(set_solver) Hv1) as IH1. rewrite Hc1 in IH1. simpl in *.
      destruct HO1 as (HO1 & _). eapply AOfSort_eq; [symmetry; exact HO1|]. apply IH1.
      eapply AOfSort_eq; [exact HA1|]. destruct HO0 as (HO0 & _). eapply AOfSort_eq; [symmetry; exact HO0|].
      apply IH0. by eapply AOfSort_eq.
    - destruct Hs as (Θ & s & Γ & Σ & C & [A N U] & K & bs & e & τ̂ & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & Hvk & H0). simpl. intros H.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _ & HA0 & _ & _ & HO0).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl in *.
      destruct HO0 as (HO0 & _). eapply AOfSort_eq; [symmetry; exact HO0|]. apply IH0. by eapply AOfSort_eq.
    - destruct Hs as (s & Θ & G & [A N U] & v & pats & τ̂ & Ω' & ->).
      apply adequacy_Case in Hv as (_ & Hlen & _ & Hkp). simpl. intros H.
      destruct pats as [|p pats]; [specialize (Hroot 0 eq_refl); lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k Hk1]; [simpl in Hlen; lia|].
      destruct (Hkp 0 p k eq_refl Hk1) as [Hvk Hp].
      apply PatPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & _ & HA1 & _ & _ & HO1).
      pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) Hvk) as IH1. rewrite Hc1 in IH1. simpl in *.
      destruct HO1 as (HO1 & _). eapply AOfSort_eq; [symmetry; exact HO1|]. apply IH1. by eapply AOfSort_eq.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & τ̂ & Ω' & ->).
      apply adequacy_Start in Hv as (_ & k & -> & Hvk & H0). simpl. intros H.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _ & HA0 & _ & _ & HO0).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl in *.
      destruct HO0 as (HO0 & _). eapply AOfSort_eq; [symmetry; exact HO0|]. apply IH0.
      apply (AOfSort_opt _ _ _ HA0). intros A1 HA1. by eapply AOfSort_start.
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & τ̂ & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & Hvk & H0). simpl. intros H.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _ & HA0 & _ & _ & HO0).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl in *.
      destruct HO0 as (HO0 & _). eapply AOfSort_eq; [symmetry; exact HO0|]. apply IH0.
      apply (AOfSort_opt _ _ _ HA0). intros A1 HA1. by eapply AOfSort_desc.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & τ̂ & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & Hvk & H0). simpl. intros H.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _ & HA0 & _ & _ & HO0).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl in *.
      destruct HO0 as (HO0 & _). eapply AOfSort_eq; [symmetry; exact HO0|]. apply IH0.
      apply (AOfSort_opt _ _ _ HA0). intros A1 HA1. by eapply AOfSort_point.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & τ̂ & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & Hvk & H0). simpl. intros H.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _ & HA0 & _ & _ & HO0).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl in *.
      destruct HO0 as (HO0 & _). eapply AOfSort_eq; [symmetry; exact HO0|]. apply IH0.
      apply (AOfSort_opt _ _ _ HA0). intros A1 HA1. by eapply AOfSort_desc.
    - destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & τ̂ & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (HR & _ & _ & _ & _ & HA' & _).
      simpl. intros H.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & _ & HA0 & _ & _ & HO0).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. simpl in *.
      destruct HO0 as (HO0 & _). eapply AOfSort_eq; [symmetry; exact HA'|].
      apply (AOfSort_theta_remove _ _ τa). eapply AOfSort_eq; [exact HO0|]. apply IH0.
      apply (AOfSort_opt _ _ _ HA0). intros A1 HA1. eapply AOfSort_insert; [|exact HA1].
      by apply AOfSort_theta_insert.
    - by destruct Hs as (Nb & Θ & fd & ->).
    - by destruct Hs as (R & L & Θ & P & τ̂ & Ω' & ->).
  Qed.
End output_sort.
