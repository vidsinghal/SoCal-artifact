(** * lem:advance-claim-below and lem:family-frontier: examples

    Every example applies [lem_advance_claim_below_tags],
    [lem_advance_claim_below_after], [lem_family_frontier_tags],
    [lem_family_frontier_after] or the node facts [tg_facts], [tg_front],
    [af_facts], [af_front] ([Results.AdvanceClaimBelow]) to an actual valid,
    clause-complete derivation whose root is the advance ([pJ = []], so the
    node's [C], [A], [N], [U] are the root's), an actual store and location
    map at its root input, and discharges every hypothesis: [⊢data]
    ([DD_wf]), the write log at the allocated positions, [AOfSort], [MWF],
    all fourteen clauses of [StoreWF], [SinglyBoundAgainst] at a bootstrap
    atom and region outside the program, the output's [U] at [ε], and the
    root [A] observing a location at [R.ε]. The returned witnesses are
    identified by resolution functionality, lem:vwf-fun (1) and
    [Front_functional].

    - [ex_tags_claim_below], [ex_tags_family_frontier], [ex_tags_node_facts]
      (T-LetLoc-Advance-Tags, [ρ = R.ε]): [Examples.Typing]'s [t3]
      ([letloc L2^R = advanceTags(L1^R, Node) in …]) at [Ω2], store
      [St1 = [R.(Node,1)[0] ↦ MkP]], map [M1] ([storewf1]). The consumable
      [L^{R.(Node,1)}] ([Lu = L0 = L], [κ = (Node,1)], [K]'s own key):
      [cx = ⟨0⟩], [ce = ⟨1⟩], frontier the pending [M(L1^R) = ⟨0⟩(⟨1⟩)],
      [iκ = 1], bound [1 ≤ 1]. Family frontier: [MaxIdx(R) = -1 < 0],
      [MaxIdx(R.(Node,1)) = 0 < 1].
    - [ex_after_claim_below], [ex_after_family_frontier],
      [ex_after_node_facts] (T-LetLoc-After, [ρ = R.ε]): [t5]
      ([letloc L3^R = after(Tree@L2^R) in …]) at [Ω4], store [St2], where
      [L2^R] is a written nested [Node] (payload [R.(Node,1)[1]], leaves
      [R[2]], [R[3]], tag [R[1]]), map [M2] ([storewf2]). The consumable
      [L^{R.(Node,1)}], whose destination [L^R] is not the entry's chain
      root (lem:constructor-claim-below's case B3, [fr_b3]):
      [cx = ⟨0⟩], [ce = ⟨1⟩], frontier the end of [L2^R]'s traversal
      [⟨4⟩(⟨2⟩)], [iκ = 2] ([cx + 1 < iκ]), strict room [1 < 2]. Family
      frontier: [MaxIdx(R) = 3 < 4], [MaxIdx(R.(Node,1)) = 1 < 2].
    - [ex_after_box_claim_below], [ex_after_box_family_frontier],
      [ex_after_box_node_facts] (T-LetLoc-After at the nonempty path
      [ρB = R_o.(MkBox,1)]): [tA = letloc Lc3^ρ = after(Tree@Lc2^ρ) in eBz]
      over a variant [tBz'] of [Examples.ClaimDescends]'s [tBz], store [St4],
      map [M3] ([storewf3]). The consumable [L_o^{ρB.(Node,1)}] ([fr_b3]): [cx = ⟨0⟩],
      [ce = ⟨1⟩], frontier [EndOf(Lc2^ρ) = ⟨2⟩(⟨1⟩)], [iκ = 1]. Family
      frontier: [MaxIdx(ρB) = 1 < 2], [MaxIdx(ρB.(Node,1)) = 0 < 1].
    - [ex_tags_box_claim_below], [ex_tags_box_family_frontier],
      [ex_tags_box_node_facts] (T-LetLoc-Advance-Tags at [ρB]):
      [tT5 = letloc Lc2^ρ = advanceTags(Lc1^ρ, Node) in let y = Leaf Lc2^ρ in eA],
      the continuation rebuilt over [Γ = {y}] ([tA2], [tBz2], …), store
      [StT] (the payload [ρB.(Node,1)[0]] and the [Box]'s second field
      [R_o.(MkBox,2)[0]]; nothing at [ρB]), map [MT] ([storewfT]). The
      consumable [L_o^{ρB.(Node,1)}] ([Lu = L0 = L_o]): [cx = ⟨0⟩],
      [ce = ⟨1⟩], frontier the pending [M(Lc1^ρ) = ⟨0⟩(⟨1⟩)], [iκ = 1].
      Family frontier: [MaxIdx(ρB) = -1 < 0], [MaxIdx(ρB.(Node,1)) = 0 < 1].
    - [ex_after_unwritten_family_frontier], [ex_after_unwritten_node_facts]
      (T-LetLoc-After, [ρ = R.ε], an unwritten descendant): [t9 =
      letloc L2^R = after(Tree@L^R) in let z = Leaf L2^R in L^R] at
      [Examples.Typing]'s [Ωf], store [St9 = [R[0] ↦ Leaf]], map [M9]
      ([storewf9]). Frontier [EndOf(L^R) = ⟨1⟩(⟨0⟩)]: [MaxIdx(R) = 0 < 1];
      at [R.(Node,1)] nothing is written, [MaxIdx = -1 < 0]. No consumable
      stands strictly below [ρ], so lem:advance-claim-below is not applied
      here (its hypotheses cannot be met).

    The [max_idx], [root_at] and [written_at] values stated beside the
    theorems' conclusions are computed facts of the concrete store and
    cursors, not theorem outputs.

    Not covered:
    - a descendant type with a further nonempty path below [ρ]. At
      T-LetLoc-Advance-Tags this needs a self-recursive type whose factored
      field type has a nonempty path; with these declarations that is only
      [Tree], whose field [P] has none. T-LetLoc-After has no such premise:
      an After at [R_o.ε] over a written [Box] (field [Tree], path
      [(Node,1)]) would cover it with these declarations, but it is not
      built here.
    - T-LetLoc-Advance-Tags with [Lu ≠ L0] (its [fr_b3] case: a consumable
      of an enclosing pending constructor at [ρ], as for a nested [Node]
      built in a self-recursive child): no such derivation is built. The
      T-LetLoc-After examples exercise [fr_b3].
    - strict room at T-LetLoc-Advance-Tags: in its own-key case the
      frontier [M(l')] carries the consumable's end exactly
      ([tg_b1]), so the bound is an equality there.
    - an advance at a non-root node ([pJ ≠ []]), or a node whose [Θ]
      differs from the root's. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.Dynamic Results.StoreStart
  Results.FamilyFrontier Results.AdvanceClaimBelow
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper.
From SoCal Require Examples.MaxStamp.

Module MS := Examples.MaxStamp.

Notation tleaf := Examples.Traversal.leaf.
Notation tmkp := Examples.Traversal.mkp.
Notation tnode := Examples.Traversal.node.

Ltac cc_tac := repeat lazymatch goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split; [intros ? Hn; discriminate Hn|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end.

Lemma cc_t3 : ClauseComplete t3.
Proof. unfold t3, t4, t4leaf, t5, t6, t6leaf, t7, leaf. cc_tac. Qed.

Lemma cc_t5 : ClauseComplete t5.
Proof. unfold t5, t6, t6leaf, t7, leaf. cc_tac. Qed.

(** ** 1. T-LetLoc-Advance-Tags at the root of [Examples.Typing]'s [t3] *)

Definition St1 : Store := [(MkAddr pRN 0, MkP)].
Definition M1 : MEnv := {[lr Lb := cTree 0 0; lr L1 := cTree 0 1]}.

Ltac tag1 := split; [by_decide|first [by exists 0|by exists 1|by exists 2|by exists 3|by exists 4|by exists 5]].

Lemma St1_wo : WriteOnce St1.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma M1_res_Lb : MRes DD Θb M1 (lr Lb) (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M1_res_L1 : MRes DD Θb M1 (lr L1) (cTree 0 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M1_res_lf : MRes DD Θb M1 lf (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cTree 0 0) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.
Lemma M1_res_L1N : MRes DD Θb M1 (MkLoc L1 pRN) (cP 1).
Proof. apply (MRes_below' _ _ _ _ _ (cTree 0 1) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.

Lemma M1_unique : MAtomsUnique M1.
Proof. atoms_unique M1. Qed.

Lemma M1_wf : MWF DD Θb M1.
Proof.
  split; [|exact M1_unique]. intros l c Hl. unfold M1 in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|constructor|apply cTree_IsCursor].
Qed.

Lemma wlog1 : WLog (AllocPos DD Θb M1) St1.
Proof.
  apply (MS.wlog_root _ M1 Lb Rb Tree (cTree 0 0)); [reflexivity|reflexivity|apply cTree_IsCursor|by_decide|exact St1_wo].
Qed.

Lemma vwf1_lf : VWF DD St1 pRN (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (tmkp pRN 0). split; [apply mkp_valid; tag1|reflexivity]. Qed.

Lemma AOfSort_A2 : AOfSort DD Θb A2.
Proof.
  intros R' f Hf. unfold A2 in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists Tree. split; [reflexivity|]. intros π. unfold fam_point, fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|apply paths_Tree; tauto|by destruct H'].
Qed.

Lemma obs1_cases R π E :
  Observe DD Θb A2 R π (OLoc E) → (R = Rb ∧ π = [] ∧ E = lr L1) ∨ (R = Rb ∧ π = [κN1] ∧ E = lf).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - unfold A2 in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold A2 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θb in HΘ. rewrite lookup_singleton in HΘ. injection HΘ as <-.
    injection HE as ->. apply paths_Tree in Hp as [->| ->]; [left|right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma obs1_L1 : Observe DD Θb A2 Rb [] (OLoc (lr L1)).
Proof. apply observe_spec. reflexivity. Qed.

Lemma N2_res l c : l ∈ N2 → MRes DD Θb M1 l c → (l = lr Lb ∧ c = cTree 0 0) ∨ (l = lr L1 ∧ c = cTree 0 1).
Proof.
  intros Hn Hc. unfold N2, N1 in Hn. set_unfold in Hn. destruct Hn as [->| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ M1_unique Hc M1_res_Lb).
  - right. split; [done|]. exact (MRes_functional _ _ _ _ M1_unique Hc M1_res_L1).
Qed.

Lemma lf_notN2 : lf ∉ N2.
Proof. unfold N2, N1. set_solver. Qed.
Lemma L1_N2 : lr L1 ∈ N2.
Proof. unfold N2, N1. set_solver. Qed.

Definition ms1 : list MS.mem := [MS.Mem lf (cP 0) P (cP 1) (tmkp pRN 0)].

Lemma ms1_locs : MS.locs ms1 = U1.
Proof. unfold MS.locs, U1. simpl. set_solver. Qed.

Lemma ms1_ok : Forall (MS.MemOK Θb St1 M1) ms1.
Proof. apply Forall_cons; split; [|apply Forall_nil_2]. split_and!; [exact M1_res_lf|tyat|apply mkp_valid; tag1|reflexivity]. Qed.

Lemma bound1_cases lx c :
  lx ∈ N2 ∪ U1 → MemBoundary DD Θb St1 M1 N2 U1 lx c →
  (lx = lr Lb ∧ c = cTree 0 0) ∨ (lx = lr L1 ∧ c = cTree 0 1) ∨ (lx = lf ∧ c = cP 1).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - destruct (N2_res _ _ Hn Hc) as [H|H]; tauto.
  - rewrite <-ms1_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) ms1_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf M1_unique He He').
    unfold ms1 in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma Front1_cases E cf :
  (E = lr L1 ∨ E = lf) → Front DD Θb St1 M1 N2 E cf → (E = lr L1 ∧ cf = cTree 0 1) ∨ (E = lf ∧ cf = cP 1).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->| ->].
    + exfalso. exact (Hn L1_N2).
    + right. split; [done|]. rewrite (MRes_functional _ _ _ _ M1_unique Hc0 M1_res_lf) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St1_wo Hv vwf1_lf).
  - destruct HE as [->| ->].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ M1_unique Hc0 M1_res_L1).
    + exfalso. rewrite (MRes_functional _ _ _ _ M1_unique Hc0 M1_res_lf) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (lf_notN2 HN)|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwf1_lf].
Qed.

Lemma complete1 : Complete DD Θb St1 M1 Σ1.
Proof.
  intros l Hl. unfold Σ1 in Hl. set_unfold in Hl. destruct Hl as [[]| ->].
  exists (cP 0). split; [exact M1_res_lf|]. exists P, (cP 1). split; [tyat|exact vwf1_lf].
Qed.

Lemma creal1 : CReal DD Θb St1 C1 M1.
Proof.
  intros l le Hl. unfold C1, C0 in Hl. map_cases Hl.
  - apply Realizes_Field_iff. split; [done|]. exists (cTree 0 1), (cTree 0 0), (cP 0), (cP 1).
    split_and!; [exact M1_res_L1|exact M1_res_Lb|reflexivity|exact vwf1_lf|reflexivity].
  - apply Realizes_Start_iff. split; [|reflexivity]. exists (cTree 0 0). split; [exact M1_res_Lb|].
    exact (zero_proj_allzero (DD := DD) Tree _ [] _ zero_Tree eq_refl).
Qed.

Lemma allocwf1 : AllocWF DD Θb St1 M1 A2 N2.
Proof.
  split.
  - intros R HR. unfold A2 in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (obs1_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)].
    + exists (cTree 0 1), Tree. split_and!; [exact M1_res_L1|tyat| |].
      * intros Hn. exfalso. exact (Hn L1_N2).
      * intros _. unfold EntryPending. by_decide.
    + exists (cP 0), P. split_and!; [exact M1_res_lf|tyat| |].
      * intros _. left. exists (cP 1). exact vwf1_lf.
      * intros Hn. exfalso. exact (lf_notN2 Hn).
Qed.

Lemma nursery1 : Nursery DD Θb St1 M1 N2.
Proof.
  intros l Hl. unfold N2, N1 in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cTree 0 0). split; [exact M1_res_Lb|rewrite written_at_spec; by_decide].
  - exists (cTree 0 1). split; [exact M1_res_L1|rewrite written_at_spec; by_decide].
Qed.

Lemma keys1 l c : M1 !! l = Some c → pos_region (loc_pos l) = Rb.
Proof. intros Hl. unfold M1 in Hl. map_cases Hl; reflexivity. Qed.

Lemma walk_cover_order1 :
  ClaimsWalk DD Θb St1 M1 U1 ∧ ClaimsCover DD Θb St1 M1 U1 ∧ NodeOrder DD Θb St1 M1 U1.
Proof.
  rewrite <-ms1_locs.
  destruct (MS.clauses_of_checks Θb St1 M1 ms1 M1_wf ms1_ok eq_refl _
    (λ ρ, MS.alloc_region Θb M1 Rb Tree ρ keys1 eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma disjoint1 : ClaimsDisjoint DD Θb St1 M1 U1.
Proof. rewrite <-ms1_locs. exact (MS.disjoint_of_checks Θb St1 M1 ms1 M1_wf ms1_ok eq_refl). Qed.

Lemma fp1 : FieldPred C1 (lr Lb) (lr L1).
Proof. split; [done|]. do 3 eexists. reflexivity. Qed.

Lemma joined1 : FieldJoined C1 pR (lr Lb) (lr L1) ∧ FieldJoined C1 pR (lr L1) (lr Lb).
Proof.
  assert (Hc : FieldPosChain C1 pR [lr Lb; lr L1]).
  { split; [split_and!; [done|repeat constructor|]|];
      intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done; injection Ha as <-; injection Hb as <-;
      [apply FieldPred_Pred|]; exact fp1. }
  split; exists [lr Lb; lr L1], (lr Lb), (lr L1); split_and!; try done; [by left|by right].
Qed.

Lemma uses1 : ChainsUses C1 N2.
Proof.
  intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold C1, C0 in H1, H2. map_cases H1; map_cases H2; simpl in S1, S2;
    congruence.
Qed.

Lemma chains1 : Chains DD Θb C1 A2 M1 N2.
Proof.
  split_and!; [|exact uses1|].
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (N2_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; destruct (N2_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)];
      simpl; (split; [intros _|intros _; reflexivity]);
      first [by apply FieldJoined_refl|exact (proj1 joined1)|exact (proj2 joined1)].
  - intros R π E HO HE (l1 & le & Hl1 & Hs).
    destruct (obs1_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)]; [|exact (lf_notN2 HE)].
    unfold C1, C0 in Hl1. map_cases Hl1; simpl in Hs; first [discriminate Hs|injection Hs as Hs; discriminate Hs].
Qed.

Lemma entrymax1 : EntryMax DD Θb A2 M1 N2.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (obs1_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)];
    destruct (N2_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; simpl in Hpx; try discriminate Hpx;
    rewrite (MRes_functional _ _ _ _ M1_unique HcE M1_res_L1); simpl; lia.
Qed.

Lemma cut1 : CursorCut DD Θb St1 M1 N2 U1.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (bound1_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
    first [ assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

Lemma straddler1 : Straddler DD Θb C1 A2 N2.
Proof.
  intros R π E x _ Hx Hpos (π' & τ & Hne & _ & _ & Hin). apply N2_roots in Hin. apply N2_roots in Hx.
  rewrite Hpos in Hx. simpl in Hx, Hin. subst π. by destruct π'.
Qed.

Lemma memberfront1 : MemberFront DD Θb St1 A2 M1 N2 U1.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lr L1 ∨ E = lf) by (destruct (obs1_cases _ _ _ HO) as [(_ & _ & ->)|(_ & _ & ->)]; tauto).
  assert (Hlx' : lx = lr Lb ∨ lx = lr L1 ∨ lx = lf).
  { unfold N2, N1, U1 in Hlx. set_unfold in Hlx. tauto. }
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θb St1 M1 N2 U1 lx cb).
    { destruct Hlx' as [->|[->| ->]].
      - exists (cTree 0 0). left. split; [unfold N2, N1; set_solver|exact M1_res_Lb].
      - exists (cTree 0 1). left. split; [exact L1_N2|exact M1_res_L1].
      - exists (cP 1). right. split; [unfold U1; set_solver|]. exists (cP 0), P.
        split_and!; [exact M1_res_lf|tyat|exact vwf1_lf]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->| ->].
    + exists (cTree 0 1). split; [done|]. apply Front_pending; [exact L1_N2|exact M1_res_L1].
    + exists (cP 1). split; [done|].
      apply (Front_traversal _ _ _ _ (cP 0) P); [exact lf_notN2|exact M1_res_lf|tyat|exact vwf1_lf].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (obs1_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)];
      destruct (Front1_cases _ _ HE Hf) as [(Hx & ->)|(Hx & ->)]; try discriminate Hx;
      destruct (bound1_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma nurserycross1 : NurseryCross DD Θb M1 N2.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (N2_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; destruct (N2_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)];
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]);
    (refine (nc_ok_sound _ _ _ _ _ _ _ _ _ _ Hπ1 Hπ2 H1 H2 H3 H4 Hlt); reflexivity).
Qed.

Lemma storewf1 : StoreWF DD Θb Σ1 C1 A2 N2 U1 M1 St1.
Proof.
  destruct walk_cover_order1 as (Hw & Hc & Hn).
  split_and!; [exact complete1|exact creal1|exact allocwf1|exact nursery1|exact Hw|exact Hc|exact disjoint1
    |exact chains1|exact entrymax1|exact Hn|exact cut1|exact straddler1|exact memberfront1|exact nurserycross1].
Qed.

Lemma sb_e3 : SinglyBoundAgainst e3 [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma HJ3 : label_at t3 [] =
  Some (MkTLabel (RTags [P; Tree; Tree] Lb) (JExp (MkEJ Θb (MkTyCtx Γ1 Σ1 C1) Ω2 (ELetLoc (lr L2) (LAdvTags (lr L1) Node) e4) tT Ωf))).
Proof. reflexivity. Qed.

Lemma tyat_pR : TyAt DD Θb pR Tree.
Proof. tyat. Qed.

Lemma pR_N1 : pos_extend pR [κN1] = pRN.
Proof. reflexivity. Qed.

Example ex_tags_claim_below :
  StoreWF DD Θb Σ1 C1 A2 N2 U1 M1 St1 ∧
  (* the exhibited witnesses *)
  (∃ K2 jj τs2, [κN1] = [MkKey K2 jj] ∧ InCtors DD Tree K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Tree) ∧
  (∃ τκ cx ce cf, TypeAt DD Tree [κN1] τκ ∧ TyAt DD Θb pRN τκ ∧ MRes DD Θb M1 lf cx ∧ VWF DD St1 pRN cx τκ ce ∧
     Front DD Θb St1 M1 N2 (lr L1) cf ∧
     (∃ iκ, root_at cf [κN1] = Some iκ ∧ cur_idx cx < iκ) ∧
     (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf ([κN1] ++ πe) = Some b ∧ a ≤ b) ∧
     τκ = P ∧ cx = cP 0 ∧ ce = cP 1 ∧ cf = cTree 0 1 ∧ MRes DD Θb M1 (lr L1) cf ∧
     root_at cf [κN1] = Some 1 ∧ root_at ce [] = Some 1) ∧
  (* the universal forms *)
  (∀ cx cf iκ, MRes DD Θb M1 lf cx → Front DD Θb St1 M1 N2 (lr L1) cf → root_at cf [κN1] = Some iκ → cur_idx cx < iκ) ∧
  (∀ ce cf, EndOf DD Θb St1 M1 lf ce → Front DD Θb St1 M1 N2 (lr L1) cf → ∀ τκ πe, TypeAt DD Tree [κN1] τκ →
     PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf ([κN1] ++ πe) = Some b ∧ a ≤ b).
Proof.
  pose proof (lem_advance_claim_below_tags (DD := DD) (FD := []) t3 Θb (MkTyCtx Γ1 Σ1 C1) Ω2 e3 tT Ωf valid_t3 cc_t3
    eq_refl St1 M1 (MkAtom 120) (MkRegion 120) DD_wf wlog1 AOfSort_A2 M1_wf storewf1 sb_e3 out_root_Ωf pR (lr L1) obs1_L1
    [] [P; Tree; Tree] Lb Θb (MkTyCtx Γ1 Σ1 C1) Ω2 (lr L2) (lr L1) Node e4 tT Ωf HJ3 eq_refl ltac:(reflexivity) eq_refl
    eq_refl Tree [κN1] Lb tyat_pR PathOf_Tree_N1 ltac:(done) ltac:(simpl; unfold U1; set_solver))
    as (H1 & (τκ & cx & ce & cf & Hτ & HT & Hcx & Hce & Hcf & Hi & Hb) & H3 & H4).
  simpl in HT, Hcx, Hce.
  assert (τκ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
  assert (cx = cP 0) as -> by exact (MRes_functional _ _ _ _ M1_unique Hcx M1_res_lf).
  assert (ce = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St1_wo Hce vwf1_lf).
  assert (cf = cTree 0 1) as ->
    by exact (Front_functional _ _ _ _ _ _ DD_wf M1_unique Hcf (Front_pending _ _ _ _ _ L1_N2 M1_res_L1)).
  split_and!; [exact storewf1|exact H1| |exact H3|exact H4].
  exists P, (cP 0), (cP 1), (cTree 0 1). split_and!; try done. exact M1_res_L1.
Qed.

(** lem:family-frontier at the same node: the frontier [M(L1^R) = ⟨0⟩(⟨1⟩)]
    stands past [MaxIdx(R, St1) = -1]; at the written descendant
    [R.(Node,1)] ([MaxIdx = 0]) its index is [1]. *)
Example ex_tags_family_frontier :
  max_idx St1 pR = (-1)%Z ∧ max_idx St1 pRN = 0%Z ∧
  Front DD Θb St1 M1 N2 (lr L1) (cTree 0 1) ∧ (Z.of_nat (cur_idx (cTree 0 1)) > max_idx St1 pR)%Z ∧
  (∀ πc, PathOf DD Tree πc → πc ≠ [] →
     ∃ k, root_at (cTree 0 1) πc = Some k ∧ (Z.of_nat k > max_idx St1 (pos_extend pR πc))%Z) ∧
  root_at (cTree 0 1) [κN1] = Some 1 ∧ (Z.of_nat 1 > max_idx St1 pRN)%Z.
Proof.
  assert (Hcf : Front DD Θb St1 M1 N2 (lr L1) (cTree 0 1)) by exact (Front_pending _ _ _ _ _ L1_N2 M1_res_L1).
  assert (Hm0 : max_idx St1 pR = (-1)%Z) by reflexivity.
  assert (Hm1 : max_idx St1 pRN = 0%Z) by reflexivity.
  assert (Hf : (Z.of_nat (cur_idx (cTree 0 1)) > max_idx St1 pR)%Z) by (rewrite Hm0; simpl; lia).
  split_and!; [exact Hm0|exact Hm1|exact Hcf|exact Hf| |reflexivity|rewrite Hm1; lia].
  exact (lem_family_frontier_tags (DD := DD) (FD := []) t3 Θb (MkTyCtx Γ1 Σ1 C1) Ω2 e3 tT Ωf valid_t3 cc_t3
    eq_refl St1 M1 (MkAtom 120) (MkRegion 120) DD_wf wlog1 AOfSort_A2 M1_wf storewf1 sb_e3 out_root_Ωf pR (lr L1) obs1_L1
    [] [P; Tree; Tree] Lb Θb (MkTyCtx Γ1 Σ1 C1) Ω2 (lr L2) (lr L1) Node e4 tT Ωf HJ3 eq_refl ltac:(reflexivity) eq_refl
    eq_refl Tree (cTree 0 1) tyat_pR Hcf Hf).
Qed.


(** ** 2. T-LetLoc-After at the root of [Examples.Typing]'s [t5], [L2^R] a nested [Node] *)

Definition St2 : Store :=
  [(MkAddr pRN 0, MkP); (MkAddr pRN 1, MkP); (MkAddr pR 2, Leaf); (MkAddr pR 3, Leaf); (MkAddr pR 1, Node)].
Definition M2 : MEnv := {[lr Lb := cTree 0 0; lr L1 := cTree 0 1; lr L2 := cTree 1 1]}.

Notation L2N := (MkLoc L2 pRN).

Lemma St2_wo : WriteOnce St2.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma M2_res_Lb : MRes DD Θb M2 (lr Lb) (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M2_res_L1 : MRes DD Θb M2 (lr L1) (cTree 0 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M2_res_L2 : MRes DD Θb M2 (lr L2) (cTree 1 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M2_res_lf : MRes DD Θb M2 lf (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cTree 0 0) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.
Lemma M2_res_L2N : MRes DD Θb M2 L2N (cP 1).
Proof. apply (MRes_below' _ _ _ _ _ (cTree 1 1) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.

Lemma M2_unique : MAtomsUnique M2.
Proof. atoms_unique M2. Qed.

Lemma M2_wf : MWF DD Θb M2.
Proof.
  split; [|exact M2_unique]. intros l c Hl. unfold M2 in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|constructor|apply cTree_IsCursor].
Qed.

Lemma wlog2 : WLog (AllocPos DD Θb M2) St2.
Proof.
  apply (MS.wlog_root _ M2 Lb Rb Tree (cTree 0 0)); [reflexivity|reflexivity|apply cTree_IsCursor|by_decide|exact St2_wo].
Qed.

Lemma vwf2_lf : VWF DD St2 pRN (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (tmkp pRN 0). split; [apply mkp_valid; tag1|reflexivity]. Qed.
Lemma vwf2_L2N : VWF DD St2 pRN (cP 1) P (cP 2).
Proof. apply VWF_iff_tree. exists (tmkp pRN 1). split; [apply mkp_valid; tag1|reflexivity]. Qed.
Lemma node2_valid : Valid DD St2 (tnode pR 1 1).
Proof. apply node_valid; tag1. Qed.
Lemma vwf2_L2 : VWF DD St2 pR (cTree 1 1) Tree (cTree 4 2).
Proof. apply VWF_iff_tree. exists (tnode pR 1 1). split; [exact node2_valid|reflexivity]. Qed.

Lemma obs2_cases R π E :
  Observe DD Θb (Ac L2) R π (OLoc E) → (R = Rb ∧ π = [] ∧ E = lr L2) ∨ (R = Rb ∧ π = [κN1] ∧ E = L2N).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - apply lookup_singleton_Some in HA as [_ [=]].
  - apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θb in HΘ. rewrite lookup_singleton in HΘ. injection HΘ as <-.
    injection HE as ->. apply paths_Tree in Hp as [->| ->]; [left|right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma obs2_L2 : Observe DD Θb (Ac L2) Rb [] (OLoc (lr L2)).
Proof. apply observe_spec. reflexivity. Qed.

Lemma N4_res l c : l ∈ N4 → MRes DD Θb M2 l c → (l = lr Lb ∧ c = cTree 0 0) ∨ (l = lr L1 ∧ c = cTree 0 1).
Proof.
  intros Hn Hc. unfold N4 in Hn. set_unfold in Hn. destruct Hn as [->| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ M2_unique Hc M2_res_Lb).
  - right. split; [done|]. exact (MRes_functional _ _ _ _ M2_unique Hc M2_res_L1).
Qed.

Lemma L2_notN4 : lr L2 ∉ N4.
Proof. unfold N4. set_solver. Qed.
Lemma L2N_notN4 : L2N ∉ N4.
Proof. unfold N4. set_solver. Qed.
Lemma lf_notN4 : lf ∉ N4.
Proof. unfold N4. set_solver. Qed.

Definition ms2 : list MS.mem :=
  [MS.Mem lf (cP 0) P (cP 1) (tmkp pRN 0); MS.Mem (lr L2) (cTree 1 1) Tree (cTree 4 2) (tnode pR 1 1)].

Lemma ms2_locs : MS.locs ms2 = U4.
Proof. unfold MS.locs, U4. simpl. set_solver. Qed.

Lemma ms2_ok : Forall (MS.MemOK Θb St2 M2) ms2.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]].
  - split_and!; [exact M2_res_lf|tyat|apply mkp_valid; tag1|reflexivity].
  - split_and!; [exact M2_res_L2|tyat|exact node2_valid|reflexivity].
Qed.

Lemma bound2_cases lx c :
  lx ∈ N4 ∪ U4 → MemBoundary DD Θb St2 M2 N4 U4 lx c →
  (lx = lr Lb ∧ c = cTree 0 0) ∨ (lx = lr L1 ∧ c = cTree 0 1) ∨ (lx = lf ∧ c = cP 1) ∨ (lx = lr L2 ∧ c = cTree 4 2).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - destruct (N4_res _ _ Hn Hc) as [H|H]; tauto.
  - rewrite <-ms2_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) ms2_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf M2_unique He He').
    unfold ms2 in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma Front2_cases E cf :
  (E = lr L2 ∨ E = L2N) → Front DD Θb St2 M2 N4 E cf → (E = lr L2 ∧ cf = cTree 4 2) ∨ (E = L2N ∧ cf = cP 2).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->| ->].
    + left. split; [done|]. rewrite (MRes_functional _ _ _ _ M2_unique Hc0 M2_res_L2) in Hv.
      assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St2_wo Hv vwf2_L2).
    + right. split; [done|]. rewrite (MRes_functional _ _ _ _ M2_unique Hc0 M2_res_L2N) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St2_wo Hv vwf2_L2N).
  - exfalso. destruct HE as [->| ->].
    + rewrite (MRes_functional _ _ _ _ M2_unique Hc0 M2_res_L2) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (L2_notN4 HN)|].
      apply Hno. exists Tree, (cTree 4 2). split; [tyat|exact vwf2_L2].
    + rewrite (MRes_functional _ _ _ _ M2_unique Hc0 M2_res_L2N) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (L2N_notN4 HN)|].
      apply Hno. exists P, (cP 2). split; [tyat|exact vwf2_L2N].
Qed.

Lemma complete2 : Complete DD Θb St2 M2 Σ4.
Proof.
  intros l Hl. unfold Σ4, Σ1 in Hl. set_unfold in Hl. destruct Hl as [[[]| ->]| ->].
  - exists (cP 0). split; [exact M2_res_lf|]. exists P, (cP 1). split; [tyat|exact vwf2_lf].
  - exists (cTree 1 1). split; [exact M2_res_L2|]. exists Tree, (cTree 4 2). split; [tyat|exact vwf2_L2].
Qed.

Lemma creal2 : CReal DD Θb St2 C2 M2.
Proof.
  intros l le Hl. unfold C2, C1, C0 in Hl. map_cases Hl.
  - apply Realizes_Tags_iff. split; [done|]. exists (cTree 1 1), (cTree 0 1).
    split_and!; [exact M2_res_L2|exact M2_res_L1|reflexivity].
  - apply Realizes_Field_iff. split; [done|]. exists (cTree 0 1), (cTree 0 0), (cP 0), (cP 1).
    split_and!; [exact M2_res_L1|exact M2_res_Lb|reflexivity|exact vwf2_lf|reflexivity].
  - apply Realizes_Start_iff. split; [|reflexivity]. exists (cTree 0 0). split; [exact M2_res_Lb|].
    exact (zero_proj_allzero (DD := DD) Tree _ [] _ zero_Tree eq_refl).
Qed.

Lemma allocwf2 : AllocWF DD Θb St2 M2 (Ac L2) N4.
Proof.
  split.
  - intros R HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (obs2_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)].
    + exists (cTree 1 1), Tree. split_and!; [exact M2_res_L2|tyat| |].
      * intros _. left. exists (cTree 4 2). exact vwf2_L2.
      * intros Hn. exfalso. exact (L2_notN4 Hn).
    + exists (cP 1), P. split_and!; [exact M2_res_L2N|tyat| |].
      * intros _. left. exists (cP 2). exact vwf2_L2N.
      * intros Hn. exfalso. exact (L2N_notN4 Hn).
Qed.

Lemma nursery2 : Nursery DD Θb St2 M2 N4.
Proof.
  intros l Hl. unfold N4 in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cTree 0 0). split; [exact M2_res_Lb|rewrite written_at_spec; by_decide].
  - exists (cTree 0 1). split; [exact M2_res_L1|rewrite written_at_spec; by_decide].
Qed.

Lemma keys2 l c : M2 !! l = Some c → pos_region (loc_pos l) = Rb.
Proof. intros Hl. unfold M2 in Hl. map_cases Hl; reflexivity. Qed.

Lemma walk_cover_order2 :
  ClaimsWalk DD Θb St2 M2 U4 ∧ ClaimsCover DD Θb St2 M2 U4 ∧ NodeOrder DD Θb St2 M2 U4.
Proof.
  rewrite <-ms2_locs.
  destruct (MS.clauses_of_checks Θb St2 M2 ms2 M2_wf ms2_ok eq_refl _
    (λ ρ, MS.alloc_region Θb M2 Rb Tree ρ keys2 eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma disjoint2 : ClaimsDisjoint DD Θb St2 M2 U4.
Proof. rewrite <-ms2_locs. exact (MS.disjoint_of_checks Θb St2 M2 ms2 M2_wf ms2_ok eq_refl). Qed.

Lemma fp2 : FieldPred C2 (lr Lb) (lr L1).
Proof. split; [done|]. do 3 eexists. reflexivity. Qed.

Lemma joined2 : FieldJoined C2 pR (lr Lb) (lr L1) ∧ FieldJoined C2 pR (lr L1) (lr Lb).
Proof.
  assert (Hc : FieldPosChain C2 pR [lr Lb; lr L1]).
  { split; [split_and!; [done|repeat constructor|]|];
      intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done; injection Ha as <-; injection Hb as <-;
      [apply FieldPred_Pred|]; exact fp2. }
  split; exists [lr Lb; lr L1], (lr Lb), (lr L1); split_and!; try done; [by left|by right].
Qed.

Lemma uses2 : ChainsUses C2 N4.
Proof.
  intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold C2, C1, C0 in H1, H2. map_cases H1; map_cases H2; simpl in S1, S2;
    congruence.
Qed.

Lemma chains2 : Chains DD Θb C2 (Ac L2) M2 N4.
Proof.
  split_and!; [|exact uses2|].
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (N4_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; destruct (N4_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)];
      simpl; (split; [intros _|intros _; reflexivity]);
      first [by apply FieldJoined_refl|exact (proj1 joined2)|exact (proj2 joined2)].
  - intros R π E HO HE. exfalso.
    destruct (obs2_cases _ _ _ HO) as [(_ & _ & ->)|(_ & _ & ->)]; [exact (L2_notN4 HE)|exact (L2N_notN4 HE)].
Qed.

Lemma entrymax2 : EntryMax DD Θb (Ac L2) M2 N4.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (obs2_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)];
    destruct (N4_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; simpl in Hpx; try discriminate Hpx;
    rewrite (MRes_functional _ _ _ _ M2_unique HcE M2_res_L2); simpl; lia.
Qed.

Lemma cut2 : CursorCut DD Θb St2 M2 N4 U4.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (bound2_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
    first [ assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

Lemma straddler2 : Straddler DD Θb C2 (Ac L2) N4.
Proof.
  intros R π E x _ Hx Hpos (π' & τ & Hne & _ & _ & Hin). apply N4_roots in Hin. apply N4_roots in Hx.
  rewrite Hpos in Hx. simpl in Hx, Hin. subst π. by destruct π'.
Qed.

Lemma memberfront2 : MemberFront DD Θb St2 (Ac L2) M2 N4 U4.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lr L2 ∨ E = L2N) by (destruct (obs2_cases _ _ _ HO) as [(_ & _ & ->)|(_ & _ & ->)]; tauto).
  assert (Hlx' : lx = lr Lb ∨ lx = lr L1 ∨ lx = lf ∨ lx = lr L2).
  { unfold N4, U4 in Hlx. set_unfold in Hlx. tauto. }
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θb St2 M2 N4 U4 lx cb).
    { destruct Hlx' as [->|[->|[->| ->]]].
      - exists (cTree 0 0). left. split; [unfold N4; set_solver|exact M2_res_Lb].
      - exists (cTree 0 1). left. split; [unfold N4; set_solver|exact M2_res_L1].
      - exists (cP 1). right. split; [unfold U4; set_solver|]. exists (cP 0), P.
        split_and!; [exact M2_res_lf|tyat|exact vwf2_lf].
      - exists (cTree 4 2). right. split; [unfold U4; set_solver|]. exists (cTree 1 1), Tree.
        split_and!; [exact M2_res_L2|tyat|exact vwf2_L2]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->| ->].
    + exists (cTree 4 2). split; [done|].
      apply (Front_traversal _ _ _ _ (cTree 1 1) Tree); [exact L2_notN4|exact M2_res_L2|tyat|exact vwf2_L2].
    + exists (cP 2). split; [done|].
      apply (Front_traversal _ _ _ _ (cP 1) P); [exact L2N_notN4|exact M2_res_L2N|tyat|exact vwf2_L2N].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (obs2_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)];
      destruct (Front2_cases _ _ HE Hf) as [(Hx & ->)|(Hx & ->)]; try discriminate Hx;
      destruct (bound2_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma nurserycross2 : NurseryCross DD Θb M2 N4.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (N4_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; destruct (N4_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)];
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]);
    (refine (nc_ok_sound _ _ _ _ _ _ _ _ _ _ Hπ1 Hπ2 H1 H2 H3 H4 Hlt); reflexivity).
Qed.

Lemma storewf2 : StoreWF DD Θb Σ4 C2 (Ac L2) N4 U4 M2 St2.
Proof.
  destruct walk_cover_order2 as (Hw & Hc & Hn).
  split_and!; [exact complete2|exact creal2|exact allocwf2|exact nursery2|exact Hw|exact Hc|exact disjoint2
    |exact chains2|exact entrymax2|exact Hn|exact cut2|exact straddler2|exact memberfront2|exact nurserycross2].
Qed.

Lemma sb_e5 : SinglyBoundAgainst e5 [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma HJ5 : label_at t5 [] =
  Some (MkTLabel RAfter (JExp (MkEJ Θb (MkTyCtx Γ4 Σ4 C2) Ω4 (ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2))) e6) tT Ωf))).
Proof. reflexivity. Qed.

Lemma Front2_L2 : Front DD Θb St2 M2 N4 (lr L2) (cTree 4 2).
Proof. apply (Front_traversal _ _ _ _ (cTree 1 1) Tree); [exact L2_notN4|exact M2_res_L2|tyat|exact vwf2_L2]. Qed.

Example ex_after_claim_below :
  StoreWF DD Θb Σ4 C2 (Ac L2) N4 U4 M2 St2 ∧
  (∃ K2 jj τs2, [κN1] = [MkKey K2 jj] ∧ InCtors DD Tree K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Tree) ∧
  (∃ τκ cx ce cf, TypeAt DD Tree [κN1] τκ ∧ TyAt DD Θb pRN τκ ∧ MRes DD Θb M2 lf cx ∧ VWF DD St2 pRN cx τκ ce ∧
     Front DD Θb St2 M2 N4 (lr L2) cf ∧
     (∃ iκ, root_at cf [κN1] = Some iκ ∧ cur_idx cx < iκ) ∧
     (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf ([κN1] ++ πe) = Some b ∧ a ≤ b) ∧
     τκ = P ∧ cx = cP 0 ∧ ce = cP 1 ∧ cf = cTree 4 2 ∧
     (* the frontier is the end of [L2^R]'s own traversal; non-adjacent start, strict room at the end *)
     EndOf DD Θb St2 M2 (lr L2) cf ∧ root_at cf [κN1] = Some 2 ∧ cur_idx cx + 1 < 2 ∧ root_at ce [] = Some 1 ∧ 1 < 2) ∧
  (∀ cx cf iκ, MRes DD Θb M2 lf cx → Front DD Θb St2 M2 N4 (lr L2) cf → root_at cf [κN1] = Some iκ → cur_idx cx < iκ) ∧
  (∀ ce cf, EndOf DD Θb St2 M2 lf ce → Front DD Θb St2 M2 N4 (lr L2) cf → ∀ τκ πe, TypeAt DD Tree [κN1] τκ →
     PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf ([κN1] ++ πe) = Some b ∧ a ≤ b).
Proof.
  pose proof (lem_advance_claim_below_after (DD := DD) (FD := []) t5 Θb (MkTyCtx Γ4 Σ4 C2) Ω4 e5 tT Ωf valid_t5 cc_t5
    eq_refl St2 M2 (MkAtom 120) (MkRegion 120) DD_wf wlog2 (AOfSort_const Θb Rb Tree L2 eq_refl) M2_wf storewf2 sb_e5
    out_root_Ωf pR (lr L2) obs2_L2 [] Θb (MkTyCtx Γ4 Σ4 C2) Ω4 (lr L3) (MkLTy Tree (lr L2)) e6 tT Ωf HJ5
    ltac:(reflexivity) eq_refl eq_refl eq_refl Tree [κN1] Lb tyat_pR PathOf_Tree_N1 ltac:(done)
    ltac:(simpl; unfold U4; set_solver))
    as (H1 & (τκ & cx & ce & cf & Hτ & HT & Hcx & Hce & Hcf & Hi & Hb) & H3 & H4).
  simpl in HT, Hcx, Hce, Hcf.
  assert (τκ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
  assert (cx = cP 0) as -> by exact (MRes_functional _ _ _ _ M2_unique Hcx M2_res_lf).
  assert (ce = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St2_wo Hce vwf2_lf).
  assert (cf = cTree 4 2) as -> by exact (Front_functional _ _ _ _ _ _ DD_wf M2_unique Hcf Front2_L2).
  split_and!; [exact storewf2|exact H1| |exact H3|exact H4].
  exists P, (cP 0), (cP 1), (cTree 4 2). split_and!; try done; try (simpl; lia).
  exists (cTree 1 1), Tree. split_and!; [exact M2_res_L2|tyat|exact vwf2_L2].
Qed.

(** lem:family-frontier at the same node: the frontier [⟨4⟩(⟨2⟩)] stands past
    [MaxIdx(R, St2) = 3]; at the written descendant [R.(Node,1)]
    ([MaxIdx = 1]) its index is [2]. *)
Example ex_after_family_frontier :
  max_idx St2 pR = 3%Z ∧ max_idx St2 pRN = 1%Z ∧
  (Z.of_nat (cur_idx (cTree 4 2)) > max_idx St2 pR)%Z ∧
  (∀ πc, PathOf DD Tree πc → πc ≠ [] →
     ∃ k, root_at (cTree 4 2) πc = Some k ∧ (Z.of_nat k > max_idx St2 (pos_extend pR πc))%Z) ∧
  root_at (cTree 4 2) [κN1] = Some 2 ∧ (Z.of_nat 2 > max_idx St2 pRN)%Z.
Proof.
  assert (Hm0 : max_idx St2 pR = 3%Z) by reflexivity.
  assert (Hm1 : max_idx St2 pRN = 1%Z) by reflexivity.
  assert (Hf : (Z.of_nat (cur_idx (cTree 4 2)) > max_idx St2 pR)%Z) by (rewrite Hm0; simpl; lia).
  split_and!; [exact Hm0|exact Hm1|exact Hf| |reflexivity|rewrite Hm1; lia].
  exact (lem_family_frontier_after (DD := DD) (FD := []) t5 Θb (MkTyCtx Γ4 Σ4 C2) Ω4 e5 tT Ωf valid_t5 cc_t5
    eq_refl St2 M2 (MkAtom 120) (MkRegion 120) DD_wf wlog2 (AOfSort_const Θb Rb Tree L2 eq_refl) M2_wf storewf2 sb_e5
    out_root_Ωf pR (lr L2) obs2_L2 [] Θb (MkTyCtx Γ4 Σ4 C2) Ω4 (lr L3) (MkLTy Tree (lr L2)) e6 tT Ωf HJ5
    ltac:(reflexivity) eq_refl eq_refl eq_refl Tree (cTree 4 2) tyat_pR Front2_L2 Hf).
Qed.

(** ** 3. T-LetLoc-After at the nonempty path [ρB = R_o.(MkBox,1)]

    [tA]: [letloc Lc3^ρ = after(Tree@Lc2^ρ) in eBz] over [Examples.ClaimDescends]'s
    [eBz]. The after-advance adds [Lc3^ρ] and [Lc3^{ρ.(Node,1)}] to [N], so its
    continuation [tBz'] is [tBz] with that input [N] ([NB0']), the [Leaf]
    [tBleaf'] also clearing [Lc3^{ρ.(Node,1)}]; the rest ([tBw]) is unchanged. *)

Notation pBN := (MkPos Ro [κB1; κN1]).
Notation lc2N := (MkLoc Lc2 (MkPos Ro [κB1; κN1])).

Definition NB0' : LocSet := {[lo0; lout; lc1; lc3; lc3N]}.
Definition ΩB0' : AlCtx := MkAlCtx AB0 NB0' UB0.
Definition CBr2 : CEnv := {[lc1 := LAdvField lout Node 1 (MkLTy P loutN); lc2 := LAdvTags lc1 Node]}.
Definition fA : Family := fam_point (fam_point (fam_const DD Box Lo) [κB1] Lc2) [κB1; κN1] Lc2.
Definition AA : AEnv := {[Ro := Started fA]}.
Definition NA : LocSet := {[lo0; lout; lc1]}.
Definition ΩA : AlCtx := MkAlCtx AA NA UB0.
Definition eA : Expr := ELetLoc lc3 (LAfter (MkLTy Tree lc2)) eBz.

Definition tBleaf' : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0' (EData Leaf lc3 []) (MkLTy Tree lc3) ΩBz).
Definition tBz' : rtree TLabel := RNode (MkTLabel (RLet ΩBz) (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0' eBz tBx ΩBe)))
  [tBleaf'; tBw].
Definition tA : rtree TLabel := RNode (MkTLabel RAfter (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA eA tBx ΩBe))) [tBz'].

Lemma valid_tBleaf' : TValid DD [] tBleaf'.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold NB0'. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. unfold NB0' in Hin.
    set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; simplify_eq. split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lc3. split_and!; [done|obs|unfold NB0'; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_fB].
  - intros x. unfold NB0', NBz. split.
    + intros Hx. split_and!; [set_solver|set_solver|set_solver|].
      intros (K' & j' & π' & _ & _ & ->). set_solver.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[[[->| ->]| ->]| ->]| ->];
        [set_solver|set_solver|set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold UB0, UBz. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [left|left|left|by right];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_tBz' : TValid DD [] tBz'.
Proof. apply adequacy_Let. exists tBleaf', tBw. split_and!; [done|apply valid_tBleaf'|apply valid_tBw|eprem|eprem]. Qed.

Lemma FamEq_desc_fA : FamEq (fam_desc DD Box [κB1] Lc3 fA) fB.
Proof.
  intros π. unfold fam_desc. case_decide as Hd.
  - unfold fB, fam_point. apply desc_B1 in Hd as [->| ->]; reflexivity.
  - unfold fA, fB, fam_point. case_decide as H1; [subst; exfalso; apply Hd, desc_B1; tauto|].
    case_decide as H2; [subst; exfalso; apply Hd, desc_B1; tauto|done].
Qed.

Ltac unfold_A := unfold CBr2, CBr, NA, NB0', NB0, UB0, ΣB0 in *.
Ltac fresh_set_A := apply Fresh_locset_iff; intros ?x ?Hx; unfold_A; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_cenv_A := apply Fresh_cenv_iff; intros ?l ?le ?Hx; unfold_A; map_cases Hx; (split; by_decide).

Lemma fresh_tA : FreshCtx (NAtom Lc3) (MkTyCtx ∅ ΣB0 CBr2) ΩA.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩA].
  split_and!; [apply Fresh_tenv_iff; intros ? ? Hx; done|fresh_set_A|fresh_cenv_A| |fresh_set_A|fresh_set_A].
  apply AFresh_atom. intros R f π L' HA Hf. unfold AA in HA.
  apply lookup_singleton_Some in HA as [_ [= <-]]. unfold fA, fam_point in Hf.
  destruct (decide (π = [κB1; κN1])); [by injection Hf as <-|].
  destruct (decide (π = [κB1])); [by injection Hf as <-|]. by apply fam_const_Some in Hf as [-> _].
Qed.

Lemma valid_tA : TValid DD [] tA.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold ΣB0. set_solver.
    + tyat.
    + unfold UB0. set_solver.
    + unfold NA. set_solver.
    + intros _. exists Lo. unfold NA. set_solver.
    + intros πc Lx _ Hne Hin. unfold NA in Hin. set_unfold in Hin.
      destruct πc; [done|]. repeat destruct Hin as [Hin|Hin]; simplify_eq.
    + apply fresh_tA.
    + set_solver.
    + done.
  - exists tBz'. split_and!; [done|apply valid_tBz'|]. simpl. split_and!; try done.
    + apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_fA].
    + intros x. unfold NA, NB0'. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by left; set_solver
                |by right; exists [κB1]; split; [exists Box; split; [reflexivity|apply desc_B1; by left]|]
                |by right; exists [κB1; κN1]; split; [exists Box; split; [reflexivity|apply desc_B1; by right]|]].
      * intros [Hx|(q & (τR & HR & Hq) & ->)]; [set_solver|]. simpl in HR. injection HR as <-.
        apply desc_B1 in Hq as [->| ->]; set_solver.
Qed.

Lemma cc_tA : ClauseComplete tA.
Proof. unfold tA, tBz', tBleaf', tBw, tBnode, tBf1, tBf2, tBbox, leaf. cc_tac. Qed.

(** *** The root input's store well-formedness: [St4], [M3 = M4] without [Lc3] *)

Definition M3 : MEnv := {[lo0 := cBox 0 0 0 0; lc1 := cTree 0 1; lc2 := cTree 1 1]}.

Lemma M3_res_lo0 : MRes DD Θh M3 lo0 (cBox 0 0 0 0).
Proof. apply (MRes_at _ _ _ _ _ Box Box); [reflexivity|reflexivity|constructor]. Qed.
Lemma M3_res_lout : MRes DD Θh M3 lout (cTree 0 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply PathOf_Box_B1|reflexivity]. Qed.
Lemma M3_res_loutN : MRes DD Θh M3 loutN (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.
Lemma M3_res_lpB : MRes DD Θh M3 lpB (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.
Lemma M3_res_lc1 : MRes DD Θh M3 lc1 (cTree 0 1).
Proof. apply (MRes_at _ _ _ _ _ Box Tree); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.
Lemma M3_res_lc2 : MRes DD Θh M3 lc2 (cTree 1 1).
Proof. apply (MRes_at _ _ _ _ _ Box Tree); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.
Lemma M3_res_lc2N : MRes DD Θh M3 lc2N (cP 1).
Proof.
  exists [κB1], [κN1], Box, Tree, (cTree 1 1). split_and!; [reflexivity|reflexivity|reflexivity| |apply PathOf_Tree_N1|reflexivity].
  apply type_at_exact_spec; reflexivity.
Qed.

Lemma M3_unique : MAtomsUnique M3.
Proof. atoms_unique M3. Qed.

Lemma M3_wf : MWF DD Θh M3.
Proof.
  split; [|exact M3_unique]. intros l c Hl. unfold M3 in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|first [constructor|apply type_at_exact_spec; reflexivity]|
    first [apply cBox_IsCursor|apply cTree_IsCursor]].
Qed.

Lemma wlog3 : WLog (AllocPos DD Θh M3) St4.
Proof. apply (MS.wlog_root _ M3 Lo Ro Box (cBox 0 0 0 0)); [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|exact St4_wo]. Qed.

Lemma AOfSort_AA : AOfSort DD Θh AA.
Proof.
  intros R' f Hf. unfold AA in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists Box. split; [reflexivity|]. intros π. unfold fA, fam_point, fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|apply paths_Box; tauto|by destruct H'].
Qed.

Lemma obs3_cases R π E :
  Observe DD Θh AA R π (OLoc E) →
  (R = Ro ∧ π = [] ∧ E = lo0) ∨ (R = Ro ∧ π = [κB1] ∧ E = lc2) ∨ (R = Ro ∧ π = [κB1; κN1] ∧ E = lc2N) ∨
  (R = Ro ∧ π = [κB2] ∧ E = lpB).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - unfold AA in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold AA in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θh in HΘ. rewrite lookup_insert_ne, lookup_insert_ne, lookup_singleton in HΘ by done. injection HΘ as <-.
    injection HE as ->. apply paths_Box in Hp as [->|[->|[->| ->]]]; [left|right; left|right; right; left|right; right; right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma obs3_lo0 : Observe DD Θh AA Ro [] (OLoc lo0).
Proof. apply observe_spec. reflexivity. Qed.

Lemma NA_res l c : l ∈ NA → MRes DD Θh M3 l c →
  (l = lo0 ∧ c = cBox 0 0 0 0) ∨ (l = lout ∧ c = cTree 0 0) ∨ (l = lc1 ∧ c = cTree 0 1).
Proof.
  intros Hn Hc. unfold NA in Hn. set_unfold in Hn. destruct Hn as [[->| ->]| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ M3_unique Hc M3_res_lo0).
  - right; left. split; [done|]. exact (MRes_functional _ _ _ _ M3_unique Hc M3_res_lout).
  - right; right. split; [done|]. exact (MRes_functional _ _ _ _ M3_unique Hc M3_res_lc1).
Qed.

Lemma lo0_NA : lo0 ∈ NA.
Proof. unfold NA. set_solver. Qed.
Lemma lc2_notNA : lc2 ∉ NA.
Proof. unfold NA. set_solver. Qed.
Lemma lc2N_notNA : lc2N ∉ NA.
Proof. unfold NA. set_solver. Qed.
Lemma lpB_notNA : lpB ∉ NA.
Proof. unfold NA. set_solver. Qed.
Lemma loutN_notNA : loutN ∉ NA.
Proof. unfold NA. set_solver. Qed.

Lemma ms3_ok : Forall (MS.MemOK Θh St4 M3) ms4.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]]].
  - split_and!; [exact M3_res_loutN|tyat|apply mkp_valid; tag_at4|reflexivity].
  - split_and!; [exact M3_res_lc2|tyat|apply leaf_valid; tag_at4|reflexivity].
  - split_and!; [exact M3_res_lpB|tyat|apply mkp_valid; tag_at4|reflexivity].
Qed.

Lemma bound3_cases lx c :
  lx ∈ NA ∪ UB0 → MemBoundary DD Θh St4 M3 NA UB0 lx c →
  (lx = lo0 ∧ c = cBox 0 0 0 0) ∨ (lx = lout ∧ c = cTree 0 0) ∨ (lx = lc1 ∧ c = cTree 0 1) ∨
  (lx = loutN ∧ c = cP 1) ∨ (lx = lc2 ∧ c = cTree 2 1) ∨ (lx = lpB ∧ c = cP 1).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - destruct (NA_res _ _ Hn Hc) as [H|[H|H]]; tauto.
  - rewrite <-ms4_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) ms3_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf M3_unique He He').
    unfold ms4 in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma lc2N_untraversed : ¬ ∃ τ c1, TyAt DD Θh (loc_pos lc2N) τ ∧ VWF DD St4 (loc_pos lc2N) (cP 1) τ c1.
Proof. intros (τ & c1 & _ & Hv). apply VWF_root_written in Hv. revert Hv. rewrite written_at_spec. by_decide. Qed.

Lemma Front3_cases E cf :
  (E = lo0 ∨ E = lc2 ∨ E = lc2N ∨ E = lpB) → Front DD Θh St4 M3 NA E cf →
  (E = lo0 ∧ cf = cBox 0 0 0 0) ∨ (E = lc2 ∧ cf = cTree 2 1) ∨ (E = lc2N ∧ cf = cP 1) ∨ (E = lpB ∧ cf = cP 1).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->|[->|[->| ->]]].
    + exfalso. exact (Hn lo0_NA).
    + right; left. split; [done|]. rewrite (MRes_functional _ _ _ _ M3_unique Hc0 M3_res_lc2) in Hv.
      assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo Hv vwf_lc2).
    + exfalso. rewrite (MRes_functional _ _ _ _ M3_unique Hc0 M3_res_lc2N) in Hv.
      apply lc2N_untraversed. by exists τ, cf.
    + right; right; right. split; [done|]. rewrite (MRes_functional _ _ _ _ M3_unique Hc0 M3_res_lpB) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo Hv vwf_lpB).
  - destruct HE as [->|[->|[->| ->]]].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ M3_unique Hc0 M3_res_lo0).
    + exfalso. rewrite (MRes_functional _ _ _ _ M3_unique Hc0 M3_res_lc2) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (lc2_notNA HN)|].
      apply Hno. exists Tree, (cTree 2 1). split; [tyat|exact vwf_lc2].
    + right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ M3_unique Hc0 M3_res_lc2N).
    + exfalso. rewrite (MRes_functional _ _ _ _ M3_unique Hc0 M3_res_lpB) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (lpB_notNA HN)|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwf_lpB].
Qed.

Lemma complete3 : Complete DD Θh St4 M3 ΣB0.
Proof.
  intros l Hl. unfold ΣB0 in Hl. set_unfold in Hl. destruct Hl as [[->| ->]| ->].
  - exists (cP 0). split; [exact M3_res_loutN|]. exists P, (cP 1). split; [tyat|exact vwf_loutN].
  - exists (cTree 1 1). split; [exact M3_res_lc2|]. exists Tree, (cTree 2 1). split; [tyat|exact vwf_lc2].
  - exists (cP 0). split; [exact M3_res_lpB|]. exists P, (cP 1). split; [tyat|exact vwf_lpB].
Qed.

Lemma creal3 : CReal DD Θh St4 CBr2 M3.
Proof.
  intros l le Hl. unfold CBr2 in Hl. map_cases Hl.
  - apply Realizes_Field_iff. split; [done|]. exists (cTree 0 1), (cTree 0 0), (cP 0), (cP 1).
    split_and!; [apply M3_res_lc1|apply M3_res_lout|reflexivity|exact vwf_loutN|reflexivity].
  - apply Realizes_Tags_iff. split; [done|]. exists (cTree 1 1), (cTree 0 1).
    split_and!; [apply M3_res_lc2|apply M3_res_lc1|reflexivity].
Qed.

Lemma allocwf3 : AllocWF DD Θh St4 M3 AA NA.
Proof.
  split.
  - intros R HR. unfold AA in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (obs3_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]].
    + exists (cBox 0 0 0 0), Box. split_and!; [exact M3_res_lo0|tyat| |].
      * intros Hn. exfalso. exact (Hn lo0_NA).
      * intros _. unfold EntryPending. by_decide.
    + exists (cTree 1 1), Tree. split_and!; [exact M3_res_lc2|tyat| |].
      * intros _. left. exists (cTree 2 1). exact vwf_lc2.
      * intros Hn. exfalso. exact (lc2_notNA Hn).
    + exists (cP 1), P. split_and!; [exact M3_res_lc2N|tyat| |].
      * intros _. right. rewrite written_at_spec. by_decide.
      * intros Hn. exfalso. exact (lc2N_notNA Hn).
    + exists (cP 0), P. split_and!; [exact M3_res_lpB|tyat| |].
      * intros _. left. exists (cP 1). exact vwf_lpB.
      * intros Hn. exfalso. exact (lpB_notNA Hn).
Qed.

Lemma nursery3 : Nursery DD Θh St4 M3 NA.
Proof.
  intros l Hl. unfold NA in Hl. set_unfold in Hl. destruct Hl as [[->| ->]| ->].
  - exists (cBox 0 0 0 0). split; [apply M3_res_lo0|rewrite written_at_spec; by_decide].
  - exists (cTree 0 0). split; [apply M3_res_lout|rewrite written_at_spec; by_decide].
  - exists (cTree 0 1). split; [apply M3_res_lc1|rewrite written_at_spec; by_decide].
Qed.

Lemma keys3 l c : M3 !! l = Some c → pos_region (loc_pos l) = Ro.
Proof. intros Hl. unfold M3 in Hl. map_cases Hl; reflexivity. Qed.

Lemma walk_cover_order3 :
  ClaimsWalk DD Θh St4 M3 UB0 ∧ ClaimsCover DD Θh St4 M3 UB0 ∧ NodeOrder DD Θh St4 M3 UB0.
Proof.
  rewrite <-ms4_locs.
  destruct (MS.clauses_of_checks Θh St4 M3 ms4 M3_wf ms3_ok eq_refl _
    (λ ρ, MS.alloc_region Θh M3 Ro Box ρ keys3 eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma disjoint3 : ClaimsDisjoint DD Θh St4 M3 UB0.
Proof. rewrite <-ms4_locs. exact (MS.disjoint_of_checks Θh St4 M3 ms4 M3_wf ms3_ok eq_refl). Qed.

Lemma fp3 : FieldPred CBr2 lout lc1.
Proof. split; [done|]. do 3 eexists. reflexivity. Qed.

Lemma joined3 : FieldJoined CBr2 ρB lout lc1 ∧ FieldJoined CBr2 ρB lc1 lout.
Proof.
  assert (Hc : FieldPosChain CBr2 ρB [lout; lc1]).
  { split; [split_and!; [done|repeat constructor|]|];
      intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done; injection Ha as <-; injection Hb as <-;
      [apply FieldPred_Pred|]; exact fp3. }
  split; exists [lout; lc1], lout, lc1; split_and!; try done; [by left|by right].
Qed.

Lemma uses3 : ChainsUses CBr2 NA.
Proof.
  intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold CBr2 in H1, H2. map_cases H1; map_cases H2; simpl in S1, S2;
    congruence.
Qed.

Lemma chains3 : Chains DD Θh CBr2 AA M3 NA.
Proof.
  split_and!; [|exact uses3|].
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (NA_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
      destruct (NA_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hp; try discriminate Hp;
      simpl; (split; [intros _|intros _; reflexivity]);
      first [by apply FieldJoined_refl|exact (proj1 joined3)|exact (proj2 joined3)].
  - intros R π E HO HE (l1 & le & Hl1 & Hs).
    destruct (obs3_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      [|exact (lc2_notNA HE)|exact (lc2N_notNA HE)|exact (lpB_notNA HE)].
    unfold CBr2 in Hl1. map_cases Hl1; simpl in Hs; injection Hs as Hs; discriminate Hs.
Qed.

Lemma entrymax3 : EntryMax DD Θh AA M3 NA.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (obs3_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
    destruct (NA_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hpx; try discriminate Hpx.
  - rewrite (MRes_functional _ _ _ _ M3_unique HcE M3_res_lo0). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ M3_unique HcE M3_res_lc2). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ M3_unique HcE M3_res_lc2). simpl. lia.
Qed.

Lemma cut3 : CursorCut DD Θh St4 M3 NA UB0.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (bound3_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]];
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

(** swf:straddler: [L_o^{R_o}] spans ([L_o^ρ] is pending) and is its own
    chain root; nothing else spans. *)
Lemma straddler3 : Straddler DD Θh CBr2 AA NA.
Proof.
  intros R π E x HO Hx Hpos (π' & τ & Hne & _ & _ & Hin).
  unfold NA in Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; simpl in Hpos; injection Hpos as <- <-.
  - destruct HO as (τR & _ & _ & [(HA & _)|(f & L & HA & Hf & HE)]); [discriminate HA|].
    unfold AA in HA. rewrite lookup_singleton in HA. injection HA as <-.
    assert (Hf0 : fA [] = Some Lo) by reflexivity. rewrite Hf0 in Hf. injection Hf as <-.
    injection HE as ->. apply CR_base. by apply notin_fieldlinks_none.
  - exfalso. unfold Below, pos_extend, NA in Hin; simpl in Hin; set_unfold in Hin.
    repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
  - exfalso. unfold Below, pos_extend, NA in Hin; simpl in Hin; set_unfold in Hin.
    repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
Qed.

Lemma memberfront3 : MemberFront DD Θh St4 AA M3 NA UB0.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lo0 ∨ E = lc2 ∨ E = lc2N ∨ E = lpB).
  { destruct (obs3_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]]; tauto. }
  assert (Hlx' : lx = lo0 ∨ lx = lout ∨ lx = lc1 ∨ lx = loutN ∨ lx = lc2 ∨ lx = lpB).
  { unfold NA, UB0 in Hlx. set_unfold in Hlx. tauto. }
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θh St4 M3 NA UB0 lx cb).
    { destruct Hlx' as [->|[->|[->|[->|[->| ->]]]]].
      - exists (cBox 0 0 0 0). left. split; [exact lo0_NA|exact M3_res_lo0].
      - exists (cTree 0 0). left. split; [unfold NA; set_solver|exact M3_res_lout].
      - exists (cTree 0 1). left. split; [unfold NA; set_solver|exact M3_res_lc1].
      - exists (cP 1). right. split; [unfold UB0; set_solver|]. exists (cP 0), P.
        split_and!; [exact M3_res_loutN|tyat|exact vwf_loutN].
      - exists (cTree 2 1). right. split; [unfold UB0; set_solver|]. exists (cTree 1 1), Tree.
        split_and!; [exact M3_res_lc2|tyat|exact vwf_lc2].
      - exists (cP 1). right. split; [unfold UB0; set_solver|]. exists (cP 0), P.
        split_and!; [exact M3_res_lpB|tyat|exact vwf_lpB]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->|[->|[->| ->]]].
    + exists (cBox 0 0 0 0). split; [done|]. apply Front_pending; [exact lo0_NA|exact M3_res_lo0].
    + exists (cTree 2 1). split; [done|].
      apply (Front_traversal _ _ _ _ (cTree 1 1) Tree); [exact lc2_notNA|exact M3_res_lc2|tyat|exact vwf_lc2].
    + exists (cP 1). split; [done|]. apply Front_failed; [exact St4_wo|exact M3_res_lc2N|exact lc2N_untraversed].
    + exists (cP 1). split; [done|].
      apply (Front_traversal _ _ _ _ (cP 0) P); [exact lpB_notNA|exact M3_res_lpB|tyat|exact vwf_lpB].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (obs3_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      destruct (Front3_cases _ _ HE Hf) as [(Hx & ->)|[(Hx & ->)|[(Hx & ->)|(Hx & ->)]]]; try discriminate Hx;
      destruct (bound3_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma nurserycross3 : NurseryCross DD Θh M3 NA.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (NA_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
    destruct (NA_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hp; try discriminate Hp;
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (nc_ok_sound _ _ _ _ _ _ _ _ _ _ Hπ1 Hπ2 H1 H2 H3 H4 Hlt); reflexivity).
Qed.

Lemma storewf3 : StoreWF DD Θh ΣB0 CBr2 AA NA UB0 M3 St4.
Proof.
  destruct walk_cover_order3 as (Hw & Hc & Hn).
  split_and!; [exact complete3|exact creal3|exact allocwf3|exact nursery3|exact Hw|exact Hc|exact disjoint3
    |exact chains3|exact entrymax3|exact Hn|exact cut3|exact straddler3|exact memberfront3|exact nurserycross3].
Qed.

Lemma sb_eA : SinglyBoundAgainst eA [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma HJA : label_at tA [] =
  Some (MkTLabel RAfter (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA (ELetLoc lc3 (LAfter (MkLTy Tree lc2)) eBz) tBx ΩBe))).
Proof. reflexivity. Qed.

Lemma tyat_ρB : TyAt DD Θh ρB Tree.
Proof. tyat. Qed.

Lemma Front3_lc2 : Front DD Θh St4 M3 NA lc2 (cTree 2 1).
Proof. apply (Front_traversal _ _ _ _ (cTree 1 1) Tree); [exact lc2_notNA|exact M3_res_lc2|tyat|exact vwf_lc2]. Qed.

Example ex_after_box_claim_below :
  TValid DD [] tA ∧ StoreWF DD Θh ΣB0 CBr2 AA NA UB0 M3 St4 ∧
  (∃ K2 jj τs2, [κN1] = [MkKey K2 jj] ∧ InCtors DD Tree K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Tree) ∧
  (∃ τκ cx ce cf, TypeAt DD Tree [κN1] τκ ∧ TyAt DD Θh pBN τκ ∧ MRes DD Θh M3 loutN cx ∧ VWF DD St4 pBN cx τκ ce ∧
     Front DD Θh St4 M3 NA lc2 cf ∧
     (∃ iκ, root_at cf [κN1] = Some iκ ∧ cur_idx cx < iκ) ∧
     (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf ([κN1] ++ πe) = Some b ∧ a ≤ b) ∧
     τκ = P ∧ cx = cP 0 ∧ ce = cP 1 ∧ cf = cTree 2 1 ∧ EndOf DD Θh St4 M3 lc2 cf ∧
     root_at cf [κN1] = Some 1 ∧ root_at ce [] = Some 1) ∧
  (∀ cx cf iκ, MRes DD Θh M3 loutN cx → Front DD Θh St4 M3 NA lc2 cf → root_at cf [κN1] = Some iκ → cur_idx cx < iκ) ∧
  (∀ ce cf, EndOf DD Θh St4 M3 loutN ce → Front DD Θh St4 M3 NA lc2 cf → ∀ τκ πe, TypeAt DD Tree [κN1] τκ →
     PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf ([κN1] ++ πe) = Some b ∧ a ≤ b).
Proof.
  pose proof (lem_advance_claim_below_after (DD := DD) (FD := []) tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA eA tBx ΩBe valid_tA cc_tA
    eq_refl St4 M3 (MkAtom 120) (MkRegion 120) DD_wf wlog3 AOfSort_AA M3_wf storewf3 sb_eA out_root_ΩBe ρB lo0 obs3_lo0
    [] Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) eBz tBx ΩBe HJA ltac:(reflexivity) eq_refl eq_refl eq_refl
    Tree [κN1] Lo tyat_ρB PathOf_Tree_N1 ltac:(done) ltac:(simpl; unfold UB0; set_solver))
    as (H1 & (τκ & cx & ce & cf & Hτ & HT & Hcx & Hce & Hcf & Hi & Hb) & H3 & H4).
  simpl in HT, Hcx, Hce, Hcf.
  assert (τκ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
  assert (cx = cP 0) as -> by exact (MRes_functional _ _ _ _ M3_unique Hcx M3_res_loutN).
  assert (ce = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo Hce vwf_loutN).
  assert (cf = cTree 2 1) as -> by exact (Front_functional _ _ _ _ _ _ DD_wf M3_unique Hcf Front3_lc2).
  split_and!; [exact valid_tA|exact storewf3|exact H1| |exact H3|exact H4].
  exists P, (cP 0), (cP 1), (cTree 2 1). split_and!; try done.
  exists (cTree 1 1), Tree. split_and!; [exact M3_res_lc2|tyat|exact vwf_lc2].
Qed.

(** lem:family-frontier at [ρB]: [MaxIdx(ρB, St4) = 1 < 2]; at the written
    descendant [ρB.(Node,1)] ([MaxIdx = 0]) the frontier's index is [1]. *)
Example ex_after_box_family_frontier :
  max_idx St4 ρB = 1%Z ∧ max_idx St4 pBN = 0%Z ∧
  (Z.of_nat (cur_idx (cTree 2 1)) > max_idx St4 ρB)%Z ∧
  (∀ πc, PathOf DD Tree πc → πc ≠ [] →
     ∃ k, root_at (cTree 2 1) πc = Some k ∧ (Z.of_nat k > max_idx St4 (pos_extend ρB πc))%Z) ∧
  root_at (cTree 2 1) [κN1] = Some 1 ∧ (Z.of_nat 1 > max_idx St4 pBN)%Z.
Proof.
  assert (Hm0 : max_idx St4 ρB = 1%Z) by reflexivity.
  assert (Hm1 : max_idx St4 pBN = 0%Z) by reflexivity.
  assert (Hf : (Z.of_nat (cur_idx (cTree 2 1)) > max_idx St4 ρB)%Z) by (rewrite Hm0; simpl; lia).
  split_and!; [exact Hm0|exact Hm1|exact Hf| |reflexivity|rewrite Hm1; lia].
  exact (lem_family_frontier_after (DD := DD) (FD := []) tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA eA tBx ΩBe valid_tA cc_tA
    eq_refl St4 M3 (MkAtom 120) (MkRegion 120) DD_wf wlog3 AOfSort_AA M3_wf storewf3 sb_eA out_root_ΩBe ρB lo0 obs3_lo0
    [] Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) eBz tBx ΩBe HJA ltac:(reflexivity) eq_refl eq_refl eq_refl
    Tree (cTree 2 1) tyat_ρB Front3_lc2 Hf).
Qed.

(** ** 4. T-LetLoc-After at [R.ε] after a written [Leaf]: an unwritten descendant

    [t9]: [letloc L2^R = after(Tree@L^R) in let z : Tree@L2^R = Leaf L2^R in L^R],
    at [Examples.Typing]'s [Ωf] ([L^R] consumable, [N = ∅]). The store [St9]
    holds only the [Leaf] at [R[0]]: nothing is written at [R.(Node,1)]. *)

Definition Σ9 : LocSet := {[lr Lb]}.
Definition C9 : CEnv := {[lr L2 := LAfter (MkLTy Tree (lr Lb))]}.
Definition N9 : LocSet := {[lr L2; MkLoc L2 pRN]}.
Definition U9 : LocSet := {[lr Lb]}.
Definition U9' : LocSet := {[lr Lb; lr L2]}.
Definition Ω9 : AlCtx := MkAlCtx (Ac L2) N9 U9.
Definition Ω9' : AlCtx := MkAlCtx (Ac L2) ∅ U9'.
Definition e9v : Expr := EVal (VLoc (lr Lb)).
Definition e9l : Expr := ELet vz (MkLTy Tree (lr L2)) (EData Leaf (lr L2) []) e9v.
Definition e9 : Expr := ELetLoc (lr L2) (LAfter (MkLTy Tree (lr Lb))) e9l.

Definition t9leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θb (MkTyCtx ∅ Σ9 C9) Ω9 (EData Leaf (lr L2) []) (MkLTy Tree (lr L2)) Ω9').
Definition t9v : rtree TLabel :=
  leaf RConcLoc (MkEJ Θb (MkTyCtx (<[vz := MkLTy Tree (lr L2)]> ∅) (Σ9 ∪ {[lr L2]}) C9) Ω9' e9v tT Ω9').
Definition t9l : rtree TLabel := RNode (MkTLabel (RLet Ω9') (JExp (MkEJ Θb (MkTyCtx ∅ Σ9 C9) Ω9 e9l tT Ω9'))) [t9leaf; t9v].
Definition t9 : rtree TLabel := RNode (MkTLabel RAfter (JExp (MkEJ Θb (MkTyCtx ∅ Σ9 ∅) Ωf e9 tT Ω9'))) [t9l].

Lemma valid_t9leaf : TValid DD [] t9leaf.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold N9. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold N9 in Hin. set_unfold in Hin. destruct Hin as [[=]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists L2. split_and!; [done|obs|unfold N9; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold N9. split.
    + intros Hx. set_solver.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [->| ->]; [done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold U9, U9'. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left|by right];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_t9v : TValid DD [] t9v.
Proof. apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold Σ9; set_solver|tyat|reflexivity]. Qed.

Lemma valid_t9l : TValid DD [] t9l.
Proof. apply adequacy_Let. exists t9leaf, t9v. split_and!; [done|apply valid_t9leaf|apply valid_t9v|eprem|eprem]. Qed.

Lemma fresh_t9 : FreshCtx (NAtom L2) (MkTyCtx ∅ Σ9 ∅) Ωf.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U Ωf].
  split_and!.
  - apply Fresh_tenv_iff. intros ? ? Hx. done.
  - apply Fresh_locset_iff. intros x Hx. unfold Σ9 in Hx. set_unfold in Hx. subst. by_decide.
  - apply Fresh_cenv_iff. intros ? ? Hx. done.
  - by apply AFresh_atom_const.
  - apply Fresh_locset_iff. intros x Hx. set_solver.
  - apply Fresh_locset_iff. intros x Hx. set_unfold in Hx. subst. by_decide.
Qed.

Lemma valid_t9 : TValid DD [] t9.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold Σ9. set_solver.
    + tyat.
    + set_solver.
    + set_solver.
    + done.
    + intros πc Lx _ Hne Hin. set_solver.
    + apply fresh_t9.
    + set_solver.
    + done.
  - exists t9l. split_and!; [done|apply valid_t9l|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. unfold N9. split.
      * intros Hx. set_unfold in Hx. destruct Hx as [->| ->];
          [right; exists []; split; [apply DescAt_root_Tree; by left|done]
          |right; exists [κN1]; split; [apply DescAt_root_Tree; by right|done]].
      * intros [Hx|(q & Hq%DescAt_root_Tree & ->)]; [set_solver|destruct Hq as [->| ->]; set_solver].
Qed.

Lemma cc_t9 : ClauseComplete t9.
Proof. unfold t9, t9l, t9leaf, t9v, leaf. cc_tac. Qed.

(** *** The root input's store well-formedness *)

Definition St9 : Store := [(MkAddr pR 0, Leaf)].
Definition M9 : MEnv := {[lr Lb := cTree 0 0]}.

Lemma St9_wo : WriteOnce St9.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma M9_res_Lb : MRes DD Θb M9 (lr Lb) (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M9_res_lf : MRes DD Θb M9 lf (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cTree 0 0) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.

Lemma M9_unique : MAtomsUnique M9.
Proof. atoms_unique M9. Qed.

Lemma M9_wf : MWF DD Θb M9.
Proof.
  split; [|exact M9_unique]. intros l c Hl. unfold M9 in Hl. map_cases Hl.
  eexists _, _; split_and!; [reflexivity|constructor|apply cTree_IsCursor].
Qed.

Lemma wlog9 : WLog (AllocPos DD Θb M9) St9.
Proof.
  apply (MS.wlog_root _ M9 Lb Rb Tree (cTree 0 0)); [reflexivity|reflexivity|apply cTree_IsCursor|by_decide|exact St9_wo].
Qed.

Lemma leaf9_valid : Valid DD St9 (tleaf pR 0 0).
Proof. apply leaf_valid; tag1. Qed.
Lemma vwf9_Lb : VWF DD St9 pR (cTree 0 0) Tree (cTree 1 0).
Proof. apply VWF_iff_tree. exists (tleaf pR 0 0). split; [exact leaf9_valid|reflexivity]. Qed.

Lemma obs9_cases R π E :
  Observe DD Θb (Ac Lb) R π (OLoc E) → (R = Rb ∧ π = [] ∧ E = lr Lb) ∨ (R = Rb ∧ π = [κN1] ∧ E = lf).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - apply lookup_singleton_Some in HA as [_ [=]].
  - apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θb in HΘ. rewrite lookup_singleton in HΘ. injection HΘ as <-.
    injection HE as ->. apply paths_Tree in Hp as [->| ->]; [left|right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma obs9_Lb : Observe DD Θb (Ac Lb) Rb [] (OLoc (lr Lb)).
Proof. apply observe_spec. reflexivity. Qed.

Definition ms9 : list MS.mem := [MS.Mem (lr Lb) (cTree 0 0) Tree (cTree 1 0) (tleaf pR 0 0)].

Lemma ms9_locs : MS.locs ms9 = U9.
Proof. unfold MS.locs, U9. simpl. set_solver. Qed.

Lemma ms9_ok : Forall (MS.MemOK Θb St9 M9) ms9.
Proof. apply Forall_cons; split; [|apply Forall_nil_2]. split_and!; [exact M9_res_Lb|tyat|exact leaf9_valid|reflexivity]. Qed.

Lemma bound9_cases lx c : lx ∈ ∅ ∪ U9 → MemBoundary DD Θb St9 M9 ∅ U9 lx c → lx = lr Lb ∧ c = cTree 1 0.
Proof.
  intros _ [[Hn _]|[Hu He]]; [set_solver|].
  rewrite <-ms9_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
  pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) ms9_ok m Hm)) as He'.
  rewrite (EndOf_functional _ _ _ _ _ DD_wf M9_unique He He').
  unfold ms9 in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma Front9_Lb : Front DD Θb St9 M9 ∅ (lr Lb) (cTree 1 0).
Proof. apply (Front_traversal _ _ _ _ (cTree 0 0) Tree); [set_solver|exact M9_res_Lb|tyat|exact vwf9_Lb]. Qed.

Lemma keys9 l c : M9 !! l = Some c → pos_region (loc_pos l) = Rb.
Proof. intros Hl. unfold M9 in Hl. map_cases Hl; reflexivity. Qed.

Lemma storewf9 : StoreWF DD Θb Σ9 ∅ (Ac Lb) ∅ U9 M9 St9.
Proof.
  destruct (MS.clauses_of_checks Θb St9 M9 ms9 M9_wf ms9_ok eq_refl _
    (λ ρ, MS.alloc_region Θb M9 Rb Tree ρ keys9 eq_refl) eq_refl) as (Hw & Hc & Hn & _).
  rewrite ms9_locs in Hw, Hc, Hn.
  split_and!; [| | | |exact Hw|exact Hc| | | |exact Hn| | | | ].
  - intros l Hl. unfold Σ9 in Hl. apply elem_of_singleton in Hl as ->.
    exists (cTree 0 0). split; [exact M9_res_Lb|]. exists Tree, (cTree 1 0). split; [tyat|exact vwf9_Lb].
  - intros l le Hl. done.
  - split.
    + intros R HR. apply lookup_singleton_Some in HR as [_ [=]].
    + intros R π E HO. destruct (obs9_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)].
      * exists (cTree 0 0), Tree. split_and!; [exact M9_res_Lb|tyat| |set_solver].
        intros _. left. exists (cTree 1 0). exact vwf9_Lb.
      * exists (cP 0), P. split_and!; [exact M9_res_lf|tyat| |set_solver].
        intros _. right. rewrite written_at_spec. by_decide.
  - intros l Hl. set_solver.
  - rewrite <-ms9_locs. exact (MS.disjoint_of_checks Θb St9 M9 ms9 M9_wf ms9_ok eq_refl).
  - split_and!.
    + intros x y cx cy Hx. set_solver.
    + intros x l1 l2 le1 le2 Hx. set_solver.
    + intros R π E HO HE. set_solver.
  - intros R π E x cx cE HO Hx. set_solver.
  - intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
    apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
    destruct (bound9_cases _ _ Hlx Hb) as (-> & ->).
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
    refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity.
  - intros R π E x HO Hx. set_solver.
  - intros R π E lx HO Hlx Hpx _.
    assert (Hlx' : lx = lr Lb) by (unfold U9 in Hlx; set_solver). subst lx.
    destruct (obs9_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)]; [|discriminate Hpx].
    split.
    + exists (cTree 1 0), (cTree 1 0). split; [|exact Front9_Lb]. right. split; [unfold U9; set_solver|].
      exists (cTree 0 0), Tree. split_and!; [exact M9_res_Lb|tyat|exact vwf9_Lb].
    + intros cb cf τ π' Hb Hf HT Hπ'.
      destruct (bound9_cases _ _ Hlx Hb) as (_ & ->).
      rewrite (Front_functional _ _ _ _ _ _ DD_wf M9_unique Hf Front9_Lb).
      assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity.
  - intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx. set_solver.
Qed.

Lemma sb_e9 : SinglyBoundAgainst e9 [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma out_root_Ω9' : ∀ y, y ∈ ac_U Ω9' → pos_path (loc_pos y) = [].
Proof. intros y Hy. unfold Ω9', U9' in Hy. simpl in Hy. set_unfold in Hy. by destruct Hy as [-> | ->]. Qed.

Lemma HJ9 : label_at t9 [] =
  Some (MkTLabel RAfter (JExp (MkEJ Θb (MkTyCtx ∅ Σ9 ∅) Ωf (ELetLoc (lr L2) (LAfter (MkLTy Tree (lr Lb))) e9l) tT Ω9'))).
Proof. reflexivity. Qed.

(** lem:family-frontier at [t9]: the frontier of the consumable [L^R] is its
    traversal end [⟨1⟩(⟨0⟩)], past [MaxIdx(R, St9) = 0]; at the unwritten
    descendant [R.(Node,1)] ([MaxIdx = -1]) its index is [0]. *)
Example ex_after_unwritten_family_frontier :
  StoreWF DD Θb Σ9 ∅ (Ac Lb) ∅ U9 M9 St9 ∧
  max_idx St9 pR = 0%Z ∧ max_idx St9 pRN = (-1)%Z ∧ written_at St9 pRN = ∅ ∧
  Front DD Θb St9 M9 ∅ (lr Lb) (cTree 1 0) ∧ EndOf DD Θb St9 M9 (lr Lb) (cTree 1 0) ∧
  (Z.of_nat (cur_idx (cTree 1 0)) > max_idx St9 pR)%Z ∧
  (∀ πc, PathOf DD Tree πc → πc ≠ [] →
     ∃ k, root_at (cTree 1 0) πc = Some k ∧ (Z.of_nat k > max_idx St9 (pos_extend pR πc))%Z) ∧
  root_at (cTree 1 0) [κN1] = Some 0 ∧ (Z.of_nat 0 > max_idx St9 pRN)%Z.
Proof.
  assert (Hm0 : max_idx St9 pR = 0%Z) by reflexivity.
  assert (Hm1 : max_idx St9 pRN = (-1)%Z) by reflexivity.
  assert (Hf : (Z.of_nat (cur_idx (cTree 1 0)) > max_idx St9 pR)%Z) by (rewrite Hm0; simpl; lia).
  split_and!; [exact storewf9|exact Hm0|exact Hm1| |exact Front9_Lb| |exact Hf| |reflexivity|rewrite Hm1; lia].
  - apply set_eq. intros i. rewrite written_at_spec. split; [|set_solver]. intros Hi. exfalso. revert Hi. by_decide.
  - exists (cTree 0 0), Tree. split_and!; [exact M9_res_Lb|tyat|exact vwf9_Lb].
  - exact (lem_family_frontier_after (DD := DD) (FD := []) t9 Θb (MkTyCtx ∅ Σ9 ∅) Ωf e9 tT Ω9' valid_t9 cc_t9
      eq_refl St9 M9 (MkAtom 120) (MkRegion 120) DD_wf wlog9 (AOfSort_const Θb Rb Tree Lb eq_refl) M9_wf storewf9 sb_e9
      out_root_Ω9' pR (lr Lb) obs9_Lb [] Θb (MkTyCtx ∅ Σ9 ∅) Ωf (lr L2) (MkLTy Tree (lr Lb)) e9l tT Ω9' HJ9
      ltac:(reflexivity) eq_refl eq_refl eq_refl Tree (cTree 1 0) tyat_pR Front9_Lb Hf).
Qed.

(** ** 5. T-LetLoc-Advance-Tags at the nonempty path [ρB = R_o.(MkBox,1)]

    [tT5]: [letloc Lc2^ρ = advanceTags(Lc1^ρ, Node) in let y : Tree@Lc2^ρ = Leaf Lc2^ρ in eA],
    [eA] the after-advance of section 3. The binder [y] extends [Γ] in every
    later judgment, so [tA] and [tBz'] are rebuilt over [Γy = {y ↦ Tree@Lc2^ρ}]
    ([tA2], [tBz2], …); their proofs are those of [Examples.ClaimDescends]. *)

Notation vyB := (MkVar 212).

Definition Γy : TEnv := <[vyB := MkLTy Tree lc2]> ∅.
Definition ΓBz2 : TEnv := <[vzB := MkLTy Tree lc3]> Γy.
Definition ΓB12 : TEnv := <[vbB := MkLTy Tree lout]> ΓBz2.

Definition jBz2 (v : Val) (t : LTy) : EJ := MkEJ Θh (MkTyCtx ΓBz2 ΣBz CBr) ΩBz (EVal v) t ΩBz.
Definition jBf2 (v : Val) (t : LTy) : EJ := MkEJ Θh (MkTyCtx ΓB12 ΣB1 CBf2) ΩBf2 (EVal v) t ΩBf2.

Definition tBbox2 : rtree TLabel :=
  RNode (MkTLabel (RData [Tree; P] [L1x; L2x] []) (JExp (MkEJ Θh (MkTyCtx ΓB12 ΣB1 CBf2) ΩBf2 eBx tBx ΩBe)))
    [leaf RVar (jBf2 (VVar vbB) (MkLTy Tree lout)); leaf RConcLoc (jBf2 (VLoc lpB) (MkLTy P lpB))].
Definition tBf22 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ΓB12 ΣB1 CBf1) ΩBf1 eBf2 tBx ΩBe))) [tBbox2].
Definition tBf12 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ΓB12 ΣB1 CBr) ΩBm eBf1 tBx ΩBe))) [tBf22].
Definition tBnode2 : rtree TLabel :=
  RNode (MkTLabel (RData [P; Tree; Tree] [Lc1] [Lc2; Lc3])
    (JExp (MkEJ Θh (MkTyCtx ΓBz2 ΣBz CBr) ΩBz eBnode (MkLTy Tree lout) ΩBm)))
    [leaf RConcLoc (jBz2 (VLoc loutN) (MkLTy P loutN)); leaf RConcLoc (jBz2 (VLoc lc2) (MkLTy Tree lc2));
     leaf RVar (jBz2 (VVar vzB) (MkLTy Tree lc3))].
Definition tBw2 : rtree TLabel :=
  RNode (MkTLabel (RLet ΩBm) (JExp (MkEJ Θh (MkTyCtx ΓBz2 ΣBz CBr) ΩBz eBw tBx ΩBe))) [tBnode2; tBf12].
Definition tBleaf2 : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx Γy ΣB0 CBr) ΩB0' (EData Leaf lc3 []) (MkLTy Tree lc3) ΩBz).
Definition tBz2 : rtree TLabel :=
  RNode (MkTLabel (RLet ΩBz) (JExp (MkEJ Θh (MkTyCtx Γy ΣB0 CBr) ΩB0' eBz tBx ΩBe))) [tBleaf2; tBw2].
Definition tA2 : rtree TLabel := RNode (MkTLabel RAfter (JExp (MkEJ Θh (MkTyCtx Γy ΣB0 CBr2) ΩA eA tBx ΩBe))) [tBz2].

Ltac unfold_B2 := unfold ΓB12, ΓBz2, Γy, ΣB1, ΣBz, ΣB0, CBf2, CBf1, CBr, NBf2, NBf1, NBm, UBm, NB0, NBz, UB0, UBz in *.
Ltac fresh_set_B2 := apply Fresh_locset_iff; intros ?x ?Hx; unfold_B2; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv_B2 := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold_B2; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac fresh_cenv_B2 := apply Fresh_cenv_iff; intros ?l ?le ?Hx; unfold_B2; map_cases Hx; (split; by_decide).

Lemma valid_tBleaf2 : TValid DD [] tBleaf2.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold NB0'. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. unfold NB0' in Hin.
    set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; simplify_eq. split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lc3. split_and!; [done|obs|unfold NB0'; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_fB].
  - intros x. unfold NB0', NBz. split.
    + intros Hx. split_and!; [set_solver|set_solver|set_solver|].
      intros (K' & j' & π' & _ & _ & ->). set_solver.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[[[->| ->]| ->]| ->]| ->];
        [set_solver|set_solver|set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold UB0, UBz. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [left|left|left|by right];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_tBnode2 : TValid DD [] tBnode2.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. simpl. split_and!.
    + done.
    + apply InCtors_Tree_Node.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists Lc1, Lo, P. split_and!; reflexivity.
    + intros _. exists Lc2, Lc1. split_and!; reflexivity.
    + intros k H1 H2. simpl in H2. assert (k = 1) as -> by lia. exists Lc3, Lc2. split_and!; reflexivity.
    + unfold NBz. set_solver.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. unfold NBz. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. apply paths_Tree in Hp as [->| ->]; [done|]. unfold NBz in Hin.
      set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; simplify_eq.
    + intros _. exists Lc3. split; [reflexivity|obs].
    + intros H. simpl in H. lia.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. unfold UBz. set_solver.
    + intros tt a Ha. destruct tt as [|[|tt]]; simpl in Ha; simplify_eq; unfold UBz; set_solver.
    + apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_Lo].
    + intros x. unfold NBm, NBz. split.
      * intros ->%elem_of_singleton. split_and!; [set_solver|done| |].
        -- intros a Ha. apply elem_of_list_singleton in Ha as ->. done.
        -- intros (K' & j' & π' & _ & _ & Heq). injection Heq as Heq. apply (f_equal length) in Heq. simpl in Heq. lia.
      * intros (Hx & Hne & Hn & _). set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [done|done|].
        exfalso. by apply (Hn Lc1); [left|].
    + intros x. unfold UBm, UBz. split.
      * intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left|by right].
        split_and!; [set_solver| |]; [intros jj H1 H2 [=]|intros a Ha [= ->]; set_solver].
      * intros [(Hx & Hj & Hn)| ->]; [|set_solver]. set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->].
        -- exfalso. by apply (Hj 1).
        -- exfalso. by apply (Hn Lc2); [left|].
        -- set_solver.
        -- exfalso. by apply (Hn Lc3); [right; left|].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [P; Tree; Tree] (lty_ty (MkLTy Tree lout)) = 1) by reflexivity. rewrite Hm.
    destruct i as [|[|[|i]]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [| |intros ?; lia].
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold ΣBz, ΣB0; set_solver|tyat|reflexivity].
      * intros _. exists P. split; [done|]. eprem.
    + split_and!; [|intros ?; lia|].
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold ΣBz, ΣB0; set_solver|tyat|reflexivity].
      * intros _. exists Lc2. split; [done|]. eprem.
    + split_and!; [|intros ?; lia|].
      * apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold ΣBz, ΣB0; set_solver|tyat|reflexivity].
      * intros _. exists Lc3. split; [done|]. eprem.
Qed.

Lemma valid_tBbox2 : TValid DD [] tBbox2.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [Tree; P] Box) with 2. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia.
      * exists L1x, Lo, Tree. split_and!; reflexivity.
      * exists L2x, L1x, P. split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + unfold NBf2, NBf1, NBm. set_solver.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia; injection Ha as <-;
        unfold NBf2, NBf1; set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x Hx. unfold NBf2, NBf1, NBm in Hx. set_unfold in Hx. by repeat destruct Hx as [Hx|Hx]; subst x.
    + intros H. lia.
    + intros _. exists L2x. split_and!; [done|obs|unfold NBf2; set_solver].
    + intros jj H1 H2. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia; unfold UBm; set_solver.
    + intros tt a Ha. done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|].
      destruct (decide (π = [])) as [->|]; [constructor|]. by apply const_support in Hf.
    + intros x. split; [set_solver|]. intros (Hx & Hne & Hn & _). unfold NBf2, NBf1, NBm in Hx.
      set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [done|exfalso; by apply (Hn L1x); [left|]|exfalso; by apply (Hn L2x); [right; left|]].
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & Hn)| ->]; [|set_solver]. exfalso. unfold UBm in Hx. set_unfold in Hx.
        destruct Hx as [->| ->]; [exact (Hj 2 ltac:(lia) ltac:(lia) eq_refl)|exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl)].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [Tree; P] (lty_ty tBx) = 2) by reflexivity. rewrite Hm.
    destruct i as [|[|i]]; simpl in Hv, Hk; simplify_eq.
    + split_and!.
      * apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold ΣB1; set_solver|tyat|reflexivity].
      * intros _. exists Tree. split; [done|]. eprem.
      * intros ?; lia.
    + split_and!.
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold ΣB1, ΣBz, ΣB0; set_solver|tyat|reflexivity].
      * intros _. exists P. split; [done|]. eprem.
      * intros ?; lia.
Qed.

Lemma fresh_Bf22 : FreshCtx (NAtom L2x) (MkTyCtx ΓB12 ΣB1 CBf1) ΩBf1.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩBf1].
  split_and!; [fresh_tenv_B2|fresh_set_B2|fresh_cenv_B2| |fresh_set_B2|fresh_set_B2].
  apply AFresh_atom. intros R f π L' HA Hf. unfold ABp1 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
  unfold fam_point in Hf. destruct (decide (π = [])); [by injection Hf as <-|]. apply fam_const_Some in Hf as [-> _]. done.
Qed.

Lemma fresh_Bf12 : FreshCtx (NAtom L1x) (MkTyCtx ΓB12 ΣB1 CBr) ΩBm.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩBm].
  split_and!; [fresh_tenv_B2|fresh_set_B2|fresh_cenv_B2|by apply AFresh_atom_const|fresh_set_B2|fresh_set_B2].
Qed.

Lemma valid_tBf22 : TValid DD [] tBf22.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold NBf1. set_solver.
    + unfold ΣB1, ΣBz, ΣB0. set_solver.
    + unfold UBm. set_solver.
    + apply tof_MkBox_2.
    + split_and!; [lia|done|]. exists [Lo; L1x]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists L1x, Lo, Tree. split_and!; [done|done|apply tof_MkBox_1|reflexivity].
    + apply fresh_Bf22.
    + set_solver.
    + done.
  - exists tBbox2. split_and!; [done|apply valid_tBbox2|]. simpl. split_and!; try done.
Qed.

Lemma valid_tBf12 : TValid DD [] tBf12.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold NBm. set_solver.
    + unfold ΣB1. set_solver.
    + unfold UBm. set_solver.
    + apply tof_MkBox_1.
    + by apply FieldChain_one.
    + apply fresh_Bf12.
    + set_solver.
    + done.
  - exists tBf22. split_and!; [done|apply valid_tBf22|]. simpl. split_and!; try done.
Qed.

Lemma valid_tBw2 : TValid DD [] tBw2.
Proof. apply adequacy_Let. exists tBnode2, tBf12. split_and!; [done|apply valid_tBnode2|apply valid_tBf12|eprem|eprem]. Qed.

Lemma valid_tBz2 : TValid DD [] tBz2.
Proof. apply adequacy_Let. exists tBleaf2, tBw2. split_and!; [done|apply valid_tBleaf2|apply valid_tBw2|eprem|eprem]. Qed.

Lemma fresh_tA2 : FreshCtx (NAtom Lc3) (MkTyCtx Γy ΣB0 CBr2) ΩA.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩA].
  split_and!; [fresh_tenv_B2|fresh_set_A|fresh_cenv_A| |fresh_set_A|fresh_set_A].
  apply AFresh_atom. intros R f π L' HA Hf. unfold AA in HA.
  apply lookup_singleton_Some in HA as [_ [= <-]]. unfold fA, fam_point in Hf.
  destruct (decide (π = [κB1; κN1])); [by injection Hf as <-|].
  destruct (decide (π = [κB1])); [by injection Hf as <-|]. by apply fam_const_Some in Hf as [-> _].
Qed.

Lemma valid_tA2 : TValid DD [] tA2.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold ΣB0. set_solver.
    + tyat.
    + unfold UB0. set_solver.
    + unfold NA. set_solver.
    + intros _. exists Lo. unfold NA. set_solver.
    + intros πc Lx _ Hne Hin. unfold NA in Hin. set_unfold in Hin.
      destruct πc; [done|]. repeat destruct Hin as [Hin|Hin]; simplify_eq.
    + apply fresh_tA2.
    + set_solver.
    + done.
  - exists tBz2. split_and!; [done|apply valid_tBz2|]. simpl. split_and!; try done.
    + apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_fA].
    + intros x. unfold NA, NB0'. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by left; set_solver
                |by right; exists [κB1]; split; [exists Box; split; [reflexivity|apply desc_B1; by left]|]
                |by right; exists [κB1; κN1]; split; [exists Box; split; [reflexivity|apply desc_B1; by right]|]].
      * intros [Hx|(q & (τR & HR & Hq) & ->)]; [set_solver|]. simpl in HR. injection HR as <-.
        apply desc_B1 in Hq as [->| ->]; set_solver.
Qed.

Definition ΣT : LocSet := {[loutN; lpB]}.
Definition CT : CEnv := {[lc1 := LAdvField lout Node 1 (MkLTy P loutN)]}.
Definition fT : Family := fam_point (fam_const DD Box Lo) [κB1] Lc1.
Definition AT : AEnv := {[Ro := Started fT]}.
Definition UT : LocSet := {[loutN; lpB]}.
Definition ΩT : AlCtx := MkAlCtx AT NA UT.
Definition NT2 : LocSet := {[lo0; lout; lc1; lc2; lc2N]}.
Definition ΩT2 : AlCtx := MkAlCtx AA NT2 UT.
Definition eTl : Expr := ELet vyB (MkLTy Tree lc2) (EData Leaf lc2 []) eA.
Definition eT : Expr := ELetLoc lc2 (LAdvTags lc1 Node) eTl.

Definition tTleaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx ∅ ΣT CBr2) ΩT2 (EData Leaf lc2 []) (MkLTy Tree lc2) ΩA).
Definition tTl : rtree TLabel :=
  RNode (MkTLabel (RLet ΩA) (JExp (MkEJ Θh (MkTyCtx ∅ ΣT CBr2) ΩT2 eTl tBx ΩBe))) [tTleaf; tA2].
Definition tT5 : rtree TLabel :=
  RNode (MkTLabel (RTags [P; Tree; Tree] Lo) (JExp (MkEJ Θh (MkTyCtx ∅ ΣT CT) ΩT eT tBx ΩBe))) [tTl].

Lemma FamEq_desc_fA2 : FamEq (fam_desc DD Box [κB1] Lc2 fA) fA.
Proof. intros π. unfold fam_desc. case_decide as Hd; [|done]. apply desc_B1 in Hd as [->| ->]; reflexivity. Qed.

Lemma FamEq_desc_fT : FamEq (fam_desc DD Box [κB1] Lc2 fT) fA.
Proof.
  intros π. unfold fam_desc. case_decide as Hd.
  - unfold fA, fam_point. apply desc_B1 in Hd as [->| ->]; reflexivity.
  - unfold fA, fT, fam_point. case_decide as H1; [subst; exfalso; apply Hd, desc_B1; tauto|].
    case_decide as H2; [subst; exfalso; apply Hd, desc_B1; tauto|done].
Qed.

Lemma PathsAt_ρB πc : PathsAt DD Θh ρB πc ↔ πc = [] ∨ πc = [κN1].
Proof.
  split.
  - intros (τ & HT & Hp). assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]). by apply paths_Tree.
  - intros H. exists Tree. split; [tyat|]. by apply paths_Tree.
Qed.

Lemma valid_tTleaf : TValid DD [] tTleaf.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold NT2. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. unfold NT2 in Hin.
    set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; simplify_eq. split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lc2. split_and!; [done|obs|unfold NT2; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_fA2].
  - intros x. unfold NT2, NA. split.
    + intros Hx. split_and!; [set_solver|set_solver|set_solver|].
      intros (K' & j' & π' & _ & _ & ->). set_solver.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[[[->| ->]| ->]| ->]| ->];
        [set_solver|set_solver|set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold UT, UB0. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [left|by right|left];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_tTl : TValid DD [] tTl.
Proof. apply adequacy_Let. exists tTleaf, tA2. split_and!; [done|apply valid_tTleaf|apply valid_tA2|eprem|eprem]. Qed.

Ltac unfold_T := unfold ΣT, CT, NA, UT in *.
Ltac fresh_set_T := apply Fresh_locset_iff; intros ?x ?Hx; unfold_T; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.

Lemma fresh_tT5 : FreshCtx (NAtom Lc2) (MkTyCtx ∅ ΣT CT) ΩT.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩT].
  split_and!; [apply Fresh_tenv_iff; intros ? ? Hx; done|fresh_set_T| | |fresh_set_T|fresh_set_T].
  - apply Fresh_cenv_iff. intros ? ? Hx. unfold CT in Hx. map_cases Hx. split; by_decide.
  - apply AFresh_atom. intros R f π L' HA Hf. unfold AT in HA.
    apply lookup_singleton_Some in HA as [_ [= <-]]. unfold fT, fam_point in Hf.
    destruct (decide (π = [κB1])); [by injection Hf as <-|]. by apply fam_const_Some in Hf as [-> _].
Qed.

Lemma valid_tT5 : TValid DD [] tT5.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + unfold NA. set_solver.
    + exists Tree. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!; [tyat|apply InCtors_Tree_Node|simpl; lia|].
      split_and!; [lia|done|]. exists [Lo; Lc1]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists Lc1, Lo, P. split_and!; [done|done|apply tof_Node_1|reflexivity].
    + eapply CR_step; [reflexivity|done|]. apply CR_base. by apply notin_fieldlinks_none.
    + intros κ π' Lx Hp Hin. exfalso. apply PathsAt_ρB in Hp as [|[= -> ->]]; [done|].
      unfold NA in Hin. set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; simplify_eq.
    + apply fresh_tT5.
    + set_solver.
    + done.
  - exists tTl. split_and!; [done|apply valid_tTl|]. simpl. split_and!; try done.
    + apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_fT].
    + intros x. unfold NA, NT2. split.
      * intros Hx. split.
        -- set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
             first [by left; set_solver
                   |by right; exists [κB1]; split; [exists Box; split; [reflexivity|apply desc_B1; by left]|]
                   |by right; exists [κB1; κN1]; split; [exists Box; split; [reflexivity|apply desc_B1; by right]|]].
        -- intros (κ & π' & Hp & Hne & _). apply PathsAt_ρB in Hp as [|[= -> ->]]; done.
      * intros [[Hx|(q & (τR & HR & Hq) & ->)] _]; [set_solver|]. simpl in HR. injection HR as <-.
        apply desc_B1 in Hq as [->| ->]; set_solver.
Qed.

Lemma cc_tT5 : ClauseComplete tT5.
Proof. unfold tT5, tTl, tTleaf, tA2, tBz2, tBleaf2, tBw2, tBnode2, tBf12, tBf22, tBbox2, leaf. cc_tac. Qed.

(** *** The root input's store well-formedness: the payload at [ρB.(Node,1)[0]]
    and the [Box]'s second field at [R_o.(MkBox,2)[0]]; nothing at [ρB] yet. *)

Definition StT : Store := [(MkAddr pBN 0, MkP); (MkAddr pB2 0, MkP)].
Definition MT : MEnv := {[lo0 := cBox 0 0 0 0; lc1 := cTree 0 1]}.

Lemma StT_wo : WriteOnce StT.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma MT_res_lo0 : MRes DD Θh MT lo0 (cBox 0 0 0 0).
Proof. apply (MRes_at _ _ _ _ _ Box Box); [reflexivity|reflexivity|constructor]. Qed.
Lemma MT_res_lout : MRes DD Θh MT lout (cTree 0 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply PathOf_Box_B1|reflexivity]. Qed.
Lemma MT_res_loutN : MRes DD Θh MT loutN (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.
Lemma MT_res_lpB : MRes DD Θh MT lpB (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.
Lemma MT_res_lc1 : MRes DD Θh MT lc1 (cTree 0 1).
Proof. apply (MRes_at _ _ _ _ _ Box Tree); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.

Lemma MT_unique : MAtomsUnique MT.
Proof. atoms_unique MT. Qed.

Lemma MT_wf : MWF DD Θh MT.
Proof.
  split; [|exact MT_unique]. intros l c Hl. unfold MT in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|first [constructor|apply type_at_exact_spec; reflexivity]|
    first [apply cBox_IsCursor|apply cTree_IsCursor]].
Qed.

Lemma wlogT : WLog (AllocPos DD Θh MT) StT.
Proof. apply (MS.wlog_root _ MT Lo Ro Box (cBox 0 0 0 0)); [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|exact StT_wo]. Qed.

Lemma vwfT_loutN : VWF DD StT pBN (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (tmkp pBN 0). split; [apply mkp_valid; tag1|reflexivity]. Qed.
Lemma vwfT_lpB : VWF DD StT pB2 (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (tmkp pB2 0). split; [apply mkp_valid; tag1|reflexivity]. Qed.

Lemma AOfSort_AT : AOfSort DD Θh AT.
Proof.
  intros R' f Hf. unfold AT in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists Box. split; [reflexivity|]. intros π. unfold fT, fam_point, fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|apply paths_Box; tauto|by destruct H'].
Qed.

Lemma obsT_cases R π E :
  Observe DD Θh AT R π (OLoc E) →
  (R = Ro ∧ π = [] ∧ E = lo0) ∨ (R = Ro ∧ π = [κB1] ∧ E = lc1) ∨ (R = Ro ∧ π = [κB1; κN1] ∧ E = loutN) ∨
  (R = Ro ∧ π = [κB2] ∧ E = lpB).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - unfold AT in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold AT in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θh in HΘ. rewrite lookup_insert_ne, lookup_insert_ne, lookup_singleton in HΘ by done. injection HΘ as <-.
    injection HE as ->. apply paths_Box in Hp as [->|[->|[->| ->]]]; [left|right; left|right; right; left|right; right; right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma obsT_lo0 : Observe DD Θh AT Ro [] (OLoc lo0).
Proof. apply observe_spec. reflexivity. Qed.

Lemma NT_res l c : l ∈ NA → MRes DD Θh MT l c →
  (l = lo0 ∧ c = cBox 0 0 0 0) ∨ (l = lout ∧ c = cTree 0 0) ∨ (l = lc1 ∧ c = cTree 0 1).
Proof.
  intros Hn Hc. unfold NA in Hn. set_unfold in Hn. destruct Hn as [[->| ->]| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ MT_unique Hc MT_res_lo0).
  - right; left. split; [done|]. exact (MRes_functional _ _ _ _ MT_unique Hc MT_res_lout).
  - right; right. split; [done|]. exact (MRes_functional _ _ _ _ MT_unique Hc MT_res_lc1).
Qed.

Lemma lc1_NA : lc1 ∈ NA.
Proof. unfold NA. set_solver. Qed.

Definition msT : list MS.mem :=
  [MS.Mem loutN (cP 0) P (cP 1) (tmkp pBN 0); MS.Mem lpB (cP 0) P (cP 1) (tmkp pB2 0)].

Lemma msT_locs : MS.locs msT = UT.
Proof. unfold MS.locs, UT. simpl. set_solver. Qed.

Lemma msT_ok : Forall (MS.MemOK Θh StT MT) msT.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]].
  - split_and!; [exact MT_res_loutN|tyat|apply mkp_valid; tag1|reflexivity].
  - split_and!; [exact MT_res_lpB|tyat|apply mkp_valid; tag1|reflexivity].
Qed.

Lemma boundT_cases lx c :
  lx ∈ NA ∪ UT → MemBoundary DD Θh StT MT NA UT lx c →
  (lx = lo0 ∧ c = cBox 0 0 0 0) ∨ (lx = lout ∧ c = cTree 0 0) ∨ (lx = lc1 ∧ c = cTree 0 1) ∨
  (lx = loutN ∧ c = cP 1) ∨ (lx = lpB ∧ c = cP 1).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - destruct (NT_res _ _ Hn Hc) as [H|[H|H]]; tauto.
  - rewrite <-msT_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) msT_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf MT_unique He He').
    unfold msT in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma FrontT_cases E cf :
  (E = lo0 ∨ E = lc1 ∨ E = loutN ∨ E = lpB) → Front DD Θh StT MT NA E cf →
  (E = lo0 ∧ cf = cBox 0 0 0 0) ∨ (E = lc1 ∧ cf = cTree 0 1) ∨ (E = loutN ∧ cf = cP 1) ∨ (E = lpB ∧ cf = cP 1).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->|[->|[->| ->]]].
    + exfalso. exact (Hn lo0_NA).
    + exfalso. exact (Hn lc1_NA).
    + right; right; left. split; [done|]. rewrite (MRes_functional _ _ _ _ MT_unique Hc0 MT_res_loutN) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf StT_wo Hv vwfT_loutN).
    + right; right; right. split; [done|]. rewrite (MRes_functional _ _ _ _ MT_unique Hc0 MT_res_lpB) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf StT_wo Hv vwfT_lpB).
  - destruct HE as [->|[->|[->| ->]]].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ MT_unique Hc0 MT_res_lo0).
    + right; left. split; [done|]. exact (MRes_functional _ _ _ _ MT_unique Hc0 MT_res_lc1).
    + exfalso. rewrite (MRes_functional _ _ _ _ MT_unique Hc0 MT_res_loutN) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (loutN_notNA HN)|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwfT_loutN].
    + exfalso. rewrite (MRes_functional _ _ _ _ MT_unique Hc0 MT_res_lpB) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (lpB_notNA HN)|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwfT_lpB].
Qed.

Lemma completeT : Complete DD Θh StT MT ΣT.
Proof.
  intros l Hl. unfold ΣT in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cP 0). split; [exact MT_res_loutN|]. exists P, (cP 1). split; [tyat|exact vwfT_loutN].
  - exists (cP 0). split; [exact MT_res_lpB|]. exists P, (cP 1). split; [tyat|exact vwfT_lpB].
Qed.

Lemma crealT : CReal DD Θh StT CT MT.
Proof.
  intros l le Hl. unfold CT in Hl. map_cases Hl.
  apply Realizes_Field_iff. split; [done|]. exists (cTree 0 1), (cTree 0 0), (cP 0), (cP 1).
  split_and!; [apply MT_res_lc1|apply MT_res_lout|reflexivity|exact vwfT_loutN|reflexivity].
Qed.

Lemma allocwfT : AllocWF DD Θh StT MT AT NA.
Proof.
  split.
  - intros R HR. unfold AT in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (obsT_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]].
    + exists (cBox 0 0 0 0), Box. split_and!; [exact MT_res_lo0|tyat| |].
      * intros Hn. exfalso. exact (Hn lo0_NA).
      * intros _. unfold EntryPending. by_decide.
    + exists (cTree 0 1), Tree. split_and!; [exact MT_res_lc1|tyat| |].
      * intros Hn. exfalso. exact (Hn lc1_NA).
      * intros _. unfold EntryPending. by_decide.
    + exists (cP 0), P. split_and!; [exact MT_res_loutN|tyat| |].
      * intros _. left. exists (cP 1). exact vwfT_loutN.
      * intros Hn. exfalso. exact (loutN_notNA Hn).
    + exists (cP 0), P. split_and!; [exact MT_res_lpB|tyat| |].
      * intros _. left. exists (cP 1). exact vwfT_lpB.
      * intros Hn. exfalso. exact (lpB_notNA Hn).
Qed.

Lemma nurseryT : Nursery DD Θh StT MT NA.
Proof.
  intros l Hl. unfold NA in Hl. set_unfold in Hl. destruct Hl as [[->| ->]| ->].
  - exists (cBox 0 0 0 0). split; [apply MT_res_lo0|rewrite written_at_spec; by_decide].
  - exists (cTree 0 0). split; [apply MT_res_lout|rewrite written_at_spec; by_decide].
  - exists (cTree 0 1). split; [apply MT_res_lc1|rewrite written_at_spec; by_decide].
Qed.

Lemma keysT l c : MT !! l = Some c → pos_region (loc_pos l) = Ro.
Proof. intros Hl. unfold MT in Hl. map_cases Hl; reflexivity. Qed.

Lemma walk_cover_orderT :
  ClaimsWalk DD Θh StT MT UT ∧ ClaimsCover DD Θh StT MT UT ∧ NodeOrder DD Θh StT MT UT.
Proof.
  rewrite <-msT_locs.
  destruct (MS.clauses_of_checks Θh StT MT msT MT_wf msT_ok eq_refl _
    (λ ρ, MS.alloc_region Θh MT Ro Box ρ keysT eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma disjointT : ClaimsDisjoint DD Θh StT MT UT.
Proof. rewrite <-msT_locs. exact (MS.disjoint_of_checks Θh StT MT msT MT_wf msT_ok eq_refl). Qed.

Lemma fpT : FieldPred CT lout lc1.
Proof. split; [done|]. do 3 eexists. reflexivity. Qed.

Lemma joinedT : FieldJoined CT ρB lout lc1 ∧ FieldJoined CT ρB lc1 lout.
Proof.
  assert (Hc : FieldPosChain CT ρB [lout; lc1]).
  { split; [split_and!; [done|repeat constructor|]|];
      intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done; injection Ha as <-; injection Hb as <-;
      [apply FieldPred_Pred|]; exact fpT. }
  split; exists [lout; lc1], lout, lc1; split_and!; try done; [by left|by right].
Qed.

Lemma chainsT : Chains DD Θh CT AT MT NA.
Proof.
  split_and!.
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (NT_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
      destruct (NT_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hp; try discriminate Hp;
      simpl; (split; [intros _|intros _; reflexivity]);
      first [by apply FieldJoined_refl|exact (proj1 joinedT)|exact (proj2 joinedT)].
  - intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold CT in H1, H2. map_cases H1; map_cases H2. done.
  - intros R π E HO HE (l1 & le & Hl1 & Hs).
    destruct (obsT_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      [| |exact (loutN_notNA HE)|exact (lpB_notNA HE)];
      unfold CT in Hl1; map_cases Hl1; simpl in Hs; injection Hs as Hs; discriminate Hs.
Qed.

Lemma entrymaxT : EntryMax DD Θh AT MT NA.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (obsT_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
    destruct (NT_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hpx; try discriminate Hpx.
  - rewrite (MRes_functional _ _ _ _ MT_unique HcE MT_res_lo0). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ MT_unique HcE MT_res_lc1). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ MT_unique HcE MT_res_lc1). simpl. lia.
Qed.

Lemma cutT : CursorCut DD Θh StT MT NA UT.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (boundT_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

Lemma straddlerT : Straddler DD Θh CT AT NA.
Proof.
  intros R π E x HO Hx Hpos (π' & τ & Hne & _ & _ & Hin).
  unfold NA in Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; simpl in Hpos; injection Hpos as <- <-.
  - destruct HO as (τR & _ & _ & [(HA & _)|(f & L & HA & Hf & HE)]); [discriminate HA|].
    unfold AT in HA. rewrite lookup_singleton in HA. injection HA as <-.
    assert (Hf0 : fT [] = Some Lo) by reflexivity. rewrite Hf0 in Hf. injection Hf as <-.
    injection HE as ->. apply CR_base. by apply notin_fieldlinks_none.
  - exfalso. unfold Below, pos_extend, NA in Hin; simpl in Hin; set_unfold in Hin.
    repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
  - exfalso. unfold Below, pos_extend, NA in Hin; simpl in Hin; set_unfold in Hin.
    repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
Qed.

Lemma memberfrontT : MemberFront DD Θh StT AT MT NA UT.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lo0 ∨ E = lc1 ∨ E = loutN ∨ E = lpB).
  { destruct (obsT_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]]; tauto. }
  assert (Hlx' : lx = lo0 ∨ lx = lout ∨ lx = lc1 ∨ lx = loutN ∨ lx = lpB).
  { unfold NA, UT in Hlx. set_unfold in Hlx. tauto. }
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θh StT MT NA UT lx cb).
    { destruct Hlx' as [->|[->|[->|[->| ->]]]].
      - exists (cBox 0 0 0 0). left. split; [exact lo0_NA|exact MT_res_lo0].
      - exists (cTree 0 0). left. split; [unfold NA; set_solver|exact MT_res_lout].
      - exists (cTree 0 1). left. split; [exact lc1_NA|exact MT_res_lc1].
      - exists (cP 1). right. split; [unfold UT; set_solver|]. exists (cP 0), P.
        split_and!; [exact MT_res_loutN|tyat|exact vwfT_loutN].
      - exists (cP 1). right. split; [unfold UT; set_solver|]. exists (cP 0), P.
        split_and!; [exact MT_res_lpB|tyat|exact vwfT_lpB]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->|[->|[->| ->]]].
    + exists (cBox 0 0 0 0). split; [done|]. apply Front_pending; [exact lo0_NA|exact MT_res_lo0].
    + exists (cTree 0 1). split; [done|]. apply Front_pending; [exact lc1_NA|exact MT_res_lc1].
    + exists (cP 1). split; [done|].
      apply (Front_traversal _ _ _ _ (cP 0) P); [exact loutN_notNA|exact MT_res_loutN|tyat|exact vwfT_loutN].
    + exists (cP 1). split; [done|].
      apply (Front_traversal _ _ _ _ (cP 0) P); [exact lpB_notNA|exact MT_res_lpB|tyat|exact vwfT_lpB].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (obsT_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      destruct (FrontT_cases _ _ HE Hf) as [(Hx & ->)|[(Hx & ->)|[(Hx & ->)|(Hx & ->)]]]; try discriminate Hx;
      destruct (boundT_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma nurserycrossT : NurseryCross DD Θh MT NA.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (NT_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
    destruct (NT_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hp; try discriminate Hp;
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (nc_ok_sound _ _ _ _ _ _ _ _ _ _ Hπ1 Hπ2 H1 H2 H3 H4 Hlt); reflexivity).
Qed.

Lemma storewfT : StoreWF DD Θh ΣT CT AT NA UT MT StT.
Proof.
  destruct walk_cover_orderT as (Hw & Hc & Hn).
  split_and!; [exact completeT|exact crealT|exact allocwfT|exact nurseryT|exact Hw|exact Hc|exact disjointT
    |exact chainsT|exact entrymaxT|exact Hn|exact cutT|exact straddlerT|exact memberfrontT|exact nurserycrossT].
Qed.

Lemma sb_eT : SinglyBoundAgainst eT [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma HJT : label_at tT5 [] =
  Some (MkTLabel (RTags [P; Tree; Tree] Lo) (JExp (MkEJ Θh (MkTyCtx ∅ ΣT CT) ΩT (ELetLoc lc2 (LAdvTags lc1 Node) eTl) tBx ΩBe))).
Proof. reflexivity. Qed.

Example ex_tags_box_claim_below :
  TValid DD [] tT5 ∧ StoreWF DD Θh ΣT CT AT NA UT MT StT ∧
  (∃ K2 jj τs2, [κN1] = [MkKey K2 jj] ∧ InCtors DD Tree K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Tree) ∧
  (∃ τκ cx ce cf, TypeAt DD Tree [κN1] τκ ∧ TyAt DD Θh pBN τκ ∧ MRes DD Θh MT loutN cx ∧ VWF DD StT pBN cx τκ ce ∧
     Front DD Θh StT MT NA lc1 cf ∧
     (∃ iκ, root_at cf [κN1] = Some iκ ∧ cur_idx cx < iκ) ∧
     (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf ([κN1] ++ πe) = Some b ∧ a ≤ b) ∧
     τκ = P ∧ cx = cP 0 ∧ ce = cP 1 ∧ cf = cTree 0 1 ∧ MRes DD Θh MT lc1 cf ∧
     root_at cf [κN1] = Some 1 ∧ root_at ce [] = Some 1) ∧
  (∀ cx cf iκ, MRes DD Θh MT loutN cx → Front DD Θh StT MT NA lc1 cf → root_at cf [κN1] = Some iκ → cur_idx cx < iκ) ∧
  (∀ ce cf, EndOf DD Θh StT MT loutN ce → Front DD Θh StT MT NA lc1 cf → ∀ τκ πe, TypeAt DD Tree [κN1] τκ →
     PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf ([κN1] ++ πe) = Some b ∧ a ≤ b).
Proof.
  pose proof (lem_advance_claim_below_tags (DD := DD) (FD := []) tT5 Θh (MkTyCtx ∅ ΣT CT) ΩT eT tBx ΩBe valid_tT5 cc_tT5
    eq_refl StT MT (MkAtom 120) (MkRegion 120) DD_wf wlogT AOfSort_AT MT_wf storewfT sb_eT out_root_ΩBe ρB lo0 obsT_lo0
    [] [P; Tree; Tree] Lo Θh (MkTyCtx ∅ ΣT CT) ΩT lc2 lc1 Node eTl tBx ΩBe HJT eq_refl ltac:(reflexivity) eq_refl
    eq_refl Tree [κN1] Lo tyat_ρB PathOf_Tree_N1 ltac:(done) ltac:(simpl; unfold UT; set_solver))
    as (H1 & (τκ & cx & ce & cf & Hτ & HT & Hcx & Hce & Hcf & Hi & Hb) & H3 & H4).
  simpl in HT, Hcx, Hce.
  assert (τκ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
  assert (cx = cP 0) as -> by exact (MRes_functional _ _ _ _ MT_unique Hcx MT_res_loutN).
  assert (ce = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf StT_wo Hce vwfT_loutN).
  assert (cf = cTree 0 1) as ->
    by exact (Front_functional _ _ _ _ _ _ DD_wf MT_unique Hcf (Front_pending _ _ _ _ _ lc1_NA MT_res_lc1)).
  split_and!; [exact valid_tT5|exact storewfT|exact H1| |exact H3|exact H4].
  exists P, (cP 0), (cP 1), (cTree 0 1). split_and!; try done. exact MT_res_lc1.
Qed.

(** lem:family-frontier at [ρB] for T-LetLoc-Advance-Tags: [M(Lc1^ρ) = ⟨0⟩(⟨1⟩)]
    stands past [MaxIdx(ρB, StT) = -1]; at the written descendant
    [ρB.(Node,1)] ([MaxIdx = 0]) its index is [1]. *)
Example ex_tags_box_family_frontier :
  max_idx StT ρB = (-1)%Z ∧ max_idx StT pBN = 0%Z ∧
  (Z.of_nat (cur_idx (cTree 0 1)) > max_idx StT ρB)%Z ∧
  (∀ πc, PathOf DD Tree πc → πc ≠ [] →
     ∃ k, root_at (cTree 0 1) πc = Some k ∧ (Z.of_nat k > max_idx StT (pos_extend ρB πc))%Z) ∧
  root_at (cTree 0 1) [κN1] = Some 1 ∧ (Z.of_nat 1 > max_idx StT pBN)%Z.
Proof.
  assert (Hm0 : max_idx StT ρB = (-1)%Z) by reflexivity.
  assert (Hm1 : max_idx StT pBN = 0%Z) by reflexivity.
  assert (Hf : (Z.of_nat (cur_idx (cTree 0 1)) > max_idx StT ρB)%Z) by (rewrite Hm0; simpl; lia).
  split_and!; [exact Hm0|exact Hm1|exact Hf| |reflexivity|rewrite Hm1; lia].
  exact (lem_family_frontier_tags (DD := DD) (FD := []) tT5 Θh (MkTyCtx ∅ ΣT CT) ΩT eT tBx ΩBe valid_tT5 cc_tT5
    eq_refl StT MT (MkAtom 120) (MkRegion 120) DD_wf wlogT AOfSort_AT MT_wf storewfT sb_eT out_root_ΩBe ρB lo0 obsT_lo0
    [] [P; Tree; Tree] Lo Θh (MkTyCtx ∅ ΣT CT) ΩT lc2 lc1 Node eTl tBx ΩBe HJT eq_refl ltac:(reflexivity) eq_refl
    eq_refl Tree (cTree 0 1) tyat_ρB (Front_pending _ _ _ _ _ lc1_NA MT_res_lc1) Hf).
Qed.

(** ** The node facts at each advance

    [tg_facts]/[af_facts] read the node's premises at the root's components;
    [tg_front]/[af_front] give the argument's frontier, pinned here by
    [Front_functional]: [M(l')] at T-LetLoc-Advance-Tags, the end of [l']'s
    traversal at T-LetLoc-After. *)

Example ex_tags_node_facts :
  (loc_pos (lr L1) = pR ∧ ObsAt DD Θb A2 pR (OLoc (lr L1)) ∧ lr L1 ∈ N2 ∧
   (∃ τρ, TyAt DD Θb pR τρ ∧ InCtors DD τρ Node [P; Tree; Tree] ∧
      length [P; Tree; Tree] > num_factored [P; Tree; Tree] τρ ∧
      FieldChain DD C1 (lr Lb) Node (S (num_factored [P; Tree; Tree] τρ)) (lr L1)) ∧
   ChainRoot C1 (lr L1) (lr Lb) ∧
   (∀ κ π' Lx, PathsAt DD Θb pR (κ :: π') → MkLoc Lx (pos_extend pR (κ :: π')) ∈ N2 → Lx = Lb ∧ kcon κ ≠ Node)) ∧
  (∃ cf, Front DD Θb St1 M1 N2 (lr L1) cf) ∧ (∀ cf, Front DD Θb St1 M1 N2 (lr L1) cf → cf = cTree 0 1).
Proof.
  refine (conj _ (conj _ _)).
  - exact (tg_facts (DD := DD) (FD := []) t3 Θb (MkTyCtx Γ1 Σ1 C1) Ω2 e3 tT Ωf valid_t3 eq_refl pR (lr L1) obs1_L1
      [] [P; Tree; Tree] Lb Θb (MkTyCtx Γ1 Σ1 C1) Ω2 (lr L2) (lr L1) Node e4 tT Ωf HJ3 eq_refl ltac:(reflexivity) eq_refl
      eq_refl).
  - exact (tg_front (DD := DD) (FD := []) t3 Θb (MkTyCtx Γ1 Σ1 C1) Ω2 e3 tT Ωf valid_t3 eq_refl St1 M1 storewf1 pR
      (lr L1) obs1_L1 [] [P; Tree; Tree] Lb Θb (MkTyCtx Γ1 Σ1 C1) Ω2 (lr L2) (lr L1) Node e4 tT Ωf HJ3 eq_refl
      ltac:(reflexivity) eq_refl eq_refl).
  - intros cf Hcf. exact (Front_functional _ _ _ _ _ _ DD_wf M1_unique Hcf (Front_pending _ _ _ _ _ L1_N2 M1_res_L1)).
Qed.

Example ex_tags_box_node_facts :
  (loc_pos lc1 = ρB ∧ ObsAt DD Θh AT ρB (OLoc lc1) ∧ lc1 ∈ NA ∧
   (∃ τρ, TyAt DD Θh ρB τρ ∧ InCtors DD τρ Node [P; Tree; Tree] ∧
      length [P; Tree; Tree] > num_factored [P; Tree; Tree] τρ ∧
      FieldChain DD CT lout Node (S (num_factored [P; Tree; Tree] τρ)) lc1) ∧
   ChainRoot CT lc1 lout ∧
   (∀ κ π' Lx, PathsAt DD Θh ρB (κ :: π') → MkLoc Lx (pos_extend ρB (κ :: π')) ∈ NA → Lx = Lo ∧ kcon κ ≠ Node)) ∧
  (∃ cf, Front DD Θh StT MT NA lc1 cf) ∧ (∀ cf, Front DD Θh StT MT NA lc1 cf → cf = cTree 0 1).
Proof.
  refine (conj _ (conj _ _)).
  - exact (tg_facts (DD := DD) (FD := []) tT5 Θh (MkTyCtx ∅ ΣT CT) ΩT eT tBx ΩBe valid_tT5 eq_refl ρB lo0 obsT_lo0
      [] [P; Tree; Tree] Lo Θh (MkTyCtx ∅ ΣT CT) ΩT lc2 lc1 Node eTl tBx ΩBe HJT eq_refl ltac:(reflexivity) eq_refl
      eq_refl).
  - exact (tg_front (DD := DD) (FD := []) tT5 Θh (MkTyCtx ∅ ΣT CT) ΩT eT tBx ΩBe valid_tT5 eq_refl StT MT storewfT ρB
      lo0 obsT_lo0 [] [P; Tree; Tree] Lo Θh (MkTyCtx ∅ ΣT CT) ΩT lc2 lc1 Node eTl tBx ΩBe HJT eq_refl
      ltac:(reflexivity) eq_refl eq_refl).
  - intros cf Hcf. exact (Front_functional _ _ _ _ _ _ DD_wf MT_unique Hcf (Front_pending _ _ _ _ _ lc1_NA MT_res_lc1)).
Qed.

Example ex_after_node_facts :
  (loc_pos (lr L2) = pR ∧ ObsAt DD Θb (Ac L2) pR (OLoc (lr L2)) ∧ lr L2 ∈ U4 ∧ lr L2 ∉ N4) ∧
  (∃ cf, Front DD Θb St2 M2 N4 (lr L2) cf) ∧ (∀ cf, Front DD Θb St2 M2 N4 (lr L2) cf → cf = cTree 4 2).
Proof.
  refine (conj _ (conj _ _)).
  - exact (af_facts (DD := DD) (FD := []) t5 Θb (MkTyCtx Γ4 Σ4 C2) Ω4 e5 tT Ωf valid_t5 eq_refl pR (lr L2) obs2_L2
      [] Θb (MkTyCtx Γ4 Σ4 C2) Ω4 (lr L3) (MkLTy Tree (lr L2)) e6 tT Ωf HJ5 ltac:(reflexivity) eq_refl eq_refl eq_refl).
  - exact (af_front (DD := DD) (FD := []) t5 Θb (MkTyCtx Γ4 Σ4 C2) Ω4 e5 tT Ωf valid_t5 eq_refl St2 M2 storewf2 pR
      (lr L2) obs2_L2 [] Θb (MkTyCtx Γ4 Σ4 C2) Ω4 (lr L3) (MkLTy Tree (lr L2)) e6 tT Ωf HJ5 ltac:(reflexivity) eq_refl
      eq_refl eq_refl).
  - intros cf Hcf. exact (Front_functional _ _ _ _ _ _ DD_wf M2_unique Hcf Front2_L2).
Qed.

Example ex_after_box_node_facts :
  (loc_pos lc2 = ρB ∧ ObsAt DD Θh AA ρB (OLoc lc2) ∧ lc2 ∈ UB0 ∧ lc2 ∉ NA) ∧
  (∃ cf, Front DD Θh St4 M3 NA lc2 cf) ∧ (∀ cf, Front DD Θh St4 M3 NA lc2 cf → cf = cTree 2 1).
Proof.
  refine (conj _ (conj _ _)).
  - exact (af_facts (DD := DD) (FD := []) tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA eA tBx ΩBe valid_tA eq_refl ρB lo0 obs3_lo0
      [] Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) eBz tBx ΩBe HJA ltac:(reflexivity) eq_refl eq_refl eq_refl).
  - exact (af_front (DD := DD) (FD := []) tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA eA tBx ΩBe valid_tA eq_refl St4 M3 storewf3 ρB
      lo0 obs3_lo0 [] Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) eBz tBx ΩBe HJA ltac:(reflexivity) eq_refl
      eq_refl eq_refl).
  - intros cf Hcf. exact (Front_functional _ _ _ _ _ _ DD_wf M3_unique Hcf Front3_lc2).
Qed.

Example ex_after_unwritten_node_facts :
  (loc_pos (lr Lb) = pR ∧ ObsAt DD Θb (Ac Lb) pR (OLoc (lr Lb)) ∧ lr Lb ∈ U9 ∧ lr Lb ∉ (∅ : LocSet)) ∧
  (∃ cf, Front DD Θb St9 M9 ∅ (lr Lb) cf) ∧ (∀ cf, Front DD Θb St9 M9 ∅ (lr Lb) cf → cf = cTree 1 0).
Proof.
  refine (conj _ (conj _ _)).
  - exact (af_facts (DD := DD) (FD := []) t9 Θb (MkTyCtx ∅ Σ9 ∅) Ωf e9 tT Ω9' valid_t9 eq_refl pR (lr Lb) obs9_Lb
      [] Θb (MkTyCtx ∅ Σ9 ∅) Ωf (lr L2) (MkLTy Tree (lr Lb)) e9l tT Ω9' HJ9 ltac:(reflexivity) eq_refl eq_refl eq_refl).
  - exact (af_front (DD := DD) (FD := []) t9 Θb (MkTyCtx ∅ Σ9 ∅) Ωf e9 tT Ω9' valid_t9 eq_refl St9 M9 storewf9 pR
      (lr Lb) obs9_Lb [] Θb (MkTyCtx ∅ Σ9 ∅) Ωf (lr L2) (MkLTy Tree (lr Lb)) e9l tT Ω9' HJ9 ltac:(reflexivity) eq_refl
      eq_refl eq_refl).
  - intros cf Hcf. exact (Front_functional _ _ _ _ _ _ DD_wf M9_unique Hcf Front9_Lb).
Qed.
