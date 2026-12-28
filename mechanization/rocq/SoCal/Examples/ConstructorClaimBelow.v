(** * lem:constructor-claim-below: examples

    Every example is a complete source-facing application of
    [lem_constructor_claim_below] (and, in [ex_nested_node_claim_below],
    of [constructor_claim_below_all]) to an actual valid, clause-complete
    derivation, an actual store and location map at its root input, and a
    T-DataConstructor node [J] whose [C], [A], [N], [U] are the root's,
    with every hypothesis discharged: [⊢data] ([DD_wf]), the write log at
    the allocated positions, [AOfSort], [MWF], all fourteen clauses of
    [StoreWF], [SinglyBoundAgainst] at a bootstrap atom and region outside
    the program, the output's [U] at [ε], and the root [A] observing a
    location at [R.ε]. The returned witnesses are identified by
    resolution functionality and lem:vwf-fun (1).

    - [ex_leaf_claim_below]: [Examples.ClaimDescends]'s [tBz], [J] the
      nullary [Leaf Lc3^ρ] at [[0]], [ρ = R_o.(MkBox,1)] (a nonempty
      destination prefix), store [St4], map [M4] ([ClaimBelowWrapper]'s
      [storewf4]); the consumable [L_o^{ρ.(Node,1)}], consumed by the
      [Node] at [[1;0]], not by [J] (case B3). [cx = ⟨0⟩], [ce = ⟨1⟩],
      [fc = ⟨3⟩(⟨1⟩)], [iκ = 1].
    - [ex_box_claim_below_tree], [ex_box_claim_below_second]: a new
      one-node derivation [tK], [MkBox L_o^{R_o} [L_o^ρ; L_o^{R_o.(MkBox,2)}]]
      at the root input of [Examples.ClaimDescends]'s case [tcB] (field
      links [L1x], [L2x] in [C]) with [Σ = {L_o^ρ, L_o^{R_o.(MkBox,2)}}],
      store [St5], map [M5] (store well-formedness [storewf5] proved here).
      [J] consumes both factored fields (case B1). At [(MkBox,1)]: the
      field type [Tree] has the further path [(Node,1)], [cx = ⟨0⟩(⟨0⟩)],
      [ce = ⟨1⟩(⟨0⟩)], [fc = ⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)], [iκ = 1], bounds [1 ≤ 1]
      at [ε] and [0 ≤ 0] at [(Node,1)]. At [(MkBox,2)] ([j = 2], whose
      projection survives the first field's replacement): [cx = ⟨0⟩],
      [ce = ⟨1⟩], [iκ = 1].
    - [ex_nested_node_claim_below]: a new one-node derivation [t8],
      [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]] ([p = 2]) at [Examples.Typing]'s
      [Ω6] with [Σ = U6], where the first self-recursive child [L2^R] is
      itself a written [Node] (payload [R.(Node,1)[1]], leaves [R[2]],
      [R[3]], tag [R[1]], written after its reads) and [L3^R] a [Leaf] at
      [R[4]]; store [St8], map [M8] (store well-formedness [storewf8]
      proved here). Case B1 at [(Node,1)]: [cx = ⟨0⟩], [ce = ⟨1⟩],
      [fc = ⟨5⟩(⟨2⟩)], [iκ = 2] (so [cur_idx cx + 1 < iκ]), and strict room
      in the bound, [1 < 2] at [ε].

    Not covered: a [J] whose [Θ] differs from the root's. Among the
    premises only T-LetRegion's body extends [Θ], and its [A] is
    [a_insert A R], defined only when [A(R)] is undefined; [J] in the body
    then has [R] in its [A]'s domain while (no second binder of [R] removing
    it, by binder uniqueness) the root's [A] does not, so the theorem's
    [AEnvEq] between them fails. This is an argument, not a mechanized
    result. The consumer [K] and an enclosing T-LetLoc-Advance-Field, also
    read through [ccb_theta], are likewise read here at the root's [Θ]
    only: none of them stands under a T-LetRegion in these examples. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.Dynamic Results.ChainWalk
  Results.ConstructorClaimBelow
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk.
From SoCal Require Examples.MaxStamp.

Module MS := Examples.MaxStamp.

Notation tleaf := Examples.Traversal.leaf.
Notation tmkp := Examples.Traversal.mkp.
Notation tnode := Examples.Traversal.node.

Lemma sb_eBz : SinglyBoundAgainst eBz [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma obs_lo0 : Observe DD Θh AB0 Ro [] (OLoc lo0).
Proof. apply observe_spec. reflexivity. Qed.

Lemma leaf4_vwf : VWF DD S4'' ρB (CMk 2 CF4) Tree (cTree 3 1).
Proof. apply VWF_iff_tree. exists (tleaf ρB 2 1). split; [exact leaf4_valid|reflexivity]. Qed.

Example ex_leaf_claim_below :
  (∃ K2 jj τs2, [κN1] = [MkKey K2 jj] ∧ InCtors DD Tree K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Tree) ∧
  ∃ τκ cx ce fc, TypeAt DD Tree [κN1] τκ ∧ TyAt DD Θh (pos_extend ρB [κN1]) τκ ∧
    MRes DD Θh M4 loutN cx ∧ VWF DD St4 (pos_extend ρB [κN1]) cx τκ ce ∧
    VWF DD S4'' ρB (CMk 2 CF4) Tree fc ∧
    (∃ iκ, root_at fc [κN1] = Some iκ ∧ cur_idx cx < iκ) ∧
    (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at fc ([κN1] ++ πe) = Some b ∧ a ≤ b) ∧
    τκ = P ∧ cx = cP 0 ∧ ce = cP 1 ∧ fc = cTree 3 1.
Proof.
  destruct (lem_constructor_claim_below (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl
    St4 M4 (MkAtom 120) (MkRegion 120) DD_wf wlog4 AOfSort_AB0 M4_wf storewf4 sb_eBz out_root_ΩBe
    [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl
    lo0 obs_lo0 2 CF4 [κN1] Lo M4_res_lc3 PathOf_Tree_N1 ltac:(done) ltac:(simpl; unfold UB0; set_solver))
    as (H1 & τκ & cx & ce & fc & Hτ & HT & Hcx & Hce & Hfc & Hi & Hb).
  assert (τκ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
  assert (cx = cP 0) as -> by exact (MRes_functional _ _ _ _ M4_unique Hcx M4_res_loutN).
  assert (ce = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo Hce vwf_loutN).
  assert (fc = cTree 3 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ leaf4_valid) Hfc leaf4_vwf).
  split; [exact H1|]. exists P, (cP 0), (cP 1), (cTree 3 1). split_and!; done.
Qed.

(** ** 2. [MkBox] at its own root *)

Notation pR0 := (MkPos Ro []).
Notation pRB2 := (MkPos Ro [κB2]).

Definition ΣK : LocSet := {[lout; lpB]}.
Definition GK : TyCtx := MkTyCtx ∅ ΣK CBk.
Definition jK (v : Val) (t : LTy) : EJ := MkEJ Θh GK ΩBf2 (EVal v) t ΩBf2.
Definition tK : rtree TLabel :=
  RNode (MkTLabel (RData [Tree; P] [L1x; L2x] []) (JExp (MkEJ Θh GK ΩBf2 eMk tBx ΩBe)))
    [leaf RConcLoc (jK (VLoc lout) (MkLTy Tree lout)); leaf RConcLoc (jK (VLoc lpB) (MkLTy P lpB))].

Lemma valid_tK : TValid DD [] tK.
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
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold ΣK; set_solver|tyat|reflexivity].
      * intros _. exists Tree. split; [done|]. eprem.
      * intros ?; lia.
    + split_and!.
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold ΣK; set_solver|tyat|reflexivity].
      * intros _. exists P. split; [done|]. eprem.
      * intros ?; lia.
Qed.

Lemma cc_tK : ClauseComplete tK.
Proof.
  apply ClauseComplete_node. split; [intros n Hn; discriminate|].
  repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|constructor]).
Qed.

Lemma sb_eMk : SinglyBoundAgainst eMk [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma HJK : label_at tK [] =
  Some (MkTLabel (RData [Tree; P] [L1x; L2x] []) (JExp (MkEJ Θh GK ΩBf2 eMk tBx ΩBe))).
Proof. reflexivity. Qed.

(** *** The root input's store well-formedness at [St5], [M5] *)

Ltac tag5 := split; [by_decide|first [by exists 0|by exists 1]].

Lemma M5_res_lout : MRes DD Θh M5 lout (cTree 0 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply PathOf_Box_B1|reflexivity]. Qed.

Lemma M5_res_loutN : MRes DD Θh M5 loutN (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.

Lemma vwf5_lout : VWF DD St5 ρB (cTree 0 0) Tree (cTree 1 0).
Proof. apply VWF_iff_tree. exists (tleaf ρB 0 0). split; [apply leaf_valid; tag5|reflexivity]. Qed.

Lemma vwf5_lpB : VWF DD St5 pRB2 (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (tmkp pRB2 0). split; [apply mkp_valid; tag5|reflexivity]. Qed.

Lemma box5_vwf : VWF DD S5'' pR0 (CMk 0 CF5) Box (cBox 1 1 0 1).
Proof. apply VWF_iff_tree. exists box5. split; [exact box5_valid|reflexivity]. Qed.

Definition ms5 : list MS.mem :=
  [MS.Mem lout (cTree 0 0) Tree (cTree 1 0) (tleaf ρB 0 0); MS.Mem lpB (cP 0) P (cP 1) (tmkp pRB2 0)].

Lemma ms5_locs : MS.locs ms5 = UBm.
Proof. unfold MS.locs, UBm. simpl. set_solver. Qed.

Lemma ms5_ok : Forall (MS.MemOK Θh St5 M5) ms5.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]].
  - split_and!; [exact M5_res_lout|tyat|apply leaf_valid; tag5|reflexivity].
  - split_and!; [exact M5_res_lpB|tyat|apply mkp_valid; tag5|reflexivity].
Qed.

Lemma N5_res l c : l ∈ NBf2 → MRes DD Θh M5 l c →
  (l = lo0 ∧ c = cBox 0 0 0 0) ∨ (l = l1x ∧ c = cBox 0 1 0 0) ∨ (l = l2x ∧ c = cBox 0 1 0 1).
Proof.
  intros Hn Hc. unfold NBf2, NBf1, NBm in Hn. set_unfold in Hn. destruct Hn as [[->| ->]| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ M5_unique Hc M5_res_lo0).
  - right; left. split; [done|]. exact (MRes_functional _ _ _ _ M5_unique Hc M5_res_l1x).
  - right; right. split; [done|]. exact (MRes_functional _ _ _ _ M5_unique Hc M5_res_l2x).
Qed.

Lemma bound5_cases lx c :
  lx ∈ NBf2 ∪ UBm → MemBoundary DD Θh St5 M5 NBf2 UBm lx c →
  (lx = lo0 ∧ c = cBox 0 0 0 0) ∨ (lx = l1x ∧ c = cBox 0 1 0 0) ∨ (lx = l2x ∧ c = cBox 0 1 0 1) ∨
  (lx = lout ∧ c = cTree 1 0) ∨ (lx = lpB ∧ c = cP 1).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - destruct (N5_res _ _ Hn Hc) as [H|[H|H]]; tauto.
  - rewrite <-ms5_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) ms5_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf M5_unique He He').
    unfold ms5 in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma obs5_cases R π E :
  Observe DD Θh ABp2 R π (OLoc E) →
  (R = Ro ∧ π = [] ∧ E = l2x) ∨ (R = Ro ∧ π = [κB1] ∧ E = lout) ∨ (R = Ro ∧ π = [κB1; κN1] ∧ E = loutN) ∨
  (R = Ro ∧ π = [κB2] ∧ E = lpB).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - unfold ABp2 in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold ABp2 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θh in HΘ. rewrite lookup_insert_ne, lookup_insert_ne, lookup_singleton in HΘ by done. injection HΘ as <-.
    injection HE as ->. apply paths_Box in Hp as [->|[->|[->| ->]]]; [left|right; left|right; right; left|right; right; right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma loutN_untraversed : ¬ ∃ τ c1, TyAt DD Θh (loc_pos loutN) τ ∧ VWF DD St5 (loc_pos loutN) (cP 0) τ c1.
Proof. intros (τ & c1 & _ & Hv). apply VWF_root_written in Hv. revert Hv. rewrite written_at_spec. by_decide. Qed.

Lemma Front5_cases E cf :
  (E = l2x ∨ E = lout ∨ E = loutN ∨ E = lpB) → Front DD Θh St5 M5 NBf2 E cf →
  (E = l2x ∧ cf = cBox 0 1 0 1) ∨ (E = lout ∧ cf = cTree 1 0) ∨ (E = loutN ∧ cf = cP 0) ∨ (E = lpB ∧ cf = cP 1).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->|[->|[->| ->]]].
    + exfalso. apply Hn. unfold NBf2. set_solver.
    + right; left. split; [done|].
      rewrite (MRes_functional _ _ _ _ M5_unique Hc0 M5_res_lout) in Hv.
      assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St5_wo Hv vwf5_lout).
    + exfalso. rewrite (MRes_functional _ _ _ _ M5_unique Hc0 M5_res_loutN) in Hv.
      apply loutN_untraversed. by exists τ, cf.
    + right; right; right. split; [done|].
      rewrite (MRes_functional _ _ _ _ M5_unique Hc0 M5_res_lpB) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St5_wo Hv vwf5_lpB).
  - destruct HE as [->|[->|[->| ->]]].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ M5_unique Hc0 M5_res_l2x).
    + exfalso. rewrite (MRes_functional _ _ _ _ M5_unique Hc0 M5_res_lout) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [revert HN; unfold NBf2, NBf1, NBm; set_solver|].
      apply Hno. exists Tree, (cTree 1 0). split; [tyat|exact vwf5_lout].
    + right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ M5_unique Hc0 M5_res_loutN).
    + exfalso. rewrite (MRes_functional _ _ _ _ M5_unique Hc0 M5_res_lpB) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [revert HN; unfold NBf2, NBf1, NBm; set_solver|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwf5_lpB].
Qed.

Lemma complete5 : Complete DD Θh St5 M5 ΣK.
Proof.
  intros l Hl. unfold ΣK in Hl. set_unfold in Hl. destruct Hl as [-> | ->].
  - exists (cTree 0 0). split; [exact M5_res_lout|]. exists Tree, (cTree 1 0). split; [tyat|exact vwf5_lout].
  - exists (cP 0). split; [exact M5_res_lpB|]. exists P, (cP 1). split; [tyat|exact vwf5_lpB].
Qed.

Lemma allocwf5 : AllocWF DD Θh St5 M5 ABp2 NBf2.
Proof.
  split.
  - intros R HR. unfold ABp2 in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (obs5_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]].
    + exists (cBox 0 1 0 1), Box. split_and!; [exact M5_res_l2x|tyat| |].
      * intros Hn. exfalso. apply Hn. unfold NBf2. set_solver.
      * intros _. unfold EntryPending. by_decide.
    + exists (cTree 0 0), Tree. split_and!; [exact M5_res_lout|tyat| |].
      * intros _. left. exists (cTree 1 0). exact vwf5_lout.
      * intros Hn. exfalso. revert Hn. unfold NBf2, NBf1, NBm. set_solver.
    + exists (cP 0), P. split_and!; [exact M5_res_loutN|tyat| |].
      * intros _. right. rewrite written_at_spec. by_decide.
      * intros Hn. exfalso. revert Hn. unfold NBf2, NBf1, NBm. set_solver.
    + exists (cP 0), P. split_and!; [exact M5_res_lpB|tyat| |].
      * intros _. left. exists (cP 1). exact vwf5_lpB.
      * intros Hn. exfalso. revert Hn. unfold NBf2, NBf1, NBm. set_solver.
Qed.

Lemma keys5 l c : M5 !! l = Some c → pos_region (loc_pos l) = Ro.
Proof. intros Hl. unfold M5 in Hl. map_cases Hl; reflexivity. Qed.

Lemma walk_cover_order5 :
  ClaimsWalk DD Θh St5 M5 UBm ∧ ClaimsCover DD Θh St5 M5 UBm ∧ NodeOrder DD Θh St5 M5 UBm.
Proof.
  rewrite <-ms5_locs.
  destruct (MS.clauses_of_checks Θh St5 M5 ms5 M5_wf ms5_ok eq_refl _
    (λ ρ, MS.alloc_region Θh M5 Ro Box ρ keys5 eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma disjoint5 : ClaimsDisjoint DD Θh St5 M5 UBm.
Proof. rewrite <-ms5_locs. exact (MS.disjoint_of_checks Θh St5 M5 ms5 M5_wf ms5_ok eq_refl). Qed.

(** swf:chains: the [MkBox] field chain [L_o, L1x, L2x] at [R_o.ε]. *)
Lemma fp01 : FieldPred CBk lo0 l1x.
Proof. split; [done|]. do 3 eexists. reflexivity. Qed.
Lemma fp12 : FieldPred CBk l1x l2x.
Proof. split; [done|]. do 3 eexists. reflexivity. Qed.

Lemma fpc5 ls0 : ls0 = [lo0; l1x] ∨ ls0 = [l1x; l2x] ∨ ls0 = [lo0; l1x; l2x] → FieldPosChain CBk pR0 ls0.
Proof.
  assert (Hf : ∀ ls, (∀ i a b, ls !! i = Some a → ls !! S i = Some b → FieldPred CBk a b) →
    ls ≠ [] → Forall (λ l, loc_pos l = pR0) ls → FieldPosChain CBk pR0 ls).
  { intros ls H Hne Hp. split; [split_and!; [done|done|]|done]. intros i a b Ha Hb. apply FieldPred_Pred. eauto. }
  intros [->|[->| ->]]; (apply Hf; [|done|repeat constructor]); intros [|[|[|i]]] a b Ha Hb; simpl in Ha, Hb;
    try done; injection Ha as <-; injection Hb as <-; first [exact fp01|exact fp12].
Qed.

Lemma joined_of ls0 a b : ls0 = [lo0; l1x] ∨ ls0 = [l1x; l2x] ∨ ls0 = [lo0; l1x; l2x] → head ls0 = Some a →
  last ls0 = Some b → FieldJoined CBk pR0 a b ∧ FieldJoined CBk pR0 b a.
Proof.
  intros Hls Ha Hb. split; exists ls0, a, b; split_and!; try done; [exact (fpc5 _ Hls)|by left|exact (fpc5 _ Hls)|by right].
Qed.

Lemma joined5 x y : x ∈ NBf2 → y ∈ NBf2 → FieldJoined CBk pR0 x y.
Proof.
  intros Hx Hy. unfold NBf2, NBf1, NBm in Hx, Hy. set_unfold in Hx. set_unfold in Hy.
  destruct Hx as [[->| ->]| ->]; destruct Hy as [[->| ->]| ->];
    first [ by apply FieldJoined_refl
          | exact (proj1 (joined_of [lo0; l1x] _ _ ltac:(tauto) eq_refl eq_refl))
          | exact (proj2 (joined_of [lo0; l1x] _ _ ltac:(tauto) eq_refl eq_refl))
          | exact (proj1 (joined_of [l1x; l2x] _ _ ltac:(tauto) eq_refl eq_refl))
          | exact (proj2 (joined_of [l1x; l2x] _ _ ltac:(tauto) eq_refl eq_refl))
          | exact (proj1 (joined_of [lo0; l1x; l2x] _ _ ltac:(tauto) eq_refl eq_refl))
          | exact (proj2 (joined_of [lo0; l1x; l2x] _ _ ltac:(tauto) eq_refl eq_refl)) ].
Qed.

Lemma uses5 : ChainsUses CBk NBf2.
Proof.
  intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold CBk in H1, H2. map_cases H1; map_cases H2; simpl in S1, S2;
    congruence.
Qed.

Lemma chains5 : Chains DD Θh CBk ABp2 M5 NBf2.
Proof.
  split_and!; [|exact uses5|].
  - intros x y cx cy Hx Hy Hp Hcx Hcy. split; [intros _|intros _].
    + assert (loc_pos x = pR0) as Hx' by (destruct (N5_res _ _ Hx Hcx) as [(-> & _)|[(-> & _)|(-> & _)]]; done).
      rewrite Hx'. exact (joined5 _ _ Hx Hy).
    + destruct (N5_res _ _ Hx Hcx) as [(_ & ->)|[(_ & ->)|(_ & ->)]];
        destruct (N5_res _ _ Hy Hcy) as [(_ & ->)|[(_ & ->)|(_ & ->)]]; reflexivity.
  - intros R π E HO HE (l1 & le & Hl1 & Hs).
    destruct (obs5_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      unfold CBk in Hl1; map_cases Hl1; simpl in Hs; injection Hs as Hs; discriminate Hs.
Qed.

Lemma entrymax5 : EntryMax DD Θh ABp2 M5 NBf2.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (obs5_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
    destruct (N5_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]]; simpl in Hpx; try discriminate Hpx;
    rewrite (MRes_functional _ _ _ _ M5_unique HcE M5_res_l2x); simpl; lia.
Qed.

Lemma cut5 : CursorCut DD Θh St5 M5 NBf2 UBm.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (bound5_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

Lemma memberfront5 : MemberFront DD Θh St5 ABp2 M5 NBf2 UBm.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = l2x ∨ E = lout ∨ E = loutN ∨ E = lpB).
  { destruct (obs5_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]]; tauto. }
  assert (Hlx' : lx = lo0 ∨ lx = l1x ∨ lx = l2x ∨ lx = lout ∨ lx = lpB).
  { unfold NBf2, NBf1, NBm, UBm in Hlx. set_unfold in Hlx. tauto. }
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θh St5 M5 NBf2 UBm lx cb).
    { destruct Hlx' as [->|[->|[->|[->| ->]]]].
      - exists (cBox 0 0 0 0). left. split; [unfold NBf2, NBf1, NBm; set_solver|exact M5_res_lo0].
      - exists (cBox 0 1 0 0). left. split; [unfold NBf2, NBf1, NBm; set_solver|exact M5_res_l1x].
      - exists (cBox 0 1 0 1). left. split; [unfold NBf2, NBf1, NBm; set_solver|exact M5_res_l2x].
      - exists (cTree 1 0). right. split; [unfold UBm; set_solver|]. exists (cTree 0 0), Tree.
        split_and!; [exact M5_res_lout|tyat|exact vwf5_lout].
      - exists (cP 1). right. split; [unfold UBm; set_solver|]. exists (cP 0), P.
        split_and!; [exact M5_res_lpB|tyat|exact vwf5_lpB]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->|[->|[->| ->]]].
    + exists (cBox 0 1 0 1). split; [done|]. apply Front_pending; [unfold NBf2; set_solver|exact M5_res_l2x].
    + exists (cTree 1 0). split; [done|]. apply (Front_traversal _ _ _ _ (cTree 0 0) Tree);
        [unfold NBf2, NBf1, NBm; set_solver|exact M5_res_lout|tyat|exact vwf5_lout].
    + exists (cP 0). split; [done|]. apply Front_failed; [exact St5_wo|exact M5_res_loutN|exact loutN_untraversed].
    + exists (cP 1). split; [done|]. apply (Front_traversal _ _ _ _ (cP 0) P);
        [unfold NBf2, NBf1, NBm; set_solver|exact M5_res_lpB|tyat|exact vwf5_lpB].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (obs5_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      destruct (Front5_cases _ _ HE Hf) as [(Hx & ->)|[(Hx & ->)|[(Hx & ->)|(Hx & ->)]]]; try discriminate Hx;
      destruct (bound5_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma nurserycross5 : NurseryCross DD Θh M5 NBf2.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (N5_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
    destruct (N5_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
    assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat]);
    (refine (nc_ok_sound _ _ _ _ _ _ _ _ _ _ Hπ1 Hπ2 H1 H2 H3 H4 Hlt); reflexivity).
Qed.

Lemma storewf5 : StoreWF DD Θh ΣK CBk ABp2 NBf2 UBm M5 St5.
Proof.
  destruct walk_cover_order5 as (Hw & Hc & Hn).
  split_and!; [exact complete5|exact creal_St5|exact allocwf5|exact nursery_St5|exact Hw|exact Hc|exact disjoint5
    |exact chains5|exact entrymax5|exact Hn|exact cut5|exact (straddler_NBf2 _)|exact memberfront5|exact nurserycross5].
Qed.

Lemma obs_l2x : Observe DD Θh ABp2 Ro [] (OLoc l2x).
Proof. apply observe_spec. reflexivity. Qed.

Lemma ccbK π'' Lu : PathOf DD Box π'' → π'' ≠ [] → MkLoc Lu (pos_extend pR0 π'') ∈ UBm →
  (∃ K2 jj τs2, π'' = [MkKey K2 jj] ∧ InCtors DD Box K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Box) ∧
  ∃ τκ cx ce fc, TypeAt DD Box π'' τκ ∧ TyAt DD Θh (pos_extend pR0 π'') τκ ∧
    MRes DD Θh M5 (MkLoc Lu (pos_extend pR0 π'')) cx ∧ VWF DD St5 (pos_extend pR0 π'') cx τκ ce ∧
    VWF DD S5'' pR0 (CMk 0 CF5) Box fc ∧
    (∃ iκ, root_at fc π'' = Some iκ ∧ cur_idx cx < iκ) ∧
    (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at fc (π'' ++ πe) = Some b ∧ a ≤ b).
Proof.
  intros Hπ Hne HU.
  exact (lem_constructor_claim_below (DD := DD) (FD := []) tK Θh GK ΩBf2 eMk tBx ΩBe valid_tK cc_tK eq_refl
    St5 M5 (MkAtom 120) (MkRegion 120) DD_wf wlog5 AOfSort_ABp2 M5_wf storewf5 sb_eMk out_root_ΩBe
    [] [Tree; P] [L1x; L2x] [] Θh GK ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB] tBx ΩBe HJK eq_refl ltac:(reflexivity)
    eq_refl eq_refl l2x obs_l2x 0 CF5 π'' Lu M5_res_lo0 Hπ Hne HU).
Qed.

Example ex_box_claim_below_tree :
  StoreWF DD Θh ΣK CBk ABp2 NBf2 UBm M5 St5 ∧
  (∃ K2 jj τs2, [κB1] = [MkKey K2 jj] ∧ InCtors DD Box K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Box) ∧
  ∃ τκ cx ce fc, TypeAt DD Box [κB1] τκ ∧ TyAt DD Θh ρB τκ ∧ MRes DD Θh M5 lout cx ∧ VWF DD St5 ρB cx τκ ce ∧
    VWF DD S5'' pR0 (CMk 0 CF5) Box fc ∧
    (∃ iκ, root_at fc [κB1] = Some iκ ∧ cur_idx cx < iκ) ∧
    (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at fc ([κB1] ++ πe) = Some b ∧ a ≤ b) ∧
    τκ = Tree ∧ cx = cTree 0 0 ∧ ce = cTree 1 0 ∧ fc = cBox 1 1 0 1 ∧ root_at fc [κB1] = Some 1 ∧
    PathOf DD Tree [κN1] ∧ root_at ce [κN1] = Some 0 ∧ root_at fc [κB1; κN1] = Some 0.
Proof.
  destruct (ccbK [κB1] Lo PathOf_Box_B1 ltac:(done) ltac:(simpl; unfold UBm; set_solver))
    as (H1 & τκ & cx & ce & fc & Hτ & HT & Hcx & Hce & Hfc & Hi & Hb).
  simpl in HT, Hcx, Hce.
  assert (τκ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
  assert (cx = cTree 0 0) as -> by exact (MRes_functional _ _ _ _ M5_unique Hcx M5_res_lout).
  assert (ce = cTree 1 0) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St5_wo Hce vwf5_lout).
  assert (fc = cBox 1 1 0 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ box5_valid) Hfc box5_vwf).
  split; [exact storewf5|]. split; [exact H1|].
  exists Tree, (cTree 0 0), (cTree 1 0), (cBox 1 1 0 1). split_and!; try done. apply PathOf_Tree_N1.
Qed.

Example ex_box_claim_below_second :
  (∃ K2 jj τs2, [κB2] = [MkKey K2 jj] ∧ InCtors DD Box K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Box) ∧
  ∃ τκ cx ce fc, TypeAt DD Box [κB2] τκ ∧ TyAt DD Θh pRB2 τκ ∧ MRes DD Θh M5 lpB cx ∧ VWF DD St5 pRB2 cx τκ ce ∧
    VWF DD S5'' pR0 (CMk 0 CF5) Box fc ∧
    (∃ iκ, root_at fc [κB2] = Some iκ ∧ cur_idx cx < iκ) ∧
    (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at fc ([κB2] ++ πe) = Some b ∧ a ≤ b) ∧
    τκ = P ∧ cx = cP 0 ∧ ce = cP 1 ∧ fc = cBox 1 1 0 1 ∧ root_at fc [κB2] = Some 1 ∧
    (* the [MkBox,2] projection of the chain cursors, carried past the first field's replacement *)
    proj (cBox 0 1 0 0) [κB2] = proj (cBox 0 0 0 0) [κB2] ∧ cBox 0 1 0 0 ≠ cBox 0 0 0 0.
Proof.
  destruct (ccbK [κB2] Lo ltac:(apply paths_Box; tauto) ltac:(done) ltac:(simpl; unfold UBm; set_solver))
    as (H1 & τκ & cx & ce & fc & Hτ & HT & Hcx & Hce & Hfc & Hi & Hb).
  simpl in HT, Hcx, Hce.
  assert (τκ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
  assert (cx = cP 0) as -> by exact (MRes_functional _ _ _ _ M5_unique Hcx M5_res_lpB).
  assert (ce = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St5_wo Hce vwf5_lpB).
  assert (fc = cBox 1 1 0 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ box5_valid) Hfc box5_vwf).
  split; [exact H1|].
  exists P, (cP 0), (cP 1), (cBox 1 1 0 1). split_and!; try done.
Qed.

(** ** 3. [Node] whose first self-recursive child is itself a [Node] *)

Notation L3N := (MkLoc L3 pRN).

Definition G8 : TyCtx := MkTyCtx ∅ U6 Ch3.
Definition e8 : Expr := EData Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)].
Definition j8 (v : Val) (t : LTy) : EJ := MkEJ Θh G8 Ω6 (EVal v) t Ω6.
Definition t8 : rtree TLabel :=
  RNode (MkTLabel (RData [P; Tree; Tree] [L1] [L2; L3]) (JExp (MkEJ Θh G8 Ω6 e8 tT Ωf)))
    [leaf RConcLoc (j8 (VLoc lf) (MkLTy P lf)); leaf RConcLoc (j8 (VLoc (lr L2)) (MkLTy Tree (lr L2)));
     leaf RConcLoc (j8 (VLoc (lr L3)) (MkLTy Tree (lr L3)))].

Lemma valid_t8 : TValid DD [] t8.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. simpl. split_and!.
    + done.
    + apply InCtors_Tree_Node.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists L1, Lb, P. split_and!; reflexivity.
    + intros _. exists L2, L1. split_and!; reflexivity.
    + intros k H1 H2. simpl in H2. assert (k = 1) as -> by lia. exists L3, L2. split_and!; reflexivity.
    + unfold N4. set_solver.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. unfold N4. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [apply N4_roots|done].
    + intros _. exists L3. split; [reflexivity|obs].
    + intros H. simpl in H. lia.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. unfold U6. set_solver.
    + intros tt a Ha. destruct tt as [|[|tt]]; simpl in Ha; simplify_eq; unfold U6; set_solver.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. by apply fam_const_Some in Hf as [_ ?].
    + intros x. split; [set_solver|]. intros (Hx & Hne & Hn & _). unfold N4 in Hx.
      apply elem_of_union in Hx as [->%elem_of_singleton| ->%elem_of_singleton]; [done|].
      exfalso. by apply (Hn L1); [left|].
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & Hn)| ->]; [|set_solver]. exfalso. unfold U6 in Hx.
        apply elem_of_union in Hx as [Hx| ->%elem_of_singleton]; [apply elem_of_union in Hx as [->%elem_of_singleton| ->%elem_of_singleton]|].
        -- by apply (Hj 1).
        -- by apply (Hn L2); [left|].
        -- by apply (Hn L3); [right; left|].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [P; Tree; Tree] (lty_ty tT) = 1) by reflexivity. rewrite Hm.
    destruct i as [|[|[|i]]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [|intros _; exists P; split; [done|eprem]|intros ?; lia].
      apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold U6; set_solver|tyat|reflexivity].
    + split_and!; [|intros ?; lia|intros _; exists L2; split; [done|eprem]].
      apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold U6; set_solver|tyat|reflexivity].
    + split_and!; [|intros ?; lia|intros _; exists L3; split; [done|eprem]].
      apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold U6; set_solver|tyat|reflexivity].
Qed.

Lemma cc_t8 : ClauseComplete t8.
Proof.
  apply ClauseComplete_node. split; [intros n Hn; discriminate|].
  repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|constructor]).
Qed.

Lemma sb_e8 : SinglyBoundAgainst e8 [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma HJ8 : label_at t8 [] =
  Some (MkTLabel (RData [P; Tree; Tree] [L1] [L2; L3]) (JExp (MkEJ Θh G8 Ω6 e8 tT Ωf))).
Proof. reflexivity. Qed.

(** *** The store: the payload [R.(Node,1)[0]], then the child [Node] (its
    payload [R.(Node,1)[1]], its leaves [R[2]], [R[3]], its tag [R[1]]),
    then the second child [Leaf] at [R[4]]; [R[0]] is unwritten. *)

Definition St8 : Store :=
  [(MkAddr pRN 0, MkP); (MkAddr pRN 1, MkP); (MkAddr pR 2, Leaf); (MkAddr pR 3, Leaf); (MkAddr pR 1, Node);
   (MkAddr pR 4, Leaf)].
Definition M8 : MEnv := {[lr Lb := cTree 0 0; lr L1 := cTree 0 1; lr L2 := cTree 1 1; lr L3 := cTree 4 2]}.

Ltac tag8 := split; [by_decide|first [by exists 0|by exists 1|by exists 2|by exists 3|by exists 4|by exists 5|by exists 6]].

Lemma St8_wo : WriteOnce St8.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma M8_res_Lb : MRes DD Θh M8 (lr Lb) (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M8_res_L1 : MRes DD Θh M8 (lr L1) (cTree 0 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M8_res_L2 : MRes DD Θh M8 (lr L2) (cTree 1 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M8_res_L3 : MRes DD Θh M8 (lr L3) (cTree 4 2).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M8_res_lf : MRes DD Θh M8 lf (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cTree 0 0) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.
Lemma M8_res_L3N : MRes DD Θh M8 L3N (cP 2).
Proof. apply (MRes_below' _ _ _ _ _ (cTree 4 2) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.

Lemma M8_unique : MAtomsUnique M8.
Proof. atoms_unique M8. Qed.

Lemma M8_keys : MKeysTyped DD Θh M8.
Proof.
  intros l c Hl. unfold M8 in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|constructor|apply cTree_IsCursor].
Qed.

Lemma M8_wf : MWF DD Θh M8.
Proof. split; [exact M8_keys|exact M8_unique]. Qed.

Lemma wlog8 : WLog (AllocPos DD Θh M8) St8.
Proof.
  apply (MS.wlog_root _ M8 Lb Rb Tree (cTree 0 0)); [reflexivity|reflexivity|apply cTree_IsCursor|by_decide|exact St8_wo].
Qed.

Lemma vwf8_lf : VWF DD St8 pRN (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (tmkp pRN 0). split; [apply mkp_valid; tag8|reflexivity]. Qed.

Lemma node11_valid : Valid DD St8 (tnode pR 1 1).
Proof. apply node_valid; tag8. Qed.

Lemma vwf8_L2 : VWF DD St8 pR (cTree 1 1) Tree (cTree 4 2).
Proof. apply VWF_iff_tree. exists (tnode pR 1 1). split; [exact node11_valid|reflexivity]. Qed.

Lemma vwf8_L3 : VWF DD St8 pR (cTree 4 2) Tree (cTree 5 2).
Proof. apply VWF_iff_tree. exists (tleaf pR 4 2). split; [apply leaf_valid; tag8|reflexivity]. Qed.

Lemma creal8 : CReal DD Θh St8 Ch3 M8.
Proof.
  intros l le Hl. unfold Ch3, Ch2, Ch1 in Hl. map_cases Hl.
  - apply Realizes_After_iff. split; [done|]. exists (cTree 4 2), (cTree 1 1).
    split_and!; [exact M8_res_L3|exact M8_res_L2|exact vwf8_L2].
  - apply Realizes_Tags_iff. split; [done|]. exists (cTree 1 1), (cTree 0 1).
    split_and!; [exact M8_res_L2|exact M8_res_L1|reflexivity].
  - apply Realizes_Field_iff. split; [done|]. exists (cTree 0 1), (cTree 0 0), (cP 0), (cP 1).
    split_and!; [exact M8_res_L1|exact M8_res_Lb|reflexivity|exact vwf8_lf|reflexivity].
Qed.

Lemma nursery8 : Nursery DD Θh St8 M8 N4.
Proof.
  intros l Hl. unfold N4 in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cTree 0 0). split; [exact M8_res_Lb|rewrite written_at_spec; by_decide].
  - exists (cTree 0 1). split; [exact M8_res_L1|rewrite written_at_spec; by_decide].
Qed.

Definition ms8 : list MS.mem :=
  [MS.Mem lf (cP 0) P (cP 1) (tmkp pRN 0); MS.Mem (lr L2) (cTree 1 1) Tree (cTree 4 2) (tnode pR 1 1);
   MS.Mem (lr L3) (cTree 4 2) Tree (cTree 5 2) (tleaf pR 4 2)].

Lemma ms8_locs : MS.locs ms8 = U6.
Proof. unfold MS.locs, U6. simpl. set_solver. Qed.

Lemma ms8_ok : Forall (MS.MemOK Θh St8 M8) ms8.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]]].
  - split_and!; [exact M8_res_lf|tyat|apply mkp_valid; tag8|reflexivity].
  - split_and!; [exact M8_res_L2|tyat|exact node11_valid|reflexivity].
  - split_and!; [exact M8_res_L3|tyat|apply leaf_valid; tag8|reflexivity].
Qed.

Lemma keys8 l c : M8 !! l = Some c → pos_region (loc_pos l) = Rb.
Proof. intros Hl. unfold M8 in Hl. map_cases Hl; reflexivity. Qed.

Lemma walk_cover_order8 :
  ClaimsWalk DD Θh St8 M8 U6 ∧ ClaimsCover DD Θh St8 M8 U6 ∧ NodeOrder DD Θh St8 M8 U6.
Proof.
  rewrite <-ms8_locs.
  destruct (MS.clauses_of_checks Θh St8 M8 ms8 M8_wf ms8_ok eq_refl _
    (λ ρ, MS.alloc_region Θh M8 Rb Tree ρ keys8 eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma disjoint8 : ClaimsDisjoint DD Θh St8 M8 U6.
Proof. rewrite <-ms8_locs. exact (MS.disjoint_of_checks Θh St8 M8 ms8 M8_wf ms8_ok eq_refl). Qed.

Lemma N8_res l c : l ∈ N4 → MRes DD Θh M8 l c → (l = lr Lb ∧ c = cTree 0 0) ∨ (l = lr L1 ∧ c = cTree 0 1).
Proof.
  intros Hn Hc. unfold N4 in Hn. set_unfold in Hn. destruct Hn as [->| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ M8_unique Hc M8_res_Lb).
  - right. split; [done|]. exact (MRes_functional _ _ _ _ M8_unique Hc M8_res_L1).
Qed.

Lemma bound8_cases lx c :
  lx ∈ N4 ∪ U6 → MemBoundary DD Θh St8 M8 N4 U6 lx c →
  (lx = lr Lb ∧ c = cTree 0 0) ∨ (lx = lr L1 ∧ c = cTree 0 1) ∨ (lx = lf ∧ c = cP 1) ∨
  (lx = lr L2 ∧ c = cTree 4 2) ∨ (lx = lr L3 ∧ c = cTree 5 2).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - destruct (N8_res _ _ Hn Hc) as [H|H]; tauto.
  - rewrite <-ms8_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) ms8_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf M8_unique He He').
    unfold ms8 in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma obs8_cases R π E :
  Observe DD Θh (Ac L3) R π (OLoc E) → (R = Rb ∧ π = [] ∧ E = lr L3) ∨ (R = Rb ∧ π = [κN1] ∧ E = L3N).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - apply lookup_singleton_Some in HA as [_ [=]].
  - apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θh in HΘ. rewrite lookup_insert in HΘ. injection HΘ as <-.
    injection HE as ->. apply paths_Tree in Hp as [->| ->]; [left|right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma obs8_L3 : Observe DD Θh (Ac L3) Rb [] (OLoc (lr L3)).
Proof. apply observe_spec. reflexivity. Qed.

Lemma L3N_untraversed : ¬ ∃ τ c1, TyAt DD Θh (loc_pos L3N) τ ∧ VWF DD St8 (loc_pos L3N) (cP 2) τ c1.
Proof. intros (τ & c1 & _ & Hv). apply VWF_root_written in Hv. revert Hv. rewrite written_at_spec. by_decide. Qed.

Lemma L3_notN : lr L3 ∉ N4.
Proof. unfold N4. set_solver. Qed.
Lemma L3N_notN : L3N ∉ N4.
Proof. unfold N4. set_solver. Qed.

Lemma Front8_cases E cf :
  (E = lr L3 ∨ E = L3N) → Front DD Θh St8 M8 N4 E cf → (E = lr L3 ∧ cf = cTree 5 2) ∨ (E = L3N ∧ cf = cP 2).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->| ->].
    + left. split; [done|]. rewrite (MRes_functional _ _ _ _ M8_unique Hc0 M8_res_L3) in Hv.
      assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St8_wo Hv vwf8_L3).
    + exfalso. rewrite (MRes_functional _ _ _ _ M8_unique Hc0 M8_res_L3N) in Hv.
      apply L3N_untraversed. by exists τ, cf.
  - destruct HE as [->| ->].
    + exfalso. rewrite (MRes_functional _ _ _ _ M8_unique Hc0 M8_res_L3) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [exact (L3_notN HN)|].
      apply Hno. exists Tree, (cTree 5 2). split; [tyat|exact vwf8_L3].
    + right. split; [done|]. exact (MRes_functional _ _ _ _ M8_unique Hc0 M8_res_L3N).
Qed.

Lemma complete8 : Complete DD Θh St8 M8 U6.
Proof.
  intros l Hl. unfold U6 in Hl. set_unfold in Hl. destruct Hl as [[-> | ->]| ->].
  - exists (cP 0). split; [exact M8_res_lf|]. exists P, (cP 1). split; [tyat|exact vwf8_lf].
  - exists (cTree 1 1). split; [exact M8_res_L2|]. exists Tree, (cTree 4 2). split; [tyat|exact vwf8_L2].
  - exists (cTree 4 2). split; [exact M8_res_L3|]. exists Tree, (cTree 5 2). split; [tyat|exact vwf8_L3].
Qed.

Lemma allocwf8 : AllocWF DD Θh St8 M8 (Ac L3) N4.
Proof.
  split.
  - intros R HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (obs8_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)].
    + exists (cTree 4 2), Tree. split_and!; [exact M8_res_L3|tyat| |].
      * intros _. left. exists (cTree 5 2). exact vwf8_L3.
      * intros Hn. exfalso. exact (L3_notN Hn).
    + exists (cP 2), P. split_and!; [exact M8_res_L3N|tyat| |].
      * intros _. right. rewrite written_at_spec. by_decide.
      * intros Hn. exfalso. exact (L3N_notN Hn).
Qed.

Lemma fp8 : FieldPred Ch3 (lr Lb) (lr L1).
Proof. split; [done|]. do 3 eexists. reflexivity. Qed.

Lemma joined8 : FieldJoined Ch3 pR (lr Lb) (lr L1) ∧ FieldJoined Ch3 pR (lr L1) (lr Lb).
Proof.
  assert (Hc : FieldPosChain Ch3 pR [lr Lb; lr L1]).
  { split; [split_and!; [done|repeat constructor|]|];
      intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done; injection Ha as <-; injection Hb as <-;
      [apply FieldPred_Pred|]; exact fp8. }
  split; exists [lr Lb; lr L1], (lr Lb), (lr L1); split_and!; try done; [by left|by right].
Qed.

Lemma uses8 : ChainsUses Ch3 N4.
Proof.
  intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold Ch3, Ch2, Ch1 in H1, H2. map_cases H1; map_cases H2; simpl in S1, S2;
    congruence.
Qed.

Lemma chains8 : Chains DD Θh Ch3 (Ac L3) M8 N4.
Proof.
  split_and!; [|exact uses8|].
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (N8_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; destruct (N8_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)];
      simpl; (split; [intros _|intros _; reflexivity]);
      first [by apply FieldJoined_refl|exact (proj1 joined8)|exact (proj2 joined8)].
  - intros R π E HO HE. exfalso.
    destruct (obs8_cases _ _ _ HO) as [(_ & _ & ->)|(_ & _ & ->)]; [exact (L3_notN HE)|exact (L3N_notN HE)].
Qed.

Lemma entrymax8 : EntryMax DD Θh (Ac L3) M8 N4.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (obs8_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)];
    destruct (N8_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; simpl in Hpx; try discriminate Hpx;
    rewrite (MRes_functional _ _ _ _ M8_unique HcE M8_res_L3); simpl; lia.
Qed.

Lemma cut8 : CursorCut DD Θh St8 M8 N4 U6.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (bound8_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
    first [ assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

Lemma memberfront8 : MemberFront DD Θh St8 (Ac L3) M8 N4 U6.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lr L3 ∨ E = L3N) by (destruct (obs8_cases _ _ _ HO) as [(_ & _ & ->)|(_ & _ & ->)]; tauto).
  assert (Hlx' : lx = lr Lb ∨ lx = lr L1 ∨ lx = lf ∨ lx = lr L2 ∨ lx = lr L3).
  { unfold N4, U6 in Hlx. set_unfold in Hlx. tauto. }
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θh St8 M8 N4 U6 lx cb).
    { destruct Hlx' as [->|[->|[->|[->| ->]]]].
      - exists (cTree 0 0). left. split; [unfold N4; set_solver|exact M8_res_Lb].
      - exists (cTree 0 1). left. split; [unfold N4; set_solver|exact M8_res_L1].
      - exists (cP 1). right. split; [unfold U6; set_solver|]. exists (cP 0), P.
        split_and!; [exact M8_res_lf|tyat|exact vwf8_lf].
      - exists (cTree 4 2). right. split; [unfold U6; set_solver|]. exists (cTree 1 1), Tree.
        split_and!; [exact M8_res_L2|tyat|exact vwf8_L2].
      - exists (cTree 5 2). right. split; [unfold U6; set_solver|]. exists (cTree 4 2), Tree.
        split_and!; [exact M8_res_L3|tyat|exact vwf8_L3]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->| ->].
    + exists (cTree 5 2). split; [done|].
      apply (Front_traversal _ _ _ _ (cTree 4 2) Tree); [exact L3_notN|exact M8_res_L3|tyat|exact vwf8_L3].
    + exists (cP 2). split; [done|]. apply Front_failed; [exact St8_wo|exact M8_res_L3N|exact L3N_untraversed].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (obs8_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)];
      destruct (Front8_cases _ _ HE Hf) as [(Hx & ->)|(Hx & ->)]; try discriminate Hx;
      destruct (bound8_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma nurserycross8 : NurseryCross DD Θh M8 N4.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (N8_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; destruct (N8_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)];
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]);
    (refine (nc_ok_sound _ _ _ _ _ _ _ _ _ _ Hπ1 Hπ2 H1 H2 H3 H4 Hlt); reflexivity).
Qed.

Lemma storewf8 : StoreWF DD Θh U6 Ch3 (Ac L3) N4 U6 M8 St8.
Proof.
  destruct walk_cover_order8 as (Hw & Hc & Hn).
  split_and!; [exact complete8|exact creal8|exact allocwf8|exact nursery8|exact Hw|exact Hc|exact disjoint8
    |exact chains8|exact entrymax8|exact Hn|exact cut8|exact (straddler_N4 _)|exact memberfront8|exact nurserycross8].
Qed.

(** [J]'s traversal over [S'' = St8 · (R[0], Node)]: the payload [mkp
    R.(Node,1) 0], the child [Node] [node R 1 1], the [Leaf] at [R[4]]. *)
Definition CF8 : gmap Key cursor := {[κN1 := cP 0]}.
Definition S8'' : Store := snoc St8 (MkAddr pR 0) Node.
Definition node8 : vtree :=
  VNode (VInst pR 0 CF8 Tree Node [P; Tree; Tree] 3 1 2 [cTree 0 0; cTree 0 1] [cP 1]
           [cTree 1 1; cTree 4 2; cTree 5 2])
    [tmkp pRN 0; tnode pR 1 1; tleaf pR 4 2].

Lemma node8_valid : Valid DD S8'' node8.
Proof.
  constructor; [solve_instok; tag8|reflexivity|].
  intros t Ht. list_mem Ht; subst; [apply mkp_valid; tag8|apply node_valid; tag8|apply leaf_valid; tag8].
Qed.

Lemma node8_vwf : VWF DD S8'' pR (CMk 0 CF8) Tree (cTree 5 2).
Proof. apply VWF_iff_tree. exists node8. split; [exact node8_valid|reflexivity]. Qed.

Example ex_nested_node_claim_below :
  StoreWF DD Θh U6 Ch3 (Ac L3) N4 U6 M8 St8 ∧
  length [P; Tree; Tree] - num_factored [P; Tree; Tree] Tree = 2 ∧ Valid DD St8 (tnode pR 1 1) ∧
  (∃ K2 jj τs2, [κN1] = [MkKey K2 jj] ∧ InCtors DD Tree K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 Tree) ∧
  (∃ τκ cx ce fc, TypeAt DD Tree [κN1] τκ ∧ TyAt DD Θh pRN τκ ∧ MRes DD Θh M8 lf cx ∧ VWF DD St8 pRN cx τκ ce ∧
    VWF DD S8'' pR (CMk 0 CF8) Tree fc ∧
    (∃ iκ, root_at fc [κN1] = Some iκ ∧ cur_idx cx < iκ) ∧
    (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at fc ([κN1] ++ πe) = Some b ∧ a ≤ b) ∧
    τκ = P ∧ cx = cP 0 ∧ ce = cP 1 ∧ fc = cTree 5 2 ∧
    (* non-adjacent start, strict room at the end *)
    root_at fc [κN1] = Some 2 ∧ cur_idx cx + 1 < 2 ∧ root_at ce [] = Some 1 ∧ 1 < 2) ∧
  (* the corollary, at every witness *)
  (∀ cx fc iκ, MRes DD Θh M8 lf cx → VWF DD S8'' pR (CMk 0 CF8) Tree fc → root_at fc [κN1] = Some iκ →
     cur_idx cx < iκ).
Proof.
  pose proof (lem_constructor_claim_below (DD := DD) (FD := []) t8 Θh G8 Ω6 e8 tT Ωf valid_t8 cc_t8 eq_refl
    St8 M8 (MkAtom 120) (MkRegion 120) DD_wf wlog8 (AOfSort_const Θh Rb Tree L3 eq_refl) M8_wf storewf8 sb_e8
    out_root_Ωf [] [P; Tree; Tree] [L1] [L2; L3] Θh G8 Ω6 Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf
    HJ8 eq_refl ltac:(reflexivity) eq_refl eq_refl (lr L3) obs8_L3 0 CF8 [κN1] Lb M8_res_Lb PathOf_Tree_N1
    ltac:(done) ltac:(simpl; unfold U6; set_solver)) as (H1 & τκ & cx & ce & fc & Hτ & HT & Hcx & Hce & Hfc & Hi & Hb).
  pose proof (constructor_claim_below_all (DD := DD) (FD := []) t8 Θh G8 Ω6 e8 tT Ωf valid_t8 cc_t8 eq_refl
    St8 M8 (MkAtom 120) (MkRegion 120) DD_wf wlog8 (AOfSort_const Θh Rb Tree L3 eq_refl) M8_wf storewf8 sb_e8
    out_root_Ωf [] [P; Tree; Tree] [L1] [L2; L3] Θh G8 Ω6 Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf
    HJ8 eq_refl ltac:(reflexivity) eq_refl eq_refl (lr L3) obs8_L3 0 CF8 [κN1] Lb M8_res_Lb PathOf_Tree_N1
    ltac:(done) ltac:(simpl; unfold U6; set_solver)) as (_ & Hall & _).
  simpl in HT, Hcx, Hce.
  assert (τκ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
  assert (cx = cP 0) as -> by exact (MRes_functional _ _ _ _ M8_unique Hcx M8_res_lf).
  assert (ce = cP 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St8_wo Hce vwf8_lf).
  assert (fc = cTree 5 2) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ node8_valid) Hfc node8_vwf).
  split_and!; [exact storewf8|reflexivity|exact node11_valid|exact H1| |exact Hall].
  exists P, (cP 0), (cP 1), (cTree 5 2). split_and!; try done; simpl; lia.
Qed.
