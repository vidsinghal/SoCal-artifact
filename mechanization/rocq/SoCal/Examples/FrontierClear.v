(** * lem:parent-node-clear, lem:root-clear, lem:constructor-frontier-clear,
    cor:constructor-frontier-clear-post: examples

    Four T-DataConstructor occurrences, each a node of an actual valid,
    clause-complete derivation, with an actual store and location map at
    the derivation's root input on which all fourteen clauses of [StoreWF]
    are proved (in the example files named below, or here), the write log
    at the allocated positions, [MWF] and [⊢data] ([DD_wf]). Labels:
    "source-theorem application" means [lem_parent_node_clear],
    [lem_root_clear], [lem_constructor_frontier_clear],
    [cor_constructor_frontier_clear_post] or [cfc_post_step] applied at the
    node with every hypothesis of the section discharged ([AOfSort],
    [SinglyBoundAgainst] at a bootstrap atom and region outside the
    program, the output's [U] at [ε], the root [A] observing a location at
    the destination's region root, [J]'s [C], [A], [N], [U] the root's) and
    the conclusion read off; "component test" means [cfc_maxidx_unwritten]
    at a concrete store; "predicate-only" means a computed fact of the
    concrete state, no theorem applied.

    Reading. The theorems exhibit the destination's resolution [⟨i⟩CF], the
    result cursor [f] and (lem:parent-node-clear) the consumable's
    traversal tree; these are pinned by resolution functionality and
    lem:vwf-fun (1). The bounds are the theorems'; the values of
    [root_at], [written_at] and [max_idx] stated beside them are computed
    facts of the concrete cursors and stores. Each [cfc_post_step]
    application is read at every D-DataConstructor [BasicStep] of the
    redex at the root's [Θ] and [M] (under [□]), and that step is
    exhibited ([D_Data]).

    1. The nullary [Leaf Lc3^ρB] at [[0]] of [Examples.ClaimDescends]'s
       [tBz] (a non-root derivation address), at the nonempty prefix
       [ρB = R_o.(MkBox,1)]; store [St4], map [M4], [storewf4]
       ([Examples.ClaimBelowWrapper]); [i = 2], [f = ⟨3⟩(⟨1⟩)].
       - [exfc_leaf_frontier] (source-theorem application): at [ε] the
         written [1] is below [3] ([MaxIdx = 1]); at the written strict
         descendant [ρB.(Node,1)] the payload [0] is below [1].
       - [exfc_leaf_no_ancestor] (predicate-only): no member of the input
         [U] stands at a proper prefix of [ρB], so lem:parent-node-clear's
         conclusion is vacuous here.
       - [exfc_leaf_append] (source-theorem applications of the corollary
         and [cfc_post_step]): [S⁺ = St4 · (ρB[2], Leaf)], fresh; the new
         root event raises [MaxIdx(ρB)] from [1] to [2 = i]; [2 < 3];
         [ρB.(Node,1)] unchanged.
    2. [MkBox L_o^{R_o} [L_o^ρB; L_o^{R_o.(MkBox,2)}]], two factored fields
       and no self-recursive child ([p = 0]), [Examples.ConstructorClaimBelow]'s
       one-node [tK]; store [St5], map [M5], [storewf5]; [i = 0],
       [f = ⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)].
       - [exfc_box_frontier] (source-theorem application): all four paths
         of [Box]. [R_o.ε]: nothing written, [MaxIdx = -1 < 1]. The written
         strict descendants [ρB], [R_o.(MkBox,2)]: [0 < 1]. The field type
         [Tree] has the further nonempty path [(Node,1)]: the valid path
         [(MkBox,1).(Node,1)] is unwritten ([written_at = ∅],
         [MaxIdx = -1]), and the theorem's projection there is [0 > -1].
       - [exfc_box_unwritten] (component test [cfc_maxidx_unwritten]): the
         same [-1] case.
       - [exfc_box_append] (source-theorem applications): [S⁺ = St5 ·
         (R_o[0], MkBox)]; the new root event raises [MaxIdx(R_o.ε)] from
         [-1] to [0 = i]; [0 < 1]; the descendants unchanged.
    3. [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]] ([m = 1], [p = 2]), the first
       self-recursive child a written nested [Node];
       [Examples.ConstructorClaimBelow]'s one-node [t8]; store [St8], map
       [M8], [storewf8]; [i = 0], [f = ⟨5⟩(⟨2⟩)].
       - [exfc_node_root] (source-theorem application of lem:root-clear):
         [0 < 5], and the written [1, 2, 3, 4] of [St8(R)] below [5]; the
         chain walk's tree is [node8].
       - [exfc_node_frontier] (source-theorem application): the defined
         projection [f(Node,1) = 2] against the written [0, 1] at the
         strict descendant [R.(Node,1)]: [MaxIdx = 1 < 2], strict.
       - [exfc_node_append] (source-theorem applications): [S⁺ = St8 ·
         (R[0], Node)]; here the new root index [0] does not raise
         [MaxIdx(R) = 4]; [0 < 5].
    4. A new state for lem:parent-node-clear: [Examples.Typing]'s program
       [let p = MkP L^{R.(Node,1)} in letloc L1^R = advanceField(…) in … in
       Node L^R [p; y; z]], rebuilt here at [Θh] ([exfc_t1], validity node
       by node as [Examples.ResultRoot]'s [h1]) after an earlier [Tree] in
       the same region: the consumable [Lpr^R] is in [Σ] and [U] at every
       node and the root's [C] is [{L^R ↦ after(Tree@Lpr^R)}]; the output
       [U = {Lpr^R, L^R}] is at [ε]. [J] is the [MkP] at [[0]] (nullary, at
       the nonempty prefix [R.(Node,1)]). Store [exfc_S]: [Lpr^R]'s
       [Node(MkP, Leaf, Leaf)] (payload [R.(Node,1)[0]], leaves [R[1]],
       [R[2]], tag [R[0]] written last); map [{Lpr^R ↦ ⟨0⟩(⟨0⟩),
       L^R ↦ ⟨3⟩(⟨1⟩)}]; all fourteen clauses proved here
       ([exfc_storewf]); [i = 1], [f = ⟨2⟩].
       - [exfc_parent_node] (source-theorem application of
         lem:parent-node-clear): [Lpr^R ∈ U] at the proper prefix [R.ε],
         [π₂ = (Node,1)]; the theorem's traversal from [⟨0⟩(⟨0⟩)] over [S]
         is [node R 0 0], whose occurrence [[0]] is an actual node, the
         payload [mkp R.(Node,1) 0], with its own root cell
         [R.(Node,1)[0]] (written) at the destination's position; its
         index [0 ≤ 1 = i], strict.
       - [exfc_mkp_frontier] (source-theorem application): [ε] is the only
         path; the written [0] below [2] ([MaxIdx = 0]).
       - [exfc_mkp_append] (source-theorem applications): [S⁺ = S ·
         (R.(Node,1)[1], MkP)]; the new root event raises
         [MaxIdx(R.(Node,1))] from [0] to [1 = i]; [1 < 2]; [R.ε]
         unchanged ([MaxIdx = 2]).

    Gaps.
    - lem:root-clear is applied at [t8] only ([p = 2], destination at the
      region root [R.ε]): every covering member of a written cell of
      [S(R.ε)] stands at [R.ε] itself (step C, swf:member-front); step D (a
      consumable at a proper prefix, through lem:parent-node-clear) needs a
      [p > 0] constructor at a nonempty destination below a written
      consumable, which is not built. [p = 1] and purely self-recursive
      constructors ([m = 0]) are not exercised.
    - lem:parent-node-clear has a non-vacuous instance at section 4 only:
      [π₁ = ε], [π₂] of length one, the occurrence at depth one, [p = 0].
      At sections 2 and 3 the destination is a region root (no proper
      prefix); at section 1 see [exfc_leaf_no_ancestor].
    - The new root event raises [MaxIdx] only at [p = 0] constructors
      (sections 1, 2, 4); at the one [p > 0] constructor (section 3) it
      does not, and it cannot at any [p > 0] constructor: the first
      self-recursive premise's tag cell [ρ[d+1]] is already written in [S]
      (argued, not mechanized).
    - The [-1] case at a nonempty path is reached at a factored field's
      further path only ([R_o.(MkBox,1).(Node,1)]); [R_o.ε] is the other
      unwritten position.
    - Local [Θ]: at every [J] here [Θ_J] is the root's; no [J] stands under
      a T-LetRegion. [Examples.ConstructorClaimBelow]'s header argues that
      the section's [AEnvEq] between [J]'s [A] and the root's excludes such
      a [J]; that is an argument, not a mechanized result.
    - [FD] is empty throughout; every step is under [□]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Dynamic Results.Dynamic
  Results.ChainWalk Results.DCStep Results.ReadAddress Results.ParentNodeClear Results.RootClear
  Results.ConstructorFrontierClear
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow.
From SoCal Require Examples.MaxStamp.

Notation pBN := (MkPos Ro [κB1; κN1]).

(** The theorems' common hypotheses at each of the three constructor
    occurrences reused here, as a prefix of arguments. *)
Ltac exfc_on4 thm H :=
  pose proof (thm tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl St4 M4 (MkAtom 120) (MkRegion 120) DD_wf
    wlog4 AOfSort_AB0 M4_wf storewf4 sb_eBz out_root_ΩBe [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz
    HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl lo0 obs_lo0) as H.
Ltac exfc_on5 thm H :=
  pose proof (thm tK Θh GK ΩBf2 eMk tBx ΩBe valid_tK cc_tK eq_refl St5 M5 (MkAtom 120) (MkRegion 120) DD_wf wlog5
    AOfSort_ABp2 M5_wf storewf5 sb_eMk out_root_ΩBe [] [Tree; P] [L1x; L2x] [] Θh GK ΩBf2 MkBox lo0
    [VLoc lout; VLoc lpB] tBx ΩBe HJK eq_refl ltac:(reflexivity) eq_refl eq_refl l2x obs_l2x) as H.
Ltac exfc_on8 thm H :=
  pose proof (thm t8 Θh G8 Ω6 e8 tT Ωf valid_t8 cc_t8 eq_refl St8 M8 (MkAtom 120) (MkRegion 120) DD_wf wlog8
    (AOfSort_const Θh Rb Tree L3 eq_refl) M8_wf storewf8 sb_e8 out_root_Ωf [] [P; Tree; Tree] [L1] [L2; L3] Θh G8
    Ω6 Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf HJ8 eq_refl ltac:(reflexivity) eq_refl eq_refl
    (lr L3) obs8_L3) as H.

Lemma exfc_PathOf_Tree_nil : PathOf DD Tree [].
Proof. apply paths_Tree. by left. Qed.

Lemma exfc_PathOf_Box π : π = [] ∨ π = [κB1] ∨ π = [κB1; κN1] ∨ π = [κB2] → PathOf DD Box π.
Proof. apply paths_Box. Qed.

(** ** 1. The nullary [Leaf Lc3^ρB] at [tBz]'s [[0]], [ρB = R_o.(MkBox,1)] *)

(** lem:constructor-frontier-clear at the [Leaf] (source-theorem
    application). The witnesses: [i = 2], [CF = CF4], [f = ⟨3⟩(⟨1⟩)]. At
    [ε]: [f(ε) = 3], the written index [1] of [St4(ρB)] below it,
    [MaxIdx = 1]; at the strict descendant [(Node,1)]: [f = 1], the written
    payload index [0], [MaxIdx = 0]. *)
Example exfc_leaf_frontier :
  MRes DD Θh M4 lc3 (CMk 2 CF4) ∧ VWF DD S4'' ρB (CMk 2 CF4) Tree (cTree 3 1) ∧
  (∀ π', PathOf DD Tree π' → ∃ k, root_at (cTree 3 1) π' = Some k ∧
     (∀ n, n ∈ written_at St4 (pos_extend ρB π') → n < k) ∧ (Z.of_nat k > max_idx St4 (pos_extend ρB π'))%Z) ∧
  root_at (cTree 3 1) [] = Some 3 ∧ (∀ n, n ∈ written_at St4 ρB → n < 3) ∧
  1 ∈ written_at St4 ρB ∧ max_idx St4 ρB = 1%Z ∧
  root_at (cTree 3 1) [κN1] = Some 1 ∧ (∀ n, n ∈ written_at St4 pBN → n < 1) ∧
  0 ∈ written_at St4 pBN ∧ max_idx St4 pBN = 0%Z.
Proof.
  exfc_on4 (@lem_constructor_frontier_clear DD []) H.
  destruct H as [(i & CF & f & tr & Hcl & _ & Hf & _ & _ & _ & _ & Hall) _].
  pose proof (MRes_functional _ _ _ _ M4_unique Hcl M4_res_lc3) as Hi. injection Hi as -> ->.
  assert (f = cTree 3 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ leaf4_valid) Hf leaf4_vwf).
  destruct (Hall [] exfc_PathOf_Tree_nil) as (k0 & Hk0 & Hb0 & _).
  destruct (Hall [κN1] PathOf_Tree_N1) as (k1 & Hk1 & Hb1 & _).
  injection Hk0 as <-. injection Hk1 as <-. rewrite pos_extend_nil in Hb0.
  split_and!; [exact M4_res_lc3|exact leaf4_vwf|exact Hall|reflexivity|exact Hb0| |reflexivity|reflexivity|exact Hb1| |
    reflexivity].
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
Qed.

(** No member of the [Leaf]'s input [U = {L_o^{ρB.(Node,1)}, Lc2^ρB,
    L_o^{R_o.(MkBox,2)}}] stands at a proper prefix of [ρB]
    (predicate-only): lem:parent-node-clear's conclusion is vacuous here. *)
Example exfc_leaf_no_ancestor :
  ∀ lu π2, lu ∈ UB0 → pos_extend (loc_pos lu) π2 = ρB → π2 = [].
Proof.
  intros lu π2 Hu Hp. apply (f_equal (λ q, length (pos_path q))) in Hp.
  unfold UB0 in Hu. set_unfold in Hu. destruct π2 as [|κ π2]; [done|exfalso].
  destruct Hu as [[->| ->]| ->]; unfold pos_extend in Hp; simpl in Hp; rewrite ?length_app in Hp; simpl in Hp; lia.
Qed.

(** cor:constructor-frontier-clear-post and [cfc_post_step] at the [Leaf]
    (source-theorem applications): the append [S⁺ = St4 · (ρB[2], Leaf)]
    at a fresh address; the new root event raises [MaxIdx(ρB)] from [1]
    to [2 = i]; [i = 2 < 3 = f(ε)]; [f(π') > MaxIdx(ρB.π', S⁺)] at both
    paths; [ρB.(Node,1)] unchanged. The step is the actual D-DataConstructor
    [BasicStep] of [Leaf Lc3^ρB] at [St4], [M4]. *)
Example exfc_leaf_append :
  MkAddr ρB 2 ∉ Store.addrs St4 ∧ TagAt S4'' ρB 2 Leaf ∧
  max_idx St4 ρB = 1%Z ∧ max_idx S4'' ρB = 2%Z ∧ (max_idx S4'' ρB > max_idx St4 ρB)%Z ∧
  (∃ k, root_at (cTree 3 1) [] = Some k ∧ 2 < k) ∧
  (∀ π', PathOf DD Tree π' → ∃ k, root_at (cTree 3 1) π' = Some k ∧ (Z.of_nat k > max_idx S4'' (pos_extend ρB π'))%Z) ∧
  written_at S4'' pBN = written_at St4 pBN ∧ max_idx S4'' pBN = 0%Z ∧
  BasicStep DD [] Θh St4 M4 CHole (EData Leaf lc3 []) Θh S4'' M4 (EVal (VLoc lc3)) ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh St4 M4 CHole (EData Leaf lc3 []) Θ' S' M' r' →
    Θ' = Θh ∧ M' = M4 ∧ r' = EVal (VLoc lc3) ∧ S' = S4'' ∧
    VWF DD S' ρB (CMk 2 CF4) Tree (cTree 3 1) ∧ (∃ k, root_at (cTree 3 1) [] = Some k ∧ 2 < k) ∧
    ∀ π', PathOf DD Tree π' → ∃ k, root_at (cTree 3 1) π' = Some k ∧ (Z.of_nat k > max_idx S' (pos_extend ρB π'))%Z.
Proof.
  exfc_on4 (@cor_constructor_frontier_clear_post DD []) H.
  destruct H as (i & CF & Hcl & _ & Hfr & _ & Htag & Hother & Hall).
  pose proof (MRes_functional _ _ _ _ M4_unique Hcl M4_res_lc3) as Hi. injection Hi as -> ->.
  destruct (Hall Tree (cTree 3 1) ltac:(tyat) leaf4_vwf) as (Hroot & Hb).
  assert (Hst : BasicStep DD [] Θh St4 M4 CHole (EData Leaf lc3 []) Θh S4'' M4 (EVal (VLoc lc3)))
    by exact (D_Data DD [] Θh St4 M4 CHole Leaf lc3 [] 2 CF4 M4_res_lc3).
  assert (E1 : max_idx St4 ρB = 1%Z) by reflexivity. assert (E2 : max_idx S4'' ρB = 2%Z) by reflexivity.
  split_and!; [exact Hfr|exact Htag|exact E1|exact E2|rewrite E1, E2; lia|exact Hroot|exact Hb| | |exact Hst|].
  - exact (proj1 (Hother pBN ltac:(done))).
  - reflexivity.
  - intros Θ' S' M' r' Hs.
    exfc_on4 (@cfc_post_step DD []) H. destruct (H CHole [] Θ' S' M' r' Hs)
      as (i' & CF' & f & Hcl' & _ & -> & -> & -> & -> & _ & _ & _ & Hf & _ & Hroot' & Hb').
    pose proof (MRes_functional _ _ _ _ M4_unique Hcl' M4_res_lc3) as Hi. injection Hi as -> ->.
    assert (f = cTree 3 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ leaf4_valid) Hf leaf4_vwf).
    split_and!; try done.
Qed.

(** ** 2. [MkBox L_o^{R_o} [L_o^ρB; L_o^{R_o.(MkBox,2)}]] at [tK]'s root: no self-recursive child *)

(** lem:constructor-frontier-clear at the [MkBox] (source-theorem
    application). The witnesses: [i = 0], [CF = CF5], [f = ⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)].
    At [ε] nothing is written ([MaxIdx = -1 < 1]); the field type [Tree]
    has the further path [(Node,1)], whose position [R_o.(MkBox,1).(Node,1)]
    is a valid, unwritten path ([written_at = ∅], [MaxIdx = -1 < 0 = f]);
    the written strict descendants [ρB] and [R_o.(MkBox,2)] ([MaxIdx = 0])
    stand below [f = 1]. *)
Example exfc_box_frontier :
  MRes DD Θh M5 lo0 (CMk 0 CF5) ∧ VWF DD S5'' pR0 (CMk 0 CF5) Box (cBox 1 1 0 1) ∧
  (∀ π', PathOf DD Box π' → ∃ k, root_at (cBox 1 1 0 1) π' = Some k ∧
     (∀ n, n ∈ written_at St5 (pos_extend pR0 π') → n < k) ∧ (Z.of_nat k > max_idx St5 (pos_extend pR0 π'))%Z) ∧
  root_at (cBox 1 1 0 1) [] = Some 1 ∧ written_at St5 pR0 = ∅ ∧ max_idx St5 pR0 = (-1)%Z ∧
  root_at (cBox 1 1 0 1) [κB1] = Some 1 ∧ 0 ∈ written_at St5 ρB ∧ max_idx St5 ρB = 0%Z ∧
  (∀ n, n ∈ written_at St5 ρB → n < 1) ∧
  PathOf DD Box [κB1; κN1] ∧ root_at (cBox 1 1 0 1) [κB1; κN1] = Some 0 ∧ written_at St5 pBN = ∅ ∧
  max_idx St5 pBN = (-1)%Z ∧ (Z.of_nat 0 > max_idx St5 pBN)%Z ∧
  root_at (cBox 1 1 0 1) [κB2] = Some 1 ∧ 0 ∈ written_at St5 pRB2 ∧ max_idx St5 pRB2 = 0%Z ∧
  (∀ n, n ∈ written_at St5 pRB2 → n < 1).
Proof.
  exfc_on5 (@lem_constructor_frontier_clear DD []) H.
  destruct H as [(i & CF & f & tr & Hcl & _ & Hf & _ & _ & _ & _ & Hall) _].
  pose proof (MRes_functional _ _ _ _ M5_unique Hcl M5_res_lo0) as Hi. injection Hi as -> ->.
  assert (f = cBox 1 1 0 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ box5_valid) Hf box5_vwf).
  destruct (Hall [κB1] (exfc_PathOf_Box [κB1] ltac:(tauto))) as (k1 & Hk1 & Hb1 & _).
  destruct (Hall [κB1; κN1] (exfc_PathOf_Box [κB1; κN1] ltac:(tauto))) as (k2 & Hk2 & _ & Hm2).
  destruct (Hall [κB2] (exfc_PathOf_Box [κB2] ltac:(tauto))) as (k3 & Hk3 & Hb3 & _).
  injection Hk1 as <-. injection Hk2 as <-. injection Hk3 as <-.
  split_and!; [exact M5_res_lo0|exact box5_vwf|exact Hall|reflexivity|apply max_idx_empty_iff; reflexivity|reflexivity
    |reflexivity| |reflexivity|exact Hb1|exact (exfc_PathOf_Box [κB1; κN1] ltac:(tauto))|reflexivity
    |apply max_idx_empty_iff; reflexivity|reflexivity|exact Hm2|reflexivity| |reflexivity|exact Hb3].
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
Qed.

(** [cfc_maxidx_unwritten] at the unwritten valid path (component test):
    with nothing written at [R_o.(MkBox,1).(Node,1)], [MaxIdx = -1] lies
    below every index, in particular [f]'s [0] there. *)
Example exfc_box_unwritten :
  max_idx St5 pBN = (-1)%Z ∧ (∀ k, (Z.of_nat k > max_idx St5 pBN)%Z) ∧ root_at (cBox 1 1 0 1) [κB1; κN1] = Some 0.
Proof.
  destruct (cfc_maxidx_unwritten St5 pBN) as [H1 H2].
  - intros n. rewrite written_at_spec. by_decide.
  - split_and!; [exact H1|exact H2|reflexivity].
Qed.

(** cor:constructor-frontier-clear-post and [cfc_post_step] at the [MkBox]
    (source-theorem applications): [S⁺ = St5 · (R_o[0], MkBox)]; nothing
    was written at [R_o.ε], so the new root event raises [MaxIdx] from [-1]
    to [0 = i]; [0 < 1 = f(ε)]; [f(π') > MaxIdx(R_o.π', S⁺)] at all four
    paths; the other-positions fact is read at [R_o.(MkBox,1).(Node,1)] only
    (the bound itself is stated at all paths). *)
Example exfc_box_append :
  MkAddr pR0 0 ∉ Store.addrs St5 ∧ TagAt S5'' pR0 0 MkBox ∧
  max_idx St5 pR0 = (-1)%Z ∧ max_idx S5'' pR0 = 0%Z ∧ (max_idx S5'' pR0 > max_idx St5 pR0)%Z ∧
  (∃ k, root_at (cBox 1 1 0 1) [] = Some k ∧ 0 < k) ∧
  (∀ π', PathOf DD Box π' → ∃ k, root_at (cBox 1 1 0 1) π' = Some k ∧
     (Z.of_nat k > max_idx S5'' (pos_extend pR0 π'))%Z) ∧
  written_at S5'' pBN = written_at St5 pBN ∧ max_idx S5'' pBN = (-1)%Z ∧
  BasicStep DD [] Θh St5 M5 CHole (EData MkBox lo0 [VLoc lout; VLoc lpB]) Θh S5'' M5 (EVal (VLoc lo0)) ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh St5 M5 CHole (EData MkBox lo0 [VLoc lout; VLoc lpB]) Θ' S' M' r' →
    Θ' = Θh ∧ M' = M5 ∧ r' = EVal (VLoc lo0) ∧ S' = S5'' ∧
    VWF DD S' pR0 (CMk 0 CF5) Box (cBox 1 1 0 1) ∧ (∃ k, root_at (cBox 1 1 0 1) [] = Some k ∧ 0 < k) ∧
    ∀ π', PathOf DD Box π' → ∃ k, root_at (cBox 1 1 0 1) π' = Some k ∧
      (Z.of_nat k > max_idx S' (pos_extend pR0 π'))%Z.
Proof.
  exfc_on5 (@cor_constructor_frontier_clear_post DD []) H.
  destruct H as (i & CF & Hcl & _ & Hfr & _ & Htag & Hother & Hall).
  pose proof (MRes_functional _ _ _ _ M5_unique Hcl M5_res_lo0) as Hi. injection Hi as -> ->.
  destruct (Hall Box (cBox 1 1 0 1) ltac:(tyat) box5_vwf) as (Hroot & Hb).
  assert (Hst : BasicStep DD [] Θh St5 M5 CHole (EData MkBox lo0 [VLoc lout; VLoc lpB]) Θh S5'' M5 (EVal (VLoc lo0)))
    by exact (D_Data DD [] Θh St5 M5 CHole MkBox lo0 [VLoc lout; VLoc lpB] 0 CF5 M5_res_lo0).
  assert (E1 : max_idx St5 pR0 = (-1)%Z) by reflexivity. assert (E2 : max_idx S5'' pR0 = 0%Z) by reflexivity.
  split_and!; [exact Hfr|exact Htag|exact E1|exact E2|rewrite E1, E2; lia|exact Hroot|exact Hb| | |exact Hst|].
  - exact (proj1 (Hother pBN ltac:(done))).
  - reflexivity.
  - intros Θ' S' M' r' Hs.
    exfc_on5 (@cfc_post_step DD []) H. destruct (H CHole [VLoc lout; VLoc lpB] Θ' S' M' r' Hs)
      as (i' & CF' & f & Hcl' & _ & -> & -> & -> & -> & _ & _ & _ & Hf & _ & Hroot' & Hb').
    pose proof (MRes_functional _ _ _ _ M5_unique Hcl' M5_res_lo0) as Hi. injection Hi as -> ->.
    assert (f = cBox 1 1 0 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ box5_valid) Hf box5_vwf).
    split_and!; try done.
Qed.

(** ** 3. [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]] at [t8]'s root: two self-recursive children *)

Lemma exfc_p8 : 0 < length [P; Tree; Tree] - num_factored [P; Tree; Tree] (lty_ty tT).
Proof. change (length [P; Tree; Tree] - num_factored [P; Tree; Tree] (lty_ty tT)) with 2. lia. Qed.

(** lem:root-clear at the [Node] ([p = 2], source-theorem application):
    [i = 0 < 5 = f(ε)], and every written index [1, 2, 3, 4] of [St8(R)]
    (the nested [Node]'s tag and leaves, [L3^R]'s leaf) below [5]; the
    chain walk's tree is [node8]. *)
Example exfc_node_root :
  MRes DD Θh M8 (lr Lb) (CMk 0 CF8) ∧ VWF DD S8'' pR (CMk 0 CF8) Tree (cTree 5 2) ∧
  0 < cur_idx (cTree 5 2) ∧ (∀ n, n ∈ written_at St8 pR → n < cur_idx (cTree 5 2)) ∧
  cur_idx (cTree 5 2) = 5 ∧ 1 ∈ written_at St8 pR ∧ 4 ∈ written_at St8 pR ∧ max_idx St8 pR = 4%Z ∧
  (∀ tr, Valid DD S8'' tr → vconcl tr = VJ pR (CMk 0 CF8) Tree (cTree 5 2) → tr = node8).
Proof.
  exfc_on8 (@lem_root_clear DD []) H. specialize (H exfc_p8).
  destruct H as [(i & CF & f & tr & Hcl & _ & Hf & _ & Htr & Hctr & _ & Hi & Hb) _].
  pose proof (MRes_functional _ _ _ _ M8_unique Hcl M8_res_Lb) as Heq. injection Heq as -> ->.
  assert (f = cTree 5 2) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ node8_valid) Hf node8_vwf).
  split_and!; [exact M8_res_Lb|exact node8_vwf|exact Hi|exact Hb|reflexivity| | |reflexivity|].
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
  - intros tr' Hv Hc. exact (proj2 (lem_vwf_fun_functional _ _ _ _ _ _ tr' node8 DD_wf (Valid_WO _ _ node8_valid) Hv Hc
      node8_valid eq_refl)).
Qed.

(** lem:constructor-frontier-clear at the [Node] (source-theorem
    application): at [ε], [MaxIdx(R) = 4 < 5]; at the written strict
    descendant [R.(Node,1)] (the outer payload [0] and the nested [Node]'s
    payload [1]), the defined projection [f(Node,1) = 2] and the strict
    inequality [1 < 2]. *)
Example exfc_node_frontier :
  (∀ π', PathOf DD Tree π' → ∃ k, root_at (cTree 5 2) π' = Some k ∧
     (∀ n, n ∈ written_at St8 (pos_extend pR π') → n < k) ∧ (Z.of_nat k > max_idx St8 (pos_extend pR π'))%Z) ∧
  root_at (cTree 5 2) [] = Some 5 ∧ max_idx St8 pR = 4%Z ∧
  root_at (cTree 5 2) [κN1] = Some 2 ∧ 0 ∈ written_at St8 pRN ∧ 1 ∈ written_at St8 pRN ∧
  max_idx St8 pRN = 1%Z ∧ (∀ n, n ∈ written_at St8 pRN → n < 2) ∧ (Z.of_nat 2 > max_idx St8 pRN)%Z ∧ 1 < 2.
Proof.
  exfc_on8 (@lem_constructor_frontier_clear DD []) H.
  destruct H as [(i & CF & f & tr & Hcl & _ & Hf & _ & _ & _ & _ & Hall) _].
  pose proof (MRes_functional _ _ _ _ M8_unique Hcl M8_res_Lb) as Heq. injection Heq as -> ->.
  assert (f = cTree 5 2) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ node8_valid) Hf node8_vwf).
  destruct (Hall [κN1] PathOf_Tree_N1) as (k1 & Hk1 & Hb1 & Hm1). injection Hk1 as <-.
  split_and!; [exact Hall|reflexivity|reflexivity|reflexivity| | |reflexivity|exact Hb1|exact Hm1|lia].
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
Qed.

(** cor:constructor-frontier-clear-post and [cfc_post_step] at the [Node]
    (source-theorem applications): [S⁺ = St8 · (R[0], Node)]; here the new
    root index [0] does not raise [MaxIdx(R) = 4]; [0 < 5]. *)
Example exfc_node_append :
  MkAddr pR 0 ∉ Store.addrs St8 ∧ TagAt S8'' pR 0 Node ∧ max_idx St8 pR = 4%Z ∧ max_idx S8'' pR = 4%Z ∧
  (∃ k, root_at (cTree 5 2) [] = Some k ∧ 0 < k) ∧
  (∀ π', PathOf DD Tree π' → ∃ k, root_at (cTree 5 2) π' = Some k ∧ (Z.of_nat k > max_idx S8'' (pos_extend pR π'))%Z) ∧
  BasicStep DD [] Θh St8 M8 CHole e8 Θh S8'' M8 (EVal (VLoc (lr Lb))) ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh St8 M8 CHole e8 Θ' S' M' r' →
    Θ' = Θh ∧ M' = M8 ∧ r' = EVal (VLoc (lr Lb)) ∧ S' = S8'' ∧ VWF DD S' pR (CMk 0 CF8) Tree (cTree 5 2).
Proof.
  exfc_on8 (@cor_constructor_frontier_clear_post DD []) H.
  destruct H as (i & CF & Hcl & _ & Hfr & _ & Htag & _ & Hall).
  pose proof (MRes_functional _ _ _ _ M8_unique Hcl M8_res_Lb) as Heq. injection Heq as -> ->.
  destruct (Hall Tree (cTree 5 2) ltac:(tyat) node8_vwf) as (Hroot & Hb).
  split_and!; [exact Hfr|exact Htag|reflexivity|reflexivity|exact Hroot|exact Hb| |].
  { exact (D_Data DD [] Θh St8 M8 CHole Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] 0 CF8 M8_res_Lb). }
  intros Θ' S' M' r' Hs.
  exfc_on8 (@cfc_post_step DD []) H. destruct (H CHole [VLoc lf; VLoc (lr L2); VLoc (lr L3)] Θ' S' M' r' Hs)
    as (i' & CF' & f & Hcl' & _ & -> & -> & -> & -> & _ & _ & _ & Hf & _).
  pose proof (MRes_functional _ _ _ _ M8_unique Hcl' M8_res_Lb) as Heq. injection Heq as -> ->.
  assert (f = cTree 5 2) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ node8_valid) Hf node8_vwf).
  split_and!; done.
Qed.

(** ** 4. A consumable ancestor over the destination: [MkP L^{R.(Node,1)}] at [[0]]

    [Examples.Typing]'s program [let p = MkP L^{R.(Node,1)} in letloc L1^R
    = advanceField(L^R, Node, 1, …) in … in Node L^R [p; y; z]], typed at
    [Θh] after a [Tree] already built in [R]: the consumable [Lpr^R]
    (in [Σ] and [U] at every node), and [C = {L^R ↦ after(Tree@Lpr^R)}] at
    the root. The derivation is rebuilt here with those contexts. *)

Notation Lpr := (MkAtom 130).
Notation lpr := (MkLoc Lpr pR).

Definition exfc_C0 : CEnv := {[lr Lb := LAfter (MkLTy Tree lpr)]}.
Definition exfc_C1 : CEnv := <[lr L1 := LAdvField (lr Lb) Node 1 (MkLTy P lf)]> exfc_C0.
Definition exfc_C2 : CEnv := <[lr L2 := LAdvTags (lr L1) Node]> exfc_C1.
Definition exfc_C3 : CEnv := <[lr L3 := LAfter (MkLTy Tree (lr L2))]> exfc_C2.
Definition exfc_Σ0 : LocSet := {[lpr]}.
Definition exfc_Σ1 : LocSet := exfc_Σ0 ∪ {[lf]}.
Definition exfc_Σ4 : LocSet := exfc_Σ1 ∪ {[lr L2]}.
Definition exfc_Σ6 : LocSet := exfc_Σ4 ∪ {[lr L3]}.
Definition exfc_U0 : LocSet := {[lpr]}.
Definition exfc_U1 : LocSet := {[lpr; lf]}.
Definition exfc_U4 : LocSet := {[lpr; lf; lr L2]}.
Definition exfc_U6 : LocSet := {[lpr; lf; lr L2; lr L3]}.
Definition exfc_Uf : LocSet := {[lpr; lr Lb]}.

Definition exfc_Ω0 : AlCtx := MkAlCtx (Ac Lb) N0 exfc_U0.
Definition exfc_Ω1 : AlCtx := MkAlCtx (Ac Lb) N1 exfc_U1.
Definition exfc_Ω2 : AlCtx := MkAlCtx A2 N2 exfc_U1.
Definition exfc_Ω3 : AlCtx := MkAlCtx (Ac L2) N3 exfc_U1.
Definition exfc_Ω4 : AlCtx := MkAlCtx (Ac L2) N4 exfc_U4.
Definition exfc_Ω5 : AlCtx := MkAlCtx (Ac L3) N5 exfc_U4.
Definition exfc_Ω6 : AlCtx := MkAlCtx (Ac L3) N4 exfc_U6.
Definition exfc_Ωf : AlCtx := MkAlCtx (Ac Lb) ∅ exfc_Uf.

Definition exfc_jv (x : Var) (t : LTy) : EJ := MkEJ Θh (MkTyCtx Γ6 exfc_Σ6 exfc_C3) exfc_Ω6 (EVal (VVar x)) t exfc_Ω6.

Definition exfc_t7 : rtree TLabel :=
  RNode (MkTLabel (RData [P; Tree; Tree] [L1] [L2; L3])
      (JExp (MkEJ Θh (MkTyCtx Γ6 exfc_Σ6 exfc_C3) exfc_Ω6 e7 tT exfc_Ωf)))
    [leaf RVar (exfc_jv vp (MkLTy P lf)); leaf RVar (exfc_jv vy (MkLTy Tree (lr L2)));
     leaf RVar (exfc_jv vz (MkLTy Tree (lr L3)))].
Definition exfc_t6leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx Γ4 exfc_Σ4 exfc_C3) exfc_Ω5 (EData Leaf (lr L3) []) (MkLTy Tree (lr L3)) exfc_Ω6).
Definition exfc_t6 : rtree TLabel :=
  RNode (MkTLabel (RLet exfc_Ω6) (JExp (MkEJ Θh (MkTyCtx Γ4 exfc_Σ4 exfc_C3) exfc_Ω5 e6 tT exfc_Ωf))) [exfc_t6leaf; exfc_t7].
Definition exfc_t5 : rtree TLabel :=
  RNode (MkTLabel RAfter (JExp (MkEJ Θh (MkTyCtx Γ4 exfc_Σ4 exfc_C2) exfc_Ω4 e5 tT exfc_Ωf))) [exfc_t6].
Definition exfc_t4leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx Γ1 exfc_Σ1 exfc_C2) exfc_Ω3 (EData Leaf (lr L2) []) (MkLTy Tree (lr L2)) exfc_Ω4).
Definition exfc_t4 : rtree TLabel :=
  RNode (MkTLabel (RLet exfc_Ω4) (JExp (MkEJ Θh (MkTyCtx Γ1 exfc_Σ1 exfc_C2) exfc_Ω3 e4 tT exfc_Ωf))) [exfc_t4leaf; exfc_t5].
Definition exfc_t3 : rtree TLabel :=
  RNode (MkTLabel (RTags [P; Tree; Tree] Lb) (JExp (MkEJ Θh (MkTyCtx Γ1 exfc_Σ1 exfc_C1) exfc_Ω2 e3 tT exfc_Ωf)))
    [exfc_t4].
Definition exfc_t2 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx Γ1 exfc_Σ1 exfc_C0) exfc_Ω1 e2 tT exfc_Ωf))) [exfc_t3].
Definition exfc_t1leaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx ∅ exfc_Σ0 exfc_C0) exfc_Ω0 (EData MkP lf []) (MkLTy P lf) exfc_Ω1).
Definition exfc_t1 : rtree TLabel :=
  RNode (MkTLabel (RLet exfc_Ω1) (JExp (MkEJ Θh (MkTyCtx ∅ exfc_Σ0 exfc_C0) exfc_Ω0 e1 tT exfc_Ωf)))
    [exfc_t1leaf; exfc_t2].

(** *** Validity, node by node (as [Examples.ResultRoot]'s [h1]) *)

Lemma exfc_valid_t1leaf : TValid DD [] exfc_t1leaf.
Proof.
  apply adequacy_Data. split_and!; [|done|]; cycle 1.
  { intros i v k Hv. done. }
  simpl. change (num_factored [] P) with 0. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. simpl in *. lia.
  - intros H. simpl in *. lia.
  - intros k H1 H2. simpl in *. lia.
  - unfold N0. set_solver.
  - apply notin_fieldlinks_none. unfold exfc_C0. by rewrite lookup_singleton_ne.
  - intros jj a H1 H2. simpl in *. lia.
  - intros π' Lx' Hp Hne. apply paths_P in Hp. done.
  - intros H. simpl in *. lia.
  - intros _. exists Lb. split_and!; [done|obs|unfold N0; set_solver].
  - intros jj H1 H2. simpl in *. lia.
  - intros tt a Ha. done.
  - apply desc_const_singleton; [reflexivity|apply PathOf_Tree_N1].
  - intros x. unfold N0, N1. split.
    + intros ->%elem_of_singleton. split_and!; [set_solver|done|set_solver|].
      intros (K' & j' & π' & Hp & _). apply paths_P in Hp. done.
    + intros (Hx & Hne & _ & _). set_solver.
  - intros x. unfold exfc_U0, exfc_U1. set_solver.
Qed.

Lemma exfc_valid_jv x t : Γ6 !! x = Some t → lty_loc t ∈ exfc_Σ6 → TyAt DD Θh (loc_pos (lty_loc t)) (lty_ty t) →
  TValid DD [] (leaf RVar (exfc_jv x t)).
Proof. intros H1 H2 H3. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity. Qed.

Lemma exfc_valid_t7 : TValid DD [] exfc_t7.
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
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. unfold N4. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [apply N4_roots|done].
    + intros _. exists L3. split; [reflexivity|obs].
    + intros H. simpl in H. lia.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. unfold exfc_U6. set_solver.
    + intros tt a Ha. destruct tt as [|[|tt]]; simpl in Ha; simplify_eq; unfold exfc_U6; set_solver.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. by apply fam_const_Some in Hf as [_ ?].
    + intros x. split; [set_solver|]. intros (Hx & Hne & Hn & _). unfold N4 in Hx.
      apply elem_of_union in Hx as [->%elem_of_singleton| ->%elem_of_singleton]; [done|].
      exfalso. by apply (Hn L1); [left|].
    + intros x. split.
      * intros Hx. unfold exfc_Uf in Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left|by right].
        split_and!; [unfold exfc_U6; set_solver|intros jj _ _ [=]|intros a Ha [= <-]; revert Ha; by_decide].
      * intros [(Hx & Hj & Hn)| ->]; [|unfold exfc_Uf; set_solver]. unfold exfc_U6 in Hx. set_unfold in Hx.
        destruct Hx as [[[->| ->]| ->]| ->].
        -- unfold exfc_Uf. set_solver.
        -- exfalso. by apply (Hj 1).
        -- exfalso. by apply (Hn L2); [left|].
        -- exfalso. by apply (Hn L3); [right; left|].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [P; Tree; Tree] (lty_ty tT) = 1) by reflexivity. rewrite Hm.
    destruct i as [|[|[|i]]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [apply exfc_valid_jv; [reflexivity|unfold exfc_Σ6, exfc_Σ4, exfc_Σ1; set_solver|tyat]| |intros ?; lia].
      intros _. exists P. split; [done|]. eprem.
    + split_and!; [apply exfc_valid_jv; [reflexivity|unfold exfc_Σ6, exfc_Σ4, exfc_Σ1; set_solver|tyat]|intros ?; lia|].
      intros _. exists L2. split; [done|]. eprem.
    + split_and!; [apply exfc_valid_jv; [reflexivity|unfold exfc_Σ6, exfc_Σ4, exfc_Σ1; set_solver|tyat]|intros ?; lia|].
      intros _. exists L3. split; [done|]. eprem.
Qed.

Lemma exfc_valid_t6leaf : TValid DD [] exfc_t6leaf.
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
  - unfold N5. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold N5 in Hin. set_unfold in Hin. destruct Hin as [[[[=]|[=]]|[=]]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists L3. split_and!; [done|obs|unfold N5; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold N4, N5. split.
    + intros Hx. split_and!; [set_solver|set_solver|set_solver|].
      intros (K' & j' & π' & _ & _ & ->). set_solver.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [set_solver|set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold exfc_U4, exfc_U6. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [left|left|left|by right];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exfc_valid_t4leaf : TValid DD [] exfc_t4leaf.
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
  - unfold N3. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold N3 in Hin. set_unfold in Hin. destruct Hin as [[[[=]|[=]]|[=]]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists L2. split_and!; [done|obs|unfold N3; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold N3, N4. split.
    + intros Hx. split_and!; [set_solver|set_solver|set_solver|].
      intros (K' & j' & π' & _ & _ & ->). set_solver.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [set_solver|set_solver|done|].
      exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. unfold exfc_U1, exfc_U4. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [left|left|by right];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exfc_valid_t6 : TValid DD [] exfc_t6.
Proof.
  apply adequacy_Let. exists exfc_t6leaf, exfc_t7.
  split_and!; [done|apply exfc_valid_t6leaf|apply exfc_valid_t7|eprem|eprem].
Qed.

Ltac exfc_unfold := unfold Γ6, Γ4, Γ1, exfc_Σ6, exfc_Σ4, exfc_Σ1, exfc_Σ0, exfc_C3, exfc_C2, exfc_C1, exfc_C0,
  N0, N1, N2, N3, N4, N5, exfc_U0, exfc_U1, exfc_U4, exfc_U6 in *.
Ltac exfc_fresh_set := apply Fresh_locset_iff; intros ?x ?Hx; exfc_unfold; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac exfc_fresh_tenv :=
  apply Fresh_tenv_iff; intros ?x ?t ?Hx; exfc_unfold; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac exfc_fresh_cenv := apply Fresh_cenv_iff; intros ?l ?le ?Hx; exfc_unfold; map_cases Hx; (split; by_decide).

Lemma exfc_fresh_t5 : FreshCtx (NAtom L3) (MkTyCtx Γ4 exfc_Σ4 exfc_C2) (MkAlCtx (Ac L2) N4 exfc_U4).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [exfc_fresh_tenv|exfc_fresh_set|exfc_fresh_cenv|by apply AFresh_atom_const|exfc_fresh_set|exfc_fresh_set].
Qed.

Lemma exfc_fresh_t3 : FreshCtx (NAtom L2) (MkTyCtx Γ1 exfc_Σ1 exfc_C1) (MkAlCtx A2 N2 exfc_U1).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [exfc_fresh_tenv|exfc_fresh_set|exfc_fresh_cenv| |exfc_fresh_set|exfc_fresh_set].
  apply AFresh_atom. intros R f π L' HA Hf. unfold A2 in HA.
  apply lookup_singleton_Some in HA as [_ [= <-]]. unfold fam_point in Hf.
  destruct (decide (π = [])); [by injection Hf as <-|]. by apply fam_const_Some in Hf as [-> _].
Qed.

Lemma exfc_fresh_t2 : FreshCtx (NAtom L1) (MkTyCtx Γ1 exfc_Σ1 exfc_C0) (MkAlCtx (Ac Lb) N1 exfc_U1).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [exfc_fresh_tenv|exfc_fresh_set|exfc_fresh_cenv|by apply AFresh_atom_const|exfc_fresh_set|exfc_fresh_set].
Qed.

Lemma exfc_valid_t5 : TValid DD [] exfc_t5.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold exfc_Σ4. set_solver.
    + tyat.
    + unfold exfc_U4. set_solver.
    + unfold N4. set_solver.
    + done.
    + intros πc Lx' _ Hne. apply root_set_no_descendant; [apply N4_roots|done].
    + apply exfc_fresh_t5.
    + set_solver.
    + done.
  - exists exfc_t6. split_and!; [done|apply exfc_valid_t6|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. unfold N4, N5. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by left; set_solver
                |by right; exists []; split; [apply DescAt_root_Tree_h; by left|]
                |by right; exists [κN1]; split; [apply DescAt_root_Tree_h; by right|]].
      * intros [Hx|(q & Hq%DescAt_root_Tree_h & ->)]; [set_solver|destruct Hq as [->| ->]; set_solver].
Qed.

Lemma exfc_valid_t4 : TValid DD [] exfc_t4.
Proof.
  apply adequacy_Let. exists exfc_t4leaf, exfc_t5.
  split_and!; [done|apply exfc_valid_t4leaf|apply exfc_valid_t5|eprem|eprem].
Qed.

Lemma exfc_valid_t3 : TValid DD [] exfc_t3.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + unfold N2. set_solver.
    + exists Tree. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!; [tyat|apply InCtors_Tree_Node|simpl; lia|].
      split_and!; [lia|done|]. exists [Lb; L1]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists L1, Lb, P. split_and!; [done|done|apply tof_Node_1|reflexivity].
    + eapply CR_step; [reflexivity|done|]. apply CR_base. eapply notin_fieldlinks_other; [reflexivity|done].
    + intros κ π' Lx' _ Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [apply N2_roots|done].
    + apply exfc_fresh_t3.
    + set_solver.
    + done.
  - exists exfc_t4. split_and!; [done|apply exfc_valid_t4|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|by apply const_support in Hf].
    + intros x. unfold N2, N1, N3. split.
      * intros Hx. split.
        -- set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
             first [by left; set_solver
                   |by right; exists []; split; [apply DescAt_root_Tree_h; by left|]
                   |by right; exists [κN1]; split; [apply DescAt_root_Tree_h; by right|]].
        -- intros (κ & π' & Hp%PathsAt_root_Tree_h & Hne & _). destruct Hp as [|[= -> ->]]; [done|]. done.
      * intros [[Hx|(q & Hq%DescAt_root_Tree_h & ->)] _]; [set_solver|]. destruct Hq as [->| ->]; set_solver.
Qed.

Lemma exfc_valid_t2 : TValid DD [] exfc_t2.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold N1. set_solver.
    + unfold exfc_Σ1. set_solver.
    + unfold exfc_U1. set_solver.
    + apply tof_Node_1.
    + by apply FieldChain_one.
    + apply exfc_fresh_t2.
    + set_solver.
    + done.
  - exists exfc_t3. split_and!; [done|apply exfc_valid_t3|]. simpl. split_and!; try done.
Qed.

Lemma exfc_valid_t1 : TValid DD [] exfc_t1.
Proof.
  apply adequacy_Let. exists exfc_t1leaf, exfc_t2.
  split_and!; [done|apply exfc_valid_t1leaf|apply exfc_valid_t2|eprem|eprem].
Qed.

Lemma exfc_cc_t1 : ClauseComplete exfc_t1.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) exfc_t1)
    by (unfold exfc_t1, exfc_t1leaf, exfc_t2, exfc_t3, exfc_t4, exfc_t4leaf, exfc_t5, exfc_t6, exfc_t6leaf, exfc_t7,
          leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma exfc_sb_e1 : SinglyBoundAgainst e1 [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma exfc_out_root : ∀ y, y ∈ ac_U exfc_Ωf → pos_path (loc_pos y) = [].
Proof. intros y Hy. unfold exfc_Ωf, exfc_Uf in Hy. simpl in Hy. set_unfold in Hy. by destruct Hy as [-> | ->]. Qed.

Lemma exfc_HJ : label_at exfc_t1 [0] =
  Some (MkTLabel (RData [] [] [])
    (JExp (MkEJ Θh (MkTyCtx ∅ exfc_Σ0 exfc_C0) exfc_Ω0 (EData MkP lf []) (MkLTy P lf) exfc_Ω1))).
Proof. reflexivity. Qed.

(** *** The root input's store: [Lpr^R]'s [Node(MkP, Leaf, Leaf)] written

    The payload [R.(Node,1)[0]], the leaves [R[1]], [R[2]], then the tag
    [R[0]]; [M = {Lpr^R ↦ ⟨0⟩(⟨0⟩), L^R ↦ ⟨3⟩(⟨1⟩)}], so [L^{R.(Node,1)}]
    resolves to [⟨1⟩]: pending at index [1], above the written payload's
    [0]. All fourteen clauses of [StoreWF] are proved here. *)

Definition exfc_S : Store := [(MkAddr pRN 0, MkP); (MkAddr pR 1, Leaf); (MkAddr pR 2, Leaf); (MkAddr pR 0, Node)].
Definition exfc_M : MEnv := {[lpr := cTree 0 0; lr Lb := cTree 3 1]}.

Ltac exfc_tag := split; [by_decide|first [by exists 0|by exists 1|by exists 2|by exists 3|by exists 4]].

Lemma exfc_wo : WriteOnce exfc_S.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma exfc_res_lpr : MRes DD Θh exfc_M lpr (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma exfc_res_Lb : MRes DD Θh exfc_M (lr Lb) (cTree 3 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma exfc_res_lf : MRes DD Θh exfc_M lf (cP 1).
Proof. apply (MRes_below' _ _ _ _ _ (cTree 3 1) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.

Lemma exfc_unique : MAtomsUnique exfc_M.
Proof. atoms_unique exfc_M. Qed.

Lemma exfc_mwf : MWF DD Θh exfc_M.
Proof.
  split; [|exact exfc_unique]. intros l c Hl. unfold exfc_M in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|constructor|apply cTree_IsCursor].
Qed.

Lemma exfc_wlog : WLog (AllocPos DD Θh exfc_M) exfc_S.
Proof.
  apply (MS.wlog_root _ exfc_M Lpr Rb Tree (cTree 0 0));
    [reflexivity|reflexivity|apply cTree_IsCursor|by_decide|exact exfc_wo].
Qed.

Lemma exfc_node_valid : Valid DD exfc_S (tnode pR 0 0).
Proof. apply node_valid; exfc_tag. Qed.

Lemma exfc_vwf_lpr : VWF DD exfc_S pR (cTree 0 0) Tree (cTree 3 1).
Proof. apply VWF_iff_tree. exists (tnode pR 0 0). split; [exact exfc_node_valid|reflexivity]. Qed.

Lemma exfc_creal : CReal DD Θh exfc_S exfc_C0 exfc_M.
Proof.
  intros l le Hl. unfold exfc_C0 in Hl. map_cases Hl.
  apply Realizes_After_iff. split; [done|]. exists (cTree 3 1), (cTree 0 0).
  split_and!; [exact exfc_res_Lb|exact exfc_res_lpr|exact exfc_vwf_lpr].
Qed.

Lemma exfc_complete : Complete DD Θh exfc_S exfc_M exfc_Σ0.
Proof.
  intros l Hl. unfold exfc_Σ0 in Hl. apply elem_of_singleton in Hl as ->.
  exists (cTree 0 0). split; [exact exfc_res_lpr|]. exists Tree, (cTree 3 1). split; [tyat|exact exfc_vwf_lpr].
Qed.

Lemma exfc_nursery : Nursery DD Θh exfc_S exfc_M N0.
Proof.
  intros l Hl. unfold N0 in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cTree 3 1). split; [exact exfc_res_Lb|rewrite written_at_spec; by_decide].
  - exists (cP 1). split; [exact exfc_res_lf|rewrite written_at_spec; by_decide].
Qed.

Definition exfc_ms : list MS.mem := [MS.Mem lpr (cTree 0 0) Tree (cTree 3 1) (tnode pR 0 0)].

Lemma exfc_ms_locs : MS.locs exfc_ms = exfc_U0.
Proof. unfold MS.locs, exfc_U0. simpl. set_solver. Qed.

Lemma exfc_ms_ok : Forall (MS.MemOK Θh exfc_S exfc_M) exfc_ms.
Proof.
  apply Forall_cons; split; [|apply Forall_nil_2].
  split_and!; [exact exfc_res_lpr|tyat|exact exfc_node_valid|reflexivity].
Qed.

Lemma exfc_keysR l c : exfc_M !! l = Some c → pos_region (loc_pos l) = Rb.
Proof. intros Hl. unfold exfc_M in Hl. map_cases Hl; reflexivity. Qed.

Lemma exfc_walk_cover_order :
  ClaimsWalk DD Θh exfc_S exfc_M exfc_U0 ∧ ClaimsCover DD Θh exfc_S exfc_M exfc_U0 ∧
  NodeOrder DD Θh exfc_S exfc_M exfc_U0.
Proof.
  rewrite <-exfc_ms_locs.
  destruct (MS.clauses_of_checks Θh exfc_S exfc_M exfc_ms exfc_mwf exfc_ms_ok eq_refl _
    (λ ρ, MS.alloc_region Θh exfc_M Rb Tree ρ exfc_keysR eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma exfc_disjoint : ClaimsDisjoint DD Θh exfc_S exfc_M exfc_U0.
Proof. rewrite <-exfc_ms_locs. exact (MS.disjoint_of_checks Θh exfc_S exfc_M exfc_ms exfc_mwf exfc_ms_ok eq_refl). Qed.

Lemma exfc_N_res l c : l ∈ N0 → MRes DD Θh exfc_M l c → (l = lr Lb ∧ c = cTree 3 1) ∨ (l = lf ∧ c = cP 1).
Proof.
  intros Hn Hc. unfold N0 in Hn. set_unfold in Hn. destruct Hn as [->| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ exfc_unique Hc exfc_res_Lb).
  - right. split; [done|]. exact (MRes_functional _ _ _ _ exfc_unique Hc exfc_res_lf).
Qed.

Lemma exfc_bound_cases lx c :
  lx ∈ N0 ∪ exfc_U0 → MemBoundary DD Θh exfc_S exfc_M N0 exfc_U0 lx c →
  (lx = lr Lb ∧ c = cTree 3 1) ∨ (lx = lf ∧ c = cP 1) ∨ (lx = lpr ∧ c = cTree 3 1).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - destruct (exfc_N_res _ _ Hn Hc) as [H|H]; tauto.
  - rewrite <-exfc_ms_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) exfc_ms_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf exfc_unique He He').
    unfold exfc_ms in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

Lemma exfc_obs_cases R π E :
  Observe DD Θh (Ac Lb) R π (OLoc E) → (R = Rb ∧ π = [] ∧ E = lr Lb) ∨ (R = Rb ∧ π = [κN1] ∧ E = lf).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - apply lookup_singleton_Some in HA as [_ [=]].
  - apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θh in HΘ. rewrite lookup_insert in HΘ. injection HΘ as <-.
    injection HE as ->. apply paths_Tree in Hp as [->| ->]; [left|right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma exfc_obs_Lb : Observe DD Θh (Ac Lb) Rb [] (OLoc (lr Lb)).
Proof. apply observe_spec. reflexivity. Qed.

Lemma exfc_Lb_N0 : lr Lb ∈ N0.
Proof. unfold N0. set_solver. Qed.
Lemma exfc_lf_N0 : lf ∈ N0.
Proof. unfold N0. set_solver. Qed.

Lemma exfc_allocwf : AllocWF DD Θh exfc_S exfc_M (Ac Lb) N0.
Proof.
  split.
  - intros R HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (exfc_obs_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)].
    + exists (cTree 3 1), Tree. split_and!; [exact exfc_res_Lb|tyat| |].
      * intros Hn. exfalso. exact (Hn exfc_Lb_N0).
      * intros _. unfold EntryPending. by_decide.
    + exists (cP 1), P. split_and!; [exact exfc_res_lf|tyat| |].
      * intros Hn. exfalso. exact (Hn exfc_lf_N0).
      * intros _. unfold EntryPending. by_decide.
Qed.

Lemma exfc_chains : Chains DD Θh exfc_C0 (Ac Lb) exfc_M N0.
Proof.
  split_and!.
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (exfc_N_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)];
      destruct (exfc_N_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)]; simpl in Hp; try discriminate Hp;
      (split; [intros _; by apply FieldJoined_refl|intros _; reflexivity]).
  - intros x l1 l2 le1 le2 Hx H1 H2 S1 S2. unfold exfc_C0 in H1, H2. map_cases H1; map_cases H2. done.
  - intros R π E HO HE (l1 & le & Hl1 & Hs). unfold exfc_C0 in Hl1. map_cases Hl1. simpl in Hs.
    injection Hs as <-. revert HE. unfold N0. set_solver.
Qed.

Lemma exfc_entrymax : EntryMax DD Θh (Ac Lb) exfc_M N0.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (exfc_obs_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)];
    destruct (exfc_N_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)]; simpl in Hpx; try discriminate Hpx.
  - rewrite (MRes_functional _ _ _ _ exfc_unique HcE exfc_res_Lb). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ exfc_unique HcE exfc_res_lf). simpl. lia.
Qed.

Lemma exfc_cut : CursorCut DD Θh exfc_S exfc_M N0 exfc_U0.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (exfc_bound_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
    first [ assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

(** swf:straddler: [L^R] spans ([L^{R.(Node,1)}] is pending), and it is its
    own chain root ([C]'s entry at [L^R] is an [after]). *)
Lemma exfc_straddler : Straddler DD Θh exfc_C0 (Ac Lb) N0.
Proof.
  intros R π E x HO Hx Hpos (π' & τ & Hne & _ & _ & Hin).
  unfold N0 in Hx. set_unfold in Hx. destruct Hx as [->| ->]; simpl in Hpos; injection Hpos as <- <-;
    unfold Below, pos_extend, N0 in Hin; simpl in Hin; set_unfold in Hin.
  - destruct HO as (τR & _ & _ & [(HA & _)|(f & L & HA & Hf & HE)]); [discriminate HA|].
    injection HA as <-. apply fam_const_Some in Hf as [-> _]. injection HE as ->.
    apply CR_base. eapply notin_fieldlinks_other; [reflexivity|done].
  - exfalso. repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
Qed.

Lemma exfc_front_cases E cf :
  (E = lr Lb ∨ E = lf) → Front DD Θh exfc_S exfc_M N0 E cf → (E = lr Lb ∧ cf = cTree 3 1) ∨ (E = lf ∧ cf = cP 1).
Proof.
  intros HE (c0 & Hc0 & [(Hn & _)|(_ & ->)]).
  - exfalso. destruct HE as [->| ->]; [exact (Hn exfc_Lb_N0)|exact (Hn exfc_lf_N0)].
  - destruct HE as [->| ->].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ exfc_unique Hc0 exfc_res_Lb).
    + right. split; [done|]. exact (MRes_functional _ _ _ _ exfc_unique Hc0 exfc_res_lf).
Qed.

Lemma exfc_memberfront : MemberFront DD Θh exfc_S (Ac Lb) exfc_M N0 exfc_U0.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lr Lb ∨ E = lf) by (destruct (exfc_obs_cases _ _ _ HO) as [(_ & _ & ->)|(_ & _ & ->)]; tauto).
  assert (Hlx' : lx = lr Lb ∨ lx = lf ∨ lx = lpr) by (unfold N0, exfc_U0 in Hlx; set_unfold in Hlx; tauto).
  split.
  - assert (Hb : ∃ cb, MemBoundary DD Θh exfc_S exfc_M N0 exfc_U0 lx cb).
    { destruct Hlx' as [->|[->| ->]].
      - exists (cTree 3 1). left. split; [exact exfc_Lb_N0|exact exfc_res_Lb].
      - exists (cP 1). left. split; [exact exfc_lf_N0|exact exfc_res_lf].
      - exists (cTree 3 1). right. split; [unfold exfc_U0; set_solver|]. exists (cTree 0 0), Tree.
        split_and!; [exact exfc_res_lpr|tyat|exact exfc_vwf_lpr]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->| ->].
    + exists (cTree 3 1). split; [done|]. apply Front_pending; [exact exfc_Lb_N0|exact exfc_res_Lb].
    + exists (cP 1). split; [done|]. apply Front_pending; [exact exfc_lf_N0|exact exfc_res_lf].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (exfc_obs_cases _ _ _ HO) as [(-> & -> & ->)|(-> & -> & ->)];
      destruct (exfc_front_cases _ _ HE Hf) as [(Hx & ->)|(Hx & ->)]; try discriminate Hx;
      destruct (exfc_bound_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|(-> & ->)]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

Lemma exfc_nurserycross : NurseryCross DD Θh exfc_M N0.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (exfc_N_res _ _ Hx Hcx) as [(-> & ->)|(-> & ->)];
    destruct (exfc_N_res _ _ Hy Hcy) as [(-> & ->)|(-> & ->)]; simpl in Hp; try discriminate Hp;
    rewrite H1 in H2; injection H2 as ->; lia.
Qed.

Lemma exfc_storewf : StoreWF DD Θh exfc_Σ0 exfc_C0 (Ac Lb) N0 exfc_U0 exfc_M exfc_S.
Proof.
  destruct exfc_walk_cover_order as (Hw & Hc & Hn).
  split_and!; [exact exfc_complete|exact exfc_creal|exact exfc_allocwf|exact exfc_nursery|exact Hw|exact Hc
    |exact exfc_disjoint|exact exfc_chains|exact exfc_entrymax|exact Hn|exact exfc_cut|exact exfc_straddler
    |exact exfc_memberfront|exact exfc_nurserycross].
Qed.

(** *** The applications at [exfc_t1]'s [[0]] *)

Ltac exfc_onP thm H :=
  pose proof (thm exfc_t1 Θh (MkTyCtx ∅ exfc_Σ0 exfc_C0) exfc_Ω0 e1 tT exfc_Ωf exfc_valid_t1 exfc_cc_t1 eq_refl
    exfc_S exfc_M (MkAtom 120) (MkRegion 120) DD_wf exfc_wlog (AOfSort_const Θh Rb Tree Lb eq_refl) exfc_mwf
    exfc_storewf exfc_sb_e1 exfc_out_root [0] [] [] [] Θh (MkTyCtx ∅ exfc_Σ0 exfc_C0) exfc_Ω0 MkP lf []
    (MkLTy P lf) exfc_Ω1 exfc_HJ eq_refl ltac:(reflexivity) eq_refl eq_refl (lr Lb) exfc_obs_Lb) as H.

Lemma exfc_lpr_U0 : lpr ∈ exfc_U0.
Proof. unfold exfc_U0. set_solver. Qed.

(** lem:parent-node-clear at the [MkP] (source-theorem application): the
    consumable [Lpr^R ∈ U] at the proper prefix [R.ε] of the destination
    [L^{R.(Node,1)}], [π₂ = (Node,1)]. The theorem's resolution of the
    destination is [⟨1⟩] ([i = 1]); its traversal from [M(Lpr^R) = ⟨0⟩(⟨0⟩)]
    over [S] is the written [Node] [node R 0 0] (lem:vwf-fun (1)), whose
    occurrence [[0]] is an actual node, the payload [mkp R.(Node,1) 0], with
    its own root cell [R.(Node,1)[0]] at the destination's position; its
    index [0] is at most [i = 1], with strict room. *)
Example exfc_parent_node :
  lpr ∈ exfc_U0 ∧ pos_extend (loc_pos lpr) [κN1] = loc_pos lf ∧ MRes DD Θh exfc_M lf (CMk 1 ∅) ∧
  (∃ cu τu tu eu, MRes DD Θh exfc_M lpr cu ∧ TyAt DD Θh pR τu ∧ Valid DD exfc_S tu ∧
     vconcl tu = VJ pR cu τu eu ∧ cu = cTree 0 0 ∧ τu = Tree ∧ eu = cTree 3 1 ∧ tu = tnode pR 0 0) ∧
  occ (tnode pR 0 0) [0] = Some (tmkp pRN 0) ∧ vi_pos (vt_inst (tmkp pRN 0)) = pRN ∧
  root_cell (tmkp pRN 0) = MkAddr pRN 0 ∧ 0 ∈ written_at exfc_S pRN ∧
  vi_i (vt_inst (tmkp pRN 0)) ≤ 1 ∧ vi_i (vt_inst (tmkp pRN 0)) < 1 ∧
  ∀ a tN, occ (tnode pR 0 0) a = Some tN → vi_pos (vt_inst tN) = pRN → vi_i (vt_inst tN) ≤ 1.
Proof.
  exfc_onP (@lem_parent_node_clear DD []) H.
  destruct (H lpr [κN1] exfc_lpr_U0 eq_refl ltac:(done))
    as ((i & CF & Hcl) & (cu & τu & tu & eu & Hcu & HTu & Htu & Hctu) & Hb).
  pose proof (MRes_functional _ _ _ _ exfc_unique Hcl exfc_res_lf) as Hi. injection Hi as -> ->.
  pose proof (MRes_functional _ _ _ _ exfc_unique Hcu exfc_res_lpr) as ->.
  assert (τu = Tree) as -> by (eapply TyAt_functional; [exact HTu|tyat]).
  destruct (lem_vwf_fun_functional exfc_S pR (cTree 0 0) Tree eu (cTree 3 1) tu (tnode pR 0 0) DD_wf exfc_wo Htu Hctu
    exfc_node_valid eq_refl) as [-> ->].
  assert (Hall : ∀ a tN, occ (tnode pR 0 0) a = Some tN → vi_pos (vt_inst tN) = pRN → vi_i (vt_inst tN) ≤ 1)
    by exact (λ a tN Ho Hp, Hb 1 ∅ (cTree 0 0) Tree (tnode pR 0 0) (cTree 3 1) a tN exfc_res_lf exfc_res_lpr
      ltac:(tyat) exfc_node_valid eq_refl Ho Hp).
  split_and!; [exact exfc_lpr_U0|reflexivity|exact exfc_res_lf| |reflexivity|reflexivity|reflexivity| |
    exact (Hall [0] _ eq_refl eq_refl)|simpl; lia|exact Hall].
  - exists (cTree 0 0), Tree, (tnode pR 0 0), (cTree 3 1). split_and!; try done; tyat.
  - rewrite written_at_spec. by_decide.
Qed.

Definition exfc_Sp : Store := snoc exfc_S (MkAddr pRN 1) MkP.

Lemma exfc_mkp_valid : Valid DD exfc_Sp (tmkp pRN 1).
Proof. apply mkp_valid. exfc_tag. Qed.

Lemma exfc_mkp_vwf : VWF DD exfc_Sp pRN (CMk 1 ∅) P (cP 2).
Proof. apply VWF_iff_tree. exists (tmkp pRN 1). split; [exact exfc_mkp_valid|reflexivity]. Qed.

(** lem:constructor-frontier-clear at the [MkP] (source-theorem
    application; nullary, at the nonempty prefix [R.(Node,1)], at the
    derivation address [[0]]): [i = 1], [f = ⟨2⟩]; the only path is [ε],
    where the written payload [0] of the earlier [Node] lies below [2]
    ([MaxIdx = 0]). *)
Example exfc_mkp_frontier :
  MRes DD Θh exfc_M lf (CMk 1 ∅) ∧ VWF DD exfc_Sp pRN (CMk 1 ∅) P (cP 2) ∧
  root_at (cP 2) [] = Some 2 ∧ (∀ n, n ∈ written_at exfc_S pRN → n < 2) ∧ 0 ∈ written_at exfc_S pRN ∧
  max_idx exfc_S pRN = 0%Z ∧ (Z.of_nat 2 > max_idx exfc_S pRN)%Z.
Proof.
  exfc_onP (@lem_constructor_frontier_clear DD []) H.
  destruct H as [(i & CF & f & tr & Hcl & _ & Hf & _ & _ & _ & _ & Hall) _].
  pose proof (MRes_functional _ _ _ _ exfc_unique Hcl exfc_res_lf) as Hi. injection Hi as -> ->.
  assert (f = cP 2) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ exfc_mkp_valid) Hf exfc_mkp_vwf).
  destruct (Hall [] (proj2 (paths_P []) eq_refl)) as (k & Hk & Hb & Hm). injection Hk as <-.
  rewrite pos_extend_nil in Hb, Hm.
  split_and!; [exact exfc_res_lf|exact exfc_mkp_vwf|reflexivity|exact Hb| |reflexivity|exact Hm].
  rewrite written_at_spec. by_decide.
Qed.

(** cor:constructor-frontier-clear-post and [cfc_post_step] at the [MkP]
    (source-theorem applications): [S⁺ = S · (R.(Node,1)[1], MkP)]; the new
    root event raises [MaxIdx(R.(Node,1))] from [0] to [1 = i]; [1 < 2];
    the region root [R.ε] is unchanged ([MaxIdx = 2]). *)
Example exfc_mkp_append :
  MkAddr pRN 1 ∉ Store.addrs exfc_S ∧ TagAt exfc_Sp pRN 1 MkP ∧
  max_idx exfc_S pRN = 0%Z ∧ max_idx exfc_Sp pRN = 1%Z ∧ (max_idx exfc_Sp pRN > max_idx exfc_S pRN)%Z ∧
  (∃ k, root_at (cP 2) [] = Some k ∧ 1 < k) ∧ (Z.of_nat 2 > max_idx exfc_Sp pRN)%Z ∧
  written_at exfc_Sp pR = written_at exfc_S pR ∧ max_idx exfc_Sp pR = 2%Z ∧
  BasicStep DD [] Θh exfc_S exfc_M CHole (EData MkP lf []) Θh exfc_Sp exfc_M (EVal (VLoc lf)) ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh exfc_S exfc_M CHole (EData MkP lf []) Θ' S' M' r' →
    Θ' = Θh ∧ M' = exfc_M ∧ r' = EVal (VLoc lf) ∧ S' = exfc_Sp ∧ VWF DD S' pRN (CMk 1 ∅) P (cP 2) ∧
    (∃ k, root_at (cP 2) [] = Some k ∧ 1 < k) ∧ (Z.of_nat 2 > max_idx S' pRN)%Z.
Proof.
  exfc_onP (@cor_constructor_frontier_clear_post DD []) H.
  destruct H as (i & CF & Hcl & _ & Hfr & _ & Htag & Hother & Hall).
  pose proof (MRes_functional _ _ _ _ exfc_unique Hcl exfc_res_lf) as Hi. injection Hi as -> ->.
  destruct (Hall P (cP 2) ltac:(tyat) exfc_mkp_vwf) as (Hroot & Hb).
  destruct (Hb [] (proj2 (paths_P []) eq_refl)) as (k & Hk & Hm). injection Hk as <-. rewrite pos_extend_nil in Hm.
  assert (E1 : max_idx exfc_S pRN = 0%Z) by reflexivity. assert (E2 : max_idx exfc_Sp pRN = 1%Z) by reflexivity.
  split_and!; [exact Hfr|exact Htag|exact E1|exact E2|rewrite E1, E2; lia|exact Hroot|exact Hm| |reflexivity| |].
  - exact (proj1 (Hother pR ltac:(done))).
  - exact (D_Data DD [] Θh exfc_S exfc_M CHole MkP lf [] 1 ∅ exfc_res_lf).
  - intros Θ' S' M' r' Hs.
    exfc_onP (@cfc_post_step DD []) H. destruct (H CHole [] Θ' S' M' r' Hs)
      as (i' & CF' & f & Hcl' & _ & -> & -> & -> & -> & _ & _ & _ & Hf & _ & Hroot' & Hb').
    pose proof (MRes_functional _ _ _ _ exfc_unique Hcl' exfc_res_lf) as Hi. injection Hi as -> ->.
    assert (f = cP 2) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ exfc_mkp_valid) Hf exfc_mkp_vwf).
    destruct (Hb' [] (proj2 (paths_P []) eq_refl)) as (k' & Hk' & Hm'). injection Hk' as <-.
    rewrite pos_extend_nil in Hm'. split_and!; done.
Qed.
