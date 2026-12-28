(** * lem:ctor-advance-read, lem:ready-survivor and lem:ready-nursery: examples

    Four T-DataConstructor occurrences, each a node of an actual valid
    derivation, with an actual store and location map at the derivation's
    input, the write log at the allocated positions, [MWF] and [⊢data]
    ([DD_wf]). At the first three all fourteen clauses of [StoreWF] are
    proved (in the example files named below); at the fourth (a new state)
    the clauses the three lemmas read are proved, and no others. Labels:
    "source-theorem application" means the section theorem
    [lem_ctor_advance_read], or the exported [lem_ready_survivor] or
    [lem_ready_nursery], applied at the node of the enclosing derivation
    with every hypothesis discharged and the conclusion read off;
    "root-form application" means [lem_ctor_advance_read_root],
    [lem_ready_survivor_root] or [lem_ready_nursery_root] at a one-node
    derivation; "component test" means a section lemma ([car_nullary],
    [car_empty_path], [lem_ctor_advance_read_m0],
    [lem_ctor_advance_read_p0], [lem_ready_survivor_p0], [rs_entry_m0_p0],
    [rn_bound]) applied with every hypothesis discharged; "predicate-only"
    means a computed fact of the concrete state, no theorem applied. There
    is no core application.

    Reading. Each conclusion names a member existentially; the member and
    its read set over the original store [S] are pinned by enumerating the
    input [U] ([exrd_pin5], [exrd_pin8]) and by read-set functionality.
    The intervals [[c(π_x), f(π_x))] are computed from the concrete
    cursors; the end [f] is the unique one ([lem_vwf_fun_functional]). The
    existence of the reading member, its membership in [C_J] and [U] and
    absence from [U'], and the cell's being written in [S] are the
    theorem's; the identity of the member is computed. Likewise the
    readiness bounds are the theorems', the cursors they relate pinned by
    resolution and end functionality.

    1. The nullary [Leaf Lc3^ρ] at [[0]] of [Examples.ClaimDescends]'s
       [tBz], at the nonempty prefix [ρ = R_o.(MkBox,1)]; store [St4], map
       [M4], [storewf4] ([Examples.ClaimBelowWrapper]) at [tBz]'s root
       input, which is [J]'s; [d = i = 2], [S⁺ = St4 · (ρ[2], Leaf)],
       [C_J = ∅], [m = p = 0].
       - [exrd_leaf_advance] (source-theorem application): the interval
         at [ε] is [[2, 3)], at [(Node,1)] it is [[1, 1)]; every eligible
         [(π_x, n)] would give a member of [C_J = ∅], so no old cell is
         eligible.
       - [exrd_leaf_nullary] (component tests [car_nullary],
         [car_empty_path]): the only index in an interval is [(ε, 2)], the
         new root [ρ[2]], written in [S⁺], not in [St4], read by the
         constructor's own traversal [leaf ρ 2 1], in no read set over
         [St4].
       - [exrd_leaf_survivor] (source-theorem application): [Lc2^ρ ∈ U ∩
         U'], at [ρ]; [M(Lc2) = ⟨1⟩(⟨1⟩)], its traversal over [St4] ends at
         [⟨2⟩(⟨1⟩)]: end root index [2], [d = 2], no strict room.
       - [exrd_leaf_nursery] (source-theorem application): [Lc1^ρ] and
         [L_o^ρ], both in [N'] at [ρ], both in [J]'s input [N]; [M(Lc1) =
         ⟨0⟩(⟨1⟩)], [M(L_o^ρ) = ⟨0⟩(⟨0⟩)]; root cell [ρ[0]] unwritten in
         [St4]; root index [0 < 2 = d]: strict room.
       - [exrd_leaf_roots] (root-form applications at [tBleaf]): the same
         two bounds, [2 ≤ 2] and [0 ≤ 2].
       - [exrd_leaf_components] (component tests): [lem_ready_survivor_p0]
         at [Lc2^ρ] (no swf:claims-disjoint, no [U']) and
         [rs_entry_m0_p0] (the entry at [ρ] is [Lc3^ρ] itself).
    2. [MkBox L_o^{R_o} [L_o^ρ; L_o^{R_o.(MkBox,2)}]] at [[1;0]] of
       [Examples.ClaimDescends]'s case [tcB], two factored fields ([m = 2],
       [p = 0]); store [St5], map [M5], [storewf5]
       ([Examples.ConstructorClaimBelow]) at [tcB]'s root input; [i = 0],
       [C_J = U = {L_o^ρ, L_o^{R_o.(MkBox,2)}}], [U' = {L_o^{R_o}}].
       - [exrd_box_advance] (source-theorem application): at the nonempty
         path [(MkBox,1)] the interval is [[0, 1)] and the old cell
         [ρ[0]] is read over [St5] by the consumed [L_o^ρ] alone (read set
         [{ρ[0]}]), written in [St5]; at [(MkBox,2)] likewise
         [R_o.(MkBox,2)[0]] by [L_o^{R_o.(MkBox,2)}]. At
         [(MkBox,1).(Node,1)] the interval [[0, 0)] is empty; at [ε] it is
         [[0, 1)], the new root alone.
       - [exrd_box_p0] (component test [lem_ctor_advance_read_p0]): the
         reading member of [ρ[0]] is the factored field [jj = 1].
       - [exrd_box_ready_vacuous] (predicate-only): no member of [U] is at
         [R_o] and [N' = ∅]: both readiness conclusions are vacuous here.
    3. [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]], mixed ([m = 1], [p = 2]),
       the first self-recursive child [L2^R] a written [Node]; [t8] at its
       own root ([pJ = []]); store [St8], map [M8], [storewf8]
       ([Examples.ConstructorClaimBelow]); [i = 0], [C_J = U], [U' = {L^R}].
       - [exrd_node_advance] (source-theorem application): at [ε] the
         interval is [[0, 5)]; [R[2]] (the nested [Node]'s leaf) is read
         by the self-recursive [L2^R], [R[4]] by [L3^R]; both are distinct
         from the new root [R[0]]. At [(Node,1)] the interval is [[0, 2)];
         [R.(Node,1)[0]] is read by the factored [L^{R.(Node,1)}],
         [R.(Node,1)[1]] by the self-recursive [L2^R].
       - [exrd_node_new_root] (component test [car_empty_path]): [R[0]] is
         written in [S⁺], not in [St8], read by [J]'s traversal [node8],
         and in no consumed member's read set over [St8].
       - [exrd_node_advance_root] (root-form application): [R[4]] by
         [L3^R], [R.(Node,1)[1]] by [L2^R], the members pinned through
         [C_J ⊆ U] alone.
       - [exrd_node_ready_vacuous] (predicate-only): [L2^R], [L3^R] are at
         [R] but consumed, [U' = {L^R}] is the destination, [N' = ∅].
       - [exrd_node_rn_bound] (component test [rn_bound], the [p > 0]
         branch): the pending input member [L1^R] at [R] (subtracted from
         [N']) has root index [0 ≤ 0 = d], no strict room.
    4. [Succ Ld^{R_v} [Lc^{R_v}]], purely self-recursive with exactly one
       self-recursive child ([m = 0], [p = 1]), at a new one-node
       derivation [exrd_Dv] ([pJ = []]) at [Θ_v = {R_v : Nat}]: [R_v[0]] a
       [Zero] retained by [L0], [Ld = after(Nat@L0)] pending at [⟨1⟩], the
       child [Lc = advanceTags(Ld, Succ)] a [Zero] at [R_v[2]];
       [U = {L0, Lc}], [U' = {L0, Ld}], [N' = ∅]. Proved there: [MWF],
       swf:constraints, swf:nursery, swf:claims-walk, swf:claims-disjoint,
       swf:member-front, swf:entry-max, the sort of [A], the write log.
       - [exrd_succ_advance] (source-theorem application; component tests
         [lem_ctor_advance_read_m0], [car_empty_path]): the interval at
         [ε] is [[1, 3)]; [R_v[2]], distinct from the new root [R_v[1]],
         is read over [S] by the consumed child [Lc] alone; the retained
         [L0] reads [R_v[0]] only; [R_v[1]] is in no consumed member's
         read set.
       - [exrd_succ_survivor] (source-theorem application, [p > 0]): the
         retained [L0 ∈ U ∩ U'] at [R_v] ends at [⟨1⟩]: end root index
         [1], [d = 1], no strict room.
       - [exrd_succ_root] (root-form application): the same bound; [N' =
         ∅], so lem:ready-nursery is vacuous here (predicate-only).

    Gaps. lem:ready-survivor's [p > 0] route (step D, swf:claims-disjoint)
    is reached by a source-theorem application only at [Succ] ([p = 1],
    [m = 0], [pJ = []]): never at [p ≥ 2], at [m > 0] with [p > 0], or at
    [pJ ≠ []] with [p > 0]. Strict room occurs in a ready-nursery bound only ([0 < 2] at the
    [Leaf]); both ready-survivor bounds are tight ([2 = 2], [1 = 1]). A
    surviving pending member at the destination's position occurs only at
    the [Leaf] ([p = 0]): [rn_bound]'s [p > 0] branch is reached at an
    input pending member only ([L1^R] at [t8], not in [N']). The [Succ]
    state does not carry the other [StoreWF] clauses (swf:complete,
    swf:allocation, swf:claims-cover, swf:chains, swf:node-order,
    swf:cursor-cut, swf:straddler, swf:nursery-cross), which none of the
    three lemmas reads. A factored member's cell at a composite path
    [(K,j).π''] with [π''] nonempty is not reached ([St5]'s [Tree] field
    is a [Leaf]). [FD] is empty throughout. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.Dynamic Results.ChainWalk
  Results.DCStep Results.ReadAddress Results.CtorAdvanceRead Results.ReadySurvivor Results.ReadyNursery
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.CoverDatacon.

(** lem:ctor-advance-read's conclusion at a named member: [lc ∈ C_J], in
    [J]'s input [U], not in its output [U'], with read set [X] over the
    original store [S] holding [ρ[n]], which is written in [S]. *)
Definition exrd_read (Θ : Theta) (S : Store) (M : MEnv) (CJ : Loc → Prop) (U U' : LocSet) (lc : Loc)
    (X : gset Addr) (ρ : Pos) (n : nat) : Prop :=
  CJ lc ∧ lc ∈ U ∧ lc ∉ U' ∧ MemberReads DD Θ S M lc X ∧ MkAddr ρ n ∈ X ∧ n ∈ written_at S ρ.

Lemma exrd_eps_Tree : PathOf DD Tree [].
Proof. apply paths_Tree. by left. Qed.

(** ** 1. The nullary [Leaf Lc3^ρ] at [tBz]'s [[0]], [ρ = R_o.(MkBox,1)] *)

Lemma exrd_lc2_UB0 : lc2 ∈ UB0.
Proof. unfold UB0. set_solver. Qed.

Lemma exrd_lc2_UBz : lc2 ∈ UBz.
Proof. unfold UBz. set_solver. Qed.

Lemma exrd_lc1_NBz : lc1 ∈ NBz.
Proof. unfold NBz. set_solver. Qed.

Lemma exrd_lout_NBz : lout ∈ NBz.
Proof. unfold NBz. set_solver. Qed.

Lemma exrd_end4_lc2 : EndOf DD Θh St4 M4 lc2 (cTree 2 1).
Proof. exists (cTree 1 1), Tree. split_and!; [exact M4_res_lc2|tyat|exact vwf_lc2]. Qed.

(** lem:ctor-advance-read at the [Leaf] (source-theorem application): the
    intervals, and no eligible index: the theorem's member would be in
    [C_J = ∅]. *)
Example exrd_leaf_advance :
  (∀ fc, VWF DD S4'' ρB (cTree 2 1) Tree fc → fc = cTree 3 1) ∧
  root_at (cTree 2 1) [] = Some 2 ∧ root_at (cTree 3 1) [] = Some 3 ∧
  root_at (cTree 2 1) [κN1] = Some 1 ∧ root_at (cTree 3 1) [κN1] = Some 1 ∧
  (∀ τ' f πx n k1 k2, VWF DD S4'' ρB (cTree 2 1) τ' f → TyAt DD Θh ρB τ' → PathOf DD τ' πx →
     root_at (cTree 2 1) πx = Some k1 → root_at f πx = Some k2 → k1 ≤ n → n < k2 → (πx = [] → n ≠ 2) → False).
Proof.
  split_and!; [|reflexivity..|].
  - intros fc Hfc. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ leaf4_valid) Hfc leaf4_vwf).
  - intros τ' f πx n k1 k2 Hv HT Hπ H1 H2 Hn1 Hn2 Hne.
    destruct (lem_ctor_advance_read (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl St4 M4 M4_wf
      creal_St4 nursery_St4 walk4 [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz HJ4 eq_refl
      ltac:(reflexivity) eq_refl eq_refl DD_wf wlog4 2 CF4 M4_res_lc3 τ' f πx n k1 k2 Hv HT Hπ H1 H2 Hn1 Hn2 Hne)
      as (lc & _ & _ & _ & _ & HCJ & _).
    exact (excd_leaf_notKJ lc HCJ).
Qed.

(** [car_nullary] and [car_empty_path] at the [Leaf] (component tests). *)
Example exrd_leaf_nullary :
  (∀ τ' f πx n k1 k2, VWF DD S4'' ρB (cTree 2 1) τ' f → TyAt DD Θh ρB τ' → PathOf DD τ' πx →
     root_at (cTree 2 1) πx = Some k1 → root_at f πx = Some k2 → k1 ≤ n → n < k2 → πx = [] ∧ n = 2) ∧
  root_at (cTree 2 1) [] = Some 2 ∧ 2 ∈ written_at S4'' ρB ∧ 2 ∉ written_at St4 ρB ∧
  MkAddr ρB 2 ∉ Store.addrs St4 ∧ root_cell (tleaf ρB 2 1) = MkAddr ρB 2 ∧ MkAddr ρB 2 ∈ reads (tleaf ρB 2 1) ∧
  (∀ lc X, dc_consumed Leaf lc3 0 [] lc → MemberReads DD Θh St4 M4 lc X → MkAddr ρB 2 ∉ X).
Proof.
  destruct (car_empty_path (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl St4 M4 M4_wf
    creal_St4 nursery_St4 walk4 [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz HJ4 eq_refl
    ltac:(reflexivity) eq_refl eq_refl wlog4 2 CF4 M4_res_lc3 Tree (cTree 3 1) leaf4_vwf)
    as (Hr & Hw & Hun & Hfr & (tv & Hv & Hk & Hroot & Hin) & Hnone).
  destruct (lem_vwf_fun_functional S4'' ρB (CMk 2 CF4) Tree (cTree 3 1) (cTree 3 1) tv (tleaf ρB 2 1) DD_wf
    (Valid_WO _ _ leaf4_valid) Hv Hk leaf4_valid eq_refl) as [_ ->].
  split_and!; [|exact Hr|exact Hw|exact Hun|exact Hfr|exact Hroot|exact Hin|exact Hnone].
  intros τ' f πx n k1 k2 Hv' HT Hπ H1 H2 Hn1 Hn2.
  exact (car_nullary (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl St4 M4 M4_wf
    creal_St4 nursery_St4 walk4 [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz HJ4 eq_refl
    ltac:(reflexivity) eq_refl eq_refl DD_wf wlog4 2 CF4 M4_res_lc3 τ' f πx n k1 k2 eq_refl Hv' HT Hπ H1 H2 Hn1 Hn2).
Qed.

(** lem:ready-survivor at the [Leaf] (source-theorem application): the
    retained [Lc2^ρ] at the destination's position. *)
Example exrd_leaf_survivor :
  MRes DD Θh M4 lc3 (cTree 2 1) ∧ cur_idx (cTree 2 1) = 2 ∧
  loc_pos lc2 = ρB ∧ lc2 ∈ UB0 ∧ lc2 ∈ UBz ∧
  MRes DD Θh M4 lc2 (cTree 1 1) ∧ VWF DD St4 ρB (cTree 1 1) Tree (cTree 2 1) ∧
  EndOf DD Θh St4 M4 lc2 (cTree 2 1) ∧ (∀ ce, EndOf DD Θh St4 M4 lc2 ce → ce = cTree 2 1) ∧
  (* the end's root index [2] against [d = 2]: no strict room *)
  cur_idx (cTree 2 1) ≤ 2 ∧ ¬ cur_idx (cTree 2 1) < 2 ∧
  (∀ c ce, MRes DD Θh M4 lc3 c → EndOf DD Θh St4 M4 lc2 ce → cur_idx ce ≤ cur_idx c).
Proof.
  destruct storewf4 as (_ & Hcr & _ & Hnur & Hwalk & _ & Hdis & _ & _ & _ & _ & _ & Hmf & _).
  destruct (lem_ready_survivor (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe St4 M4 [0] [] [] [] Θh GB0 ΩB0
    Leaf lc3 [] (MkLTy Tree lc3) ΩBz lc2 DD_wf wlog4 valid_tBz eq_refl AOfSort_AB0 M4_wf Hcr Hnur Hwalk Hdis Hmf
    HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl eq_refl exrd_lc2_UB0 exrd_lc2_UBz)
    as (i & CF & cu & τu & eu & Hc & _ & Hcu & HTu & Hvu & He & Heu & Hb & Hall).
  pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3) as Hi. injection Hi as -> ->.
  pose proof (MRes_functional _ _ _ _ M4_unique Hcu M4_res_lc2) as ->.
  assert (τu = Tree) as -> by (eapply TyAt_functional; [exact HTu|tyat]).
  assert (eu = cTree 2 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo Hvu vwf_lc2).
  split_and!; [exact M4_res_lc3|reflexivity|reflexivity|exact exrd_lc2_UB0|exact exrd_lc2_UBz|exact M4_res_lc2
    |exact Hvu|exact He|exact Heu|exact Hb|cbn; lia|exact Hall].
Qed.

(** lem:ready-nursery at the [Leaf] (source-theorem application): the
    surviving pending [Lc1^ρ] and [L_o^ρ] at the destination's position. *)
Example exrd_leaf_nursery :
  MRes DD Θh M4 lc3 (cTree 2 1) ∧
  loc_pos lc1 = ρB ∧ lc1 ∈ NBz ∧ lc1 ∈ NB0 ∧ MRes DD Θh M4 lc1 (cTree 0 1) ∧
  0 ∉ written_at St4 ρB ∧ cur_idx (cTree 0 1) ≤ 2 ∧
  (* strict room: [0 < 2 = d] *)
  cur_idx (cTree 0 1) < 2 ∧
  (∀ c c', MRes DD Θh M4 lc3 c → MRes DD Θh M4 lc1 c' → cur_idx c' ≤ cur_idx c) ∧
  loc_pos lout = ρB ∧ lout ∈ NBz ∧ lout ∈ NB0 ∧ MRes DD Θh M4 lout (cTree 0 0) ∧ cur_idx (cTree 0 0) < 2 ∧
  (∀ c c', MRes DD Θh M4 lc3 c → MRes DD Θh M4 lout c' → cur_idx c' ≤ cur_idx c).
Proof.
  destruct storewf4 as (_ & Hcr & _ & Hnur & Hwalk & _ & Hdis & _ & Hemax & _ & _ & _ & Hmf & _).
  destruct (lem_ready_nursery (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe St4 M4 [0] [] [] [] Θh GB0 ΩB0
    Leaf lc3 [] (MkLTy Tree lc3) ΩBz lc1 DD_wf wlog4 valid_tBz eq_refl AOfSort_AB0 M4_wf Hcr Hnur Hwalk Hdis Hmf
    Hemax HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl eq_refl exrd_lc1_NBz)
    as (HN1 & i & CF & cx & Hc & _ & Hcx & _ & Hun & Hb & Hall1).
  pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3) as Hi. injection Hi as -> ->.
  pose proof (MRes_functional _ _ _ _ M4_unique Hcx M4_res_lc1) as ->.
  destruct (lem_ready_nursery (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe St4 M4 [0] [] [] [] Θh GB0 ΩB0
    Leaf lc3 [] (MkLTy Tree lc3) ΩBz lout DD_wf wlog4 valid_tBz eq_refl AOfSort_AB0 M4_wf Hcr Hnur Hwalk Hdis Hmf
    Hemax HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl eq_refl exrd_lout_NBz)
    as (HN2 & i' & CF' & cx' & Hc' & _ & Hcx' & _ & _ & Hb' & Hall2).
  pose proof (MRes_functional _ _ _ _ M4_unique Hcx' M4_res_lout) as ->.
  split_and!; [exact M4_res_lc3|reflexivity|exact exrd_lc1_NBz|exact HN1|exact M4_res_lc1|exact Hun|exact Hb
    |cbn; lia|exact Hall1|reflexivity|exact exrd_lout_NBz|exact HN2|exact M4_res_lout|cbn; lia|exact Hall2].
Qed.

(** Both readiness lemmas in Lean's form, at the one-node [tBleaf]
    (root-form applications), read at [M(Lc3^ρ) = ⟨2⟩(⟨1⟩)]. *)
Example exrd_leaf_roots :
  (∀ c ce, MRes DD Θh M4 lc3 c → EndOf DD Θh St4 M4 lc2 ce → cur_idx ce ≤ cur_idx c) ∧
  cur_idx (cTree 2 1) ≤ cur_idx (cTree 2 1) ∧
  (∀ c c', MRes DD Θh M4 lc3 c → MRes DD Θh M4 lc1 c' → cur_idx c' ≤ cur_idx c) ∧
  cur_idx (cTree 0 1) ≤ cur_idx (cTree 2 1).
Proof.
  destruct storewf4 as (_ & Hcr & _ & Hnur & Hwalk & _ & Hdis & _ & Hemax & _ & _ & _ & Hmf & _).
  pose proof (lem_ready_survivor_root (DD := DD) (FD := []) tBleaf Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 Leaf lc3 []
    (MkLTy Tree lc3) ΩBz St4 M4 lc2 valid_tBleaf eq_refl DD_wf M4_wf wlog4 Hcr Hnur Hwalk Hdis Hmf eq_refl
    exrd_lc2_UB0 exrd_lc2_UBz) as Hs.
  pose proof (lem_ready_nursery_root (DD := DD) (FD := []) tBleaf Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 Leaf lc3 []
    (MkLTy Tree lc3) ΩBz St4 M4 lc1 valid_tBleaf eq_refl DD_wf M4_wf wlog4 Hcr Hnur Hwalk Hemax eq_refl
    exrd_lc1_NBz) as Hn.
  split_and!; [exact Hs|exact (Hs _ _ M4_res_lc3 exrd_end4_lc2)|exact Hn|exact (Hn _ _ M4_res_lc3 M4_res_lc1)].
Qed.

(** [lem_ready_survivor_p0] and [rs_entry_m0_p0] at the [Leaf] (component
    tests): at [p = 0] the bound at [Lc2^ρ] needs neither
    swf:claims-disjoint nor [Lc2^ρ ∈ U']; at [m = p = 0] the entry at [ρ]
    is the destination. *)
Example exrd_leaf_components :
  (∀ c ce, MRes DD Θh M4 lc3 c → EndOf DD Θh St4 M4 lc2 ce → cur_idx ce ≤ cur_idx c) ∧
  ObsAt DD Θh AB0 ρB (OLoc lc3).
Proof.
  destruct storewf4 as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & _ & _ & _ & _ & Hmf & _).
  split.
  - exact (lem_ready_survivor_p0 (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl St4 M4 M4_wf
      Hcr Hnur Hwalk [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz HJ4 eq_refl ltac:(reflexivity)
      eq_refl eq_refl DD_wf wlog4 Hmf lc2 eq_refl eq_refl exrd_lc2_UB0).
  - exact (rs_entry_m0_p0 (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl St4 M4 Hnur
      [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl
      eq_refl eq_refl).
Qed.

(** ** 2. The [MkBox] at [tcB]'s [[1;0]]: two factored fields *)

Definition exrd_CJ5 : Loc → Prop := dc_consumed MkBox lo0 2 [].

(** The members of [U = {L_o^{R_o.(MkBox,2)}, L_o^ρ}] and their read sets
    over [St5]. *)
Lemma exrd_pin5 lc X a : lc ∈ UBm → MemberReads DD Θh St5 M5 lc X → a ∈ X →
  (lc = lpB ∧ X = {[MkAddr pRB2 0]} ∧ a = MkAddr pRB2 0) ∨ (lc = lout ∧ X = {[MkAddr ρB 0]} ∧ a = MkAddr ρB 0).
Proof.
  intros HU HX Ha. unfold UBm in HU. rewrite elem_of_union, !elem_of_singleton in HU.
  destruct HU as [Hl|Hl]; subst lc.
  - left. pose proof (MemberReads_functional _ _ _ _ _ DD_wf M5_unique HX excd_reads5_lpB) as ->.
    apply elem_of_singleton in Ha. split_and!; done.
  - right. pose proof (MemberReads_functional _ _ _ _ _ DD_wf M5_unique HX excd_reads5_lout) as ->.
    apply elem_of_singleton in Ha. split_and!; done.
Qed.

(** lem:ctor-advance-read at the [MkBox], read at a named member. *)
Lemma exrd_box_car πx n k1 k2 lc0 X0 :
  PathOf DD Box πx → root_at (cBox 0 0 0 0) πx = Some k1 → root_at (cBox 1 1 0 1) πx = Some k2 → k1 ≤ n →
  n < k2 → (πx = [] → n ≠ 0) →
  (∀ lc X, lc ∈ UBm → MemberReads DD Θh St5 M5 lc X → MkAddr (pos_extend pR0 πx) n ∈ X → lc = lc0 ∧ X = X0) →
  exrd_read Θh St5 M5 exrd_CJ5 UBm {[lo0]} lc0 X0 (pos_extend pR0 πx) n.
Proof.
  intros Hπ H1 H2 Hn1 Hn2 Hne Hpin.
  destruct (lem_ctor_advance_read (DD := DD) (FD := []) tcB Θh GB ΩBf2 ecB tBx ΩBe valid_tcB eq_refl St5 M5 M5_wf
    creal_St5 nursery_St5 walk5 [1; 0] [Tree; P] [L1x; L2x] [] Θh GJ5 ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB] tBx ΩBe
    HJ5 eq_refl ltac:(reflexivity) eq_refl eq_refl DD_wf wlog5 0 CF5 M5_res_lo0 Box (cBox 1 1 0 1) πx n k1 k2
    box5_vwf ltac:(tyat) Hπ H1 H2 Hn1 Hn2 Hne)
    as (lc & clc & τlc & elc & tlc & HCJ & HU & HU' & _ & _ & _ & _ & Hin & _ & HX & _ & Hw).
  destruct (Hpin lc (reads tlc) HU HX Hin) as [-> HX0]. rewrite HX0 in HX, Hin.
  split_and!; assumption.
Qed.

(** lem:ctor-advance-read at the [MkBox] (source-theorem application):
    each factored field's old cell, at a nonempty path, is read over [St5]
    by that consumed field. *)
Example exrd_box_advance :
  root_at (cBox 0 0 0 0) [κB1] = Some 0 ∧ root_at (cBox 1 1 0 1) [κB1] = Some 1 ∧
  root_at (cBox 0 0 0 0) [κB2] = Some 0 ∧ root_at (cBox 1 1 0 1) [κB2] = Some 1 ∧
  root_at (cBox 0 0 0 0) [κB1; κN1] = Some 0 ∧ root_at (cBox 1 1 0 1) [κB1; κN1] = Some 0 ∧
  root_at (cBox 0 0 0 0) [] = Some 0 ∧ root_at (cBox 1 1 0 1) [] = Some 1 ∧
  exrd_read Θh St5 M5 exrd_CJ5 UBm {[lo0]} lout {[MkAddr ρB 0]} ρB 0 ∧
  exrd_read Θh St5 M5 exrd_CJ5 UBm {[lo0]} lpB {[MkAddr pRB2 0]} pRB2 0.
Proof.
  split_and!; [reflexivity..| |].
  - apply (exrd_box_car [κB1] 0 0 1 lout {[MkAddr ρB 0]});
      [apply PathOf_Box_B1|reflexivity|reflexivity|lia|lia|intros Hx; discriminate Hx|].
    intros lc X HU HX Ha. destruct (exrd_pin5 lc X _ HU HX Ha) as [(_ & _ & Ha')|(-> & -> & _)]; [|done].
    cbn in Ha'. discriminate Ha'.
  - apply (exrd_box_car [κB2] 0 0 1 lpB {[MkAddr pRB2 0]});
      [apply paths_Box; tauto|reflexivity|reflexivity|lia|lia|intros Hx; discriminate Hx|].
    intros lc X HU HX Ha. destruct (exrd_pin5 lc X _ HU HX Ha) as [(-> & -> & _)|(_ & _ & Ha')]; [done|].
    cbn in Ha'. discriminate Ha'.
Qed.

(** [lem_ctor_advance_read_p0] at the [MkBox] (component test, [p = 0]):
    the reading member of [ρ[0]] is the factored one at [jj = 1]. *)
Example exrd_box_p0 :
  ∃ jj X, 1 ≤ jj ∧ jj ≤ 2 ∧ MemberReads DD Θh St5 M5 (MkLoc Lo (pos_extend pR0 [MkKey MkBox jj])) X ∧
    MkAddr ρB 0 ∈ X ∧ jj = 1 ∧ X = {[MkAddr ρB 0]}.
Proof.
  destruct (lem_ctor_advance_read_p0 (DD := DD) (FD := []) tcB Θh GB ΩBf2 ecB tBx ΩBe valid_tcB eq_refl St5 M5
    M5_wf creal_St5 nursery_St5 walk5 [1; 0] [Tree; P] [L1x; L2x] [] Θh GJ5 ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB]
    tBx ΩBe HJ5 eq_refl ltac:(reflexivity) eq_refl eq_refl DD_wf wlog5 0 CF5 M5_res_lo0 Box (cBox 1 1 0 1) [κB1] 0 0 1
    eq_refl box5_vwf ltac:(tyat) PathOf_Box_B1 eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(intros Hx; discriminate Hx))
    as (jj & X & H1 & H2 & HX & Hin).
  change (num_factored [Tree; P] (lty_ty tBx)) with 2 in H2.
  assert (jj = 1 ∨ jj = 2) as [->| ->] by lia.
  - pose proof (MemberReads_functional _ _ _ _ _ DD_wf M5_unique HX excd_reads5_lout) as ->.
    exists 1, {[MkAddr ρB 0]}. split_and!; [lia|lia|exact HX|exact Hin|done|done].
  - exfalso. pose proof (MemberReads_functional _ _ _ _ _ DD_wf M5_unique HX excd_reads5_lpB) as ->.
    apply elem_of_singleton in Hin. cbn in Hin. discriminate Hin.
Qed.

(** Readiness at the [MkBox] is vacuous (predicate-only): no member of [U]
    is at the destination's position [R_o], and [N' = ∅]. *)
Example exrd_box_ready_vacuous :
  (∀ lu, loc_pos lu = pR0 → lu ∈ UBm → False) ∧ ac_N ΩBe = ∅ ∧ ac_U ΩBe = {[lo0]}.
Proof.
  split_and!; [|reflexivity|reflexivity].
  intros lu Hp HU. unfold UBm in HU. rewrite elem_of_union, !elem_of_singleton in HU.
  destruct HU as [->| ->]; discriminate Hp.
Qed.

(** ** 3. The mixed [Node] at [t8]'s root *)

Definition exrd_CJ8 : Loc → Prop := dc_consumed Node (lr Lb) 1 [L2; L3].
Notation exrd_X2 := ({[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]} : gset Addr).

Lemma exrd_walk8 : ClaimsWalk DD Θh St8 M8 U6.
Proof. exact (proj1 walk_cover_order8). Qed.

(** The members of [U = {L^{R.(Node,1)}, L2^R, L3^R}] and their read sets
    over [St8]. *)
Lemma exrd_pin8 lc X a : lc ∈ U6 → MemberReads DD Θh St8 M8 lc X → a ∈ X →
  (lc = lf ∧ X = {[MkAddr pRN 0]} ∧ a = MkAddr pRN 0) ∨
  (lc = lr L2 ∧ X = exrd_X2 ∧ (a = MkAddr pR 1 ∨ a = MkAddr pRN 1 ∨ a = MkAddr pR 2 ∨ a = MkAddr pR 3)) ∨
  (lc = lr L3 ∧ X = {[MkAddr pR 4]} ∧ a = MkAddr pR 4).
Proof.
  intros HU HX Ha. unfold U6 in HU. rewrite !elem_of_union, !elem_of_singleton in HU.
  destruct HU as [[Hl|Hl]|Hl]; subst lc.
  - left. pose proof (MemberReads_functional _ _ _ _ _ DD_wf M8_unique HX excd_reads8_lf) as ->.
    apply elem_of_singleton in Ha. split_and!; done.
  - right; left. pose proof (MemberReads_functional _ _ _ _ _ DD_wf M8_unique HX excd_reads8_L2) as ->.
    rewrite !elem_of_union, !elem_of_singleton in Ha. split_and!; [done|done|tauto].
  - right; right. pose proof (MemberReads_functional _ _ _ _ _ DD_wf M8_unique HX excd_reads8_L3) as ->.
    apply elem_of_singleton in Ha. split_and!; done.
Qed.

(** lem:ctor-advance-read at the [Node], read at a named member. *)
Lemma exrd_node_car πx n k1 k2 lc0 X0 :
  PathOf DD Tree πx → root_at (cTree 0 0) πx = Some k1 → root_at (cTree 5 2) πx = Some k2 → k1 ≤ n →
  n < k2 → (πx = [] → n ≠ 0) →
  (∀ lc X, lc ∈ U6 → MemberReads DD Θh St8 M8 lc X → MkAddr (pos_extend pR πx) n ∈ X → lc = lc0 ∧ X = X0) →
  exrd_read Θh St8 M8 exrd_CJ8 U6 {[lr Lb]} lc0 X0 (pos_extend pR πx) n.
Proof.
  intros Hπ H1 H2 Hn1 Hn2 Hne Hpin.
  destruct (lem_ctor_advance_read (DD := DD) (FD := []) t8 Θh G8 Ω6 e8 tT Ωf valid_t8 eq_refl St8 M8 M8_wf
    creal8 nursery8 exrd_walk8 [] [P; Tree; Tree] [L1] [L2; L3] Θh G8 Ω6 Node (lr Lb)
    [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf HJ8 eq_refl ltac:(reflexivity) eq_refl eq_refl DD_wf wlog8 0 CF8
    M8_res_Lb Tree (cTree 5 2) πx n k1 k2 node8_vwf ltac:(tyat) Hπ H1 H2 Hn1 Hn2 Hne)
    as (lc & clc & τlc & elc & tlc & HCJ & HU & HU' & _ & _ & _ & _ & Hin & _ & HX & _ & Hw).
  destruct (Hpin lc (reads tlc) HU HX Hin) as [-> HX0]. rewrite HX0 in HX, Hin.
  split_and!; assumption.
Qed.

(** lem:ctor-advance-read at the [Node] (source-theorem application):
    root-path cells read by the self-recursive members, distinct from the
    new root [R[0]]; at [(Node,1)] the factored payload's cell and the
    nested [Node]'s payload cell. *)
Example exrd_node_advance :
  root_at (cTree 0 0) [] = Some 0 ∧ root_at (cTree 5 2) [] = Some 5 ∧
  root_at (cTree 0 0) [κN1] = Some 0 ∧ root_at (cTree 5 2) [κN1] = Some 2 ∧
  exrd_read Θh St8 M8 exrd_CJ8 U6 {[lr Lb]} (lr L2) exrd_X2 pR 2 ∧ MkAddr pR 2 ≠ MkAddr pR 0 ∧
  exrd_read Θh St8 M8 exrd_CJ8 U6 {[lr Lb]} (lr L3) {[MkAddr pR 4]} pR 4 ∧ MkAddr pR 4 ≠ MkAddr pR 0 ∧
  exrd_read Θh St8 M8 exrd_CJ8 U6 {[lr Lb]} lf {[MkAddr pRN 0]} pRN 0 ∧
  exrd_read Θh St8 M8 exrd_CJ8 U6 {[lr Lb]} (lr L2) exrd_X2 pRN 1.
Proof.
  split_and!; [reflexivity..| | | | | |].
  - apply (exrd_node_car [] 2 0 5 (lr L2) exrd_X2);
      [exact exrd_eps_Tree|reflexivity|reflexivity|lia|lia|intros _; lia|].
    intros lc X HU HX Ha. destruct (exrd_pin8 lc X _ HU HX Ha) as [(_ & _ & Ha')|[(-> & -> & _)|(_ & _ & Ha')]].
    + cbn in Ha'. discriminate Ha'.
    + done.
    + cbn in Ha'. discriminate Ha'.
  - intros Hx. discriminate Hx.
  - apply (exrd_node_car [] 4 0 5 (lr L3) {[MkAddr pR 4]});
      [exact exrd_eps_Tree|reflexivity|reflexivity|lia|lia|intros _; lia|].
    intros lc X HU HX Ha. destruct (exrd_pin8 lc X _ HU HX Ha) as [(_ & _ & Ha')|[(_ & _ & Ha')|(-> & -> & _)]].
    + cbn in Ha'. discriminate Ha'.
    + cbn in Ha'. destruct Ha' as [Ha'|[Ha'|[Ha'|Ha']]]; discriminate Ha'.
    + done.
  - intros Hx. discriminate Hx.
  - apply (exrd_node_car [κN1] 0 0 2 lf {[MkAddr pRN 0]});
      [exact PathOf_Tree_N1|reflexivity|reflexivity|lia|lia|intros Hx; discriminate Hx|].
    intros lc X HU HX Ha. destruct (exrd_pin8 lc X _ HU HX Ha) as [(-> & -> & _)|[(_ & _ & Ha')|(_ & _ & Ha')]].
    + done.
    + cbn in Ha'. destruct Ha' as [Ha'|[Ha'|[Ha'|Ha']]]; discriminate Ha'.
    + cbn in Ha'. discriminate Ha'.
  - apply (exrd_node_car [κN1] 1 0 2 (lr L2) exrd_X2);
      [exact PathOf_Tree_N1|reflexivity|reflexivity|lia|lia|intros Hx; discriminate Hx|].
    intros lc X HU HX Ha. destruct (exrd_pin8 lc X _ HU HX Ha) as [(_ & _ & Ha')|[(-> & -> & _)|(_ & _ & Ha')]].
    + cbn in Ha'. discriminate Ha'.
    + done.
    + cbn in Ha'. discriminate Ha'.
Qed.

(** [car_empty_path] at the [Node] (component test): the new root cell. *)
Example exrd_node_new_root :
  root_at (cTree 0 0) [] = Some 0 ∧ 0 ∈ written_at S8'' pR ∧ 0 ∉ written_at St8 pR ∧
  root_cell node8 = MkAddr pR 0 ∧ MkAddr pR 0 ∈ reads node8 ∧
  (∀ lc X, exrd_CJ8 lc → MemberReads DD Θh St8 M8 lc X → MkAddr pR 0 ∉ X).
Proof.
  destruct (car_empty_path (DD := DD) (FD := []) t8 Θh G8 Ω6 e8 tT Ωf valid_t8 eq_refl St8 M8 M8_wf
    creal8 nursery8 exrd_walk8 [] [P; Tree; Tree] [L1] [L2; L3] Θh G8 Ω6 Node (lr Lb)
    [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf HJ8 eq_refl ltac:(reflexivity) eq_refl eq_refl wlog8 0 CF8
    M8_res_Lb Tree (cTree 5 2) node8_vwf) as (Hr & Hw & Hun & _ & (tv & Hv & Hk & Hroot & Hin) & Hnone).
  destruct (lem_vwf_fun_functional S8'' pR (CMk 0 CF8) Tree (cTree 5 2) (cTree 5 2) tv node8 DD_wf
    (Valid_WO _ _ node8_valid) Hv Hk node8_valid eq_refl) as [_ ->].
  split_and!; [exact Hr|exact Hw|exact Hun|exact Hroot|exact Hin|exact Hnone].
Qed.

(** lem:ctor-advance-read in Lean's form at the one-node [t8] (root-form
    application): the rule data are existential, so the members are
    pinned through [C_J ⊆ U]. *)
Example exrd_node_advance_root :
  ∃ τs Ls',
    dc_consumed Node (lr Lb) (num_factored τs Tree) Ls' (lr L3) ∧
    MemberReads DD Θh St8 M8 (lr L3) {[MkAddr pR 4]} ∧ 4 ∈ written_at St8 pR ∧
    dc_consumed Node (lr Lb) (num_factored τs Tree) Ls' (lr L2) ∧
    MemberReads DD Θh St8 M8 (lr L2) exrd_X2 ∧ MkAddr pRN 1 ∈ exrd_X2 ∧ 1 ∈ written_at St8 pRN.
Proof.
  destruct (lem_ctor_advance_read_root (DD := DD) (FD := []) t8 Θh G8 Ω6 Node (lr Lb)
    [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf St8 M8 0 CF8 valid_t8 eq_refl DD_wf M8_wf wlog8 creal8 nursery8
    exrd_walk8 M8_res_Lb) as (τs & Ls' & _ & HCU & _ & Hall).
  exists τs, Ls'.
  destruct (Hall Tree (cTree 5 2) [] 4 0 5 node8_vwf ltac:(tyat) exrd_eps_Tree eq_refl eq_refl ltac:(lia)
    ltac:(lia) ltac:(intros _; lia)) as (lc & X & HCJ & HX & Hin & Hw).
  destruct (exrd_pin8 lc X _ (HCU lc HCJ) HX Hin) as [(_ & _ & Ha')|[(_ & _ & Ha')|(-> & -> & _)]];
    [cbn in Ha'; discriminate Ha'|cbn in Ha'; destruct Ha' as [Ha'|[Ha'|[Ha'|Ha']]]; discriminate Ha'|].
  destruct (Hall Tree (cTree 5 2) [κN1] 1 0 2 node8_vwf ltac:(tyat) PathOf_Tree_N1 eq_refl eq_refl ltac:(lia)
    ltac:(lia) ltac:(intros Hx; discriminate Hx)) as (lc' & X' & HCJ' & HX' & Hin' & Hw').
  destruct (exrd_pin8 lc' X' _ (HCU lc' HCJ') HX' Hin') as [(_ & _ & Ha')|[(-> & -> & _)|(_ & _ & Ha')]];
    [cbn in Ha'; discriminate Ha'| |cbn in Ha'; discriminate Ha'].
  split_and!; assumption.
Qed.

(** Readiness at the [Node] is vacuous (predicate-only): [L2^R] and [L3^R]
    are at [R] but consumed, [U' = {L^R}] holds only the destination, and
    [N' = ∅]. *)
Example exrd_node_ready_vacuous :
  (∀ lu, loc_pos lu = pR → lu ∈ U6 → lu ∈ ac_U Ωf → False) ∧ ac_N Ωf = ∅ ∧
  loc_pos (lr L2) = pR ∧ loc_pos (lr L3) = pR.
Proof.
  split_and!; [|reflexivity|reflexivity|reflexivity].
  intros lu _ HU HU'. cbn [ac_U Ωf] in HU'. apply elem_of_singleton in HU' as ->.
  unfold U6 in HU. rewrite !elem_of_union, !elem_of_singleton in HU.
  destruct HU as [[H|H]|H]; discriminate H.
Qed.

(** [rn_bound] at the [Node] (component test, the [p > 0] branch): the
    pending input member [L1^R] at [R], subtracted from [N'], has root
    index [0 ≤ 0 = d]. *)
Example exrd_node_rn_bound :
  length [P; Tree; Tree] - num_factored [P; Tree; Tree] Tree = 2 ∧
  lr L1 ∈ N4 ∧ lr L1 ∉ ac_N Ωf ∧ MRes DD Θh M8 (lr L1) (cTree 0 1) ∧ cur_idx (cTree 0 1) ≤ 0 ∧
  cur_idx (cTree 0 1) = cur_idx (cTree 0 0).
Proof.
  assert (HN : lr L1 ∈ N4) by (unfold N4; set_solver).
  split_and!; [reflexivity|exact HN|apply not_elem_of_empty|exact M8_res_L1| |reflexivity].
  exact (rn_bound (DD := DD) (FD := []) t8 Θh G8 Ω6 e8 tT Ωf valid_t8 eq_refl St8 M8 M8_wf creal8 nursery8
    exrd_walk8 [] [P; Tree; Tree] [L1] [L2; L3] Θh G8 Ω6 Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf
    HJ8 eq_refl ltac:(reflexivity) eq_refl eq_refl DD_wf wlog8 entrymax8 0 CF8 (lr L1) (cTree 0 1) M8_res_Lb eq_refl
    HN M8_res_L1).
Qed.

(** ** 4. [Succ L^{R_v} [Lc^{R_v}]]: purely self-recursive, one child, with a retained value before it

    At [R_v : Nat]: [L0^{R_v}] is a written [Zero] at [R_v[0]]; the
    destination [Ld^{R_v} = after(Nat@L0^{R_v})] is pending at [⟨1⟩]; the
    child [Lc^{R_v} = advanceTags(Ld^{R_v}, Succ)] is a written [Zero] at
    [R_v[2]]. [Succ Ld [Lc]] consumes [Lc] and retains [L0]:
    [N = {Ld}], [U = {L0, Lc}], [N' = ∅], [U' = {L0, Ld}], [m = 0],
    [p = 1]. The clauses proved at this state are those the three lemmas
    read: [MWF], swf:constraints, swf:nursery, swf:claims-walk,
    swf:claims-disjoint, swf:member-front, swf:entry-max, the sort of
    [A], the write log; the other [StoreWF] clauses are not proved. *)

Notation Rv := (MkRegion 160).
Notation Lv0 := (MkAtom 160).
Notation Lvd := (MkAtom 161).
Notation Lvc := (MkAtom 162).
Notation pv := (MkPos Rv []).
Notation lv0 := (MkLoc Lv0 pv).
Notation lvd := (MkLoc Lvd pv).
Notation lvc := (MkLoc Lvc pv).

Definition exrd_Θv : Theta := {[Rv := Nat]}.
Definition exrd_Cv : CEnv := {[lvd := LAfter (MkLTy Nat lv0); lvc := LAdvTags lvd Succ]}.
Definition exrd_Av : AEnv := {[Rv := Started (fam_const DD Nat Lvc)]}.
Definition exrd_Av' : AEnv := {[Rv := Started (fam_const DD Nat Lvd)]}.
Definition exrd_Nv : LocSet := {[lvd]}.
Definition exrd_Uv : LocSet := {[lv0; lvc]}.
Definition exrd_Uv' : LocSet := {[lv0; lvd]}.
Definition exrd_Gv : TyCtx := MkTyCtx ∅ exrd_Uv exrd_Cv.
Definition exrd_Ωv : AlCtx := MkAlCtx exrd_Av exrd_Nv exrd_Uv.
Definition exrd_Ωv' : AlCtx := MkAlCtx exrd_Av' ∅ exrd_Uv'.
Definition exrd_ev : Expr := EData Succ lvd [VLoc lvc].
Definition exrd_tv : LTy := MkLTy Nat lvd.
Definition exrd_jv (v : Val) (t : LTy) : EJ := MkEJ exrd_Θv exrd_Gv exrd_Ωv (EVal v) t exrd_Ωv.
Definition exrd_Dv : rtree TLabel :=
  RNode (MkTLabel (RData [Nat] [] [Lvc]) (JExp (MkEJ exrd_Θv exrd_Gv exrd_Ωv exrd_ev exrd_tv exrd_Ωv')))
    [leaf RConcLoc (exrd_jv (VLoc lvc) (MkLTy Nat lvc))].

Lemma exrd_valid_Dv : TValid DD [] exrd_Dv.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [Nat] Nat) with 0. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. lia.
    + intros _. exists Lvc, Lvd. split_and!; reflexivity.
    + intros k H1 H2. simpl in H2. lia.
    + unfold exrd_Nv. set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + intros jj a H1 H2. lia.
    + intros π' Lx' Hp Hne. exfalso. apply paths_Nat in Hp. exact (Hne Hp).
    + intros _. exists Lvc. split; [reflexivity|obs].
    + intros H. simpl in H. lia.
    + intros jj H1 H2. lia.
    + intros tt a Ha. destruct tt as [|tt]; simpl in Ha; simplify_eq. unfold exrd_Uv. set_solver.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. by apply fam_const_Some in Hf as [_ ?].
    + intros x. split; [set_solver|]. intros (Hx & Hne & _). unfold exrd_Nv in Hx.
      apply elem_of_singleton in Hx. done.
    + intros x. unfold exrd_Uv', exrd_Uv. rewrite !elem_of_union, !elem_of_singleton. split.
      * intros [->| ->]; [left|by right]. split_and!; [by left|intros; lia|].
        intros a Ha. apply elem_of_list_singleton in Ha as ->. discriminate.
      * intros [([->| ->] & _ & Hn)| ->]; [by left| |by right].
        exfalso. exact (Hn Lvc ltac:(by left) eq_refl).
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [Nat] (lty_ty exrd_tv) = 0) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; simplify_eq.
    split_and!; [|intros ?; lia|intros _; exists Lvc; split; [done|eprem]].
    apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold exrd_Uv; set_solver|tyat|reflexivity].
Qed.

Lemma exrd_HJv : label_at exrd_Dv [] =
  Some (MkTLabel (RData [Nat] [] [Lvc]) (JExp (MkEJ exrd_Θv exrd_Gv exrd_Ωv exrd_ev exrd_tv exrd_Ωv'))).
Proof. reflexivity. Qed.

(** The store: [R_v[0]] and [R_v[2]] hold [Zero]; [R_v[1]] is unwritten.
    The constructor's traversal over [S⁺ = S · (R_v[1], Succ)] is
    [succ_t R_v 1 (zero_t R_v 2)]. *)
Definition exrd_Sv : Store := [(MkAddr pv 0, Zero); (MkAddr pv 2, Zero)].
Definition exrd_Mv : MEnv := {[lv0 := CMk 0 ∅; lvd := CMk 1 ∅; lvc := CMk 2 ∅]}.
Definition exrd_Sv'' : Store := snoc exrd_Sv (MkAddr pv 1) Succ.
Definition exrd_succv : vtree := succ_t pv 1 (zero_t pv 2).

Ltac exrd_tagv := split; [by_decide|first [by exists 0|by exists 1|by exists 2]].

Lemma exrd_Sv_wo : WriteOnce exrd_Sv.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma exrd_Mv_lv0 : MRes DD exrd_Θv exrd_Mv lv0 (CMk 0 ∅).
Proof. apply (MRes_at _ _ _ _ _ Nat Nat); [reflexivity|reflexivity|constructor]. Qed.
Lemma exrd_Mv_lvd : MRes DD exrd_Θv exrd_Mv lvd (CMk 1 ∅).
Proof. apply (MRes_at _ _ _ _ _ Nat Nat); [reflexivity|reflexivity|constructor]. Qed.
Lemma exrd_Mv_lvc : MRes DD exrd_Θv exrd_Mv lvc (CMk 2 ∅).
Proof. apply (MRes_at _ _ _ _ _ Nat Nat); [reflexivity|reflexivity|constructor]. Qed.

Lemma exrd_Mv_unique : MAtomsUnique exrd_Mv.
Proof. atoms_unique exrd_Mv. Qed.

Lemma exrd_Mv_wf : MWF DD exrd_Θv exrd_Mv.
Proof.
  split; [|exact exrd_Mv_unique].
  intros l c Hl. unfold exrd_Mv in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|constructor|apply nat_IsCursor].
Qed.

Lemma exrd_wlogv : WLog (AllocPos DD exrd_Θv exrd_Mv) exrd_Sv.
Proof.
  apply (MS.wlog_root _ exrd_Mv Lvd Rv Nat (CMk 1 ∅)); [reflexivity|reflexivity|apply nat_IsCursor|by_decide
    |exact exrd_Sv_wo].
Qed.

Lemma exrd_TyAt_v : TyAt DD exrd_Θv pv Nat.
Proof. tyat. Qed.

Lemma exrd_vwf_lv0 : VWF DD exrd_Sv pv (CMk 0 ∅) Nat (CMk 1 ∅).
Proof. apply VWF_iff_tree. exists (zero_t pv 0). split; [apply zero_valid; exrd_tagv|reflexivity]. Qed.

Lemma exrd_vwf_lvc : VWF DD exrd_Sv pv (CMk 2 ∅) Nat (CMk 3 ∅).
Proof. apply VWF_iff_tree. exists (zero_t pv 2). split; [apply zero_valid; exrd_tagv|reflexivity]. Qed.

Lemma exrd_succv_valid : Valid DD exrd_Sv'' exrd_succv.
Proof. apply (succ_valid _ _ _ _ 3); [exrd_tagv|apply zero_valid; exrd_tagv|reflexivity]. Qed.

Lemma exrd_succv_vwf : VWF DD exrd_Sv'' pv (CMk 1 ∅) Nat (CMk 3 ∅).
Proof. apply VWF_iff_tree. exists exrd_succv. split; [exact exrd_succv_valid|reflexivity]. Qed.

Lemma exrd_crealv : CReal DD exrd_Θv exrd_Sv exrd_Cv exrd_Mv.
Proof.
  intros l le Hl. unfold exrd_Cv in Hl. map_cases Hl.
  - apply Realizes_After_iff. split; [done|]. exists (CMk 1 ∅), (CMk 0 ∅).
    split_and!; [exact exrd_Mv_lvd|exact exrd_Mv_lv0|exact exrd_vwf_lv0].
  - apply Realizes_Tags_iff. split; [done|]. exists (CMk 2 ∅), (CMk 1 ∅).
    split_and!; [exact exrd_Mv_lvc|exact exrd_Mv_lvd|reflexivity].
Qed.

Lemma exrd_nurseryv : Nursery DD exrd_Θv exrd_Sv exrd_Mv exrd_Nv.
Proof.
  intros l Hl. unfold exrd_Nv in Hl. apply elem_of_singleton in Hl as ->.
  exists (CMk 1 ∅). split; [exact exrd_Mv_lvd|rewrite written_at_spec; by_decide].
Qed.

Definition exrd_msv : list MS.mem :=
  [MS.Mem lv0 (CMk 0 ∅) Nat (CMk 1 ∅) (zero_t pv 0); MS.Mem lvc (CMk 2 ∅) Nat (CMk 3 ∅) (zero_t pv 2)].

Lemma exrd_msv_locs : MS.locs exrd_msv = exrd_Uv.
Proof. unfold MS.locs, exrd_Uv. simpl. set_solver. Qed.

Lemma exrd_msv_ok : Forall (MS.MemOK exrd_Θv exrd_Sv exrd_Mv) exrd_msv.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]].
  - split_and!; [exact exrd_Mv_lv0|tyat|apply zero_valid; exrd_tagv|reflexivity].
  - split_and!; [exact exrd_Mv_lvc|tyat|apply zero_valid; exrd_tagv|reflexivity].
Qed.

Lemma exrd_keysv l c : exrd_Mv !! l = Some c → pos_region (loc_pos l) = Rv.
Proof. intros Hl. unfold exrd_Mv in Hl. map_cases Hl; reflexivity. Qed.

Lemma exrd_walkv : ClaimsWalk DD exrd_Θv exrd_Sv exrd_Mv exrd_Uv.
Proof.
  rewrite <-exrd_msv_locs.
  destruct (MS.clauses_of_checks exrd_Θv exrd_Sv exrd_Mv exrd_msv exrd_Mv_wf exrd_msv_ok eq_refl _
    (λ ρ, MS.alloc_region exrd_Θv exrd_Mv Rv Nat ρ exrd_keysv eq_refl) eq_refl) as (? & _).
  done.
Qed.

Lemma exrd_disjointv : ClaimsDisjoint DD exrd_Θv exrd_Sv exrd_Mv exrd_Uv.
Proof.
  rewrite <-exrd_msv_locs.
  exact (MS.disjoint_of_checks exrd_Θv exrd_Sv exrd_Mv exrd_msv exrd_Mv_wf exrd_msv_ok eq_refl).
Qed.

Lemma exrd_obsv R π E : Observe DD exrd_Θv exrd_Av R π (OLoc E) → R = Rv ∧ π = [] ∧ E = lvc.
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]); unfold exrd_Av in HA.
  - apply lookup_singleton_Some in HA as [_ [=]].
  - apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold exrd_Θv in HΘ. rewrite lookup_singleton in HΘ. injection HΘ as <-.
    injection HE as ->. apply paths_Nat in Hp as ->. split_and!; [done|done|].
    compute in Hf. injection Hf as <-. reflexivity.
Qed.

Lemma exrd_endv_lv0 : EndOf DD exrd_Θv exrd_Sv exrd_Mv lv0 (CMk 1 ∅).
Proof. exists (CMk 0 ∅), Nat. split_and!; [exact exrd_Mv_lv0|exact exrd_TyAt_v|exact exrd_vwf_lv0]. Qed.

Lemma exrd_endv_lvc : EndOf DD exrd_Θv exrd_Sv exrd_Mv lvc (CMk 3 ∅).
Proof. exists (CMk 2 ∅), Nat. split_and!; [exact exrd_Mv_lvc|exact exrd_TyAt_v|exact exrd_vwf_lvc]. Qed.

Lemma exrd_frontv : Front DD exrd_Θv exrd_Sv exrd_Mv exrd_Nv lvc (CMk 3 ∅).
Proof.
  apply (Front_traversal _ _ _ _ (CMk 2 ∅) Nat); [|exact exrd_Mv_lvc|exact exrd_TyAt_v|exact exrd_vwf_lvc].
  unfold exrd_Nv. rewrite elem_of_singleton. discriminate.
Qed.

(** Every boundary of a member of [N ∪ U] has root index at most [3]. *)
Lemma exrd_boundv lx c : lx ∈ exrd_Nv ∪ exrd_Uv → MemBoundary DD exrd_Θv exrd_Sv exrd_Mv exrd_Nv exrd_Uv lx c →
  c = CMk 1 ∅ ∨ c = CMk 3 ∅.
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - unfold exrd_Nv in Hn. apply elem_of_singleton in Hn as ->. left.
    exact (MRes_functional _ _ _ _ exrd_Mv_unique Hc exrd_Mv_lvd).
  - unfold exrd_Uv in Hu. rewrite elem_of_union, !elem_of_singleton in Hu. destruct Hu as [Hl|Hl]; subst lx.
    + left. exact (EndOf_functional _ _ _ _ _ DD_wf exrd_Mv_unique He exrd_endv_lv0).
    + right. exact (EndOf_functional _ _ _ _ _ DD_wf exrd_Mv_unique He exrd_endv_lvc).
Qed.

Lemma exrd_memberfrontv : MemberFront DD exrd_Θv exrd_Sv exrd_Av exrd_Mv exrd_Nv exrd_Uv.
Proof.
  intros R π E lx HO Hlx Hpx _. destruct (exrd_obsv _ _ _ HO) as (-> & -> & ->).
  split.
  - exists (match decide (lx = lvc) with left _ => CMk 3 ∅ | right _ => CMk 1 ∅ end), (CMk 3 ∅).
    split; [|exact exrd_frontv].
    unfold exrd_Nv, exrd_Uv in Hlx. rewrite !elem_of_union, !elem_of_singleton in Hlx.
    destruct Hlx as [Hl|[Hl|Hl]]; subst lx; simpl.
    + left. split; [unfold exrd_Nv; set_solver|exact exrd_Mv_lvd].
    + right. split; [unfold exrd_Uv; set_solver|exact exrd_endv_lv0].
    + right. split; [unfold exrd_Uv; set_solver|exact exrd_endv_lvc].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    rewrite (Front_functional _ _ _ _ _ _ DD_wf exrd_Mv_unique Hf exrd_frontv).
    assert (τ = Nat) as -> by (eapply TyAt_functional; [exact HT|exact exrd_TyAt_v]).
    apply paths_Nat in Hπ' as ->.
    destruct (exrd_boundv _ _ Hlx Hb) as [->| ->]; [exists 1, 3|exists 3, 3]; split_and!; reflexivity || lia.
Qed.

Lemma exrd_entrymaxv : EntryMax DD exrd_Θv exrd_Av exrd_Mv exrd_Nv.
Proof.
  intros R π E x cx cE HO Hx _ Hcx HcE. destruct (exrd_obsv _ _ _ HO) as (_ & _ & ->).
  unfold exrd_Nv in Hx. apply elem_of_singleton in Hx as ->.
  rewrite (MRes_functional _ _ _ _ exrd_Mv_unique Hcx exrd_Mv_lvd),
    (MRes_functional _ _ _ _ exrd_Mv_unique HcE exrd_Mv_lvc). simpl. lia.
Qed.

Lemma exrd_sortv : AOfSort DD exrd_Θv exrd_Av.
Proof. exact (AOfSort_const exrd_Θv Rv Nat Lvc eq_refl). Qed.

Lemma exrd_lv0_U : lv0 ∈ exrd_Uv.
Proof. unfold exrd_Uv. set_solver. Qed.

Lemma exrd_lv0_U' : lv0 ∈ exrd_Uv'.
Proof. unfold exrd_Uv'. set_solver. Qed.

Definition exrd_CJv : Loc → Prop := dc_consumed Succ lvd 0 [Lvc].

Lemma exrd_reads_lv0 : MemberReads DD exrd_Θv exrd_Sv exrd_Mv lv0 {[MkAddr pv 0]}.
Proof.
  exists (CMk 0 ∅), Nat, (CMk 1 ∅), (zero_t pv 0).
  split_and!; [exact exrd_Mv_lv0|exact exrd_TyAt_v|apply zero_valid; exrd_tagv|reflexivity|simpl; set_solver].
Qed.

Lemma exrd_reads_lvc : MemberReads DD exrd_Θv exrd_Sv exrd_Mv lvc {[MkAddr pv 2]}.
Proof.
  exists (CMk 2 ∅), Nat, (CMk 3 ∅), (zero_t pv 2).
  split_and!; [exact exrd_Mv_lvc|exact exrd_TyAt_v|apply zero_valid; exrd_tagv|reflexivity|simpl; set_solver].
Qed.

(** lem:ctor-advance-read at the [Succ] (source-theorem application,
    [pJ = []]): the interval at [ε] is [[1, 3)]; the old cell [R_v[2]],
    distinct from the new root [R_v[1]], is read over [S] by the consumed
    self-recursive child [Lc] alone (read set [{R_v[2]}]); the retained
    [L0] reads [R_v[0]] only. [lem_ctor_advance_read_m0] ([m = 0],
    component test) names the reading member as a self-recursive one, and
    [car_empty_path] (component test) excludes [R_v[1]] from every consumed
    member's read set over [S]. *)
Example exrd_succ_advance :
  (∀ fc, VWF DD exrd_Sv'' pv (CMk 1 ∅) Nat fc → fc = CMk 3 ∅) ∧
  root_at (CMk 1 ∅) [] = Some 1 ∧ root_at (CMk 3 ∅) [] = Some 3 ∧
  exrd_read exrd_Θv exrd_Sv exrd_Mv exrd_CJv exrd_Uv exrd_Uv' lvc {[MkAddr pv 2]} pv 2 ∧
  MkAddr pv 2 ≠ MkAddr pv 1 ∧
  lv0 ∈ exrd_Uv ∧ lv0 ∈ exrd_Uv' ∧ MemberReads DD exrd_Θv exrd_Sv exrd_Mv lv0 {[MkAddr pv 0]} ∧
  (∃ a X, a ∈ [Lvc] ∧ MemberReads DD exrd_Θv exrd_Sv exrd_Mv (MkLoc a pv) X ∧ MkAddr pv 2 ∈ X) ∧
  1 ∉ written_at exrd_Sv pv ∧
  (∀ lc X, exrd_CJv lc → MemberReads DD exrd_Θv exrd_Sv exrd_Mv lc X → MkAddr pv 1 ∉ X).
Proof.
  assert (Hπ : PathOf DD Nat []) by (by apply paths_Nat).
  destruct (lem_ctor_advance_read (DD := DD) (FD := []) exrd_Dv exrd_Θv exrd_Gv exrd_Ωv exrd_ev exrd_tv exrd_Ωv'
    exrd_valid_Dv eq_refl exrd_Sv exrd_Mv exrd_Mv_wf exrd_crealv exrd_nurseryv exrd_walkv [] [Nat] [] [Lvc]
    exrd_Θv exrd_Gv exrd_Ωv Succ lvd [VLoc lvc] exrd_tv exrd_Ωv' exrd_HJv eq_refl ltac:(reflexivity) eq_refl eq_refl
    DD_wf exrd_wlogv 1 ∅ exrd_Mv_lvd Nat (CMk 3 ∅) [] 2 1 3 exrd_succv_vwf exrd_TyAt_v Hπ eq_refl eq_refl
    ltac:(lia) ltac:(lia) ltac:(intros _; lia))
    as (lc & clc & τlc & elc & tlc & HCJ & HU & HU' & _ & _ & _ & _ & Hin & _ & HX & _ & Hw).
  rewrite pos_extend_nil in Hin, Hw.
  assert (Hlc : lc = lvc ∧ reads tlc = {[MkAddr pv 2]}).
  { change (lc ∈ exrd_Uv) in HU. unfold exrd_Uv in HU. rewrite elem_of_union, !elem_of_singleton in HU.
    destruct HU as [Hl|Hl]; subst lc.
    - exfalso. rewrite (MemberReads_functional _ _ _ _ _ DD_wf exrd_Mv_unique HX exrd_reads_lv0) in Hin.
      apply elem_of_singleton in Hin. discriminate Hin.
    - split; [done|]. exact (MemberReads_functional _ _ _ _ _ DD_wf exrd_Mv_unique HX exrd_reads_lvc). }
  destruct Hlc as [-> HX0]. rewrite HX0 in HX, Hin.
  destruct (lem_ctor_advance_read_m0 (DD := DD) (FD := []) exrd_Dv exrd_Θv exrd_Gv exrd_Ωv exrd_ev exrd_tv exrd_Ωv'
    exrd_valid_Dv eq_refl exrd_Sv exrd_Mv exrd_Mv_wf exrd_crealv exrd_nurseryv exrd_walkv [] [Nat] [] [Lvc]
    exrd_Θv exrd_Gv exrd_Ωv Succ lvd [VLoc lvc] exrd_tv exrd_Ωv' exrd_HJv eq_refl ltac:(reflexivity) eq_refl eq_refl
    DD_wf exrd_wlogv 1 ∅ exrd_Mv_lvd Nat (CMk 3 ∅) [] 2 1 3 eq_refl exrd_succv_vwf exrd_TyAt_v Hπ eq_refl eq_refl
    ltac:(lia) ltac:(lia) ltac:(intros _; lia)) as (a & X & Ha & HXa & Hina).
  rewrite pos_extend_nil in Hina.
  destruct (car_empty_path (DD := DD) (FD := []) exrd_Dv exrd_Θv exrd_Gv exrd_Ωv exrd_ev exrd_tv exrd_Ωv'
    exrd_valid_Dv eq_refl exrd_Sv exrd_Mv exrd_Mv_wf exrd_crealv exrd_nurseryv exrd_walkv [] [Nat] [] [Lvc]
    exrd_Θv exrd_Gv exrd_Ωv Succ lvd [VLoc lvc] exrd_tv exrd_Ωv' exrd_HJv eq_refl ltac:(reflexivity) eq_refl eq_refl
    exrd_wlogv 1 ∅ exrd_Mv_lvd Nat (CMk 3 ∅) exrd_succv_vwf) as (_ & _ & Hun & _ & _ & Hnone).
  split_and!; [| |reflexivity| | | | | | | |exact Hnone].
  - intros fc Hfc. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ exrd_succv_valid) Hfc exrd_succv_vwf).
  - reflexivity.
  - split_and!; assumption.
  - intros Hx. discriminate Hx.
  - exact exrd_lv0_U.
  - exact exrd_lv0_U'.
  - exact exrd_reads_lv0.
  - by exists a, X.
  - exact Hun.
Qed.

(** lem:ready-survivor at the [Succ] (source-theorem application, the
    [p > 0] argument): the retained [L0^{R_v} ∈ U ∩ U'], at the
    destination's position; [M(L0) = ⟨0⟩], its traversal over [S] ends at
    [⟨1⟩]: end root index [1], [d = 1], no strict room. *)
Example exrd_succ_survivor :
  length [Nat] - num_factored [Nat] Nat = 1 ∧
  MRes DD exrd_Θv exrd_Mv lvd (CMk 1 ∅) ∧ loc_pos lv0 = pv ∧ lv0 ∈ exrd_Uv ∧ lv0 ∈ exrd_Uv' ∧
  MRes DD exrd_Θv exrd_Mv lv0 (CMk 0 ∅) ∧ VWF DD exrd_Sv pv (CMk 0 ∅) Nat (CMk 1 ∅) ∧
  EndOf DD exrd_Θv exrd_Sv exrd_Mv lv0 (CMk 1 ∅) ∧ (∀ ce, EndOf DD exrd_Θv exrd_Sv exrd_Mv lv0 ce → ce = CMk 1 ∅) ∧
  cur_idx (CMk 1 ∅) ≤ 1 ∧ ¬ cur_idx (CMk 1 ∅) < 1 ∧
  (∀ c ce, MRes DD exrd_Θv exrd_Mv lvd c → EndOf DD exrd_Θv exrd_Sv exrd_Mv lv0 ce → cur_idx ce ≤ cur_idx c).
Proof.
  destruct (lem_ready_survivor (DD := DD) (FD := []) exrd_Dv exrd_Θv exrd_Gv exrd_Ωv exrd_ev exrd_tv exrd_Ωv'
    exrd_Sv exrd_Mv [] [Nat] [] [Lvc] exrd_Θv exrd_Gv exrd_Ωv Succ lvd [VLoc lvc] exrd_tv exrd_Ωv' lv0 DD_wf
    exrd_wlogv exrd_valid_Dv eq_refl exrd_sortv exrd_Mv_wf exrd_crealv exrd_nurseryv exrd_walkv exrd_disjointv
    exrd_memberfrontv exrd_HJv eq_refl ltac:(reflexivity) eq_refl eq_refl eq_refl exrd_lv0_U exrd_lv0_U')
    as (i & CF & cu & τu & eu & Hc & _ & Hcu & HTu & Hvu & He & Heu & Hb & Hall).
  pose proof (MRes_functional _ _ _ _ exrd_Mv_unique Hc exrd_Mv_lvd) as Hi. injection Hi as -> ->.
  pose proof (MRes_functional _ _ _ _ exrd_Mv_unique Hcu exrd_Mv_lv0) as ->.
  assert (τu = Nat) as -> by (eapply TyAt_functional; [exact HTu|exact exrd_TyAt_v]).
  assert (eu = CMk 1 ∅) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf exrd_Sv_wo Hvu exrd_vwf_lv0).
  split_and!; [reflexivity|exact exrd_Mv_lvd|reflexivity|exact exrd_lv0_U|exact exrd_lv0_U'|exact exrd_Mv_lv0
    |exact Hvu|exact He|exact Heu|exact Hb|cbn; lia|exact Hall].
Qed.

(** The same bound in Lean's form at the one-node [exrd_Dv] (root-form
    application); lem:ready-nursery is vacuous here ([N' = ∅],
    predicate-only). *)
Example exrd_succ_root :
  (∀ c ce, MRes DD exrd_Θv exrd_Mv lvd c → EndOf DD exrd_Θv exrd_Sv exrd_Mv lv0 ce → cur_idx ce ≤ cur_idx c) ∧
  cur_idx (CMk 1 ∅) ≤ cur_idx (CMk 1 ∅) ∧ ac_N exrd_Ωv' = ∅.
Proof.
  pose proof (lem_ready_survivor_root (DD := DD) (FD := []) exrd_Dv exrd_Θv exrd_Gv exrd_Ωv Succ lvd [VLoc lvc]
    exrd_tv exrd_Ωv' exrd_Sv exrd_Mv lv0 exrd_valid_Dv eq_refl DD_wf exrd_Mv_wf exrd_wlogv exrd_crealv exrd_nurseryv
    exrd_walkv exrd_disjointv exrd_memberfrontv eq_refl exrd_lv0_U exrd_lv0_U') as Hs.
  split_and!; [exact Hs|exact (Hs _ _ exrd_Mv_lvd exrd_endv_lv0)|reflexivity].
Qed.
