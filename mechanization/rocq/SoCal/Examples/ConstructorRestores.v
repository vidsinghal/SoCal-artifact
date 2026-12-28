(** * lem:ctor-out-pending, lem:ready-survivor-family, lem:ctor-out-entry,
    lem:ctor-out-consumable, lem:constructor-restores: examples

    Six T-DataConstructor occurrences, each a node of an actual valid
    derivation. At four (the [Leaf] of section 1, the [MkBox], the [Node] of
    section 3, the [WE] of section 4) the derivation is clause-complete and
    an actual store and location map at its root input carry all fourteen
    clauses of [StoreWF] (proved in the example files named below, or here
    for section 4), with the write log at the allocated positions, [MWF]
    and [⊢data]; the other two (the outer [Node] at [tBz]'s [[1;0]],
    [Examples.Typing]'s [Leaf L2^R]) are read by the store-free
    [lem_ctor_out_pending] only. Labels: "source-theorem
    application" means one of [lem_ctor_out_pending], [lem_ready_survivor_family],
    [lem_ctor_out_entry], [ctor_out_entry_core], [ctor_out_entry_exists],
    [ctor_out_entry_step], [lem_ctor_out_consumable_of_path],
    [lem_constructor_restores], [constructor_restores_exists] or
    [constructor_restores_step] applied at the node with every hypothesis
    of its section discharged ([AOfSort], [SinglyBoundAgainst] at a
    bootstrap atom and region outside the program, the output's [U] at
    [ε], the root [A] observing a location at the destination's region
    root, [J]'s [C], [A], [N], [U] the root's; the TeX's freshness
    hypothesis [R.π[i] ∉ addrs S] where the source-facing form takes it),
    and the conclusion read off; "component test" means
    [ctor_out_pending_rule] or [coc_no_read] with every hypothesis
    discharged; "predicate-only" means a computed fact of the concrete
    state, no theorem applied. [lem_ctor_out_pending]'s section has no
    store: it is applied at nodes whose input differs from the root's.

    Reading. The theorems exhibit [f], [i_{π'}], [τ'], [M(L_u)], [e_u] and
    [F⁺] existentially or relationally; these are pinned by resolution
    functionality, lem:vwf-fun (1), [EndOf], [TyAt] and [TypeAt]
    functionality and the theorems' own uniqueness clauses. The values of
    [root_at], [proj], [written_at] and the traversals exhibited beside
    the conclusions are computed facts of the concrete cursors and stores.

    1. The nullary [Leaf Lc3^ρB] at [[0]] of [Examples.ClaimDescends]'s
       [tBz], at the nonempty destination prefix [ρB = R_o.(MkBox,1)];
       store [St4], map [M4], [storewf4] ([Examples.ClaimBelowWrapper]).
       The [Leaf] builds the second self-recursive child of the outer
       [Node L_o^ρB], whose factored payload [L_o^{ρB.(Node,1)}] is already
       written and consumable while [L_o^ρB] is pending: mixed
       factored/self-recursive structure, the outer field written before
       the inner child (the derivation is valid, [valid_tBz]). [i = 2],
       [S⁺ = St4 · (ρB[2], Leaf)], [f = ⟨3⟩(⟨1⟩)].
       - [excr_leaf_entry] (source-theorem application, lem:ctor-out-entry):
         the root traversal branch, [F⁺_ε = f], [2 < 3]; the unwritten
         valid descendant [ρB.(Node,1)]: [i_{π'} = ⟨1⟩], [S⁺] writes [0]
         only there, no traversal, [F⁺ = ⟨1⟩] = [Front] at [S⁺], [N'].
       - [excr_leaf_restores] (source-theorem application,
         lem:constructor-restores): item 4 with a real retained consumable,
         [L_o^{ρB.(Node,1)} ∈ U ∩ U'] ([L_o^ρB ∈ N], [L_o ≠ Lc3]):
         [M = ⟨0⟩], end [⟨1⟩] over [S⁺] (unique), [EndOf] over [S]
         [⟨1⟩]; [1 ≤ 1] at [P]'s one path; items 1, 3 at [(Node,1)].
       - [excr_leaf_survivor_family] (source-theorem application): the
         returned witnesses pinned: [κ = (Node,1)], [τ_κ = P],
         [c_u = ⟨0⟩], [t_u = mkp ρB.(Node,1) 0], [e_u = i_κ = ⟨1⟩], [1 ≤ 1].
       - [excr_leaf_consumable] (source-theorem application): the tree
         valid over [S] and [S⁺], [EndOf] over both [⟨1⟩].
       - [excr_leaf_pending] (source-theorem application, store free):
         items 2 and 3 at [(Node,1)]; at [ε], [Lc3^ρB] (in [N]) is not in
         [N' = {L_o^{R_o}, L_o^ρB, Lc1^ρB}], whose two other atoms at [ρB]
         make item 3's form false at [ε] (the absences differ).
       - [excr_leaf_rule] (component test [ctor_out_pending_rule]).
       - [excr_node_pending] (source-theorem application, store free, at
         the outer [Node] at [[1;0]], input not the root's): [N' =
         {L_o^{R_o}}]; the input's other atom [Lc1^ρB] at [ρB] is gone.
       - [excr_typing_pending] (source-theorem application, store free, at
         [Examples.Typing]'s [Leaf L2^R], [[1;0;0;0]] of [t1]): the input
         [N] holds the destination's own [L2^{R.(Node,1)}], [N' =
         {L^R, L1^R}] does not (item 2), nothing of [N'] at [R.(Node,1)]
         (item 3), two atoms of [N'] at [R].
       - [excr_leaf_step] (source-theorem applications,
         [constructor_restores_step] and [ctor_out_entry_step]): the
         [BasicStep] by [D_Data] exhibited; every such step's store is [S⁺].
    2. [MkBox L_o^{R_o} [L_o^ρB; L_o^{R_o.(MkBox,2)}]] at [tK]'s root
       ([Examples.ConstructorClaimBelow]; [St5], [M5], [storewf5]); [i = 0].
       - [excr_box_entry] (source-theorem application): root branch
         [F⁺_ε = ⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]; written descendants with traversals:
         [(MkBox,1)] from [⟨0⟩(⟨0⟩)] (written [0]) to [⟨1⟩(⟨0⟩)],
         [(MkBox,2)] from [⟨0⟩] to [⟨1⟩], each [F⁺] unique; the field type
         [Tree]'s further path [(MkBox,1).(Node,1)]: [⟨0⟩] unwritten,
         [F⁺ = ⟨0⟩].
       - [excr_box_restores_exists] (source-theorem application,
         [constructor_restores_exists]): the exhibited [⟨0⟩CF5], [f].
    3. [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]] at [t8]'s root (mixed, two
       self-recursive children; [St8], [M8], [storewf8]); [i = 0].
       - [excr_node_entry] (source-theorem application, [ctor_out_entry_core]):
         [F⁺_ε = ⟨5⟩(⟨2⟩)]; the written descendant [R.(Node,1)] from [⟨0⟩]
         to [⟨1⟩] = [Front] at [N' = ∅].
       - [excr_box_node_vacuous] (predicate-only): at sections 2 and 3
         [N' = ∅] and [U'] lies at [ε], so items 3 and 4 are vacuous.
    4. A second declaration list [excr_DDw] ([P]; [Q = Q0 | Q1 P];
       [W = WE | WC Q W]), built here: derivation [let y = WE L2^R in
       WC L^R [L^{R.(WC,1)}; y]], all its nodes valid, clause-complete; a
       store with the [Q0] at [R.(WC,1)[0]]; all fourteen [StoreWF] clauses
       ([excr_storewf_w]). [J] is the [WE] at [[0]], [i = 1],
       [f = ⟨2⟩(⟨1⟩(⟨0⟩))].
       - [excr_w_restores] (source-theorem application): item 4 at the
         factored descendant [(WC,1)] with the retained [L^{R.(WC,1)}]
         (its parent [L^R] pending, another atom); field type [Q] with the
         further nonempty path [(Q1,1)]: [e_u(Q1,1) = 0 ≤ 0 = i(Q1,1)],
         [e_u(ε) = 1 ≤ 1]; [i_{(WC,1)} = ⟨1⟩(⟨0⟩)] unwritten in [S⁺],
         [F⁺ = ⟨1⟩(⟨0⟩)]; at [(WC,1).(Q1,1)], [⟨0⟩] unwritten, and the
         input's [L2^{R.(WC,1).(Q1,1)}] not in [N'].
       - [excr_w_no_read] (component test [coc_no_read]): the [Q0] reads
         nothing at [(Q1,1)].
       - [excr_w_consumable] (source-theorem application): the bound at
         that no-read path ([0 ≤ 0]: lem:ctor-out-consumable's case B).
       - [excr_w_entry] (source-theorem application,
         [ctor_out_entry_exists]): [⟨1⟩excr_CFw] exhibited; [F⁺] at
         [(WC,1)] is [Front] at [S⁺], [N'].

    Gaps.
    - At Foundations' [DD] every retained factored consumable has field
      type [P] (argued, not mechanized: a retained [L_u^{ρ.κ} ∈ U ∩ U']
      needs [L_u^ρ] pending with another atom pending at [ρ], which needs
      a self-recursive type at [ρ]; [Tree]'s factored field is [P] and
      [Nat] has none); hence section 4's second declaration list.
    - lem:ctor-out-consumable's case A at a nonempty further path (a
      retained value whose tree reads at [π_e ≠ ε], e.g. a [Q1 MkP] field)
      is not built; case A is exercised at [π_e = ε] only (sections 1, 4).
    - Every item-4 bound here is tight ([1 ≤ 1], [0 ≤ 0]); strict room is
      not exhibited. Item 4 is non-vacuous at the two [p = 0] nullary
      constructors [Leaf] and [WE] only, at [m = 1] retained fields.
    - The written-descendant traversal branch is exercised at a constructor
      that consumes its fields ([MkBox], [Node]); at the [Leaf] and [WE]
      the strict descendants are unwritten in [S⁺].
    - Local [Θ]: at every [J] here [Θ_J] is the root's; no [J] stands under
      a T-LetRegion (none built; not claimed impossible).
    - [lem_ready_survivor_family]'s item 3 at a read path [π_e ≠ ε] is not
      reached ([P] has no nonempty path; at section 4 the [Q0] reads
      nothing at [(Q1,1)]).
    - [FD] is empty throughout; every step is under [□]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Dynamic Results.Dynamic
  Results.ChainWalk Results.DCStep Results.CtorOutPending Results.ReadySurvivorFamily Results.CtorOutEntry
  Results.CtorOutConsumable Results.ConstructorRestores
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow.
From SoCal Require Import Results.StoreTags Results.ReadAddress.

(** The section hypotheses at the three constructor occurrences, as a
    prefix of arguments (every one discharged). *)
Ltac excr_on4 thm H :=
  pose proof (thm tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl St4 M4 (MkAtom 120) (MkRegion 120) DD_wf
    wlog4 AOfSort_AB0 M4_wf storewf4 sb_eBz out_root_ΩBe [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz
    HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl lo0 obs_lo0) as H.
Ltac excr_on5 thm H :=
  pose proof (thm tK Θh GK ΩBf2 eMk tBx ΩBe valid_tK cc_tK eq_refl St5 M5 (MkAtom 120) (MkRegion 120) DD_wf wlog5
    AOfSort_ABp2 M5_wf storewf5 sb_eMk out_root_ΩBe [] [Tree; P] [L1x; L2x] [] Θh GK ΩBf2 MkBox lo0
    [VLoc lout; VLoc lpB] tBx ΩBe HJK eq_refl ltac:(reflexivity) eq_refl eq_refl l2x obs_l2x) as H.
Ltac excr_on8 thm H :=
  pose proof (thm t8 Θh G8 Ω6 e8 tT Ωf valid_t8 cc_t8 eq_refl St8 M8 (MkAtom 120) (MkRegion 120) DD_wf wlog8
    (AOfSort_const Θh Rb Tree L3 eq_refl) M8_wf storewf8 sb_e8 out_root_Ωf [] [P; Tree; Tree] [L1] [L2; L3] Θh G8
    Ω6 Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf HJ8 eq_refl ltac:(reflexivity) eq_refl eq_refl
    (lr L3) obs8_L3) as H.

Lemma excr_Tree_nil : PathOf DD Tree [].
Proof. constructor. Qed.

Lemma excr_ty_N1 : TypeAt DD Tree [κN1] P.
Proof. apply type_at_exact_spec. reflexivity. Qed.

(** ** 1. The nullary [Leaf Lc3^ρB] at [tBz]'s [[0]], [ρB = R_o.(MkBox,1)] *)

Lemma excr_fresh4 : MkAddr ρB 2 ∉ Store.addrs St4.
Proof. by_decide. Qed.

Lemma excr_unw4 : 1 ∉ written_at S4'' pN.
Proof. rewrite written_at_spec. by_decide. Qed.

Lemma excr_proj4 : proj (CMk 2 CF4) [κN1] = Some (cP 1).
Proof. reflexivity. Qed.

Lemma excr_mkp4_valid : Valid DD St4 (tmkp pN 0).
Proof. apply mkp_valid. tagat. Qed.

Lemma excr_mkp4_valid' : Valid DD S4'' (tmkp pN 0).
Proof. apply mkp_valid. tagat. Qed.

Lemma excr_end4 : EndOf DD Θh St4 M4 loutN (cP 1).
Proof. exists (cP 0), P. split_and!; [exact M4_res_loutN|tyat|exact vwf_loutN]. Qed.

Lemma excr_loutN_UB0 : loutN ∈ UB0.
Proof. unfold UB0. set_solver. Qed.

Lemma excr_loutN_UBz : loutN ∈ UBz.
Proof. unfold UBz. set_solver. Qed.

(** [F⁺] at the unwritten [ρB.(Node,1)] from [⟨1⟩] is [⟨1⟩] alone. *)
Lemma excr_fplus4 F : FPlus DD S4'' pN (cP 1) P F ↔ F = cP 1.
Proof.
  split.
  - intros [Hv|[_ ->]]; [exfalso; exact (excr_unw4 (VWF_root_written _ _ _ _ _ Hv))|done].
  - intros ->. right. split; [exact excr_unw4|done].
Qed.

(** lem:ctor-out-entry at the [Leaf] (source-theorem application). The root
    traversal branch: [i = 2], [S⁺ = St4 · (ρB[2], Leaf)], [F⁺_ε = f =
    ⟨3⟩(⟨1⟩)], [2 < 3]; [ρB[2]] fresh in [St4], written in [S⁺]. The
    unwritten valid descendant [ρB.(Node,1)]: [i_{(Node,1)} = ⟨1⟩], [M]
    resolves [Lc3^{ρB.(Node,1)}] to it (uniquely), [S⁺] writes only [0]
    there, so no traversal from [⟨1⟩] exists and [F⁺ = ⟨1⟩], which is
    [Front] at [S⁺] and [N']. *)
Example excr_leaf_entry :
  MRes DD Θh M4 lc3 (CMk 2 CF4) ∧ MkAddr ρB 2 ∉ Store.addrs St4 ∧ WLog (AllocPos DD Θh M4) S4'' ∧
  VWF DD S4'' ρB (CMk 2 CF4) Tree (cTree 3 1) ∧ (∀ F, FPlus DD S4'' ρB (CMk 2 CF4) Tree F ↔ F = cTree 3 1) ∧
  root_at (CMk 2 CF4) [] = Some 2 ∧ root_at (cTree 3 1) [] = Some 3 ∧ 2 < 3 ∧
  2 ∉ written_at St4 ρB ∧ 2 ∈ written_at S4'' ρB ∧
  proj (CMk 2 CF4) [κN1] = Some (cP 1) ∧ MRes DD Θh M4 lc3N (cP 1) ∧ (∀ c, MRes DD Θh M4 lc3N c → c = cP 1) ∧
  0 ∈ written_at S4'' pN ∧ 1 ∉ written_at S4'' pN ∧ (¬ ∃ g, VWF DD S4'' pN (cP 1) P g) ∧
  (∀ F, FPlus DD S4'' pN (cP 1) P F ↔ F = cP 1) ∧ Front DD Θh S4'' M4 NBz lc3N (cP 1).
Proof.
  excr_on4 (@lem_ctor_out_entry DD []) H.
  destruct (H 2 CF4 M4_res_lc3 excr_fresh4) as (f & Hf & Hfu & Hfr & Hwl & Hall).
  assert (f = cTree 3 1) as -> by (symmetry; exact (Hfu _ leaf4_vwf)).
  destruct (Hall [] excr_Tree_nil) as (i0 & τ0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hnil).
  destruct (Hnil eq_refl) as (_ & _ & _ & HFu0).
  destruct (Hall [κN1] PathOf_Tree_N1) as (i1 & τ1 & Hi1 & Hτ1 & _ & _ & _ & Hres1 & Hresu1 & _ & _ & _ & HFr1 & _).
  rewrite excr_proj4 in Hi1. injection Hi1 as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτ1 excr_ty_N1) as ->.
  split_and!; [exact M4_res_lc3|exact Hfr|exact Hwl|exact leaf4_vwf| |reflexivity|reflexivity|lia| | |reflexivity
    |exact Hres1|exact Hresu1| |exact excr_unw4| |exact excr_fplus4| ].
  - intros F. split; [exact (HFu0 F)|intros ->; left; exact leaf4_vwf].
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
  - intros [g Hg]. exact (excr_unw4 (VWF_root_written _ _ _ _ _ Hg)).
  - exact (proj1 (HFr1 (cP 1)) (proj2 (excr_fplus4 (cP 1)) eq_refl)).
Qed.

(** lem:constructor-restores at the [Leaf] (source-theorem application),
    item 4 at the factored descendant [ρB.(Node,1)]: the outer [Node]'s
    payload [L_o^{ρB.(Node,1)}] is in [J]'s input and output [U] (the
    [Leaf] builds the outer [Node]'s second self-recursive child [Lc3^ρB],
    another atom, while [L_o^ρB] is pending). [M(L_o^{ρB.(Node,1)}) = ⟨0⟩],
    its traversal over [S⁺] ends at [⟨1⟩] (unique), [EndOf] over [S] is
    [⟨1⟩]; at the field type [P]'s one path [ε], [e_u(ε) = 1 ≤ 1 =
    i_{(Node,1)}(ε)], and [1 ≤ F(ε)] for every [F⁺]. Items 1 and 3 at the
    same path. *)
Example excr_leaf_restores :
  loutN ∈ UB0 ∧ loutN ∈ UBz ∧ lout ∈ NB0 ∧ lout ≠ lc3 ∧
  MRes DD Θh M4 loutN (cP 0) ∧ VWF DD S4'' pN (cP 0) P (cP 1) ∧ (∀ e', VWF DD S4'' pN (cP 0) P e' → e' = cP 1) ∧
  EndOf DD Θh St4 M4 loutN (cP 1) ∧
  root_at (cP 1) [] = Some 1 ∧ root_at (cP 1) [] = Some 1 ∧ 1 ≤ 1 ∧
  (∀ F, FPlus DD S4'' pN (cP 1) P F → ∃ c, root_at F [] = Some c ∧ 1 ≤ c) ∧
  ObsAt DD Θh AB0 pN (OLoc lc3N) ∧ lc3N ∉ NBz ∧ (∀ x, x ∈ NBz → loc_pos x ≠ pN).
Proof.
  excr_on4 (@lem_constructor_restores DD []) H.
  destruct (H 2 CF4 M4_res_lc3 excr_fresh4) as (f & _ & _ & Hall).
  destruct (Hall [κN1] PathOf_Tree_N1) as (iπ & τ' & Hiπ & Hτ' & _ & Hobs & HnN & _ & _ & _ & _ & H3 & H4).
  rewrite excr_proj4 in Hiπ. injection Hiπ as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτ' excr_ty_N1) as ->.
  destruct (H4 ltac:(done) Lo excr_loutN_UBz) as (cu & eu & Hcu & Hvu & Hu & Heu & Hb).
  assert (cu = cP 0) as -> by exact (MRes_functional _ _ _ _ M4_unique Hcu M4_res_loutN).
  assert (eu = cP 1) as -> by exact (EndOf_functional _ _ _ _ _ DD_wf M4_unique Heu excr_end4).
  destruct (Hb [] (PathOf_nil _ _)) as (a & b & Ha & Hb' & Hab & HF).
  injection Ha as <-. injection Hb' as <-.
  split_and!; [exact excr_loutN_UB0|exact excr_loutN_UBz|unfold NB0; set_solver|by_decide|exact M4_res_loutN
    |exact Hvu|exact Hu|exact Heu|reflexivity|reflexivity|lia|exact HF|exact Hobs|exact HnN|exact (H3 ltac:(done))].
Qed.

(** lem:ready-survivor-family at the [Leaf] (source-theorem application):
    the witnesses the theorem returns are pinned (resolution, lem:vwf-fun
    (1), [TyAt]/[TypeAt] functional, [EndOf] functional): [i = 2],
    [CF = CF4], [f = ⟨3⟩(⟨1⟩)], [κ = (Node,1)] ([K₂ = Node], [jj = 1]),
    [τ_κ = P], [c_u = ⟨0⟩], [t_u = mkp ρB.(Node,1) 0], [e_u = ⟨1⟩],
    [i_κ = ⟨1⟩]; item 2 reads [1 ≤ 1]. *)
Example excr_leaf_survivor_family :
  ∃ i CF f κ K2 jj τs2 τκ cu eu tu iκ,
    i = 2 ∧ CF = CF4 ∧ f = cTree 3 1 ∧ κ = κN1 ∧ K2 = Node ∧ jj = 1 ∧ InCtors DD Tree K2 τs2 ∧
    jj ≤ num_factored τs2 Tree ∧ τκ = P ∧ cu = cP 0 ∧ eu = cP 1 ∧ tu = tmkp pN 0 ∧ iκ = cP 1 ∧
    EndOf DD Θh St4 M4 loutN eu ∧ cur_idx eu ≤ cur_idx iκ ∧ cur_idx eu = 1 ∧ cur_idx iκ = 1.
Proof.
  excr_on4 (@lem_ready_survivor_family DD []) H.
  destruct (H [κN1] Lo PathOf_Tree_N1 ltac:(done) excr_loutN_UB0 excr_loutN_UBz)
    as (i & CF & f & κ & K2 & jj & τs2 & τκ & cu & eu & tu & iκ & _ & Hcu0 & _ & Hfu & Hπ & Hκ & HK2 & _ & Hj2
      & Hτκ & _ & Hcu & _ & _ & Htu & Heu & Hiκ & _ & _).
  injection Hπ as <-. injection Hκ as <- <-.
  pose proof (Hcu0 _ M4_res_lc3) as Hc. change (cTree 2 1) with (CMk 2 CF4) in Hc. injection Hc as <- <-.
  assert (f = cTree 3 1) as -> by (symmetry; exact (Hfu _ leaf4_vwf)).
  pose proof (TypeAt_functional _ _ _ _ Hτκ excr_ty_N1) as ->.
  assert (cu = cP 0) as -> by exact (MRes_functional _ _ _ _ M4_unique Hcu M4_res_loutN).
  assert (eu = cP 1) as -> by exact (EndOf_functional _ _ _ _ _ DD_wf M4_unique Heu excr_end4).
  pose proof (Htu (tmkp pN 0) (cP 0) P (cP 1) M4_res_loutN ltac:(tyat) excr_mkp4_valid eq_refl) as <-.
  rewrite excr_proj4 in Hiκ. injection Hiκ as <-.
  exists 2, CF4, (cTree 3 1), κN1, Node, 1, τs2, P, (cP 0), (cP 1), (tmkp pN 0), (cP 1).
  split_and!; try reflexivity; [exact HK2|exact Hj2|exact Heu].
Qed.

(** lem:ctor-out-consumable at the [Leaf] (source-theorem application):
    retention ([L_o^{ρB.(Node,1)} ∈ U]); the claims-walk tree [mkp ρB.(Node,1) 0]
    over [S] is valid over [S⁺] too, with the same end [⟨1⟩], which is
    [EndOf] over both stores and the unique end over [S⁺]; [P] has the
    one path [ε], where [e_u(ε) = 1 ≤ 1 = i_κ(ε)] and [F⁺_κ = ⟨1⟩]. *)
Example excr_leaf_consumable :
  loutN ∈ UB0 ∧ Valid DD St4 (tmkp pN 0) ∧ Valid DD S4'' (tmkp pN 0) ∧ vconcl (tmkp pN 0) = VJ pN (cP 0) P (cP 1) ∧
  EndOf DD Θh St4 M4 loutN (cP 1) ∧ EndOf DD Θh S4'' M4 loutN (cP 1) ∧
  (∀ e', VWF DD S4'' pN (cP 0) P e' → e' = cP 1) ∧ FPlus DD S4'' pN (cP 1) P (cP 1) ∧
  (∀ πe, PathOf DD P πe → πe = []) ∧ root_at (cP 1) [] = Some 1 ∧ 1 ≤ 1.
Proof.
  excr_on4 (@lem_ctor_out_consumable_of_path DD []) H.
  destruct (H 2 CF4 [κN1] Lo M4_res_lc3 excr_fresh4 PathOf_Tree_N1 ltac:(done) excr_loutN_UBz)
    as (HU & κ & K2 & jj & τs2 & τκ & cu & eu & tu & iκ & Hπ & _ & _ & _ & _ & Hτκ & _ & Hcu & Hvt & Hvt' & Hct
      & Heu & Heu' & Hu & Hiκ & _ & Hb).
  injection Hπ as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτκ excr_ty_N1) as ->.
  assert (cu = cP 0) as -> by exact (MRes_functional _ _ _ _ M4_unique Hcu M4_res_loutN).
  destruct (lem_vwf_fun_functional _ _ _ _ _ _ _ _ DD_wf St4_wo Hvt Hct excr_mkp4_valid eq_refl) as [-> ->].
  rewrite excr_proj4 in Hiκ. injection Hiκ as <-.
  destruct (Hb [] (PathOf_nil _ _)) as (a & b & Ha & Hb' & Hab & _).
  injection Ha as <-. injection Hb' as <-.
  split_and!; [exact HU|exact Hvt|exact Hvt'|reflexivity|exact Heu|exact Heu'|exact Hu| | |reflexivity|exact Hab].
  - exact (proj2 (excr_fplus4 (cP 1)) eq_refl).
  - intros πe Hπe. by apply paths_P in Hπe.
Qed.

(** lem:ctor-out-pending at the [Leaf] (source-theorem application, store
    free): [A'] observes [Lc3] at [ρB] and at [ρB.(Node,1)]; [Lc3^ρB] and
    [Lc3^{ρB.(Node,1)}] are not in [N' = {L_o^{R_o}, L_o^ρB, Lc1^ρB}];
    no member of [N'] stands at [ρB.(Node,1)]. The two absences are
    different statements here: at [ε] item 2 holds ([Lc3^ρB], in the input
    [N], is removed) while two other atoms of [N'] stand at [ρB] itself, so
    item 3's form fails at [ε] (predicate facts beside the theorem). *)
Example excr_leaf_pending :
  TyAt DD Θh ρB Tree ∧ ObsAt DD Θh AB0 ρB (OLoc lc3) ∧ lc3 ∉ NBz ∧
  ObsAt DD Θh AB0 pN (OLoc lc3N) ∧ lc3N ∉ NBz ∧ (∀ x, x ∈ NBz → loc_pos x ≠ pN) ∧
  lc3 ∈ NB0 ∧ lout ∈ NBz ∧ lc1 ∈ NBz ∧ loc_pos lout = ρB ∧ loc_pos lc1 = ρB.
Proof.
  destruct (@lem_ctor_out_pending DD [] tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl [0] [] [] [] Θh GB0 ΩB0 Leaf lc3
    [] (MkLTy Tree lc3) ΩBz HJ4 lo0 obs_lo0) as (HT & Hall).
  destruct (Hall [] excr_Tree_nil) as (H01 & H02 & _).
  destruct (Hall [κN1] PathOf_Tree_N1) as (H11 & H12 & H13).
  split_and!; [exact HT|exact H01|exact H02|exact H11|exact H12|exact (H13 ltac:(done))|unfold NB0; set_solver
    |unfold NBz; set_solver|unfold NBz; set_solver|reflexivity|reflexivity].
Qed.

(** lem:ctor-out-pending's rule form at the same [Leaf] (component test
    [ctor_out_pending_rule], at [J]'s own [Θ_J] and rule instance). *)
Example excr_leaf_rule :
  ObsAt DD Θh AB0 pN (OLoc lc3N) ∧ lc3N ∉ NBz ∧ (∀ x, x ∈ NBz → loc_pos x ≠ pN).
Proof.
  pose proof (@cw_rule DD [] tBz valid_tBz [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz HJ4) as Hr.
  destruct (ctor_out_pending_rule DD Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 [] (MkLTy Tree lc3) AB0 NBz UBz [] [] [] Tree
    [κN1] Hr ltac:(tyat) PathOf_Tree_N1) as (H1 & H2 & H3).
  split_and!; [exact H1|exact H2|exact (H3 ltac:(done))].
Qed.

(** The outer [Node L_o^ρB [L_o^{ρB.(Node,1)}; Lc2^ρB; Lc3^ρB]] at [tBz]'s
    [[1;0]] (a node whose input is not the root's). *)
Lemma excr_HJn : label_at tBz [1; 0] =
  Some (MkTLabel (RData [P; Tree; Tree] [Lc1] [Lc2; Lc3])
    (JExp (MkEJ Θh (MkTyCtx ΓBz ΣBz CBr) ΩBz (EData Node lout [VLoc loutN; VLoc lc2; VVar vzB]) (MkLTy Tree lout)
      ΩBm))).
Proof. reflexivity. Qed.

(** lem:ctor-out-pending at the outer [Node] (source-theorem application,
    store free): [L_o^ρB] and [L_o^{ρB.(Node,1)}] are not in
    [N' = {L_o^{R_o}}], and no member of [N'] stands at [ρB.(Node,1)]. The
    input [N = {L_o^{R_o}, L_o^ρB, Lc1^ρB}] had another atom, [Lc1], at
    [ρB]; it is gone from [N'] too (predicate facts). *)
Example excr_node_pending :
  TyAt DD Θh ρB Tree ∧ ObsAt DD Θh ABc ρB (OLoc lout) ∧ lout ∉ NBm ∧
  ObsAt DD Θh ABc pN (OLoc loutN) ∧ loutN ∉ NBm ∧ (∀ x, x ∈ NBm → loc_pos x ≠ pN) ∧
  lout ∈ NBz ∧ lc1 ∈ NBz ∧ loc_pos lc1 = ρB ∧ lc1 ∉ NBm.
Proof.
  destruct (@lem_ctor_out_pending DD [] tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl [1; 0] [P; Tree; Tree] [Lc1]
    [Lc2; Lc3] Θh (MkTyCtx ΓBz ΣBz CBr) ΩBz Node lout [VLoc loutN; VLoc lc2; VVar vzB] (MkLTy Tree lout) ΩBm excr_HJn
    lo0 obs_lo0) as (HT & Hall).
  destruct (Hall [] excr_Tree_nil) as (H01 & H02 & _).
  destruct (Hall [κN1] PathOf_Tree_N1) as (H11 & H12 & H13).
  split_and!; [exact HT|exact H01|exact H02|exact H11|exact H12|exact (H13 ltac:(done))|unfold NBz; set_solver
    |unfold NBz; set_solver|reflexivity|unfold NBm; by_decide].
Qed.

(** [Examples.Typing]'s [Leaf L2^R] at [t1]'s [[1;0;0;0]]. *)
Lemma excr_HJt : label_at t1 [1; 0; 0; 0] =
  Some (MkTLabel (RData [] [] [])
    (JExp (MkEJ Θb (MkTyCtx Γ1 Σ1 C2) Ω3 (EData Leaf (lr L2) []) (MkLTy Tree (lr L2)) Ω4))).
Proof. reflexivity. Qed.

Lemma excr_obs_t1 : Observe DD Θb (Ac Lb) Rb [] (OLoc (lr Lb)).
Proof. apply observe_spec. reflexivity. Qed.

(** lem:ctor-out-pending at [Examples.Typing]'s [Leaf L2^R] (source-theorem
    application, store free, at the whole program's derivation [t1]): the
    input [N = {L^R, L1^R, L2^R, L2^{R.(Node,1)}}] holds the destination's
    own atom at [R.(Node,1)]; [N' = {L^R, L1^R}] holds neither [L2^R] nor
    [L2^{R.(Node,1)}] (item 2, the latter by the third subtracted set), no
    member of [N'] stands at [R.(Node,1)] (item 3), and two other atoms of
    [N'] stand at [R] itself. *)
Example excr_typing_pending :
  TyAt DD Θb pR Tree ∧ ObsAt DD Θb (Ac L2) pRN (OLoc (MkLoc L2 pRN)) ∧
  lr L2 ∉ N4 ∧ MkLoc L2 pRN ∉ N4 ∧ (∀ x, x ∈ N4 → loc_pos x ≠ pRN) ∧
  lr L2 ∈ N3 ∧ MkLoc L2 pRN ∈ N3 ∧ lr Lb ∈ N4 ∧ lr L1 ∈ N4.
Proof.
  destruct (@lem_ctor_out_pending DD [] t1 Θb (MkTyCtx ∅ ∅ C0) Ω0 e1 tT Ωf valid_t1 eq_refl [1; 0; 0; 0] [] [] [] Θb
    (MkTyCtx Γ1 Σ1 C2) Ω3 Leaf (lr L2) [] (MkLTy Tree (lr L2)) Ω4 excr_HJt (lr Lb) excr_obs_t1) as (HT & Hall).
  destruct (Hall [] excr_Tree_nil) as (_ & H02 & _).
  destruct (Hall [κN1] PathOf_Tree_N1) as (H11 & H12 & H13).
  split_and!; [exact HT|exact H11|exact H02|exact H12|exact (H13 ltac:(done))|unfold N3; set_solver
    |unfold N3; set_solver|unfold N4; set_solver|unfold N4; set_solver].
Qed.

(** constructor_restores_step and ctor_out_entry_step at the [Leaf]
    (source-theorem applications): the actual D-DataConstructor
    [BasicStep] of [Leaf Lc3^ρB] at [St4], [M4] ([D_Data]); every such step
    has [S⁺] as its store, where [f = ⟨3⟩(⟨1⟩)], [F⁺] at [ρB.(Node,1)] is
    [⟨1⟩], which is [Front] at [N'], and the retained [L_o^{ρB.(Node,1)}]
    ends at [⟨1⟩], below every [F⁺] there. *)
Example excr_leaf_step :
  BasicStep DD [] Θh St4 M4 CHole (EData Leaf lc3 []) Θh S4'' M4 (EVal (VLoc lc3)) ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh St4 M4 CHole (EData Leaf lc3 []) Θ' S' M' r' →
    Θ' = Θh ∧ M' = M4 ∧ r' = EVal (VLoc lc3) ∧ S' = S4'' ∧
    VWF DD S' ρB (CMk 2 CF4) Tree (cTree 3 1) ∧ (∀ F, FPlus DD S' ρB (CMk 2 CF4) Tree F → F = cTree 3 1) ∧
    Front DD Θh S' M4 NBz lc3N (cP 1) ∧
    VWF DD S' pN (cP 0) P (cP 1) ∧ (∀ F, FPlus DD S' pN (cP 1) P F → ∃ c, root_at F [] = Some c ∧ 1 ≤ c).
Proof.
  split; [exact (D_Data DD [] Θh St4 M4 CHole Leaf lc3 [] 2 CF4 M4_res_lc3)|].
  intros Θ' S' M' r' Hs.
  excr_on4 (@constructor_restores_step DD []) H.
  destruct (H CHole [] Θ' S' M' r' Hs) as (i & CF & Hcl & _ & -> & -> & -> & -> & f & _ & Hfu & Hall).
  pose proof (MRes_functional _ _ _ _ M4_unique Hcl M4_res_lc3) as Hi.
  change (cTree 2 1) with (CMk 2 CF4) in Hi. injection Hi as -> ->.
  assert (f = cTree 3 1) as -> by (symmetry; exact (Hfu _ leaf4_vwf)).
  destruct (Hall [] excr_Tree_nil) as (i0 & τ0 & _ & _ & _ & _ & _ & _ & _ & _ & Hnil & _).
  destruct (Hnil eq_refl) as (_ & _ & HFu0).
  destruct (Hall [κN1] PathOf_Tree_N1) as (iπ & τ' & Hiπ & Hτ' & _ & _ & _ & _ & _ & _ & _ & _ & H4).
  rewrite excr_proj4 in Hiπ. injection Hiπ as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτ' excr_ty_N1) as ->.
  destruct (H4 ltac:(done) Lo excr_loutN_UBz) as (cu & eu & Hcu & Hvu & _ & Heu & Hb).
  assert (cu = cP 0) as -> by exact (MRes_functional _ _ _ _ M4_unique Hcu M4_res_loutN).
  assert (eu = cP 1) as -> by exact (EndOf_functional _ _ _ _ _ DD_wf M4_unique Heu excr_end4).
  destruct (Hb [] (PathOf_nil _ _)) as (a & b & Ha & _ & _ & HF). injection Ha as <-.
  excr_on4 (@ctor_out_entry_step DD []) H'.
  destruct (H' CHole [] _ _ _ _ Hs) as (i' & CF' & Hcl' & _ & _ & _ & _ & _ & f' & _ & _ & _ & _ & Hall').
  pose proof (MRes_functional _ _ _ _ M4_unique Hcl' M4_res_lc3) as Hi'.
  change (cTree 2 1) with (CMk 2 CF4) in Hi'. injection Hi' as -> ->.
  destruct (Hall' [κN1] PathOf_Tree_N1) as (i1 & τ1 & Hi1 & Hτ1 & _ & _ & _ & _ & _ & _ & _ & _ & HFr1 & _).
  rewrite excr_proj4 in Hi1. injection Hi1 as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτ1 excr_ty_N1) as ->.
  split_and!; [reflexivity|reflexivity|reflexivity|reflexivity|exact leaf4_vwf|exact HFu0| |exact Hvu|exact HF].
  exact (proj1 (HFr1 (cP 1)) (proj2 (excr_fplus4 (cP 1)) eq_refl)).
Qed.

(** ** 2. [MkBox L_o^{R_o} [L_o^ρB; L_o^{R_o.(MkBox,2)}]] at [tK]'s root: two written factored fields *)

Lemma excr_PB π : π = [] ∨ π = [κB1] ∨ π = [κB1; κN1] ∨ π = [κB2] → PathOf DD Box π.
Proof. apply paths_Box. Qed.

Lemma excr_ty_B1 : TypeAt DD Box [κB1] Tree.
Proof. apply type_at_exact_spec. reflexivity. Qed.
Lemma excr_ty_B2 : TypeAt DD Box [κB2] P.
Proof. apply type_at_exact_spec. reflexivity. Qed.
Lemma excr_ty_B1N : TypeAt DD Box [κB1; κN1] P.
Proof. apply type_at_exact_spec. reflexivity. Qed.

Lemma excr_fresh5 : MkAddr pR0 0 ∉ Store.addrs St5.
Proof. by_decide. Qed.

Lemma excr_vwf5_B1 : VWF DD S5'' ρB (cTree 0 0) Tree (cTree 1 0).
Proof. apply VWF_iff_tree. exists (tleaf ρB 0 0). split; [apply leaf_valid; tagat|reflexivity]. Qed.

Lemma excr_vwf5_B2 : VWF DD S5'' pRB2 (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (tmkp pRB2 0). split; [apply mkp_valid; tagat|reflexivity]. Qed.

Lemma excr_unw5 : 0 ∉ written_at S5'' pN.
Proof. rewrite written_at_spec. by_decide. Qed.

Lemma excr_fplus5 F : FPlus DD S5'' pN (cP 0) P F ↔ F = cP 0.
Proof.
  split.
  - intros [Hv|[_ ->]]; [exfalso; exact (excr_unw5 (VWF_root_written _ _ _ _ _ Hv))|done].
  - intros ->. right. split; [exact excr_unw5|done].
Qed.

(** lem:ctor-out-entry at the [MkBox] (source-theorem application), all
    four paths of [Box]. Root branch: [i = 0], [F⁺_ε = f = ⟨1⟩(⟨1⟩(⟨0⟩),
    ⟨1⟩)], [R_o[0]] unwritten in [St5]. Written descendants with
    traversals: at [(MkBox,1)], [i_{π'} = ⟨0⟩(⟨0⟩)], [S⁺(ρB)] writes [0],
    the traversal (the [Leaf] at [ρB[0]]) ends at [⟨1⟩(⟨0⟩)] = [F⁺]; at
    [(MkBox,2)], [⟨0⟩] to [⟨1⟩]. The field type [Tree] has the further
    nonempty path [(Node,1)]: at [(MkBox,1).(Node,1)], [i_{π'} = ⟨0⟩] is
    unwritten in [S⁺] and [F⁺ = ⟨0⟩]. *)
Example excr_box_entry :
  MRes DD Θh M5 lo0 (CMk 0 CF5) ∧ (∀ F, FPlus DD S5'' pR0 (CMk 0 CF5) Box F ↔ F = cBox 1 1 0 1) ∧
  root_at (CMk 0 CF5) [] = Some 0 ∧ root_at (cBox 1 1 0 1) [] = Some 1 ∧ 0 ∉ written_at St5 pR0 ∧
  proj (CMk 0 CF5) [κB1] = Some (cTree 0 0) ∧ MRes DD Θh M5 lout (cTree 0 0) ∧ 0 ∈ written_at S5'' ρB ∧
  VWF DD S5'' ρB (cTree 0 0) Tree (cTree 1 0) ∧ (∀ F, FPlus DD S5'' ρB (cTree 0 0) Tree F ↔ F = cTree 1 0) ∧
  proj (CMk 0 CF5) [κB2] = Some (cP 0) ∧ MRes DD Θh M5 lpB (cP 0) ∧ 0 ∈ written_at S5'' pRB2 ∧
  VWF DD S5'' pRB2 (cP 0) P (cP 1) ∧ (∀ F, FPlus DD S5'' pRB2 (cP 0) P F ↔ F = cP 1) ∧
  proj (CMk 0 CF5) [κB1; κN1] = Some (cP 0) ∧ MRes DD Θh M5 loutN (cP 0) ∧ 0 ∉ written_at S5'' pN ∧
  (∀ F, FPlus DD S5'' pN (cP 0) P F ↔ F = cP 0).
Proof.
  excr_on5 (@lem_ctor_out_entry DD []) H.
  destruct (H 0 CF5 M5_res_lo0 excr_fresh5) as (f & _ & Hfu & _ & _ & Hall).
  assert (f = cBox 1 1 0 1) as -> by (symmetry; exact (Hfu _ box5_vwf)).
  destruct (Hall [] (PathOf_nil _ _)) as (i0 & τ0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hnil).
  destruct (Hnil eq_refl) as (_ & _ & _ & HFu0).
  destruct (Hall [κB1] (excr_PB [κB1] ltac:(tauto)))
    as (i1 & τ1 & Hi1 & Hτ1 & _ & _ & _ & Hres1 & _ & _ & _ & HFf1 & _).
  assert (Hp1 : proj (CMk 0 CF5) [κB1] = Some (cTree 0 0)) by reflexivity.
  rewrite Hp1 in Hi1. injection Hi1 as <-. pose proof (TypeAt_functional _ _ _ _ Hτ1 excr_ty_B1) as ->.
  destruct (Hall [κB2] (excr_PB [κB2] ltac:(tauto)))
    as (i2 & τ2 & Hi2 & Hτ2 & _ & _ & _ & Hres2 & _ & _ & _ & HFf2 & _).
  assert (Hp2 : proj (CMk 0 CF5) [κB2] = Some (cP 0)) by reflexivity.
  rewrite Hp2 in Hi2. injection Hi2 as <-. pose proof (TypeAt_functional _ _ _ _ Hτ2 excr_ty_B2) as ->.
  destruct (Hall [κB1; κN1] (excr_PB [κB1; κN1] ltac:(tauto))) as (i3 & τ3 & Hi3 & Hτ3 & _ & _ & _ & Hres3 & _).
  assert (Hp3 : proj (CMk 0 CF5) [κB1; κN1] = Some (cP 0)) by reflexivity.
  rewrite Hp3 in Hi3. injection Hi3 as <-. pose proof (TypeAt_functional _ _ _ _ Hτ3 excr_ty_B1N) as ->.
  split_and!; [exact M5_res_lo0| |reflexivity|reflexivity| |exact Hp1|exact Hres1| |exact excr_vwf5_B1| |exact Hp2
    |exact Hres2| |exact excr_vwf5_B2| |exact Hp3|exact Hres3|exact excr_unw5|exact excr_fplus5].
  - intros F. split; [exact (HFu0 F)|intros ->; left; exact box5_vwf].
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
  - intros F. split; [|intros ->; by left; exact excr_vwf5_B1].
    intros HF. exact (HFf1 F (cTree 1 0) HF (or_introl excr_vwf5_B1)).
  - rewrite written_at_spec. by_decide.
  - intros F. split; [|intros ->; by left; exact excr_vwf5_B2].
    intros HF. exact (HFf2 F (cP 1) HF (or_introl excr_vwf5_B2)).
Qed.

(** constructor_restores_exists at the [MkBox] (source-theorem
    application): the exhibited resolution is [⟨0⟩CF5] and the result
    cursor [⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]. *)
Example excr_box_restores_exists :
  ∃ i CF f, i = 0 ∧ CF = CF5 ∧ f = cBox 1 1 0 1 ∧ MRes DD Θh M5 lo0 (CMk i CF) ∧ VWF DD S5'' pR0 (CMk i CF) Box f.
Proof.
  excr_on5 (@constructor_restores_exists DD []) H.
  destruct H as (i & CF & Hcl & _ & f & Hf & Hfu & _).
  pose proof (MRes_functional _ _ _ _ M5_unique Hcl M5_res_lo0) as Hi.
  change (cBox 0 0 0 0) with (CMk 0 CF5) in Hi. injection Hi as -> ->.
  assert (f = cBox 1 1 0 1) as -> by (symmetry; exact (Hfu _ box5_vwf)).
  exists 0, CF5, (cBox 1 1 0 1). split_and!; [reflexivity|reflexivity|reflexivity|exact M5_res_lo0|exact Hf].
Qed.

(** ** 3. [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]] at [t8]'s root: mixed, two self-recursive children *)

Lemma excr_vwf8_N1 : VWF DD S8'' pRN (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (tmkp pRN 0). split; [apply mkp_valid; tag8|reflexivity]. Qed.

(** ctor_out_entry_core at the [Node] (source-theorem application, the
    core form): root branch [i = 0], [F⁺_ε = f = ⟨5⟩(⟨2⟩)]; the written
    descendant [R.(Node,1)] (the payload [MkP] at [R.(Node,1)[0]]):
    [i_{π'} = ⟨0⟩], the traversal from it over [S⁺] ends at [⟨1⟩] = [F⁺],
    which is [Front] at [S⁺] and [N' = ∅]. *)
Example excr_node_entry :
  (∀ F, FPlus DD S8'' pR (CMk 0 CF8) Tree F ↔ F = cTree 5 2) ∧ root_at (cTree 5 2) [] = Some 5 ∧
  0 ∉ written_at St8 pR ∧ 0 ∈ written_at S8'' pR ∧
  proj (CMk 0 CF8) [κN1] = Some (cP 0) ∧ MRes DD Θh M8 lf (cP 0) ∧ 0 ∈ written_at S8'' pRN ∧
  VWF DD S8'' pRN (cP 0) P (cP 1) ∧ (∀ F, FPlus DD S8'' pRN (cP 0) P F ↔ F = cP 1) ∧ Front DD Θh S8'' M8 ∅ lf (cP 1).
Proof.
  excr_on8 (@ctor_out_entry_core DD []) H.
  destruct (H 0 CF8 M8_res_Lb) as (f & _ & Hfu & _ & _ & Hall).
  assert (f = cTree 5 2) as -> by (symmetry; exact (Hfu _ node8_vwf)).
  destruct (Hall [] excr_Tree_nil) as (i0 & τ0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hnil).
  destruct (Hnil eq_refl) as (_ & _ & _ & HFu0).
  destruct (Hall [κN1] PathOf_Tree_N1) as (i1 & τ1 & Hi1 & Hτ1 & _ & _ & _ & Hres1 & _ & _ & _ & HFf1 & HFr1 & _).
  assert (Hp1 : proj (CMk 0 CF8) [κN1] = Some (cP 0)) by reflexivity.
  rewrite Hp1 in Hi1. injection Hi1 as <-. pose proof (TypeAt_functional _ _ _ _ Hτ1 excr_ty_N1) as ->.
  assert (HF : ∀ F, FPlus DD S8'' pRN (cP 0) P F ↔ F = cP 1).
  { intros F. split; [|intros ->; by left; exact excr_vwf8_N1].
    intros HF. exact (HFf1 F (cP 1) HF (or_introl excr_vwf8_N1)). }
  split_and!; [|reflexivity| | |exact Hp1|exact Hres1| |exact excr_vwf8_N1|exact HF|].
  - intros F. split; [exact (HFu0 F)|intros ->; left; exact node8_vwf].
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
  - rewrite written_at_spec. by_decide.
  - exact (proj1 (HFr1 (cP 1)) (proj2 (HF (cP 1)) eq_refl)).
Qed.

(** Items 3 and 4 of lem:constructor-restores are vacuous at the [MkBox]
    and the [Node] (predicate-only): their outputs have [N' = ∅] and the
    output [U] only at [ε] ([{L_o^{R_o}}], [{L^R}]). *)
Example excr_box_node_vacuous :
  ac_N ΩBe = ∅ ∧ ac_N Ωf = ∅ ∧
  (∀ π' Lu, π' ≠ [] → MkLoc Lu (pos_extend pR0 π') ∉ ac_U ΩBe) ∧
  (∀ π' Lu, π' ≠ [] → MkLoc Lu (pos_extend pR π') ∉ ac_U Ωf).
Proof.
  split_and!; [reflexivity|reflexivity| |].
  - intros π' Lu Hne Hin. simpl in Hin. apply elem_of_singleton in Hin.
    apply (f_equal (λ x, length (pos_path (loc_pos x)))) in Hin. simpl in Hin. destruct π'; [done|simpl in Hin; lia].
  - intros π' Lu Hne Hin. simpl in Hin. apply elem_of_singleton in Hin.
    apply (f_equal (λ x, length (pos_path (loc_pos x)))) in Hin. simpl in Hin. destruct π'; [done|simpl in Hin; lia].
Qed.

(** ** 4. A retained consumable whose field type has a further nonempty path: a second declaration list

    At Foundations' [DD] every retained factored consumable has field type
    [P] (see the header). [excr_DDw] adds [data Q = Q0 | Q1 P] and
    [data W = WE | WC Q W]: [WC]'s factored field [Q] has the further path
    [(Q1,1)], which a [Q0] value does not read. The derivation is
    [let y = WE L2^R in WC L^R [L^{R.(WC,1)}; y]] at [Θ_w = {R : W}], its
    input [C = {L1^R ↦ advanceField(L^R, WC, 1, Q@L^{R.(WC,1)}),
    L2^R ↦ advanceTags(L1^R, WC)}], [Σ = U = {L^{R.(WC,1)}}],
    [N = {L^R, L1^R, L2^R, L2^{R.(WC,1)}, L2^{R.(WC,1).(Q1,1)}}], [A] the
    constant family [L2]; the output [U = {L^R}]. [J] is the [WE] at [[0]].
    Store: [Q0] at [R.(WC,1)[0]]; map [L^R ↦ ⟨0⟩(⟨0⟩(⟨0⟩))],
    [L1^R ↦ ⟨0⟩(⟨1⟩(⟨0⟩))], [L2^R ↦ ⟨1⟩(⟨1⟩(⟨0⟩))]; all fourteen clauses of
    [StoreWF] are proved here. *)

Local Notation tPw := (MkTy 60).
Local Notation tQw := (MkTy 61).
Local Notation tWw := (MkTy 62).
Local Notation cPw := (MkCon 60).
Local Notation cQ0 := (MkCon 61).
Local Notation cQ1 := (MkCon 62).
Local Notation cWE := (MkCon 63).
Local Notation cWC := (MkCon 64).
Local Notation κQ := (MkKey (MkCon 62) 1).
Local Notation κW := (MkKey (MkCon 64) 1).
Local Notation Rw := (MkRegion 60).
Local Notation Lw := (MkAtom 60).
Local Notation L1w := (MkAtom 61).
Local Notation L2w := (MkAtom 62).
Local Notation vyw := (MkVar 60).
Local Notation p0w := (MkPos (MkRegion 60) []).
Local Notation pqw := (MkPos (MkRegion 60) [MkKey (MkCon 64) 1]).
Local Notation ppw := (MkPos (MkRegion 60) [MkKey (MkCon 64) 1; MkKey (MkCon 62) 1]).
Local Notation lw0 := (MkLoc (MkAtom 60) (MkPos (MkRegion 60) [])).
Local Notation lwq := (MkLoc (MkAtom 60) (MkPos (MkRegion 60) [MkKey (MkCon 64) 1])).
Local Notation l1w := (MkLoc (MkAtom 61) (MkPos (MkRegion 60) [])).
Local Notation l2w := (MkLoc (MkAtom 62) (MkPos (MkRegion 60) [])).
Local Notation l2q := (MkLoc (MkAtom 62) (MkPos (MkRegion 60) [MkKey (MkCon 64) 1])).
Local Notation l2p := (MkLoc (MkAtom 62) (MkPos (MkRegion 60) [MkKey (MkCon 64) 1; MkKey (MkCon 62) 1])).

Definition excr_DDw : Decls := [
  MkDataDecl tPw [(cPw, [])];
  MkDataDecl tQw [(cQ0, []); (cQ1, [tPw])];
  MkDataDecl tWw [(cWE, []); (cWC, [tQw; tWw])]
].

Ltac excr_ctors_inv H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [excr_DDw] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Definition excr_rank (τ : Ty) : nat := match ty_id τ with 62 => 2 | 61 => 1 | _ => 0 end.

Lemma excr_DDw_Packs τ τ' : Packs excr_DDw τ τ' → excr_rank τ' < excr_rank τ.
Proof.
  intros (K & τs & Hc & Hin & Hne). excr_ctors_inv Hc; list_mem Hin; simplify_eq/=;
    unfold excr_rank; cbn; lia || by destruct Hne.
Qed.

Theorem excr_DDw_wf : WfDecl excr_DDw.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [excr_DDw] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [excr_DDw] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 0.
    + ordered 1.
    + ordered 0.
    + ordered 1.
  - apply (Packs_acyclic_of_rank excr_rank), excr_DDw_Packs.
  - intros d Hd. cbv delta [excr_DDw] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Definition excr_Θw : Theta := {[Rw := tWw]}.

Lemma excr_paths_P π : PathOf excr_DDw tPw π ↔ π = [].
Proof. rewrite <-(paths_of_spec _ _ excr_DDw_wf). change (paths_of excr_DDw tPw) with [@nil Key]. set_solver. Qed.
Lemma excr_paths_Q π : PathOf excr_DDw tQw π ↔ π = [] ∨ π = [κQ].
Proof. rewrite <-(paths_of_spec _ _ excr_DDw_wf). change (paths_of excr_DDw tQw) with [[]; [κQ]]. set_solver. Qed.
Lemma excr_paths_W π : PathOf excr_DDw tWw π ↔ π = [] ∨ π = [κW] ∨ π = [κW; κQ].
Proof.
  rewrite <-(paths_of_spec _ _ excr_DDw_wf). change (paths_of excr_DDw tWw) with [[]; [κW]; [κW; κQ]]. set_solver.
Qed.

Lemma excr_PW1 : PathOf excr_DDw tWw [κW].
Proof. apply excr_paths_W. tauto. Qed.
Lemma excr_PW2 : PathOf excr_DDw tWw [κW; κQ].
Proof. apply excr_paths_W. tauto. Qed.
Lemma excr_PQ1 : PathOf excr_DDw tQw [κQ].
Proof. apply excr_paths_Q. tauto. Qed.
Lemma excr_tyW1 : TypeAt excr_DDw tWw [κW] tQw.
Proof. apply type_at_exact_spec. reflexivity. Qed.
Lemma excr_tyW2 : TypeAt excr_DDw tWw [κW; κQ] tPw.
Proof. apply type_at_exact_spec. reflexivity. Qed.

Lemma excr_tof_Q : TypeOfField excr_DDw cQ1 1 tPw.
Proof. apply (TypeOfField_of_InCtors tQw _ [tPw]); [apply wf_names_unique, excr_DDw_wf| |lia|done]. by_decide. Qed.
Lemma excr_tof_W : TypeOfField excr_DDw cWC 1 tQw.
Proof. apply (TypeOfField_of_InCtors tWw _ [tQw; tWw]); [apply wf_names_unique, excr_DDw_wf| |lia|done]. by_decide. Qed.

Lemma excr_Fac_P κ : ¬ InFac excr_DDw tPw κ.
Proof.
  intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
  excr_ctors_inv Hc; destruct j as [|[|j]]; simplify_eq/=; done || lia.
Qed.
Lemma excr_Fac_Q κ : InFac excr_DDw tQw κ ↔ κ = κQ.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    excr_ctors_inv Hc; destruct j as [|[|j]]; simplify_eq/=; done || lia.
  - intros ->. exists [tPw], tPw. split_and!; [by_decide|done|done|done].
Qed.
Lemma excr_Fac_W κ : InFac excr_DDw tWw κ ↔ κ = κW.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    excr_ctors_inv Hc; destruct j as [|[|[|j]]]; simplify_eq/=; done || lia.
  - intros ->. exists [tQw; tWw], tQw. split_and!; [by_decide|done|done|done].
Qed.

(** The cursors: [⟨k⟩] at [P], [⟨j⟩(⟨k⟩)] at [Q], [⟨i⟩(⟨j⟩(⟨k⟩))] at [W]. *)
Definition excr_cP (k : nat) : cursor := CMk k ∅.
Definition excr_cQ (j k : nat) : cursor := CMk j {[κQ := excr_cP k]}.
Definition excr_cW (i j k : nat) : cursor := CMk i {[κW := excr_cQ j k]}.

Lemma excr_cP_IsCursor k : IsCursor excr_DDw tPw (excr_cP k).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, tPw)).
  - intros κ. rewrite lookup_empty. split; [by intros []|intros H; by apply excr_Fac_P in H].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

Lemma excr_cQ_IsCursor j k : IsCursor excr_DDw tQw (excr_cQ j k).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, tPw)).
  - intros κ. rewrite excr_Fac_Q. destruct (decide (κ = κQ)) as [->|Hne].
    + rewrite lookup_singleton. split; [done|by eexists].
    + rewrite lookup_singleton_ne by done. split; [by intros []|done].
  - intros κ c'. destruct (decide (κ = κQ)) as [->|Hne]; [intros; apply excr_tof_Q|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. destruct (decide (κ = κQ)) as [->|Hne].
    + rewrite lookup_singleton. intros [= <-]. apply excr_cP_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.

Lemma excr_cW_IsCursor i j k : IsCursor excr_DDw tWw (excr_cW i j k).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, tQw)).
  - intros κ. rewrite excr_Fac_W. destruct (decide (κ = κW)) as [->|Hne].
    + rewrite lookup_singleton. split; [done|by eexists].
    + rewrite lookup_singleton_ne by done. split; [by intros []|done].
  - intros κ c'. destruct (decide (κ = κW)) as [->|Hne]; [intros; apply excr_tof_W|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. destruct (decide (κ = κW)) as [->|Hne].
    + rewrite lookup_singleton. intros [= <-]. apply excr_cQ_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.

(** *** The contexts, the term and the derivation *)

Definition excr_Aw (L : Atom) : AEnv := {[Rw := Started (fam_const excr_DDw tWw L)]}.
Definition excr_Cw : CEnv := {[l1w := LAdvField lw0 cWC 1 (MkLTy tQw lwq); l2w := LAdvTags l1w cWC]}.
Definition excr_Σw0 : LocSet := {[lwq]}.
Definition excr_Σw1 : LocSet := excr_Σw0 ∪ {[l2w]}.
Definition excr_Γw1 : TEnv := <[vyw := MkLTy tWw l2w]> ∅.
Definition excr_Nw0 : LocSet := {[lw0; l1w; l2w; l2q; l2p]}.
Definition excr_Nw1 : LocSet := {[lw0; l1w]}.
Definition excr_Uw0 : LocSet := {[lwq]}.
Definition excr_Uw1 : LocSet := {[lwq; l2w]}.
Definition excr_Uwf : LocSet := {[lw0]}.
Definition excr_Gw0 : TyCtx := MkTyCtx ∅ excr_Σw0 excr_Cw.
Definition excr_Gw1 : TyCtx := MkTyCtx excr_Γw1 excr_Σw1 excr_Cw.
Definition excr_Ωw0 : AlCtx := MkAlCtx (excr_Aw L2w) excr_Nw0 excr_Uw0.
Definition excr_Ωw1 : AlCtx := MkAlCtx (excr_Aw L2w) excr_Nw1 excr_Uw1.
Definition excr_Ωwf : AlCtx := MkAlCtx (excr_Aw Lw) ∅ excr_Uwf.
Definition excr_tWl : LTy := MkLTy tWw lw0.
Definition excr_ewc : Expr := EData cWC lw0 [VLoc lwq; VVar vyw].
Definition excr_ew : Expr := ELet vyw (MkLTy tWw l2w) (EData cWE l2w []) excr_ewc.

Definition excr_jw (v : Val) (t : LTy) : EJ := MkEJ excr_Θw excr_Gw1 excr_Ωw1 (EVal v) t excr_Ωw1.
Definition excr_twc : rtree TLabel :=
  RNode (MkTLabel (RData [tQw; tWw] [L1w] [L2w]) (JExp (MkEJ excr_Θw excr_Gw1 excr_Ωw1 excr_ewc excr_tWl excr_Ωwf)))
    [leaf RConcLoc (excr_jw (VLoc lwq) (MkLTy tQw lwq)); leaf RVar (excr_jw (VVar vyw) (MkLTy tWw l2w))].
Definition excr_twe : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ excr_Θw excr_Gw0 excr_Ωw0 (EData cWE l2w []) (MkLTy tWw l2w) excr_Ωw1).
Definition excr_tw : rtree TLabel :=
  RNode (MkTLabel (RLet excr_Ωw1) (JExp (MkEJ excr_Θw excr_Gw0 excr_Ωw0 excr_ew excr_tWl excr_Ωwf)))
    [excr_twe; excr_twc].

Ltac excr_wunf := unfold excr_Ωw0, excr_Ωw1, excr_Ωwf, excr_Gw0, excr_Gw1, excr_Γw1, excr_Σw1, excr_Σw0, excr_Cw,
  excr_Nw0, excr_Nw1, excr_Uw0, excr_Uw1, excr_Uwf in *.

(** [WE L2^R], the node [J]. *)
Lemma excr_valid_twe : TValid excr_DDw [] excr_twe.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] tWw) with 0. simpl. split_and!.
  - done.
  - by_decide.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - excr_wunf. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply excr_paths_W in Hp as [->|[-> | ->]]; [done| |];
      excr_wunf; simpl in Hin; set_unfold in Hin; repeat destruct Hin as [Hin|Hin]; simplify_eq;
      (split; [done|eexists _, _, _; split; [reflexivity|done]]).
  - intros H. lia.
  - intros _. exists L2w. split_and!; [done|obs|excr_wunf; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. excr_wunf. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [-> | ->];
        (split_and!; [set_solver|done|intros a Ha; set_unfold in Ha; done|]);
        intros (K' & j' & π' & _ & _ & Heq); discriminate Heq.
    + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[[[-> | ->] | ->] | ->] | ->];
        [set_solver|set_solver|done| |].
      * exfalso. apply Hn. exists cWC, 1, []. split_and!; [exact excr_PW1|done|reflexivity].
      * exfalso. apply Hn. exists cWC, 1, [κQ]. split_and!; [exact excr_PW2|done|reflexivity].
  - intros x. excr_wunf. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [-> | ->]; [left|by right].
      split_and!; [set_solver|intros jj H1 H2; lia|intros a Ha; by apply elem_of_nil in Ha].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma excr_valid_var x t :
  excr_Γw1 !! x = Some t → lty_loc t ∈ excr_Σw1 → TyAt excr_DDw excr_Θw (loc_pos (lty_loc t)) (lty_ty t) →
  TValid excr_DDw [] (leaf RVar (excr_jw (VVar x) t)).
Proof. intros H1 H2 H3. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity. Qed.

(** [WC L^R [L^{R.(WC,1)}; y]]: one factored field, one self-recursive child. *)
Lemma excr_valid_twc : TValid excr_DDw [] excr_twc.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [tQw; tWw] tWw) with 1. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists L1w, Lw, tQw. split_and!; reflexivity.
    + intros _. exists L2w, L1w. split_and!; reflexivity.
    + intros k H1 H2. lia.
    + excr_wunf. set_solver.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. excr_wunf. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x Hx. excr_wunf. set_unfold in Hx. by repeat destruct Hx as [Hx|Hx]; subst x.
    + intros _. exists L2w. split; [reflexivity|obs].
    + intros H. simpl in H. lia.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. excr_wunf. set_solver.
    + intros tt a Ha. destruct tt as [|tt]; simpl in Ha; simplify_eq; excr_wunf; set_solver.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. by apply fam_const_Some in Hf as [_ ?].
    + intros x. excr_wunf. split; [set_solver|]. intros (Hx & Hne & Hn & _). set_unfold in Hx.
      destruct Hx as [-> | ->]; [done|]. exfalso. by apply (Hn L1w); [left|].
    + intros x. excr_wunf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & Hn)| ->]; [|set_solver]. exfalso. set_unfold in Hx.
        destruct Hx as [-> | ->]; [exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl)|by apply (Hn L2w); [left|]].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [tQw; tWw] (lty_ty excr_tWl) = 1) by reflexivity. rewrite Hm.
    destruct i as [|[|i]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [|intros _; exists tQw; split; [done|eprem]|intros ?; lia].
      apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|excr_wunf; set_solver|tyat|reflexivity].
    + split_and!; [apply excr_valid_var; [reflexivity|excr_wunf; set_solver|tyat]|intros ?; lia|].
      intros _. exists L2w. split; [done|]. eprem.
Qed.

Lemma excr_valid_tw : TValid excr_DDw [] excr_tw.
Proof.
  apply adequacy_Let. exists excr_twe, excr_twc.
  split_and!; [done|apply excr_valid_twe|apply excr_valid_twc|eprem|eprem].
Qed.

Lemma excr_cc_tw : ClauseComplete excr_tw.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) excr_tw)
    by (unfold excr_tw, excr_twe, excr_twc, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma excr_sb_w : SinglyBoundAgainst excr_ew [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma excr_out_w : ∀ y, y ∈ ac_U excr_Ωwf → pos_path (loc_pos y) = [].
Proof. intros y Hy. simpl in Hy. unfold excr_Uwf in Hy. by apply elem_of_singleton in Hy as ->. Qed.

Lemma excr_HJw : label_at excr_tw [0] =
  Some (MkTLabel (RData [] [] [])
    (JExp (MkEJ excr_Θw excr_Gw0 excr_Ωw0 (EData cWE l2w []) (MkLTy tWw l2w) excr_Ωw1))).
Proof. reflexivity. Qed.

Lemma excr_obs_w : Observe excr_DDw excr_Θw (excr_Aw L2w) Rw [] (OLoc l2w).
Proof. apply observe_spec. reflexivity. Qed.

Lemma excr_AOfSort_w : AOfSort excr_DDw excr_Θw (excr_Aw L2w).
Proof.
  intros R' f Hf. unfold excr_Aw in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists tWw. split; [done|].
  intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
Qed.

(** *** The root input's store and map *)

Definition excr_Sw : Store := [(MkAddr pqw 0, cQ0)].
Definition excr_Mw : MEnv := {[lw0 := excr_cW 0 0 0; l1w := excr_cW 0 1 0; l2w := excr_cW 1 1 0]}.
Definition excr_CFw : gmap Key cursor := {[κW := excr_cQ 1 0]}.
Definition excr_Sw' : Store := snoc excr_Sw (MkAddr p0w 1) cWE.

Lemma excr_res_lw0 : MRes excr_DDw excr_Θw excr_Mw lw0 (excr_cW 0 0 0).
Proof. apply (MRes_at _ _ _ _ _ tWw tWw); [reflexivity|reflexivity|constructor]. Qed.
Lemma excr_res_l1w : MRes excr_DDw excr_Θw excr_Mw l1w (excr_cW 0 1 0).
Proof. apply (MRes_at _ _ _ _ _ tWw tWw); [reflexivity|reflexivity|constructor]. Qed.
Lemma excr_res_l2w : MRes excr_DDw excr_Θw excr_Mw l2w (excr_cW 1 1 0).
Proof. apply (MRes_at _ _ _ _ _ tWw tWw); [reflexivity|reflexivity|constructor]. Qed.
Lemma excr_res_lwq : MRes excr_DDw excr_Θw excr_Mw lwq (excr_cQ 0 0).
Proof.
  exists [], [κW], tWw, tWw, (excr_cW 0 0 0).
  split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact excr_PW1|reflexivity].
Qed.
Lemma excr_res_l2q : MRes excr_DDw excr_Θw excr_Mw l2q (excr_cQ 1 0).
Proof.
  exists [], [κW], tWw, tWw, (excr_cW 1 1 0).
  split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact excr_PW1|reflexivity].
Qed.
Lemma excr_res_l2p : MRes excr_DDw excr_Θw excr_Mw l2p (excr_cP 0).
Proof.
  exists [], [κW; κQ], tWw, tWw, (excr_cW 1 1 0).
  split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact excr_PW2|reflexivity].
Qed.

Lemma excr_Mw_unique : MAtomsUnique excr_Mw.
Proof.
  intros l1 l2 c1 c2 H1 H2 Ha. unfold excr_Mw in H1, H2. map_cases H1; map_cases H2;
    first [reflexivity | (simpl in Ha; injection Ha as Ha; discriminate Ha)].
Qed.

Lemma excr_Mw_wf : MWF excr_DDw excr_Θw excr_Mw.
Proof.
  split; [|exact excr_Mw_unique]. intros l c Hl. unfold excr_Mw in Hl.
  map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply excr_cW_IsCursor].
Qed.

Lemma excr_Sw_wo : WriteOnce excr_Sw.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma excr_wlog_w : WLog (AllocPos excr_DDw excr_Θw excr_Mw) excr_Sw.
Proof.
  split; [|exact excr_Sw_wo]. intros e He. apply elem_of_list_singleton in He as ->. simpl.
  exists Lw, (excr_cQ 0 0). exact excr_res_lwq.
Qed.

(** The [Q0] at [R.(WC,1)[0]], from [⟨0⟩(⟨0⟩)] to [⟨1⟩(⟨0⟩)]: it reads no
    cell at [(Q1,1)]. *)
Definition excr_tq0 : vtree :=
  VNode (VInst pqw 0 {[κQ := excr_cP 0]} tQw cQ0 [] 0 0 0 [excr_cQ 0 0] [] [excr_cQ 1 0]) [].

(** [J]'s own traversal over [S⁺]: the [WE] at [R[1]]. *)
Definition excr_twe_v : vtree :=
  VNode (VInst p0w 1 excr_CFw tWw cWE [] 0 0 0 [excr_cW 1 1 0] [] [excr_cW 2 1 0]) [].

Lemma excr_valid_tq0 S : TagAt S pqw 0 cQ0 → Valid excr_DDw S excr_tq0.
Proof.
  intros HT. pose proof (excr_cQ_IsCursor 0 0) as Hc0. pose proof (excr_cQ_IsCursor 1 0) as Hc1.
  constructor.
  - split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
      first [assumption|by_decide|reflexivity
            |(intros j0 dj gj Hd Hg; destruct j0 as [|j0]; cbn in Hd, Hg; simplify_eq)
            |(intros dm Hd; cbn in Hd; simplify_eq; reflexivity)].
  - reflexivity.
  - by intros ? ?%not_elem_of_nil.
Qed.

Lemma excr_valid_twe_v : Valid excr_DDw excr_Sw' excr_twe_v.
Proof.
  assert (HT : TagAt excr_Sw' p0w 1 cWE) by (split; [by_decide|by exists 1]).
  pose proof (excr_cW_IsCursor 1 1 0) as Hc0. pose proof (excr_cW_IsCursor 2 1 0) as Hc1.
  constructor.
  - split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
      first [assumption|by_decide|reflexivity
            |(intros j0 dj gj Hd Hg; destruct j0 as [|j0]; cbn in Hd, Hg; simplify_eq)
            |(intros dm Hd; cbn in Hd; simplify_eq; reflexivity)].
  - reflexivity.
  - by intros ? ?%not_elem_of_nil.
Qed.

Lemma excr_tq0_S : Valid excr_DDw excr_Sw excr_tq0.
Proof. apply excr_valid_tq0. split; [by_decide|by exists 0]. Qed.
Lemma excr_tq0_S' : Valid excr_DDw excr_Sw' excr_tq0.
Proof. apply excr_valid_tq0. split; [by_decide|by exists 0]. Qed.

Lemma excr_vwf_lwq : VWF excr_DDw excr_Sw pqw (excr_cQ 0 0) tQw (excr_cQ 1 0).
Proof. apply VWF_iff_tree. exists excr_tq0. split; [exact excr_tq0_S|reflexivity]. Qed.
Lemma excr_vwf_lwq' : VWF excr_DDw excr_Sw' pqw (excr_cQ 0 0) tQw (excr_cQ 1 0).
Proof. apply VWF_iff_tree. exists excr_tq0. split; [exact excr_tq0_S'|reflexivity]. Qed.
Lemma excr_vwf_twe : VWF excr_DDw excr_Sw' p0w (CMk 1 excr_CFw) tWw (excr_cW 2 1 0).
Proof. apply VWF_iff_tree. exists excr_twe_v. split; [exact excr_valid_twe_v|reflexivity]. Qed.

Lemma excr_w_written ρ i : i ∈ written_at excr_Sw ρ ↔ ρ = pqw ∧ i = 0.
Proof.
  rewrite written_at_spec. change (Store.addrs excr_Sw) with [MkAddr pqw 0]. rewrite elem_of_list_singleton. split.
  - intros [= -> ->]. done.
  - intros [-> ->]. done.
Qed.

Lemma excr_w_obs_cases R π E :
  Observe excr_DDw excr_Θw (excr_Aw L2w) R π (OLoc E) →
  (R = Rw ∧ π = [] ∧ E = l2w) ∨ (R = Rw ∧ π = [κW] ∧ E = l2q) ∨ (R = Rw ∧ π = [κW; κQ] ∧ E = l2p).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - unfold excr_Aw in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold excr_Aw in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold excr_Θw in HΘ. rewrite lookup_singleton in HΘ. injection HΘ as <-.
    injection HE as ->. apply excr_paths_W in Hp as [->|[-> | ->]]; [left|right; left|right; right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma excr_w_N_res l c : l ∈ excr_Nw0 → MRes excr_DDw excr_Θw excr_Mw l c →
  (l = lw0 ∧ c = excr_cW 0 0 0) ∨ (l = l1w ∧ c = excr_cW 0 1 0) ∨ (l = l2w ∧ c = excr_cW 1 1 0) ∨
  (l = l2q ∧ c = excr_cQ 1 0) ∨ (l = l2p ∧ c = excr_cP 0).
Proof.
  intros Hn Hc. unfold excr_Nw0 in Hn. set_unfold in Hn. destruct Hn as [[[[-> | ->] | ->] | ->] | ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ excr_Mw_unique Hc excr_res_lw0).
  - right; left. split; [done|]. exact (MRes_functional _ _ _ _ excr_Mw_unique Hc excr_res_l1w).
  - right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ excr_Mw_unique Hc excr_res_l2w).
  - right; right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ excr_Mw_unique Hc excr_res_l2q).
  - right; right; right; right. split; [done|]. exact (MRes_functional _ _ _ _ excr_Mw_unique Hc excr_res_l2p).
Qed.

Lemma excr_end_lwq : EndOf excr_DDw excr_Θw excr_Sw excr_Mw lwq (excr_cQ 1 0).
Proof. exists (excr_cQ 0 0), tQw. split_and!; [exact excr_res_lwq|tyat|exact excr_vwf_lwq]. Qed.

Lemma excr_w_bound_cases lx c : MemBoundary excr_DDw excr_Θw excr_Sw excr_Mw excr_Nw0 excr_Uw0 lx c →
  (lx = lw0 ∧ c = excr_cW 0 0 0) ∨ (lx = l1w ∧ c = excr_cW 0 1 0) ∨ (lx = l2w ∧ c = excr_cW 1 1 0) ∨
  (lx = l2q ∧ c = excr_cQ 1 0) ∨ (lx = l2p ∧ c = excr_cP 0) ∨ (lx = lwq ∧ c = excr_cQ 1 0).
Proof.
  intros [[Hn Hc]|[Hu He]].
  - destruct (excr_w_N_res _ _ Hn Hc) as [H|[H|[H|[H|H]]]]; tauto.
  - unfold excr_Uw0 in Hu. apply elem_of_singleton in Hu as ->. right; right; right; right; right. split; [done|].
    exact (EndOf_functional _ _ _ _ _ excr_DDw_wf excr_Mw_unique He excr_end_lwq).
Qed.

Lemma excr_front_l2w : Front excr_DDw excr_Θw excr_Sw excr_Mw excr_Nw0 l2w (excr_cW 1 1 0).
Proof. apply Front_pending; [unfold excr_Nw0; set_solver|exact excr_res_l2w]. Qed.
Lemma excr_front_l2q : Front excr_DDw excr_Θw excr_Sw excr_Mw excr_Nw0 l2q (excr_cQ 1 0).
Proof. apply Front_pending; [unfold excr_Nw0; set_solver|exact excr_res_l2q]. Qed.
Lemma excr_front_l2p : Front excr_DDw excr_Θw excr_Sw excr_Mw excr_Nw0 l2p (excr_cP 0).
Proof. apply Front_pending; [unfold excr_Nw0; set_solver|exact excr_res_l2p]. Qed.

Lemma excr_FieldPred_Cw a b : FieldPred excr_Cw a b → a = lw0 ∧ b = l1w.
Proof.
  intros (_ & K & k & t & Hb). unfold excr_Cw in Hb.
  apply lookup_insert_Some in Hb as [[<- Hb]|[_ Hb]]; [injection Hb as <-; done|].
  apply lookup_singleton_Some in Hb as [<- Hb]. discriminate Hb.
Qed.

Lemma excr_FieldJoined_Cw ρ x y : FieldJoined excr_Cw ρ x y → x = y ∨ (x = lw0 ∧ y = l1w) ∨ (x = l1w ∧ y = lw0).
Proof.
  intros (ls & l0 & lk & ((Hne & _ & _) & Hf) & Hh & Hl & Hxy).
  destruct ls as [|a [|b [|c ls]]]; [done| | |].
  - simpl in Hh, Hl. injection Hh as <-. injection Hl as <-. left. by destruct Hxy as [[-> ->]|[-> ->]].
  - simpl in Hh, Hl. injection Hh as <-. injection Hl as <-.
    destruct (excr_FieldPred_Cw _ _ (Hf 0 _ _ eq_refl eq_refl)) as [-> ->]. right.
    destruct Hxy as [[-> ->]|[-> ->]]; tauto.
  - exfalso. destruct (excr_FieldPred_Cw _ _ (Hf 0 _ _ eq_refl eq_refl)) as [_ ->].
    destruct (excr_FieldPred_Cw _ _ (Hf 1 _ _ eq_refl eq_refl)) as [Hb _]. discriminate Hb.
Qed.

Lemma excr_joined_w x y : (x = lw0 ∧ y = l1w) ∨ (x = l1w ∧ y = lw0) → FieldJoined excr_Cw p0w x y.
Proof.
  intros Hxy. exists [lw0; l1w], lw0, l1w. split_and!; [|done|done|destruct Hxy as [[-> ->]|[-> ->]]; tauto].
  assert (Hp : FieldPred excr_Cw lw0 l1w) by (split; [done|]; by do 3 eexists).
  split.
  - split_and!; [done|repeat constructor|]. intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done.
    injection Ha as <-. injection Hb as <-. by apply FieldPred_Pred.
  - intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done. injection Ha as <-. by injection Hb as <-.
Qed.

(** *** All fourteen clauses of [StoreWF] at the root input *)

Lemma excr_w_complete : Complete excr_DDw excr_Θw excr_Sw excr_Mw excr_Σw0.
Proof.
  intros l Hl. unfold excr_Σw0 in Hl. apply elem_of_singleton in Hl as ->.
  exists (excr_cQ 0 0). split; [exact excr_res_lwq|]. exists tQw, (excr_cQ 1 0). split; [tyat|exact excr_vwf_lwq].
Qed.

Lemma excr_w_creal : CReal excr_DDw excr_Θw excr_Sw excr_Cw excr_Mw.
Proof.
  intros l le Hl. unfold excr_Cw in Hl. map_cases Hl.
  - apply Realizes_Field_iff. split; [done|]. exists (excr_cW 0 1 0), (excr_cW 0 0 0), (excr_cQ 0 0), (excr_cQ 1 0).
    split_and!; [exact excr_res_l1w|exact excr_res_lw0|reflexivity|exact excr_vwf_lwq|reflexivity].
  - apply Realizes_Tags_iff. split; [done|]. exists (excr_cW 1 1 0), (excr_cW 0 1 0).
    split_and!; [exact excr_res_l2w|exact excr_res_l1w|reflexivity].
Qed.

Lemma excr_w_allocwf : AllocWF excr_DDw excr_Θw excr_Sw excr_Mw (excr_Aw L2w) excr_Nw0.
Proof.
  split.
  - intros R HR. unfold excr_Aw in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (excr_w_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]].
    + exists (excr_cW 1 1 0), tWw. split_and!; [exact excr_res_l2w|tyat| |].
      * intros Hn. exfalso. apply Hn. unfold excr_Nw0. set_solver.
      * intros _. unfold EntryPending. by_decide.
    + exists (excr_cQ 1 0), tQw. split_and!; [exact excr_res_l2q|tyat| |].
      * intros Hn. exfalso. apply Hn. unfold excr_Nw0. set_solver.
      * intros _. unfold EntryPending. by_decide.
    + exists (excr_cP 0), tPw. split_and!; [exact excr_res_l2p|tyat| |].
      * intros Hn. exfalso. apply Hn. unfold excr_Nw0. set_solver.
      * intros _. unfold EntryPending. by_decide.
Qed.

Lemma excr_w_nursery : Nursery excr_DDw excr_Θw excr_Sw excr_Mw excr_Nw0.
Proof.
  intros l Hl. unfold excr_Nw0 in Hl. set_unfold in Hl. destruct Hl as [[[[-> | ->] | ->] | ->] | ->].
  - exists (excr_cW 0 0 0). split; [exact excr_res_lw0|]. intros [[=] _]%excr_w_written.
  - exists (excr_cW 0 1 0). split; [exact excr_res_l1w|]. intros [[=] _]%excr_w_written.
  - exists (excr_cW 1 1 0). split; [exact excr_res_l2w|]. intros [[=] _]%excr_w_written.
  - exists (excr_cQ 1 0). split; [exact excr_res_l2q|]. intros [_ [=]]%excr_w_written.
  - exists (excr_cP 0). split; [exact excr_res_l2p|]. intros [[=] _]%excr_w_written.
Qed.

Lemma excr_w_walk : ClaimsWalk excr_DDw excr_Θw excr_Sw excr_Mw excr_Uw0.
Proof.
  intros l Hl. unfold excr_Uw0 in Hl. apply elem_of_singleton in Hl as ->.
  exists (excr_cQ 0 0). split_and!; [exact excr_res_lwq|by apply excr_w_written|].
  exists tQw, (excr_cQ 1 0). split; [tyat|exact excr_vwf_lwq].
Qed.

Lemma excr_w_cover : ClaimsCover excr_DDw excr_Θw excr_Sw excr_Mw excr_Uw0.
Proof.
  intros ρ i _ [-> ->]%excr_w_written.
  exists lwq, [], tQw, (excr_cQ 0 0), (excr_cQ 1 0), 0, 1. split_and!;
    [unfold excr_Uw0; set_solver|tyat|constructor|reflexivity|exact excr_res_lwq|exact excr_end_lwq
    |reflexivity|reflexivity|lia|lia].
Qed.

Lemma excr_w_disjoint : ClaimsDisjoint excr_DDw excr_Θw excr_Sw excr_Mw excr_Uw0.
Proof.
  intros l1 l2 X1 X2 Hl1 Hl2 Hne. exfalso. apply Hne. unfold excr_Uw0 in Hl1, Hl2.
  apply elem_of_singleton in Hl1 as ->. by apply elem_of_singleton in Hl2 as ->.
Qed.

(** swf:chains: [L^R] and [L1^R] (root index [0]) are field-joined; [L2^R]
    (root index [1]) is joined with neither. *)
Lemma excr_w_chains : Chains excr_DDw excr_Θw excr_Cw (excr_Aw L2w) excr_Mw excr_Nw0.
Proof.
  split_and!.
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (excr_w_N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
      destruct (excr_w_N_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
      simpl in Hp; try discriminate Hp; simpl; split; intros H.
    all: first [ by apply FieldJoined_refl | apply excr_joined_w; tauto | discriminate H | reflexivity
               | (exfalso; destruct (excr_FieldJoined_Cw _ _ _ H) as [Hxy|[[Hx' Hy']|[Hx' Hy']]]; discriminate) ].
  - intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold excr_Cw in H1, H2. map_cases H1; map_cases H2;
      simpl in S1, S2; congruence.
  - intros R π E HO HE (l1 & le & Hl1 & Hs). unfold excr_Cw in Hl1. map_cases Hl1; simpl in Hs; injection Hs as <-;
      destruct (excr_w_obs_cases _ _ _ HO) as [(_ & _ & H)|[(_ & _ & H)|(_ & _ & H)]]; discriminate H.
Qed.

Lemma excr_w_entrymax : EntryMax excr_DDw excr_Θw (excr_Aw L2w) excr_Mw excr_Nw0.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (excr_w_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]];
    destruct (excr_w_N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
    simpl in Hpx; try discriminate Hpx.
  all: first [ rewrite (MRes_functional _ _ _ _ excr_Mw_unique HcE excr_res_l2w)
             | rewrite (MRes_functional _ _ _ _ excr_Mw_unique HcE excr_res_l2q)
             | rewrite (MRes_functional _ _ _ _ excr_Mw_unique HcE excr_res_l2p) ]; cbn; lia.
Qed.

Lemma excr_w_order : NodeOrder excr_DDw excr_Θw excr_Sw excr_Mw excr_Uw0.
Proof.
  apply NodeOrder_intro; [exact excr_DDw_wf|exact excr_Mw_unique|]. intros lu Hlu.
  unfold excr_Uw0 in Hlu. apply elem_of_singleton in Hlu as ->.
  exists (excr_cQ 0 0), tQw, (excr_cQ 1 0), excr_tq0.
  split_and!; [exact excr_res_lwq|tyat|exact excr_tq0_S|reflexivity|].
  intros t' a Ht' Ha Hne. unfold excr_tq0 in Ht'. cbn in Ht'. apply elem_of_list_singleton in Ht' as ->.
  exfalso. apply Hne. cbn in Ha. set_solver.
Qed.

(** swf:cursor-cut: one written cell, so no pair of distinct cells. *)
Lemma excr_w_cut : CursorCut excr_DDw excr_Θw excr_Sw excr_Mw excr_Nw0 excr_Uw0.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 _ _ _ _ _ Hk1 Hk2 Hi1 Hlt Hi2 Hle. exfalso.
  apply excr_w_written in Hi1 as [Hp1 ->]. apply excr_w_written in Hi2 as [Hp2 ->].
  rewrite <-Hp1 in Hp2. unfold Below in Hp2. apply pos_extend_inj in Hp2.
  assert (π3 = []) as -> by (apply (app_inv_head π1); rewrite app_nil_r; done).
  rewrite app_nil_r in Hk2. rewrite Hk1 in Hk2. injection Hk2 as <-. lia.
Qed.

(** swf:straddler: [L2^R] and [L2^{R.(WC,1)}] span and are their own chain
    roots; [L^R] and [L1^R] do not span (their atoms are pending nowhere
    below [R]). *)
Lemma excr_w_straddler : Straddler excr_DDw excr_Θw excr_Cw (excr_Aw L2w) excr_Nw0.
Proof.
  intros R π E x HO Hx Hpos Hsp.
  destruct (excr_w_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]];
    unfold excr_Nw0 in Hx; set_unfold in Hx; destruct Hx as [[[[-> | ->] | ->] | ->] | ->];
    simpl in Hpos; try discriminate Hpos.
  - exfalso. destruct Hsp as (π' & τ & Hne & HT & Hp & Hin).
    assert (τ = tWw) as -> by (eapply TyAt_functional; [exact HT|tyat]).
    apply excr_paths_W in Hp as [->|[-> | ->]]; [done| |]; unfold Below, excr_Nw0 in Hin; simpl in Hin;
      set_unfold in Hin; repeat destruct Hin as [Hin|Hin]; simplify_eq.
  - exfalso. destruct Hsp as (π' & τ & Hne & HT & Hp & Hin).
    assert (τ = tWw) as -> by (eapply TyAt_functional; [exact HT|tyat]).
    apply excr_paths_W in Hp as [->|[-> | ->]]; [done| |]; unfold Below, excr_Nw0 in Hin; simpl in Hin;
      set_unfold in Hin; repeat destruct Hin as [Hin|Hin]; simplify_eq.
  - apply CR_base. eapply notin_fieldlinks_other; [reflexivity|done].
  - apply CR_base. by apply notin_fieldlinks_none.
  - apply CR_base. by apply notin_fieldlinks_none.
Qed.

Lemma excr_w_memberfront : MemberFront excr_DDw excr_Θw excr_Sw (excr_Aw L2w) excr_Mw excr_Nw0 excr_Uw0.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (Hbd : ∃ cb, MemBoundary excr_DDw excr_Θw excr_Sw excr_Mw excr_Nw0 excr_Uw0 lx cb).
  { unfold excr_Nw0, excr_Uw0 in Hlx. set_unfold in Hlx.
    destruct Hlx as [[[[[-> | ->] | ->] | ->] | ->] | ->].
    - exists (excr_cW 0 0 0). left. split; [unfold excr_Nw0; set_solver|exact excr_res_lw0].
    - exists (excr_cW 0 1 0). left. split; [unfold excr_Nw0; set_solver|exact excr_res_l1w].
    - exists (excr_cW 1 1 0). left. split; [unfold excr_Nw0; set_solver|exact excr_res_l2w].
    - exists (excr_cQ 1 0). left. split; [unfold excr_Nw0; set_solver|exact excr_res_l2q].
    - exists (excr_cP 0). left. split; [unfold excr_Nw0; set_solver|exact excr_res_l2p].
    - exists (excr_cQ 1 0). right. split; [unfold excr_Uw0; set_solver|exact excr_end_lwq]. }
  destruct Hbd as [cb0 Hb0]. split.
  - exists cb0. destruct (excr_w_obs_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]];
      [exists (excr_cW 1 1 0); split; [done|exact excr_front_l2w]
      |exists (excr_cQ 1 0); split; [done|exact excr_front_l2q]
      |exists (excr_cP 0); split; [done|exact excr_front_l2p]].
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (excr_w_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]];
      destruct (excr_w_bound_cases _ _ Hb)
        as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]];
      simpl in Hpx; try discriminate Hpx.
    all: first [ rewrite (Front_functional _ _ _ _ _ _ excr_DDw_wf excr_Mw_unique Hf excr_front_l2w)
               | rewrite (Front_functional _ _ _ _ _ _ excr_DDw_wf excr_Mw_unique Hf excr_front_l2q)
               | rewrite (Front_functional _ _ _ _ _ _ excr_DDw_wf excr_Mw_unique Hf excr_front_l2p) ].
    all: first [ assert (τ = tWw) as -> by (eapply TyAt_functional; [exact HT|tyat])
               | assert (τ = tQw) as -> by (eapply TyAt_functional; [exact HT|tyat])
               | assert (τ = tPw) as -> by (eapply TyAt_functional; [exact HT|tyat]) ].
    all: first [ apply excr_paths_W in Hπ' as [->|[-> | ->]]
               | apply excr_paths_Q in Hπ' as [-> | ->]
               | apply excr_paths_P in Hπ' as -> ].
    all: do 2 eexists; split_and!; [reflexivity|reflexivity|cbn; lia].
Qed.

(** The root indices of the concrete cursors, by evaluation. *)
Lemma excr_rtW0 i j k : root_at (excr_cW i j k) [] = Some i. Proof. reflexivity. Qed.
Lemma excr_rtW1 i j k : root_at (excr_cW i j k) [κW] = Some j. Proof. reflexivity. Qed.
Lemma excr_rtW2 i j k : root_at (excr_cW i j k) [κW; κQ] = Some k. Proof. reflexivity. Qed.
Lemma excr_rtQ0 j k : root_at (excr_cQ j k) [] = Some j. Proof. reflexivity. Qed.
Lemma excr_rtQ1 j k : root_at (excr_cQ j k) [κQ] = Some k. Proof. reflexivity. Qed.
Lemma excr_rtP0 k : root_at (excr_cP k) [] = Some k. Proof. reflexivity. Qed.

(** swf:nursery-cross: at [R], [L^R ≤ L1^R ≤ L2^R] at every path; in the
    other order no strict lead exists at any path. *)
Lemma excr_w_ncross : NurseryCross excr_DDw excr_Θw excr_Mw excr_Nw0.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (excr_w_N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
    destruct (excr_w_N_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];
    simpl in Hp; try discriminate Hp.
  all: first [ assert (τ = tWw) as -> by (eapply TyAt_functional; [exact HT|tyat])
             | assert (τ = tQw) as -> by (eapply TyAt_functional; [exact HT|tyat])
             | assert (τ = tPw) as -> by (eapply TyAt_functional; [exact HT|tyat]) ].
  all: first
    [ (first [ apply excr_paths_W in Hπ2 as [Hq|[Hq|Hq]]
             | apply excr_paths_Q in Hπ2 as [Hq|Hq]
             | apply excr_paths_P in Hπ2 as Hq ]);
      rewrite Hq in H3, H4;
      rewrite ?excr_rtW0, ?excr_rtW1, ?excr_rtW2, ?excr_rtQ0, ?excr_rtQ1, ?excr_rtP0 in H3, H4;
      injection H3 as <-; injection H4 as <-; lia
    | (first [ apply excr_paths_W in Hπ1 as [Hq|[Hq|Hq]]
             | apply excr_paths_Q in Hπ1 as [Hq|Hq]
             | apply excr_paths_P in Hπ1 as Hq ]);
      subst π1; rewrite ?excr_rtW0, ?excr_rtW1, ?excr_rtW2, ?excr_rtQ0, ?excr_rtQ1, ?excr_rtP0 in H1, H2;
      injection H1 as <-; injection H2 as <-; lia ].
Qed.

Lemma excr_storewf_w :
  StoreWF excr_DDw excr_Θw excr_Σw0 excr_Cw (excr_Aw L2w) excr_Nw0 excr_Uw0 excr_Mw excr_Sw.
Proof.
  split_and!; [exact excr_w_complete|exact excr_w_creal|exact excr_w_allocwf|exact excr_w_nursery|exact excr_w_walk
    |exact excr_w_cover|exact excr_w_disjoint|exact excr_w_chains|exact excr_w_entrymax|exact excr_w_order
    |exact excr_w_cut|exact excr_w_straddler|exact excr_w_memberfront|exact excr_w_ncross].
Qed.

(** *** The applications at [excr_tw]'s [[0]], the [WE L2^R] *)

Ltac excr_onw thm H :=
  pose proof (thm excr_tw excr_Θw excr_Gw0 excr_Ωw0 excr_ew excr_tWl excr_Ωwf excr_valid_tw excr_cc_tw eq_refl excr_Sw
    excr_Mw (MkAtom 120) (MkRegion 120) excr_DDw_wf excr_wlog_w excr_AOfSort_w excr_Mw_wf excr_storewf_w excr_sb_w
    excr_out_w [0] [] [] [] excr_Θw excr_Gw0 excr_Ωw0 cWE l2w [] (MkLTy tWw l2w) excr_Ωw1 excr_HJw eq_refl
    ltac:(reflexivity) eq_refl eq_refl l2w excr_obs_w) as H.

Lemma excr_fresh_w : MkAddr p0w 1 ∉ Store.addrs excr_Sw.
Proof. by_decide. Qed.

Lemma excr_unw_w : 1 ∉ written_at excr_Sw' pqw.
Proof. rewrite written_at_spec. by_decide. Qed.

Lemma excr_unw_w2 : 0 ∉ written_at excr_Sw' ppw.
Proof. rewrite written_at_spec. by_decide. Qed.

Lemma excr_lwq_Uw0 : lwq ∈ excr_Uw0.
Proof. unfold excr_Uw0. set_solver. Qed.
Lemma excr_lwq_Uw1 : lwq ∈ excr_Uw1.
Proof. unfold excr_Uw1. set_solver. Qed.

(** [F⁺] at the unwritten [R.(WC,1)] from [⟨1⟩(⟨0⟩)] is that cursor alone. *)
Lemma excr_fplus_w F : FPlus excr_DDw excr_Sw' pqw (excr_cQ 1 0) tQw F ↔ F = excr_cQ 1 0.
Proof.
  split.
  - intros [Hv|[_ ->]]; [exfalso; exact (excr_unw_w (VWF_root_written _ _ _ _ _ Hv))|done].
  - intros ->. right. split; [exact excr_unw_w|done].
Qed.

(** lem:constructor-restores at the [WE] (source-theorem application), item
    4 with a further nonempty path. [i = 1], [S⁺ = S · (R[1], WE)], the root
    branch [F⁺_ε = f = ⟨2⟩(⟨1⟩(⟨0⟩))]. At the factored descendant
    [R.(WC,1)] the outer [WC]'s field [L^{R.(WC,1)}] is retained ([J]
    builds the self-recursive child [L2^R], another atom, while [L^R] is
    pending); [i_{(WC,1)} = ⟨1⟩(⟨0⟩)] is unwritten in [S⁺] ([0] is), so
    [F⁺ = ⟨1⟩(⟨0⟩)]. [M(L) = ⟨0⟩(⟨0⟩)], its traversal (the [Q0]) ends at
    [e_u = ⟨1⟩(⟨0⟩)] over [S⁺] (unique), [EndOf] over [S]. The field type [Q]
    has the further path [(Q1,1)]: there [e_u(Q1,1) = 0 ≤ 0 = i(Q1,1)], and
    at [ε] [1 ≤ 1]; [F⁺]'s indices bound both. Items 1 and 3 at [(WC,1)];
    at [(WC,1).(Q1,1)], [i = ⟨0⟩] is unwritten and [L2^{R.(WC,1).(Q1,1)}],
    in the input [N], is not in [N']. *)
Example excr_w_restores :
  lwq ∈ excr_Uw0 ∧ lwq ∈ excr_Uw1 ∧ lw0 ∈ excr_Nw0 ∧ Lw ≠ L2w ∧
  (∀ F, FPlus excr_DDw excr_Sw' p0w (CMk 1 excr_CFw) tWw F → F = excr_cW 2 1 0) ∧
  proj (CMk 1 excr_CFw) [κW] = Some (excr_cQ 1 0) ∧ 0 ∈ written_at excr_Sw' pqw ∧ 1 ∉ written_at excr_Sw' pqw ∧
  (∀ F, FPlus excr_DDw excr_Sw' pqw (excr_cQ 1 0) tQw F ↔ F = excr_cQ 1 0) ∧
  MRes excr_DDw excr_Θw excr_Mw lwq (excr_cQ 0 0) ∧ VWF excr_DDw excr_Sw' pqw (excr_cQ 0 0) tQw (excr_cQ 1 0) ∧
  (∀ e', VWF excr_DDw excr_Sw' pqw (excr_cQ 0 0) tQw e' → e' = excr_cQ 1 0) ∧
  EndOf excr_DDw excr_Θw excr_Sw excr_Mw lwq (excr_cQ 1 0) ∧ PathOf excr_DDw tQw [κQ] ∧
  root_at (excr_cQ 1 0) [] = Some 1 ∧ root_at (excr_cQ 1 0) [κQ] = Some 0 ∧ 1 ≤ 1 ∧ 0 ≤ 0 ∧
  (∀ πe, PathOf excr_DDw tQw πe → ∃ a b, root_at (excr_cQ 1 0) πe = Some a ∧ root_at (excr_cQ 1 0) πe = Some b ∧
     a ≤ b ∧ ∀ F, FPlus excr_DDw excr_Sw' pqw (excr_cQ 1 0) tQw F → ∃ c, root_at F πe = Some c ∧ a ≤ c) ∧
  ObsAt excr_DDw excr_Θw (excr_Aw L2w) pqw (OLoc l2q) ∧ l2q ∉ excr_Nw1 ∧ (∀ x, x ∈ excr_Nw1 → loc_pos x ≠ pqw) ∧
  proj (CMk 1 excr_CFw) [κW; κQ] = Some (excr_cP 0) ∧ 0 ∉ written_at excr_Sw' ppw ∧
  (∃ F, FPlus excr_DDw excr_Sw' ppw (excr_cP 0) tPw F) ∧ l2p ∈ excr_Nw0 ∧ l2p ∉ excr_Nw1.
Proof.
  excr_onw (@lem_constructor_restores excr_DDw []) H.
  destruct (H 1 excr_CFw excr_res_l2w excr_fresh_w) as (f & _ & Hfu & Hall).
  assert (f = excr_cW 2 1 0) as -> by (symmetry; exact (Hfu _ excr_vwf_twe)).
  destruct (Hall [] (PathOf_nil _ _)) as (i0 & τ0 & _ & _ & _ & _ & _ & _ & _ & _ & Hnil & _).
  destruct (Hnil eq_refl) as (_ & _ & HFu0).
  destruct (Hall [κW] excr_PW1) as (iπ & τ' & Hiπ & Hτ' & _ & Hobs & HnN & _ & _ & _ & _ & H3 & H4).
  assert (Hp : proj (CMk 1 excr_CFw) [κW] = Some (excr_cQ 1 0)) by reflexivity.
  rewrite Hp in Hiπ. injection Hiπ as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτ' excr_tyW1) as ->.
  destruct (H4 ltac:(done) Lw excr_lwq_Uw1) as (cu & eu & Hcu & Hvu & Hu & Heu & Hb).
  assert (cu = excr_cQ 0 0) as -> by exact (MRes_functional _ _ _ _ excr_Mw_unique Hcu excr_res_lwq).
  assert (eu = excr_cQ 1 0) as -> by exact (EndOf_functional _ _ _ _ _ excr_DDw_wf excr_Mw_unique Heu excr_end_lwq).
  destruct (Hall [κW; κQ] excr_PW2) as (iπ2 & τ2 & Hiπ2 & Hτ2 & _ & _ & HnN2 & _ & _ & HFex2 & _).
  assert (Hp2 : proj (CMk 1 excr_CFw) [κW; κQ] = Some (excr_cP 0)) by reflexivity.
  rewrite Hp2 in Hiπ2. injection Hiπ2 as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτ2 excr_tyW2) as ->.
  split_and!; [exact excr_lwq_Uw0|exact excr_lwq_Uw1|unfold excr_Nw0; set_solver|by_decide|exact HFu0|exact Hp| |
    exact excr_unw_w|exact excr_fplus_w|exact excr_res_lwq|exact Hvu|exact Hu|exact Heu|exact excr_PQ1|reflexivity
    |reflexivity|lia|lia|exact Hb|exact Hobs|exact HnN|exact (H3 ltac:(done))|exact Hp2|exact excr_unw_w2
    |exact HFex2|unfold excr_Nw0; set_solver|exact HnN2].
  rewrite written_at_spec. by_decide.
Qed.

(** [coc_no_read] at the retained value's tree (component test): the [Q0]
    reads no cell at [(Q1,1)], its input and end agreeing there ([0]). *)
Example excr_w_no_read :
  (¬ ∃ x, ReadAt excr_tq0 x [κQ]) ∧ root_at (excr_cQ 0 0) [κQ] = Some 0 ∧ root_at (excr_cQ 1 0) [κQ] = Some 0.
Proof.
  split_and!; [|reflexivity|reflexivity].
  apply (proj2 (coc_no_read excr_Sw excr_tq0 pqw (excr_cQ 0 0) tQw (excr_cQ 1 0) [κQ] excr_Sw_wo excr_tq0_S eq_refl
    ltac:(done) excr_PQ1)).
  exists 0. split; reflexivity.
Qed.

(** lem:ctor-out-consumable at the [WE] (source-theorem application): the
    claims-walk tree is the [Q0] [excr_tq0], valid over [S] and [S⁺], [EndOf]
    over [S⁺] is [⟨1⟩(⟨0⟩)]; at the further path [(Q1,1)], where that tree
    reads nothing ([excr_w_no_read]: the theorem's case B, through
    swf:nursery-cross), the bound is [0 ≤ 0]. *)
Example excr_w_consumable :
  Valid excr_DDw excr_Sw excr_tq0 ∧ Valid excr_DDw excr_Sw' excr_tq0 ∧
  EndOf excr_DDw excr_Θw excr_Sw' excr_Mw lwq (excr_cQ 1 0) ∧
  ∃ a b, root_at (excr_cQ 1 0) [κQ] = Some a ∧ root_at (excr_cQ 1 0) [κQ] = Some b ∧ a ≤ b ∧ a = 0 ∧ b = 0.
Proof.
  excr_onw (@lem_ctor_out_consumable_of_path excr_DDw []) H.
  destruct (H 1 excr_CFw [κW] Lw excr_res_l2w excr_fresh_w excr_PW1 ltac:(done) excr_lwq_Uw1)
    as (_ & κ & K2 & jj & τs2 & τκ & cu & eu & tu & iκ & Hπ & _ & _ & _ & _ & Hτκ & _ & Hcu & Hvt & Hvt' & Hct
      & _ & Heu' & _ & Hiκ & _ & Hb).
  injection Hπ as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτκ excr_tyW1) as ->.
  assert (cu = excr_cQ 0 0) as -> by exact (MRes_functional _ _ _ _ excr_Mw_unique Hcu excr_res_lwq).
  destruct (lem_vwf_fun_functional _ _ _ _ _ _ _ _ excr_DDw_wf excr_Sw_wo Hvt Hct excr_tq0_S eq_refl) as [-> ->].
  assert (Hp : proj (CMk 1 excr_CFw) [κW] = Some (excr_cQ 1 0)) by reflexivity.
  rewrite Hp in Hiκ. injection Hiκ as <-.
  destruct (Hb [κQ] excr_PQ1) as (a & b & Ha & Hb' & Hab & _).
  split_and!; [exact Hvt|exact Hvt'|exact Heu'|]. exists a, b. split_and!; [exact Ha|exact Hb'|exact Hab| |].
  - injection Ha as <-. reflexivity.
  - injection Hb' as <-. reflexivity.
Qed.

(** ctor_out_entry_exists at the [WE] (source-theorem application): the
    exhibited resolution is [⟨1⟩excr_CFw]; [F⁺] at [R.(WC,1)] is
    [⟨1⟩(⟨0⟩)], which is [Front] at [S⁺] and [N' = {L^R, L1^R}]. *)
Example excr_w_entry :
  ∃ i CF, i = 1 ∧ CF = excr_CFw ∧ (∀ F, FPlus excr_DDw excr_Sw' p0w (CMk 1 excr_CFw) tWw F ↔ F = excr_cW 2 1 0) ∧
    Front excr_DDw excr_Θw excr_Sw' excr_Mw excr_Nw1 l2q (excr_cQ 1 0).
Proof.
  excr_onw (@ctor_out_entry_exists excr_DDw []) H.
  destruct H as (i & CF & Hcl & _ & f & _ & Hfu & _ & _ & Hall).
  pose proof (MRes_functional _ _ _ _ excr_Mw_unique Hcl excr_res_l2w) as Hi.
  change (excr_cW 1 1 0) with (CMk 1 excr_CFw) in Hi. injection Hi as -> ->.
  assert (f = excr_cW 2 1 0) as -> by (symmetry; exact (Hfu _ excr_vwf_twe)).
  destruct (Hall [] (PathOf_nil _ _)) as (i0 & τ0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hnil).
  destruct (Hnil eq_refl) as (_ & _ & _ & HFu0).
  destruct (Hall [κW] excr_PW1) as (i1 & τ1 & Hi1 & Hτ1 & _ & _ & _ & _ & _ & _ & _ & _ & HFr1 & _).
  assert (Hp : proj (CMk 1 excr_CFw) [κW] = Some (excr_cQ 1 0)) by reflexivity.
  rewrite Hp in Hi1. injection Hi1 as <-.
  pose proof (TypeAt_functional _ _ _ _ Hτ1 excr_tyW1) as ->.
  exists 1, excr_CFw. split_and!; [reflexivity|reflexivity| |].
  - intros F. split; [exact (HFu0 F)|intros ->; left; exact excr_vwf_twe].
  - exact (proj1 (HFr1 (excr_cQ 1 0)) (proj2 (excr_fplus_w (excr_cQ 1 0)) eq_refl)).
Qed.
