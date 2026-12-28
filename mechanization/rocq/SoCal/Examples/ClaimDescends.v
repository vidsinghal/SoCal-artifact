(** * Constructor-consumption descent and ascent, chain coverage: examples

    Checked instances of lem:claim-ascent's core ([ascent_core]),
    lem:claim-descends's core ([descends_core], [chain_step]) and
    lem:chain-dense ([lem_chain_dense]), each on an actual valid,
    clause-complete derivation, with an actual store and location map at
    the derivation's root input satisfying exactly the hypotheses the cores
    read (distinct key atoms, swf:constraints, swf:nursery, swf:straddler,
    [A] of its sort and observed at [R.ε], the output's [U] at [ε], scope
    discipline of the subject). The source-facing wrappers
    [lem_claim_ascent], [lem_claim_descends] additionally take ⊢data, a
    write log, [MWF] and the whole [StoreWF]; they are not instantiated
    here (those extra hypotheses are not read by the proofs).

    - [ex_direct_factored] (direct factored consumption): [ascent_core] at
      [Examples.ResultRoot]'s constructor [h7] ([Node L^R [p; y; z]]): the
      payload [L^{R.(Node,1)}] in its root [U] is first consumed by [h7]
      itself (the first consumer from [ascent_core]), at the factored-field
      site (case (A)'s data, shown directly), destination [L^R] in
      the root [N]; the chain site excluded ([sites_exclusive]). Store
      [St7], map [M7].
    - [ex_chain_dense], [ex_chain_step] (chain interval endpoints and strict
      index decrease): [lem_chain_dense] on [St7], [Ch3], [M7] — indices
      [0, 0, 1, 2] along [L, L1 | L2, L3], the interval [[1, 2)] written,
      [0] unwritten; [chain_step] at [h7] consuming [L3^R] and [L2^R] at the
      chain site, destination [L^R] pending at the root input, root index
      [0 < 2], [0 < 1].
    - [ex_first_across_let_ascent] (first consumption across T-Let): [ascent_core]
      at [h6] ([let z = Leaf L3^R in Node …]): the first consumer is at
      [[1]], whose input is entered only through T-Let's mid edge
      [Out([0]) ◁ In([1])]; the [Leaf] passes the payload on. Store [St6].
    - [ex_descends_box] (a nontrivial self-recursive consumption sequence):
      [descends_core] on a new derivation [tBz] building a [Tree] at the
      nonempty path [R_o.(MkBox,1)] of a [Box] region, the [Node]'s whole
      chain in the root [C]: [K_0 = Leaf] at [[0]] (destination [Lc3^ρ]),
      [K_1 = Node] at [[1;0]] (chain site, destination [L_o^ρ]),
      [K_z = MkBox] at [[1;1;0;0]] (factored field [(MkBox,1)], destination
      [L_o^{R_o}], its own chain root). The returned sequence is pinned to
      [n = 1] from its specification. Store [St4], map [M4].
    - [ex_chain_ascent_box] (ascent case (B)): [ascent_core] on [tBz] at
      the written [Lc2^ρ]: the first consumer is the [Node] at [[1;0]], at
      its chain site, destination [L_o^ρ]; the sequence ends at the
      [MkBox]; case (A) is excluded.
    - [ex_case_branches_ascent] (separate case branches; same-subject bodies at
      distinct addresses): a two-clause case [tcB] whose clause bodies have
      the same subject and allocation contexts and each consume [L_o^ρ]; on
      a branch through clause [i] the first consumer is exactly clause
      [i]'s body ([ascent_core]'s first consumer; case (A)'s data shown
      directly), and the other clause is off the
      branch. Store [St5], map [M5]. The two bodies are not literally equal
      subtrees (the [Node] clause binds three pattern variables); literal
      equal subtrees are the raw tests of [Examples.RootAtom]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope Results.Dynamic
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow.

(** ** Shared helpers *)

(** The only consumer of the listed locations, by the computed check. *)
Lemma consumer_at t xs q : only_at t xs q = true → ∀ c x, x ∈ xs → Consumes t c x → c = q.
Proof.
  intros Hq c x Hx Hc. pose proof (Consumes_addr _ _ _ Hc) as Ha. pose proof (rname_Consumes _ _ _ Hc) as Hr.
  destruct Hc as (_ & H1 & H2). pose proof (only_at_spec _ _ _ Hq) as Honly. rewrite Forall_forall in Honly.
  exact (Honly c Ha x Hx Hr H1 H2).
Qed.

Lemma AOfSort_const Θ R τ L : Θ !! R = Some τ → AOfSort DD Θ {[R := Started (fam_const DD τ L)]}.
Proof.
  intros HΘ R' f Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-. exists τ. split; [done|].
  intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
Qed.

(** A binding at a root resolves at every path of the region's type below it. *)
Lemma MRes_below' Θ M L R π c τR c' :
  M !! MkLoc L (MkPos R []) = Some c → Θ !! R = Some τR → PathOf DD τR π → proj c π = Some c' →
  MRes DD Θ M (MkLoc L (MkPos R π)) c'.
Proof. intros HM HΘ Hp Hc. exists [], π, τR, τR, c. simpl. split_and!; [done|done|done|constructor|done|done]. Qed.

Ltac atoms_unique M :=
  let l1 := fresh "l1" in let l2 := fresh "l2" in let c1 := fresh "c1" in let c2 := fresh "c2" in
  let H1 := fresh "H1" in let H2 := fresh "H2" in let Ha := fresh "Ha" in
  intros l1 l2 c1 c2 H1 H2 Ha; unfold M in H1, H2; map_cases H1; map_cases H2;
  first [reflexivity | (simpl in Ha; injection Ha as Ha; discriminate Ha)].

Ltac tag_at := split; [by_decide|first [by exists 0|by exists 1|by exists 2|by exists 3|by exists 4|by exists 5|by exists 6]].

(** ** 1. Direct factored consumption, at [h7]

    [h7] is [Examples.ResultRoot]'s constructor [Node L^R [p; y; z]], a
    derivation in its own right at its own input: [C = Ch3] (the three
    chain entries), [N = {L^R, L1^R}], [U = {L^{R.(Node,1)}, L2^R, L3^R}].
    The pre-state store [St7] holds the payload [MkP] at [R.(Node,1)[0]] and
    the two leaves at [R[1]], [R[2]]; [R[0]] (the [Node] tag) is unwritten.
    The map [M7] sends [L^R ↦ ⟨0⟩(Node,1,⟨0⟩)], [L1^R ↦ ⟨0⟩(⟨1⟩)],
    [L2^R ↦ ⟨1⟩(⟨1⟩)], [L3^R ↦ ⟨2⟩(⟨1⟩)]. *)

Definition St7 : Store := [(MkAddr pRN 0, MkP); (MkAddr pR 1, Leaf); (MkAddr pR 2, Leaf)].
Definition M7 : MEnv := {[lr Lb := cTree 0 0; lr L1 := cTree 0 1; lr L2 := cTree 1 1; lr L3 := cTree 2 1]}.

Lemma M7_res_Lb : MRes DD Θh M7 (lr Lb) (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M7_res_L1 : MRes DD Θh M7 (lr L1) (cTree 0 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M7_res_L2 : MRes DD Θh M7 (lr L2) (cTree 1 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M7_res_L3 : MRes DD Θh M7 (lr L3) (cTree 2 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

Lemma M7_unique : MAtomsUnique M7.
Proof. atoms_unique M7. Qed.

(** swf:constraints for [Ch3] at [St7] and [M7], on any store holding the
    payload and the first leaf. *)
Lemma creal_Ch3 St : TagAt St pRN 0 MkP → TagAt St pR 1 Leaf → CReal DD Θh St Ch3 M7.
Proof.
  intros HP HL l le Hl. unfold Ch3, Ch2, Ch1 in Hl. map_cases Hl.
  - apply Realizes_After_iff. split; [done|]. exists (cTree 2 1), (cTree 1 1).
    split_and!; [apply M7_res_L3|apply M7_res_L2|]. apply VWF_iff_tree.
    exists (Examples.Traversal.leaf pR 1 1). split; [by apply leaf_valid|reflexivity].
  - apply Realizes_Tags_iff. split; [done|]. exists (cTree 1 1), (cTree 0 1).
    split_and!; [apply M7_res_L2|apply M7_res_L1|reflexivity].
  - apply Realizes_Field_iff. split; [done|]. exists (cTree 0 1), (cTree 0 0), (cP 0), (cP 1).
    split_and!; [apply M7_res_L1|apply M7_res_Lb|reflexivity| |reflexivity].
    apply VWF_iff_tree. exists (mkp pRN 0). split; [by apply mkp_valid|reflexivity].
Qed.

Lemma creal_St7 : CReal DD Θh St7 Ch3 M7.
Proof. apply creal_Ch3; tag_at. Qed.

Lemma nursery_St7 : Nursery DD Θh St7 M7 N4.
Proof.
  intros l Hl. unfold N4 in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cTree 0 0). split; [apply M7_res_Lb|by_decide].
  - exists (cTree 0 1). split; [apply M7_res_L1|by_decide].
Qed.

(** swf:straddler: no member of [N4] spans (all stand at roots). *)
Lemma straddler_N4 A : Straddler DD Θh Ch3 A N4.
Proof.
  intros R π E x _ Hx Hpos (π' & τ & Hne & _ & _ & Hin). apply N4_roots in Hin. apply N4_roots in Hx.
  rewrite Hpos in Hx. simpl in Hx, Hin. subst π. by destruct π'.
Qed.

Lemma out_root_Ωf : ∀ y, y ∈ ac_U Ωf → pos_path (loc_pos y) = [].
Proof. intros y Hy. unfold Ωf in Hy. simpl in Hy. by apply elem_of_singleton in Hy as ->. Qed.

Lemma cc_h7 : ClauseComplete h7.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) h7)
    by (unfold h7, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma DN7 : DataNode DD h7 [] [P; Tree; Tree] [L1] [L2; L3] Θh Γh6 Σh6 Ch3 (Ac L3) N4 U6 Node (lr Lb)
  [VVar vp; VVar vy; VVar vz] tT (Ac Lb) ∅ {[lr Lb]}.
Proof. split; [reflexivity|]. pose proof valid_h7 as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr. Qed.

Lemma FC7 : FieldConsumes DD h7 [] lf (lr Lb) κN1.
Proof.
  exists [P; Tree; Tree], [L1], [L2; L3], Θh, Γh6, Σh6, Ch3, (Ac L3), N4, U6, Node, [VVar vp; VVar vy; VVar vz], tT,
    (Ac Lb), ∅, {[lr Lb]}, 1.
  split_and!; [exact DN7|reflexivity|lia|by_decide|reflexivity].
Qed.

Lemma branch_exists t b : BndIn t b → ∃ S, Branch t S ∧ b ∈ S.
Proof.
  intros Hb. destruct (proj1 (comparable_iff_branch t b b) (Comparable_refl t b Hb)) as (S & HS & H & _).
  by exists S.
Qed.

(** lem:claim-ascent's core at [h7] (case (A)'s data shown directly): the first consumer of the
    payload [L^{R.(Node,1)}] on any branch through the root input is [h7]
    itself (address [[]]), at the factored-field site, with destination
    [L^R] in the root input's [N]; the chain site is excluded. Actual
    derivation ([valid_h7]), actual store and map witnesses. *)
Example ex_direct_factored :
  (∃ Sb, Branch h7 Sb ∧ MkBnd [] SIn ∈ Sb) ∧
  ∀ Sb, Branch h7 Sb → MkBnd [] SIn ∈ Sb →
    ∃ c, c = [] ∧ FirstAfter h7 Sb lf (MkBnd [] SIn) c ∧ FieldConsumes DD h7 c lf (lr Lb) κN1 ∧
      lr Lb ∈ N4 ∧ ¬ ∃ d, ChainConsumes DD h7 c lf d.
Proof.
  split; [apply branch_exists; by_decide|]. intros Sb HS Hin.
  destruct (ascent_core (DD := DD) (FD := FDh) h7 Θh (MkTyCtx Γh6 Σh6 Ch3) Ω6 e7 tT Ωf valid_h7 cc_h7 eq_refl I
    St7 M7 M7_unique creal_St7 nursery_St7 (straddler_N4 _) (AOfSort_const Θh Rb Tree L3 eq_refl) out_root_Ωf
    Sb pR κN1 (lr L3) Lb HS Hin ltac:(apply observe_spec; reflexivity) ltac:(by_decide))
    as (c & Hfirst & HAB).
  assert (Hc : c = []) by (apply (consumer_at h7 [lf] [] eq_refl c lf); [by left|exact (proj1 (proj1 Hfirst))]).
  subst c. exists []. split_and!; [done|exact Hfirst|exact FC7|by_decide|].
  intros (d & Hd). exact (sites_exclusive h7 [] lf _ _ _ FC7 Hd).
Qed.

(** ** 2. Chain interval endpoints and strict index decrease, at [h7]'s input

    [Ch3]'s chain at [R.ε]: [L_0 = L], [L_1 = L1] (advanceField), [L'_0 = L2]
    (advanceTags), [L'_1 = L3] (after). lem:chain-dense on [St7] and [M7]:
    [M(L1)]'s root index is [M(L)]'s, [i = 0]; [M(L2)]'s is [i + 1 = 1];
    [M(L3)]'s, [2], is larger; the interval [[i + 1, idx M(L3)) = [1, 2)] is
    written at [R.ε] (the first leaf). Its left end's predecessor [i = 0],
    the [Node] tag's cell, is not written. *)

Definition ls7 (j : nat) : Atom := match j with 0 => Lb | _ => L1 end.
Definition ls7' (k : nat) : Atom := match k with 0 => L2 | _ => L3 end.

Lemma shape7 : ChainShape Ch3 pR Node 1 1 ls7 ls7'.
Proof.
  split_and!.
  - intros j H1 H2. assert (j = 1) as -> by lia. eexists. reflexivity.
  - reflexivity.
  - intros k H1 H2. assert (k = 1) as -> by lia. eexists. reflexivity.
Qed.

Example ex_chain_dense :
  (∀ j, j ≤ 1 → MDef DD Θh M7 (MkLoc (ls7 j) pR)) ∧ (∀ k, k ≤ 1 → MDef DD Θh M7 (MkLoc (ls7' k) pR)) ∧
  MRes DD Θh M7 (lr Lb) (cTree 0 0) ∧ MRes DD Θh M7 (lr L1) (cTree 0 1) ∧
  MRes DD Θh M7 (lr L2) (cTree 1 1) ∧ MRes DD Θh M7 (lr L3) (cTree 2 1) ∧
  cur_idx (cTree 0 1) = cur_idx (cTree 0 0) ∧ cur_idx (cTree 0 0) = 0 ∧
  cur_idx (cTree 1 1) = cur_idx (cTree 0 0) + 1 ∧
  cur_idx (cTree 1 1) < cur_idx (cTree 2 1) ∧ cur_idx (cTree 2 1) = 2 ∧
  (∀ n, cur_idx (cTree 0 0) + 1 ≤ n → n < cur_idx (cTree 2 1) → n ∈ written_at St7 pR) ∧
  1 ∈ written_at St7 pR ∧ 0 ∉ written_at St7 pR.
Proof.
  destruct (lem_chain_dense DD Θh St7 Ch3 M7 pR Node 1 1 ls7 ls7' ltac:(by_decide) M7_unique creal_St7 shape7)
    as ([Hd Hd'] & H1 & H2 & H3 & H4).
  split_and!; [exact Hd|exact Hd'|apply M7_res_Lb|apply M7_res_L1|apply M7_res_L2|apply M7_res_L3| | | | | | | |].
  - exact (H1 1 ltac:(lia) _ _ M7_res_Lb M7_res_L1).
  - reflexivity.
  - exact (H2 _ _ M7_res_Lb M7_res_L2).
  - exact (H3 0 ltac:(lia) _ _ M7_res_L2 M7_res_L3).
  - reflexivity.
  - exact (H4 _ _ M7_res_Lb M7_res_L3).
  - by_decide.
  - by_decide.
Qed.

(** chain_step at [h7]: the constructor consumes [L3^R] (and [L2^R]) at the
    self-recursive chain site; the destination [L^R] has a free atom, is
    pending at the root input, and has a strictly smaller root index
    ([0 < 2], [0 < 1]). The free atoms come from lem:root-atom-unbound
    ([rootU_free]: [L3^R], [L2^R] are in the root input's [U]). *)
Lemma CC7 a tt : [L2; L3] !! tt = Some a → ChainConsumes DD h7 [] (lr a) (lr Lb).
Proof.
  intros Ha. exists [P; Tree; Tree], [L1], [L2; L3], Θh, Γh6, Σh6, Ch3, (Ac L3), N4, U6, Node,
    [VVar vp; VVar vy; VVar vz], tT, (Ac Lb), ∅, {[lr Lb]}, tt, a.
  split_and!; [exact DN7|exact Ha|reflexivity].
Qed.

Example ex_chain_step :
  ChainConsumes DD h7 [] (lr L3) (lr Lb) ∧ ChainConsumes DD h7 [] (lr L2) (lr Lb) ∧
  FreeAtom h7 L3 ∧ FreeAtom h7 L2 ∧ FreeAtom h7 Lb ∧ lr Lb ∈ ac_N Ω6 ∧
  (∀ cx cd, MRes DD Θh M7 (lr L3) cx → MRes DD Θh M7 (lr Lb) cd → cur_idx cd < cur_idx cx) ∧
  (∀ cx cd, MRes DD Θh M7 (lr L2) cx → MRes DD Θh M7 (lr Lb) cd → cur_idx cd < cur_idx cx) ∧
  cur_idx (cTree 0 0) < cur_idx (cTree 2 1).
Proof.
  assert (Hf3 : FreeAtom h7 L3)
    by exact (rootU_free (DD := DD) (FD := FDh) h7 Θh _ Ω6 e7 tT Ωf valid_h7 cc_h7 eq_refl I (lr L3) ltac:(by_decide)).
  assert (Hf2 : FreeAtom h7 L2)
    by exact (rootU_free (DD := DD) (FD := FDh) h7 Θh _ Ω6 e7 tT Ωf valid_h7 cc_h7 eq_refl I (lr L2) ltac:(by_decide)).
  destruct (chain_step (DD := DD) (FD := FDh) h7 Θh (MkTyCtx Γh6 Σh6 Ch3) Ω6 e7 tT Ωf valid_h7 cc_h7 eq_refl
    St7 M7 [] (lr L3) (lr Lb) M7_unique creal_St7 (CC7 L3 1 eq_refl) ltac:(by_decide) Hf3) as (Hfd & HN & Hlt3).
  destruct (chain_step (DD := DD) (FD := FDh) h7 Θh (MkTyCtx Γh6 Σh6 Ch3) Ω6 e7 tT Ωf valid_h7 cc_h7 eq_refl
    St7 M7 [] (lr L2) (lr Lb) M7_unique creal_St7 (CC7 L2 0 eq_refl) ltac:(by_decide) Hf2) as (_ & _ & Hlt2).
  split_and!; [exact (CC7 L3 1 eq_refl)|exact (CC7 L2 0 eq_refl)|exact Hf3|exact Hf2|exact Hfd|exact HN|exact Hlt3|exact Hlt2|].
  exact (Hlt3 _ _ M7_res_L3 M7_res_Lb).
Qed.

(** ** 3. First consumption across T-Let, at [h6]

    [h6] is [let z = Leaf L3^R in Node L^R [p; y; z]] at its own input
    [N5 = {L^R, L1^R, L3^R, L3^{R.(Node,1)}}], [U4 = {L^{R.(Node,1)}, L2^R}],
    [C = Ch3]. Its pre-state store [St6] holds the payload and the first
    leaf only ([L3^R]'s cell [R[2]] is pending); [M7] again. The payload's
    first consumer on every branch through the root input is the
    constructor at [[1]], whose input is entered only through T-Let's mid
    edge [Out([0]) ◁ In([1])]; the [Leaf] at [[0]] passes the payload on. *)

Definition St6 : Store := [(MkAddr pRN 0, MkP); (MkAddr pR 1, Leaf)].

Lemma creal_St6 : CReal DD Θh St6 Ch3 M7.
Proof. apply creal_Ch3; tag_at. Qed.

Lemma nursery_St6 : Nursery DD Θh St6 M7 N5.
Proof.
  intros l Hl. unfold N5 in Hl. set_unfold in Hl. destruct Hl as [[[->| ->]| ->]| ->].
  - exists (cTree 0 0). split; [apply M7_res_Lb|by_decide].
  - exists (cTree 0 1). split; [apply M7_res_L1|by_decide].
  - exists (cTree 2 1). split; [apply M7_res_L3|by_decide].
  - exists (cP 1). split; [apply (MRes_below' _ _ _ _ _ (cTree 2 1) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]|by_decide].
Qed.

(** swf:straddler at [N5]: [L3^R] spans ([L3^{R.(Node,1)}] is pending), and
    it is its own chain root ([Ch3]'s entry at [L3^R] is an [after]). *)
Lemma straddler_N5 : Straddler DD Θh Ch3 (Ac L3) N5.
Proof.
  intros R π E x HO Hx Hpos (π' & τ & Hne & _ & _ & Hin).
  unfold N5 in Hx. set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; simpl in Hpos; injection Hpos as <- <-;
    unfold Below, pos_extend, N5 in Hin; simpl in Hin; set_unfold in Hin.
  - exfalso. repeat destruct Hin as [Hin|Hin]; simplify_eq; done.
  - exfalso. repeat destruct Hin as [Hin|Hin]; simplify_eq; done.
  - destruct HO as (τR & _ & _ & [(HA & _)|(f & L & HA & Hf & HE)]); [discriminate HA|].
    injection HA as <-. apply fam_const_Some in Hf as [-> _]. injection HE as ->.
    apply CR_base. eapply notin_fieldlinks_other; [reflexivity|done].
  - exfalso. repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
Qed.

Lemma cc_h6 : ClauseComplete h6.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) h6)
    by (unfold h6, h6leaf, h7, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma sd_e6 : ScopeDisc e6.
Proof. apply (SinglyBound_ScopeDisc_main _ [] (MkAtom 120) (MkRegion 120)). by_decide. Qed.

Lemma FC6 : FieldConsumes DD h6 [1] lf (lr Lb) κN1.
Proof.
  destruct DN7 as [_ Hr].
  exists [P; Tree; Tree], [L1], [L2; L3], Θh, Γh6, Σh6, Ch3, (Ac L3), N4, U6, Node, [VVar vp; VVar vy; VVar vz], tT,
    (Ac Lb), ∅, {[lr Lb]}, 1.
  split_and!; [split; [reflexivity|exact Hr]|reflexivity|lia|by_decide|reflexivity].
Qed.

Example ex_first_across_let_ascent :
  (∃ Sb, Branch h6 Sb ∧ MkBnd [] SIn ∈ Sb) ∧
  Gen h6 (MkBnd [0] SOut) (MkBnd [1] SIn) ∧ (∀ b, Gen h6 b (MkBnd [1] SIn) → b = MkBnd [0] SOut) ∧
  lf ∈ BU h6 (MkBnd [0] SIn) ∧ lf ∈ BU h6 (MkBnd [0] SOut) ∧ ¬ Consumes h6 [0] lf ∧
  ∀ Sb, Branch h6 Sb → MkBnd [] SIn ∈ Sb →
    ∃ c, c = [1] ∧ FirstAfter h6 Sb lf (MkBnd [] SIn) c ∧ FieldConsumes DD h6 c lf (lr Lb) κN1 ∧ lr Lb ∈ N5 ∧
      ¬ ∃ d, ChainConsumes DD h6 c lf d.
Proof.
  assert (Hr0 : rname_at h6 [] = Some NLetR) by reflexivity.
  split_and!.
  - apply branch_exists. by_decide.
  - apply (G_let_mid h6 []); [exact Hr0|hasbnd|hasbnd].
  - intros b Hg. destruct (Gen_in_inv _ _ _ Hg) as (p & i & r & Hq & Hr & [[-> Hc]|(-> & -> & ->)]).
    + exfalso. destruct p as [|j p]; [|destruct p; discriminate]. simpl in Hq. injection Hq as <-.
      rewrite Hr0 in Hr. injection Hr as <-. destruct Hc as [[_ ?]|[[_ ?]|[? _]]]; done.
    + destruct p as [|j p]; [done|]. destruct p; discriminate.
  - by_decide.
  - by_decide.
  - intros (_ & _ & H). apply H. by_decide.
  - intros Sb HS Hin.
    destruct (ascent_core (DD := DD) (FD := FDh) h6 Θh (MkTyCtx Γh4 Σh4 Ch3) Ω5 e6 tT Ωf valid_h6 cc_h6 eq_refl sd_e6
      St6 M7 M7_unique creal_St6 nursery_St6 straddler_N5 (AOfSort_const Θh Rb Tree L3 eq_refl) out_root_Ωf
      Sb pR κN1 (lr L3) Lb HS Hin ltac:(apply observe_spec; reflexivity) ltac:(by_decide))
      as (c & Hfirst & _).
    assert (Hc : c = [1]) by (apply (consumer_at h6 [lf] [1] eq_refl c lf); [by left|exact (proj1 (proj1 Hfirst))]).
    subst c. exists [1]. split_and!; [done|exact Hfirst|exact FC6|by_decide|].
    intros (d & Hd). exact (sites_exclusive h6 [1] lf _ _ _ FC6 Hd).
Qed.

(** ** 4. A self-recursive consumption sequence through a [Box]

    At [R_o : Box], [ρ = R_o.(MkBox,1)] (a [Tree] at a nonempty path):
    [let z = Leaf Lc3^ρ in
     let w = Node L_o^ρ [L_o^{ρ.(Node,1)}; Lc2^ρ; z] in
     letloc L1x^{R_o} = advanceField(L_o^{R_o}, MkBox, 1, Tree@L_o^ρ) in
     letloc L2x^{R_o} = advanceField(L1x^{R_o}, MkBox, 2, P@L_o^{R_o.(MkBox,2)}) in
     MkBox L_o^{R_o} [w; L_o^{R_o.(MkBox,2)}]],
    at a root [C] holding the [Node]'s chain at [ρ] (free atoms):
    [Lc1^ρ = advanceField(L_o^ρ, Node, 1, P@L_o^{ρ.(Node,1)})],
    [Lc2^ρ = advanceTags(Lc1^ρ, Node)], [Lc3^ρ = after(Tree@Lc2^ρ)]; the
    payload [L_o^{ρ.(Node,1)}], the first subtree [Lc2^ρ] and the [Box]'s
    second field [L_o^{R_o.(MkBox,2)}] are already written (root [U]);
    [L_o^{R_o}], [L_o^ρ], [Lc1^ρ], [Lc3^ρ] are pending (root [N]). The
    sequence from [K_0 = Leaf] at [[0]] (destination [Lc3^ρ]): [K_1 = Node]
    at [[1;0]] consumes [Lc3^ρ] at the chain site, destination [L_o^ρ];
    [K_z = MkBox] at [[1;1;0;0]] consumes [L_o^ρ] as its factored field
    [(MkBox,1)], destination [L_o^{R_o}]. *)

Notation ρB := (MkPos Ro [κB1]).
Notation lo0 := (MkLoc Lo (MkPos Ro [])).
Notation lpB := (MkLoc Lo (MkPos Ro [κB2])).
Notation Lc1 := (MkAtom 201).
Notation Lc2 := (MkAtom 202).
Notation Lc3 := (MkAtom 203).
Notation lc1 := (MkLoc Lc1 ρB).
Notation lc2 := (MkLoc Lc2 ρB).
Notation lc3 := (MkLoc Lc3 ρB).
Notation L1x := (MkAtom 204).
Notation L2x := (MkAtom 205).
Notation l1x := (MkLoc L1x (MkPos Ro [])).
Notation l2x := (MkLoc L2x (MkPos Ro [])).
Notation vzB := (MkVar 210).
Notation vbB := (MkVar 211).

Lemma paths_Box π : PathOf DD Box π ↔ π = [] ∨ π = [κB1] ∨ π = [κB1; κN1] ∨ π = [κB2].
Proof. rewrite <-(paths_of_spec _ _ DD_wf). change (paths_of DD Box) with [[]; [κB1]; [κB1; κN1]; [κB2]]. set_solver. Qed.

Lemma desc_B1 π : Desc DD Box [κB1] π ↔ π = [κB1] ∨ π = [κB1; κN1].
Proof.
  split.
  - intros (τ & πc & Ht & Hp & ->). assert (τ = Tree) as ->.
    { apply (TypeAt_functional _ _ _ _ Ht). apply type_at_exact_spec. reflexivity. }
    apply paths_Tree in Hp as [->| ->]; [left|right]; reflexivity.
  - intros [->| ->]; exists Tree; [exists []|exists [κN1]];
      (split_and!; [apply type_at_exact_spec; reflexivity| |reflexivity]); [constructor|apply PathOf_Tree_N1].
Qed.

(** The root family: [Lc3] on [Desc(R_o, (MkBox,1))], [L_o] elsewhere. *)
Definition fB : Family := fam_point (fam_point (fam_const DD Box Lo) [κB1] Lc3) [κB1; κN1] Lc3.
Definition AB0 : AEnv := {[Ro := Started fB]}.
Definition ABc : AEnv := {[Ro := Started (fam_const DD Box Lo)]}.
Definition ABp1 : AEnv := {[Ro := Started (fam_point (fam_const DD Box Lo) [] L1x)]}.
Definition ABp2 : AEnv := {[Ro := Started (fam_point (fam_point (fam_const DD Box Lo) [] L1x) [] L2x)]}.

Definition CBr : CEnv :=
  {[lc1 := LAdvField lout Node 1 (MkLTy P loutN); lc2 := LAdvTags lc1 Node; lc3 := LAfter (MkLTy Tree lc2)]}.
Definition CBf1 : CEnv := <[l1x := LAdvField lo0 MkBox 1 (MkLTy Tree lout)]> CBr.
Definition CBf2 : CEnv := <[l2x := LAdvField l1x MkBox 2 (MkLTy P lpB)]> CBf1.
Definition ΣB0 : LocSet := {[loutN; lc2; lpB]}.
Definition ΓBz : TEnv := <[vzB := MkLTy Tree lc3]> ∅.
Definition ΣBz : LocSet := ΣB0 ∪ {[lc3]}.
Definition ΓB1 : TEnv := <[vbB := MkLTy Tree lout]> ΓBz.
Definition ΣB1 : LocSet := ΣBz ∪ {[lout]}.
Definition NB0 : LocSet := {[lo0; lout; lc1; lc3]}.
Definition UB0 : LocSet := {[loutN; lc2; lpB]}.
Definition NBz : LocSet := {[lo0; lout; lc1]}.
Definition UBz : LocSet := {[loutN; lc2; lpB; lc3]}.
Definition NBm : LocSet := {[lo0]}.
Definition UBm : LocSet := {[lpB; lout]}.
Definition NBf1 : LocSet := NBm ∪ {[l1x]}.
Definition NBf2 : LocSet := NBf1 ∪ {[l2x]}.
Definition ΩB0 : AlCtx := MkAlCtx AB0 NB0 UB0.
Definition ΩBz : AlCtx := MkAlCtx AB0 NBz UBz.
Definition ΩBm : AlCtx := MkAlCtx ABc NBm UBm.
Definition ΩBf1 : AlCtx := MkAlCtx ABp1 NBf1 UBm.
Definition ΩBf2 : AlCtx := MkAlCtx ABp2 NBf2 UBm.
Definition ΩBe : AlCtx := MkAlCtx ABc ∅ {[lo0]}.
Definition tBx : LTy := MkLTy Box lo0.

Definition eBx : Expr := EData MkBox lo0 [VVar vbB; VLoc lpB].
Definition eBf2 : Expr := ELetLoc l2x (LAdvField l1x MkBox 2 (MkLTy P lpB)) eBx.
Definition eBf1 : Expr := ELetLoc l1x (LAdvField lo0 MkBox 1 (MkLTy Tree lout)) eBf2.
Definition eBnode : Expr := EData Node lout [VLoc loutN; VLoc lc2; VVar vzB].
Definition eBw : Expr := ELet vbB (MkLTy Tree lout) eBnode eBf1.
Definition eBz : Expr := ELet vzB (MkLTy Tree lc3) (EData Leaf lc3 []) eBw.

Definition jBz (v : Val) (t : LTy) : EJ := MkEJ Θh (MkTyCtx ΓBz ΣBz CBr) ΩBz (EVal v) t ΩBz.
Definition jBf (v : Val) (t : LTy) : EJ := MkEJ Θh (MkTyCtx ΓB1 ΣB1 CBf2) ΩBf2 (EVal v) t ΩBf2.

Definition tBbox : rtree TLabel :=
  RNode (MkTLabel (RData [Tree; P] [L1x; L2x] []) (JExp (MkEJ Θh (MkTyCtx ΓB1 ΣB1 CBf2) ΩBf2 eBx tBx ΩBe)))
    [leaf RVar (jBf (VVar vbB) (MkLTy Tree lout)); leaf RConcLoc (jBf (VLoc lpB) (MkLTy P lpB))].
Definition tBf2 : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ΓB1 ΣB1 CBf1) ΩBf1 eBf2 tBx ΩBe))) [tBbox].
Definition tBf1 : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ΓB1 ΣB1 CBr) ΩBm eBf1 tBx ΩBe))) [tBf2].
Definition tBnode : rtree TLabel :=
  RNode (MkTLabel (RData [P; Tree; Tree] [Lc1] [Lc2; Lc3])
    (JExp (MkEJ Θh (MkTyCtx ΓBz ΣBz CBr) ΩBz eBnode (MkLTy Tree lout) ΩBm)))
    [leaf RConcLoc (jBz (VLoc loutN) (MkLTy P loutN)); leaf RConcLoc (jBz (VLoc lc2) (MkLTy Tree lc2));
     leaf RVar (jBz (VVar vzB) (MkLTy Tree lc3))].
Definition tBw : rtree TLabel := RNode (MkTLabel (RLet ΩBm) (JExp (MkEJ Θh (MkTyCtx ΓBz ΣBz CBr) ΩBz eBw tBx ΩBe)))
  [tBnode; tBf1].
Definition tBleaf : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 (EData Leaf lc3 []) (MkLTy Tree lc3) ΩBz).
Definition tBz : rtree TLabel := RNode (MkTLabel (RLet ΩBz) (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eBz tBx ΩBe)))
  [tBleaf; tBw].

Ltac unfold_B := unfold ΓB1, ΓBz, ΣB1, ΣBz, ΣB0, CBf2, CBf1, CBr, NBf2, NBf1, NBm, UBm, NB0, NBz, UB0, UBz in *.
Ltac fresh_set_B := apply Fresh_locset_iff; intros ?x ?Hx; unfold_B; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv_B := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold_B; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac fresh_cenv_B := apply Fresh_cenv_iff; intros ?l ?le ?Hx; unfold_B; map_cases Hx; (split; by_decide).

Lemma FamEq_desc_fB : FamEq (fam_desc DD Box [κB1] Lc3 fB) fB.
Proof. intros π. unfold fam_desc. case_decide as Hd; [|done]. apply desc_B1 in Hd as [->| ->]; reflexivity. Qed.

Lemma FamEq_desc_Lo : FamEq (fam_desc DD Box [κB1] Lo fB) (fam_const DD Box Lo).
Proof.
  intros π. unfold fam_desc. case_decide as Hd.
  - unfold fam_const. rewrite decide_True; [done|]. apply desc_B1 in Hd as [->| ->]; apply paths_Box; tauto.
  - unfold fB, fam_point. case_decide as H1; [subst; exfalso; apply Hd, desc_B1; tauto|].
    case_decide as H2; [subst; exfalso; apply Hd, desc_B1; tauto|done].
Qed.

Lemma desc_singleton_eq (Θ : Theta) R τR π L f g : Θ !! R = Some τR → PathOf DD τR π → FamEq (fam_desc DD τR π L f) g →
  opt_rel AEnvEq (a_desc DD Θ {[R := Started f]} R π L) (Some {[R := Started g]}).
Proof.
  intros HΘ Hp Hfg.
  assert (a_desc DD Θ {[R := Started f]} R π L = Some (<[R := Started (fam_desc DD τR π L f)]> {[R := Started f]}))
    as -> by (apply a_desc_Some; exists τR, f; split_and!; [done|done|apply lookup_singleton|done]).
  simpl. rewrite insert_singleton. intros R'.
  destruct (decide (R' = R)) as [->|Hne]; [rewrite !lookup_singleton; exact Hfg|by rewrite !lookup_singleton_ne].
Qed.

Lemma PathOf_Box_B1 : PathOf DD Box [κB1].
Proof. apply paths_Box. tauto. Qed.

(** *** Validity *)

Lemma valid_tBleaf : TValid DD [] tBleaf.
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
  - unfold NB0. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. exfalso. apply paths_Tree in Hp as [->| ->]; [done|]. unfold NB0 in Hin.
    set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; simplify_eq.
  - intros H. lia.
  - intros _. exists Lc3. split_and!; [done|obs|unfold NB0; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_fB].
  - intros x. unfold NB0, NBz. split.
    + intros Hx. split_and!; [set_solver|set_solver|set_solver|].
      intros (K' & j' & π' & _ & _ & ->). set_solver.
    + intros (Hx & Hne & _ & _). set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; set_solver.
  - intros x. unfold UB0, UBz. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [left|left|left|by right];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_tBnode : TValid DD [] tBnode.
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

Lemma valid_tBbox : TValid DD [] tBbox.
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

Lemma fresh_Bf2 : FreshCtx (NAtom L2x) (MkTyCtx ΓB1 ΣB1 CBf1) ΩBf1.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩBf1].
  split_and!; [fresh_tenv_B|fresh_set_B|fresh_cenv_B| |fresh_set_B|fresh_set_B].
  apply AFresh_atom. intros R f π L' HA Hf. unfold ABp1 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
  unfold fam_point in Hf. destruct (decide (π = [])); [by injection Hf as <-|]. apply fam_const_Some in Hf as [-> _]. done.
Qed.

Lemma fresh_Bf1 : FreshCtx (NAtom L1x) (MkTyCtx ΓB1 ΣB1 CBr) ΩBm.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩBm].
  split_and!; [fresh_tenv_B|fresh_set_B|fresh_cenv_B|by apply AFresh_atom_const|fresh_set_B|fresh_set_B].
Qed.

Lemma valid_tBf2 : TValid DD [] tBf2.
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
    + apply fresh_Bf2.
    + set_solver.
    + done.
  - exists tBbox. split_and!; [done|apply valid_tBbox|]. simpl. split_and!; try done.
Qed.

Lemma valid_tBf1 : TValid DD [] tBf1.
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
    + apply fresh_Bf1.
    + set_solver.
    + done.
  - exists tBf2. split_and!; [done|apply valid_tBf2|]. simpl. split_and!; try done.
Qed.

Lemma valid_tBw : TValid DD [] tBw.
Proof. apply adequacy_Let. exists tBnode, tBf1. split_and!; [done|apply valid_tBnode|apply valid_tBf1|eprem|eprem]. Qed.

Lemma valid_tBz : TValid DD [] tBz.
Proof. apply adequacy_Let. exists tBleaf, tBw. split_and!; [done|apply valid_tBleaf|apply valid_tBw|eprem|eprem]. Qed.

Lemma cc_tBz : ClauseComplete tBz.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tBz)
    by (unfold tBz, tBleaf, tBw, tBnode, tBf1, tBf2, tBbox, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

(** *** The root input's store and map

    [St4]: the payload [MkP] at [ρ.(Node,1)[0]], the first subtree [Leaf]
    at [ρ[1]], the [Box]'s second field [MkP] at [R_o.(MkBox,2)[0]]. [M4]:
    [L_o^{R_o} ↦ ⟨0⟩((MkBox,1) ↦ ⟨0⟩(⟨0⟩), (MkBox,2) ↦ ⟨0⟩)],
    [Lc1^ρ ↦ ⟨0⟩(⟨1⟩)], [Lc2^ρ ↦ ⟨1⟩(⟨1⟩)], [Lc3^ρ ↦ ⟨2⟩(⟨1⟩)]. *)

Definition St4 : Store := [(MkAddr (MkPos Ro [κB1; κN1]) 0, MkP); (MkAddr ρB 1, Leaf); (MkAddr (MkPos Ro [κB2]) 0, MkP)].
Definition M4 : MEnv := {[lo0 := cBox 0 0 0 0; lc1 := cTree 0 1; lc2 := cTree 1 1; lc3 := cTree 2 1]}.

Lemma M4_res_lo0 : MRes DD Θh M4 lo0 (cBox 0 0 0 0).
Proof. apply (MRes_at _ _ _ _ _ Box Box); [reflexivity|reflexivity|constructor]. Qed.
Lemma M4_res_lout : MRes DD Θh M4 lout (cTree 0 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply PathOf_Box_B1|reflexivity]. Qed.
Lemma M4_res_lc1 : MRes DD Θh M4 lc1 (cTree 0 1).
Proof. apply (MRes_at _ _ _ _ _ Box Tree); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.
Lemma M4_res_lc2 : MRes DD Θh M4 lc2 (cTree 1 1).
Proof. apply (MRes_at _ _ _ _ _ Box Tree); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.
Lemma M4_res_lc3 : MRes DD Θh M4 lc3 (cTree 2 1).
Proof. apply (MRes_at _ _ _ _ _ Box Tree); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.

Lemma M4_unique : MAtomsUnique M4.
Proof. atoms_unique M4. Qed.

Lemma creal_St4 : CReal DD Θh St4 CBr M4.
Proof.
  intros l le Hl. unfold CBr in Hl. map_cases Hl.
  - apply Realizes_Field_iff. split; [done|]. exists (cTree 0 1), (cTree 0 0), (cP 0), (cP 1).
    split_and!; [apply M4_res_lc1|apply M4_res_lout|reflexivity| |reflexivity].
    apply VWF_iff_tree. exists (mkp (MkPos Ro [κB1; κN1]) 0). split; [apply mkp_valid; tag_at|reflexivity].
  - apply Realizes_Tags_iff. split; [done|]. exists (cTree 1 1), (cTree 0 1).
    split_and!; [apply M4_res_lc2|apply M4_res_lc1|reflexivity].
  - apply Realizes_After_iff. split; [done|]. exists (cTree 2 1), (cTree 1 1).
    split_and!; [apply M4_res_lc3|apply M4_res_lc2|]. apply VWF_iff_tree.
    exists (Examples.Traversal.leaf ρB 1 1). split; [apply leaf_valid; tag_at|reflexivity].
Qed.

Lemma nursery_St4 : Nursery DD Θh St4 M4 NB0.
Proof.
  intros l Hl. unfold NB0 in Hl. set_unfold in Hl. destruct Hl as [[[->| ->]| ->]| ->].
  - exists (cBox 0 0 0 0). split; [apply M4_res_lo0|by_decide].
  - exists (cTree 0 0). split; [apply M4_res_lout|by_decide].
  - exists (cTree 0 1). split; [apply M4_res_lc1|by_decide].
  - exists (cTree 2 1). split; [apply M4_res_lc3|by_decide].
Qed.

(** swf:straddler at [NB0]: [L_o^{R_o}] spans ([L_o^ρ] is pending) and is its
    own chain root; nothing else spans. *)
Lemma straddler_NB0 : Straddler DD Θh CBr AB0 NB0.
Proof.
  intros R π E x HO Hx Hpos (π' & τ & Hne & _ & _ & Hin).
  unfold NB0 in Hx. set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; simpl in Hpos; injection Hpos as <- <-.
  - destruct HO as (τR & _ & _ & [(HA & _)|(f & L & HA & Hf & HE)]); [discriminate HA|].
    unfold AB0 in HA. rewrite lookup_singleton in HA. injection HA as <-.
    assert (Hf0 : fB [] = Some Lo) by reflexivity. rewrite Hf0 in Hf. injection Hf as <-.
    injection HE as ->. apply CR_base. by apply notin_fieldlinks_none.
  - exfalso. unfold Below, pos_extend, NB0 in Hin; simpl in Hin; set_unfold in Hin.
    repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
  - exfalso. unfold Below, pos_extend, NB0 in Hin; simpl in Hin; set_unfold in Hin.
    repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
  - exfalso. unfold Below, pos_extend, NB0 in Hin; simpl in Hin; set_unfold in Hin.
    repeat destruct Hin as [Hin|Hin]; simplify_eq; destruct π'; simpl in *; simplify_eq; done.
Qed.

Lemma AOfSort_AB0 : AOfSort DD Θh AB0.
Proof.
  intros R' f Hf. unfold AB0 in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists Box. split; [reflexivity|]. intros π. unfold fB, fam_point, fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|apply paths_Box; tauto|by destruct H'].
Qed.

Lemma out_root_ΩBe : ∀ y, y ∈ ac_U ΩBe → pos_path (loc_pos y) = [].
Proof. intros y Hy. unfold ΩBe in Hy. simpl in Hy. by apply elem_of_singleton in Hy as ->. Qed.

Lemma sd_eBz : ScopeDisc eBz.
Proof. apply (SinglyBound_ScopeDisc_main _ [] (MkAtom 120) (MkRegion 120)). by_decide. Qed.

(** *** The constructor nodes of [tBz], computed *)

Definition data_addrs_ok (t : rtree TLabel) (qs : list NodeAddr) : bool :=
  forallb (λ c, negb (bool_decide (rname_at t c = Some NDataR)) || bool_decide (c ∈ qs)) (addrs t).

Lemma data_addrs_spec t qs : data_addrs_ok t qs = true →
  ∀ c, is_Some (subtree_at t c) → rname_at t c = Some NDataR → c ∈ qs.
Proof.
  intros H c Hc Hr. apply elem_of_addrs in Hc. unfold data_addrs_ok in H. rewrite forallb_forall in H.
  apply elem_of_list_In in Hc. specialize (H c Hc). apply orb_prop in H as [H|H].
  - apply negb_true_iff, bool_decide_eq_false in H. done.
  - by apply bool_decide_eq_true in H.
Qed.

Lemma data_tBz c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K l args tc Ac' Nc' Uc' :
  DataNode DD tBz c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K l args tc Ac' Nc' Uc' →
  (c = [0] ∧ l = lc3 ∧ Ls' = []) ∨ (c = [1; 0] ∧ l = lout ∧ Ls' = [Lc2; Lc3]) ∨
  (c = [1; 1; 0; 0] ∧ l = lo0 ∧ Ls' = []).
Proof.
  intros [Hl _].
  assert (Hc : c ∈ [[0]; [1; 0]; [1; 1; 0; 0]]).
  { apply (data_addrs_spec tBz [[0]; [1; 0]; [1; 1; 0; 0]] eq_refl c).
    - unfold label_at in Hl. destruct (subtree_at tBz c); [done|discriminate].
    - unfold rname_at. by rewrite Hl. }
  repeat (apply elem_of_cons in Hc as [->|Hc]); [| | |by apply not_elem_of_nil in Hc].
  - left. assert (H0 : label_at tBz [0] = Some (rlabel tBleaf)) by reflexivity. rewrite H0 in Hl.
    unfold tBleaf, leaf in Hl. cbn [rlabel] in Hl. simplify_eq Hl. intros. subst. done.
  - right; left. assert (H0 : label_at tBz [1; 0] = Some (rlabel tBnode)) by reflexivity. rewrite H0 in Hl.
    unfold tBnode in Hl. cbn [rlabel] in Hl. simplify_eq Hl. intros. subst. done.
  - right; right. assert (H0 : label_at tBz [1; 1; 0; 0] = Some (rlabel tBbox)) by reflexivity. rewrite H0 in Hl.
    unfold tBbox in Hl. cbn [rlabel] in Hl. simplify_eq Hl. intros. subst. done.
Qed.

(** *** The sequence

    lem:claim-descends's core on [tBz], from [K_0 = Leaf] at [[0]] with
    destination [Lc3^ρ] (pending at the root input, a free atom by
    [rootN_free]), on any branch through [In([0])]: the sequence it returns
    is the one of length [n = 1] described above. Each identification is
    derived from the returned data ([data_tBz]: the tree's constructor nodes
    are at [[0]], [[1;0]], [[1;1;0;0]]): the terminal consumer's
    destination is at [R_o.ε], so it is the [MkBox] and [L_{s,n} = L_o];
    hence [n ≠ 0]; [K_n] has destination [L_o^ρ], so it is the [Node]; a
    further chain step into the [Node] would need [K_{n-1} = Leaf] to
    consume at a chain site, and a [Leaf] has none. The strict decrease is
    [idx M(L_o^ρ) = 0 < 2 = idx M(Lc3^ρ)]; the terminal destination
    [L_o^{R_o}] is pending and the chain root of [A(R_o.ε) = L_o^{R_o}].
    Actual derivation, actual store and map witnesses. *)
Example ex_descends_box :
  TValid DD [] tBz ∧ ClauseComplete tBz ∧
  (∃ Sb, Branch tBz Sb ∧ MkBnd [0] SIn ∈ Sb) ∧
  ∀ Sb, Branch tBz Sb → MkBnd [0] SIn ∈ Sb →
    ∃ ls ks cz, DescendsWith (DD := DD) tBz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 M4 Sb (MkPos Ro []) κB1 Lc3 [0] 1 ls ks cz ∧
      ls 0 = Lc3 ∧ ls 1 = Lo ∧ ks 0 = [0] ∧ ks 1 = [1; 0] ∧ cz = [1; 1; 0; 0] ∧
      MRes DD Θh M4 lc3 (cTree 2 1) ∧ MRes DD Θh M4 lout (cTree 0 0) ∧ cur_idx (cTree 0 0) < cur_idx (cTree 2 1) ∧
      lo0 ∈ NB0 ∧ ChainRoot CBr lo0 lo0.
Proof.
  split_and!; [exact valid_tBz|exact cc_tBz|apply branch_exists; by_decide|].
  intros Sb HS Hin.
  assert (HD0 : DestAt (DD := DD) tBz [0] (MkLoc Lc3 (pos_extend (MkPos Ro []) [κB1]))).
  { exists [], [], [], Θh, ∅, ΣB0, CBr, AB0, NB0, UB0, Leaf, [], (MkLTy Tree lc3), AB0, NBz, UBz.
    split; [reflexivity|]. pose proof valid_tBleaf as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr. }
  assert (Hfa : FreeAtom tBz Lc3)
    by exact (rootN_free (DD := DD) (FD := []) tBz Θh _ ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl sd_eBz lc3 ltac:(by_decide)).
  destruct (descends_core (DD := DD) (FD := []) tBz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl
    St4 M4 M4_unique creal_St4 nursery_St4 straddler_NB0 AOfSort_AB0 out_root_ΩBe Sb (MkPos Ro []) κB1 lo0 HS
    ltac:(apply observe_spec; reflexivity) 3 Lc3 [0] HD0 Hin ltac:(by_decide) Hfa
    ltac:(intros c Hc; rewrite (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3); simpl; lia))
    as (n & ls & ks & cz & Hds).
  pose proof Hds as (H0 & Hk0 & Hnodes & Hcons & Hpend & Hidx & Hfa' & Hfc & HzN & HE).
  (* the terminal consumer: the [MkBox], [L_{s,n} = L_o] *)
  destruct Hfc as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & jj & HDN & _).
  destruct (data_tBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDN) as [(_ & Hl & _)|[(_ & Hl & _)|(-> & Hl & _)]];
    [simpl in Hl; simplify_eq Hl|simpl in Hl; simplify_eq Hl|].
  injection Hl as Hlsn.
  (* [n ≠ 0] *)
  destruct n as [|n']; [rewrite H0 in Hlsn; discriminate Hlsn|].
  (* [K_n] is the [Node] *)
  destruct (Hnodes (S n') ltac:(lia)) as [HDn _].
  destruct HDn as (τs1 & Ls1 & Ls1' & Θ1 & Γ1 & Σ1 & C1 & A1 & N1' & U1' & K1 & args1 & tc1 & A1' & N1'' & U1'' & HDN1).
  destruct (data_tBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDN1) as [(_ & Hl1 & _)|[(Hks & _ & _)|(_ & Hl1 & _)]].
  { simpl in Hl1. injection Hl1 as Hl1. rewrite Hlsn in Hl1. discriminate Hl1. }
  2: { simpl in Hl1. simplify_eq Hl1. }
  (* [n = 1] *)
  destruct n' as [|n''].
  - exists ls, ks, [1; 1; 0; 0]. split_and!; [exact Hds|exact H0|exact Hlsn|exact Hk0|exact Hks|reflexivity
      |apply M4_res_lc3|apply M4_res_lout|simpl; lia|by_decide|apply CR_base; by apply notin_fieldlinks_none].
  - exfalso.
    destruct (proj2 (Hcons (S n'') ltac:(lia))) as (τs2 & Ls2 & Ls2' & Θ2 & Γ2 & Σ2 & C2 & A2' & N2 & U2 & K2 & args2 &
      tc2 & A2'' & N2' & U2' & tt & a & HDN2 & Htt & Hx).
    destruct (data_tBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDN2) as [(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]];
      [by destruct tt| |by destruct tt].
    simpl in Hx. injection Hx as Ha.
    assert (Ha' : ls (S n'') = Lc2 ∨ ls (S n'') = Lc3) by (destruct tt as [|[|tt]]; simpl in Htt; simplify_eq; auto).
    destruct (Hnodes (S n'') ltac:(lia)) as [HDm _].
    destruct HDm as (τs3 & Ls3 & Ls3' & Θ3 & Γ3 & Σ3 & C3' & A3 & N3' & U3' & K3 & args3 & tc3 & A3' & N3'' & U3'' & HDN3).
    destruct (data_tBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDN3) as [(Hkm & _ & _)|[(_ & Hlm & _)|(_ & Hlm & _)]].
    + destruct (proj2 (Hcons n'' ltac:(lia))) as (τs4 & Ls4 & Ls4' & Θ4 & Γ4 & Σ4 & C4 & A4 & N4' & U4' & K4 & args4 &
        tc4 & A4' & N4'' & U4'' & tt4 & a4 & HDN4 & Htt4 & _).
      rewrite Hkm in HDN4.
      destruct (data_tBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDN4) as [(_ & _ & ->)|[(Hc4 & _ & _)|(Hc4 & _ & _)]];
        [by destruct tt4|discriminate Hc4|discriminate Hc4].
    + simpl in Hlm. injection Hlm as Hlm. rewrite Hlm in Ha'. destruct Ha' as [Ha'|Ha']; discriminate Ha'.
    + simpl in Hlm. simplify_eq Hlm.
Qed.

(** *** Ascent through the chain (case B)

    lem:claim-ascent's core on [tBz] at the written first subtree
    [Lc2^ρ = Lc2^{R_o.(MkBox,1)}] (root [U]), [κ = (MkBox,1)]: on every
    branch through the root input, the first consumer is the [Node] at
    [[1;0]], at its chain site, with destination [L_o^ρ] (root [N]); the
    returned sequence starts there and ends at the [MkBox] at
    [[1;1;0;0]], whose factored field [(MkBox,1)] has destination
    [L_o^{R_o}]; the index inequality is [idx M(L_o^ρ) = 0 < 1 =
    idx M(Lc2^ρ)]. Case A is excluded: no constructor of [tBz] has
    destination [Lc2^{R_o}]. *)
Example ex_chain_ascent_box :
  (∃ Sb, Branch tBz Sb ∧ MkBnd [] SIn ∈ Sb) ∧
  ∀ Sb, Branch tBz Sb → MkBnd [] SIn ∈ Sb →
    FirstAfter tBz Sb lc2 (MkBnd [] SIn) [1; 0] ∧ ChainConsumes DD tBz [1; 0] lc2 lout ∧ lout ∈ NB0 ∧
    (∃ n ls ks cz, DescendsWith (DD := DD) tBz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 M4 Sb (MkPos Ro []) κB1 Lo [1; 0] n ls ks cz ∧
      ls n = Lo ∧ cz = [1; 1; 0; 0]) ∧
    cur_idx (cTree 0 0) < cur_idx (cTree 1 1) ∧
    ¬ ∃ d, FieldConsumes DD tBz [1; 0] lc2 d κB1.
Proof.
  split; [apply branch_exists; by_decide|]. intros Sb HS Hin.
  destruct (ascent_core (DD := DD) (FD := []) tBz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl sd_eBz
    St4 M4 M4_unique creal_St4 nursery_St4 straddler_NB0 AOfSort_AB0 out_root_ΩBe Sb (MkPos Ro []) κB1 lo0 Lc2 HS Hin
    ltac:(apply observe_spec; reflexivity) ltac:(by_decide))
    as (c & Hfirst & [(Hfc & _ & _)|((La & n & ls & ks & cz & Hch & HaN & Hds & _) & Hnf)]).
  - exfalso.
    destruct Hfc as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & jj & HDN & _).
    destruct (data_tBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDN) as [(_ & Hl & _)|[(_ & Hl & _)|(_ & Hl & _)]];
      simpl in Hl; simplify_eq Hl.
  - assert (Hc : c = [1; 0])
      by (apply (consumer_at tBz [lc2] [1; 0] eq_refl c lc2); [by left|exact (proj1 (proj1 Hfirst))]).
    subst c.
    pose proof Hch as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & tt & a & HDN & _).
    destruct (data_tBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDN) as [(Hc0 & _ & _)|[(_ & Hl & _)|(Hc0 & _ & _)]];
      [discriminate Hc0| |discriminate Hc0].
    simpl in Hl. injection Hl as ->.
    pose proof Hds as (_ & _ & _ & _ & _ & _ & _ & Hfz & _).
    destruct Hfz as (τs1 & Ls1 & Ls1' & Θ1 & Γ1 & Σ1 & C1 & A1 & N1' & U1' & K1 & args1 & tc1 & A1' & N1'' & U1'' & jj & HDN1 & _).
    destruct (data_tBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDN1) as [(_ & Hl1 & _)|[(_ & Hl1 & _)|(-> & Hl1 & _)]];
      [simpl in Hl1; simplify_eq Hl1|simpl in Hl1; simplify_eq Hl1|].
    simpl in Hl1. injection Hl1 as Hlz.
    split_and!; [exact Hfirst|exact Hch|exact HaN|by exists n, ls, ks, [1; 1; 0; 0]|simpl; lia|exact Hnf].
Qed.

(** ** 5. Separate case branches (and equal clause bodies at distinct addresses)

    [case y of Leaf → MkBox L_o^{R_o} [L_o^ρ; L_o^{R_o.(MkBox,2)}]
             | Node(p', y', z') → MkBox L_o^{R_o} [L_o^ρ; L_o^{R_o.(MkBox,2)}]],
    [y : Tree@Ly^{R}], at a root input whose [C] holds both [MkBox] field
    links ([L1x^{R_o}], [L2x^{R_o}]) — the [Box]'s [Tree] at [ρ] is already
    written (a [Leaf]), and so is its [P]. Both clause bodies have the same
    subject and the same allocation input and output; each consumes
    [L_o^ρ] at its own address ([[1;0]], [[2;0]]). On a branch through
    clause [i] the first consumer of [L_o^ρ] after the root input is the
    body of clause [i] (lem:claim-ascent's first consumer), and the other
    clause's body is not on the branch. *)

Notation Ly := (MkAtom 220).
Notation ly := (MkLoc Ly pR).
Notation vyC := (MkVar 220).

Definition ΓBk : TEnv := {[vyC := MkLTy Tree ly]}.
Definition ΣBk : LocSet := {[ly; lout; lpB]}.
Definition CBk : CEnv := {[l1x := LAdvField lo0 MkBox 1 (MkLTy Tree lout); l2x := LAdvField l1x MkBox 2 (MkLTy P lpB)]}.
Definition GB : TyCtx := MkTyCtx ΓBk ΣBk CBk.
Definition scB : LTy := MkLTy Tree ly.

Definition bsB : list (Var * LTy) :=
  [(MkVar 221, MkLTy P (MkLoc (MkAtom 221) pRN)); (MkVar 222, MkLTy Tree (MkLoc (MkAtom 222) pR));
   (MkVar 223, MkLTy Tree (MkLoc (MkAtom 223) pR))].
Definition eMk : Expr := EData MkBox lo0 [VLoc lout; VLoc lpB].
Definition pLeafB : Pat := PClause Leaf [] eMk.
Definition pNodeB : Pat := PClause Node bsB eMk.
Definition ecB : Expr := ECase (VVar vyC) [pLeafB; pNodeB].

Definition jk (bs : list (Var * LTy)) (v : Val) (t : LTy) : EJ :=
  MkEJ Θh (MkTyCtx (bind_vars ΓBk bs) (bind_locs ΣBk bs) CBk) ΩBf2 (EVal v) t ΩBf2.
Definition tmkB (bs : list (Var * LTy)) : rtree TLabel :=
  RNode (MkTLabel (RData [Tree; P] [L1x; L2x] [])
    (JExp (MkEJ Θh (MkTyCtx (bind_vars ΓBk bs) (bind_locs ΣBk bs) CBk) ΩBf2 eMk tBx ΩBe)))
    [leaf RConcLoc (jk bs (VLoc lout) (MkLTy Tree lout)); leaf RConcLoc (jk bs (VLoc lpB) (MkLTy P lpB))].
Definition tclB (p : Pat) (bs : list (Var * LTy)) : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θh scB GB ΩBf2 p tBx ΩBe))) [tmkB bs].
Definition tscrB : rtree TLabel := leaf RVar (MkEJ Θh GB ΩBf2 (EVal (VVar vyC)) scB ΩBf2).
Definition tcB : rtree TLabel :=
  RNode (MkTLabel (RCase scB) (JExp (MkEJ Θh GB ΩBf2 ecB tBx ΩBe))) [tscrB; tclB pLeafB []; tclB pNodeB bsB].

Lemma valid_tmkB bs : TValid DD [] (tmkB bs).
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
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done| |tyat|reflexivity].
        unfold bind_locs. apply elem_of_union_l. unfold ΣBk. set_solver.
      * intros _. exists Tree. split; [done|]. eprem.
      * intros ?; lia.
    + split_and!.
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done| |tyat|reflexivity].
        unfold bind_locs. apply elem_of_union_l. unfold ΣBk. set_solver.
      * intros _. exists P. split; [done|]. eprem.
      * intros ?; lia.
Qed.

Ltac unfold_k := unfold ΓBk, ΣBk, CBk, NBf2, NBf1, NBm, UBm in *.
Ltac fresh_set_k := apply Fresh_locset_iff; intros ?x ?Hx; unfold_k; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv_k := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold_k; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac fresh_cenv_k := apply Fresh_cenv_iff; intros ?l ?le ?Hx; unfold_k; map_cases Hx; (split; by_decide).

Lemma fresh_k a : a = MkAtom 221 ∨ a = MkAtom 222 ∨ a = MkAtom 223 → FreshCtx (NAtom a) GB ΩBf2.
Proof.
  intros Ha. unfold FreshCtx, GB, ΩBf2. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [destruct Ha as [->|[->| ->]]; fresh_tenv_k|destruct Ha as [->|[->| ->]]; fresh_set_k
              |destruct Ha as [->|[->| ->]]; fresh_cenv_k| |destruct Ha as [->|[->| ->]]; fresh_set_k
              |destruct Ha as [->|[->| ->]]; fresh_set_k].
  apply AFresh_atom. intros R f π L' HA Hf. unfold ABp2 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
  unfold fam_point in Hf. destruct (decide (π = [])); [injection Hf as <-; destruct Ha as [->|[->| ->]]; done|].
  destruct (decide (π = [])); [done|]. apply fam_const_Some in Hf as [-> _]. destruct Ha as [->|[->| ->]]; done.
Qed.

Lemma valid_tclB1 : TValid DD [] (tclB pLeafB []).
Proof.
  apply adequacy_Pattern. split.
  - unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!.
    + apply InCtors_Tree_Leaf.
    + intros i b Hb. done.
    + constructor.
    + constructor.
    + intros i b Hb. done.
    + intros i b Hb. done.
  - eexists. split_and!; [done|apply valid_tmkB|eprem].
Qed.

Lemma valid_tclB2 : TValid DD [] (tclB pNodeB bsB).
Proof.
  apply adequacy_Pattern. split.
  - unfold Rule_Pattern. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
    + apply InCtors_Tree_Node.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; apply fresh_k; auto.
    + by_decide.
    + by_decide.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; done.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; done.
  - eexists. split_and!; [done|apply valid_tmkB|eprem].
Qed.

Lemma valid_tcB : TValid DD [] tcB.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - exists tscrB. split_and!; [done| |eprem].
    apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold ΣBk; set_solver|tyat|reflexivity].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [apply valid_tclB1|eprem].
    + split; [apply valid_tclB2|eprem].
Qed.

Lemma cc_tcB : ClauseComplete tcB.
Proof.
  apply ClauseComplete_node. split; [intros n [= <-]; lia|].
  repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|]);
    repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|]);
    repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|constructor]).
Qed.

(** *** The root input's store and map

    [St5]: the [Box]'s [Tree] (a [Leaf]) at [ρ[0]] and its [P] at
    [R_o.(MkBox,2)[0]]; [M5]: [L_o^{R_o} ↦ ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)], [L1x^{R_o} ↦
    ⟨0⟩(⟨1⟩(⟨0⟩), ⟨0⟩)], [L2x^{R_o} ↦ ⟨0⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]. *)

Definition St5 : Store := [(MkAddr ρB 0, Leaf); (MkAddr (MkPos Ro [κB2]) 0, MkP)].
Definition M5 : MEnv := {[lo0 := cBox 0 0 0 0; l1x := cBox 0 1 0 0; l2x := cBox 0 1 0 1]}.

Lemma M5_res l c : M5 !! l = Some c → pos_path (loc_pos l) = [] → pos_region (loc_pos l) = Ro → MRes DD Θh M5 l c.
Proof.
  intros HM Hp Hr. destruct l as [L [R π]]. simpl in *. subst.
  apply (MRes_at _ _ _ _ _ Box Box); [done|reflexivity|constructor].
Qed.

Lemma M5_unique : MAtomsUnique M5.
Proof. atoms_unique M5. Qed.

Lemma creal_St5 : CReal DD Θh St5 CBk M5.
Proof.
  intros l le Hl. unfold CBk in Hl. map_cases Hl.
  - apply Realizes_Field_iff. split; [done|]. exists (cBox 0 1 0 0), (cBox 0 0 0 0), (cTree 0 0), (cTree 1 0).
    split_and!; [by apply M5_res|by apply M5_res|reflexivity| |reflexivity].
    apply VWF_iff_tree. exists (Examples.Traversal.leaf ρB 0 0). split; [apply leaf_valid; tag_at|reflexivity].
  - apply Realizes_Field_iff. split; [done|]. exists (cBox 0 1 0 1), (cBox 0 1 0 0), (cP 0), (cP 1).
    split_and!; [by apply M5_res|by apply M5_res|reflexivity| |reflexivity].
    apply VWF_iff_tree. exists (mkp (MkPos Ro [κB2]) 0). split; [apply mkp_valid; tag_at|reflexivity].
Qed.

Lemma NBf2_roots x : x ∈ NBf2 → pos_path (loc_pos x) = [].
Proof. unfold NBf2, NBf1, NBm. set_unfold. by intros [[->| ->]| ->]. Qed.

Lemma nursery_St5 : Nursery DD Θh St5 M5 NBf2.
Proof.
  intros l Hl. unfold NBf2, NBf1, NBm in Hl. set_unfold in Hl. destruct Hl as [[->| ->]| ->].
  - exists (cBox 0 0 0 0). split; [by apply M5_res|by_decide].
  - exists (cBox 0 1 0 0). split; [by apply M5_res|by_decide].
  - exists (cBox 0 1 0 1). split; [by apply M5_res|by_decide].
Qed.

Lemma straddler_NBf2 A : Straddler DD Θh CBk A NBf2.
Proof.
  intros R π E x _ Hx Hpos (π' & τ & Hne & _ & _ & Hin). apply NBf2_roots in Hin. apply NBf2_roots in Hx.
  rewrite Hpos in Hx. simpl in Hx, Hin. subst π. by destruct π'.
Qed.

Lemma AOfSort_ABp2 : AOfSort DD Θh ABp2.
Proof.
  intros R' f Hf. unfold ABp2 in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists Box. split; [reflexivity|]. intros π. unfold fam_point, fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|apply paths_Box; tauto|by destruct H'].
Qed.

Lemma sd_ecB : ScopeDisc ecB.
Proof. apply (SinglyBound_ScopeDisc_main _ [] (MkAtom 120) (MkRegion 120)). by_decide. Qed.

(** Every consumer of a listed location is at a listed address (computed). *)
Definition cons_in (t : rtree TLabel) (xs : list Loc) (qs : list NodeAddr) : bool :=
  forallb (λ c, forallb (λ x, negb (bool_decide (rname_at t c = Some NDataR)) ||
    negb (bool_decide (x ∈ BU t (MkBnd c SIn))) || bool_decide (x ∈ BU t (MkBnd c SOut)) ||
    bool_decide (c ∈ qs)) xs) (addrs t).

Lemma cons_in_spec t xs qs : cons_in t xs qs = true → ∀ c x, x ∈ xs → Consumes t c x → c ∈ qs.
Proof.
  intros H c x Hx Hc. pose proof (Consumes_addr _ _ _ Hc) as Ha. pose proof (rname_Consumes _ _ _ Hc) as Hr.
  destruct Hc as (_ & H1 & H2). unfold cons_in in H. rewrite forallb_forall in H.
  apply elem_of_list_In in Ha. specialize (H c Ha). rewrite forallb_forall in H.
  apply elem_of_list_In in Hx. specialize (H x Hx).
  apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]|]|].
  - exfalso. apply negb_true_iff, bool_decide_eq_false in H. done.
  - exfalso. apply negb_true_iff, bool_decide_eq_false in H. done.
  - exfalso. apply bool_decide_eq_true in H. done.
  - by apply bool_decide_eq_true in H.
Qed.

Lemma FCk i bs : label_at tcB [i; 0] = Some (rlabel (tmkB bs)) → FieldConsumes DD tcB [i; 0] lout lo0 κB1.
Proof.
  intros Hl. pose proof (valid_tmkB bs) as Hv. unfold tmkB in Hv. apply adequacy_Data in Hv as (Hr & _).
  exists [Tree; P], [L1x; L2x], [], Θh, (bind_vars ΓBk bs), (bind_locs ΣBk bs), CBk, ABp2, NBf2, UBm, MkBox,
    [VLoc lout; VLoc lpB], tBx, ABc, ∅, {[lo0]}, 1.
  split_and!; [split; [exact Hl|exact Hr]|reflexivity|lia|by_decide|reflexivity].
Qed.

Lemma branch_first i k : (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) →
  ∀ S, Branch tcB S → MkBnd [i] SIn ∈ S →
    (∀ c, FirstAfter tcB S lout (MkBnd [] SIn) c ↔ c = [i; 0]) ∧ MkBnd [k; 0] SIn ∉ S ∧ MkBnd [k] SIn ∉ S.
Proof.
  intros Hik S HS Hi.
  assert (Hroot : MkBnd [] SIn ∈ S).
  { apply (branch_in_mem (DD := DD) (FD := []) tcB S [] (MkBnd [i] SIn) valid_tcB cc_tcB HS); [by apply HasBnd_root|done|].
    by exists [i]. }
  pose proof HS as [[_ HC] _].
  assert (Hnot : ∀ q, MkBnd (k :: q) SIn ∉ S).
  { intros q Hk. apply (sibling_incomparable tcB [] i k (MkBnd [i] SIn) (MkBnd (k :: q) SIn)); [reflexivity|lia|by exists []|by exists q|by apply HC]. }
  assert (Hf : ∀ c, FirstAfter tcB S lout (MkBnd [] SIn) c → c = [i; 0]).
  { intros c ((Hc & HcS & _) & _ & _).
    pose proof (cons_in_spec tcB [lout] [[1; 0]; [2; 0]] eq_refl c lout ltac:(by left) Hc) as Hq.
    repeat (apply elem_of_cons in Hq as [->|Hq]); [| |by apply not_elem_of_nil in Hq];
      destruct Hik as [[-> ->]|[-> ->]]; first [done|exfalso; exact (Hnot [0] HcS)]. }
  split_and!; [|exact (Hnot [0])|exact (Hnot [])].
  intros c. split; [exact (Hf c)|intros ->].
  destruct (ascent_core (DD := DD) (FD := []) tcB Θh GB ΩBf2 ecB tBx ΩBe valid_tcB cc_tcB eq_refl sd_ecB
    St5 M5 M5_unique creal_St5 nursery_St5 (straddler_NBf2 _) AOfSort_ABp2 out_root_ΩBe
    S (MkPos Ro []) κB1 l2x Lo HS Hroot ltac:(apply observe_spec; reflexivity) ltac:(by_decide))
    as (c & Hfirst & _).
  rewrite <-(Hf c Hfirst). exact Hfirst.
Qed.

(** The two clause bodies: the same subject, the same allocation input and
    output, at distinct, incomparable addresses; each consumes [L_o^ρ]. On a
    branch through clause [i], [FirstAfter] from the root input picks
    exactly clause [i]'s body (via lem:claim-ascent's core; case (A)'s
    field consumption is shown directly), and
    no boundary of the other clause is on the branch. Actual derivation,
    actual store and map witnesses. *)
Example ex_case_branches_ascent :
  TValid DD [] tcB ∧ ClauseComplete tcB ∧
  Consumes tcB [1; 0] lout ∧ Consumes tcB [2; 0] lout ∧ (∀ c, Consumes tcB c lout → c = [1; 0] ∨ c = [2; 0]) ∧
  BU tcB (MkBnd [1; 0] SIn) = BU tcB (MkBnd [2; 0] SIn) ∧ BU tcB (MkBnd [1; 0] SOut) = BU tcB (MkBnd [2; 0] SOut) ∧
  BN tcB (MkBnd [1; 0] SIn) = BN tcB (MkBnd [2; 0] SIn) ∧
  (∃ j1 j2, label_at tcB [1; 0] = Some (MkTLabel (RData [Tree; P] [L1x; L2x] []) (JExp j1)) ∧
     label_at tcB [2; 0] = Some (MkTLabel (RData [Tree; P] [L1x; L2x] []) (JExp j2)) ∧ ej_e j1 = ej_e j2) ∧
  ([1; 0] : NodeAddr) ≠ [2; 0] ∧ ¬ Comparable tcB (MkBnd [1; 0] SIn) (MkBnd [2; 0] SIn) ∧
  FieldConsumes DD tcB [1; 0] lout lo0 κB1 ∧ FieldConsumes DD tcB [2; 0] lout lo0 κB1 ∧
  (∃ S1, Branch tcB S1 ∧ MkBnd [1] SIn ∈ S1) ∧ (∃ S2, Branch tcB S2 ∧ MkBnd [2] SIn ∈ S2) ∧
  (∀ S, Branch tcB S → MkBnd [1] SIn ∈ S →
     (∀ c, FirstAfter tcB S lout (MkBnd [] SIn) c ↔ c = [1; 0]) ∧ MkBnd [2; 0] SIn ∉ S ∧ MkBnd [2] SIn ∉ S) ∧
  (∀ S, Branch tcB S → MkBnd [2] SIn ∈ S →
     (∀ c, FirstAfter tcB S lout (MkBnd [] SIn) c ↔ c = [2; 0]) ∧ MkBnd [1; 0] SIn ∉ S ∧ MkBnd [1] SIn ∉ S).
Proof.
  assert (Hcons : ∀ i bs, subtree_at tcB [i; 0] = Some (tmkB bs) → lout ∈ BU tcB (MkBnd [i; 0] SIn) →
    lout ∉ BU tcB (MkBnd [i; 0] SOut) → Consumes tcB [i; 0] lout).
  { intros i bs Hs H1 H2. split; [exists (tmkB bs), [Tree; P], [L1x; L2x], []; split; [exact Hs|reflexivity]|done]. }
  split_and!.
  - exact valid_tcB.
  - exact cc_tcB.
  - apply (Hcons 1 []); [reflexivity|by_decide|by_decide].
  - apply (Hcons 2 bsB); [reflexivity|by_decide|by_decide].
  - intros c Hc. pose proof (cons_in_spec tcB [lout] [[1; 0]; [2; 0]] eq_refl c lout ltac:(by left) Hc) as Hq.
    repeat (apply elem_of_cons in Hq as [->|Hq]); [by left|by right|by apply not_elem_of_nil in Hq].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eexists _, _. split_and!; [reflexivity|reflexivity|reflexivity].
  - done.
  - apply (sibling_incomparable tcB [] 1 2); [reflexivity|lia|by exists [0]|by exists [0]].
  - exact (FCk 1 [] eq_refl).
  - exact (FCk 2 bsB eq_refl).
  - apply branch_exists. by_decide.
  - apply branch_exists. by_decide.
  - intros S HS H1. exact (branch_first 1 2 ltac:(by left) S HS H1).
  - intros S HS H2. exact (branch_first 2 1 ltac:(by right) S HS H2).
Qed.
