(** * lem:chain-walk and lem:entry-front-identity: examples

    Every example below is a full theorem application: an exported theorem
    of [Results.ChainWalk] ([lem_chain_walk], [chain_tree_kids],
    [lem_entry_front_identity], [entry_front_root]) applied to an actual
    valid derivation, a T-DataConstructor node of it whose [C], [A], [N],
    [U] are the derivation's root input's, and an actual store and location
    map at that input, with every hypothesis discharged: [MWF], swf:constraints,
    swf:nursery, swf:claims-walk, the write log at the allocated positions,
    [⊢data] ([DD_wf]) and the observation of the root [A] at the
    destination. The returned tree and end cursor are then identified with a
    concrete tree by lem:vwf-fun (1) ([lem_vwf_fun_functional]), so the threading
    sequences and children are stated as concrete cursors and trees.

    Three constructor occurrences:
    - [Node L^R [p; y; z]], [Examples.ResultRoot]'s [h7] at its own root
      ([pJ = []]), store [St7], map [M7]: [m = 1], [p = 2].
    - [Leaf Lc3^ρ], [ρ = R_o.(MkBox,1)], at [[0]] of
      [Examples.ClaimDescends]'s [tBz], store [St4], map [M4]: [m = p = 0].
    - [MkBox L_o^{R_o} [L_o^ρ; L_o^{R_o.(MkBox,2)}]] at [[1;0]] of
      [Examples.ClaimDescends]'s case [tcB] (inside the [Leaf] clause),
      store [St5], map [M5]: [m = 2], [p = 0].

    - [ex_node_chain_walk] (self-recursive threading; child preservation): the [Node]'s traversal at
      [S'' = St7 · (R[0], Node)] is [Examples.Traversal.node R 0 0]; its
      threading: [d_0 = M(L^R) = ⟨0⟩(⟨0⟩)], [d_1 = M(L1^R) = ⟨0⟩(⟨1⟩)] (the
      payload's end replaced in), [f_0 = tagNext(d_1) = ⟨1⟩(⟨1⟩) = M(L2^R)],
      [f_1 = M(L3^R) = ⟨2⟩(⟨1⟩)], end [f_2 = ⟨3⟩(⟨1⟩)]; its children, named,
      are the payload [mkp R.(Node,1) 0] and the two leaves [leaf R 1 1],
      [leaf R 2 1], each valid at [St7] and at [S''] ([chain_tree_kids]);
      the root itself is not valid at [St7].
    - [ex_node_endpoints]: the same facts read from [ChainTree] alone:
      [M(L1^R) = d_1], [M(L3^R) = f_1], and the end [⟨3⟩(⟨1⟩)] is the end of
      a traversal at [St7] from [M(L3^R)] ([ChainNode]'s [p > 0] endpoint).
    - [ex_node_entry_front] (the [p > 0] case): [E = A(R.ε) = L3^R],
      consumable, not pending; its every frontier is [⟨3⟩(⟨1⟩)], equal to
      the result cursor ([entry_front_root]'s [p > 0] branch); the nonroot
      identity at [(Node,1)] reads [⟨1⟩] on both sides. It does not
      separate the frontier from [M(E) = ⟨2⟩(⟨1⟩)], which reads [⟨1⟩] there
      too; only the root does. The informative nonroot instance is
      [ex_box_entry_front], at [p = 0].
    - [ex_leaf_chain_walk] (a nullary constructor at a nonempty base path): the nullary [Leaf] at the
      nonempty base path [ρ = R_o.(MkBox,1)]: [S'' = St4 · (ρ[2], Leaf)], the
      tree is [leaf ρ 2 1], [d_0 = M(Lc3^ρ) = ⟨2⟩(⟨1⟩)], [f_0 = tagNext(d_0) =
      ⟨3⟩(⟨1⟩)], no children.
    - [ex_leaf_entry_front] (the root difference at p = 0): [E = A(ρ) = Lc3^ρ], pending; its
      frontier is [M(Lc3^ρ) = ⟨2⟩(⟨1⟩)], the result cursor [⟨3⟩(⟨1⟩)]:
      [entry_front_root]'s [p = 0] branch, [3 = S 2] with equal entries; the
      cursors differ.
    - [ex_box_chain_walk] (two factored fields; a field type with a further path): the [MkBox] at [R_o.ε] with
      two factored fields [Tree; P]: [d_0 = M(L_o^{R_o}) = ⟨0⟩(⟨0⟩(⟨0⟩),
      ⟨0⟩)], [d_1 = M(L1x^{R_o}) = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨0⟩) ≠ d_0] (the [Tree]
      field's end [⟨1⟩(⟨0⟩)] replaced in), [d_2 = M(L2x^{R_o}) =
      ⟨0⟩(⟨1⟩(⟨0⟩), ⟨1⟩)], [f_0 = tagNext(d_2) = ⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]; the
      children are [leaf ρ 0 0] (a [Tree], whose type has the further path
      [(Node,1)]) and [mkp R_o.(MkBox,2) 0], valid at [St5] and at [S''].
    - [ex_box_entry_front] (the informative nonroot identity): [E = A(R_o.ε)
      = L2x^{R_o}], pending, frontier [M(L2x) = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]; at the
      nonempty path [(MkBox,1)] both cursors project to [⟨1⟩(⟨0⟩)], which is
      not a zero cursor and differs from the destination's own [M(L_o^{R_o})↓
      (MkBox,1) = ⟨0⟩(⟨0⟩)]; at [(MkBox,1).(Node,1)] (the field type's own
      nonempty path) both read [⟨0⟩], at [(MkBox,2)] both [⟨1⟩]; the root
      indices are [1 = S 0]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.ChainWalk
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelowWrapper.
From SoCal Require Examples.MaxStamp.

Notation tleaf := Examples.Traversal.leaf.
Notation tmkp := Examples.Traversal.mkp.
Notation tnode := Examples.Traversal.node.
Notation pR0 := (MkPos Ro []).
Notation pRB2 := (MkPos Ro [κB2]).

Ltac in_written := apply written_at_spec; by_decide.
Ltac not_written := rewrite written_at_spec; by_decide.
Ltac tagat := split; [by_decide|first [by exists 0|by exists 1|by exists 2|by exists 3|by exists 4]].

(** ** 1. The [Node] at [h7]'s root *)

Definition GA : TyCtx := MkTyCtx Γh6 Σh6 Ch3.
Definition CF7 : gmap Key cursor := {[κN1 := cP 0]}.
Definition S7'' : Store := snoc St7 (MkAddr pR 0) Node.

Lemma M7_keys : MKeysTyped DD Θh M7.
Proof.
  intros l c Hl. unfold M7 in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|constructor|apply cTree_IsCursor].
Qed.

Lemma M7_wf : MWF DD Θh M7.
Proof. split; [exact M7_keys|exact M7_unique]. Qed.

Lemma wlog7 : WLog (AllocPos DD Θh M7) St7.
Proof.
  apply (Examples.MaxStamp.wlog_root _ M7 Lb Rb Tree (cTree 0 0));
    [reflexivity|reflexivity|apply cTree_IsCursor|by_decide|unfold WriteOnce; by_decide].
Qed.

(** swf:claims-walk at [U6 = {L^{R.(Node,1)}, L2^R, L3^R}]: the payload and
    the two leaves are written and traverse. *)
Lemma walk7 : ClaimsWalk DD Θh St7 M7 U6.
Proof.
  intros l Hl. unfold U6 in Hl. set_unfold in Hl. destruct Hl as [[->| ->]| ->].
  - exists (cP 0). split_and!.
    + apply (MRes_below' _ _ _ _ _ (cTree 0 0) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity].
    + in_written.
    + exists P, (cP 1). split; [tyat|]. apply VWF_iff_tree. exists (tmkp pRN 0).
      split; [apply mkp_valid; tagat|reflexivity].
  - exists (cTree 1 1). split_and!; [apply M7_res_L2|in_written|].
    exists Tree, (cTree 2 1). split; [tyat|]. apply VWF_iff_tree. exists (tleaf pR 1 1).
    split; [apply leaf_valid; tagat|reflexivity].
  - exists (cTree 2 1). split_and!; [apply M7_res_L3|in_written|].
    exists Tree, (cTree 3 1). split; [tyat|]. apply VWF_iff_tree. exists (tleaf pR 2 1).
    split; [apply leaf_valid; tagat|reflexivity].
Qed.

Lemma HJ7 : label_at h7 [] =
  Some (MkTLabel (RData [P; Tree; Tree] [L1] [L2; L3]) (JExp (MkEJ Θh GA Ω6 e7 tT Ωf))).
Proof. reflexivity. Qed.

Lemma node7_valid : Valid DD S7'' (tnode pR 0 0).
Proof. apply node_valid; tagat. Qed.

(** lem:chain-walk at [h7]. *)
Lemma cw7 :
  TyAt DD Θh pR Tree ∧ 0 ∉ written_at St7 pR ∧ AllocPos DD Θh M7 pR ∧ WLog (AllocPos DD Θh M7) S7'' ∧
  Extends St7 S7'' ∧ Stamp S7'' (MkAddr pR 0) (cells St7) ∧
  ∃ c tr, VWF DD S7'' pR (CMk 0 CF7) Tree c ∧ Valid DD S7'' tr ∧ vconcl tr = VJ pR (CMk 0 CF7) Tree c ∧
    ¬ Valid DD St7 tr ∧ ChainTree DD Θh M7 St7 pR 0 CF7 Tree Node [P; Tree; Tree] Lb [L1] [L2; L3] tr.
Proof.
  exact (lem_chain_walk (DD := DD) (FD := FDh) h7 Θh GA Ω6 e7 tT Ωf valid_h7 eq_refl St7 M7 M7_wf creal_St7
    nursery_St7 walk7 [] [P; Tree; Tree] [L1] [L2; L3] Θh GA Ω6 Node (lr Lb) [VVar vp; VVar vy; VVar vz] tT Ωf
    HJ7 eq_refl ltac:(reflexivity) eq_refl eq_refl 0 CF7 wlog7 M7_res_Lb).
Qed.

Example ex_node_chain_walk :
  TyAt DD Θh pR Tree ∧ 0 ∉ written_at St7 pR ∧ WLog (AllocPos DD Θh M7) S7'' ∧ Extends St7 S7'' ∧
  Stamp S7'' (MkAddr pR 0) 3 ∧
  ∃ c tr, VWF DD S7'' pR (cTree 0 0) Tree c ∧ Valid DD S7'' tr ∧ ¬ Valid DD St7 tr ∧
    ChainTree DD Θh M7 St7 pR 0 CF7 Tree Node [P; Tree; Tree] Lb [L1] [L2; L3] tr ∧
    (* the tree and the end cursor, identified *)
    tr = tnode pR 0 0 ∧ c = cTree 3 1 ∧
    (* the counts and the instance data *)
    vi_con (vt_inst tr) = Node ∧ vi_m (vt_inst tr) = 1 ∧ vi_p (vt_inst tr) = 2 ∧
    (* the chain cursors: [d_0 = M(L^R)], [d_1 = M(L1^R)], the payload's end replaced in *)
    MRes DD Θh M7 (lr Lb) (cTree 0 0) ∧ MRes DD Θh M7 (lr L1) (cTree 0 1) ∧
    vi_d (vt_inst tr) = [cTree 0 0; cTree 0 1] ∧ vi_g (vt_inst tr) = [cP 1] ∧
    cTree 0 1 = replace (cTree 0 0) κN1 (cP 1) ∧
    (* the child cursors: [f_0 = tagNext(d_1) = M(L2^R)], [f_1 = M(L3^R)], then the end *)
    MRes DD Θh M7 (lr L2) (cTree 1 1) ∧ MRes DD Θh M7 (lr L3) (cTree 2 1) ∧
    vi_f (vt_inst tr) = [tag_next (cTree 0 1); cTree 2 1; cTree 3 1] ∧ tag_next (cTree 0 1) = cTree 1 1 ∧
    vi_out (vt_inst tr) = cTree 3 1 ∧
    (* the ordered children, valid at the old store and across the append *)
    vt_kids tr = [tmkp pRN 0; tleaf pR 1 1; tleaf pR 2 1] ∧
    (∀ k, k ∈ vt_kids tr → Valid DD St7 k ∧ Valid DD S7'' k).
Proof.
  destruct cw7 as (HT & Hun & _ & Hwl & Hext & Hst & c & tr & Hvwf & Hv & Hc & Hnv & Htr).
  destruct (lem_vwf_fun_functional S7'' pR (CMk 0 CF7) Tree c (cTree 3 1) tr (tnode pR 0 0) DD_wf (proj2 Hwl)
    Hv Hc node7_valid eq_refl) as [-> ->].
  split_and!; [exact HT|exact Hun|exact Hwl|exact Hext|exact Hst|].
  exists (cTree 3 1), (tnode pR 0 0). split_and!; try done.
  - exact M7_res_Lb.
  - exact M7_res_L1.
  - exact M7_res_L2.
  - exact M7_res_L3.
  - exact (chain_tree_kids Θh M7 St7 S7'' pR 0 CF7 Tree Node [P; Tree; Tree] Lb [L1] [L2; L3] _ Htr Hext
      (proj2 Hwl)).
Qed.

(** The chain resolutions and the [p > 0] endpoint read from [ChainTree]
    alone, without the standalone resolution lemmas: [M(L1^R) = d_1],
    [M(L3^R) = f_1], and the end is a traversal's at [St7] from [M(L3^R)]. *)
Example ex_node_endpoints :
  MRes DD Θh M7 (lr L1) (cTree 0 1) ∧ MRes DD Θh M7 (lr L3) (cTree 2 1) ∧
  ∃ c0, MRes DD Θh M7 (lr L3) c0 ∧ VWF DD St7 pR c0 Tree (cTree 3 1).
Proof.
  destruct cw7 as (_ & _ & _ & Hwl & _ & _ & c & tr & _ & Hv & Hc & _ & Htr).
  destruct (lem_vwf_fun_functional S7'' pR (CMk 0 CF7) Tree c (cTree 3 1) tr (tnode pR 0 0) DD_wf (proj2 Hwl)
    Hv Hc node7_valid eq_refl) as [-> ->].
  destruct Htr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hd & _ & Hf & _ & _ & Hendp).
  split_and!.
  - destruct (Hd 1 L1 eq_refl) as (d & Hd1 & Hr). simpl in Hd1. injection Hd1 as <-. exact Hr.
  - destruct (Hf 1 L3 eq_refl) as (f & Hf1 & Hr). simpl in Hf1. injection Hf1 as <-. exact Hr.
  - destruct (Hendp ltac:(change (0 < 2); lia)) as (a & c0 & Ha & Hr & Hv0).
    change ([L2; L3] !! 1 = Some a) in Ha. injection Ha as <-. exists c0. split; [exact Hr|exact Hv0].
Qed.

(** lem:entry-front-identity at [h7]: the [p > 0] case. *)
Lemma front7 : Front DD Θh St7 M7 N4 (lr L3) (cTree 3 1).
Proof.
  apply (Front_traversal _ _ _ _ (cTree 2 1) Tree); [unfold N4; set_solver|exact M7_res_L3|tyat|].
  apply VWF_iff_tree. exists (tleaf pR 2 1). split; [apply leaf_valid; tagat|reflexivity].
Qed.

Example ex_node_entry_front :
  ObsAt DD Θh (Ac L3) pR (OLoc (lr L3)) ∧ lr L3 ∉ N4 ∧
  (∃ cf, Front DD Θh St7 M7 N4 (lr L3) cf) ∧
  (∀ cf, Front DD Θh St7 M7 N4 (lr L3) cf → cf = cTree 3 1) ∧
  (∀ fc cf, VWF DD S7'' pR (cTree 0 0) Tree fc → Front DD Θh St7 M7 N4 (lr L3) cf → fc = cf) ∧
  (∀ fc cf, VWF DD S7'' pR (cTree 0 0) Tree fc → Front DD Θh St7 M7 N4 (lr L3) cf →
     proj fc [κN1] = Some (cP 1) ∧ proj cf [κN1] = Some (cP 1)).
Proof.
  assert (HE : ObsAt DD Θh (Ac L3) pR (OLoc (lr L3))) by obs.
  assert (Hm : length [P; Tree; Tree] - num_factored [P; Tree; Tree] (lty_ty tT) = 2) by reflexivity.
  pose proof (lem_entry_front_identity (DD := DD) (FD := FDh) h7 Θh GA Ω6 e7 tT Ωf valid_h7 eq_refl St7 M7 M7_wf
    creal_St7 nursery_St7 walk7 [] [P; Tree; Tree] [L1] [L2; L3] Θh GA Ω6 Node (lr Lb) [VVar vp; VVar vy; VVar vz] tT
    Ωf HJ7 eq_refl ltac:(reflexivity) eq_refl eq_refl 0 CF7 (lr L3) DD_wf wlog7 M7_res_Lb HE) as [Hex Hid].
  split_and!; [exact HE|unfold N4; set_solver|exact Hex| | |].
  - intros cf Hcf. exact (Front_functional _ _ _ _ _ _ DD_wf M7_unique Hcf front7).
  - intros fc cf Hfc Hcf.
    destruct (entry_front_root (DD := DD) (FD := FDh) h7 Θh GA Ω6 e7 tT Ωf valid_h7 eq_refl St7 M7 M7_wf creal_St7
      nursery_St7 walk7 [] [P; Tree; Tree] [L1] [L2; L3] Θh GA Ω6 Node (lr Lb) [VVar vp; VVar vy; VVar vz] tT Ωf
      HJ7 eq_refl ltac:(reflexivity) eq_refl eq_refl 0 CF7 (lr L3) fc cf DD_wf wlog7 M7_res_Lb HE Hfc Hcf)
      as [_ Hp]. apply Hp. rewrite Hm. lia.
  - intros fc cf Hfc Hcf.
    destruct (Hid fc cf Hfc Hcf [κN1] PathOf_Tree_N1 ltac:(done)) as (x & Hx1 & Hx2).
    assert (fc = cTree 3 1) as ->.
    { apply (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (proj2 (proj1 (proj2 (proj2 (proj2 cw7)))))) with (1 := Hfc).
      apply VWF_iff_tree. exists (tnode pR 0 0). split; [exact node7_valid|reflexivity]. }
    simpl in Hx1. injection Hx1 as <-. done.
Qed.

(** ** 2. The nullary [Leaf] at [tBz]'s [[0]], at [ρ = R_o.(MkBox,1)] *)

Definition GB0 : TyCtx := MkTyCtx ∅ ΣB0 CBr.
Definition CF4 : gmap Key cursor := {[κN1 := cP 1]}.
Definition S4'' : Store := snoc St4 (MkAddr ρB 2) Leaf.

Lemma walk4 : ClaimsWalk DD Θh St4 M4 UB0.
Proof. exact (proj1 walk_cover_order4). Qed.

Lemma HJ4 : label_at tBz [0] =
  Some (MkTLabel (RData [] [] []) (JExp (MkEJ Θh GB0 ΩB0 (EData Leaf lc3 []) (MkLTy Tree lc3) ΩBz))).
Proof. reflexivity. Qed.

Lemma leaf4_valid : Valid DD S4'' (tleaf ρB 2 1).
Proof. apply leaf_valid. tagat. Qed.

Lemma cw4 :
  TyAt DD Θh ρB Tree ∧ 2 ∉ written_at St4 ρB ∧ AllocPos DD Θh M4 ρB ∧ WLog (AllocPos DD Θh M4) S4'' ∧
  Extends St4 S4'' ∧ Stamp S4'' (MkAddr ρB 2) (cells St4) ∧
  ∃ c tr, VWF DD S4'' ρB (CMk 2 CF4) Tree c ∧ Valid DD S4'' tr ∧ vconcl tr = VJ ρB (CMk 2 CF4) Tree c ∧
    ¬ Valid DD St4 tr ∧ ChainTree DD Θh M4 St4 ρB 2 CF4 Tree Leaf [] Lc3 [] [] tr.
Proof.
  exact (lem_chain_walk (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl St4 M4 M4_wf creal_St4
    nursery_St4 walk4 [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz
    HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl 2 CF4 wlog4 M4_res_lc3).
Qed.

Example ex_leaf_chain_walk :
  TyAt DD Θh ρB Tree ∧ 2 ∉ written_at St4 ρB ∧ WLog (AllocPos DD Θh M4) S4'' ∧ Extends St4 S4'' ∧
  Stamp S4'' (MkAddr ρB 2) 3 ∧
  ∃ c tr, VWF DD S4'' ρB (cTree 2 1) Tree c ∧ Valid DD S4'' tr ∧ ¬ Valid DD St4 tr ∧
    ChainTree DD Θh M4 St4 ρB 2 CF4 Tree Leaf [] Lc3 [] [] tr ∧
    tr = tleaf ρB 2 1 ∧ c = cTree 3 1 ∧
    vi_con (vt_inst tr) = Leaf ∧ vi_m (vt_inst tr) = 0 ∧ vi_p (vt_inst tr) = 0 ∧
    MRes DD Θh M4 lc3 (cTree 2 1) ∧ vi_d (vt_inst tr) = [cTree 2 1] ∧
    vi_f (vt_inst tr) = [tag_next (cTree 2 1)] ∧ vi_out (vt_inst tr) = cTree 3 1 ∧ vt_kids tr = [].
Proof.
  destruct cw4 as (HT & Hun & _ & Hwl & Hext & Hst & c & tr & Hvwf & Hv & Hc & Hnv & Htr).
  destruct (lem_vwf_fun_functional S4'' ρB (CMk 2 CF4) Tree c (cTree 3 1) tr (tleaf ρB 2 1) DD_wf (proj2 Hwl)
    Hv Hc leaf4_valid eq_refl) as [-> ->].
  split_and!; [exact HT|exact Hun|exact Hwl|exact Hext|exact Hst|].
  exists (cTree 3 1), (tleaf ρB 2 1). split_and!; try done. exact M4_res_lc3.
Qed.

(** lem:entry-front-identity at the [Leaf]: the [p = 0] case. *)
Lemma front4 : Front DD Θh St4 M4 NB0 lc3 (cTree 2 1).
Proof. apply Front_pending; [unfold NB0; set_solver|exact M4_res_lc3]. Qed.

Example ex_leaf_entry_front :
  ObsAt DD Θh AB0 ρB (OLoc lc3) ∧ lc3 ∈ NB0 ∧
  (∃ cf, Front DD Θh St4 M4 NB0 lc3 cf) ∧
  (∀ cf, Front DD Θh St4 M4 NB0 lc3 cf → cf = cTree 2 1) ∧
  (∀ fc, VWF DD S4'' ρB (cTree 2 1) Tree fc → fc = cTree 3 1) ∧
  (* the root, separately: one past the frontier's index, equal entries, different cursors *)
  (∀ fc cf, VWF DD S4'' ρB (cTree 2 1) Tree fc → Front DD Θh St4 M4 NB0 lc3 cf →
     cur_idx fc = S (cur_idx cf) ∧ cur_sub fc = cur_sub cf ∧ fc ≠ cf) ∧
  cur_idx (cTree 3 1) = 3 ∧ cur_idx (cTree 2 1) = 2 ∧
  (∀ fc cf, VWF DD S4'' ρB (cTree 2 1) Tree fc → Front DD Θh St4 M4 NB0 lc3 cf →
     proj fc [κN1] = Some (cP 1) ∧ proj cf [κN1] = Some (cP 1)).
Proof.
  assert (Hm : length (@nil Ty) - num_factored [] (lty_ty (MkLTy Tree lc3)) = 0) by reflexivity.
  assert (Hfc : ∀ fc, VWF DD S4'' ρB (cTree 2 1) Tree fc → fc = cTree 3 1).
  { intros fc Hfc. apply (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ leaf4_valid)) with (1 := Hfc).
    apply VWF_iff_tree. exists (tleaf ρB 2 1). split; [exact leaf4_valid|reflexivity]. }
  assert (Hcf : ∀ cf, Front DD Θh St4 M4 NB0 lc3 cf → cf = cTree 2 1)
    by (intros cf Hcf; exact (Front_functional _ _ _ _ _ _ DD_wf M4_unique Hcf front4)).
  pose proof (lem_entry_front_identity (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl St4 M4
    M4_wf creal_St4 nursery_St4 walk4 [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz
    HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl 2 CF4 lc3 DD_wf wlog4 M4_res_lc3 obs_AB0_ρB) as [Hex Hid].
  split_and!; [exact obs_AB0_ρB|unfold NB0; set_solver|exact Hex|exact Hcf|exact Hfc| |done|done|].
  - intros fc cf Hv Hf.
    destruct (entry_front_root (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz eq_refl St4 M4
      M4_wf creal_St4 nursery_St4 walk4 [0] [] [] [] Θh GB0 ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz
      HJ4 eq_refl ltac:(reflexivity) eq_refl eq_refl 2 CF4 lc3 fc cf DD_wf wlog4 M4_res_lc3 obs_AB0_ρB Hv Hf)
      as [Hp _].
    destruct (Hp Hm) as [H1 H2]. split_and!; [exact H1|exact H2|].
    rewrite (Hfc fc Hv), (Hcf cf Hf). discriminate.
  - intros fc cf Hv Hf.
    destruct (Hid fc cf Hv Hf [κN1] PathOf_Tree_N1 ltac:(done)) as (x & Hx1 & Hx2).
    rewrite (Hfc fc Hv) in Hx1 |- *. simpl in Hx1. injection Hx1 as <-. done.
Qed.

(** ** 3. The [MkBox] at [tcB]'s [[1;0]]: two factored fields *)

Definition CF5 : gmap Key cursor := {[κB1 := cTree 0 0; κB2 := cP 0]}.
Definition S5'' : Store := snoc St5 (MkAddr pR0 0) MkBox.
Definition GJ5 : TyCtx := MkTyCtx (bind_vars ΓBk []) (bind_locs ΣBk []) CBk.

(** The [MkBox]'s traversal, written out: [d_0 = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)],
    [g_1 = ⟨1⟩(⟨0⟩)] (the [Leaf] at [ρ[0]]), [d_1 = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨0⟩)],
    [g_2 = ⟨1⟩] (the [MkP] at [R_o.(MkBox,2)[0]]), [d_2 = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨1⟩)],
    [f_0 = tagNext(d_2)]. *)
Definition box5 : vtree :=
  VNode (VInst pR0 0 CF5 Box MkBox [Tree; P] 2 2 0 [cBox 0 0 0 0; cBox 0 1 0 0; cBox 0 1 0 1] [cTree 1 0; cP 1]
           [cBox 1 1 0 1])
    [tleaf ρB 0 0; tmkp pRB2 0].

Lemma box5_valid : Valid DD S5'' box5.
Proof.
  constructor; [solve_instok; tagat|reflexivity|].
  intros t Ht. list_mem Ht; subst; [apply leaf_valid; tagat|apply mkp_valid; tagat].
Qed.

Lemma M5_wf : MWF DD Θh M5.
Proof. split; [exact M5_keys|exact M5_unique]. Qed.

Lemma wlog5 : WLog (AllocPos DD Θh M5) St5.
Proof.
  apply (Examples.MaxStamp.wlog_root _ M5 Lo Ro Box (cBox 0 0 0 0));
    [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|exact St5_wo].
Qed.

(** swf:claims-walk at [UBm = {L_o^{R_o.(MkBox,2)}, L_o^ρ}]: the [Box]'s
    written fields. *)
Lemma walk5 : ClaimsWalk DD Θh St5 M5 UBm.
Proof.
  intros l Hl. unfold UBm in Hl. set_unfold in Hl. destruct Hl as [->| ->].
  - exists (cP 0). split_and!; [exact M5_res_lpB|in_written|].
    exists P, (cP 1). split; [tyat|]. apply VWF_iff_tree. exists (tmkp pRB2 0).
    split; [apply mkp_valid; tagat|reflexivity].
  - exists (cTree 0 0). split_and!.
    + apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply PathOf_Box_B1|reflexivity].
    + in_written.
    + exists Tree, (cTree 1 0). split; [tyat|]. apply VWF_iff_tree. exists (tleaf ρB 0 0).
      split; [apply leaf_valid; tagat|reflexivity].
Qed.

Lemma HJ5 : label_at tcB [1; 0] =
  Some (MkTLabel (RData [Tree; P] [L1x; L2x] []) (JExp (MkEJ Θh GJ5 ΩBf2 eMk tBx ΩBe))).
Proof. reflexivity. Qed.

Lemma M5_res_lo0 : MRes DD Θh M5 lo0 (cBox 0 0 0 0).
Proof. by apply M5_res. Qed.
Lemma M5_res_l1x : MRes DD Θh M5 l1x (cBox 0 1 0 0).
Proof. by apply M5_res. Qed.
Lemma M5_res_l2x : MRes DD Θh M5 l2x (cBox 0 1 0 1).
Proof. by apply M5_res. Qed.

Lemma cw5 :
  TyAt DD Θh pR0 Box ∧ 0 ∉ written_at St5 pR0 ∧ AllocPos DD Θh M5 pR0 ∧ WLog (AllocPos DD Θh M5) S5'' ∧
  Extends St5 S5'' ∧ Stamp S5'' (MkAddr pR0 0) (cells St5) ∧
  ∃ c tr, VWF DD S5'' pR0 (CMk 0 CF5) Box c ∧ Valid DD S5'' tr ∧ vconcl tr = VJ pR0 (CMk 0 CF5) Box c ∧
    ¬ Valid DD St5 tr ∧ ChainTree DD Θh M5 St5 pR0 0 CF5 Box MkBox [Tree; P] Lo [L1x; L2x] [] tr.
Proof.
  exact (lem_chain_walk (DD := DD) (FD := []) tcB Θh GB ΩBf2 ecB tBx ΩBe valid_tcB eq_refl St5 M5 M5_wf creal_St5
    nursery_St5 walk5 [1; 0] [Tree; P] [L1x; L2x] [] Θh GJ5 ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB] tBx ΩBe
    HJ5 eq_refl ltac:(reflexivity) eq_refl eq_refl 0 CF5 wlog5 M5_res_lo0).
Qed.

Example ex_box_chain_walk :
  TyAt DD Θh pR0 Box ∧ 0 ∉ written_at St5 pR0 ∧ WLog (AllocPos DD Θh M5) S5'' ∧ Extends St5 S5'' ∧
  Stamp S5'' (MkAddr pR0 0) 2 ∧
  ∃ c tr, VWF DD S5'' pR0 (cBox 0 0 0 0) Box c ∧ Valid DD S5'' tr ∧ ¬ Valid DD St5 tr ∧
    ChainTree DD Θh M5 St5 pR0 0 CF5 Box MkBox [Tree; P] Lo [L1x; L2x] [] tr ∧
    tr = box5 ∧ c = cBox 1 1 0 1 ∧
    vi_con (vt_inst tr) = MkBox ∧ vi_m (vt_inst tr) = 2 ∧ vi_p (vt_inst tr) = 0 ∧
    (* [d_0 = M(L_o^{R_o})], [d_1 = M(L1x^{R_o})], [d_2 = M(L2x^{R_o})] *)
    MRes DD Θh M5 lo0 (cBox 0 0 0 0) ∧ MRes DD Θh M5 l1x (cBox 0 1 0 0) ∧ MRes DD Θh M5 l2x (cBox 0 1 0 1) ∧
    vi_d (vt_inst tr) = [cBox 0 0 0 0; cBox 0 1 0 0; cBox 0 1 0 1] ∧ vi_g (vt_inst tr) = [cTree 1 0; cP 1] ∧
    (* nontrivial replacement: the [Tree] field's end is not its start *)
    cBox 0 1 0 0 = replace (cBox 0 0 0 0) κB1 (cTree 1 0) ∧ cBox 0 1 0 0 ≠ cBox 0 0 0 0 ∧
    cBox 0 1 0 1 = replace (cBox 0 1 0 0) κB2 (cP 1) ∧
    vi_f (vt_inst tr) = [tag_next (cBox 0 1 0 1)] ∧ vi_out (vt_inst tr) = cBox 1 1 0 1 ∧
    (* the [Tree] field's type has the further nonempty path [(Node,1)] *)
    PathOf DD Tree [κN1] ∧ PathOf DD Box [κB1; κN1] ∧
    vt_kids tr = [tleaf ρB 0 0; tmkp pRB2 0] ∧
    (∀ k, k ∈ vt_kids tr → Valid DD St5 k ∧ Valid DD S5'' k).
Proof.
  destruct cw5 as (HT & Hun & _ & Hwl & Hext & Hst & c & tr & Hvwf & Hv & Hc & Hnv & Htr).
  destruct (lem_vwf_fun_functional S5'' pR0 (CMk 0 CF5) Box c (cBox 1 1 0 1) tr box5 DD_wf (proj2 Hwl)
    Hv Hc box5_valid eq_refl) as [-> ->].
  split_and!; [exact HT|exact Hun|exact Hwl|exact Hext|exact Hst|].
  exists (cBox 1 1 0 1), box5. split_and!; try done.
  - exact M5_res_lo0.
  - exact M5_res_l1x.
  - exact M5_res_l2x.
  - apply PathOf_Tree_N1.
  - apply paths_Box. tauto.
  - exact (chain_tree_kids Θh M5 St5 S5'' pR0 0 CF5 Box MkBox [Tree; P] Lo [L1x; L2x] [] _ Htr Hext (proj2 Hwl)).
Qed.

(** lem:entry-front-identity at the [MkBox]: the [p = 0] case, with
    projections that are neither zero nor unchanged. *)
Lemma front5 : Front DD Θh St5 M5 NBf2 l2x (cBox 0 1 0 1).
Proof. apply Front_pending; [unfold NBf2, NBf1, NBm; set_solver|exact M5_res_l2x]. Qed.

Example ex_box_entry_front :
  ObsAt DD Θh ABp2 pR0 (OLoc l2x) ∧ l2x ∈ NBf2 ∧
  (∃ cf, Front DD Θh St5 M5 NBf2 l2x cf) ∧
  (∀ cf, Front DD Θh St5 M5 NBf2 l2x cf → cf = cBox 0 1 0 1) ∧
  (∀ fc, VWF DD S5'' pR0 (cBox 0 0 0 0) Box fc → fc = cBox 1 1 0 1) ∧
  (* the root: [1 = S 0], equal entries *)
  (∀ fc cf, VWF DD S5'' pR0 (cBox 0 0 0 0) Box fc → Front DD Θh St5 M5 NBf2 l2x cf →
     cur_idx fc = S (cur_idx cf) ∧ cur_sub fc = cur_sub cf) ∧
  (* the nonroot identity, at each nonempty path of [Box] *)
  (∀ fc cf, VWF DD S5'' pR0 (cBox 0 0 0 0) Box fc → Front DD Θh St5 M5 NBf2 l2x cf →
     proj fc [κB1] = Some (cTree 1 0) ∧ proj cf [κB1] = Some (cTree 1 0) ∧
     proj fc [κB1; κN1] = Some (cP 0) ∧ proj cf [κB1; κN1] = Some (cP 0) ∧
     proj fc [κB2] = Some (cP 1) ∧ proj cf [κB2] = Some (cP 1)) ∧
  (* the projected cursor at [(MkBox,1)] is not a zero cursor, and not the destination's own *)
  ¬ IsZeroCursor DD Tree (cTree 1 0) ∧ proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0) ∧ cTree 1 0 ≠ cTree 0 0.
Proof.
  assert (HE : ObsAt DD Θh ABp2 pR0 (OLoc l2x)) by obs.
  assert (Hm : length [Tree; P] - num_factored [Tree; P] (lty_ty tBx) = 0) by reflexivity.
  assert (Hfc : ∀ fc, VWF DD S5'' pR0 (cBox 0 0 0 0) Box fc → fc = cBox 1 1 0 1).
  { intros fc Hfc. apply (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ box5_valid)) with (1 := Hfc).
    apply VWF_iff_tree. exists box5. split; [exact box5_valid|reflexivity]. }
  assert (Hcf : ∀ cf, Front DD Θh St5 M5 NBf2 l2x cf → cf = cBox 0 1 0 1)
    by (intros cf Hcf; exact (Front_functional _ _ _ _ _ _ DD_wf M5_unique Hcf front5)).
  pose proof (lem_entry_front_identity (DD := DD) (FD := []) tcB Θh GB ΩBf2 ecB tBx ΩBe valid_tcB eq_refl St5 M5
    M5_wf creal_St5 nursery_St5 walk5 [1; 0] [Tree; P] [L1x; L2x] [] Θh GJ5 ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB] tBx
    ΩBe HJ5 eq_refl ltac:(reflexivity) eq_refl eq_refl 0 CF5 l2x DD_wf wlog5 M5_res_lo0 HE) as [Hex Hid].
  split_and!; [exact HE|unfold NBf2, NBf1, NBm; set_solver|exact Hex|exact Hcf|exact Hfc| | | |reflexivity|].
  - intros fc cf Hv Hf.
    destruct (entry_front_root (DD := DD) (FD := []) tcB Θh GB ΩBf2 ecB tBx ΩBe valid_tcB eq_refl St5 M5
      M5_wf creal_St5 nursery_St5 walk5 [1; 0] [Tree; P] [L1x; L2x] [] Θh GJ5 ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB]
      tBx ΩBe HJ5 eq_refl ltac:(reflexivity) eq_refl eq_refl 0 CF5 l2x fc cf DD_wf wlog5 M5_res_lo0 HE Hv Hf)
      as [Hp _].
    exact (Hp Hm).
  - intros fc cf Hv Hf.
    destruct (Hid fc cf Hv Hf [κB1] ltac:(apply paths_Box; tauto) ltac:(done)) as (x1 & Hx1 & Hy1).
    destruct (Hid fc cf Hv Hf [κB1; κN1] ltac:(apply paths_Box; tauto) ltac:(done)) as (x2 & Hx2 & Hy2).
    destruct (Hid fc cf Hv Hf [κB2] ltac:(apply paths_Box; tauto) ltac:(done)) as (x3 & Hx3 & Hy3).
    rewrite (Hfc fc Hv) in Hx1, Hx2, Hx3 |- *. simpl in Hx1, Hx2, Hx3.
    injection Hx1 as <-. injection Hx2 as <-. injection Hx3 as <-. done.
  - intros Hz. pose proof (IsZeroCursor_root_at _ _ [] Hz) as H. discriminate (H ltac:(by apply paths_Tree; left)).
  - discriminate.
Qed.
