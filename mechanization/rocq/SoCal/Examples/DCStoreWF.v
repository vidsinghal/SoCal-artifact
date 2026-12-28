(** * lem:preservation-dc, node-order, member-front, cursor-cut and full StoreWF: examples

    [Results.DCNodeOrder], [Results.DCMemberFront], [Results.DCCursorCut]
    and [Results.DCStoreWF] applied at the three T-DataConstructor witnesses
    of [Examples.CoverDatacon] (each the root, or a node with the root's
    input, of an actual valid derivation, with a store and map carrying all
    fourteen [StoreWF] clauses, the write log, [MWF], [⊢data]) and at the
    rooted contracts of [SoCal.Results.DCRoot] ([Examples.DCRoot]). No store
    witness is rebuilt.

    Labels. "complete theorem application": [dc_storewf] (every premise
    discharged: the input [StoreWF], the derivation, the resolution [⟨i⟩CF],
    the traversal [f], and (R1)–(R3) each from its source theorem) or
    [dc_post_storewf] (a [PresHyps] and the actual [BasicStep]); the
    conclusion read off. "complete core application": [dc_nodeorder_core],
    [dc_cursorcut_core], [member_nodeorder_extend], [dc_entry_front],
    [dcs_ready], [dcs_readyU] applied with every premise discharged from
    the same sources. "component": none. Reading lemmas take a clause as
    hypothesis ([exsw_no_stamps], [exsw_mf_bound], [exsw_cc_stamps] and
    the [exsw_*_read] lemmas), so cores, the store theorem and the rooted
    theorem feed the same reading. The witnesses the clauses are read at
    (a boundary, a frontier, a tree, a written index) are exhibited, and
    the existential stamps and bounds are pinned by [Stamp_unique] at the
    write-once [S⁺] and by computed [root_at] values; every inequality read
    comes from a clause, not from arithmetic on the concrete values.

    Sources of (R1)–(R3).
    - [Leaf] ([tBleaf], [ρB = R_o.(MkBox,1)], [i = 2]): all three from
      [dc_root_facts] at [exdr_hyps] and the actual step
      ([exdr_facts]); [f = ⟨3⟩(⟨1⟩)].
    - [Node] ([t8], [R.ε], [i = 0], [f = ⟨5⟩(⟨2⟩)]): (R1) from
      [constructor_restores_core], (R2) from [cfc_post], both at
      [t8]'s root; (R3) is vacuous (the destination is a region root: no
      proper prefix exists) and is proved by that observation.
    - [MkBox] ([tK], [R_o.ε], [i = 0], [f = ⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]): the same
      as the [Node].

    1. Node-order.
       - [exsw_node_nodeorder] (complete core application of
         [dc_nodeorder_core] at [t8], and through [exsw_node_storewf]):
         the destination's tree [node8] at its root: [R[0]] is the appended
         cell, stamped [|S| = 6]; every other cell it reads is stamped
         below [6] (read: [R.(Node,1)[0]] stamped [0], [R[1]] stamped [4],
         [R[4]] stamped [5]). At the nested [Node] inside the self-recursive
         child [L2^R] (the actual subtree [tnode pR 1 1], reads
         [{R[1], R.(Node,1)[1], R[2], R[3]}]): root [R[1]] stamped [4], the
         others [1], [2], [3], all below [4] — stamp order, not index order
         ([R[2]] has the larger index and the smaller stamp).
       - [exsw_leaf_retained_nodeorder] (complete core application of
         [member_nodeorder_extend] at the [Leaf]'s retained [Lc2^ρB] and
         [L_o^{ρB.(Node,1)}], over [S⁺ = S4'']): their trees ([tleaf ρB 1 1],
         [tmkp pN 0]) are valid over [S], read only cells of [S] ([ρB[1]],
         [ρB.(Node,1)[0]]); the stamp conjunct has no instance (see gaps).
       - [exsw_leaf_nodeorder_vacuous] (complete core application of
         [dc_nodeorder_core] at [tBleaf]): the clause at [U_o]; every
         member's tree is one cell, so it holds vacuously there.
    2. Member-front ([exsw_leaf_mf_read], fed by [dc_storewf] at the [Leaf]
       in [exsw_leaf_memberfront] and by [dc_post_storewf] in item 5).
       - At the destination's position [ρB], entry [Lc3^ρB]: the destination
         (boundary [f], frontier [f], a traversal reading: [Lc3^ρB ∉ N_o],
         [⟨2⟩(⟨1⟩) ⊢ Tree ⇒ ⟨3⟩(⟨1⟩)] over [S⁺]); the retained consumable
         [Lc2^ρB] (boundary [EndOf = ⟨2⟩(⟨1⟩)]); the pending survivors
         [Lc1^ρB] ([⟨0⟩(⟨1⟩)]) and [L_o^ρB] ([⟨0⟩(⟨0⟩)]). Bounds at [ε] and
         [(Node,1)]: [3 ≤ 3], [1 ≤ 1], [2 ≤ 3], [0 ≤ 3], [1 ≤ 1], [0 ≤ 1].
       - At the strict descendant [ρB.(Node,1)], entry [Lc3^{ρB.(Node,1)}]:
         the retained [L_o^{ρB.(Node,1)}] (boundary [EndOf = ⟨1⟩]); the
         frontier is the unwritten (no-traversal) reading: [M(E) = ⟨1⟩],
         [S⁺] write-once, no traversal ([ρB.(Node,1)[1]] unwritten). [1 ≤ 1].
       - Outside the family: [R_o.ε], entry [L_o^{R_o} ∈ N_o] (the pending
         reading, frontier [M(E) = ⟨0⟩(…)]), member [L_o^{R_o}], [0 ≤ 0] at
         [(MkBox,1).(Node,1)]; [R_o.(MkBox,2)], entry and member [L_o^{R_o.(MkBox,2)}]
         (a traversal reading over an old cell), [1 ≤ 1].
       - [exsw_leaf_entry_front] (complete core application of
         [dc_entry_front]): the input entry at [ρB] is [Lc3^ρB ∈ N] itself,
         input frontier [M(E) = ⟨2⟩(⟨1⟩)] ([p = 0]: [f = tagNext(M(E))]),
         bounded by [f]: [2 ≤ 3], [1 ≤ 1]; the input clause from
         [storewf4] bounds the retained [Lc2^ρB]'s input boundary by it
         ([2 ≤ 2]): the route of the retained case.
       - [exsw_node_memberfront]: at the [Node] ([exsw_node_storewf]), the
         destination at [R.ε] ([5 ≤ 5], [2 ≤ 2]); the only member there.
    3. Cursor-cut.
       - [exsw_leaf_cc_read] (fed by [dc_cursorcut_core] in
         [exsw_leaf_cursorcut], by [dc_storewf] and by [dc_post_storewf]):
         the appended cell on the upper side: member [Lc2^ρB], boundary
         [⟨2⟩(⟨1⟩)], [π₁ = π₂ = ε], lower [ρB[1]] ([1 < 2]), upper [ρB[2]]
         ([2 ≥ 2]); stamps [1 < 3 = |S|].
       - [exsw_leaf_cut_exclusions] (complete core applications of
         [dcs_ready], [dcs_readyU]; (R2), (R3) from [dc_root_facts]): the
         facts that keep the appended [ρB[2]] off a lower side.
         Pending readiness at [ρB]: [M(Lc1^ρB)(ε) = 0 ≤ 2], [M(L_o^ρB)(ε) = 0 ≤ 2];
         retained-consumable readiness: [EndOf_S(Lc2^ρB)(ε) = 2 ≤ 2] (tight);
         the ancestor bound at the proper prefix [R_o.ε], [π₁ = (MkBox,1)]:
         [L_o^{R_o}]'s boundary projects to [⟨0⟩(⟨0⟩)], [0 ≤ 2]; each puts
         every lower index [i₁ < k₁] away from [2]. The destination's own
         boundary: (R2) [f(ε) = 3 > 2], every written index of [S⁺] at
         [ρB] below [3] and at [ρB.(Node,1)] below [1]: no upper-side cell.
    4. Full StoreWF: [exsw_leaf_storewf], [exsw_node_storewf],
       [exsw_box_storewf] (complete theorem applications of [dc_storewf]).
       The [Node] and [Leaf] eleven-clause readings of
       [SoCal.Results.DCStoreWF1] ([exds_node_read], [exds_leaf_read]) are
       fed from them.
    5. Rooted: [exsw_rooted_Q] ([dc_post_storewf] at [exdr_hyps],
       [Q = {R_x}], [E = let z = □ in eBw], and [exdr_step]): [i = 2],
       [S' = St4 · (ρB[2], Leaf)], [f = ⟨3⟩(⟨1⟩)], StoreWF and AllocWF at
       [D_step]'s own post-state, [A_o(R_x)] undefined, the sorts of [A],
       [A_o] and [M]; the member-front and cursor-cut readings.
       [exsw_rooted_empty]: [Q = ∅] through [exdr_hyps0] and through
       [cfg_dc_hyps] at [exdr_cfg].
    6. An override that changes an observation, at a complete application
       ([exsw_override]): at the [Node], the input [Ac L3] observes [L3^R] at
       [R.ε] (entry [⟨4⟩(⟨2⟩)], traversal over [St8] to [⟨5⟩(⟨2⟩)]), the
       output [Ac Lb] observes [L^R] (entry [⟨0⟩(⟨0⟩)], traversal over [S⁺]
       to [⟨5⟩(⟨2⟩)]), read from [exsw_node_storewf]'s swf:allocation; at
       the [MkBox], [ABp2] observes [L2x^{R_o}] ([⟨0⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]),
       [ABc] observes [L_o^{R_o}] ([⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)] to
       [⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)] over [S⁺]), from [exsw_box_storewf].

    Gaps and vacuity.
    - Retained-consumable node-order: every retained member of the three
      states has a one-cell tree ([Leaf]: [L_o^{ρB.(Node,1)}], [Lc2^ρB],
      [L_o^{R_o.(MkBox,2)}]; [Node], [MkBox]: [U_o = {l}], none retained),
      so the clause's stamp conjunct at a retained member has no instance
      (a node reads only its root cell); [member_nodeorder_extend]'s first
      two conjuncts are the non-vacuous part. Node-order at nested nodes
      is exercised at the destination's tree only.
    - (R3) at [t8], [tK]: vacuous (region-root destination), proved by that
      observation, not by lem:ancestor-clear. (R2) there comes from the
      core [cfc_post]; (R1) from the core [constructor_restores_core]. The
      rooted theorem is applied at the [Leaf] only (the only [PresHyps]
      built).
    - Cursor-cut. At the [Node] and [MkBox] [N_o = ∅], [U_o = {l}]: only
      the destination branch exists, and (R2) leaves it no instance. At the
      [Leaf] the only instance is the new-upper one read here: no member
      has an old upper cell above its boundary (the both-old branch is not
      exercised), and the lower-new branch is refuted by the theorem
      (no instance exists by construction; its excluding facts are shown).
    - Member-front: the [front_le_extend] branch where an entry outside the
      family gains a traversal only over [S⁺] does not occur ([ρB[2]] is
      in the family); outside entries are pending or traversed over [S].
      At the [Node] and [MkBox] the destination is the only member at an
      entry's position.
    - Not exercised: [p = 1]; [m = 0], [p > 0]; a [J] under T-LetRegion;
      [FD ≠ []]; a strict-descendant member that is pending (impossible by
      (R1) item 3). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Dynamic Results.Dynamic
  Results.Adequacy Results.MapFresh Results.Descent Package Results.Restriction Results.InertRestore
  Results.InertWeaken Results.Rooted Results.Inversion Results.PreservationLV
  Results.ChainWalk Results.DCStep Results.WriteOnceDatacon Results.CoverDatacon Results.ReadyNursery
  Results.CtorOutEntry Results.ConstructorRestores Results.ConstructorFrontierClear Results.DCRoot
  Results.DCWhere Results.DCAlloc Results.DCStoreWF1 Results.DCNodeOrder Results.DCMemberFront Results.DCCursorCut
  Results.DCStoreWF
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.CoverDatacon Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot Examples.DCStoreWF1.

(** ** Reading the three clauses at given witnesses *)

(** swf:node-order at a given tree, node, read cell and stamps (the stamps
    are unique at a write-once store). *)
Lemma exsw_no_stamps S M U lu c τ c' t t' a n0 n :
  WriteOnce S → NodeOrder DD Θh S M U → lu ∈ U → MRes DD Θh M lu c → TyAt DD Θh (loc_pos lu) τ → Valid DD S t →
  vconcl t = VJ (loc_pos lu) c τ c' → t' ∈ subtrees t → a ∈ reads t' →
  a ≠ MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')) →
  Stamp S (MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t'))) n0 → Stamp S a n → n < n0.
Proof.
  intros Hwo Hno Hlu Hc HT Hv Hk Ht Ha Hne H0 H1.
  destruct (Hno lu c τ c' t t' Hlu Hc HT Hv Hk Ht a Ha Hne) as (m0 & m & Hm0 & Hm & Hlt).
  rewrite (Stamp_unique _ _ _ _ Hwo H0 Hm0), (Stamp_unique _ _ _ _ Hwo H1 Hm). exact Hlt.
Qed.

(** swf:member-front at a given boundary and frontier witness and path:
    the bound, its two values pinned. *)
Lemma exsw_mf_bound S A M N U R π E lx cb cf τ π' kb kf :
  MemberFront DD Θh S A M N U → Observe DD Θh A R π (OLoc E) → lx ∈ N ∪ U → loc_pos lx = MkPos R π →
  MemBoundary DD Θh S M N U lx cb → Front DD Θh S M N E cf → TyAt DD Θh (MkPos R π) τ → PathOf DD τ π' →
  root_at cb π' = Some kb → root_at cf π' = Some kf → kb ≤ kf.
Proof.
  intros Hmf Ho Hlx Hpos Hb Hf HT Hp Hkb Hkf.
  assert (Hdef : MDef DD Θh M lx) by (destruct Hb as [(_ & Hc)|(_ & c & τ0 & Hc & _)]; by eexists).
  destruct (Hmf R π E lx Ho Hlx Hpos Hdef) as [_ Hall].
  destruct (Hall cb cf τ π' Hb Hf HT Hp) as (kb' & kf' & H1 & H2 & Hle).
  rewrite Hkb in H1. rewrite Hkf in H2. injection H1 as <-. injection H2 as <-. exact Hle.
Qed.

(** swf:cursor-cut at a given member, boundary, paths, cells and stamps. *)
Lemma exsw_cc_stamps S M N U lx c τ π1 π3 k1 k2 i1 i2 n1 n2 :
  WriteOnce S → CursorCut DD Θh S M N U → lx ∈ N ∪ U → MemBoundary DD Θh S M N U lx c →
  TyAt DD Θh (loc_pos lx) τ → PathOf DD τ π1 → PathOf DD τ (π1 ++ π3) →
  root_at c π1 = Some k1 → root_at c (π1 ++ π3) = Some k2 →
  i1 ∈ written_at S (Below (loc_pos lx) π1) → i1 < k1 →
  i2 ∈ written_at S (Below (loc_pos lx) (π1 ++ π3)) → k2 ≤ i2 →
  Stamp S (MkAddr (Below (loc_pos lx) π1) i1) n1 → Stamp S (MkAddr (Below (loc_pos lx) (π1 ++ π3)) i2) n2 →
  n1 < n2.
Proof.
  intros Hwo Hcc Hlx Hb HT Hp1 Hp13 Hk1 Hk2 Hi1 Hlt Hi2 Hge H1 H2.
  destruct (Hcc lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp13 Hk1 Hk2 Hi1 Hlt Hi2 Hge) as (m1 & m2 & Hm1 & Hm2 & Hl).
  rewrite (Stamp_unique _ _ _ _ Hwo H1 Hm1), (Stamp_unique _ _ _ _ Hwo H2 Hm2). exact Hl.
Qed.

(** A traversal end of a member not pending is a frontier (the traversal
    reading). *)
Lemma exsw_front_end S M N l c : EndOf DD Θh S M l c → l ∉ N → Front DD Θh S M N l c.
Proof. intros (c0 & τ & Hc & HT & Hv) HN. exists c0. split; [done|]. left. split; [done|]. by exists τ. Qed.

(** ** (R1)–(R3) at the three instances *)

(** The [Leaf]: [dc_root_facts] at [exdr_hyps] and the actual step. *)
Lemma exsw_R4 :
  DCRestores DD Θh St4 M4 lc3 Leaf Tree 2 CF4 (cTree 3 1) AB0 NBz UBz ∧
  DCPostBound DD St4 lc3 Leaf Tree 2 (cTree 3 1) ∧ DCAncestorBound DD Θh St4 M4 lc3 NB0 UB0 2.
Proof.
  destruct (exdr_facts _ _ _ _ _ _ _ _ _ _ _ exdr_hyps exdr_step)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HR1 & HR2 & HR3).
  split_and!; assumption.
Qed.

(** The [Node]: (R1) [constructor_restores_core], (R2) [cfc_post], both at
    [t8]'s root; [f] pinned to [⟨5⟩(⟨2⟩)]. *)
Lemma exsw_R1_8 : DCRestores DD Θh St8 M8 (lr Lb) Node Tree 0 CF8 (cTree 5 2) (Ac Lb) ∅ {[lr Lb]}.
Proof.
  excr_on8 (@constructor_restores_core DD []) H.
  destruct (H 0 CF8 M8_res_Lb) as (f & Hf & _ & Hall).
  pose proof (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf exds_wo8 Hf node8_vwf) as ->.
  exact Hall.
Qed.

Lemma exsw_R2_8 : DCPostBound DD St8 (lr Lb) Node Tree 0 (cTree 5 2).
Proof.
  exfc_on8 (@cfc_post DD []) H.
  destruct (H 0 CF8 Tree (cTree 5 2) M8_res_Lb ltac:(tyat) node8_vwf) as (_ & _ & _ & _ & _ & _ & Hroot & Hb).
  split; [exact Hroot|exact Hb].
Qed.

(** (R3) at a region-root destination: no proper prefix exists. *)
Lemma exsw_R3_root St M (l : Loc) N U (i : nat) :
  pos_path (loc_pos l) = [] → DCAncestorBound DD Θh St M l N U i.
Proof.
  intros Hp ρq α Lx Hq Hne. exfalso. apply Hne. destruct ρq as [R q].
  apply (f_equal pos_path) in Hq. rewrite Hp in Hq. unfold pos_extend in Hq. simpl in Hq.
  by apply app_eq_nil in Hq as [_ ->].
Qed.

Lemma exsw_R3_8 : DCAncestorBound DD Θh St8 M8 (lr Lb) N4 U6 0.
Proof. by apply exsw_R3_root. Qed.

(** The [MkBox]: the same sources at [tK]'s root. *)
Lemma exsw_R1_5 : DCRestores DD Θh St5 M5 lo0 MkBox Box 0 CF5 (cBox 1 1 0 1) ABc ∅ {[lo0]}.
Proof.
  excr_on5 (@constructor_restores_core DD []) H.
  destruct (H 0 CF5 M5_res_lo0) as (f & Hf & _ & Hall).
  pose proof (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf exds_wo5 Hf box5_vwf) as ->.
  exact Hall.
Qed.

Lemma exsw_R2_5 : DCPostBound DD St5 lo0 MkBox Box 0 (cBox 1 1 0 1).
Proof.
  exfc_on5 (@cfc_post DD []) H.
  destruct (H 0 CF5 Box (cBox 1 1 0 1) M5_res_lo0 ltac:(tyat) box5_vwf) as (_ & _ & _ & _ & _ & _ & Hroot & Hb).
  split; [exact Hroot|exact Hb].
Qed.

Lemma exsw_R3_5 : DCAncestorBound DD Θh St5 M5 lo0 NBf2 UBm 0.
Proof. by apply exsw_R3_root. Qed.

(** ** 4. Full StoreWF: the store theorem at the three instances *)

Theorem exsw_leaf_storewf : StoreWF DD Θh (ΣB0 ∪ {[lc3]}) CBr AB0 NBz UBz M4 S4''.
Proof.
  destruct exsw_R4 as (HR1 & HR2 & HR3).
  exact (dc_storewf [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 [] (MkLTy Tree lc3) AB0 NBz UBz [] valid_tBleaf
    St4 M4 M4_wf DD_wf wlog4 storewf4 AOfSort_AB0 2 CF4 M4_res_lc3 (cTree 3 1) leaf4_vwf HR1 HR2 HR3).
Qed.

Theorem exsw_node_storewf : StoreWF DD Θh (U6 ∪ {[lr Lb]}) Ch3 (Ac Lb) ∅ {[lr Lb]} M8 S8''.
Proof.
  exact (dc_storewf [P; Tree; Tree] [L1] [L2; L3] Θh ∅ U6 Ch3 (Ac L3) N4 U6 Node (lr Lb)
    [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT (Ac Lb) ∅ {[lr Lb]} _ valid_t8 St8 M8 M8_wf DD_wf wlog8 storewf8
    (AOfSort_const Θh Rb Tree L3 eq_refl) 0 CF8 M8_res_Lb (cTree 5 2) node8_vwf exsw_R1_8 exsw_R2_8 exsw_R3_8).
Qed.

Theorem exsw_box_storewf : StoreWF DD Θh (ΣK ∪ {[lo0]}) CBk ABc ∅ {[lo0]} M5 S5''.
Proof.
  exact (dc_storewf [Tree; P] [L1x; L2x] [] Θh ∅ ΣK CBk ABp2 NBf2 UBm MkBox lo0 [VLoc lout; VLoc lpB] tBx ABc ∅
    {[lo0]} _ valid_tK St5 M5 M5_wf DD_wf wlog5 storewf5 AOfSort_ABp2 0 CF5 M5_res_lo0 (cBox 1 1 0 1) box5_vwf
    exsw_R1_5 exsw_R2_5 exsw_R3_5).
Qed.

(** The eleven-clause readings of [SoCal.Results.DCStoreWF1], fed by the full store theorem. *)
Example exsw_eleven_from_storewf : exds_LeafR ∧ exds_LeafAllocR ∧ exds_NodeR ∧ exds_NodeAllocR.
Proof.
  pose proof (proj1 (StoreWF_iff_eleven _ _ _ _ _ _ _ _ _) exsw_leaf_storewf) as (H4 & _).
  pose proof (proj1 (StoreWF_iff_eleven _ _ _ _ _ _ _ _ _) exsw_node_storewf) as (H8 & _).
  split_and!; [exact (exds_leaf_read H4)|exact (exds_leaf_alloc_read (proj1 (proj2 (proj2 H4))))
    |exact (exds_node_read H8)|exact (exds_node_alloc_read (proj1 (proj2 (proj2 H8))))].
Qed.

(** ** 1. Node-order at the [Node]: the new root and a nested node *)

Lemma exsw_no8 : NodeOrder DD Θh S8'' M8 {[lr Lb]}.
Proof.
  pose proof storewf8 as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & _ & Hno & _).
  exact (dc_nodeorder_core [P; Tree; Tree] [L1] [L2; L3] Θh ∅ U6 Ch3 (Ac L3) N4 U6 Node (lr Lb)
    [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT (Ac Lb) ∅ {[lr Lb]} _ valid_t8 St8 M8 M8_wf DD_wf wlog8 Hcr Hnur Hwalk
    0 CF8 M8_res_Lb Hno).
Qed.

Lemma exsw_stamps8 :
  length St8 = 6 ∧ Stamp S8'' (MkAddr pR 0) 6 ∧ Stamp S8'' (MkAddr pRN 0) 0 ∧ Stamp S8'' (MkAddr pRN 1) 1 ∧
  Stamp S8'' (MkAddr pR 2) 2 ∧ Stamp S8'' (MkAddr pR 3) 3 ∧ Stamp S8'' (MkAddr pR 1) 4 ∧
  Stamp S8'' (MkAddr pR 4) 5.
Proof. split_and!; [reflexivity|..]; eexists; reflexivity. Qed.

Lemma exsw_nested_sub : tnode pR 1 1 ∈ subtrees node8.
Proof. apply (elem_of_list_lookup_2 _ 2). reflexivity. Qed.

Lemma exsw_nested_reads : reads (tnode pR 1 1) = {[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]}.
Proof. cbn. set_solver. Qed.

(** At the root node [R[0]] (the appended cell, stamped [|S| = 6]) and at
    the nested [Node] at [R[1]] inside the self-recursive child [L2^R]. *)
Definition exsw_NodeNOR : Prop :=
  (* the root node: every other cell it reads is stamped below |S| = 6 *)
  length St8 = 6 ∧ Stamp S8'' (MkAddr pR 0) (length St8) ∧
  (∀ a n, a ∈ reads node8 → a ≠ MkAddr pR 0 → Stamp S8'' a n → n < length St8) ∧
  (* three of them: R.(Node,1)[0] (stamp 0), R[1] (index 1, stamp 4), R[4] (stamp 5) *)
  (MkAddr pRN 0 ∈ reads node8 ∧ Stamp S8'' (MkAddr pRN 0) 0 ∧ 0 < 6) ∧
  (MkAddr pR 1 ∈ reads node8 ∧ Stamp S8'' (MkAddr pR 1) 4 ∧ 4 < 6) ∧
  (MkAddr pR 4 ∈ reads node8 ∧ Stamp S8'' (MkAddr pR 4) 5 ∧ 5 < 6) ∧
  (* the nested node: its root R[1] is stamped 4, its other reads 1, 2, 3 *)
  tnode pR 1 1 ∈ subtrees node8 ∧
  reads (tnode pR 1 1) = {[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]} ∧
  Stamp S8'' (MkAddr pR 1) 4 ∧
  (∀ a n, a ∈ reads (tnode pR 1 1) → a ≠ MkAddr pR 1 → Stamp S8'' a n → n < 4) ∧
  (Stamp S8'' (MkAddr pRN 1) 1 ∧ 1 < 4) ∧ (Stamp S8'' (MkAddr pR 2) 2 ∧ 2 < 4) ∧ (Stamp S8'' (MkAddr pR 3) 3 ∧ 3 < 4).

Lemma exsw_node_no_read : NodeOrder DD Θh S8'' M8 {[lr Lb]} → exsw_NodeNOR.
Proof.
  intros Hno.
  destruct exsw_stamps8 as (Hl & H0 & HN0 & HN1 & H2 & H3 & H1 & H4).
  assert (Hroot : ∀ a n, a ∈ reads node8 → a ≠ MkAddr pR 0 → Stamp S8'' a n → n < 6).
  { intros a n Ha Hne Hn.
    exact (exsw_no_stamps S8'' M8 {[lr Lb]} (lr Lb) (cTree 0 0) Tree (cTree 5 2) node8 node8 a 6 n exds_wo8 Hno
      ltac:(set_solver) M8_res_Lb ltac:(tyat) node8_valid eq_refl ltac:(apply elem_of_list_here) Ha Hne H0 Hn). }
  assert (Hnest : ∀ a n, a ∈ reads (tnode pR 1 1) → a ≠ MkAddr pR 1 → Stamp S8'' a n → n < 4).
  { intros a n Ha Hne Hn.
    exact (exsw_no_stamps S8'' M8 {[lr Lb]} (lr Lb) (cTree 0 0) Tree (cTree 5 2) node8 (tnode pR 1 1) a 4 n exds_wo8
      Hno ltac:(set_solver) M8_res_Lb ltac:(tyat) node8_valid eq_refl exsw_nested_sub Ha Hne H1 Hn). }
  assert (HrN0 : MkAddr pRN 0 ∈ reads node8) by (cbn; set_solver).
  assert (Hr1 : MkAddr pR 1 ∈ reads node8) by (cbn; set_solver).
  assert (Hr4 : MkAddr pR 4 ∈ reads node8) by (cbn; set_solver).
  split_and!; [exact Hl|rewrite Hl; exact H0|rewrite Hl; exact Hroot|exact HrN0|exact HN0
    |exact (Hroot _ _ HrN0 ltac:(by intros [=]) HN0)|exact Hr1|exact H1|exact (Hroot _ _ Hr1 ltac:(by intros [=]) H1)
    |exact Hr4|exact H4|exact (Hroot _ _ Hr4 ltac:(by intros [=]) H4)|exact exsw_nested_sub|exact exsw_nested_reads
    |exact H1|exact Hnest|exact HN1
    |exact (Hnest (MkAddr pRN 1) 1 ltac:(rewrite exsw_nested_reads; set_solver) ltac:(by intros [=]) HN1)|exact H2
    |exact (Hnest (MkAddr pR 2) 2 ltac:(rewrite exsw_nested_reads; set_solver) ltac:(by intros [=]) H2)|exact H3
    |exact (Hnest (MkAddr pR 3) 3 ltac:(rewrite exsw_nested_reads; set_solver) ltac:(by intros [=]) H3)].
Qed.

(** [dc_nodeorder_core] (complete core application) and [dc_storewf]
    (complete theorem application) at [t8], the same reading. *)
Example exsw_node_nodeorder : exsw_NodeNOR ∧ exsw_NodeNOR.
Proof.
  split; [exact (exsw_node_no_read exsw_no8)|].
  pose proof exsw_node_storewf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hno & _). exact (exsw_node_no_read Hno).
Qed.

(** Retained consumables at the [Leaf] ([member_nodeorder_extend], complete
    core application over [S⁺ = S4'']): [Lc2^ρB]'s tree [tleaf ρB 1 1] and
    [L_o^{ρB.(Node,1)}]'s [tmkp pN 0] are valid over [S] and read only cells
    of [S]; each reads only its own root cell, so the stamp conjunct has
    no instance. *)
Example exsw_leaf_retained_nodeorder :
  (Valid DD St4 (tleaf ρB 1 1) ∧ (∀ a, a ∈ reads (tleaf ρB 1 1) → a ∈ Store.addrs St4) ∧
   reads (tleaf ρB 1 1) = {[MkAddr ρB 1]} ∧ MkAddr ρB 1 ∈ Store.addrs St4) ∧
  (Valid DD St4 (tmkp pN 0) ∧ (∀ a, a ∈ reads (tmkp pN 0) → a ∈ Store.addrs St4) ∧
   reads (tmkp pN 0) = {[MkAddr pN 0]} ∧ MkAddr pN 0 ∈ Store.addrs St4) ∧
  subtrees (tleaf ρB 1 1) = [tleaf ρB 1 1] ∧ subtrees (tmkp pN 0) = [tmkp pN 0].
Proof.
  pose proof storewf4 as (_ & _ & _ & _ & Hwalk & _ & _ & _ & _ & Hno & _).
  assert (Hv2 : Valid DD S4'' (tleaf ρB 1 1)) by (apply leaf_valid; tagat).
  assert (HvN : Valid DD S4'' (tmkp pN 0)) by (apply mkp_valid; tagat).
  destruct (member_nodeorder_extend St4 S4'' M4 UB0 lc2 (cTree 1 1) Tree (cTree 2 1) (tleaf ρB 1 1) DD_wf M4_unique
    exds_ext4 exds_wo4 Hwalk Hno ltac:(unfold UB0; set_solver) M4_res_lc2 ltac:(tyat) Hv2 eq_refl) as (H1 & H2 & _).
  destruct (member_nodeorder_extend St4 S4'' M4 UB0 loutN (cP 0) P (cP 1) (tmkp pN 0) DD_wf M4_unique
    exds_ext4 exds_wo4 Hwalk Hno ltac:(unfold UB0; set_solver) M4_res_loutN ltac:(tyat) HvN eq_refl) as (H1' & H2' & _).
  assert (Hr2 : reads (tleaf ρB 1 1) = {[MkAddr ρB 1]}) by (cbn; set_solver).
  assert (HrN : reads (tmkp pN 0) = {[MkAddr pN 0]}) by (cbn; set_solver).
  split_and!; [exact H1|exact H2|exact Hr2|apply H2; rewrite Hr2; set_solver|exact H1'|exact H2'|exact HrN
    |apply H2'; rewrite HrN; set_solver|reflexivity|reflexivity].
Qed.

(** [dc_nodeorder_core] at [tBleaf] (complete core application): the
    clause over [S⁺] at [U_o = UBz = {L_o^{ρB.(Node,1)}, Lc2^ρB, L_o^{R_o.(MkBox,2)}, Lc3^ρB}].
    Every member's tree there reads only its own root cell (the two shown:
    the destination's [tleaf ρB 2 1] and the retained [Lc2^ρB]'s
    [tleaf ρB 1 1]; the other two retained members' trees are one-node
    trees likewise), so no read other than a node's root exists: the
    clause holds with no stamp comparison to make. *)
Example exsw_leaf_nodeorder_vacuous :
  NodeOrder DD Θh S4'' M4 UBz ∧ reads (tleaf ρB 2 1) = {[MkAddr ρB 2]} ∧ reads (tleaf ρB 1 1) = {[MkAddr ρB 1]}.
Proof.
  pose proof storewf4 as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & _ & Hno & _).
  split_and!; [|cbn; set_solver|cbn; set_solver].
  exact (dc_nodeorder_core [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 [] (MkLTy Tree lc3) AB0 NBz UBz [] valid_tBleaf
    St4 M4 M4_wf DD_wf wlog4 Hcr Hnur Hwalk 2 CF4 M4_res_lc3 Hno).
Qed.

(** ** 2. Member-front at the [Leaf]'s post-state *)

(** The frontier witnesses: a traversal reading (the destination at [ρB],
    [L_o^{R_o.(MkBox,2)}]), the unwritten no-traversal reading
    ([Lc3^{ρB.(Node,1)}]: write-once, no traversal), the pending reading
    ([L_o^{R_o} ∈ N_o]). *)
Lemma exsw_front4_dest : Front DD Θh S4'' M4 NBz lc3 (cTree 3 1).
Proof. apply exsw_front_end; [exact excd_end4_lc3|unfold NBz; set_solver]. Qed.

Lemma exsw_front4_N1 : Front DD Θh S4'' M4 NBz lc3N (cP 1) ∧ ¬ ∃ τ c1, TyAt DD Θh pN τ ∧ VWF DD S4'' pN (cP 1) τ c1.
Proof.
  assert (Hn : ¬ ∃ τ c1, TyAt DD Θh pN τ ∧ VWF DD S4'' pN (cP 1) τ c1).
  { intros (τ & c1 & _ & Hv). exact (excr_unw4 (VWF_root_written _ _ _ _ _ Hv)). }
  split; [|exact Hn]. exists (cP 1). split; [exact M4_res_lc3N|]. right. split; [|reflexivity].
  right. split; [exact exds_wo4|exact Hn].
Qed.

Lemma exsw_front4_R0 : Front DD Θh S4'' M4 NBz lo0 (cBox 0 0 0 0).
Proof. exists (cBox 0 0 0 0). split; [exact M4_res_lo0|]. right. split; [left; unfold NBz; set_solver|reflexivity]. Qed.

Lemma exsw_front4_B2 : Front DD Θh S4'' M4 NBz lpB (cP 1).
Proof. apply exsw_front_end; [exact excd_end4_lpB|unfold NBz; set_solver]. Qed.

(** The boundary witnesses: [EndOf] over [S⁺] for members of [U_o], [M]
    for members of [N_o]. *)
Lemma exsw_bnd4 :
  MemBoundary DD Θh S4'' M4 NBz UBz lc3 (cTree 3 1) ∧ MemBoundary DD Θh S4'' M4 NBz UBz lc2 (cTree 2 1) ∧
  MemBoundary DD Θh S4'' M4 NBz UBz lc1 (cTree 0 1) ∧ MemBoundary DD Θh S4'' M4 NBz UBz lout (cTree 0 0) ∧
  MemBoundary DD Θh S4'' M4 NBz UBz loutN (cP 1) ∧ MemBoundary DD Θh S4'' M4 NBz UBz lo0 (cBox 0 0 0 0) ∧
  MemBoundary DD Θh S4'' M4 NBz UBz lpB (cP 1).
Proof.
  split_and!.
  - right. split; [unfold UBz; set_solver|exact excd_end4_lc3].
  - right. split; [unfold UBz; set_solver|exact excd_end4_lc2].
  - left. split; [unfold NBz; set_solver|exact M4_res_lc1].
  - left. split; [unfold NBz; set_solver|exact M4_res_lout].
  - right. split; [unfold UBz; set_solver|exact excd_end4_loutN].
  - left. split; [unfold NBz; set_solver|exact M4_res_lo0].
  - right. split; [unfold UBz; set_solver|exact excd_end4_lpB].
Qed.

Lemma exsw_obs4 :
  Observe DD Θh AB0 Ro [κB1] (OLoc lc3) ∧ Observe DD Θh AB0 Ro [κB1; κN1] (OLoc lc3N) ∧
  Observe DD Θh AB0 Ro [] (OLoc lo0) ∧ Observe DD Θh AB0 Ro [κB2] (OLoc lpB).
Proof. split_and!; apply observe_spec; reflexivity. Qed.

(** A member-front instance: the entry, the member, a boundary and a
    frontier witness, and the bound at one path. *)
Definition exsw_MFAt (S : Store) (A : AEnv) (M : MEnv) (N U : LocSet) (R : Region) (π : Path) (E lx : Loc)
    (cb cf : cursor) (π' : Path) (kb kf : nat) : Prop :=
  Observe DD Θh A R π (OLoc E) ∧ lx ∈ N ∪ U ∧ MemBoundary DD Θh S M N U lx cb ∧ Front DD Θh S M N E cf ∧
  root_at cb π' = Some kb ∧ root_at cf π' = Some kf ∧ kb ≤ kf.

Lemma exsw_mf_at S A M N U R π E lx cb cf τ π' kb kf :
  MemberFront DD Θh S A M N U → Observe DD Θh A R π (OLoc E) → lx ∈ N ∪ U → loc_pos lx = MkPos R π →
  MemBoundary DD Θh S M N U lx cb → Front DD Θh S M N E cf → TyAt DD Θh (MkPos R π) τ → PathOf DD τ π' →
  root_at cb π' = Some kb → root_at cf π' = Some kf → exsw_MFAt S A M N U R π E lx cb cf π' kb kf.
Proof.
  intros Hmf Ho Hlx Hpos Hb Hf HT Hp Hkb Hkf.
  split_and!; try done. exact (exsw_mf_bound S A M N U R π E lx cb cf τ π' kb kf Hmf Ho Hlx Hpos Hb Hf HT Hp Hkb Hkf).
Qed.

(** The bound at each witness, from swf:member-front at
    [S⁺, A_o = AB0, M4, N_o = NBz, U_o = UBz]. *)
Notation exsw_MF4 := (exsw_MFAt S4'' AB0 M4 NBz UBz Ro).

Definition exsw_LeafMFR : Prop :=
  (* at ρB, entry Lc3^ρB, frontier f = ⟨3⟩(⟨1⟩) (traversal): the destination (boundary f) *)
  exsw_MF4 [κB1] lc3 lc3 (cTree 3 1) (cTree 3 1) [] 3 3 ∧ exsw_MF4 [κB1] lc3 lc3 (cTree 3 1) (cTree 3 1) [κN1] 1 1 ∧
  (* the retained consumable Lc2^ρB, boundary EndOf = ⟨2⟩(⟨1⟩) *)
  exsw_MF4 [κB1] lc3 lc2 (cTree 2 1) (cTree 3 1) [] 2 3 ∧ exsw_MF4 [κB1] lc3 lc2 (cTree 2 1) (cTree 3 1) [κN1] 1 1 ∧
  (* the pending survivors Lc1^ρB (⟨0⟩(⟨1⟩)) and L_o^ρB (⟨0⟩(⟨0⟩)) *)
  exsw_MF4 [κB1] lc3 lc1 (cTree 0 1) (cTree 3 1) [] 0 3 ∧ exsw_MF4 [κB1] lc3 lc1 (cTree 0 1) (cTree 3 1) [κN1] 1 1 ∧
  exsw_MF4 [κB1] lc3 lout (cTree 0 0) (cTree 3 1) [κN1] 0 1 ∧
  (* the strict descendant ρB.(Node,1), entry Lc3^{ρB.(Node,1)}, frontier M(E) = ⟨1⟩ (no traversal):
     the retained L_o^{ρB.(Node,1)}, boundary EndOf = ⟨1⟩ *)
  exsw_MF4 [κB1; κN1] lc3N loutN (cP 1) (cP 1) [] 1 1 ∧
  (* outside the family: R_o.ε, entry L_o^{R_o} ∈ N_o (frontier M(E)), at (MkBox,1).(Node,1) *)
  exsw_MF4 [] lo0 lo0 (cBox 0 0 0 0) (cBox 0 0 0 0) [κB1; κN1] 0 0 ∧
  (* R_o.(MkBox,2): entry and member L_o^{R_o.(MkBox,2)}, a traversal over an old cell *)
  exsw_MF4 [κB2] lpB lpB (cP 1) (cP 1) [] 1 1.

Lemma exsw_leaf_mf_read : MemberFront DD Θh S4'' AB0 M4 NBz UBz → exsw_LeafMFR.
Proof.
  intros Hmf.
  destruct exsw_bnd4 as (Bd & B2 & B1 & Bo & BN & BR & BB).
  destruct exsw_obs4 as (Od & ON & OR & OB).
  pose proof exsw_front4_dest as Fd. pose proof (proj1 exsw_front4_N1) as FN.
  pose proof exsw_front4_R0 as FR. pose proof exsw_front4_B2 as FB.
  assert (HTB : TyAt DD Θh (MkPos Ro [κB1]) Tree) by tyat.
  assert (HTN : TyAt DD Θh (MkPos Ro [κB1; κN1]) P) by tyat.
  assert (HTR : TyAt DD Θh (MkPos Ro []) Box) by tyat.
  assert (HT2 : TyAt DD Θh (MkPos Ro [κB2]) P) by tyat.
  assert (HPn : PathOf DD P []) by constructor.
  assert (HBN : PathOf DD Box [κB1; κN1]) by (apply paths_Box; tauto).
  assert (Hu : ∀ x, x ∈ UBz → x ∈ NBz ∪ UBz) by (intros x ?; set_solver).
  assert (Hn : ∀ x, x ∈ NBz → x ∈ NBz ∪ UBz) by (intros x ?; set_solver).
  split_and!.
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lc3 _ _ _ [] 3 3 Hmf Od ltac:(apply Hu; unfold UBz; set_solver)
      eq_refl Bd Fd HTB excr_Tree_nil eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lc3 _ _ _ [κN1] 1 1 Hmf Od ltac:(apply Hu; unfold UBz; set_solver)
      eq_refl Bd Fd HTB PathOf_Tree_N1 eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lc2 _ _ _ [] 2 3 Hmf Od ltac:(apply Hu; unfold UBz; set_solver)
      eq_refl B2 Fd HTB excr_Tree_nil eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lc2 _ _ _ [κN1] 1 1 Hmf Od ltac:(apply Hu; unfold UBz; set_solver)
      eq_refl B2 Fd HTB PathOf_Tree_N1 eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lc1 _ _ _ [] 0 3 Hmf Od ltac:(apply Hn; unfold NBz; set_solver)
      eq_refl B1 Fd HTB excr_Tree_nil eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lc1 _ _ _ [κN1] 1 1 Hmf Od ltac:(apply Hn; unfold NBz; set_solver)
      eq_refl B1 Fd HTB PathOf_Tree_N1 eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lout _ _ _ [κN1] 0 1 Hmf Od ltac:(apply Hn; unfold NBz; set_solver)
      eq_refl Bo Fd HTB PathOf_Tree_N1 eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ loutN _ _ _ [] 1 1 Hmf ON ltac:(apply Hu; unfold UBz; set_solver)
      eq_refl BN FN HTN HPn eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lo0 _ _ _ [κB1; κN1] 0 0 Hmf OR ltac:(apply Hn; unfold NBz; set_solver)
      eq_refl BR FR HTR HBN eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ lpB _ _ _ [] 1 1 Hmf OB ltac:(apply Hu; unfold UBz; set_solver)
      eq_refl BB FB HT2 HPn eq_refl eq_refl).
Qed.

(** [dc_storewf] at the [Leaf] (complete theorem application), read. The
    witnesses' readings are named: the destination's frontier is a
    traversal, [Lc3^{ρB.(Node,1)}]'s has none. *)
Example exsw_leaf_memberfront :
  exsw_LeafMFR ∧
  (lc3 ∉ NBz ∧ VWF DD S4'' ρB (cTree 2 1) Tree (cTree 3 1)) ∧
  (lc3N ∉ NBz ∧ MRes DD Θh M4 lc3N (cP 1) ∧ 1 ∉ written_at S4'' pN ∧
   ¬ ∃ τ c1, TyAt DD Θh pN τ ∧ VWF DD S4'' pN (cP 1) τ c1) ∧
  lo0 ∈ NBz.
Proof.
  pose proof exsw_leaf_storewf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmf & _).
  split_and!; [exact (exsw_leaf_mf_read Hmf)|unfold NBz; set_solver|exact leaf4_vwf|unfold NBz; set_solver
    |exact M4_res_lc3N|exact excr_unw4|exact (proj2 exsw_front4_N1)|unfold NBz; set_solver].
Qed.

(** The route of the retained case at [ρB] ([dc_entry_front], complete core
    application at [tBleaf]): the input entry at [ρB] is [Lc3^ρB ∈ N]
    itself, so its input frontier over [S] is [M(E) = ⟨2⟩(⟨1⟩)] (pending);
    [p = 0], [f = tagNext(M(E))]: [2 ≤ 3], [1 ≤ 1]. The input clause
    ([storewf4]) bounds [Lc2^ρB]'s input boundary [EndOf_S = ⟨2⟩(⟨1⟩)] by
    that frontier: [2 ≤ 2]. *)
Lemma exsw_end4_lc2_S : EndOf DD Θh St4 M4 lc2 (cTree 2 1).
Proof.
  exists (cTree 1 1), Tree. split_and!; [exact M4_res_lc2|tyat|]. apply VWF_iff_tree. exists (tleaf ρB 1 1).
  split; [apply leaf_valid; tagat|reflexivity].
Qed.

Example exsw_leaf_entry_front :
  Front DD Θh St4 M4 NB0 lc3 (cTree 2 1) ∧
  (∃ k', root_at (cTree 3 1) [] = Some k' ∧ 2 ≤ k' ∧ k' = 3) ∧
  (∃ k', root_at (cTree 3 1) [κN1] = Some k' ∧ 1 ≤ k' ∧ k' = 1) ∧
  2 ≤ 2.
Proof.
  pose proof storewf4 as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & _ & _ & _ & _ & Hmf & _).
  pose proof (dc_entry_front [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 [] (MkLTy Tree lc3) AB0 NBz UBz []
    valid_tBleaf St4 M4 M4_wf DD_wf wlog4 Hcr Hnur Hwalk 2 CF4 M4_res_lc3 (cTree 3 1) leaf4_vwf) as Hef.
  assert (HF : Front DD Θh St4 M4 NB0 lc3 (cTree 2 1)).
  { exists (cTree 2 1). split; [exact M4_res_lc3|]. right. split; [left; unfold NB0; set_solver|reflexivity]. }
  assert (HE : ObsAt DD Θh AB0 ρB (OLoc lc3)) by obs.
  split_and!; [exact HF| | |].
  - destruct (Hef lc3 _ HE HF [] 2 excr_Tree_nil eq_refl) as (k' & Hk & Hle).
    pose proof (exdr_pin _ _ _ Hk (eq_refl : root_at (cTree 3 1) [] = Some 3)) as ->.
    exists 3. split_and!; [reflexivity|exact Hle|reflexivity].
  - destruct (Hef lc3 _ HE HF [κN1] 1 PathOf_Tree_N1 eq_refl) as (k' & Hk & Hle).
    pose proof (exdr_pin _ _ _ Hk (eq_refl : root_at (cTree 3 1) [κN1] = Some 1)) as ->.
    exists 1. split_and!; [reflexivity|exact Hle|reflexivity].
  - assert (Hb : MemBoundary DD Θh St4 M4 NB0 UB0 lc2 (cTree 2 1))
      by (right; split; [unfold UB0; set_solver|exact exsw_end4_lc2_S]).
    exact (exsw_mf_bound _ _ _ _ _ _ _ _ lc2 _ _ _ [] 2 2 Hmf (proj1 exsw_obs4)
      ltac:(apply elem_of_union_r; unfold UB0; set_solver) eq_refl Hb HF ltac:(tyat) excr_Tree_nil eq_refl eq_refl).
Qed.

(** At the [Node] ([exsw_node_storewf]): the destination [L^R] at [R.ε],
    boundary and frontier [⟨5⟩(⟨2⟩)] (the traversal reading); [5 ≤ 5],
    [2 ≤ 2]. It is the only member of [N_o ∪ U_o]. *)
Example exsw_node_memberfront :
  exsw_MFAt S8'' (Ac Lb) M8 ∅ {[lr Lb]} Rb [] (lr Lb) (lr Lb) (cTree 5 2) (cTree 5 2) [] 5 5 ∧
  exsw_MFAt S8'' (Ac Lb) M8 ∅ {[lr Lb]} Rb [] (lr Lb) (lr Lb) (cTree 5 2) (cTree 5 2) [κN1] 2 2 ∧
  ∀ x, x ∈ (∅ : LocSet) ∪ {[lr Lb]} → x = lr Lb.
Proof.
  pose proof exsw_node_storewf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmf & _).
  assert (Hb : MemBoundary DD Θh S8'' M8 ∅ {[lr Lb]} (lr Lb) (cTree 5 2))
    by (right; split; [set_solver|exact excd_end8_Lb]).
  assert (Hf : Front DD Θh S8'' M8 ∅ (lr Lb) (cTree 5 2)) by (apply exsw_front_end; [exact excd_end8_Lb|set_solver]).
  assert (Ho : Observe DD Θh (Ac Lb) Rb [] (OLoc (lr Lb))) by (apply observe_spec; reflexivity).
  split_and!.
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ (lr Lb) _ _ _ [] 5 5 Hmf Ho ltac:(set_solver) eq_refl Hb Hf ltac:(tyat)
      excr_Tree_nil eq_refl eq_refl).
  - exact (exsw_mf_at _ _ _ _ _ _ _ _ (lr Lb) _ _ _ [κN1] 2 2 Hmf Ho ltac:(set_solver) eq_refl Hb Hf ltac:(tyat)
      PathOf_Tree_N1 eq_refl eq_refl).
  - set_solver.
Qed.

(** ** 3. Cursor-cut at the [Leaf]'s post-state *)

Lemma exsw_stamps4 :
  length St4 = 3 ∧ Stamp S4'' (MkAddr pN 0) 0 ∧ Stamp S4'' (MkAddr ρB 1) 1 ∧ Stamp S4'' (MkAddr pRB2 0) 2 ∧
  Stamp S4'' (MkAddr ρB 2) 3.
Proof. split_and!; [reflexivity|..]; eexists; reflexivity. Qed.

(** The appended cell on the upper side: member [Lc2^ρB ∈ U_o], boundary
    [⟨2⟩(⟨1⟩)], [π₁ = π₂ = ε]; the lower cell [ρB[1]] ([1 < 2]), stamped
    [1]; the upper [ρB[2]] ([2 ≥ 2]), the appended one, stamped [|S| = 3]. *)
Definition exsw_LeafCCR : Prop :=
  1 ∈ written_at S4'' ρB ∧ 2 ∈ written_at S4'' ρB ∧ length St4 = 3 ∧
  Stamp S4'' (MkAddr ρB 1) 1 ∧ Stamp S4'' (MkAddr ρB 2) (length St4) ∧ 1 < length St4.

Lemma exsw_leaf_cc_read : CursorCut DD Θh S4'' M4 NBz UBz → exsw_LeafCCR.
Proof.
  intros Hcc.
  destruct exsw_stamps4 as (Hl & _ & H1 & _ & H3).
  assert (Hw1 : 1 ∈ written_at S4'' ρB) by (rewrite written_at_spec; by_decide).
  pose proof (proj1 (proj2 exsw_bnd4)) as Hb.
  split_and!; [exact Hw1|exact exds_written4_B2|exact Hl|exact H1|rewrite Hl; exact H3|].
  rewrite Hl.
  exact (exsw_cc_stamps S4'' M4 NBz UBz lc2 (cTree 2 1) Tree [] [] 2 2 1 2 1 3 exds_wo4 Hcc
    ltac:(apply elem_of_union_r; unfold UBz; set_solver) Hb ltac:(tyat) excr_Tree_nil excr_Tree_nil eq_refl eq_refl
    Hw1 ltac:(lia) exds_written4_B2 ltac:(lia) H1 H3).
Qed.

(** The premises of [dc_cursorcut_core] at the [Leaf], each from its source. *)
Lemma exsw_ready4 : DCReady DD Θh M4 NBz lc3.
Proof.
  exact (dcs_ready [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 [] (MkLTy Tree lc3) AB0 NBz UBz [] valid_tBleaf
    St4 M4 M4_wf DD_wf wlog4 storewf4).
Qed.

Lemma exsw_readyU4 : DCReadyU DD Θh St4 M4 UB0 UBz lc3.
Proof.
  exact (dcs_readyU [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 [] (MkLTy Tree lc3) AB0 NBz UBz [] valid_tBleaf
    St4 M4 M4_wf DD_wf wlog4 storewf4 AOfSort_AB0).
Qed.

Lemma exsw_cc4 : CursorCut DD Θh S4'' M4 NBz UBz.
Proof.
  pose proof storewf4 as (_ & _ & _ & _ & Hwalk & _ & _ & _ & _ & _ & Hcc & _).
  destruct exsw_R4 as (_ & HR2 & HR3).
  exact (dc_cursorcut_core exds_rule4 St4 M4 2 CF4 (cTree 3 1) DD_wf M4_wf exds_ext4 exds_wo4 Hwalk M4_res_lc3
    leaf4_vwf Hcc exsw_ready4 exsw_readyU4 HR2 HR3).
Qed.

(** [dc_cursorcut_core] (complete core application) and [dc_storewf]
    (complete theorem application) at the [Leaf], the same reading. *)
Example exsw_leaf_cursorcut : exsw_LeafCCR ∧ exsw_LeafCCR.
Proof.
  split; [exact (exsw_leaf_cc_read exsw_cc4)|].
  pose proof exsw_leaf_storewf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcc & _). exact (exsw_leaf_cc_read Hcc).
Qed.

(** The facts that keep the appended [ρB[2]] off a lower side, read from
    the premises' sources.
    - Pending readiness at [ρB] ([dcs_ready]): [Lc1^ρB], [L_o^ρB], root
      [0 ≤ 2]: a lower cell below their boundary at [π₁ = ε] has index
      below [0].
    - Retained-consumable readiness ([dcs_readyU]): [EndOf_S(Lc2^ρB) =
      ⟨2⟩(⟨1⟩)] (over [S]; the same over [S⁺]), [2 ≤ 2]: a lower index at
      [π₁ = ε] is below [2].
    - The ancestor bound at the proper prefix (R3): [L_o^{R_o} ∈ N] at
      [R_o.ε], [π₁ = (MkBox,1)]: its boundary [M = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)]
      projects to [⟨0⟩(⟨0⟩)], [0 ≤ 2].
    - The destination's boundary (R2): [f(ε) = 3 > 2]; every written index
      of [S⁺] at [ρB] is below [3] (the appended [2] among them), at
      [ρB.(Node,1)] below [1]: nothing at or above [f(π₂)]. *)
Example exsw_leaf_cut_exclusions :
  (cur_idx (cTree 0 1) ≤ cur_idx (CMk 2 CF4) ∧ cur_idx (cTree 0 0) ≤ cur_idx (CMk 2 CF4)) ∧
  (EndOf DD Θh St4 M4 lc2 (cTree 2 1) ∧ EndOf DD Θh S4'' M4 lc2 (cTree 2 1) ∧
   cur_idx (cTree 2 1) ≤ cur_idx (CMk 2 CF4)) ∧
  (MemBoundary DD Θh St4 M4 NB0 UB0 lo0 (cBox 0 0 0 0) ∧ proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0) ∧
   cur_idx (cTree 0 0) ≤ 2) ∧
  (root_at (cTree 3 1) [] = Some 3 ∧ 2 < 3 ∧ (∀ n, n ∈ written_at S4'' ρB → n < 3) ∧ 2 ∈ written_at S4'' ρB ∧
   root_at (cTree 3 1) [κN1] = Some 1 ∧ (∀ n, n ∈ written_at S4'' pN → n < 1)) ∧
  (∀ i1, i1 < cur_idx (cTree 0 1) → i1 ≠ 2) ∧ (∀ i1, i1 < cur_idx (cTree 2 1) → i1 ≠ 2).
Proof.
  destruct exsw_R4 as (_ & [(k & Hk & Hlt) Hb] & HR3).
  pose proof (exdr_pin _ _ _ Hk (eq_refl : root_at (cTree 3 1) [] = Some 3)) as ->.
  destruct (Hb [] excr_Tree_nil) as (k0 & Hk0 & Hw0 & _).
  pose proof (exdr_pin _ _ _ Hk0 (eq_refl : root_at (cTree 3 1) [] = Some 3)) as ->.
  destruct (Hb [κN1] PathOf_Tree_N1) as (k1 & Hk1 & Hw1 & _).
  pose proof (exdr_pin _ _ _ Hk1 (eq_refl : root_at (cTree 3 1) [κN1] = Some 1)) as ->.
  assert (Hmb : MemBoundary DD Θh St4 M4 NB0 UB0 lo0 (cBox 0 0 0 0))
    by (left; split; [exact exdr_lo0_NB0|exact M4_res_lo0]).
  destruct (HR3 pR0 [κB1] Lo eq_refl ltac:(done) exdr_lo0_NU ltac:(eexists; exact M4_res_lo0)) as (_ & _ & Hall).
  destruct (Hall _ Hmb) as (cbα & Hp & Hle).
  pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0))) as ->.
  pose proof (exsw_ready4 lc1 (CMk 2 CF4) (cTree 0 1) ltac:(unfold NBz; set_solver) eq_refl M4_res_lc3 M4_res_lc1)
    as Hr1.
  pose proof (exsw_ready4 lout (CMk 2 CF4) (cTree 0 0) ltac:(unfold NBz; set_solver) eq_refl M4_res_lc3 M4_res_lout)
    as Hr0.
  pose proof (exsw_readyU4 lc2 (CMk 2 CF4) (cTree 2 1) ltac:(unfold UB0; set_solver) ltac:(unfold UBz; set_solver)
    eq_refl M4_res_lc3 exsw_end4_lc2_S) as HrU.
  split_and!; [exact Hr1|exact Hr0|exact exsw_end4_lc2_S|exact excd_end4_lc2|exact HrU|exact Hmb|exact Hp|exact Hle
    |exact Hk|exact Hlt|exact Hw0|exact exds_written4_B2|exact Hk1|exact Hw1| |].
  - (* from readiness only: the boundary's root is not unfolded *)
    intros i1 Hi1 ->. change (cur_idx (CMk 2 CF4)) with 2 in Hr1. clear -Hr1 Hi1. lia.
  - intros i1 Hi1 ->. change (cur_idx (CMk 2 CF4)) with 2 in HrU. clear -HrU Hi1. lia.
Qed.

(** ** 5. The rooted application *)

(** [Q = {R_x} ≠ ∅] under [E = let z = □ in eBw] ([exdr_hyps]) and the
    actual D-DataConstructor step ([exdr_step]): [dc_post_storewf]
    (complete theorem application). Read: [i = 2], [CF4], [S' = St4 ·
    (ρB[2], Leaf)], [f = ⟨3⟩(⟨1⟩)]; StoreWF at [D_step]'s own post-state,
    with the member-front and cursor-cut readings; AllocWF
    ([SoCal.Results.DCAlloc]'s reading); the sorts; [A_o(R_x)] undefined.
    *)
Example exsw_rooted_Q :
  exdr_Q ≠ ∅ ∧ exdr_E ≠ CHole ∧ S4'' = snoc St4 (MkAddr ρB 2) Leaf ∧
  VWF DD S4'' ρB (CMk 2 CF4) Tree (cTree 3 1) ∧
  StoreWF DD Θh (ΣB0 ∪ {[lc3]}) CBr AB0 NBz UBz M4 S4'' ∧ AllocWF DD Θh S4'' M4 AB0 NBz ∧
  MWF DD Θh M4 ∧ AOfSort DD Θh AB0 ∧ AB0 !! Rx = None ∧
  exsw_LeafMFR ∧ exsw_LeafCCR ∧ exds_LeafAllocR.
Proof.
  destruct (dc_post_storewf exdr_hyps Θh S4'' M4 (EVal (VLoc lc3)) exdr_step)
    as (i & CF & f & τs & Ls & Ls' & _ & Hu & _ & _ & _ & HS & _ & _ & _ & Hf & _ & HM & HsA & _ & HQ & Hswf & Ha).
  pose proof (Hu _ M4_res_lc3) as Hi. change (cTree 2 1) with (CMk 2 CF4) in Hi. injection Hi as <- <-.
  pose proof (exds_vwf4_fun f Hf) as ->.
  pose proof Hswf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcc & _ & Hmf & _).
  split_and!; [exact exdr_Q_nonempty|discriminate|exact HS|exact Hf|exact Hswf|exact Ha|exact HM|exact HsA
    |exact (HQ Rx exdr_Rx_Q)|exact (exsw_leaf_mf_read Hmf)|exact (exsw_leaf_cc_read Hcc)
    |exact (exds_leaf_alloc_read Ha)].
Qed.

(** [Q = ∅]: the contract built directly ([exdr_hyps0]) and the one
    [cfg_dc_hyps] returns at the configuration [exdr_cfg] (complete
    theorem applications of [dc_post_storewf]); the same readings. *)
Example exsw_rooted_empty :
  (exsw_LeafMFR ∧ exsw_LeafCCR ∧ exds_LeafAllocR) ∧ (exsw_LeafMFR ∧ exsw_LeafCCR ∧ exds_LeafAllocR).
Proof.
  split.
  - destruct (dc_post_storewf exdr_hyps0 Θh S4'' M4 (EVal (VLoc lc3)) exdr_step)
      as (i & CF & f & τs & Ls & Ls' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hswf & Ha).
    pose proof Hswf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcc & _ & Hmf & _).
    split_and!; [exact (exsw_leaf_mf_read Hmf)|exact (exsw_leaf_cc_read Hcc)|exact (exds_leaf_alloc_read Ha)].
  - destruct (cfg_dc_hyps DD [] exdr_bO Θh St4 M4 exdr_E Leaf lc3 [] Box tBz GB0 ΩB0 lo0 ΩBe exdr_cfg)
      as (Dstep & Ω0 & τ & Ωc & Hsub & HΩ & H).
    assert (Hs0 : subtree_at tBz (ctx_addr exdr_E) = Some tBleaf) by reflexivity.
    rewrite Hs0 in Hsub. injection Hsub as <-.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    change (JExp (MkEJ Θh GB0 ΩB0 exdr_eL exdr_tL ΩBz) = JExp (MkEJ Θh GB0 Ω0 exdr_eL τ Ωc)) in Hc.
    injection Hc; intros; subst.
    destruct (dc_post_storewf H Θh S4'' M4 (EVal (VLoc lc3)) exdr_step)
      as (i & CF & f & τs & Ls & Ls' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hswf & Ha).
    pose proof Hswf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcc & _ & Hmf & _).
    split_and!; [exact (exsw_leaf_mf_read Hmf)|exact (exsw_leaf_cc_read Hcc)|exact (exds_leaf_alloc_read Ha)].
Qed.

(** ** 6. An allocation override that changes an observation

    At the [Node]: the input [Ac L3] observes [L3^R] at [R.ε]; the input
    swf:allocation ([storewf8]) reads its entry [M(L3^R) = ⟨4⟩(⟨2⟩)], not
    pending, by the traversal branch over [St8] (the [Leaf] at [R[4]]) to
    [⟨5⟩(⟨2⟩)]. The output [Ac Lb] observes [L^R]; the post-state
    swf:allocation (from [exsw_node_storewf]) reads [M(L^R) = ⟨0⟩(⟨0⟩)],
    not pending, by the traversal branch over [S⁺] to [⟨5⟩(⟨2⟩)].
    At the [MkBox]: input [ABp2] observes [L2x^{R_o}],
    [M = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]; output [ABc] observes [L_o^{R_o}],
    [M = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)], traversal over [S⁺] to [⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)]
    (from [exsw_box_storewf]). *)
Example exsw_override :
  (Observe DD Θh (Ac L3) Rb [] (OLoc (lr L3)) ∧ lr L3 ∉ N4 ∧
   VWF DD St8 pR (cTree 4 2) Tree (cTree 5 2) ∧
   Observe DD Θh (Ac Lb) Rb [] (OLoc (lr Lb)) ∧ (lr Lb ∉ (∅ : LocSet)) ∧
   VWF DD S8'' pR (cTree 0 0) Tree (cTree 5 2) ∧ lr L3 ≠ lr Lb) ∧
  (Observe DD Θh ABp2 Ro [] (OLoc l2x) ∧ MRes DD Θh M5 l2x (cBox 0 1 0 1) ∧
   Observe DD Θh ABc Ro [] (OLoc lo0) ∧ MRes DD Θh M5 lo0 (cBox 0 0 0 0) ∧
   VWF DD S5'' pR0 (cBox 0 0 0 0) Box (cBox 1 1 0 1) ∧ l2x ≠ lo0).
Proof.
  pose proof storewf8 as (_ & _ & [_ Hin] & _).
  pose proof exsw_node_storewf as (_ & _ & [_ Hout] & _).
  pose proof exsw_box_storewf as (_ & _ & [_ Hout5] & _).
  assert (Ho3 : Observe DD Θh (Ac L3) Rb [] (OLoc (lr L3))) by (apply observe_spec; reflexivity).
  assert (Hob : Observe DD Θh (Ac Lb) Rb [] (OLoc (lr Lb))) by (apply observe_spec; reflexivity).
  assert (Ho2 : Observe DD Θh ABp2 Ro [] (OLoc l2x)) by (apply observe_spec; reflexivity).
  assert (Hoo : Observe DD Θh ABc Ro [] (OLoc lo0)) by (apply observe_spec; reflexivity).
  assert (HN : lr L3 ∉ N4) by (unfold N4; set_solver).
  assert (Hw4 : 4 ∈ written_at St8 pR) by (rewrite written_at_spec; by_decide).
  assert (Hw0 : 0 ∈ written_at S8'' pR) by (rewrite written_at_spec; by_decide).
  assert (Hw5 : 0 ∈ written_at S5'' pR0) by (rewrite written_at_spec; by_decide).
  split_and!; [exact Ho3|exact HN| |exact Hob|set_solver| |done|exact Ho2|exact M5_res_l2x|exact Hoo
    |exact M5_res_lo0| |done].
  - destruct (Hin _ _ _ Ho3) as (c & τ & Hc & HT & Hw & _).
    pose proof (MRes_functional _ _ _ _ M8_unique Hc M8_res_L3) as ->.
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
    destruct (Hw HN) as [[g Hv]|Hu]; [|by destruct (Hu Hw4)].
    assert (Hv' : VWF DD St8 pR (cTree 4 2) Tree (cTree 5 2)).
    { apply VWF_iff_tree. exists (tleaf pR 4 2). split; [apply leaf_valid; tag8|reflexivity]. }
    pose proof (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St8_wo Hv Hv') as ->. exact Hv.
  - destruct (Hout _ _ _ Hob) as (c & τ & Hc & HT & Hw & _).
    pose proof (MRes_functional _ _ _ _ M8_unique Hc M8_res_Lb) as ->.
    assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]).
    destruct (Hw ltac:(set_solver)) as [[g Hv]|Hu]; [|by destruct (Hu Hw0)].
    pose proof (exds_vwf8_fun g Hv) as ->. exact Hv.
  - destruct (Hout5 _ _ _ Hoo) as (c & τ & Hc & HT & Hw & _).
    pose proof (MRes_functional _ _ _ _ M5_unique Hc M5_res_lo0) as ->.
    assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat]).
    destruct (Hw ltac:(set_solver)) as [[g Hv]|Hu]; [|by destruct (Hu Hw5)].
    pose proof (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf exds_wo5 Hv box5_vwf) as ->. exact Hv.
Qed.
