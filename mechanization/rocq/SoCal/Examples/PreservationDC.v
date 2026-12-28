(** * lem:preservation-dc: examples

    Labels. "complete application": a source theorem ([lem_preservation_dc],
    [lem_preservation_dc_package], [dc_focus], [dc_package_cfg],
    [DataStepOf_step], [DataStepOf_unique]) applied with every hypothesis
    discharged — a [PresHyps] (or a configuration) proved field by field at
    an actual valid, clause-complete derivation, with an actual store and
    location map carrying all fourteen [StoreWF] clauses, the write log,
    [MWF] and [⊢data], and the actual [BasicStep] — and the conclusion read
    off. "component": a lemma of [Results.PreservationDC] applied directly
    ([dc_tree_valid]), or a projection ([expd_items], [expd_fw_leaf]: they
    read the items of a given package / a given [WritesForward], and are
    fed the theorem's conclusion inside the complete applications).
    Existential witnesses are pinned by resolution, observation and
    [tconcl] functionality; [proj] values are computed.

    States (none rebuilt): the [Leaf Lc3^ρB] of [tBz]
    ([Examples.ClaimDescends], [St4], [M4], [storewf4]) with the contracts
    of [SoCal.Examples.DCRoot], [exdr_hyps] ([Q = {R_x}], [E = let z = □
    in eBw]), [exdr_hyps0] ([Q = ∅]) and configuration [exdr_cfg]
    ([Examples.DCRoot]); the mixed [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]]
    [t8] ([Examples.ConstructorClaimBelow], [St8], [M8], [storewf8]), for
    which the contract [expd_hyps8] and configuration [expd_cfg8] are
    built here.

    1. The [Leaf], [Q = {R_x}] (complete applications at [exdr_hyps],
       [exdr_step]).
       - [expd_leaf_pkg], [expd_leaf_package]: [Θ' = Θ], [M' = M],
         [r' = Lc3^ρB], [M(Lc3^ρB) = ⟨2⟩CF4] (unique),
         [S' = St4 · (ρB[2], Leaf)], [DataStepOf], [A_o(R_x)] undefined,
         StoreWF and AllocWF at the post-state, [dc_tree] valid with its
         conclusion [expd_jL], and [ReductPackageAt] at
         [Σ'' = ΣB0 ∪ {Lc3^ρB}], [C'' = CBr], [A'' = A''' = AB0],
         [N'' = NBz], [U'' = UBz], [𝒱 = ∅].
       - [expd_leaf_read]: rp:settled against [(∅, {L_o^{R_o}})] (the
         root's output, not the [Leaf]'s [(N_o, U_o)]); [N'' = N_o =
         {L_o^{R_o}, L_o^ρB, Lc1^ρB}] nonempty; rp:pending
         [PendUp(PR_Data, tBleaf, N_o)], and [N_o] is the only set that
         row allows ([expd_pend_leaf]); rp:invariant; rp:grounded at the
         whole reduct expression [let z = Lc3^ρB in eBw]; rp:senv;
         rp:local's loc:sets at the new entry [Lc3^ρB] of [Σ''];
         rp:aenv agreement at [L_o^{R_o}]'s position, observing
         [L_o^{R_o}].
       - [expd_leaf_forward] (through [expd_fw_leaf]): rp:forward at the
         one appended event, index [|St4| = 3], address [ρB[2]], bound
         [2]: (a) reflexive [Lc3^ρB], [π₁ = ε], [⟨2⟩(⟨1⟩)], [2 ≤ 2]
         (tight); (b) the predecessor chain: [Lc2^ρB] ([after] link,
         [1 ≤ 2]), [Lc1^ρB] (then [advanceTags], [0 ≤ 2]), [L_o^ρB] (then
         [advanceField], the chain root, [0 ≤ 2]); (c) the proper-prefix
         ancestor [L_o^{R_o}] at [R_o.ε], [π₁ = (MkBox,1)],
         [M(L_o^{R_o}) = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)], projection [⟨0⟩(⟨0⟩)],
         [0 ≤ 2] (strict).
       - [expd_tree_valid_leaf] (component, [dc_tree_valid]).
    2. A nonempty target-pending set ([expd_hyps_tgt], [expd_leaf_target],
       complete application): the contract of [exdr_hyps] with
       [N_tgt := {L1x^{R_o}}] (disjoint from [NB0]; [L1x^{R_o}] is what
       the later [letloc] of [eBw] makes pending), [U_tgt = {L_o^{R_o}}];
       [N_tgt], [U_tgt], [N_o] nonempty, the pair different from
       [(N_o, U_o)], rp:settled [N_o ∩ N_tgt = ∅], rp:pending.
    3. The mixed [Node] [t8] ([m = 1], [p = 2]), [Q = ∅],
       [D_root = D₀ = D_step = t8], [p = ε], [E = □], bootstrap [bN].
       - [expd_hyps8] (every [PresHyps] field), [expd_step8] (the actual
         D-DataConstructor step), [expd_node_pkg], [expd_node_package]
         (complete application): [M(L^R) = ⟨0⟩CF8] (unique),
         [S' = St8 · (R[0], Node)], StoreWF and AllocWF at
         [(U6 ∪ {L^R}, Ch3, Ac L, ∅, {L^R})], the package.
       - [expd_node_override] (complete application): the override
         changes observations: the input [Ac L3] observes [L3^R] at [R.ε]
         and [L3^{R.(Node,1)}] at [R.(Node,1)]; the package's
         [A'' = A_o = Ac L] observes [L^R] and [L^{R.(Node,1)}];
         rp:local's loc:aenv at both changed positions ([R] and [L] are the
         redex's); loc:sets at the new [Σ''] entry [L^R]; rp:aenv
         agreement at the input key's root; rp:pending [N'' = N_o = ∅];
         rp:settled; rp:invariant; rp:forward at index [|St8| = 6],
         address [R[0]], the reflexive ancestor [⟨0⟩(⟨0⟩)], [0 ≤ 0].
       - [expd_cfg8], [expd_node_cfg] (complete application of
         [dc_package_cfg]): [⊢ ⟨Θh; St8; M8; e8⟩ : Tree], the whole
         reduct [L^R] adequate, [i = 0], [CF8], [S'].
    4. [expd_focus] (complete application of [dc_focus] at [exdr_hyps]):
       the focused reduct node derives [Lc3^ρB] and its input pending set
       is [N_o]. [expd_cfg_package] (complete application of
       [dc_package_cfg] at [exdr_cfg]'s configuration): the whole reduct
       expression [let z = Lc3^ρB in eBw] adequate; [i = 2], [CF4],
       [S' = St4 · (ρB[2], Leaf)]; a witness, its node at [[0]] rooted
       with [Q = ∅], the post-state StoreWF, the package against the
       witness's outputs. [expd_package_exists] (complete application of
       [lem_preservation_dc_package] at [exdr_hyps0], [Q = ∅]).
    5. [expd_unique_leaf], [expd_unique_node] (complete applications of
       [DataStepOf_step] and [DataStepOf_unique]): every reading of the
       step agrees with the step's own (data and store); at the [Leaf] a
       hand-built reading at [i = 2], [CF4] is one of them.

    Gaps.
    - [N_tgt = {L1x^{R_o}}] is a choice of the contract's parameter, not
      the output of an enclosing derivation: no derivation here has
      [tBleaf] as a let-descendant of a root whose output [N] is nonempty.
      Its rp:settled premise [NB0 ∩ N_tgt = ∅] is proved.
    - [dc_package_cfg]'s witness [t, G, Ω, …] is existential and not
      pinned to [tBz] (derivations are not shown unique), so that package
      is read only through the pinned [i], [CF], [S'] and the expression
      adequacy; the concrete package readings come from
      [lem_preservation_dc] at [exdr_hyps], [expd_hyps_tgt], [expd_hyps8].
    - [MkBox] ([tK]): no [PresHyps] built; the override is read at the
      [Node] only.
    - At the [Leaf], [A_o = A = AB0]: rp:local's observation-change
      clauses are vacuous there. For D-DataConstructor [A''' = A_o] and the
      renaming is the identity, so loc:aenv3 and rp:aenv's [ObsEq], cone
      and call-output items hold trivially (not read).
    - rp:forward at the [Node]: the destination is a region root with no
      [C] entry; only the reflexive ancestor is read (that it is the only
      one is not proved).
    - [Θ'' = Θ] throughout; [FD = []]; no [J] under T-LetRegion. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Dynamic Results.Dynamic
  Results.Adequacy Results.MapFresh Results.Descent Package Results.Restriction Results.InertRestore
  Results.InertWeaken Results.Rooted Results.PreservationLV
  Results.ChainWalk Results.DCStep Results.CtorOutEntry Results.ConstructorRestores
  Results.ClaimDescends Results.ConstructorClaimBelow Results.AncestryBound Results.AncestorClear Results.DCRoot
  Results.PreservationDC
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot.

Ltac expd_or H := repeat match type of H with _ ∨ _ => destruct H as [H|H] | False => destruct H end.

(** ** Reading a D-DataConstructor package (component: a projection)

    The items of [ReductPackageAt] at the step data [dc_sd l] (identity
    renaming, no allocated region, no call output, no freshened name), in
    the order rp:theta, rp:typing, rp:settled, rp:grounded, rp:invariant,
    rp:senv, rp:aenv (agreement at the output pending positions and at the
    input keys' roots), rp:pending, rp:forward, rp:local. *)
Lemma expd_items DD' FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E l Σ'' C'' A'' N'' U'' A''' V D'' :
  ReductPackageAt DD' FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E (dc_sd l) Σ'' C'' A'' N'' U'' A''' V D'' →
  ThetaExt (ej_theta J) Θ'' ∧ TValid DD' FD D'' ∧
  Discharged N'' Ntgt (Utgt ∪ V) ∧
  Grounded (MkTyCtx (tc_G (ej_ty J)) Σ'' C'') (MkAlCtx A'' N'' U'') M'' (fill Fout e'') FD ∧
  WfInv DD' FD b Θ'' (MkTyCtx (tc_G (ej_ty J)) Σ'' C'') (MkAlCtx A'' N'' U'') M'' S'' e'' ∧
  tc_S (ej_ty J) ⊆ Σ'' ∧
  (∀ q, (∃ l', l' ∈ ac_N (ej_out J) ∧ loc_pos l' = q) → AgreeAt DD' Θ'' A''' (ac_A (ej_out J)) q) ∧
  (∀ R, is_Some (ac_A (ej_in J) !! R) → AgreeAt DD' Θ'' A''' (ac_A (ej_out J)) (MkPos R [])) ∧
  (∀ DB DB'' jB'', subtree_at Dstep (ctx_addr E) = Some DB → subtree_at D'' (ctx_addr E) = Some DB'' →
     tconcl DB'' = JExp jB'' → PendUp DD' PR_Data DB (ac_N (ej_in jB''))) ∧
  WritesForward DD' (ej_theta J) (tc_C (ej_ty J)) S S'' M (Some l) ∧
  LocallyProvided DD' Θ'' (ej_e J) [] [] Σ'' (tc_S (ej_ty J)) N'' (ac_N (ej_in J)) U'' (ac_U (ej_in J))
    C'' (tc_C (ej_ty J)) A'' (ac_A (ej_in J)) A''' (ac_A (ej_out J)) V.
Proof.
  unfold ReductPackageAt.
  intros (_ & Hθ & HvD & _ & _ & _ & Hset & Hgr & _ & Hinv & Hsenv & _ & _ & Hag1 & Hag2 & _ & _ & _ & _ & Hpend & Hfw
    & Hloc).
  split_and!; [exact Hθ|exact HvD|exact Hset|exact Hgr|exact Hinv|exact Hsenv|exact Hag1|exact Hag2|exact Hpend
    |exact Hfw|exact Hloc].
Qed.

(** ** 1. The nullary [Leaf Lc3^ρB] at [ρB = R_o.(MkBox,1)], [Q = {R_x}], under [let z = □ in eBw] *)

Notation expd_eL := (EData Leaf lc3 []).
Notation expd_tL := (MkLTy Tree lc3).

(** The reduct's derivation at the [Leaf]: T-Concrete-Loc at [Lc3^ρB]. *)
Definition expd_DL : rtree TLabel := dc_tree Θh GB0 ΩBz lc3 expd_tL.

(** The judgment of [expd_DL]. *)
Definition expd_jL : EJ :=
  MkEJ Θh (MkTyCtx ∅ (ΣB0 ∪ {[lc3]}) CBr) (MkAlCtx AB0 NBz UBz) (EVal (VLoc lc3)) expd_tL (MkAlCtx AB0 NBz (UBz ∪ ∅)).

(** [dc_tree_valid] at the [Leaf] (component). *)
Example expd_tree_valid_leaf : lty_loc expd_tL = lc3 ∧ TyAt DD Θh ρB Tree ∧ TValid DD [] expd_DL.
Proof.
  assert (HT : TyAt DD Θh ρB Tree) by tyat.
  split_and!; [reflexivity|exact HT|exact (dc_tree_valid DD [] Θh GB0 ΩBz lc3 expd_tL eq_refl HT)].
Qed.

(** The package at the named components (complete application of
    [lem_preservation_dc] at [exdr_hyps] and [exdr_step]). *)
Lemma expd_leaf_pkg :
  ReductPackageAt DD [] bN tBleaf (MkEJ Θh GB0 ΩB0 expd_eL expd_tL ΩBz) ∅ exdr_Utgt St4 M4 Θh S4'' M4
    (EVal (VLoc lc3)) exdr_E CHole (dc_sd lc3) (ΣB0 ∪ {[lc3]}) CBr AB0 NBz UBz AB0 ∅ expd_DL.
Proof.
  destruct (lem_preservation_dc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exdr_hyps exdr_step)
    as (_ & _ & _ & i & CF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpkg).
  exact Hpkg.
Qed.

(** lem:preservation-dc at the [Leaf] (complete application): [Θ' = Θ],
    [M' = M], [r' = Lc3^ρB], the resolution [⟨2⟩CF4] (unique), the append
    [S' = St4 · (ρB[2], Leaf)] at a fresh address, [DataStepOf], [A_o(R_x)]
    undefined, StoreWF and AllocWF at the post-state, the one-node
    T-Concrete-Loc derivation with its conclusion, and the package. *)
Example expd_leaf_package :
  exdr_Q ≠ ∅ ∧ exdr_E ≠ CHole ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh St4 M4 exdr_E expd_eL Θ' S' M' r' →
  Θ' = Θh ∧ M' = M4 ∧ r' = EVal (VLoc lc3) ∧ S' = S4'' ∧
  ∃ i CF, i = 2 ∧ CF = CF4 ∧ MRes DD Θh M4 lc3 (CMk i CF) ∧
    S4'' = snoc St4 (MkAddr ρB i) Leaf ∧ MkAddr ρB i ∉ Store.addrs St4 ∧
    DataStepOf DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) S4'' (dc_sd lc3) ∧
    (∀ R, R ∈ exdr_Q → AB0 !! R = None) ∧
    StoreWF DD Θh (ΣB0 ∪ {[lc3]}) CBr AB0 NBz UBz M4 S4'' ∧ AllocWF DD Θh S4'' M4 AB0 NBz ∧
    TValid DD [] expd_DL ∧ tconcl expd_DL = JExp expd_jL ∧
    ReductPackageAt DD [] bN tBleaf (MkEJ Θh GB0 ΩB0 expd_eL expd_tL ΩBz) ∅ exdr_Utgt St4 M4 Θh S4'' M4
      (EVal (VLoc lc3)) exdr_E CHole (dc_sd lc3) (ΣB0 ∪ {[lc3]}) CBr AB0 NBz UBz AB0 ∅ expd_DL.
Proof.
  split_and!; [exact exdr_Q_nonempty|discriminate|]. intros Θ' S' M' r' Hst.
  destruct (lem_preservation_dc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exdr_hyps Hst)
    as (-> & -> & -> & i & CF & Hres & Hu & HS & Hfr & Hsd & _ & _ & _ & HQ & Hswf & Halloc & HvD & _ & _ & Hpkg).
  pose proof (Hu _ M4_res_lc3) as Hi. change (cTree 2 1) with (CMk 2 CF4) in Hi. injection Hi as <- <-.
  assert (HS' : S' = S4'') by exact HS. subst S'.
  split_and!; [reflexivity|reflexivity|reflexivity|reflexivity|].
  exists 2, CF4. split_and!; [reflexivity|reflexivity|exact Hres|reflexivity|exact Hfr|exact Hsd|exact HQ|exact Hswf
    |exact Halloc|exact HvD|reflexivity|exact Hpkg].
Qed.

(** rp:pending's row at the [Leaf]: every [N] with [PendUp(PR_Data, D_step, N)]
    is [N_o] (the definition, read at [tconcl tBleaf]). *)
Lemma expd_pend_leaf N : PendUp DD PR_Data tBleaf N → N = NBz.
Proof.
  intros (j & Hj & HN).
  assert (Hj' : tconcl tBleaf = JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 expd_eL expd_tL ΩBz)) by reflexivity.
  rewrite Hj' in Hj. injection Hj as <-. exact HN.
Qed.

(** The package's items at the [Leaf] (complete application, read through
    [expd_items]). rp:settled against the target pair [(∅, {L_o^{R_o}})]
    (the root's output, not the [Leaf]'s own [(N_o, U_o)]); the surviving
    pending set [N'' = N_o = {L_o^{R_o}, L_o^ρB, Lc1^ρB}] is nonempty;
    rp:pending at the hole: [PendUp(PR_Data, tBleaf, N_o)], and [N_o] is
    the only set the row allows; rp:invariant and rp:grounded at the
    post-state, the latter at the whole reduct expression
    [let z = Lc3^ρB in eBw]; rp:local: the new [Σ''] and [U''] entry
    [Lc3^ρB] is the redex's own; rp:aenv agreement at the pending
    [L_o^{R_o}]'s position, observing [L_o^{R_o}]. *)
Example expd_leaf_read :
  Discharged NBz ∅ (exdr_Utgt ∪ ∅) ∧ lo0 ∈ NBz ∧ lout ∈ NBz ∧ lc1 ∈ NBz ∧ NBz ≠ ∅ ∧
  (NBz, UBz) ≠ ((∅ : LocSet), exdr_Utgt) ∧
  PendUp DD PR_Data tBleaf NBz ∧ (∀ N, PendUp DD PR_Data tBleaf N → N = NBz) ∧
  WfInv DD [] bN Θh (MkTyCtx ∅ (ΣB0 ∪ {[lc3]}) CBr) (MkAlCtx AB0 NBz UBz) M4 S4'' (EVal (VLoc lc3)) ∧
  Grounded (MkTyCtx ∅ (ΣB0 ∪ {[lc3]}) CBr) (MkAlCtx AB0 NBz UBz) M4 (ELet vzB expd_tL (EVal (VLoc lc3)) eBw) [] ∧
  ΣB0 ⊆ ΣB0 ∪ {[lc3]} ∧
  (lc3 ∉ ΣB0 ∧ lc3 ∉ UB0 ∧ LocLocal expd_eL [] [] lc3) ∧
  (∃ o, Observe DD Θh AB0 Ro [] o ∧ o = OLoc lo0).
Proof.
  destruct (expd_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ expd_leaf_pkg)
    as (_ & _ & Hset & Hgr & Hinv & Hsenv & Hag1 & _ & Hpend & _ & Hloc).
  destruct Hloc as (_ & HlΣ & _ & HlU & _).
  assert (Hlo : lo0 ∈ NBz) by (unfold NBz; set_solver).
  assert (Hs : lc3 ∉ ΣB0) by by_decide.
  assert (Hu : lc3 ∉ UB0) by by_decide.
  split_and!.
  - exact Hset.
  - exact Hlo.
  - unfold NBz; set_solver.
  - unfold NBz; set_solver.
  - intros HN. rewrite HN in Hlo. by apply not_elem_of_empty in Hlo.
  - intros Heq. assert (HN : NBz = ∅) by exact (f_equal fst Heq). rewrite HN in Hlo. by apply not_elem_of_empty in Hlo.
  - exact (Hpend tBleaf expd_DL expd_jL eq_refl eq_refl eq_refl).
  - exact expd_pend_leaf.
  - exact Hinv.
  - exact Hgr.
  - exact Hsenv.
  - exact Hs.
  - exact Hu.
  - exact (HlΣ lc3 ltac:(set_solver) Hs).
  - destruct (Hag1 pR0 (ex_intro _ lo0 (conj Hlo eq_refl))) as (o & Ho & _).
    exists o. split; [exact Ho|]. exact (Observe_functional _ _ _ _ _ Ho obs_lo0).
Qed.

(** rp:forward at the [Leaf], read at the one appended event [n = |St4| = 3],
    address [ρB[2]] (so the bound is [2]), for every kind of construction
    ancestor of the destination [Lc3^ρB]: (a) itself, [π₁ = ε],
    [M(Lc3^ρB) = ⟨2⟩(⟨1⟩)]; (b) the predecessor chain through [C]'s links:
    [Lc2^ρB] (the [after] link, [⟨1⟩(⟨1⟩)]), [Lc1^ρB] (then the
    [advanceTags] link, [⟨0⟩(⟨1⟩)]), [L_o^ρB] (then the [advanceField] link,
    the chain root, [⟨0⟩(⟨0⟩)]); (c) the proper-prefix ancestor [L_o^{R_o}]
    at [R_o.ε], [π₁ = (MkBox,1)], its resolution
    [M(L_o^{R_o}) = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)] and the projection
    [M(L_o^{R_o})↓(MkBox,1) = ⟨0⟩(⟨0⟩)]. Each bound is the hypothesis'
    conclusion at the given resolution. *)
Lemma expd_fw_leaf :
  WritesForward DD Θh CBr St4 S4'' M4 (Some lc3) →
  length St4 = 3 ∧ S4'' !! 3 = Some (MkAddr ρB 2, Leaf) ∧
  (ConstrAncestor CBr lc3 lc3 ∧ MRes DD Θh M4 lc3 (cTree 2 1) ∧
   ∀ c', proj (cTree 2 1) [] = Some c' → cur_idx c' ≤ 2) ∧
  (Pred CBr lc2 lc3 ∧ ConstrAncestor CBr lc2 lc3 ∧ MRes DD Θh M4 lc2 (cTree 1 1) ∧
   ∀ c', proj (cTree 1 1) [] = Some c' → cur_idx c' ≤ 2) ∧
  (Pred CBr lc1 lc2 ∧ ConstrAncestor CBr lc1 lc3 ∧ MRes DD Θh M4 lc1 (cTree 0 1) ∧
   ∀ c', proj (cTree 0 1) [] = Some c' → cur_idx c' ≤ 2) ∧
  (Pred CBr lout lc1 ∧ ConstrAncestor CBr lout lc3 ∧ MRes DD Θh M4 lout (cTree 0 0) ∧
   ∀ c', proj (cTree 0 0) [] = Some c' → cur_idx c' ≤ 2) ∧
  (ConstrAncestor CBr lo0 lc3 ∧ pos_path (loc_pos lc3) = pos_path (loc_pos lo0) ++ [κB1] ∧
   MRes DD Θh M4 lo0 (cBox 0 0 0 0) ∧ proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0) ∧
   ∀ c', proj (cBox 0 0 0 0) [κB1] = Some c' → cur_idx c' ≤ 2).
Proof.
  intros Hfw.
  assert (Hn : length St4 ≤ 3) by (cbn; lia).
  assert (Hev : S4'' !! 3 = Some (MkAddr ρB 2, Leaf)) by reflexivity.
  pose proof (Hfw 3 _ Hn Hev lc3 eq_refl) as H.
  assert (Hw2 : rtc (λ a b, Pred CBr b a) lc3 lc2) by (eapply rtc_l; [exact exdr_pred32|apply rtc_refl]).
  assert (Hw1 : rtc (λ a b, Pred CBr b a) lc3 lc1)
    by (eapply rtc_l; [exact exdr_pred32|]; eapply rtc_l; [exact exdr_pred21|apply rtc_refl]).
  assert (Ha3 : ConstrAncestor CBr lc3 lc3) by apply ConstrAncestor_refl.
  assert (Ha2 : ConstrAncestor CBr lc2 lc3) by exact (ConstrAncestor_chain CBr lc3 lc2 Hw2).
  assert (Ha1 : ConstrAncestor CBr lc1 lc3) by exact (ConstrAncestor_chain CBr lc3 lc1 Hw1).
  assert (Ha0 : ConstrAncestor CBr lout lc3) by exact (ConstrAncestor_chain CBr lc3 lout exdr_walk).
  assert (Hao : ConstrAncestor CBr lo0 lc3).
  { apply (ConstrAncestor_prefix CBr lc3 lout lo0 [κB1]); [exact exdr_walk|reflexivity|reflexivity|done|reflexivity]. }
  assert (B3 : ∀ c', proj (cTree 2 1) [] = Some c' → cur_idx c' ≤ 2)
    by (intros c' Hp; exact (H lc3 Ha3 (ex_intro _ _ M4_res_lc3) [] _ c' eq_refl M4_res_lc3 Hp)).
  assert (B2 : ∀ c', proj (cTree 1 1) [] = Some c' → cur_idx c' ≤ 2)
    by (intros c' Hp; exact (H lc2 Ha2 (ex_intro _ _ M4_res_lc2) [] _ c' eq_refl M4_res_lc2 Hp)).
  assert (B1 : ∀ c', proj (cTree 0 1) [] = Some c' → cur_idx c' ≤ 2)
    by (intros c' Hp; exact (H lc1 Ha1 (ex_intro _ _ M4_res_lc1) [] _ c' eq_refl M4_res_lc1 Hp)).
  assert (B0 : ∀ c', proj (cTree 0 0) [] = Some c' → cur_idx c' ≤ 2)
    by (intros c' Hp; exact (H lout Ha0 (ex_intro _ _ M4_res_lout) [] _ c' eq_refl M4_res_lout Hp)).
  assert (Bo : ∀ c', proj (cBox 0 0 0 0) [κB1] = Some c' → cur_idx c' ≤ 2)
    by (intros c' Hp; exact (H lo0 Hao (ex_intro _ _ M4_res_lo0) [κB1] _ c' eq_refl M4_res_lo0 Hp)).
  split_and!; try assumption; try reflexivity;
    first [exact exdr_pred32|exact exdr_pred21|exact exdr_pred10|exact M4_res_lc3|exact M4_res_lc2
          |exact M4_res_lc1|exact M4_res_lout|exact M4_res_lo0].
Qed.

(** rp:forward read from the package (complete application): the five
    bounds, [2 ≤ 2] (reflexive, tight), [1 ≤ 2], [0 ≤ 2], [0 ≤ 2] (chain),
    and the proper prefix [M(L_o^{R_o})↓(MkBox,1) = ⟨0⟩(⟨0⟩)], [0 ≤ 2]. *)
Example expd_leaf_forward :
  WritesForward DD Θh CBr St4 S4'' M4 (Some lc3) ∧
  (∃ c', proj (cTree 2 1) [] = Some c' ∧ c' = cTree 2 1 ∧ cur_idx c' ≤ 2) ∧
  (∃ c', proj (cTree 1 1) [] = Some c' ∧ c' = cTree 1 1 ∧ cur_idx c' ≤ 2) ∧
  (∃ c', proj (cTree 0 1) [] = Some c' ∧ c' = cTree 0 1 ∧ cur_idx c' ≤ 2) ∧
  (∃ c', proj (cTree 0 0) [] = Some c' ∧ c' = cTree 0 0 ∧ cur_idx c' ≤ 2) ∧
  (ConstrAncestor CBr lo0 lc3 ∧ ∃ c', proj (cBox 0 0 0 0) [κB1] = Some c' ∧ c' = cTree 0 0 ∧ cur_idx c' ≤ 2).
Proof.
  destruct (expd_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ expd_leaf_pkg)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hfw & _).
  destruct (expd_fw_leaf Hfw) as (_ & _ & (_ & _ & B3) & (_ & _ & _ & B2) & (_ & _ & _ & B1) & (_ & _ & _ & B0) &
    (Hao & _ & _ & _ & Bo)).
  split_and!; [exact Hfw| | | | |exact Hao|].
  - exists (cTree 2 1). split_and!; [reflexivity|reflexivity|exact (B3 _ eq_refl)].
  - exists (cTree 1 1). split_and!; [reflexivity|reflexivity|exact (B2 _ eq_refl)].
  - exists (cTree 0 1). split_and!; [reflexivity|reflexivity|exact (B1 _ eq_refl)].
  - exists (cTree 0 0). split_and!; [reflexivity|reflexivity|exact (B0 _ eq_refl)].
  - exists (cTree 0 0). split_and!; [reflexivity|reflexivity|exact (Bo _ eq_refl)].
Qed.

(** ** 2. A nonempty target-pending set, different from the constructor's outputs *)

(** [N_tgt = {L1x^{R_o}}]: disjoint from the input [N] (so the contract's
    rp:settled premise holds); [L1x^{R_o}] is the location the later
    [letloc] of [eBw] makes pending ([NBf1]). [U_tgt = {L_o^{R_o}}]. *)
Definition expd_Ntgt : LocSet := {[l1x]}.

(** The contract of [exdr_hyps] with [N_tgt := {L1x^{R_o}}]: every other
    field is [exdr_hyps]'s. *)
Theorem expd_hyps_tgt :
  PresHyps DD [] bN Θh St4 M4 exdr_E tBleaf exdr_Droot exdr_D0 exdr_Q [0] GB0 ΩB0 expd_eL expd_tL ΩBz expd_Ntgt exdr_Utgt.
Proof.
  assert (Hd : Discharged (ac_N ΩB0) expd_Ntgt exdr_Utgt).
  { split; [|intros l Hl; unfold exdr_Utgt in Hl; apply elem_of_singleton in Hl as ->; reflexivity].
    apply disjoint_intersection_L, disjoint_singleton_r. by_decide. }
  destruct exdr_hyps. constructor; first [exact Hd|assumption].
Qed.

(** lem:preservation-dc against [(N_tgt, U_tgt) = ({L1x^{R_o}}, {L_o^{R_o}})]
    (complete application): both target sets and the surviving pending set
    [N_o] nonempty, the pair different from the constructor's outputs
    [(N_o, U_o)], rp:settled [N_o ∩ N_tgt = ∅] and [U_tgt] at region roots. *)
Example expd_leaf_target :
  expd_Ntgt ≠ ∅ ∧ exdr_Utgt ≠ ∅ ∧ NBz ≠ ∅ ∧ (expd_Ntgt, exdr_Utgt) ≠ (NBz, UBz) ∧
  Discharged NBz expd_Ntgt (exdr_Utgt ∪ ∅) ∧ NBz ∩ expd_Ntgt = ∅ ∧ l1x ∉ NBz ∧
  PendUp DD PR_Data tBleaf NBz.
Proof.
  destruct (lem_preservation_dc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ expd_hyps_tgt exdr_step)
    as (_ & _ & _ & i & CF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpkg).
  destruct (expd_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg)
    as (_ & _ & Hset & _ & _ & _ & _ & _ & Hpend & _).
  assert (Hlo : lo0 ∈ NBz) by (unfold NBz; set_solver).
  assert (Hl1 : l1x ∈ expd_Ntgt) by (unfold expd_Ntgt; set_solver).
  assert (Hl1N : l1x ∉ NBz) by by_decide.
  split_and!.
  - intros HN. rewrite HN in Hl1. by apply not_elem_of_empty in Hl1.
  - unfold exdr_Utgt. intros HN. apply (not_elem_of_empty (C := LocSet) lo0). rewrite <-HN. set_solver.
  - intros HN. rewrite HN in Hlo. by apply not_elem_of_empty in Hlo.
  - intros Heq. assert (HN : expd_Ntgt = NBz) by exact (f_equal fst Heq). apply Hl1N. rewrite <-HN. exact Hl1.
  - exact Hset.
  - exact (proj1 Hset).
  - exact Hl1N.
  - exact (Hpend tBleaf expd_DL expd_jL eq_refl eq_refl eq_refl).
Qed.

(** ** 3. The mixed [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]] ([t8]): [Q = ∅], [D_root = D_step] *)

Lemma expd_static8 a : StaticOcc G8 Ω6 a → a ∈ [NAtom Lb; NAtom L1; NAtom L2; NAtom L3; NRegion Rb].
Proof.
  unfold StaticOcc, G8, Ω6. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold U6 in Hl. set_unfold in Hl.
    expd_or Hl; subst l; cbn in Ha; set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold Ch3, Ch2, Ch1 in Hl. map_cases Hl; cbn in Ha; set_solver.
  - destruct H as (R & s & HR & [->|Ho]).
    + apply lookup_singleton_Some in HR as [<- _]. set_solver.
    + apply lookup_singleton_Some in HR as [_ <-]. destruct Ho as (π & L & Hf & ->).
      apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold N4 in Hl. set_unfold in Hl.
    expd_or Hl; subst l; cbn in Ha; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold U6 in Hl. set_unfold in Hl.
    expd_or Hl; subst l; cbn in Ha; set_solver.
Qed.

Lemma expd_grounded8 : Grounded G8 Ω6 M8 e8 [].
Proof.
  intros a _ Ho. apply expd_static8 in Ho. rewrite !elem_of_app. left. apply elem_of_menv_names.
  repeat (apply elem_of_cons in Ho as [->|Ho];
    [first [exists (lr Lb), (cTree 0 0); split; [reflexivity|by_decide]
           |exists (lr L1), (cTree 0 1); split; [reflexivity|by_decide]
           |exists (lr L2), (cTree 1 1); split; [reflexivity|by_decide]
           |exists (lr L3), (cTree 4 2); split; [reflexivity|by_decide]]|]).
  by apply elem_of_nil in Ho.
Qed.

Lemma expd_frame8 b e R : af_occ (judg_frame G8 Ω6 None (Some e) St8 M8 [] (Some b)) R → R = Rb.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply expd_static8 in Hs.
    repeat (apply elem_of_cons in Hs as [Hs|Hs]; [first [discriminate Hs|by injection Hs as ->]|]).
    by apply elem_of_nil in Hs.
  - unfold St8 in Hs. cbn in Hs. set_unfold in Hs. expd_or Hs; first [by injection Hs as ->|by subst].
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (keys8 _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. reflexivity.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma expd_adq_e8 : ExprAdq DD Θh e8.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Rb → LocAdq DD Θh l).
  { intros l Hl. exists Tree. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold e8. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma expd_adequate8 : Adequate DD Θh (judg_frame G8 Ω6 None (Some e8) St8 M8 [] (Some bN)).
Proof.
  split_and!.
  - intros R HR. rewrite (expd_frame8 _ _ R HR). by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact expd_adq_e8.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold G8 in HR. cbn [tc_C] in HR.
    unfold cenv_starts in HR. apply elem_of_list_bind in HR as ([l le] & Hin & Hml).
    apply elem_of_map_to_list in Hml. unfold Ch3, Ch2, Ch1 in Hml. map_cases Hml; cbn in Hin; by apply elem_of_nil in Hin.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold G8 in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold Ch3, Ch2, Ch1 in Hl. map_cases Hl; cbn in Ht;
      first [by apply elem_of_nil in Ht
            |(apply elem_of_list_singleton in Ht as ->; exists Tree; split_and!; [reflexivity|by_decide|by_decide])].
  - intros R HR. rewrite (expd_frame8 _ _ R HR). exists Tree. split; [reflexivity|by_decide].
  - intros b [= <-]. by_decide.
Qed.

Lemma expd_wfinv8 : WfInv DD [] bN Θh G8 Ω6 M8 St8 e8.
Proof. split_and!; [exact wlog8|exact DD_wf|exact storewf8|exact expd_adequate8]. Qed.

Lemma expd_dis8 : DischargedOutright (MkEJ Θh G8 Ω6 e8 tT Ωf).
Proof. unfold DischargedOutright, Discharged. cbn [ej_in ej_out]. split; [unfold Ωf; simpl; set_solver|exact out_root_Ωf]. Qed.

Lemma expd_rooted8 : RootedAt DD [] bN M8 t8 t8 t8 ∅ [].
Proof.
  split_and!.
  - done.
  - reflexivity.
  - apply restriction_empty; [exact valid_t8|by eexists].
  - exists (MkEJ Θh G8 Ω6 e8 tT Ωf). split; [reflexivity|]. split; [exact expd_dis8|sb_ok].
Qed.

(** lem:preservation-lv's contract at [t8] itself: [D_root = D₀ = D_step],
    [Q = ∅], [p = ε], [E = □], bootstrap [(R, L, Tree)]; the target pair is
    the root's output [(∅, {L^R})]. Every field proved. *)
Theorem expd_hyps8 : PresHyps DD [] bN Θh St8 M8 CHole t8 t8 t8 ∅ [] G8 Ω6 e8 tT Ωf ∅ {[lr Lb]}.
Proof.
  constructor.
  - reflexivity.
  - exact valid_t8.
  - exact expd_wfinv8.
  - split; [set_solver|exact out_root_Ωf].
  - exact expd_grounded8.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - exact expd_rooted8.
  - exact valid_t8.
  - eexists _, _, _, _. split; [reflexivity|]. exact (AOfSort_const Θh Rb Tree L3 eq_refl).
  - exact cc_t8.
  - exact M8_wf.
Qed.

(** The actual D-DataConstructor step at [t8]'s redex: [M(L^R) = ⟨0⟩(⟨0⟩)]. *)
Lemma expd_step8 : BasicStep DD [] Θh St8 M8 CHole e8 Θh S8'' M8 (EVal (VLoc (lr Lb))).
Proof. exact (D_Data DD [] Θh St8 M8 CHole Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] 0 CF8 M8_res_Lb). Qed.

Definition expd_D8 : rtree TLabel := dc_tree Θh G8 Ωf (lr Lb) tT.

Lemma expd_node_pkg :
  ReductPackageAt DD [] bN t8 (MkEJ Θh G8 Ω6 e8 tT Ωf) ∅ {[lr Lb]} St8 M8 Θh S8'' M8 (EVal (VLoc (lr Lb))) CHole
    CHole (dc_sd (lr Lb)) (U6 ∪ {[lr Lb]}) Ch3 (Ac Lb) ∅ {[lr Lb]} (Ac Lb) ∅ expd_D8.
Proof.
  destruct (lem_preservation_dc DD [] bN Θh St8 M8 CHole t8 t8 t8 ∅ [] G8 Ω6 Node (lr Lb)
    [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf ∅ {[lr Lb]} Θh S8'' M8 (EVal (VLoc (lr Lb))) expd_hyps8 expd_step8)
    as (_ & _ & _ & i & CF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpkg).
  exact Hpkg.
Qed.

(** lem:preservation-dc at the mixed [Node] (complete application): the
    resolution [⟨0⟩CF8] (unique), [S' = St8 · (R[0], Node)], StoreWF and
    AllocWF at the post-state [(U6 ∪ {L^R}, Ch3, Ac L, ∅, {L^R})], the
    reduct's derivation, and the package at the named components. *)
Example expd_node_package :
  ∀ Θ' S' M' r', BasicStep DD [] Θh St8 M8 CHole e8 Θ' S' M' r' →
  Θ' = Θh ∧ M' = M8 ∧ r' = EVal (VLoc (lr Lb)) ∧ S' = S8'' ∧
  ∃ i CF, i = 0 ∧ CF = CF8 ∧ MRes DD Θh M8 (lr Lb) (CMk i CF) ∧ S8'' = snoc St8 (MkAddr pR i) Node ∧
    MkAddr pR i ∉ Store.addrs St8 ∧ DataStepOf DD Θh St8 M8 e8 (EVal (VLoc (lr Lb))) S8'' (dc_sd (lr Lb)) ∧
    StoreWF DD Θh (U6 ∪ {[lr Lb]}) Ch3 (Ac Lb) ∅ {[lr Lb]} M8 S8'' ∧ AllocWF DD Θh S8'' M8 (Ac Lb) ∅ ∧
    TValid DD [] expd_D8 ∧
    ReductPackageAt DD [] bN t8 (MkEJ Θh G8 Ω6 e8 tT Ωf) ∅ {[lr Lb]} St8 M8 Θh S8'' M8 (EVal (VLoc (lr Lb))) CHole
      CHole (dc_sd (lr Lb)) (U6 ∪ {[lr Lb]}) Ch3 (Ac Lb) ∅ {[lr Lb]} (Ac Lb) ∅ expd_D8.
Proof.
  intros Θ' S' M' r' Hst.
  destruct (lem_preservation_dc DD [] bN Θh St8 M8 CHole t8 t8 t8 ∅ [] G8 Ω6 Node (lr Lb)
    [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT Ωf ∅ {[lr Lb]} Θ' S' M' r' expd_hyps8 Hst)
    as (-> & -> & -> & i & CF & Hres & Hu & HS & Hfr & Hsd & _ & _ & _ & _ & Hswf & Halloc & HvD & _ & _ & Hpkg).
  pose proof (Hu _ M8_res_Lb) as Hi. change (cTree 0 0) with (CMk 0 CF8) in Hi. injection Hi as <- <-.
  assert (HS' : S' = S8'') by exact HS. subst S'.
  split_and!; [reflexivity|reflexivity|reflexivity|reflexivity|].
  exists 0, CF8. split_and!; [reflexivity|reflexivity|exact Hres|reflexivity|exact Hfr|exact Hsd|exact Hswf
    |exact Halloc|exact HvD|exact Hpkg].
Qed.

(** The allocation override at the [Node] changes observations, read from
    the package (complete application, through [expd_items]). The input
    [A = Ac L3] observes [L3^R] at [R.ε] and [L3^{R.(Node,1)}] at
    [R.(Node,1)]; the package's [A'' = A''' = A_o = Ac L] observes [L^R] and
    [L^{R.(Node,1)}] there. rp:local's loc:aenv clause, at each changed
    position: the region [R] and the new atom [L] are the redex's own.
    rp:local's loc:sets: the new [Σ''] entry [L^R] (not in [Σ = U6]) is
    the redex's. rp:aenv agreement at the root of the input key [R]:
    both observe [L^R]. rp:pending: [N'' = N_o = ∅]. rp:settled against
    [(∅, {L^R})]. rp:forward at the appended event [n = |St8| = 6],
    address [R[0]]: the destination is a region root, its reflexive
    ancestor bound is [M(L^R) = ⟨0⟩(⟨0⟩)], [0 ≤ 0] (tight). *)
Example expd_node_override :
  ObsAt DD Θh (Ac L3) pR (OLoc (lr L3)) ∧ ObsAt DD Θh (Ac L3) pRN (OLoc L3N) ∧
  ObsAt DD Θh (Ac Lb) pR (OLoc (lr Lb)) ∧ ObsAt DD Θh (Ac Lb) pRN (OLoc lf) ∧
  lr L3 ≠ lr Lb ∧ L3N ≠ lf ∧
  (RegionLocal e8 [] Rb ∧ AtomLocal e8 [] Lb) ∧
  (RegionLocal (EData Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)]) [] (pos_region pRN) ∧
   AtomLocal (EData Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)]) [] (loc_atom lf)) ∧
  lr Lb ∉ U6 ∧ LocLocal e8 [] [] (lr Lb) ∧
  (∃ o, Observe DD Θh (Ac Lb) Rb [] o ∧ o = OLoc (lr Lb)) ∧
  PendUp DD PR_Data t8 ∅ ∧ Discharged ∅ ∅ ({[lr Lb]} ∪ ∅) ∧
  WfInv DD [] bN Θh (MkTyCtx ∅ (U6 ∪ {[lr Lb]}) Ch3) (MkAlCtx (Ac Lb) ∅ {[lr Lb]}) M8 S8'' (EVal (VLoc (lr Lb))) ∧
  S8'' !! 6 = Some (MkAddr pR 0, Node) ∧
  (ConstrAncestor Ch3 (lr Lb) (lr Lb) ∧ ∀ c', proj (cTree 0 0) [] = Some c' → cur_idx c' ≤ 0).
Proof.
  destruct (expd_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ expd_node_pkg)
    as (_ & _ & Hset & _ & Hinv & _ & _ & Hag2 & Hpend & Hfw & Hloc).
  destruct Hloc as (_ & HlΣ & _ & _ & _ & _ & HlA & _).
  assert (O3 : ObsAt DD Θh (Ac L3) pR (OLoc (lr L3))) by (unfold ObsAt; apply observe_spec; reflexivity).
  assert (O3N : ObsAt DD Θh (Ac L3) pRN (OLoc L3N)) by (unfold ObsAt; apply observe_spec; reflexivity).
  assert (Ob : ObsAt DD Θh (Ac Lb) pR (OLoc (lr Lb))) by (unfold ObsAt; apply observe_spec; reflexivity).
  assert (ObN : ObsAt DD Θh (Ac Lb) pRN (OLoc lf)) by (unfold ObsAt; apply observe_spec; reflexivity).
  assert (Hne : lr Lb ≠ lr L3) by discriminate.
  assert (HneN : lf ≠ L3N) by discriminate.
  assert (HnU : lr Lb ∉ U6) by by_decide.
  assert (Hn : length St8 ≤ 6) by (cbn; lia).
  assert (Hev : S8'' !! 6 = Some (MkAddr pR 0, Node)) by reflexivity.
  split_and!.
  - exact O3.
  - exact O3N.
  - exact Ob.
  - exact ObN.
  - discriminate.
  - discriminate.
  - exact (proj1 (HlA pR (lr Lb) (lr L3) Ob O3 Hne)).
  - exact (proj2 (HlA pR (lr Lb) (lr L3) Ob O3 Hne)).
  - exact (proj1 (HlA pRN lf L3N ObN O3N HneN)).
  - exact (proj2 (HlA pRN lf L3N ObN O3N HneN)).
  - exact HnU.
  - exact (HlΣ (lr Lb) ltac:(set_solver) HnU).
  - destruct (Hag2 Rb ltac:(by eexists)) as (o & Ho & _). exists o. split; [exact Ho|].
    exact (Observe_functional _ _ _ _ _ Ho Ob).
  - exact (Hpend t8 expd_D8 _ eq_refl eq_refl eq_refl).
  - exact Hset.
  - exact Hinv.
  - exact Hev.
  - apply ConstrAncestor_refl.
  - intros c' Hp. exact (Hfw 6 _ Hn Hev (lr Lb) eq_refl (lr Lb) (ConstrAncestor_refl Ch3 (lr Lb))
      (ex_intro _ _ M8_res_Lb) [] _ c' eq_refl M8_res_Lb Hp).
Qed.

(** The [Node] as a configuration (complete application of
    [dc_package_cfg]): [⊢ ⟨Θh; St8; M8; e8⟩ : Tree] at the witness [t8]
    with the bootstrap binding [(R, L, Tree)]; the whole reduct expression
    [L^R] is adequate. *)
Lemma expd_cfg8 : CfgWFAt DD [] bN Θh St8 M8 e8 Tree t8 G8 Ω6 (lr Lb) Ωf.
Proof.
  unfold CfgWFAt. split_and!.
  - reflexivity.
  - exact valid_t8.
  - reflexivity.
  - exact expd_dis8.
  - sb_ok.
  - exact expd_grounded8.
  - exact expd_wfinv8.
  - eexists. exact M8_res_Lb.
  - split_and!; [exact M8_keys|exact M8_unique|exact (AOfSort_const Θh Rb Tree L3 eq_refl)
      |exact (AOfSort_const Θh Rb Tree Lb eq_refl)].
Qed.

Example expd_node_cfg :
  CfgWF DD [] bN Θh St8 M8 (fill CHole e8) Tree ∧ ExprAdq DD Θh (EVal (VLoc (lr Lb))) ∧
  ∃ i CF, i = 0 ∧ CF = CF8 ∧ MRes DD Θh M8 (lr Lb) (CMk i CF) ∧ S8'' = snoc St8 (MkAddr pR i) Node.
Proof.
  assert (Hcfg : CfgWF DD [] bN Θh St8 M8 (fill CHole e8) Tree).
  { split; [exact DD_wf|]. split; [intros fd Hfd; by apply elem_of_nil in Hfd|]. eexists _, _, _, _, _. exact expd_cfg8. }
  destruct (dc_package_cfg DD [] bN Θh St8 M8 CHole Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] Tree Θh S8'' M8
    (EVal (VLoc (lr Lb))) Hcfg expd_step8)
    as (_ & _ & _ & Hadq & _ & t & G & Ω & lroot & Ω' & Dstep & Ω0 & τ & Ωc & i & CF & _ & _ & _ & _ & Hres & HS & _).
  pose proof (MRes_functional _ _ _ _ M8_unique Hres M8_res_Lb) as Hi. change (cTree 0 0) with (CMk 0 CF8) in Hi.
  injection Hi as -> ->.
  split_and!; [exact Hcfg|exact Hadq|]. exists 0, CF8. split_and!; [reflexivity|reflexivity|exact Hres|exact HS].
Qed.

(** ** 4. The focused form and the configuration corollary at the [Leaf] *)

(** [dc_focus] at [exdr_hyps] (complete application): the focused reduct
    node at the hole derives [Lc3^ρB], its input pending set [N''] is
    [D_step]'s row [PendUp(PR_Data)], i.e. [N_o = NBz]. *)
Example expd_focus :
  DataStepOf DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) S4'' (dc_sd lc3) ∧
  ∃ N'' D'' jB'', TValid DD [] D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = EVal (VLoc lc3) ∧
    ac_N (ej_in jB'') = N'' ∧ PendUp DD PR_Data tBleaf N'' ∧ N'' = NBz.
Proof.
  destruct (dc_focus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exdr_hyps exdr_step)
    as (Hsd & N'' & D'' & jB'' & Hv & Hc & He & HN & HP).
  split; [exact Hsd|]. exists N'', D'', jB''. split_and!; try assumption. exact (expd_pend_leaf N'' HP).
Qed.

Lemma expd_cfgwf : CfgWF DD [] exdr_bO Θh St4 M4 (fill exdr_E expd_eL) Box.
Proof.
  split; [exact DD_wf|]. split; [intros fd Hfd; by apply elem_of_nil in Hfd|]. eexists _, _, _, _, _. exact exdr_cfg.
Qed.

(** [dc_package_cfg] at [exdr_cfg]'s configuration (complete application):
    the whole reduct expression [let z = Lc3^ρB in eBw] is adequate; some
    witness, its node at [ctx_addr E = [0]] rooted with [Q = ∅], the
    post-state StoreWF and the package against the witness's outputs;
    [i = 2], [CF = CF4] pinned, [S' = St4 · (ρB[2], Leaf)]. *)
Example expd_cfg_package :
  fill exdr_E (EVal (VLoc lc3)) = ELet vzB expd_tL (EVal (VLoc lc3)) eBw ∧
  ExprAdq DD Θh (ELet vzB expd_tL (EVal (VLoc lc3)) eBw) ∧
  (∃ i CF, i = 2 ∧ CF = CF4 ∧ MRes DD Θh M4 lc3 (CMk i CF) ∧ S4'' = snoc St4 (MkAddr ρB i) Leaf) ∧
  ∃ t G Ω lroot Ω' Dstep Ω0 τ Ωc,
    CfgWFAt DD [] exdr_bO Θh St4 M4 (fill exdr_E expd_eL) Box t G Ω lroot Ω' ∧
    subtree_at t [0] = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD [] exdr_bO M4 Dstep t Dstep ∅ [0] ∧
    DataStepOf DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) S4'' (dc_sd lc3) ∧
    StoreWF DD Θh (tc_S G ∪ {[lc3]}) (tc_C G) (ac_A Ωc) (ac_N Ωc) (ac_U Ωc) M4 S4'' ∧
    ReductPackageAt DD [] exdr_bO Dstep (MkEJ Θh G Ω0 expd_eL τ Ωc) (ac_N Ω') (ac_U Ω') St4 M4 Θh S4'' M4
      (EVal (VLoc lc3)) exdr_E CHole (dc_sd lc3) (tc_S G ∪ {[lc3]}) (tc_C G) (ac_A Ωc) (ac_N Ωc) (ac_U Ωc)
      (ac_A Ωc) ∅ (dc_tree Θh G Ωc lc3 τ).
Proof.
  destruct (dc_package_cfg DD [] exdr_bO Θh St4 M4 exdr_E Leaf lc3 [] Box Θh S4'' M4 (EVal (VLoc lc3)) expd_cfgwf
    exdr_step)
    as (_ & _ & _ & Hadq & _ & t & G & Ω & lroot & Ω' & Dstep & Ω0 & τ & Ωc & i & CF & Hw & Hs & HΩ & Hroot & Hres & HS
      & Hsd & Hswf & Hpkg).
  pose proof (MRes_functional _ _ _ _ M4_unique Hres M4_res_lc3) as Hi. change (cTree 2 1) with (CMk 2 CF4) in Hi.
  injection Hi as -> ->.
  split_and!; [reflexivity|exact Hadq| |].
  - exists 2, CF4. split_and!; [reflexivity|reflexivity|exact Hres|exact HS].
  - exists t, G, Ω, lroot, Ω', Dstep, Ω0, τ, Ωc. split_and!; assumption.
Qed.

(** The existential package at [Q = ∅] ([exdr_hyps0], complete application
    of [lem_preservation_dc_package]). *)
Example expd_package_exists :
  DataStepOf DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) S4'' (dc_sd lc3) ∧
  ReductPackage DD [] bN tBleaf (MkEJ Θh GB0 ΩB0 expd_eL expd_tL ΩBz) ∅ exdr_Utgt St4 M4 Θh S4'' M4
    (EVal (VLoc lc3)) exdr_E CHole (dc_sd lc3).
Proof. exact (lem_preservation_dc_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exdr_hyps0 exdr_step). Qed.

(** ** 5. The step determines its data ([DataStepOf_step], [DataStepOf_unique]) *)

(** At the [Leaf] (complete applications): the reading [DataStepOf_step]
    returns at [exdr_step], and any other reading of the same contraction
    (here the hand-built one at [i = 2], [CF4]), agree on the data and the
    store. *)
Example expd_unique_leaf :
  DataStepOf DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) S4'' (dc_sd lc3) ∧
  DataStepOf DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) (snoc St4 (MkAddr ρB 2) Leaf) (dc_sd lc3) ∧
  ∀ S1 sd1, DataStepOf DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) S1 sd1 → sd1 = dc_sd lc3 ∧ S1 = S4''.
Proof.
  destruct (DataStepOf_step DD [] Θh St4 M4 exdr_E Leaf lc3 [] Θh S4'' M4 (EVal (VLoc lc3)) exdr_step)
    as (_ & _ & Hsd).
  assert (Hhand : DataStepOf DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) (snoc St4 (MkAddr ρB 2) Leaf) (dc_sd lc3)).
  { exists Leaf, lc3, [], 2, CF4. split_and!; [reflexivity|exact M4_res_lc3|reflexivity|reflexivity|reflexivity]. }
  split_and!; [exact Hsd|exact Hhand|]. intros S1 sd1 H1.
  exact (DataStepOf_unique DD Θh St4 M4 expd_eL (EVal (VLoc lc3)) S1 S4'' sd1 (dc_sd lc3) M4_unique H1 Hsd).
Qed.

(** At the [Node] (complete applications). *)
Example expd_unique_node :
  ∀ S1 sd1, DataStepOf DD Θh St8 M8 e8 (EVal (VLoc (lr Lb))) S1 sd1 → sd1 = dc_sd (lr Lb) ∧ S1 = S8''.
Proof.
  destruct (DataStepOf_step DD [] Θh St8 M8 CHole Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] Θh S8'' M8
    (EVal (VLoc (lr Lb))) expd_step8) as (_ & _ & Hsd).
  intros S1 sd1 H1.
  exact (DataStepOf_unique DD Θh St8 M8 e8 (EVal (VLoc (lr Lb))) S1 S8'' sd1 (dc_sd (lr Lb)) M8_unique H1 Hsd).
Qed.
