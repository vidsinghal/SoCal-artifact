(** * lem:writeonce-datacon and lem:cover-datacon: examples

    Three T-DataConstructor instances, each the root of an actual one-node
    valid derivation, with an actual store and location map at its input on
    which all fourteen clauses of [StoreWF] are proved (in the example files
    named below), the write log at the allocated positions, [MWF] and
    [⊢data] ([DD_wf]). Labels: "complete theorem application" means the
    exported source wrappers [lem_writeonce_datacon] and [lem_cover_datacon]
    applied with every hypothesis discharged and the conclusion read off;
    "complete core application" means [lem_writeonce_datacon_core] and
    [lem_cover_datacon_core] applied with every hypothesis discharged (the
    store clauses taken from the same [StoreWF] proof); "component lemma"
    means a section theorem of [Results.CoverDatacon] ([cov_dest_vwf],
    [cov_dest_reads], [cov_dest_nullary]) or of [Results.DCStep]
    ([dc_consumed_not_U']) applied at the instance with every hypothesis
    discharged. There is no predicate-only check.

    Reading. Each wrapper derives the destination's resolution [⟨i⟩ CF];
    it is pinned by resolution functionality. Item 2's bracket is read at a
    concrete cell through [excd_brk], which names the witness (member,
    path, bounds); the [excd_*_only] lemmas show the witness is the stated
    one by enumerating [U'], solving the position equation for the path and
    pinning [M(lu)] and [EndOf(lu)] by functionality. Those lemmas, the
    consumed members' read sets over [S] and the set memberships are
    computed facts of the concrete state, not theorem outputs; the bracket's
    existence, the write status of the pending members' cells, the consumed
    members' absence from [U'] and the destination's traversal and read set
    are the theorems'. The [excd_*_read] lemmas take
    a conclusion as hypothesis, so wrapper and core feed the same reading.

    1. The nullary [Leaf Lc3^ρ] at the nonempty prefix [ρ = R_o.(MkBox,1)]:
       [tBleaf] ([Examples.ClaimDescends], the [[0]] of [tBz]) at its own
       input, store [St4], map [M4], [storewf4] ([Examples.ClaimBelowWrapper]);
       [i = 2], [S⁺ = St4 · (ρ[2], Leaf)], [K_J = ∅].
       - [excd_leaf_writeonce] (complete theorem application): the surviving
         pending set [N' = {L_o^{R_o}, L_o^ρ, Lc1^ρ}] is nonempty; [Lc1^ρ], at
         the destination's own position, resolves to [⟨0⟩(⟨1⟩)], and its
         cell [ρ[0]] is outside [addrs S⁺]; so is [L_o^{R_o}]'s [R_o[0]].
       - [excd_leaf_cover] (complete theorem application): the appended cell
         [ρ[2]] is bracketed only by the destination, at [ε], [2 ≤ 2 < 3];
         the retained consumables [L_o^{ρ.(Node,1)}] (positioned below the
         destination but outside the new value: the [Leaf]'s own [(Node,1)]
         interval [[1, 1)] is empty) and [Lc2^ρ] (at the destination's
         position) are not in [K_J], stay in [U'], and are the only brackets
         of their own cells [ρ.(Node,1)[0]] ([[0, 1)]) and [ρ[1]] ([[1, 2)]).
       - [excd_leaf_cores] (complete core application): the same readings.
       - [excd_leaf_dest] (component lemmas): the traversal [⟨2⟩(⟨1⟩) ⊢ Tree
         ⇒ ⟨3⟩(⟨1⟩)] over [S⁺], none from [⟨2⟩(⟨1⟩)] over [St4]; the end is
         [tagNext(M(Lc3^ρ))], the read set [{ρ[2]}].
    2. [MkBox L_o^{R_o} [L_o^ρ; L_o^{R_o.(MkBox,2)}]], two factored fields:
       [tK], store [St5], map [M5], [storewf5]
       ([Examples.ConstructorClaimBelow]); [i = 0],
       [K_J = {L_o^ρ, L_o^{R_o.(MkBox,2)}} = U], [U' = {L_o^{R_o}}], [N' = ∅].
       - [excd_box_wrappers] (complete theorem applications): the writeonce
         conclusion is vacuous here; [R_o[0]] is bracketed by the
         destination at [ε] ([[0, 1)]); both consumed fields are absent from
         [U'] ([dc_consumed_not_U']) while their old cells [ρ[0]] and
         [R_o.(MkBox,2)[0]], read by them over [S], are bracketed by the
         destination at [(MkBox,1)] and [(MkBox,2)] ([[0, 1)] each).
       - [excd_box_cores] (complete core application): the same readings.
       - [excd_box_dest] (component lemmas): [⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩) ⊢ Box ⇒
         ⟨1⟩(⟨1⟩(⟨0⟩), ⟨1⟩)] over [S⁺], none over [St5]; the read set is
         [{R_o[0], ρ[0], R_o.(MkBox,2)[0]}].
    3. [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]], mixed ([m = 1], [p = 2]), the
       self-recursive child [L2^R] itself a written [Node]: [t8], store [St8],
       map [M8], [storewf8] ([Examples.ConstructorClaimBelow]); [i = 0],
       [K_J = U], [U' = {L^R}], [N' = ∅].
       - [excd_node_wrappers] (complete theorem applications): [R[0]] at [ε]
         ([[0, 5)]); the three consumed members are absent from [U'] while
         their cells, read by them over [S], are bracketed by the
         destination: the payload's [R.(Node,1)[0]] and the nested [Node]'s
         payload [R.(Node,1)[1]] at [(Node,1)] ([[0, 2)]), the nested
         [Node]'s leaf [R[2]] and [L3^R]'s [R[4]] at [ε] ([[0, 5)]).
       - [excd_node_cores] (complete core application): the same readings.
       - [excd_node_dest] (component lemmas): [⟨0⟩(⟨0⟩) ⊢ Tree ⇒ ⟨5⟩(⟨2⟩)]
         over [S⁺], none over [St8]; the read set is every cell of [S⁺].

    Gaps. A nonempty [N'] and a retained consumable outside the new value
    occur only at the nullary [Leaf]: at [tK] and [t8] the constructor
    consumes all of [U] and leaves [N' = ∅], so writeonce's conclusion is
    vacuous there. A factored member's cell at a composite path
    [(K,j).π''] with [π''] nonempty is not reached ([St5]'s [Tree] field is
    a [Leaf], with no cell at [ρ.(Node,1)]); the nonempty-[π''] bracket is
    reached for a self-recursive member only ([R.(Node,1)[1]] at [t8]).
    [cov_dest_children] is not applied here ([Examples.ChainWalk] names the
    chain-walk tree's children). No constructor here has [p = 1], and none is
    purely self-recursive ([m = 0], [p > 0]); [cov_reads_m0] is not applied.
    [FD] is empty throughout. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.Dynamic Results.ChainWalk
  Results.DCStep Results.WriteOnceDatacon Results.CoverDatacon
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow.

Notation tleaf := Examples.Traversal.leaf.
Notation tmkp := Examples.Traversal.mkp.
Notation tnode := Examples.Traversal.node.

(** ** The bracket at a named witness *)

(** [cov_Bracketed] with its member [lu], path [π'] and bounds [k1], [k2]
    named. *)
Definition excd_brk (S : Store) (M : MEnv) (U : LocSet) (lu : Loc) (π' : Path) (ρ : Pos) (n k1 k2 : nat) : Prop :=
  ∃ τ c ce, lu ∈ U ∧ TyAt DD Θh (loc_pos lu) τ ∧ PathOf DD τ π' ∧ ρ = Below (loc_pos lu) π' ∧
    MRes DD Θh M lu c ∧ EndOf DD Θh S M lu ce ∧ root_at c π' = Some k1 ∧ root_at ce π' = Some k2 ∧ k1 ≤ n < k2.

Lemma excd_brk_of S M U ρ n : cov_Bracketed DD Θh S M U ρ n → ∃ lu π' k1 k2, excd_brk S M U lu π' ρ n k1 k2.
Proof. intros (lu & π' & τ & c & ce & k1 & k2 & H). exists lu, π', k1, k2, τ, c, ce. exact H. Qed.

(** Identify a bracket's witness: enumerate [U'], solve the position
    equation for [π'], resolve the member ([res]), read [k1], discard what
    [n] contradicts, read the end ([ends]) and [k2]. *)
Ltac excd_id unf res ends :=
  let τ := fresh "τ" in let c := fresh "c" in let ce := fresh "ce" in
  let HU := fresh "HU" in let Hρ := fresh "Hρ" in let Hc := fresh "Hc" in let Hce := fresh "Hce" in
  let Hk1 := fresh "Hk1" in let Hk2 := fresh "Hk2" in let Hlt := fresh "Hlt" in
  intros (τ & c & ce & HU & _ & _ & Hρ & Hc & Hce & Hk1 & Hk2 & Hlt);
  unf HU; set_unfold in HU; repeat destruct HU as [HU|HU]; subst;
  unfold Below, pos_extend in Hρ; simpl in Hρ; simplify_eq Hρ; intros; subst;
  res Hc; unfold root_at in Hk1; simpl in Hk1; injection Hk1 as <-; try lia;
  ends Hce; unfold root_at in Hk2; simpl in Hk2; injection Hk2 as <-; try lia; split_and!; reflexivity.

(** ** 1. The nullary [Leaf Lc3^ρ] at [ρ = R_o.(MkBox,1)] *)

Lemma excd_rule4 :
  Rule_Data DD [] [] [] (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 (EData Leaf lc3 []) (MkLTy Tree lc3) ΩBz).
Proof. pose proof valid_tBleaf as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr. Qed.

Lemma excd_end4_lc3 : EndOf DD Θh S4'' M4 lc3 (cTree 3 1).
Proof. exists (cTree 2 1), Tree. split_and!; [exact M4_res_lc3|tyat|exact leaf4_vwf]. Qed.

Lemma excd_end4_lc2 : EndOf DD Θh S4'' M4 lc2 (cTree 2 1).
Proof.
  exists (cTree 1 1), Tree. split_and!; [exact M4_res_lc2|tyat|]. apply VWF_iff_tree. exists (tleaf ρB 1 1).
  split; [apply leaf_valid; tagat|reflexivity].
Qed.

Lemma excd_end4_loutN : EndOf DD Θh S4'' M4 loutN (cP 1).
Proof.
  exists (cP 0), P. split_and!; [exact M4_res_loutN|tyat|]. apply VWF_iff_tree. exists (tmkp (MkPos Ro [κB1; κN1]) 0).
  split; [apply mkp_valid; tagat|reflexivity].
Qed.

Lemma excd_end4_lpB : EndOf DD Θh S4'' M4 lpB (cP 1).
Proof.
  exists (cP 0), P. split_and!; [exact M4_res_lpB|tyat|]. apply VWF_iff_tree. exists (tmkp (MkPos Ro [κB2]) 0).
  split; [apply mkp_valid; tagat|reflexivity].
Qed.

Ltac unf4 HU := unfold UBz in HU.
Ltac res4 Hc := first
  [ pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3) as ->
  | pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc2) as ->
  | pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_loutN) as ->
  | pose proof (MRes_functional _ _ _ _ M4_unique Hc M4_res_lpB) as -> ].
Ltac ends4 Hce := first
  [ pose proof (EndOf_functional _ _ _ _ _ DD_wf M4_unique Hce excd_end4_lc3) as ->
  | pose proof (EndOf_functional _ _ _ _ _ DD_wf M4_unique Hce excd_end4_lc2) as ->
  | pose proof (EndOf_functional _ _ _ _ _ DD_wf M4_unique Hce excd_end4_loutN) as ->
  | pose proof (EndOf_functional _ _ _ _ _ DD_wf M4_unique Hce excd_end4_lpB) as -> ].

(** The appended cell [ρ[2]]: only the destination, at [ε], [2 ≤ 2 < 3];
    [Lc2^ρ], at the same position, ends at [2]. *)
Lemma excd_leaf_root_only lu π' k1 k2 :
  excd_brk S4'' M4 UBz lu π' ρB 2 k1 k2 → lu = lc3 ∧ π' = [] ∧ k1 = 2 ∧ k2 = 3.
Proof. excd_id unf4 res4 ends4. Qed.

(** The cell [R_o.(MkBox,1).(Node,1)[0]], below the destination's position:
    only [L_o^{ρ.(Node,1)}] at [ε]; the destination's own [(Node,1)]
    interval [[1, 1)] is empty. *)
Lemma excd_leaf_loutN_only lu π' k1 k2 :
  excd_brk S4'' M4 UBz lu π' (MkPos Ro [κB1; κN1]) 0 k1 k2 → lu = loutN ∧ π' = [] ∧ k1 = 0 ∧ k2 = 1.
Proof. excd_id unf4 res4 ends4. Qed.

(** The cell [ρ[1]], at the destination's position: only [Lc2^ρ]. *)
Lemma excd_leaf_lc2_only lu π' k1 k2 :
  excd_brk S4'' M4 UBz lu π' ρB 1 k1 k2 → lu = lc2 ∧ π' = [] ∧ k1 = 1 ∧ k2 = 2.
Proof. excd_id unf4 res4 ends4. Qed.

(** lem:cover-datacon's item 2 read at three cells. *)
Lemma excd_leaf_read :
  (∀ ρ' n, MkAddr ρ' n ∈ Store.addrs S4'' → cov_Bracketed DD Θh S4'' M4 UBz ρ' n) →
  excd_brk S4'' M4 UBz lc3 [] ρB 2 2 3 ∧ excd_brk S4'' M4 UBz loutN [] (MkPos Ro [κB1; κN1]) 0 0 1 ∧
  excd_brk S4'' M4 UBz lc2 [] ρB 1 1 2.
Proof.
  intros Hall. split_and!.
  - destruct (excd_brk_of _ _ _ _ _ (Hall ρB 2 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_leaf_root_only in Hb' as (-> & -> & -> & ->). exact Hb.
  - destruct (excd_brk_of _ _ _ _ _ (Hall (MkPos Ro [κB1; κN1]) 0 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_leaf_loutN_only in Hb' as (-> & -> & -> & ->). exact Hb.
  - destruct (excd_brk_of _ _ _ _ _ (Hall ρB 1 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_leaf_lc2_only in Hb' as (-> & -> & -> & ->). exact Hb.
Qed.

(** lem:writeonce-datacon's conclusion read at two surviving pending
    members: [Lc1^ρ], at the destination's own position, resolves to
    [ρ[0]]; [L_o^{R_o}] to [R_o[0]]. *)
Lemma excd_leaf_wo_read :
  (∀ x, x ∈ NBz → ∃ c, MRes DD Θh M4 x c ∧ MkAddr (loc_pos x) (cur_idx c) ∉ Store.addrs S4'') →
  MkAddr ρB 0 ∉ Store.addrs S4'' ∧ MkAddr (MkPos Ro []) 0 ∉ Store.addrs S4''.
Proof.
  intros H. split.
  - destruct (H lc1 ltac:(unfold NBz; set_solver)) as (c & Hc & Hn).
    rewrite (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc1) in Hn. exact Hn.
  - destruct (H lo0 ltac:(unfold NBz; set_solver)) as (c & Hc & Hn).
    rewrite (MRes_functional _ _ _ _ M4_unique Hc M4_res_lo0) in Hn. exact Hn.
Qed.

Lemma excd_leaf_notKJ x : ¬ dc_consumed Leaf lc3 0 [] x.
Proof. intros [(jj & H1 & H2 & _)|(a & Ha & _)]; [lia|by apply not_elem_of_nil in Ha]. Qed.

(** lem:writeonce-datacon at [tBleaf] (complete theorem application). *)
Example excd_leaf_writeonce :
  MRes DD Θh M4 lc3 (cTree 2 1) ∧
  (∀ x, x ∈ NBz → ∃ c, MRes DD Θh M4 x c ∧ MkAddr (loc_pos x) (cur_idx c) ∉ Store.addrs S4'') ∧
  (* the surviving pending set is nonempty *)
  lc1 ∈ NBz ∧ MRes DD Θh M4 lc1 (cTree 0 1) ∧ MkAddr ρB 0 ∉ Store.addrs S4'' ∧
  lo0 ∈ NBz ∧ MRes DD Θh M4 lo0 (cBox 0 0 0 0) ∧ MkAddr (MkPos Ro []) 0 ∉ Store.addrs S4'' ∧
  (* the destination left pending; its root cell is the one written *)
  lc3 ∈ NB0 ∧ lc3 ∉ NBz ∧ MkAddr ρB 2 ∉ Store.addrs St4 ∧ MkAddr ρB 2 ∈ Store.addrs S4''.
Proof.
  destruct (lem_writeonce_datacon (DD := DD) (FD := []) tBleaf Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 Leaf lc3 []
    (MkLTy Tree lc3) ΩBz St4 M4 valid_tBleaf eq_refl M4_wf storewf4 wlog4) as (i & CF & Hres & _ & Hwo).
  pose proof (MRes_functional _ _ _ _ M4_unique Hres M4_res_lc3) as He. injection He as -> ->.
  destruct (excd_leaf_wo_read Hwo) as [H1 H2].
  split_and!; [exact M4_res_lc3|exact Hwo|unfold NBz; set_solver|exact M4_res_lc1|exact H1|unfold NBz; set_solver
    |exact M4_res_lo0|exact H2|unfold NB0; set_solver|unfold NBz; set_solver|by_decide|by_decide].
Qed.

(** lem:cover-datacon at [tBleaf] (complete theorem application). *)
Example excd_leaf_cover :
  MRes DD Θh M4 lc3 (cTree 2 1) ∧ MkAddr ρB 2 ∉ Store.addrs St4 ∧
  ClaimsWalk DD Θh S4'' M4 UBz ∧ ClaimsCover DD Θh S4'' M4 UBz ∧ ClaimsDisjoint DD Θh S4'' M4 UBz ∧
  (* the appended cell: the destination at [ε] *)
  excd_brk S4'' M4 UBz lc3 [] ρB 2 2 3 ∧
  (* retained consumables outside the new value: kept in [U'], bracketing their own cells *)
  loutN ∈ UB0 ∧ ¬ dc_consumed Leaf lc3 0 [] loutN ∧ loutN ∈ UBz ∧
  excd_brk S4'' M4 UBz loutN [] (MkPos Ro [κB1; κN1]) 0 0 1 ∧
  lc2 ∈ UB0 ∧ ¬ dc_consumed Leaf lc3 0 [] lc2 ∧ lc2 ∈ UBz ∧ excd_brk S4'' M4 UBz lc2 [] ρB 1 1 2.
Proof.
  destruct (lem_cover_datacon (DD := DD) (FD := []) tBleaf Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 Leaf lc3 [] (MkLTy Tree lc3)
    ΩBz St4 M4 valid_tBleaf eq_refl DD_wf M4_wf wlog4 storewf4) as (i & CF & Hres & _ & Hfr & Hw & Hcv & Hall & Hd).
  pose proof (MRes_functional _ _ _ _ M4_unique Hres M4_res_lc3) as He. injection He as -> ->.
  destruct (excd_leaf_read Hall) as (H1 & H2 & H3).
  split_and!; [exact M4_res_lc3|exact Hfr|exact Hw|exact Hcv|exact Hd|exact H1|unfold UB0; set_solver
    |apply excd_leaf_notKJ|unfold UBz; set_solver|exact H2|unfold UB0; set_solver|apply excd_leaf_notKJ
    |unfold UBz; set_solver|exact H3].
Qed.

(** Both cores at the same instance, every clause they read taken from
    [storewf4] (complete core application). *)
Example excd_leaf_cores :
  (∀ x, x ∈ NBz → ∃ c, MRes DD Θh M4 x c ∧ MkAddr (loc_pos x) (cur_idx c) ∉ Store.addrs S4'') ∧
  MkAddr ρB 0 ∉ Store.addrs S4'' ∧ MkAddr (MkPos Ro []) 0 ∉ Store.addrs S4'' ∧
  MkAddr ρB 2 ∉ Store.addrs St4 ∧ ClaimsWalk DD Θh S4'' M4 UBz ∧ ClaimsCover DD Θh S4'' M4 UBz ∧
  ClaimsDisjoint DD Θh S4'' M4 UBz ∧
  excd_brk S4'' M4 UBz lc3 [] ρB 2 2 3 ∧ excd_brk S4'' M4 UBz loutN [] (MkPos Ro [κB1; κN1]) 0 0 1 ∧
  excd_brk S4'' M4 UBz lc2 [] ρB 1 1 2.
Proof.
  destruct storewf4 as (_ & Hcr & _ & Hnur & Hwalk & Hcov & Hdis & (Hroots & Huse & Hentry) & _).
  pose proof (lem_writeonce_datacon_core (DD := DD) (Θ := Θh) [] [] [] ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 []
    (MkLTy Tree lc3) AB0 NBz UBz St4 M4 2 CF4 Hnur Hroots Huse Hentry excd_rule4 M4_res_lc3) as Hwo.
  destruct (lem_cover_datacon_core (DD := DD) (FD := []) [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 []
    (MkLTy Tree lc3) AB0 NBz UBz [] valid_tBleaf St4 M4 M4_wf DD_wf wlog4 Hcr Hnur Hwalk 2 CF4 M4_res_lc3 Hcov Hdis)
    as (Hfr & Hw & Hcv & Hall & Hd).
  destruct (excd_leaf_wo_read Hwo) as [W1 W2]. destruct (excd_leaf_read Hall) as (H1 & H2 & H3).
  split_and!; [exact Hwo|exact W1|exact W2|exact Hfr|exact Hw|exact Hcv|exact Hd|exact H1|exact H2|exact H3].
Qed.

(** The destination's traversal over [S⁺] and not over [S]
    ([cov_dest_vwf]), and the nullary shape ([cov_dest_nullary]): its end
    is [tagNext(M(Lc3^ρ)) = ⟨3⟩(⟨1⟩)], its read set the appended cell
    alone (component lemmas, every section hypothesis discharged). *)
Example excd_leaf_dest :
  VWF DD S4'' ρB (cTree 2 1) Tree (cTree 3 1) ∧ (∀ ce, EndOf DD Θh S4'' M4 lc3 ce ↔ ce = cTree 3 1) ∧
  (∀ τ' c', ¬ VWF DD St4 ρB (cTree 2 1) τ' c') ∧
  EndOf DD Θh S4'' M4 lc3 (tag_next (cTree 2 1)) ∧ tag_next (cTree 2 1) = cTree 3 1 ∧
  (∀ X, MemberReads DD Θh S4'' M4 lc3 X ↔ X = {[MkAddr ρB 2]}).
Proof.
  destruct (cov_dest_vwf (DD := DD) (FD := []) [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 [] (MkLTy Tree lc3)
    AB0 NBz UBz [] valid_tBleaf St4 M4 M4_wf DD_wf wlog4 creal_St4 nursery_St4 walk4 2 CF4 M4_res_lc3)
    as (fe & Hv & _ & Hiff & Hnot).
  assert (fe = cTree 3 1) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ leaf4_valid) Hv leaf4_vwf).
  destruct (cov_dest_nullary (DD := DD) (FD := []) [] [] [] Θh ∅ ΣB0 CBr AB0 NB0 UB0 Leaf lc3 [] (MkLTy Tree lc3)
    AB0 NBz UBz [] valid_tBleaf St4 M4 M4_wf DD_wf wlog4 creal_St4 nursery_St4 walk4 2 CF4 M4_res_lc3 eq_refl)
    as [Hn Hr].
  split_and!; [exact Hv|exact Hiff|exact Hnot|exact Hn|reflexivity|exact Hr].
Qed.

(** ** 2. [MkBox L_o^{R_o} [L_o^ρ; L_o^{R_o.(MkBox,2)}]]: two factored fields *)

Lemma excd_rule5 :
  Rule_Data DD [Tree; P] [L1x; L2x] [] (MkEJ Θh GK ΩBf2 eMk tBx ΩBe).
Proof. pose proof valid_tK as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr. Qed.

Lemma excd_end5_lo0 : EndOf DD Θh S5'' M5 lo0 (cBox 1 1 0 1).
Proof. exists (cBox 0 0 0 0), Box. split_and!; [exact M5_res_lo0|tyat|exact box5_vwf]. Qed.

Ltac unf1 HU := idtac.
Ltac res5 Hc := pose proof (MRes_functional _ _ _ _ M5_unique Hc M5_res_lo0) as ->.
Ltac ends5 Hce := pose proof (EndOf_functional _ _ _ _ _ DD_wf M5_unique Hce excd_end5_lo0) as ->.

(** [U' = {L_o^{R_o}}]: every cell of [S⁺] is the destination's, at the
    path its position fixes. *)
Lemma excd_box_root_only lu π' k1 k2 :
  excd_brk S5'' M5 {[lo0]} lu π' pR0 0 k1 k2 → lu = lo0 ∧ π' = [] ∧ k1 = 0 ∧ k2 = 1.
Proof. excd_id unf1 res5 ends5. Qed.

Lemma excd_box_B1_only lu π' k1 k2 :
  excd_brk S5'' M5 {[lo0]} lu π' ρB 0 k1 k2 → lu = lo0 ∧ π' = [κB1] ∧ k1 = 0 ∧ k2 = 1.
Proof. excd_id unf1 res5 ends5. Qed.

Lemma excd_box_B2_only lu π' k1 k2 :
  excd_brk S5'' M5 {[lo0]} lu π' pRB2 0 k1 k2 → lu = lo0 ∧ π' = [κB2] ∧ k1 = 0 ∧ k2 = 1.
Proof. excd_id unf1 res5 ends5. Qed.

Lemma excd_box_read :
  (∀ ρ' n, MkAddr ρ' n ∈ Store.addrs S5'' → cov_Bracketed DD Θh S5'' M5 {[lo0]} ρ' n) →
  excd_brk S5'' M5 {[lo0]} lo0 [] pR0 0 0 1 ∧ excd_brk S5'' M5 {[lo0]} lo0 [κB1] ρB 0 0 1 ∧
  excd_brk S5'' M5 {[lo0]} lo0 [κB2] pRB2 0 0 1.
Proof.
  intros Hall. split_and!.
  - destruct (excd_brk_of _ _ _ _ _ (Hall pR0 0 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_box_root_only in Hb' as (-> & -> & -> & ->). exact Hb.
  - destruct (excd_brk_of _ _ _ _ _ (Hall ρB 0 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_box_B1_only in Hb' as (-> & -> & -> & ->). exact Hb.
  - destruct (excd_brk_of _ _ _ _ _ (Hall pRB2 0 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_box_B2_only in Hb' as (-> & -> & -> & ->). exact Hb.
Qed.

(** The consumed children's read sets over [S]. *)
Lemma excd_reads5_lout : MemberReads DD Θh St5 M5 lout {[MkAddr ρB 0]}.
Proof.
  exists (cTree 0 0), Tree, (cTree 1 0), (tleaf ρB 0 0). split_and!; [exact M5_res_lout|tyat| |reflexivity|].
  - apply leaf_valid. tag5.
  - simpl. set_solver.
Qed.

Lemma excd_reads5_lpB : MemberReads DD Θh St5 M5 lpB {[MkAddr pRB2 0]}.
Proof.
  exists (cP 0), P, (cP 1), (tmkp pRB2 0). split_and!; [exact M5_res_lpB|tyat| |reflexivity|].
  - apply mkp_valid. tag5.
  - simpl. set_solver.
Qed.

Lemma excd_KJ5_lout : dc_consumed MkBox lo0 2 [] lout.
Proof. left. exists 1. split_and!; [lia|lia|reflexivity]. Qed.

Lemma excd_KJ5_lpB : dc_consumed MkBox lo0 2 [] lpB.
Proof. left. exists 2. split_and!; [lia|lia|reflexivity]. Qed.

Lemma excd_box_wfs :
  Nursery DD Θh St5 M5 NBf2 ∧ ClaimsWalk DD Θh St5 M5 UBm ∧ ClaimsCover DD Θh St5 M5 UBm ∧
  ClaimsDisjoint DD Θh St5 M5 UBm.
Proof.
  destruct storewf5 as (_ & _ & _ & Hnur & Hwalk & Hcov & Hdis & _). split_and!; done.
Qed.

(** lem:writeonce-datacon and lem:cover-datacon at [tK] (complete theorem
    applications). [N' = ∅] here: the destination and its field chain
    [L1x], [L2x] are all subtracted, so the first conclusion is vacuous. *)
Example excd_box_wrappers :
  MRes DD Θh M5 lo0 (cBox 0 0 0 0) ∧
  (∀ x, x ∈ (∅ : LocSet) → ∃ c, MRes DD Θh M5 x c ∧ MkAddr (loc_pos x) (cur_idx c) ∉ Store.addrs S5'') ∧
  MkAddr pR0 0 ∉ Store.addrs St5 ∧ ClaimsWalk DD Θh S5'' M5 {[lo0]} ∧ ClaimsCover DD Θh S5'' M5 {[lo0]} ∧
  ClaimsDisjoint DD Θh S5'' M5 {[lo0]} ∧
  (* the appended cell [R_o[0]]: the destination at [ε] *)
  excd_brk S5'' M5 {[lo0]} lo0 [] pR0 0 0 1 ∧
  (* the consumed fields: out of [U'], their old cells bracketed by the destination at [(MkBox,j)] *)
  lout ∈ UBm ∧ lout ∉ ({[lo0]} : LocSet) ∧ MemberReads DD Θh St5 M5 lout {[MkAddr ρB 0]} ∧
  excd_brk S5'' M5 {[lo0]} lo0 [κB1] ρB 0 0 1 ∧
  lpB ∈ UBm ∧ lpB ∉ ({[lo0]} : LocSet) ∧ MemberReads DD Θh St5 M5 lpB {[MkAddr pRB2 0]} ∧
  excd_brk S5'' M5 {[lo0]} lo0 [κB2] pRB2 0 0 1.
Proof.
  destruct (lem_writeonce_datacon (DD := DD) (FD := []) tK Θh GK ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB] tBx ΩBe
    St5 M5 valid_tK eq_refl M5_wf storewf5 wlog5) as (i & CF & Hres & _ & Hwo).
  pose proof (MRes_functional _ _ _ _ M5_unique Hres M5_res_lo0) as He. injection He as -> ->.
  destruct (lem_cover_datacon (DD := DD) (FD := []) tK Θh GK ΩBf2 MkBox lo0 [VLoc lout; VLoc lpB] tBx ΩBe
    St5 M5 valid_tK eq_refl DD_wf M5_wf wlog5 storewf5) as (i & CF' & Hres' & _ & Hfr & Hw & Hcv & Hall & Hd).
  pose proof (MRes_functional _ _ _ _ M5_unique Hres' M5_res_lo0) as He. injection He as -> ->.
  destruct excd_box_wfs as (Hnur & Hwalk & _ & _).
  pose proof (dc_consumed_not_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ excd_rule5 St5 M5 lout M5_wf Hnur Hwalk
    excd_KJ5_lout) as Hn1.
  pose proof (dc_consumed_not_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ excd_rule5 St5 M5 lpB M5_wf Hnur Hwalk
    excd_KJ5_lpB) as Hn2.
  destruct (excd_box_read Hall) as (H1 & H2 & H3).
  split_and!; [exact M5_res_lo0|exact Hwo|exact Hfr|exact Hw|exact Hcv|exact Hd|exact H1|unfold UBm; set_solver
    |exact Hn1|exact excd_reads5_lout|exact H2|unfold UBm; set_solver|exact Hn2|exact excd_reads5_lpB|exact H3].
Qed.

(** Both cores at [tK], the clauses taken from [storewf5] (complete core
    application). *)
Example excd_box_cores :
  MkAddr pR0 0 ∉ Store.addrs St5 ∧ ClaimsWalk DD Θh S5'' M5 {[lo0]} ∧ ClaimsCover DD Θh S5'' M5 {[lo0]} ∧
  ClaimsDisjoint DD Θh S5'' M5 {[lo0]} ∧
  excd_brk S5'' M5 {[lo0]} lo0 [] pR0 0 0 1 ∧ excd_brk S5'' M5 {[lo0]} lo0 [κB1] ρB 0 0 1 ∧
  excd_brk S5'' M5 {[lo0]} lo0 [κB2] pRB2 0 0 1 ∧
  (∀ x, x ∈ (∅ : LocSet) → ∃ c, MRes DD Θh M5 x c ∧ MkAddr (loc_pos x) (cur_idx c) ∉ Store.addrs S5'').
Proof.
  destruct storewf5 as (_ & Hcr & _ & Hnur & Hwalk & Hcov & Hdis & (Hroots & Huse & Hentry) & _).
  pose proof (lem_writeonce_datacon_core (DD := DD) (Θ := Θh) [Tree; P] [L1x; L2x] [] ∅ ΣK CBk ABp2 NBf2 UBm MkBox
    lo0 [VLoc lout; VLoc lpB] tBx ABc ∅ {[lo0]} St5 M5 0 CF5 Hnur Hroots Huse Hentry excd_rule5 M5_res_lo0) as Hwo.
  destruct (lem_cover_datacon_core (DD := DD) (FD := []) [Tree; P] [L1x; L2x] [] Θh ∅ ΣK CBk ABp2 NBf2 UBm MkBox
    lo0 [VLoc lout; VLoc lpB] tBx ABc ∅ {[lo0]} _ valid_tK St5 M5 M5_wf DD_wf wlog5 Hcr Hnur Hwalk 0 CF5 M5_res_lo0
    Hcov Hdis) as (Hfr & Hw & Hcv & Hall & Hd).
  destruct (excd_box_read Hall) as (H1 & H2 & H3).
  split_and!; [exact Hfr|exact Hw|exact Hcv|exact Hd|exact H1|exact H2|exact H3|exact Hwo].
Qed.

(** The destination's traversal over [S⁺], not over [S] ([cov_dest_vwf]),
    and its read set: the appended cell and the two fields' cells over
    [S] ([cov_dest_reads]) (component lemmas). *)
Example excd_box_dest :
  VWF DD S5'' pR0 (cBox 0 0 0 0) Box (cBox 1 1 0 1) ∧ (∀ ce, EndOf DD Θh S5'' M5 lo0 ce ↔ ce = cBox 1 1 0 1) ∧
  (∀ τ' c', ¬ VWF DD St5 pR0 (cBox 0 0 0 0) τ' c') ∧
  (∀ X, MemberReads DD Θh S5'' M5 lo0 X ↔ X = {[MkAddr pR0 0; MkAddr ρB 0; MkAddr pRB2 0]}).
Proof.
  destruct (cov_dest_vwf (DD := DD) (FD := []) [Tree; P] [L1x; L2x] [] Θh ∅ ΣK CBk ABp2 NBf2 UBm MkBox
    lo0 [VLoc lout; VLoc lpB] tBx ABc ∅ {[lo0]} _ valid_tK St5 M5 M5_wf DD_wf wlog5 creal_St5 nursery_St5 walk5
    0 CF5 M5_res_lo0) as (fe & Hv & _ & Hiff & Hnot).
  assert (fe = cBox 1 1 0 1) as ->
    by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ box5_valid) Hv box5_vwf).
  destruct (cov_dest_reads (DD := DD) (FD := []) [Tree; P] [L1x; L2x] [] Θh ∅ ΣK CBk ABp2 NBf2 UBm MkBox
    lo0 [VLoc lout; VLoc lpB] tBx ABc ∅ {[lo0]} _ valid_tK St5 M5 M5_wf DD_wf wlog5 creal_St5 nursery_St5 walk5
    0 CF5 M5_res_lo0) as (X0 & HX0 & Ha0).
  assert (HX : X0 = {[MkAddr pR0 0; MkAddr ρB 0; MkAddr pRB2 0]}).
  { apply set_eq. intros a. rewrite Ha0. split.
    - intros [->|(x & Y & Hx & HY & Ha)]; [set_solver|].
      destruct Hx as [(jj & H1 & H2 & ->)|(a' & Ha' & _)]; [|by apply not_elem_of_nil in Ha'].
      assert (Hm : num_factored [Tree; P] (lty_ty tBx) = 2) by reflexivity. rewrite Hm in H2.
      assert (jj = 1 ∨ jj = 2) as [->| ->] by lia.
      + rewrite (MemberReads_functional _ _ _ _ _ DD_wf M5_unique HY excd_reads5_lout) in Ha. set_solver.
      + rewrite (MemberReads_functional _ _ _ _ _ DD_wf M5_unique HY excd_reads5_lpB) in Ha. set_solver.
    - intros Ha. rewrite !elem_of_union, !elem_of_singleton in Ha.
      destruct Ha as [[Ha|Ha]|Ha]; subst a; [by left|right|right].
      + exists lout, {[MkAddr ρB 0]}. split_and!; [exact excd_KJ5_lout|exact excd_reads5_lout|set_solver].
      + exists lpB, {[MkAddr pRB2 0]}. split_and!; [exact excd_KJ5_lpB|exact excd_reads5_lpB|set_solver]. }
  split_and!; [exact Hv|exact Hiff|exact Hnot|]. intros X. rewrite <-HX. exact (HX0 X).
Qed.

(** ** 3. [Node L^R [L^{R.(Node,1)}; L2^R; L3^R]]: a mixed constructor whose first self-recursive child is a [Node] *)

Lemma excd_rule8 : Rule_Data DD [P; Tree; Tree] [L1] [L2; L3] (MkEJ Θh G8 Ω6 e8 tT Ωf).
Proof. pose proof valid_t8 as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr. Qed.

Lemma excd_end8_Lb : EndOf DD Θh S8'' M8 (lr Lb) (cTree 5 2).
Proof. exists (cTree 0 0), Tree. split_and!; [exact M8_res_Lb|tyat|exact node8_vwf]. Qed.

Ltac res8 Hc := pose proof (MRes_functional _ _ _ _ M8_unique Hc M8_res_Lb) as ->.
Ltac ends8 Hce := pose proof (EndOf_functional _ _ _ _ _ DD_wf M8_unique Hce excd_end8_Lb) as ->.

(** [U' = {L^R}]; the destination's interval is [[0, 5)] at [ε] and
    [[0, 2)] at [(Node,1)]. *)
Lemma excd_node_root_only lu π' k1 k2 :
  excd_brk S8'' M8 {[lr Lb]} lu π' pR 0 k1 k2 → lu = lr Lb ∧ π' = [] ∧ k1 = 0 ∧ k2 = 5.
Proof. excd_id unf1 res8 ends8. Qed.

Lemma excd_node_lf_only lu π' k1 k2 :
  excd_brk S8'' M8 {[lr Lb]} lu π' pRN 0 k1 k2 → lu = lr Lb ∧ π' = [κN1] ∧ k1 = 0 ∧ k2 = 2.
Proof. excd_id unf1 res8 ends8. Qed.

Lemma excd_node_L2pay_only lu π' k1 k2 :
  excd_brk S8'' M8 {[lr Lb]} lu π' pRN 1 k1 k2 → lu = lr Lb ∧ π' = [κN1] ∧ k1 = 0 ∧ k2 = 2.
Proof. excd_id unf1 res8 ends8. Qed.

Lemma excd_node_L2leaf_only lu π' k1 k2 :
  excd_brk S8'' M8 {[lr Lb]} lu π' pR 2 k1 k2 → lu = lr Lb ∧ π' = [] ∧ k1 = 0 ∧ k2 = 5.
Proof. excd_id unf1 res8 ends8. Qed.

Lemma excd_node_L3_only lu π' k1 k2 :
  excd_brk S8'' M8 {[lr Lb]} lu π' pR 4 k1 k2 → lu = lr Lb ∧ π' = [] ∧ k1 = 0 ∧ k2 = 5.
Proof. excd_id unf1 res8 ends8. Qed.

Lemma excd_node_read :
  (∀ ρ' n, MkAddr ρ' n ∈ Store.addrs S8'' → cov_Bracketed DD Θh S8'' M8 {[lr Lb]} ρ' n) →
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 0 0 5 ∧ excd_brk S8'' M8 {[lr Lb]} (lr Lb) [κN1] pRN 0 0 2 ∧
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [κN1] pRN 1 0 2 ∧ excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 2 0 5 ∧
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 4 0 5.
Proof.
  intros Hall. split_and!.
  - destruct (excd_brk_of _ _ _ _ _ (Hall pR 0 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_node_root_only in Hb' as (-> & -> & -> & ->). exact Hb.
  - destruct (excd_brk_of _ _ _ _ _ (Hall pRN 0 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_node_lf_only in Hb' as (-> & -> & -> & ->). exact Hb.
  - destruct (excd_brk_of _ _ _ _ _ (Hall pRN 1 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_node_L2pay_only in Hb' as (-> & -> & -> & ->). exact Hb.
  - destruct (excd_brk_of _ _ _ _ _ (Hall pR 2 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_node_L2leaf_only in Hb' as (-> & -> & -> & ->). exact Hb.
  - destruct (excd_brk_of _ _ _ _ _ (Hall pR 4 ltac:(by_decide))) as (lu & π' & k1 & k2 & Hb).
    pose proof Hb as Hb'. apply excd_node_L3_only in Hb' as (-> & -> & -> & ->). exact Hb.
Qed.

(** The consumed members and their read sets over [S]: the payload
    [L^{R.(Node,1)}] reads [R.(Node,1)[0]]; the nested [Node] [L2^R] reads
    its tag [R[1]], its payload [R.(Node,1)[1]] and its leaves [R[2]],
    [R[3]]; the [Leaf] [L3^R] reads [R[4]]. *)
Lemma excd_KJ8_lf : dc_consumed Node (lr Lb) 1 [L2; L3] lf.
Proof. left. exists 1. split_and!; [lia|lia|reflexivity]. Qed.

Lemma excd_KJ8_L2 : dc_consumed Node (lr Lb) 1 [L2; L3] (lr L2).
Proof. right. exists L2. split; [left|reflexivity]. Qed.

Lemma excd_KJ8_L3 : dc_consumed Node (lr Lb) 1 [L2; L3] (lr L3).
Proof. right. exists L3. split; [right; left|reflexivity]. Qed.

Lemma excd_reads8_lf : MemberReads DD Θh St8 M8 lf {[MkAddr pRN 0]}.
Proof.
  exists (cP 0), P, (cP 1), (tmkp pRN 0). split_and!; [exact M8_res_lf|tyat| |reflexivity|].
  - apply mkp_valid. tag8.
  - simpl. set_solver.
Qed.

Lemma excd_reads8_L2 : MemberReads DD Θh St8 M8 (lr L2) {[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]}.
Proof.
  exists (cTree 1 1), Tree, (cTree 4 2), (tnode pR 1 1). split_and!; [exact M8_res_L2|tyat|exact node11_valid
    |reflexivity|].
  simpl. unfold pos_child, pos_extend. simpl. set_solver.
Qed.

Lemma excd_reads8_L3 : MemberReads DD Θh St8 M8 (lr L3) {[MkAddr pR 4]}.
Proof.
  exists (cTree 4 2), Tree, (cTree 5 2), (tleaf pR 4 2). split_and!; [exact M8_res_L3|tyat| |reflexivity|].
  - apply leaf_valid. tag8.
  - simpl. set_solver.
Qed.

Lemma excd_node_wfs : Nursery DD Θh St8 M8 N4 ∧ ClaimsWalk DD Θh St8 M8 U6.
Proof. destruct storewf8 as (_ & _ & _ & Hnur & Hwalk & _). split; done. Qed.

(** lem:writeonce-datacon and lem:cover-datacon at [t8] (complete theorem
    applications). [N' = ∅]: the destination and [L1^R] are subtracted. *)
Example excd_node_wrappers :
  MRes DD Θh M8 (lr Lb) (cTree 0 0) ∧
  (∀ x, x ∈ (∅ : LocSet) → ∃ c, MRes DD Θh M8 x c ∧ MkAddr (loc_pos x) (cur_idx c) ∉ Store.addrs S8'') ∧
  MkAddr pR 0 ∉ Store.addrs St8 ∧ ClaimsWalk DD Θh S8'' M8 {[lr Lb]} ∧ ClaimsCover DD Θh S8'' M8 {[lr Lb]} ∧
  ClaimsDisjoint DD Θh S8'' M8 {[lr Lb]} ∧
  (* the appended cell [R[0]]: the destination at [ε] *)
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 0 0 5 ∧
  (* the factored payload: consumed, its cell bracketed at [(Node,1)] *)
  lf ∈ U6 ∧ lf ∉ ({[lr Lb]} : LocSet) ∧ MemberReads DD Θh St8 M8 lf {[MkAddr pRN 0]} ∧
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [κN1] pRN 0 0 2 ∧
  (* the nested [Node]: consumed; its payload cell at [(Node,1)], its leaf at [ε] *)
  lr L2 ∈ U6 ∧ lr L2 ∉ ({[lr Lb]} : LocSet) ∧
  MemberReads DD Θh St8 M8 (lr L2) {[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]} ∧
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [κN1] pRN 1 0 2 ∧ excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 2 0 5 ∧
  (* the [Leaf]: consumed, its cell at [ε] *)
  lr L3 ∈ U6 ∧ lr L3 ∉ ({[lr Lb]} : LocSet) ∧ MemberReads DD Θh St8 M8 (lr L3) {[MkAddr pR 4]} ∧
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 4 0 5.
Proof.
  destruct (lem_writeonce_datacon (DD := DD) (FD := []) t8 Θh G8 Ω6 Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)]
    tT Ωf St8 M8 valid_t8 eq_refl M8_wf storewf8 wlog8) as (i & CF & Hres & _ & Hwo).
  pose proof (MRes_functional _ _ _ _ M8_unique Hres M8_res_Lb) as He. injection He as -> ->.
  destruct (lem_cover_datacon (DD := DD) (FD := []) t8 Θh G8 Ω6 Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)]
    tT Ωf St8 M8 valid_t8 eq_refl DD_wf M8_wf wlog8 storewf8) as (i & CF' & Hres' & _ & Hfr & Hw & Hcv & Hall & Hd).
  pose proof (MRes_functional _ _ _ _ M8_unique Hres' M8_res_Lb) as He. injection He as -> ->.
  destruct excd_node_wfs as (Hnur & Hwalk).
  pose proof (dc_consumed_not_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ excd_rule8 St8 M8 lf M8_wf Hnur Hwalk
    excd_KJ8_lf) as Hn1.
  pose proof (dc_consumed_not_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ excd_rule8 St8 M8 (lr L2) M8_wf Hnur Hwalk
    excd_KJ8_L2) as Hn2.
  pose proof (dc_consumed_not_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ excd_rule8 St8 M8 (lr L3) M8_wf Hnur Hwalk
    excd_KJ8_L3) as Hn3.
  destruct (excd_node_read Hall) as (H1 & H2 & H3 & H4 & H5).
  split_and!; [exact M8_res_Lb|exact Hwo|exact Hfr|exact Hw|exact Hcv|exact Hd|exact H1|unfold U6; set_solver
    |exact Hn1|exact excd_reads8_lf|exact H2|unfold U6; set_solver|exact Hn2|exact excd_reads8_L2|exact H3|exact H4
    |unfold U6; set_solver|exact Hn3|exact excd_reads8_L3|exact H5].
Qed.

(** Both cores at [t8], the clauses taken from [storewf8] (complete core
    application). *)
Example excd_node_cores :
  MkAddr pR 0 ∉ Store.addrs St8 ∧ ClaimsWalk DD Θh S8'' M8 {[lr Lb]} ∧ ClaimsCover DD Θh S8'' M8 {[lr Lb]} ∧
  ClaimsDisjoint DD Θh S8'' M8 {[lr Lb]} ∧
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 0 0 5 ∧ excd_brk S8'' M8 {[lr Lb]} (lr Lb) [κN1] pRN 0 0 2 ∧
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [κN1] pRN 1 0 2 ∧ excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 2 0 5 ∧
  excd_brk S8'' M8 {[lr Lb]} (lr Lb) [] pR 4 0 5 ∧
  (∀ x, x ∈ (∅ : LocSet) → ∃ c, MRes DD Θh M8 x c ∧ MkAddr (loc_pos x) (cur_idx c) ∉ Store.addrs S8'').
Proof.
  destruct storewf8 as (_ & Hcr & _ & Hnur & Hwalk & Hcov & Hdis & (Hroots & Huse & Hentry) & _).
  pose proof (lem_writeonce_datacon_core (DD := DD) (Θ := Θh) [P; Tree; Tree] [L1] [L2; L3] ∅ U6 Ch3 (Ac L3) N4 U6
    Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT (Ac Lb) ∅ {[lr Lb]} St8 M8 0 CF8 Hnur Hroots Huse Hentry
    excd_rule8 M8_res_Lb) as Hwo.
  destruct (lem_cover_datacon_core (DD := DD) (FD := []) [P; Tree; Tree] [L1] [L2; L3] Θh ∅ U6 Ch3 (Ac L3) N4 U6
    Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT (Ac Lb) ∅ {[lr Lb]} _ valid_t8 St8 M8 M8_wf DD_wf wlog8
    Hcr Hnur Hwalk 0 CF8 M8_res_Lb Hcov Hdis) as (Hfr & Hw & Hcv & Hall & Hd).
  destruct (excd_node_read Hall) as (H1 & H2 & H3 & H4 & H5).
  split_and!; [exact Hfr|exact Hw|exact Hcv|exact Hd|exact H1|exact H2|exact H3|exact H4|exact H5|exact Hwo].
Qed.

(** The destination's traversal over [S⁺], not over [S] ([cov_dest_vwf]),
    and its read set: [R[0]] and the three consumed members' read sets over
    [S], every cell of [S] ([cov_dest_reads]) (component lemmas). *)
Example excd_node_dest :
  VWF DD S8'' pR (cTree 0 0) Tree (cTree 5 2) ∧ (∀ ce, EndOf DD Θh S8'' M8 (lr Lb) ce ↔ ce = cTree 5 2) ∧
  (∀ τ' c', ¬ VWF DD St8 pR (cTree 0 0) τ' c') ∧
  (∀ X, MemberReads DD Θh S8'' M8 (lr Lb) X ↔
     X = {[MkAddr pR 0; MkAddr pRN 0; MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3; MkAddr pR 4]}).
Proof.
  destruct (cov_dest_vwf (DD := DD) (FD := []) [P; Tree; Tree] [L1] [L2; L3] Θh ∅ U6 Ch3 (Ac L3) N4 U6
    Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT (Ac Lb) ∅ {[lr Lb]} _ valid_t8 St8 M8 M8_wf DD_wf wlog8
    creal8 (proj1 excd_node_wfs) (proj2 excd_node_wfs) 0 CF8 M8_res_Lb) as (fe & Hv & _ & Hiff & Hnot).
  assert (fe = cTree 5 2) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf (Valid_WO _ _ node8_valid) Hv node8_vwf).
  destruct (cov_dest_reads (DD := DD) (FD := []) [P; Tree; Tree] [L1] [L2; L3] Θh ∅ U6 Ch3 (Ac L3) N4 U6
    Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT (Ac Lb) ∅ {[lr Lb]} _ valid_t8 St8 M8 M8_wf DD_wf wlog8
    creal8 (proj1 excd_node_wfs) (proj2 excd_node_wfs) 0 CF8 M8_res_Lb) as (X0 & HX0 & Ha0).
  assert (HX : X0 = {[MkAddr pR 0; MkAddr pRN 0; MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3; MkAddr pR 4]}).
  { apply set_eq. intros a. rewrite Ha0. split.
    - intros [->|(x & Y & Hx & HY & Ha)]; [set_solver|].
      destruct Hx as [(jj & H1 & H2 & ->)|(a' & Ha' & ->)].
      + assert (Hm : num_factored [P; Tree; Tree] (lty_ty tT) = 1) by reflexivity. rewrite Hm in H2.
        assert (jj = 1) as -> by lia.
        rewrite (MemberReads_functional _ _ _ _ _ DD_wf M8_unique HY excd_reads8_lf) in Ha. set_solver.
      + rewrite !elem_of_cons in Ha'. destruct Ha' as [->|[->|Ha']]; [| |by apply not_elem_of_nil in Ha'].
        * rewrite (MemberReads_functional _ _ _ _ _ DD_wf M8_unique HY excd_reads8_L2) in Ha. set_solver.
        * rewrite (MemberReads_functional _ _ _ _ _ DD_wf M8_unique HY excd_reads8_L3) in Ha. set_solver.
    - intros Ha. rewrite !elem_of_union, !elem_of_singleton in Ha.
      destruct Ha as [[[[[[Ha|Ha]|Ha]|Ha]|Ha]|Ha]|Ha]; subst a; [by left|right..].
      + exists lf, {[MkAddr pRN 0]}. split_and!; [exact excd_KJ8_lf|exact excd_reads8_lf|set_solver].
      + exists (lr L2), {[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]}.
        split_and!; [exact excd_KJ8_L2|exact excd_reads8_L2|set_solver].
      + exists (lr L2), {[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]}.
        split_and!; [exact excd_KJ8_L2|exact excd_reads8_L2|set_solver].
      + exists (lr L2), {[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]}.
        split_and!; [exact excd_KJ8_L2|exact excd_reads8_L2|set_solver].
      + exists (lr L2), {[MkAddr pR 1; MkAddr pRN 1; MkAddr pR 2; MkAddr pR 3]}.
        split_and!; [exact excd_KJ8_L2|exact excd_reads8_L2|set_solver].
      + exists (lr L3), {[MkAddr pR 4]}. split_and!; [exact excd_KJ8_L3|exact excd_reads8_L3|set_solver]. }
  split_and!; [exact Hv|exact Hiff|exact Hnot|]. intros X. rewrite <-HX. exact (HX0 X).
Qed.

(** ** The shape lemmas at the [p = 0] and [p > 0] states (component lemmas)

    [MkBox] ([m = 2], [p = 0]): the end is [tagNext] of the last chain location's cursor, and the read set is the
    new cell with the factored members' read sets alone. [Node] ([m = 1], [p = 2]): the end is the last
    self-recursive member's end over [S]. *)
Definition excd_box_end_p0 :=
  cov_end_p0 (DD := DD) (FD := []) [Tree; P] [L1x; L2x] [] Θh ∅ ΣK CBk ABp2 NBf2 UBm MkBox
    lo0 [VLoc lout; VLoc lpB] tBx ABc ∅ {[lo0]} _ valid_tK St5 M5 M5_wf DD_wf wlog5 creal_St5 nursery_St5 walk5
    0 CF5 M5_res_lo0 eq_refl.

Definition excd_box_reads_p0 :=
  cov_reads_p0 (DD := DD) (FD := []) [Tree; P] [L1x; L2x] [] Θh ∅ ΣK CBk ABp2 NBf2 UBm MkBox
    lo0 [VLoc lout; VLoc lpB] tBx ABc ∅ {[lo0]} _ valid_tK St5 M5 M5_wf DD_wf wlog5 creal_St5 nursery_St5 walk5
    0 CF5 M5_res_lo0 eq_refl.

Definition excd_node_end_ppos :=
  cov_end_ppos (DD := DD) (FD := []) [P; Tree; Tree] [L1] [L2; L3] Θh ∅ U6 Ch3 (Ac L3) N4 U6
    Node (lr Lb) [VLoc lf; VLoc (lr L2); VLoc (lr L3)] tT (Ac Lb) ∅ {[lr Lb]} _ valid_t8 St8 M8 M8_wf DD_wf wlog8
    creal8 (proj1 excd_node_wfs) (proj2 excd_node_wfs) 0 CF8 M8_res_Lb ltac:(simpl; lia).
