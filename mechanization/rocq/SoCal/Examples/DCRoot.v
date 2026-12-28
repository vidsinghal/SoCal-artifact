(** * lem:ancestry-bound, lem:ancestor-clear, the rooted constructor interface: examples

    Labels. "complete application": a source theorem ([lem_ancestor_clear],
    [ancestor_clear_core], [ancestor_clear_pending],
    [ancestor_clear_consumable], [ancestor_entry], [lem_ancestry_bound],
    [dcr_occurrence], [dc_root_facts], [cfg_dc_hyps]) applied with every
    hypothesis discharged at an actual valid, clause-complete derivation
    and an actual store and location map carrying all fourteen clauses of
    [StoreWF], the write log, [MWF] and [⊢data], and the conclusion read
    off; "component": a lemma those proofs use, applied at the same data;
    "predicate-only": a computed fact of the concrete state, no theorem
    applied. Existential witnesses are pinned by resolution, observation,
    [EndOf] and [TypeAt] functionality and the theorems' own uniqueness
    clauses; values of [proj], [root_at] are computed.

    States (none built here).
    - [tBz] ([Examples.ClaimDescends]), [St4], [M4], [storewf4]:
      [let z = Leaf Lc3^ρB in let b = Node L_o^ρB […] in … MkBox L_o^{R_o} …],
      [ρB = R_o.(MkBox,1)]; [J] is the [Leaf] at [[0]], [i = 2].
    - [exfc_t1] ([Examples.FrontierClear] section 4), [exfc_S], [exfc_M],
      [exfc_storewf]: [J] is the [MkP L^{R.(Node,1)}] at [[0]], [i = 1],
      after an earlier complete [Tree] [Lpr^R] in the same region.

    1. lem:ancestor-clear, consumable at a proper prefix ([exfc_t1]).
       - [exdr_consumable_prefix] (complete application, [lem_ancestor_clear]):
         [Lpr^R ∈ U] at [R.ε], [α = (Node,1)]; [EndOf = ⟨3⟩(⟨1⟩)] over the
         written [Node(MkP, Leaf, Leaf)]; projection [⟨1⟩], [1 ≤ 1 = i].
       - [exdr_consumable_reading] (complete application,
         [ancestor_clear_consumable]).
    2. lem:ancestor-clear, pending at a proper prefix.
       - [exdr_pending_prefix] (complete application,
         [ancestor_clear_pending], [tBz]): [L_o^{R_o} ∈ N],
         [α = (MkBox,1)], [M↓α = ⟨0⟩(⟨0⟩)], [0 ≤ 2], strict.
       - [exdr_core_entry] (complete application, [ancestor_clear_core],
         [tBz]): [E = L_o^{R_o}], its frontier [M(E)] (unique),
         [M(E)↓α], the member boundaries.
       - [exdr_entry_base] (complete application, [ancestor_entry], [tBz]):
         the induction's base on the branch through [J]; the constructor
         at the prefix is destined at [L_o^{R_o}].
       - [exdr_pending_prefix_mkp] (complete applications, [exfc_t1]): the
         pending [L^R], [1 ≤ 1]; the core's entry [E = L^R] for the
         consumable member [Lpr^R] (entry and member on different atoms).
    3. lem:ancestry-bound ([St4], [M4], [CBr]; [exdr_ab] is
       [lem_ancestry_bound] with every hypothesis discharged).
       - [exdr_ancestry_refl] (complete application): (a).
       - [exdr_ancestry_chain] (complete applications; [pred_walk_resolved]
         component): (b) three links [Lc3 → Lc2 → Lc1 → L_o] at [ρB]
         ([after], [advanceTags], [advanceField]), [0 ≤ 2]; one link, [1 ≤ 2].
       - [exdr_ancestry_prefix], [exdr_ancestry_prefix2] (complete
         applications; [ancestry_prefix_eq] component): (c) both
         resolutions, the ancestor's [M] key at the shorter path; moves of
         one and of two keys.
       - [exdr_ancestry_compose] (complete application; [ConstrAncestor_cases],
         [ancestry_chain_le], [ancestry_bound_core], [ancestry_bound_proj]
         components): (d) the three links then the move, [0 ≤ 2].
       - [exdr_ancestor_unresolved] (predicate-only observation): a prefix
         ancestor at which [M] is not defined.
       - [exdr_ancestry_after] (complete application, [exfc_t1]'s state):
         one [after] link between two values of a region, [0 ≤ 3].
    4. [dc_root_facts], [Q = {R_x} ≠ ∅], under [E = let z = □ in eBw].
       - [exdr_hyps]: [PresHyps] at [D_step = tBleaf],
         [D_root = rq_tree {R_x} tBz], [D₀ = rq_tree {R_x} tBleaf], [p = [0]],
         bootstrap [bN]; every field proved (no configuration).
       - [exdr_root_facts_Q] (complete application): the actual
         D-DataConstructor step; at every step [Θ' = Θ], [M' = M],
         [S' = St4 · (ρB[2], Leaf)], [i = 2], [f = ⟨3⟩(⟨1⟩)], (R1)–(R3)
         ([exdr_Facts], via [exdr_facts]).
       - [exdr_root_readings] (read from that conclusion): one [DCRestores]
         instance at [(Node,1)] and at [ε], [DCPostBound] at [ε] and
         [(Node,1)], [DCAncestorBound] at the pending [L_o^{R_o}]
         (destination prefix [(MkBox,1) ≠ ε]), [0 ≤ 2].
    5. [exdr_restricted_restored] (complete application, [dcr_occurrence]):
       at [R_x ∈ Q], [D₀] holds [Unstarted] and its output observes [φ];
       [D_step] holds no key and its output has no observation; at
       [R_o ∉ Q] both observe [Lc3^ρB].
    6. [Q = ∅].
       - [exdr_hyps0], [exdr_root_facts_empty] (complete application): the
         contract built directly with [restriction_empty].
       - [exdr_cfg], [exdr_cfg_facts] (complete application of
         [cfg_dc_hyps] then [dc_root_facts]): the configuration
         [⟨Θh; St4; M4; E[Leaf Lc3^ρB]⟩ : Box] at the witness [tBz] with the
         bootstrap binding [(R_o, L_o, Box)].

    Gaps.
    - Every consumable ancestor bound is tight ([1 ≤ 1]): strict room for
      a consumable at a proper prefix needs a later payload index than the
      consumable's end (e.g. the payload of a second nested [Node] after an
      earlier consumable sibling); no existing state has it and none is
      built. The strict instances are pending ([0 ≤ 2]).
    - [ancestor_entry]'s induction step (a destination two or more keys
      below the prefix, [|α| ≥ 2]) is not exercised: no witness has a
      T-DataConstructor at [R_o.(MkBox,1).(Node,1)] (or deeper) reading the
      root's [C], [A], [N], [U] with [StoreWF] at the root. Only the base
      case runs, at [|α| = 1].
    - Both [J] are nullary ([Leaf], [MkP]: [m = 0], [p = 0]). No [p > 0] or
      field-consuming constructor stands at a nonempty destination prefix
      in a state with [StoreWF]; at [t8] and [tK] the destination is a
      region root, where the lemma is vacuous.
    - [dc_root_facts] is read at [tBz]'s [Leaf] only. Its (R3) is read at a
      pending member; the consumable ancestor is read through
      [lem_ancestor_clear] at [exfc_t1], for which no [PresHyps] is built.
      (R1) item 4 is the one retained consumable of
      [Examples.ConstructorRestores], tight.
    - Local [Θ]: [Θ_J] is the root's at both [J]; no T-LetRegion node.
    - [Q] is one region of type [P] (one path), in [Θ]; [D_step] itself
      holds no unstarted key. [E] has one let layer; [FD = []].
    - lem:ancestry-bound: no walk longer than three links; the walk's
      links are all at [ρB] (necessarily: a walk stays at one position).
      The unresolved prefix ancestor is an observation, not an application. *)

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
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores.

(** Two computed values of an option agree. *)
Lemma exdr_pin {A} (x : option A) a b : x = Some a → x = Some b → a = b.
Proof. congruence. Qed.

(** ** 1. lem:ancestor-clear, a consumable at a proper prefix: the [MkP] of [exfc_t1] *)

Lemma exdr_end_lpr : EndOf DD Θh exfc_S exfc_M lpr (cTree 3 1).
Proof. exists (cTree 0 0), Tree. split_and!; [exact exfc_res_lpr|tyat|exact exfc_vwf_lpr]. Qed.

Lemma exdr_lpr_NU : lpr ∈ N0 ∪ exfc_U0.
Proof. apply elem_of_union_r. exact exfc_lpr_U0. Qed.

Lemma exdr_Lb_NU : lr Lb ∈ N0 ∪ exfc_U0.
Proof. apply elem_of_union_l. exact exfc_Lb_N0. Qed.

Lemma exdr_lpr_notN : lpr ∉ N0.
Proof. unfold N0. by_decide. Qed.

(** lem:ancestor-clear at the [MkP L^{R.(Node,1)}] of [exfc_t1]'s [[0]]
    (complete source-theorem application, [lem_ancestor_clear]): [i = 1],
    [CF = ∅] (unique). The consumable [Lpr^R ∈ U] (not in [N]) stands at
    the proper prefix [R.ε], [α = (Node,1)]. Its traversal over [S] is the
    written [Node(MkP, Leaf, Leaf)], [EndOf = ⟨3⟩(⟨1⟩)]; that is its only
    member boundary, and its projection along [α] is [⟨1⟩], root index
    [1 ≤ 1 = i]: tight. *)
Example exdr_consumable_prefix :
  lpr ∈ exfc_U0 ∧ lpr ∉ N0 ∧ pos_extend pR [κN1] = loc_pos lf ∧
  EndOf DD Θh exfc_S exfc_M lpr (cTree 3 1) ∧ proj (cTree 3 1) [κN1] = Some (cP 1) ∧
  ∃ i CF, i = 1 ∧ CF = ∅ ∧ MRes DD Θh exfc_M lf (CMk i CF) ∧ (∀ c, MRes DD Θh exfc_M lf c → c = CMk i CF) ∧
    (∃ cb, MemBoundary DD Θh exfc_S exfc_M N0 exfc_U0 lpr cb) ∧
    ∀ cb, MemBoundary DD Θh exfc_S exfc_M N0 exfc_U0 lpr cb →
      cb = cTree 3 1 ∧ ∃ cbα, proj cb [κN1] = Some cbα ∧ cbα = cP 1 ∧ cur_idx cbα ≤ i.
Proof.
  exfc_onP (@lem_ancestor_clear DD []) H.
  destruct H as (i & CF & Hcl & Hu & Hall).
  pose proof (Hu _ exfc_res_lf) as Hi. injection Hi as <- <-.
  destruct (Hall pR [κN1] Lpr eq_refl ltac:(done) exdr_lpr_NU ltac:(eexists; exact exfc_res_lpr)) as [Hex Hb].
  split_and!; [exact exfc_lpr_U0|exact exdr_lpr_notN|reflexivity|exact exdr_end_lpr|reflexivity|].
  exists 1, ∅. split_and!; [reflexivity|reflexivity|exact Hcl|exact Hu|exact Hex|].
  intros cb Hcb.
  destruct (exfc_bound_cases lpr cb exdr_lpr_NU Hcb) as [[Hn _]|[[Hn _]|[_ ->]]]; [discriminate Hn|discriminate Hn|].
  split; [reflexivity|]. destruct (Hb _ Hcb) as (cbα & Hp & Hle). exists cbα.
  pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cTree 3 1) [κN1] = Some (cP 1))) as ->.
  split_and!; [reflexivity|reflexivity|exact Hle].
Qed.

(** The consumable reading alone ([ancestor_clear_consumable], complete
    application): every [EndOf(Lpr^R)] over [S] is [⟨3⟩(⟨1⟩)] and projects
    to root index [1 ≤ 1]. *)
Example exdr_consumable_reading :
  ∃ ex, EndOf DD Θh exfc_S exfc_M lpr ex ∧
    ∀ ex', EndOf DD Θh exfc_S exfc_M lpr ex' →
      ex' = cTree 3 1 ∧ ∃ exα, proj ex' [κN1] = Some exα ∧ exα = cP 1 ∧ cur_idx exα ≤ 1.
Proof.
  exfc_onP (@ancestor_clear_consumable DD []) H.
  destruct (H (cP 1) pR [κN1] Lpr exfc_res_lf eq_refl ltac:(done) exfc_lpr_U0) as (ex & Hex & Hall).
  exists ex. split; [exact Hex|]. intros ex' Hex'.
  pose proof (EndOf_functional _ _ _ _ _ DD_wf exfc_unique Hex' exdr_end_lpr) as ->. split; [reflexivity|].
  destruct (Hall _ Hex') as (exα & Hp & Hle). exists exα.
  pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cTree 3 1) [κN1] = Some (cP 1))) as ->.
  split_and!; [reflexivity|reflexivity|exact Hle].
Qed.

(** ** 2. lem:ancestor-clear, pending members at a proper prefix *)

Lemma exdr_lo0_NB0 : lo0 ∈ NB0.
Proof. unfold NB0. set_solver. Qed.

Lemma exdr_lo0_NU : lo0 ∈ NB0 ∪ UB0.
Proof. apply elem_of_union_l. exact exdr_lo0_NB0. Qed.

(** [ancestor_clear_pending] at the [Leaf Lc3^ρB] of [tBz]'s [[0]]
    (complete application; destination at the nonempty prefix
    [ρB = R_o.(MkBox,1)], [i = 2]): the pending [L_o^{R_o} ∈ N] at the
    proper prefix [R_o.ε], [α = (MkBox,1)]. [M(L_o^{R_o}) = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)]
    (unique), its projection along [α] is [⟨0⟩(⟨0⟩)], root index
    [0 ≤ 2]: strict. *)
Example exdr_pending_prefix :
  lo0 ∈ NB0 ∧ pos_extend pR0 [κB1] = loc_pos lc3 ∧ MRes DD Θh M4 lc3 (cTree 2 1) ∧
  MRes DD Θh M4 lo0 (cBox 0 0 0 0) ∧ proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0) ∧
  (∀ cx', MRes DD Θh M4 lo0 cx' →
     cx' = cBox 0 0 0 0 ∧ ∃ cxα, proj cx' [κB1] = Some cxα ∧ cxα = cTree 0 0 ∧ cur_idx cxα ≤ 2) ∧
  cur_idx (cTree 0 0) < 2.
Proof.
  exfc_on4 (@ancestor_clear_pending DD []) H.
  destruct (H (cTree 2 1) pR0 [κB1] Lo M4_res_lc3 eq_refl ltac:(done) exdr_lo0_NB0) as (cx & Hcx & Hall).
  split_and!; [exact exdr_lo0_NB0|reflexivity|exact M4_res_lc3|exact M4_res_lo0|reflexivity| |simpl; lia].
  intros cx' Hcx'. pose proof (MRes_functional _ _ _ _ M4_unique Hcx' M4_res_lo0) as ->. split; [reflexivity|].
  destruct (Hall _ Hcx') as (cxα & Hp & Hle). exists cxα.
  pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0))) as ->.
  split_and!; [reflexivity|reflexivity|exact Hle].
Qed.

(** [ancestor_clear_core] at the same [Leaf] (complete application): the
    entry witnesses. [E = A(R_o.ε) = L_o^{R_o}] (pending; here the entry is
    the member itself), [M(E) = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)], which is its frontier and
    its only frontier, [M(E)↓(MkBox,1) = ⟨0⟩(⟨0⟩)] with root index [0 ≤ 2];
    a member boundary exists and every one projects at or below [2]. *)
Example exdr_core_entry :
  (∃ E cE cα, E = lo0 ∧ cE = cBox 0 0 0 0 ∧ cα = cTree 0 0 ∧
     ObsAt DD Θh AB0 pR0 (OLoc E) ∧ E ∈ NB0 ∧ MRes DD Θh M4 E cE ∧ Front DD Θh St4 M4 NB0 E cE ∧
     (∀ cf, Front DD Θh St4 M4 NB0 E cf → cf = cE) ∧ proj cE [κB1] = Some cα ∧ cur_idx cα ≤ 2) ∧
  (∃ cb, MemBoundary DD Θh St4 M4 NB0 UB0 lo0 cb) ∧
  (∀ cb, MemBoundary DD Θh St4 M4 NB0 UB0 lo0 cb → ∃ cbα, proj cb [κB1] = Some cbα ∧ cur_idx cbα ≤ 2).
Proof.
  exfc_on4 (@ancestor_clear_core DD []) H.
  destruct (H (cTree 2 1) pR0 [κB1] Lo M4_res_lc3 eq_refl ltac:(done) exdr_lo0_NU ltac:(eexists; exact M4_res_lo0))
    as ((E & cE & cα & HE & HEN & HcE & HFr & HFu & Hp & Hle) & _ & Hex & Hall).
  assert (Ho : OLoc E = OLoc lo0).
  { unfold ObsAt in HE. eapply Observe_functional; [exact HE|exact obs_lo0]. }
  injection Ho as ->.
  pose proof (MRes_functional _ _ _ _ M4_unique HcE M4_res_lo0) as ->.
  pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0))) as ->.
  split_and!; [|exact Hex|exact Hall].
  exists lo0, (cBox 0 0 0 0), (cTree 0 0). split_and!; try reflexivity; assumption.
Qed.

(** [ancestor_entry] at the same [Leaf] (complete application, on the
    branch [ccb_branch] exhibits through the root input and [J]'s input):
    the induction's base case, [α = (MkBox,1)] of length one. The entry
    [E = L_o^{R_o} ∈ N] with [M(E)↓α = ⟨0⟩(⟨0⟩)], [0 ≤ 2], and the
    T-DataConstructor on the branch the descent ends at, whose destination
    at [R_o.ε] in [N] is [L_o^{R_o}] (the [MkBox]). *)
Example exdr_entry_base :
  ∃ Sb E cE cα cz, Branch tBz Sb ∧ MkBnd [0] SIn ∈ Sb ∧ E = lo0 ∧ cE = cBox 0 0 0 0 ∧ cα = cTree 0 0 ∧
    ObsAt DD Θh AB0 pR0 (OLoc E) ∧ E ∈ NB0 ∧ MRes DD Θh M4 E cE ∧ proj cE [κB1] = Some cα ∧ cur_idx cα ≤ 2 ∧
    DestAt (DD := DD) tBz cz lo0 ∧ MkBnd cz SIn ∈ Sb.
Proof.
  destruct (ccb_branch (DD := DD) (FD := []) tBz Θh GB0 ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl [0] [] [] [] Θh GB0
    ΩB0 Leaf lc3 [] (MkLTy Tree lc3) ΩBz HJ4) as (Sb & HS & _ & HJS).
  exfc_on4 (@ancestor_entry DD []) H.
  destruct (H (cTree 2 1) Sb HS HJS M4_res_lc3 [κB1] ltac:(done) pR0 eq_refl)
    as (E & cE & cα & HE & HEN & HcE & Hp & Hle & cz & z & Hd & HczS & HzN).
  assert (Ho : OLoc E = OLoc lo0).
  { unfold ObsAt in HE. eapply Observe_functional; [exact HE|exact obs_lo0]. }
  injection Ho as ->.
  pose proof (MRes_functional _ _ _ _ M4_unique HcE M4_res_lo0) as ->.
  pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0))) as ->.
  assert (z = Lo) as ->.
  { change (MkLoc z pR0 ∈ NB0) in HzN. unfold NB0 in HzN. set_unfold in HzN.
    repeat match type of HzN with _ ∨ _ => destruct HzN as [HzN|HzN] end; first [by injection HzN|discriminate HzN]. }
  exists Sb, lo0, (cBox 0 0 0 0), (cTree 0 0), cz.
  split_and!; [exact HS|exact HJS|reflexivity|reflexivity|reflexivity|exact HE|exact HEN|exact HcE|reflexivity
    |exact Hle|exact Hd|exact HczS].
Qed.

(** The same two readings at the [MkP] of [exfc_t1] (complete
    applications): the pending [L^R ∈ N] at the proper prefix [R.ε] of
    [L^{R.(Node,1)}]: [M(L^R) = ⟨3⟩(⟨1⟩)], projection [⟨1⟩], [1 ≤ 1]
    (tight); and the core's entry for the consumable member [Lpr^R]:
    [E = L^R] (another atom than the member), [M(E)↓(Node,1) = ⟨1⟩]. *)
Example exdr_pending_prefix_mkp :
  lr Lb ∈ N0 ∧ pos_extend pR [κN1] = loc_pos lf ∧
  (∀ cx', MRes DD Θh exfc_M (lr Lb) cx' →
     cx' = cTree 3 1 ∧ ∃ cxα, proj cx' [κN1] = Some cxα ∧ cxα = cP 1 ∧ cur_idx cxα ≤ 1) ∧
  ∃ E cE cα, E = lr Lb ∧ cE = cTree 3 1 ∧ cα = cP 1 ∧ E ≠ lpr ∧
    ObsAt DD Θh (Ac Lb) pR (OLoc E) ∧ E ∈ N0 ∧ MRes DD Θh exfc_M E cE ∧ Front DD Θh exfc_S exfc_M N0 E cE ∧
    (∀ cf, Front DD Θh exfc_S exfc_M N0 E cf → cf = cE) ∧ proj cE [κN1] = Some cα ∧ cur_idx cα ≤ 1.
Proof.
  split_and!; [exact exfc_Lb_N0|reflexivity| |].
  - exfc_onP (@ancestor_clear_pending DD []) H.
    destruct (H (cP 1) pR [κN1] Lb exfc_res_lf eq_refl ltac:(done) exfc_Lb_N0) as (cx & Hcx & Hall).
    intros cx' Hcx'. pose proof (MRes_functional _ _ _ _ exfc_unique Hcx' exfc_res_Lb) as ->. split; [reflexivity|].
    destruct (Hall _ Hcx') as (cxα & Hp & Hle). exists cxα.
    pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cTree 3 1) [κN1] = Some (cP 1))) as ->.
    split_and!; [reflexivity|reflexivity|exact Hle].
  - exfc_onP (@ancestor_clear_core DD []) H.
    destruct (H (cP 1) pR [κN1] Lpr exfc_res_lf eq_refl ltac:(done) exdr_lpr_NU ltac:(eexists; exact exfc_res_lpr))
      as ((E & cE & cα & HE & HEN & HcE & HFr & HFu & Hp & Hle) & _).
    assert (Ho : OLoc E = OLoc (lr Lb)).
    { unfold ObsAt in HE. eapply Observe_functional; [exact HE|exact exfc_obs_Lb]. }
    injection Ho as ->.
    pose proof (MRes_functional _ _ _ _ exfc_unique HcE exfc_res_Lb) as ->.
    pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cTree 3 1) [κN1] = Some (cP 1))) as ->.
    exists (lr Lb), (cTree 3 1), (cP 1). split_and!; try reflexivity; try assumption. discriminate.
Qed.

(** ** 3. lem:ancestry-bound at [St4], [M4], [CBr] *)

Lemma exdr_pred32 : Pred CBr lc2 lc3.
Proof. split; [reflexivity|]. right. left. exists Tree. reflexivity. Qed.
Lemma exdr_pred21 : Pred CBr lc1 lc2.
Proof. split; [reflexivity|]. left. exists Node. reflexivity. Qed.
Lemma exdr_pred10 : Pred CBr lout lc1.
Proof. split; [reflexivity|]. right. right. eexists _, _, _. reflexivity. Qed.

(** The predecessor walk from [Lc3^ρB]: an [after] link, an [advanceTags]
    link, an [advanceField] link, to the chain root [L_o^ρB]. *)
Lemma exdr_walk : rtc (λ a b, Pred CBr b a) lc3 lout.
Proof.
  eapply rtc_l; [exact exdr_pred32|]. eapply rtc_l; [exact exdr_pred21|]. eapply rtc_l; [exact exdr_pred10|].
  apply rtc_refl.
Qed.

(** [lem_ancestry_bound] at this state, every hypothesis discharged
    ([⊢data], the write log, all of [StoreWF], [MWF], [M] defined at both
    locations); the exhibited resolutions are the given ones (functional). *)
Lemma exdr_ab ly lx π1 cx cy :
  MRes DD Θh M4 lx cx → MRes DD Θh M4 ly cy → ConstrAncestor CBr ly lx →
  pos_path (loc_pos lx) = pos_path (loc_pos ly) ++ π1 →
  ∃ c1, proj cy π1 = Some c1 ∧ cur_idx c1 ≤ cur_idx cx.
Proof.
  intros Hx Hy Ha Hp.
  destruct (lem_ancestry_bound (DD := DD) (Θ := Θh) St4 ΣB0 CBr AB0 NB0 UB0 M4 ly lx π1 DD_wf wlog4 storewf4 M4_wf
    ltac:(by eexists) ltac:(by eexists) Ha Hp) as (cx' & cy' & c1 & Hx' & Hy' & Hc1 & Hle & _).
  rewrite (MRes_functional _ _ _ _ M4_unique Hx Hx'), (MRes_functional _ _ _ _ M4_unique Hy Hy'). by exists c1.
Qed.

(** (a) Reflexive (complete application): [Lc3^ρB] is its own ancestor,
    [π₁ = ε], [2 ≤ 2]. *)
Example exdr_ancestry_refl :
  ConstrAncestor CBr lc3 lc3 ∧ ∃ c1, proj (cTree 2 1) [] = Some c1 ∧ c1 = cTree 2 1 ∧ cur_idx c1 ≤ 2.
Proof.
  split; [apply ConstrAncestor_refl|].
  destruct (exdr_ab lc3 lc3 [] _ _ M4_res_lc3 M4_res_lc3 (ConstrAncestor_refl CBr lc3) eq_refl) as (c1 & Hc1 & Hle).
  exists c1. pose proof (exdr_pin _ _ _ Hc1 (eq_refl : proj (cTree 2 1) [] = Some (cTree 2 1))) as ->.
  split_and!; [reflexivity|reflexivity|exact Hle].
Qed.

(** (b) Same-position chains (complete applications). Three links from
    [Lc3^ρB] to [L_o^ρB]: [pred_walk_resolved] resolves both ends from
    realization alone (the walk is not empty: [L_o ≠ Lc3]);
    [M(L_o^ρB) = ⟨0⟩(⟨0⟩)], root index [0 ≤ 2] (strict). One link, to
    [Lc2^ρB]: [1 ≤ 2]. *)
Example exdr_ancestry_chain :
  rtc (λ a b, Pred CBr b a) lc3 lout ∧ lout ≠ lc3 ∧
  (MDef DD Θh M4 lc3 ∧ MDef DD Θh M4 lout) ∧
  ConstrAncestor CBr lout lc3 ∧
  (∃ c1, proj (cTree 0 0) [] = Some c1 ∧ c1 = cTree 0 0 ∧ cur_idx c1 ≤ 2 ∧ cur_idx c1 < 2) ∧
  ConstrAncestor CBr lc2 lc3 ∧
  (∃ c1, proj (cTree 1 1) [] = Some c1 ∧ c1 = cTree 1 1 ∧ cur_idx c1 ≤ 2).
Proof.
  assert (Hne : lout ≠ lc3) by discriminate.
  assert (Hw2 : rtc (λ a b, Pred CBr b a) lc3 lc2) by (eapply rtc_l; [exact exdr_pred32|apply rtc_refl]).
  assert (Hd : MDef DD Θh M4 lc3 ∧ MDef DD Θh M4 lout).
  { destruct (pred_walk_resolved (DD := DD) (Θ := Θh) St4 CBr M4 lc3 lout creal_St4 exdr_walk) as [He|Hd];
      [by destruct Hne|exact Hd]. }
  split_and!; [exact exdr_walk|exact Hne|exact (proj1 Hd)|exact (proj2 Hd)
    |exact (ConstrAncestor_chain CBr lc3 lout exdr_walk)| |exact (ConstrAncestor_chain CBr lc3 lc2 Hw2)|].
  - destruct (exdr_ab lout lc3 [] _ _ M4_res_lc3 M4_res_lout (ConstrAncestor_chain CBr lc3 lout exdr_walk) eq_refl)
      as (c1 & Hc1 & Hle).
    exists c1. pose proof (exdr_pin _ _ _ Hc1 (eq_refl : proj (cTree 0 0) [] = Some (cTree 0 0))) as ->.
    split_and!; [reflexivity|reflexivity|exact Hle|simpl; lia].
  - destruct (exdr_ab lc2 lc3 [] _ _ M4_res_lc3 M4_res_lc2 (ConstrAncestor_chain CBr lc3 lc2 Hw2) eq_refl)
      as (c1 & Hc1 & Hle).
    exists c1. pose proof (exdr_pin _ _ _ Hc1 (eq_refl : proj (cTree 1 1) [] = Some (cTree 1 1))) as ->.
    split_and!; [reflexivity|reflexivity|exact Hle].
Qed.

(** (c) Proper-prefix ancestry (complete application), both resolutions
    exhibited: [L_o^ρB] (zero links) and its ancestor [L_o^{R_o}] at the
    shorter path, [π₁ = (MkBox,1)]. [M] holds a key at [L_o^{R_o}] and none
    at [L_o^ρB], which resolves through that key:
    [M(L_o^{R_o}) = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)], [M(L_o^ρB) = ⟨0⟩(⟨0⟩)], and
    [M(L_o^{R_o})↓(MkBox,1) = M(L_o^ρB)] ([ancestry_prefix_eq], component),
    [0 ≤ 0]. *)
Example exdr_ancestry_prefix :
  M4 !! lo0 = Some (cBox 0 0 0 0) ∧ M4 !! lout = None ∧
  MRes DD Θh M4 lout (cTree 0 0) ∧ MRes DD Θh M4 lo0 (cBox 0 0 0 0) ∧
  ConstrAncestor CBr lo0 lout ∧
  (∃ c1, proj (cBox 0 0 0 0) [κB1] = Some c1 ∧ c1 = cTree 0 0 ∧ cur_idx c1 ≤ 0) ∧
  proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0).
Proof.
  assert (Ha : ConstrAncestor CBr lo0 lout).
  { apply (ConstrAncestor_prefix CBr lout lout lo0 [κB1]); [apply rtc_refl|reflexivity|reflexivity|done|reflexivity]. }
  split_and!; [reflexivity|reflexivity|exact M4_res_lout|exact M4_res_lo0|exact Ha| |].
  - destruct (exdr_ab lo0 lout [κB1] _ _ M4_res_lout M4_res_lo0 Ha eq_refl) as (c1 & Hc1 & Hle).
    exists c1. pose proof (exdr_pin _ _ _ Hc1 (eq_refl : proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0))) as ->.
    split_and!; [reflexivity|reflexivity|exact Hle].
  - exact (ancestry_prefix_eq (DD := DD) (Θ := Θh) M4 lout lo0 [κB1] _ _ M4_wf eq_refl eq_refl eq_refl
      M4_res_lout M4_res_lo0).
Qed.

(** (c') A prefix move of two keys (complete application): the written
    payload's location [L_o^{ρB.(Node,1)}] and [L_o^{R_o}],
    [π₁ = (MkBox,1).(Node,1)]; [M(L_o^{R_o})↓π₁ = ⟨0⟩ = M(L_o^{ρB.(Node,1)})],
    [0 ≤ 0]. *)
Example exdr_ancestry_prefix2 :
  ConstrAncestor CBr lo0 loutN ∧ MRes DD Θh M4 loutN (cP 0) ∧
  ∃ c1, proj (cBox 0 0 0 0) [κB1; κN1] = Some c1 ∧ c1 = cP 0 ∧ cur_idx c1 ≤ 0.
Proof.
  assert (Ha : ConstrAncestor CBr lo0 loutN).
  { apply (ConstrAncestor_prefix CBr loutN loutN lo0 [κB1; κN1]);
      [apply rtc_refl|reflexivity|reflexivity|done|reflexivity]. }
  split_and!; [exact Ha|exact M4_res_loutN|].
  destruct (exdr_ab lo0 loutN [κB1; κN1] _ _ M4_res_loutN M4_res_lo0 Ha eq_refl) as (c1 & Hc1 & Hle).
  exists c1. pose proof (exdr_pin _ _ _ Hc1 (eq_refl : proj (cBox 0 0 0 0) [κB1; κN1] = Some (cP 0))) as ->.
  split_and!; [reflexivity|reflexivity|exact Hle].
Qed.

(** (d) The composition (complete application): three links from
    [Lc3^ρB] to [L_o^ρB], then the move to [L_o^{R_o}];
    [M(L_o^{R_o})↓(MkBox,1) = ⟨0⟩(⟨0⟩)], root index [0 ≤ 2] (strict).
    [ConstrAncestor_cases] returns the walk's far end at [ρB] and the
    move's suffix (component); [ancestry_chain_le], [ancestry_bound_core]
    and [ancestry_bound_proj] at the same data (components). *)
Example exdr_ancestry_compose :
  ConstrAncestor CBr lo0 lc3 ∧
  (∃ c1, proj (cBox 0 0 0 0) [κB1] = Some c1 ∧ c1 = cTree 0 0 ∧ cur_idx c1 ≤ 2 ∧ cur_idx c1 < 2) ∧
  (∃ la, rtc (λ a b, Pred CBr b a) lc3 la ∧ loc_pos la = ρB ∧
     (lo0 = la ∨ ∃ π1, π1 ≠ [] ∧ loc_atom lo0 = loc_atom la ∧ [κB1] = [] ++ π1)) ∧
  cur_idx (cTree 0 0) ≤ cur_idx (cTree 2 1) ∧
  (∃ c1, proj (cBox 0 0 0 0) [κB1] = Some c1 ∧ cur_idx c1 ≤ 2) ∧
  (∀ c', proj (cBox 0 0 0 0) [κB1] = Some c' → cur_idx c' ≤ 2).
Proof.
  assert (Ha : ConstrAncestor CBr lo0 lc3).
  { apply (ConstrAncestor_prefix CBr lc3 lout lo0 [κB1]); [exact exdr_walk|reflexivity|reflexivity|done|reflexivity]. }
  split_and!; [exact Ha| | | | |].
  - destruct (exdr_ab lo0 lc3 [κB1] _ _ M4_res_lc3 M4_res_lo0 Ha eq_refl) as (c1 & Hc1 & Hle).
    exists c1. pose proof (exdr_pin _ _ _ Hc1 (eq_refl : proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0))) as ->.
    split_and!; [reflexivity|reflexivity|exact Hle|simpl; lia].
  - destruct (ConstrAncestor_cases CBr lo0 lc3 Ha) as (la & Hw & Hpos & Hcase). exists la.
    split_and!; [exact Hw|exact Hpos|].
    destruct Hcase as [->|(π1 & Hne & Hat & _ & Hp)]; [by left|right]. exists π1. by split_and!.
  - exact (ancestry_chain_le (DD := DD) (Θ := Θh) St4 CBr M4 lc3 lout St4_wo creal_St4 M4_wf exdr_walk _ _
      M4_res_lc3 M4_res_lout).
  - exact (ancestry_bound_core (DD := DD) (Θ := Θh) St4 CBr M4 lo0 lc3 [κB1] _ _ St4_wo creal_St4 M4_wf Ha eq_refl
      M4_res_lc3 M4_res_lo0).
  - intros c' Hc'. exact (ancestry_bound_proj (DD := DD) (Θ := Θh) St4 CBr M4 lo0 lc3 [κB1] _ _ c' St4_wo creal_St4
      M4_wf Ha eq_refl M4_res_lc3 M4_res_lo0 Hc').
Qed.

(** A prefix ancestor at which [M] is not defined (labelled observation,
    predicate-only; the theorem's hypothesis is unavailable):
    [Lc3^{R_o.ε}] is a construction ancestor of [Lc3^ρB] (zero links, the
    move along [(MkBox,1)]), [M] is defined at [Lc3^ρB] and holds its only
    [Lc3] key there, so nothing resolves [Lc3] at the shorter path. *)
Example exdr_ancestor_unresolved :
  ConstrAncestor CBr (MkLoc Lc3 pR0) lc3 ∧ MDef DD Θh M4 lc3 ∧ ¬ MDef DD Θh M4 (MkLoc Lc3 pR0).
Proof.
  split_and!.
  - apply (ConstrAncestor_prefix CBr lc3 lc3 (MkLoc Lc3 pR0) [κB1]); [apply rtc_refl|reflexivity|reflexivity|done|reflexivity].
  - eexists. exact M4_res_lc3.
  - intros (c & π0 & π1 & τR & τ0 & c0 & HM & Hp & _).
    cbn [loc_pos loc_atom pos_path pos_region] in HM, Hp. symmetry in Hp. apply app_eq_nil in Hp as [-> _].
    assert (Hn : M4 !! MkLoc Lc3 (MkPos Ro []) = None) by reflexivity. rewrite Hn in HM. discriminate HM.
Qed.

(** The same theorem at [exfc_t1]'s state (complete application): one
    [after] link from the pending [L^R] to the consumable [Lpr^R], an
    earlier value in the same region: [0 ≤ 3], strict. *)
Example exdr_ancestry_after :
  Pred exfc_C0 lpr (lr Lb) ∧ ConstrAncestor exfc_C0 lpr (lr Lb) ∧
  ∃ cx cy c1, cx = cTree 3 1 ∧ cy = cTree 0 0 ∧ MRes DD Θh exfc_M (lr Lb) cx ∧ MRes DD Θh exfc_M lpr cy ∧
    proj cy [] = Some c1 ∧ cur_idx c1 ≤ cur_idx cx ∧ cur_idx c1 < cur_idx cx.
Proof.
  assert (Hp : Pred exfc_C0 lpr (lr Lb)) by (split; [reflexivity|]; right; left; exists Tree; reflexivity).
  assert (Ha : ConstrAncestor exfc_C0 lpr (lr Lb)).
  { apply ConstrAncestor_chain. eapply rtc_l; [exact Hp|apply rtc_refl]. }
  split_and!; [exact Hp|exact Ha|].
  destruct (lem_ancestry_bound (DD := DD) (Θ := Θh) exfc_S exfc_Σ0 exfc_C0 (Ac Lb) N0 exfc_U0 exfc_M lpr (lr Lb) []
    DD_wf exfc_wlog exfc_storewf exfc_mwf ltac:(eexists; exact exfc_res_Lb) ltac:(eexists; exact exfc_res_lpr) Ha
    eq_refl) as (cx & cy & c1 & Hx & Hy & Hc1 & Hle & _).
  pose proof (MRes_functional _ _ _ _ exfc_unique Hx exfc_res_Lb) as ->.
  pose proof (MRes_functional _ _ _ _ exfc_unique Hy exfc_res_lpr) as ->.
  exists (cTree 3 1), (cTree 0 0), c1. split_and!; try reflexivity; try assumption.
  rewrite proj_nil in Hc1. injection Hc1 as <-. simpl. lia.
Qed.

(** ** 4–6. The rooted [Leaf Lc3^ρB] of [tBz], under [let z = □ in …] *)

Definition exdr_Q : gset Region := {[Rx]}.
Definition exdr_E : Ctx := CLet vzB (MkLTy Tree lc3) CHole eBw.
Definition exdr_Droot : rtree TLabel := rq_tree exdr_Q tBz.
Definition exdr_D0 : rtree TLabel := rq_tree exdr_Q tBleaf.
Definition exdr_Utgt : LocSet := {[lo0]}.
Definition exdr_bO : Boot := MkBoot Ro Lo Box.
Notation exdr_eL := (EData Leaf lc3 []).
Notation exdr_tL := (MkLTy Tree lc3).

Ltac exdr_or H := repeat match type of H with _ ∨ _ => destruct H as [H|H] | False => destruct H end.

Lemma exdr_fill : fill exdr_E exdr_eL = eBz.
Proof. reflexivity. Qed.

Lemma exdr_valid_leaf : TValid DD [] tBleaf.
Proof. apply (TValid_subtree (DD := DD) (FD := []) tBz [0]); [exact valid_tBz|reflexivity]. Qed.

(** *** Containment and adequacy at [D_step]'s input *)

Lemma exdr_static_names a : StaticOcc GB0 ΩB0 a → a ∈ [NAtom Lo; NRegion Ro; NAtom Lc1; NAtom Lc2; NAtom Lc3].
Proof.
  unfold StaticOcc, GB0, ΩB0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold ΣB0 in Hl. set_unfold in Hl.
    exdr_or Hl; subst l; cbn in Ha; set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold CBr in Hl. map_cases Hl; cbn in Ha; set_solver.
  - destruct H as (R & s & HR & Ho). unfold AB0 in HR. apply lookup_singleton_Some in HR as [<- <-].
    destruct Ho as [->|(π & L & Hf & ->)]; [set_solver|].
    unfold fB, fam_point in Hf.
    repeat case_decide; first [injection Hf as <-|apply fam_const_Some in Hf as [-> _]]; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold NB0 in Hl. set_unfold in Hl.
    exdr_or Hl; subst l; cbn in Ha; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold UB0 in Hl. set_unfold in Hl.
    exdr_or Hl; subst l; cbn in Ha; set_solver.
Qed.

Lemma exdr_grounded : Grounded GB0 ΩB0 M4 eBz [].
Proof.
  intros a _ Ho. apply exdr_static_names in Ho. rewrite !elem_of_app.
  repeat (apply elem_of_cons in Ho as [->|Ho];
    [first [right; left; by_decide
           |left; apply elem_of_menv_names; exists lc1, (cTree 0 1); split; [reflexivity|by_decide]]|]).
  by apply elem_of_nil in Ho.
Qed.

Lemma exdr_frame_regions b e R : af_occ (judg_frame GB0 ΩB0 None (Some e) St4 M4 [] (Some b)) R → R = Ro.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exdr_static_names in Hs.
    repeat (apply elem_of_cons in Hs as [Hs|Hs]; [first [discriminate Hs|by injection Hs as ->]|]).
    by apply elem_of_nil in Hs.
  - unfold St4 in Hs. cbn in Hs. set_unfold in Hs. exdr_or Hs; first [by injection Hs as ->|by subst].
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (keys4 _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. reflexivity.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exdr_adq_loc l : pos_region (loc_pos l) = Ro → LocAdq DD Θh l.
Proof. intros Hl. exists Box. rewrite Hl. split; [reflexivity|by_decide]. Qed.

Lemma exdr_adq_eL : ExprAdq DD Θh exdr_eL.
Proof. split; [by apply exdr_adq_loc|apply Forall_nil_2]. Qed.

Lemma exdr_adq_eBz : ExprAdq DD Θh eBz.
Proof.
  unfold eBz, eBw, eBnode, eBf1, eBf2, eBx. cbn.
  repeat first [apply exdr_adq_loc; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma exdr_adequate b e :
  ExprAdq DD Θh e → Θh !! b_reg b = Some (b_ty b) → Declared DD (b_ty b) →
  Adequate DD Θh (judg_frame GB0 ΩB0 None (Some e) St4 M4 [] (Some b)).
Proof.
  intros He Hb Hd. split_and!.
  - intros R HR. rewrite (exdr_frame_regions b e R HR). by eexists.
  - intros b' [= <-]. rewrite Hb. by eexists.
  - apply Forall_singleton. exact He.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold GB0 in HR. cbn [tc_C] in HR.
    unfold cenv_starts in HR. apply elem_of_list_bind in HR as ([l le] & Hin & Hml).
    apply elem_of_map_to_list in Hml. unfold CBr in Hml. map_cases Hml; cbn in Hin; by apply elem_of_nil in Hin.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b' [= <-]. exact Hb.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold GB0 in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold CBr in Hl. map_cases Hl; cbn in Ht;
      first [by apply elem_of_nil in Ht
            |(apply elem_of_list_singleton in Ht as ->; exists Box; split_and!; [reflexivity|by_decide|by_decide])].
  - intros R HR. rewrite (exdr_frame_regions b e R HR). exists Box. split; [reflexivity|by_decide].
  - intros b' [= <-]. exact Hd.
Qed.

Lemma exdr_wfinv b e :
  ExprAdq DD Θh e → Θh !! b_reg b = Some (b_ty b) → Declared DD (b_ty b) → WfInv DD [] b Θh GB0 ΩB0 M4 St4 e.
Proof. intros He Hb Hd. split_and!; [exact wlog4|exact DD_wf|exact storewf4|by apply exdr_adequate]. Qed.

(** *** The restriction at [Q = {R_x}] *)

Lemma exdr_Rx_Q : Rx ∈ exdr_Q.
Proof. unfold exdr_Q. by apply elem_of_singleton. Qed.

Lemma exdr_Q_nonempty : exdr_Q ≠ ∅.
Proof. intros HQ. apply (not_elem_of_empty (C := gset Region) Rx). rewrite <-HQ. exact exdr_Rx_Q. Qed.

Lemma exdr_drop A : A !! Rx = None → a_drop exdr_Q A = A.
Proof.
  intros H. apply map_eq. intros R. rewrite a_drop_lookup. destruct (decide (R ∈ exdr_Q)) as [HR|]; [|done].
  unfold exdr_Q in HR. apply elem_of_singleton in HR as ->. by rewrite H.
Qed.

Lemma exdr_rs_leaf : rs_tree exdr_Q tBleaf = tBleaf.
Proof.
  unfold tBleaf, Examples.TypingLib.leaf. rewrite rs_tree_node. cbn [fmap list_fmap].
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al, ΩB0, ΩBz. cbn [ac_A ac_N ac_U].
  rewrite !exdr_drop by reflexivity. reflexivity.
Qed.

Lemma exdr_D0_concl :
  tconcl exdr_D0 = JExp (MkEJ Θh GB0 (rq_al exdr_Q ΩB0) exdr_eL exdr_tL (rq_al exdr_Q ΩBz)).
Proof. reflexivity. Qed.

Lemma exdr_inert : InertJ Rx (tconcl exdr_D0).
Proof.
  rewrite exdr_D0_concl. cbn [InertJ]. unfold AlInert, CtxInert, rq_al, ΩB0, GB0.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region]. split_and!.
  - apply a_restore_new; [reflexivity|exact exdr_Rx_Q].
  - intros l Hl. unfold NB0 in Hl. set_unfold in Hl. exdr_or Hl; subst l; discriminate.
  - intros l Hl. unfold UB0 in Hl. set_unfold in Hl. exdr_or Hl; subst l; discriminate.
  - by_decide.
  - intros x s Hx. by rewrite lookup_empty in Hx.
  - intros l Hl. unfold ΣB0 in Hl. set_unfold in Hl. exdr_or Hl; subst l; discriminate.
  - intros k le Hk. unfold CBr in Hk. map_cases Hk; split; discriminate.
  - discriminate.
Qed.

Lemma exdr_unresolved Θ : Unresolved DD Θ M4 Rx.
Proof. intros L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). apply keys4 in HM. discriminate HM. Qed.

Lemma exdr_restriction : InertRestriction DD [] exdr_Q M4 tBleaf exdr_D0.
Proof.
  split_and!.
  - apply TValid_rq; [exact exdr_valid_leaf|]. intros R HR Hin. unfold exdr_Q in HR.
    apply elem_of_singleton in HR as ->. revert Hin. by_decide.
  - by eexists.
  - intros R HR. unfold exdr_Q in HR. apply elem_of_singleton in HR as ->. split; [exact exdr_inert|apply exdr_unresolved].
  - unfold exdr_D0. rewrite rs_rq_tree, exdr_rs_leaf. apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exdr_dis_root A A' : DischargedOutright (MkEJ Θh GB0 (MkAlCtx A NB0 UB0) eBz tBx (MkAlCtx A' ∅ {[lo0]})).
Proof.
  unfold DischargedOutright, Discharged. cbn [ej_in ej_out ac_N ac_U]. split; [set_solver|].
  intros l Hl. apply elem_of_singleton in Hl as ->. reflexivity.
Qed.

Lemma exdr_avoid_tBz : SubjAvoid exdr_Q (tconcl tBz).
Proof. intros R HR Hin. unfold exdr_Q in HR. apply elem_of_singleton in HR as ->. revert Hin. by_decide. Qed.

Lemma exdr_rooted : RootedAt DD [] bN M4 tBleaf exdr_Droot exdr_D0 exdr_Q [0].
Proof.
  split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold exdr_Droot, exdr_D0. rewrite subtree_at_rq. reflexivity.
  - exact exdr_restriction.
  - eexists. split; [reflexivity|]. split; [exact (exdr_dis_root _ _)|sb_ok].
Qed.

Lemma exdr_sort_restore Q A : AOfSort DD Θh A → AOfSort DD Θh (a_restore Q A).
Proof. intros H R f Hf. apply a_restore_cases in Hf as [Hf|(_ & _ & [=])]. by apply H. Qed.

(** lem:preservation-lv's contract at the [Leaf], [Q = {R_x}], [E ≠ □]:
    every field discharged; no configuration. The target pair is the
    root's output [(∅, {L_o^{R_o}})]. *)
Theorem exdr_hyps :
  PresHyps DD [] bN Θh St4 M4 exdr_E tBleaf exdr_Droot exdr_D0 exdr_Q [0] GB0 ΩB0 exdr_eL exdr_tL ΩBz ∅ exdr_Utgt.
Proof.
  constructor.
  - reflexivity.
  - exact exdr_valid_leaf.
  - apply exdr_wfinv; [exact exdr_adq_eL|reflexivity|by_decide].
  - split; [set_solver|]. intros l Hl. unfold exdr_Utgt in Hl. apply elem_of_singleton in Hl as ->. reflexivity.
  - exact exdr_grounded.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - exact exdr_rooted.
  - apply TValid_rq; [exact valid_tBz|exact exdr_avoid_tBz].
  - eexists _, _, _, _. split; [reflexivity|].
    change (AOfSort DD Θh (a_restore exdr_Q AB0)). apply exdr_sort_restore, AOfSort_AB0.
  - apply ClauseComplete_rq, cc_tBz.
  - exact M4_wf.
Qed.

(** *** The interface at the step, pinned *)

Definition exdr_Facts (Θ' : Theta) (S' : Store) (M' : MEnv) (r' : Expr) : Prop :=
  Θ' = Θh ∧ M' = M4 ∧ r' = EVal (VLoc lc3) ∧ S' = S4'' ∧
  MRes DD Θh M4 lc3 (CMk 2 CF4) ∧ (∀ c, MRes DD Θh M4 lc3 c → c = CMk 2 CF4) ∧
  MkAddr ρB 2 ∉ Store.addrs St4 ∧ WLog (AllocPos DD Θh M4) S4'' ∧ TagAt S4'' ρB 2 Leaf ∧
  TyAt DD Θh ρB Tree ∧ VWF DD S4'' ρB (CMk 2 CF4) Tree (cTree 3 1) ∧
  (∀ f', VWF DD S4'' ρB (CMk 2 CF4) Tree f' → f' = cTree 3 1) ∧
  DCRestores DD Θh St4 M4 lc3 Leaf Tree 2 CF4 (cTree 3 1) AB0 NBz UBz ∧
  DCPostBound DD St4 lc3 Leaf Tree 2 (cTree 3 1) ∧
  DCAncestorBound DD Θh St4 M4 lc3 NB0 UB0 2.

(** [dc_root_facts] at any contract for this [D_step] and any step of the
    redex: the existential [i], [CF], [f] are [2], [CF4], [⟨3⟩(⟨1⟩)]. *)
Lemma exdr_facts b Droot D0 Q p Nt Ut Θ' S' M' r' :
  PresHyps DD [] b Θh St4 M4 exdr_E tBleaf Droot D0 Q p GB0 ΩB0 exdr_eL exdr_tL ΩBz Nt Ut →
  BasicStep DD [] Θh St4 M4 exdr_E exdr_eL Θ' S' M' r' → exdr_Facts Θ' S' M' r'.
Proof.
  intros H Hs.
  destruct (dc_root_facts H Θ' S' M' r' Hs)
    as (i & CF & f & Hcl & Hu & -> & -> & -> & -> & Hfr & Hwl & Htag & HTy & Hf & Hfu & HR1 & HR2 & HR3).
  pose proof (Hu _ M4_res_lc3) as Hi. change (cTree 2 1) with (CMk 2 CF4) in Hi. injection Hi as <- <-.
  pose proof (Hfu _ leaf4_vwf) as <-.
  unfold exdr_Facts.
  split_and!; [reflexivity|reflexivity|reflexivity|reflexivity|exact Hcl|exact Hu|exact Hfr|exact Hwl|exact Htag
    |exact HTy|exact Hf|exact Hfu|exact HR1|exact HR2|exact HR3].
Qed.

Lemma exdr_step : BasicStep DD [] Θh St4 M4 exdr_E exdr_eL Θh S4'' M4 (EVal (VLoc lc3)).
Proof. exact (D_Data DD [] Θh St4 M4 exdr_E Leaf lc3 [] 2 CF4 M4_res_lc3). Qed.

(** ** 4. [dc_root_facts] with [Q ≠ ∅] under an outer let (complete application)

    [D_root = rq_tree {R_x} tBz] (the whole [let z = Leaf Lc3^ρB in …],
    [R_x ↦ φ] restored at every node), the occurrence at [[0]] is [D₀]'s
    own T-DataConstructor conclusion, [D_step = tBleaf] is its
    [{R_x}]-restriction; the step is the actual D-DataConstructor under
    [E = let z = □ in eBw]. Every step of the redex has the pinned facts. *)
Example exdr_root_facts_Q :
  exdr_Q ≠ ∅ ∧ exdr_E ≠ CHole ∧ fill exdr_E exdr_eL = eBz ∧
  label_at exdr_Droot [0] = Some (MkTLabel (RData [] [] [])
    (JExp (MkEJ Θh GB0 (rq_al exdr_Q ΩB0) exdr_eL exdr_tL (rq_al exdr_Q ΩBz)))) ∧
  BasicStep DD [] Θh St4 M4 exdr_E exdr_eL Θh S4'' M4 (EVal (VLoc lc3)) ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh St4 M4 exdr_E exdr_eL Θ' S' M' r' → exdr_Facts Θ' S' M' r'.
Proof.
  split_and!; [exact exdr_Q_nonempty|discriminate|reflexivity|reflexivity|exact exdr_step|].
  intros Θ' S' M' r' Hs. exact (exdr_facts _ _ _ _ _ _ _ _ _ _ _ exdr_hyps Hs).
Qed.

(** The three conclusions read (from the theorem's conclusion alone).
    (R1) at [(Node,1)], at [D_step]'s own outputs [A_o = AB0],
    [N_o = NBz], [U_o = UBz]: [A_o] observes [Lc3] there, not in [N_o],
    [M] resolves it to [⟨1⟩], no member of [N_o] stands there, and the
    retained consumable [L_o^{ρB.(Node,1)} ∈ U_o] has [M = ⟨0⟩], traversal
    over [S⁺] and [EndOf] over [S] both [⟨1⟩]; at [ε], [A_o] observes
    [Lc3^ρB], not in [N_o], and every [F⁺] is [f].
    (R2) [f(ε) = 3 > 2 = i]; [f(Node,1) = 1] above every written index of
    [S⁺] at [ρB.(Node,1)] and above its [MaxIdx]; the written indices of
    [S⁺(ρB)] below [3].
    (R3) the destination prefix is [(MkBox,1) ≠ ε]: at the pending member
    [L_o^{R_o}] of the proper prefix [R_o.ε], the member boundary
    [M(L_o^{R_o})] projects to [⟨0⟩(⟨0⟩)], root index [0 ≤ 2] (strict). *)
Example exdr_root_readings Θ' S' M' r' :
  exdr_Facts Θ' S' M' r' →
  (ObsAt DD Θh AB0 pN (OLoc lc3N) ∧ lc3N ∉ NBz ∧ MRes DD Θh M4 lc3N (cP 1) ∧ (∀ x, x ∈ NBz → loc_pos x ≠ pN) ∧
   ∃ cu eu, cu = cP 0 ∧ eu = cP 1 ∧ MRes DD Θh M4 loutN cu ∧ VWF DD S4'' pN cu P eu ∧ EndOf DD Θh St4 M4 loutN eu) ∧
  (ObsAt DD Θh AB0 ρB (OLoc lc3) ∧ lc3 ∉ NBz ∧ ∀ F, FPlus DD S4'' ρB (CMk 2 CF4) Tree F → F = cTree 3 1) ∧
  (root_at (cTree 3 1) [] = Some 3 ∧ 2 < 3 ∧ root_at (cTree 3 1) [κN1] = Some 1 ∧
   (∀ n, n ∈ written_at S4'' pN → n < 1) ∧ (Z.of_nat 1 > max_idx S4'' pN)%Z ∧
   (∀ n, n ∈ written_at S4'' ρB → n < 3)) ∧
  (MemBoundary DD Θh St4 M4 NB0 UB0 lo0 (cBox 0 0 0 0) ∧
   (∀ cb, MemBoundary DD Θh St4 M4 NB0 UB0 lo0 cb → ∃ cbα, proj cb [κB1] = Some cbα ∧ cur_idx cbα ≤ 2) ∧
   ∃ cbα, proj (cBox 0 0 0 0) [κB1] = Some cbα ∧ cbα = cTree 0 0 ∧ cur_idx cbα ≤ 2).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HR1 & HR2 & HR3).
  destruct (HR1 [κN1] PathOf_Tree_N1) as (iπ & τ' & Hiπ & Hτ' & _ & Hobs & HnN & Hres & _ & _ & _ & H3 & H4).
  pose proof (exdr_pin _ _ _ Hiπ excr_proj4) as ->.
  pose proof (TypeAt_functional _ _ _ _ Hτ' excr_ty_N1) as ->.
  destruct (H4 ltac:(done) Lo excr_loutN_UBz) as (cu & eu & Hcu & Hvu & _ & Heu & _).
  pose proof (MRes_functional _ _ _ _ M4_unique Hcu M4_res_loutN) as ->.
  pose proof (EndOf_functional _ _ _ _ _ DD_wf M4_unique Heu excr_end4) as ->.
  destruct (HR1 [] excr_Tree_nil) as (i0 & τ0 & _ & _ & _ & Hobs0 & HnN0 & _ & _ & _ & Hnil & _).
  destruct (Hnil eq_refl) as (_ & _ & HFu0).
  destruct HR2 as [(k & Hk & Hlt) Hb].
  pose proof (exdr_pin _ _ _ Hk (eq_refl : root_at (cTree 3 1) [] = Some 3)) as ->.
  destruct (Hb [κN1] PathOf_Tree_N1) as (k1 & Hk1 & Hw1 & Hm1).
  pose proof (exdr_pin _ _ _ Hk1 (eq_refl : root_at (cTree 3 1) [κN1] = Some 1)) as ->.
  destruct (Hb [] excr_Tree_nil) as (k0 & Hk0 & Hw0 & _).
  pose proof (exdr_pin _ _ _ Hk0 (eq_refl : root_at (cTree 3 1) [] = Some 3)) as ->.
  destruct (HR3 pR0 [κB1] Lo eq_refl ltac:(done) exdr_lo0_NU ltac:(eexists; exact M4_res_lo0)) as (_ & _ & Hall).
  assert (Hmb : MemBoundary DD Θh St4 M4 NB0 UB0 lo0 (cBox 0 0 0 0))
    by (left; split; [exact exdr_lo0_NB0|exact M4_res_lo0]).
  destruct (Hall _ Hmb) as (cbα & Hp & Hle).
  pose proof (exdr_pin _ _ _ Hp (eq_refl : proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0))) as ->.
  split_and!; [exact Hobs|exact HnN|exact Hres|exact (H3 ltac:(done))| |exact Hobs0|exact HnN0|exact HFu0
    |reflexivity|lia|reflexivity|exact Hw1|exact Hm1|exact Hw0|exact Hmb|exact Hall|].
  - exists (cP 0), (cP 1). split_and!; [reflexivity|reflexivity|exact Hcu|exact Hvu|exact Heu].
  - exists (cTree 0 0). split_and!; [reflexivity|reflexivity|exact Hle].
Qed.

(** ** 5. Restricted versus restored observations ([dcr_occurrence], complete application)

    The occurrence's environments are pinned by [label_at D_root [0]]:
    [Ω₀ = rq_al {R_x} ΩB0], [Ω₀' = rq_al {R_x} ΩBz]. At [R_x ∈ Q] ([P], one
    path): [D₀]'s input and output hold [Unstarted], [D₀]'s output observes
    [φ]; [D_step]'s input and output hold no key, and [D_step]'s output has
    no observation at all. At the destination's region [R_o ∉ Q] both
    outputs observe [Lc3^ρB] at [(MkBox,1)], and observe alike at every
    path, as do the inputs. [N] and [U] are untouched. *)
Example exdr_restricted_restored :
  Rx ∈ exdr_Q ∧ PathsReg DD Θh Rx [] ∧ Ro ∉ exdr_Q ∧
  ac_A (rq_al exdr_Q ΩB0) !! Rx = Some Unstarted ∧ ac_A (rq_al exdr_Q ΩBz) !! Rx = Some Unstarted ∧
  ac_A ΩB0 !! Rx = None ∧ ac_A ΩBz !! Rx = None ∧
  Observe DD Θh (ac_A (rq_al exdr_Q ΩBz)) Rx [] OPhi ∧ (¬ ∃ o, Observe DD Θh (ac_A ΩBz) Rx [] o) ∧
  Observe DD Θh (ac_A ΩBz) Ro [κB1] (OLoc lc3) ∧ Observe DD Θh (ac_A (rq_al exdr_Q ΩBz)) Ro [κB1] (OLoc lc3) ∧
  (∀ π o, (Observe DD Θh (ac_A ΩB0) Ro π o ↔ Observe DD Θh (ac_A (rq_al exdr_Q ΩB0)) Ro π o) ∧
          (Observe DD Θh (ac_A ΩBz) Ro π o ↔ Observe DD Θh (ac_A (rq_al exdr_Q ΩBz)) Ro π o)) ∧
  ac_N ΩBz = ac_N (rq_al exdr_Q ΩBz) ∧ ac_U ΩBz = ac_U (rq_al exdr_Q ΩBz).
Proof.
  destruct (dcr_occurrence exdr_hyps) as (Ωr & er & τr & Ωr' & Ω0 & Ω0' & τs & Ls & Ls' &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & HJ & _ & _ & _ & _ & _ & _ & _ & _ & HNo & HUo & HRQ & Hobs & HQ & _).
  assert (HJ' : label_at exdr_Droot [0] = Some (MkTLabel (RData [] [] [])
    (JExp (MkEJ Θh GB0 (rq_al exdr_Q ΩB0) exdr_eL exdr_tL (rq_al exdr_Q ΩBz))))) by reflexivity.
  rewrite HJ' in HJ. injection HJ; intros; subst.
  destruct (HQ Rx exdr_Rx_Q) as (HA0 & HA0' & HAs & HAo & Hall).
  assert (Hp : PathsReg DD Θh Rx []) by (exists P; split; [reflexivity|constructor]).
  destruct (Hall [] Hp) as [Hphi Hno].
  assert (HRo : Ro ∉ exdr_Q) by exact HRQ.
  assert (Hl : Observe DD Θh (ac_A ΩBz) Ro [κB1] (OLoc lc3)) by (apply observe_spec; reflexivity).
  split_and!; [exact exdr_Rx_Q|exact Hp|exact HRo|exact HA0|exact HA0'|exact HAs|exact HAo|exact Hphi|exact Hno
    |exact Hl|exact (proj1 (proj2 (Hobs Ro [κB1] (OLoc lc3) HRo)) Hl)| |exact HNo|exact HUo].
  intros π o. destruct (Hobs Ro π o HRo) as [H1 H2]. split; [exact H1|exact H2].
Qed.

(** ** 6. [dc_root_facts] at [Q = ∅] *)

Lemma exdr_rooted0 b :
  SinglyBoundAgainst eBz [] (b_atom b) (b_reg b) → RootedAt DD [] b M4 tBleaf tBz tBleaf ∅ [0].
Proof.
  intros Hsb. split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - reflexivity.
  - apply restriction_empty; [exact exdr_valid_leaf|by eexists].
  - eexists. split; [reflexivity|]. split; [exact (exdr_dis_root _ _)|exact Hsb].
Qed.

(** The contract with [D₀ = D_step], [Q = ∅] ([restriction_empty]), every
    field discharged directly. *)
Theorem exdr_hyps0 :
  PresHyps DD [] bN Θh St4 M4 exdr_E tBleaf tBz tBleaf ∅ [0] GB0 ΩB0 exdr_eL exdr_tL ΩBz ∅ exdr_Utgt.
Proof.
  constructor.
  - reflexivity.
  - exact exdr_valid_leaf.
  - apply exdr_wfinv; [exact exdr_adq_eL|reflexivity|by_decide].
  - split; [set_solver|]. intros l Hl. unfold exdr_Utgt in Hl. apply elem_of_singleton in Hl as ->. reflexivity.
  - exact exdr_grounded.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - apply exdr_rooted0. sb_ok.
  - exact valid_tBz.
  - eexists _, _, _, _. split; [reflexivity|]. exact AOfSort_AB0.
  - exact cc_tBz.
  - exact M4_wf.
Qed.

(** [dc_root_facts] at [Q = ∅] (complete application, the contract built
    directly): the same pinned facts at every step. *)
Example exdr_root_facts_empty :
  label_at tBz [0] = Some (MkTLabel (RData [] [] []) (JExp (MkEJ Θh GB0 ΩB0 exdr_eL exdr_tL ΩBz))) ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh St4 M4 exdr_E exdr_eL Θ' S' M' r' → exdr_Facts Θ' S' M' r'.
Proof.
  split; [reflexivity|]. intros Θ' S' M' r' Hs. exact (exdr_facts _ _ _ _ _ _ _ _ _ _ _ exdr_hyps0 Hs).
Qed.

(** A configuration: [⊢ ⟨Θh; St4; M4; E[Leaf Lc3^ρB]⟩ : Box] at the witness
    [tBz], with the bootstrap binding [(R_o, L_o, Box)] ([M4] holds
    [L_o^{R_o}]; [L_o] and [R_o] are bound nowhere in the program). *)
Lemma exdr_cfg : CfgWFAt DD [] exdr_bO Θh St4 M4 (fill exdr_E exdr_eL) Box tBz GB0 ΩB0 lo0 ΩBe.
Proof.
  unfold CfgWFAt. split_and!.
  - reflexivity.
  - exact valid_tBz.
  - reflexivity.
  - exact (exdr_dis_root _ _).
  - by_decide.
  - exact exdr_grounded.
  - apply exdr_wfinv; [exact exdr_adq_eBz|reflexivity|by_decide].
  - eexists. exact M4_res_lo0.
  - split_and!; [exact M4_keys|exact M4_unique|exact AOfSort_AB0|exact (AOfSort_const Θh Ro Box Lo eq_refl)].
Qed.

(** [cfg_dc_hyps] and [dc_root_facts] at that configuration (complete
    application): the contract [cfg_dc_hyps] returns is at the node
    [tBleaf] of [tBz] ([ctx_addr E = [0]]), with [Q = ∅]; every step of
    the redex has the pinned facts. *)
Example exdr_cfg_facts :
  CfgWFAt DD [] exdr_bO Θh St4 M4 (fill exdr_E exdr_eL) Box tBz GB0 ΩB0 lo0 ΩBe ∧ ctx_addr exdr_E = [0] ∧
  ∀ Θ' S' M' r', BasicStep DD [] Θh St4 M4 exdr_E exdr_eL Θ' S' M' r' → exdr_Facts Θ' S' M' r'.
Proof.
  split_and!; [exact exdr_cfg|reflexivity|]. intros Θ' S' M' r' Hs.
  destruct (cfg_dc_hyps DD [] exdr_bO Θh St4 M4 exdr_E Leaf lc3 [] Box tBz GB0 ΩB0 lo0 ΩBe exdr_cfg)
    as (Dstep & Ω0 & τ & Ωc & Hsub & HΩ & H).
  assert (Hs0 : subtree_at tBz (ctx_addr exdr_E) = Some tBleaf) by reflexivity.
  rewrite Hs0 in Hsub. injection Hsub as <-.
  pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
  change (JExp (MkEJ Θh GB0 ΩB0 exdr_eL exdr_tL ΩBz) = JExp (MkEJ Θh GB0 Ω0 exdr_eL τ Ωc)) in Hc.
  injection Hc; intros; subst.
  exact (exdr_facts _ _ _ _ _ _ _ _ _ _ _ H Hs).
Qed.
