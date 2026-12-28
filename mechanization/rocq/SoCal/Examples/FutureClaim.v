(** * lem:future-claim-branch and lem:future-claim: examples

    Sections 1 to 4 apply [lem_future_claim_branch], [lem_future_claim]
    and [lem_future_claim_rooted] ([Results.FutureClaimBranch]) to actual
    valid, clause-complete derivations over [Examples.AdvanceClaimBelow]'s
    section-3 state (store [St4], map [M3]), every hypothesis discharged:
    [⊢data] ([DD_wf]), the write log ([wlog3]), [AOfSort], [MWF], all
    fourteen clauses of [StoreWF] ([storewf3]), [SinglyBoundAgainst], the
    output [U] at [ε], [A(R_o.ε) = L_o^{R_o}], and [LetPath]. In each, the
    returned [FactoredFieldConsumer] witnesses are pinned: [L_x], the
    address [c] and [E] are fixed by the computed constructor addresses
    ([data_addrs_ok]) and by [obs3_cases] ([exfc_FFCAt] names them).
    Labels: "complete theorem application" means the conclusion is read
    off the theorem applied with all of its hypotheses discharged here;
    "structural check" means facts of the concrete derivation computed
    directly (its consumers and chain links), without the theorem;
    "counterexample to the superseded statement" means the earlier
    statement, without [LetPath], refuted at an actual instance.

    - [exfc_box_main] (complete theorem application of
      [lem_future_claim_branch] and [lem_future_claim]; items 1, 3, 4):
      [tA = letloc Lc3^ρB = after(Tree@Lc2^ρB) in eBz], [R_f] at the root
      ([LetPath tA []]), [L_f = Lc3^{R_o.(MkBox,1)}], so [π = π₀.(K,j)]
      with [π₀ = ε], [(K,j) = (MkBox,1)] (item 1). On every branch through
      [In(R_f)]: [c = [0;1;1;0;0]] (the [MkBox], label [tBbox]'s),
      [In(c) ∈ β], destination [L_x^{R.π₀} = L_o^{R_o}], consumed
      [L_x^{R.π} = L_o^ρB], both in the root input [N], and
      [E = A(R_o.ε) = L_o^{R_o}], its own chain root; any witness has
      [L_x = L_o], that [c], that [E] (item 3). Structural (item 4): [L_f]
      is consumed only at the [Node] at [[0;1;0]], at its chain site
      ([ChainConsumes], destination [L_o^ρB]), and [L_o^ρB] only at the
      [MkBox]: one chain-site link before the factored-field consumer.
    - [exfc_let_main] (complete theorem application; item 2, with 1, 3,
      4): [tW = let w : Box@L_o^{R_o} = eA in w]; [R_f = tA] at
      [a = [0] ≠ []] ([LetPath tW [0]]); [c = [0;0;1;1;0;0]] pinned; the
      chain link at [[0;0;1;0]].
    - [exfc_case_main] (complete theorem application; item 5, with 1, 3,
      4): [tAC], [tA] with its [MkBox] replaced by
      [case z of Leaf → MkBox …; Node(p', y', z') → MkBox …] on the
      [Leaf] built at [L_f]. A branch through [In(R_f)] exists through
      each clause ([comparable_iff_branch]); on a branch through clause
      [i]'s input the consumer is exactly clause [i]'s body
      ([q ++ [i;0]], [q = [0;1;1;0;0]]), pinned, and the other body is off
      the branch ([sibling_incomparable]). [L_o^ρB] is consumed only at the
      two bodies; the [Node] link precedes the [case] on every branch.
    - [exfc_rooted_main] (complete theorem application of
      [lem_future_claim_rooted]; items 2, 3): [PresHyps] at
      [D_step = D₀ = tA], [D_root = tW], [E = let w = □ in w ≠ □],
      [p = [0]], [Q = ∅] ([restriction_empty]), bootstrap [(Rb, Lb, Tree)],
      [N_tgt = ∅], [U_tgt = {L_o^{R_o}}], every field discharged here
      ([exfc_hyps_W]: adequacy, groundedness, rootedness); the returned
      branch's consumer is pinned to [exfc_let_main]'s.
    - [exfc_cex_main], [exfc_superseded_false] (counterexample to the
      superseded statement; item 6): [Findings/FutureClaimBranch.lean]
      ported with its own declarations [T = K0 T | K S],
      [S = Nil | Cons S S] ([exfc_DD], [exfc_DD_wf]) and its derivation
      [exfc_d0]; the program is admitted ([exfc_admitted]), so the root
      input is the initial configuration and its store well-formedness is
      [init_storewf]'s. [R_f] is an actual T-LetLoc-After node at
      [[0;0;1]], under the root T-LetLoc-Advance-Tags and in a T-Let's
      second premise, so not on the T-Let first-premise descent
      ([exfc_letpath_d0]: [LetPath exfc_d0 a ↔ a = []]). Every hypothesis
      of [lem_future_claim_branch] other than [LetPath t a] holds there,
      and the conclusion fails on every branch ([exfc_no_consumer]: the
      root [N] is [{L_z^{R.ε}, L_z^{R.(K,1)}}] and no constructor builds
      [K] at [L_z^{R.ε}]); so [exfc_Superseded] (the repaired statement
      without [LetPath]) is false. The failing hypothesis of the repaired
      statement is [LetPath exfc_d0 [0;0;1]] ([exfc_not_letpath_Rf]); this
      is not a counterexample to the repaired statement. Structural
      ([exfc_d0_chain]): [D]'s own consumption of [L_f] is the [Cons] at
      its chain site, then [K]'s factored field [(K,1)], destination
      [L_x^{R.ε}], [L_x] bound by [D]'s root [letloc] and absent from the
      root [N].

    Not exercised:
    - [lem_future_claim_rooted] with [Q ≠ ∅] (a region restored at
      [D_root], [D_step ≠ D₀]): only [Q = ∅] is built here.
    - a consumer chain with more than one chain-site link, a chain link
      that differs between branches, or [π₀ ≠ ε] (an After below a nested
      factored field): no such derivation is built.
    - the proof's steps ([stepB], [stepCD], [future_claim_core]) as
      separate component lemmas: they are exercised only through the
      theorems. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.Dynamic Results.StoreStart
  Results.ClaimDescends Results.Descent Results.InitCfg Results.MapFresh Results.Rooted Results.PreservationLV
  Results.FutureClaimBranch
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.AdvanceClaimBelow.

(** ** Shared helpers *)

(** [FactoredFieldConsumer] with its atom [L_x], its address [c] and its
    observation [E] named. *)
Definition exfc_FFCAt (DD : Decls) (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (Br : list Bnd)
    (R : Region) (π0 : Path) (K : Con) (j : nat) (Lx : Atom) (c : NodeAddr) (E : Loc) : Prop :=
  ∃ lC τs Ls Ls' Θc Gc Ωc args τC Ωc',
    lC = MkLoc Lx (MkPos R π0) ∧
    label_at t c = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θc Gc Ωc (EData K lC args) τC Ωc'))) ∧
    MkBnd c SIn ∈ Br ∧
    lC ∈ ac_N Ω ∧ MkLoc Lx (MkPos R (π0 ++ [MkKey K j])) ∈ ac_N Ω ∧
    lC ∈ ac_N Ωc ∧
    MkLoc Lx (MkPos R (π0 ++ [MkKey K j])) ∈ ac_U Ωc ∧ MkLoc Lx (MkPos R (π0 ++ [MkKey K j])) ∉ ac_U Ωc' ∧
    1 ≤ j ∧ j ≤ num_factored τs (lty_ty τC) ∧
    MkLoc Lx (MkPos R (π0 ++ [MkKey K j])) = MkLoc (loc_atom lC) (pos_extend (loc_pos lC) [MkKey K j]) ∧
    ObsAt DD Θ (ac_A Ω) (MkPos R π0) (OLoc E) ∧ ChainRoot (tc_C G) E lC.

Lemma exfc_FFC_iff DD t Θ G Ω Br R π0 K j :
  FactoredFieldConsumer DD t Θ G Ω Br R π0 K j ↔ ∃ Lx c E, exfc_FFCAt DD t Θ G Ω Br R π0 K j Lx c E.
Proof.
  split.
  - intros (Lx & c & lC & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8
      & H9 & H10 & H11 & E & H12 & H13).
    exists Lx, c, E, lC, τs, Ls, Ls', Θc, Gc, Ωc, args, τC, Ωc'. split_and!; done.
  - intros (Lx & c & E & lC & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8
      & H9 & H10 & H11 & H12 & H13).
    exists Lx, c, lC, τs, Ls, Ls', Θc, Gc, Ωc, args, τC, Ωc'. split_and!; try done. by exists E.
Qed.

(** The [MkBox] constructors of a tree, by their computed addresses: a
    T-DataConstructor at [c] building [MkBox] is at one of [qs]. *)
Lemma exfc_data_at t qs c lab :
  data_addrs_ok t qs = true → label_at t c = Some lab → (∃ τs Ls Ls', lrule lab = RData τs Ls Ls') → c ∈ qs.
Proof.
  intros Hok Hl (τs & Ls & Ls' & Hr). apply (data_addrs_spec t qs Hok c).
  - unfold label_at in Hl. destruct (subtree_at t c); [done|discriminate].
  - unfold rname_at. rewrite Hl. destruct lab as [r J]. simpl in Hr. by subst r.
Qed.

Ltac exfc_cc := repeat lazymatch goal with
  | |- ClauseComplete (RNode _ _) =>
      apply ClauseComplete_node; split; [intros ? Hn; simpl in Hn; first [discriminate Hn|injection Hn as <-; lia]|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end.

(** [A(R_o.ε)] observes [L_o^{R_o}] only. *)
Lemma exfc_obs_root E : ObsAt DD Θh AA (MkPos Ro []) (OLoc E) → E = lo0.
Proof.
  intros HO. destruct (obs3_cases Ro [] E HO) as [(_ & _ & ->)|[(_ & Hp & _)|[(_ & Hp & _)|(_ & Hp & _)]]];
    [done|discriminate Hp|discriminate Hp|discriminate Hp].
Qed.

Lemma exfc_chainroot_lo0 : ChainRoot CBr2 lo0 lo0.
Proof. apply CR_base. by apply notin_fieldlinks_none. Qed.

Lemma exfc_lc3_pos : loc_pos lc3 = MkPos Ro ([] ++ [MkKey MkBox 1]).
Proof. reflexivity. Qed.

(** ** 1. At the root: [Examples.AdvanceClaimBelow]'s [tA], [R_f] at [[]] *)

Definition exfc_cA : NodeAddr := [0; 1; 1; 0; 0].

Lemma exfc_tA_data : data_addrs_ok tA [[0; 0]; [0; 1; 0]; exfc_cA] = true.
Proof. reflexivity. Qed.

(** The [FactoredFieldConsumer] witnesses at [tA] are pinned: [L_x = L_o],
    [c = [0;1;1;0;0]] (the [MkBox]), [E = L_o^{R_o}]. *)
Lemma exfc_tA_pin Br Lx c E :
  exfc_FFCAt DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E → Lx = Lo ∧ c = exfc_cA ∧ E = lo0.
Proof.
  intros (lC & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & -> & Hl & _ & _ & _ & _ & _ & _ & _ & _ & _ & HO & _).
  pose proof (exfc_data_at tA _ c _ exfc_tA_data Hl ltac:(by eexists _, _, _)) as Hc.
  repeat (apply elem_of_cons in Hc as [->|Hc]); [| | |by apply not_elem_of_nil in Hc].
  - discriminate Hl.
  - discriminate Hl.
  - simplify_eq Hl. intros; subst. split_and!; [done|done|exact (exfc_obs_root E HO)].
Qed.

Lemma exfc_tA_lc3_cons : Consumes tA [0; 1; 0] lc3.
Proof. split; [|split; by_decide]. exists tBnode, [P; Tree; Tree], [Lc1], [Lc2; Lc3]. split; reflexivity. Qed.

Lemma exfc_tA_chain : ChainConsumes DD tA [0; 1; 0] lc3 lout.
Proof.
  pose proof valid_tBnode as Hv. unfold tBnode in Hv. apply adequacy_Data in Hv as (Hr & _).
  exists [P; Tree; Tree], [Lc1], [Lc2; Lc3], Θh, ΓBz, ΣBz, CBr, AB0, NBz, UBz, Node,
    [VLoc loutN; VLoc lc2; VVar vzB], (MkLTy Tree lout), ABc, NBm, UBm, 1, Lc3.
  split_and!; [split; [reflexivity|exact Hr]|reflexivity|reflexivity].
Qed.

(** lem:future-claim-branch at [tA] ([R_f] the root, [LetPath tA []]),
    every hypothesis discharged by [Examples.AdvanceClaimBelow]'s section 3
    ([storewf3], [wlog3], [M3_wf], …). [L_f = Lc3^{R_o.(MkBox,1)}],
    [π₀ = ε], [(K, j) = (MkBox, 1)]. *)
Lemma exfc_tA_ffc Br : Branch tA Br → MkBnd [] SIn ∈ Br →
  FactoredFieldConsumer DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1.
Proof.
  intros HBr Hin.
  exact (lem_future_claim_branch DD [] tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA eA tBx ΩBe St4 M3 (MkAtom 120) (MkRegion 120) []
    Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) eBz tBx ΩBe Ro [] MkBox 1 Br DD_wf wlog3 valid_tA cc_tA eq_refl
    AOfSort_AA M3_wf storewf3 sb_eA out_root_ΩBe (ex_intro _ lo0 obs3_lo0) I HJA exfc_lc3_pos HBr Hin).
Qed.

Example exfc_box_main :
  TValid DD [] tA ∧ ClauseComplete tA ∧ LetPath tA [] ∧ pos_path (loc_pos lc3) = [MkKey MkBox 1] ∧
  (∃ Br, Branch tA Br ∧ MkBnd [] SIn ∈ Br ∧ FactoredFieldConsumer DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1) ∧
  (∀ Br, Branch tA Br → MkBnd [] SIn ∈ Br →
     FactoredFieldConsumer DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 ∧
     exfc_FFCAt DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lo exfc_cA lo0 ∧
     MkBnd exfc_cA SIn ∈ Br) ∧
  (∀ Br Lx c E, exfc_FFCAt DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E →
     Lx = Lo ∧ c = exfc_cA ∧ E = lo0) ∧
  label_at tA exfc_cA = Some (rlabel tBbox) ∧ lo0 ∈ NA ∧ lout ∈ NA ∧ ChainRoot CBr2 lo0 lo0 ∧
  (* the chain: [L_f] consumed at the [Node]'s chain site, its destination [L_o^ρB] consumed by the [MkBox] *)
  Consumes tA [0; 1; 0] lc3 ∧ ChainConsumes DD tA [0; 1; 0] lc3 lout ∧
  (∀ c, Consumes tA c lc3 → c = [0; 1; 0]) ∧ (∀ c, Consumes tA c lout → c = exfc_cA) ∧ lout ≠ lc3.
Proof.
  assert (Hpin : ∀ Br Lx c E, exfc_FFCAt DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E →
    Lx = Lo ∧ c = exfc_cA ∧ E = lo0) by exact exfc_tA_pin.
  assert (Hall : ∀ Br, Branch tA Br → MkBnd [] SIn ∈ Br →
     FactoredFieldConsumer DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 ∧
     exfc_FFCAt DD tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lo exfc_cA lo0 ∧
     MkBnd exfc_cA SIn ∈ Br).
  { intros Br HBr Hin. pose proof (exfc_tA_ffc Br HBr Hin) as H.
    destruct (proj1 (exfc_FFC_iff _ _ _ _ _ _ _ _ _ _) H) as (Lx & c & E & HA).
    destruct (Hpin _ _ _ _ HA) as (-> & -> & ->). split_and!; [done|done|].
    by destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc & _). }
  split_and!; [exact valid_tA|exact cc_tA|done|reflexivity| |exact Hall|exact Hpin|reflexivity|by_decide|by_decide
    |exact exfc_chainroot_lo0|exact exfc_tA_lc3_cons|exact exfc_tA_chain| | |done].
  - destruct (lem_future_claim DD [] tA Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA eA tBx ΩBe St4 M3 (MkAtom 120) (MkRegion 120) []
      Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) eBz tBx ΩBe Ro [] MkBox 1 DD_wf wlog3 valid_tA cc_tA eq_refl
      AOfSort_AA M3_wf storewf3 sb_eA out_root_ΩBe (ex_intro _ lo0 obs3_lo0) I HJA exfc_lc3_pos) as (Br & H).
    by exists Br.
  - intros c Hc. exact (consumer_at tA [lc3] [0; 1; 0] eq_refl c lc3 ltac:(by left) Hc).
  - intros c Hc. exact (consumer_at tA [lout] exfc_cA eq_refl c lout ltac:(by left) Hc).
Qed.

(** ** 2. Below a nonempty T-Let first-premise descent: [let w : Box@L_o^{R_o} = eA in w]

    [tW]: a T-Let whose first premise is [tA], so [R_f] is at [a = [0]]
    ([LetPath tW [0]]); the second premise is T-Var at [Ω_e]. The root
    input is [tA]'s, so [tA]'s store well-formedness serves. *)

Notation vwF := (MkVar 250).

Definition exfc_eW : Expr := ELet vwF tBx eA (EVal (VVar vwF)).
Definition exfc_tWv : rtree TLabel :=
  leaf RVar (MkEJ Θh (MkTyCtx (<[vwF := tBx]> ∅) (ΣB0 ∪ {[lo0]}) CBr2) ΩBe (EVal (VVar vwF)) tBx ΩBe).
Definition exfc_tW : rtree TLabel :=
  RNode (MkTLabel (RLet ΩBe) (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA exfc_eW tBx ΩBe))) [tA; exfc_tWv].

Lemma exfc_valid_tW : TValid DD [] exfc_tW.
Proof.
  apply adequacy_Let. exists tA, exfc_tWv. split_and!; [done|apply valid_tA| |eprem|eprem].
  apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|set_solver|tyat|reflexivity].
Qed.

Lemma exfc_cc_tW : ClauseComplete exfc_tW.
Proof. unfold exfc_tW, exfc_tWv, tA, tBz', tBleaf', tBw, tBnode, tBf1, tBf2, tBbox, leaf. exfc_cc. Qed.

Lemma exfc_sb_eW : SinglyBoundAgainst exfc_eW [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma exfc_letpath_W : LetPath exfc_tW [0].
Proof. simpl. split_and!; [done|by eexists|]. exists tA. split; done. Qed.

Lemma exfc_HJW : label_at exfc_tW [0] =
  Some (MkTLabel RAfter (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA (ELetLoc lc3 (LAfter (MkLTy Tree lc2)) eBz) tBx ΩBe))).
Proof. reflexivity. Qed.

Definition exfc_cW : NodeAddr := [0; 0; 1; 1; 0; 0].

Lemma exfc_tW_data : data_addrs_ok exfc_tW [[0; 0; 0]; [0; 0; 1; 0]; exfc_cW] = true.
Proof. reflexivity. Qed.

Lemma exfc_tW_pin Br Lx c E :
  exfc_FFCAt DD exfc_tW Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E → Lx = Lo ∧ c = exfc_cW ∧ E = lo0.
Proof.
  intros (lC & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & -> & Hl & _ & _ & _ & _ & _ & _ & _ & _ & _ & HO & _).
  pose proof (exfc_data_at exfc_tW _ c _ exfc_tW_data Hl ltac:(by eexists _, _, _)) as Hc.
  repeat (apply elem_of_cons in Hc as [->|Hc]); [| | |by apply not_elem_of_nil in Hc].
  - discriminate Hl.
  - discriminate Hl.
  - simplify_eq Hl. intros; subst. split_and!; [done|done|exact (exfc_obs_root E HO)].
Qed.

(** lem:future-claim-branch at [tW], [R_f] at [a = [0] ≠ []]. *)
Lemma exfc_tW_ffc Br : Branch exfc_tW Br → MkBnd [0] SIn ∈ Br →
  FactoredFieldConsumer DD exfc_tW Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1.
Proof.
  intros HBr Hin.
  exact (lem_future_claim_branch DD [] exfc_tW Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA exfc_eW tBx ΩBe St4 M3 (MkAtom 120)
    (MkRegion 120) [0] Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) eBz tBx ΩBe Ro [] MkBox 1 Br DD_wf wlog3
    exfc_valid_tW exfc_cc_tW eq_refl AOfSort_AA M3_wf storewf3 exfc_sb_eW out_root_ΩBe (ex_intro _ lo0 obs3_lo0)
    exfc_letpath_W exfc_HJW exfc_lc3_pos HBr Hin).
Qed.

Example exfc_let_main :
  TValid DD [] exfc_tW ∧ ClauseComplete exfc_tW ∧ LetPath exfc_tW [0] ∧ ([0] : NodeAddr) ≠ [] ∧
  subtree_at exfc_tW [0] = Some tA ∧
  (∃ Br, Branch exfc_tW Br ∧ MkBnd [0] SIn ∈ Br ∧
     FactoredFieldConsumer DD exfc_tW Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1) ∧
  (∀ Br, Branch exfc_tW Br → MkBnd [0] SIn ∈ Br →
     exfc_FFCAt DD exfc_tW Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lo exfc_cW lo0 ∧ MkBnd exfc_cW SIn ∈ Br) ∧
  (∀ Br Lx c E, exfc_FFCAt DD exfc_tW Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E →
     Lx = Lo ∧ c = exfc_cW ∧ E = lo0) ∧
  ChainConsumes DD exfc_tW [0; 0; 1; 0] lc3 lout ∧ (∀ c, Consumes exfc_tW c lc3 → c = [0; 0; 1; 0]) ∧
  (∀ c, Consumes exfc_tW c lout → c = exfc_cW).
Proof.
  split_and!; [exact exfc_valid_tW|exact exfc_cc_tW|exact exfc_letpath_W|done|reflexivity| | |exact exfc_tW_pin| | |].
  - destruct (lem_future_claim DD [] exfc_tW Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA exfc_eW tBx ΩBe St4 M3 (MkAtom 120)
      (MkRegion 120) [0] Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) eBz tBx ΩBe Ro [] MkBox 1 DD_wf wlog3
      exfc_valid_tW exfc_cc_tW eq_refl AOfSort_AA M3_wf storewf3 exfc_sb_eW out_root_ΩBe (ex_intro _ lo0 obs3_lo0)
      exfc_letpath_W exfc_HJW exfc_lc3_pos) as (Br & H).
    by exists Br.
  - intros Br HBr Hin. pose proof (exfc_tW_ffc Br HBr Hin) as H.
    destruct (proj1 (exfc_FFC_iff _ _ _ _ _ _ _ _ _ _) H) as (Lx & c & E & HA).
    destruct (exfc_tW_pin _ _ _ _ HA) as (-> & -> & ->). split; [done|].
    by destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc & _).
  - pose proof valid_tBnode as Hv. unfold tBnode in Hv. apply adequacy_Data in Hv as (Hr & _).
    exists [P; Tree; Tree], [Lc1], [Lc2; Lc3], Θh, ΓBz, ΣBz, CBr, AB0, NBz, UBz, Node,
      [VLoc loutN; VLoc lc2; VVar vzB], (MkLTy Tree lout), ABc, NBm, UBm, 1, Lc3.
    split_and!; [split; [reflexivity|exact Hr]|reflexivity|reflexivity].
  - intros c Hc. exact (consumer_at exfc_tW [lc3] [0; 0; 1; 0] eq_refl c lc3 ltac:(by left) Hc).
  - intros c Hc. exact (consumer_at exfc_tW [lout] exfc_cW eq_refl c lout ltac:(by left) Hc).
Qed.

(** ** 3. Branching: [tA] with the final [MkBox] under a two-clause [case]

    [tAC]: [tA] with [tBbox] replaced by
    [case z of Leaf → MkBox L_o^{R_o} [b; L_o^{R_o.(MkBox,2)}]
             | Node(p', y', z') → MkBox L_o^{R_o} [b; L_o^{R_o.(MkBox,2)}]],
    [z : Tree@Lc3^ρB] the [Leaf] built at [L_f] itself, the [Node]
    clause's binders at [ρB.(Node,1)], [ρB], [ρB]. The clause bodies stand
    at [q ++ [1;0]] and [q ++ [2;0]], [q = [0;1;1;0;0]]. *)

Notation vp1 := (MkVar 251).
Notation vp2 := (MkVar 252).
Notation vp3 := (MkVar 253).

Definition exfc_GB1 : TyCtx := MkTyCtx ΓB1 ΣB1 CBf2.
Definition exfc_bs : list (Var * LTy) :=
  [(vp1, MkLTy P (MkLoc (MkAtom 251) pBN)); (vp2, MkLTy Tree (MkLoc (MkAtom 252) ρB));
   (vp3, MkLTy Tree (MkLoc (MkAtom 253) ρB))].
Definition exfc_sc : LTy := MkLTy Tree lc3.
Definition exfc_pL : Pat := PClause Leaf [] eBx.
Definition exfc_pN : Pat := PClause Node exfc_bs eBx.
Definition exfc_ec : Expr := ECase (VVar vzB) [exfc_pL; exfc_pN].

Definition exfc_jk (bs : list (Var * LTy)) (v : Val) (t : LTy) : EJ :=
  MkEJ Θh (MkTyCtx (bind_vars ΓB1 bs) (bind_locs ΣB1 bs) CBf2) ΩBf2 (EVal v) t ΩBf2.
Definition exfc_tmk (bs : list (Var * LTy)) : rtree TLabel :=
  RNode (MkTLabel (RData [Tree; P] [L1x; L2x] [])
    (JExp (MkEJ Θh (MkTyCtx (bind_vars ΓB1 bs) (bind_locs ΣB1 bs) CBf2) ΩBf2 eBx tBx ΩBe)))
    [leaf RVar (exfc_jk bs (VVar vbB) (MkLTy Tree lout)); leaf RConcLoc (exfc_jk bs (VLoc lpB) (MkLTy P lpB))].
Definition exfc_tcl (p : Pat) (bs : list (Var * LTy)) : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θh exfc_sc exfc_GB1 ΩBf2 p tBx ΩBe))) [exfc_tmk bs].
Definition exfc_tscr : rtree TLabel := leaf RVar (MkEJ Θh exfc_GB1 ΩBf2 (EVal (VVar vzB)) exfc_sc ΩBf2).
Definition exfc_tc : rtree TLabel :=
  RNode (MkTLabel (RCase exfc_sc) (JExp (MkEJ Θh exfc_GB1 ΩBf2 exfc_ec tBx ΩBe)))
    [exfc_tscr; exfc_tcl exfc_pL []; exfc_tcl exfc_pN exfc_bs].

Definition exfc_eBf2 : Expr := ELetLoc l2x (LAdvField l1x MkBox 2 (MkLTy P lpB)) exfc_ec.
Definition exfc_eBf1 : Expr := ELetLoc l1x (LAdvField lo0 MkBox 1 (MkLTy Tree lout)) exfc_eBf2.
Definition exfc_eBw : Expr := ELet vbB (MkLTy Tree lout) eBnode exfc_eBf1.
Definition exfc_eBz : Expr := ELet vzB (MkLTy Tree lc3) (EData Leaf lc3 []) exfc_eBw.
Definition exfc_eAC : Expr := ELetLoc lc3 (LAfter (MkLTy Tree lc2)) exfc_eBz.

Definition exfc_tBf2 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ΓB1 ΣB1 CBf1) ΩBf1 exfc_eBf2 tBx ΩBe))) [exfc_tc].
Definition exfc_tBf1 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ΓB1 ΣB1 CBr) ΩBm exfc_eBf1 tBx ΩBe))) [exfc_tBf2].
Definition exfc_tBw : rtree TLabel :=
  RNode (MkTLabel (RLet ΩBm) (JExp (MkEJ Θh (MkTyCtx ΓBz ΣBz CBr) ΩBz exfc_eBw tBx ΩBe))) [tBnode; exfc_tBf1].
Definition exfc_tBz : rtree TLabel :=
  RNode (MkTLabel (RLet ΩBz) (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0' exfc_eBz tBx ΩBe))) [tBleaf'; exfc_tBw].
Definition exfc_tAC : rtree TLabel :=
  RNode (MkTLabel RAfter (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA exfc_eAC tBx ΩBe))) [exfc_tBz].

Lemma exfc_valid_tmk bs : bind_vars ΓB1 bs !! vbB = Some (MkLTy Tree lout) → TValid DD [] (exfc_tmk bs).
Proof.
  intros Hbs.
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
      set_unfold in Hx. destruct Hx as [[->| ->]| ->];
        [done|exfalso; by apply (Hn L1x); [left|]|exfalso; by apply (Hn L2x); [right; left|]].
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & Hn)| ->]; [|set_solver]. exfalso. unfold UBm in Hx. set_unfold in Hx.
        destruct Hx as [->| ->]; [exact (Hj 2 ltac:(lia) ltac:(lia) eq_refl)|exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl)].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [Tree; P] (lty_ty tBx) = 2) by reflexivity. rewrite Hm.
    destruct i as [|[|i]]; simpl in Hv, Hk; simplify_eq.
    + split_and!.
      * apply adequacy_Var. split; [|done]. simpl. split_and!; [exact Hbs| |tyat|reflexivity].
        unfold bind_locs. apply elem_of_union_l. unfold ΣB1. set_solver.
      * intros _. exists Tree. split; [done|]. eprem.
      * intros ?; lia.
    + split_and!.
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done| |tyat|reflexivity].
        unfold bind_locs. apply elem_of_union_l. unfold ΣB1, ΣBz, ΣB0. set_solver.
      * intros _. exists P. split; [done|]. eprem.
      * intros ?; lia.
Qed.

Lemma exfc_fresh_k a : a = MkAtom 251 ∨ a = MkAtom 252 ∨ a = MkAtom 253 → FreshCtx (NAtom a) exfc_GB1 ΩBf2.
Proof.
  intros Ha. unfold FreshCtx, exfc_GB1, ΩBf2. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [destruct Ha as [->|[->| ->]]; fresh_tenv_B|destruct Ha as [->|[->| ->]]; fresh_set_B
              |destruct Ha as [->|[->| ->]]; fresh_cenv_B| |destruct Ha as [->|[->| ->]]; fresh_set_B
              |destruct Ha as [->|[->| ->]]; fresh_set_B].
  apply AFresh_atom. intros R f π L' HA Hf. unfold ABp2 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
  unfold fam_point in Hf. destruct (decide (π = [])); [injection Hf as <-; destruct Ha as [->|[->| ->]]; done|].
  destruct (decide (π = [])); [done|]. apply fam_const_Some in Hf as [-> _]. destruct Ha as [->|[->| ->]]; done.
Qed.

Lemma exfc_valid_tcl1 : TValid DD [] (exfc_tcl exfc_pL []).
Proof.
  apply adequacy_Pattern. split.
  - unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!.
    + apply InCtors_Tree_Leaf.
    + intros i b Hb. done.
    + constructor.
    + constructor.
    + intros i b Hb. done.
    + intros i b Hb. done.
  - eexists. split_and!; [done|apply exfc_valid_tmk; reflexivity|eprem].
Qed.

Lemma exfc_valid_tcl2 : TValid DD [] (exfc_tcl exfc_pN exfc_bs).
Proof.
  apply adequacy_Pattern. split.
  - unfold Rule_Pattern. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
    + apply InCtors_Tree_Node.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; apply exfc_fresh_k; auto.
    + by_decide.
    + by_decide.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; done.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; done.
  - eexists. split_and!; [done|apply exfc_valid_tmk; reflexivity|eprem].
Qed.

Lemma exfc_valid_tc : TValid DD [] exfc_tc.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - exists exfc_tscr. split_and!; [done| |eprem].
    apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold ΣB1, ΣBz; set_solver|tyat|reflexivity].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [apply exfc_valid_tcl1|eprem].
    + split; [apply exfc_valid_tcl2|eprem].
Qed.

Lemma exfc_valid_tBf2 : TValid DD [] exfc_tBf2.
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
  - exists exfc_tc. split_and!; [done|apply exfc_valid_tc|]. simpl. split_and!; try done.
Qed.

Lemma exfc_valid_tBf1 : TValid DD [] exfc_tBf1.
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
  - exists exfc_tBf2. split_and!; [done|apply exfc_valid_tBf2|]. simpl. split_and!; try done.
Qed.

Lemma exfc_valid_tBw : TValid DD [] exfc_tBw.
Proof.
  apply adequacy_Let. exists tBnode, exfc_tBf1. split_and!; [done|apply valid_tBnode|apply exfc_valid_tBf1|eprem|eprem].
Qed.

Lemma exfc_valid_tBz : TValid DD [] exfc_tBz.
Proof.
  apply adequacy_Let. exists tBleaf', exfc_tBw. split_and!; [done|apply valid_tBleaf'|apply exfc_valid_tBw|eprem|eprem].
Qed.

Lemma exfc_valid_tAC : TValid DD [] exfc_tAC.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold ΣB0. set_solver.
    + tyat.
    + unfold UB0. set_solver.
    + unfold NA. set_solver.
    + intros _. exists Lo. unfold NA. set_solver.
    + intros πc Lx _ Hne Hin. unfold NA in Hin. set_unfold in Hin.
      destruct πc; [done|]. repeat destruct Hin as [Hin|Hin]; simplify_eq.
    + apply fresh_tA.
    + set_solver.
    + done.
  - exists exfc_tBz. split_and!; [done|apply exfc_valid_tBz|]. simpl. split_and!; try done.
    + apply (desc_singleton_eq _ _ Box); [reflexivity|apply PathOf_Box_B1|apply FamEq_desc_fA].
    + intros x. unfold NA, NB0'. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by left; set_solver
                |by right; exists [κB1]; split; [exists Box; split; [reflexivity|apply desc_B1; by left]|]
                |by right; exists [κB1; κN1]; split; [exists Box; split; [reflexivity|apply desc_B1; by right]|]].
      * intros [Hx|(q & (τR & HR & Hq) & ->)]; [set_solver|]. simpl in HR. injection HR as <-.
        apply desc_B1 in Hq as [->| ->]; set_solver.
Qed.

Lemma exfc_cc_tAC : ClauseComplete exfc_tAC.
Proof.
  unfold exfc_tAC, exfc_tBz, tBleaf', exfc_tBw, tBnode, exfc_tBf1, exfc_tBf2, exfc_tc, exfc_tscr, exfc_tcl, exfc_tmk,
    leaf.
  exfc_cc.
Qed.

Lemma exfc_sb_eAC : SinglyBoundAgainst exfc_eAC [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma exfc_HJAC : label_at exfc_tAC [] =
  Some (MkTLabel RAfter (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA (ELetLoc lc3 (LAfter (MkLTy Tree lc2)) exfc_eBz) tBx
    ΩBe))).
Proof. reflexivity. Qed.

Definition exfc_q : NodeAddr := [0; 1; 1; 0; 0].
Definition exfc_c1 : NodeAddr := [0; 1; 1; 0; 0; 1; 0].
Definition exfc_c2 : NodeAddr := [0; 1; 1; 0; 0; 2; 0].

Lemma exfc_tAC_data : data_addrs_ok exfc_tAC [[0; 0]; [0; 1; 0]; exfc_c1; exfc_c2] = true.
Proof. reflexivity. Qed.

Lemma exfc_tAC_pin Br Lx c E :
  exfc_FFCAt DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E →
  Lx = Lo ∧ (c = exfc_c1 ∨ c = exfc_c2) ∧ E = lo0 ∧ MkBnd c SIn ∈ Br.
Proof.
  intros (lC & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & -> & Hl & Hc & _ & _ & _ & _ & _ & _ & _ & _ & HO & _).
  pose proof (exfc_data_at exfc_tAC _ c _ exfc_tAC_data Hl ltac:(by eexists _, _, _)) as Hq.
  repeat (apply elem_of_cons in Hq as [->|Hq]); [| | | |by apply not_elem_of_nil in Hq].
  - discriminate Hl.
  - discriminate Hl.
  - simplify_eq Hl. intros; subst. split_and!; [done|by left|exact (exfc_obs_root E HO)|done].
  - simplify_eq Hl. intros; subst. split_and!; [done|by right|exact (exfc_obs_root E HO)|done].
Qed.

(** On a branch through clause [i]'s input, the consumer is clause [i]'s
    body; the other body is off the branch. *)
Lemma exfc_tAC_branch i k ci ck :
  (i = 1 ∧ k = 2 ∧ ci = exfc_c1 ∧ ck = exfc_c2) ∨ (i = 2 ∧ k = 1 ∧ ci = exfc_c2 ∧ ck = exfc_c1) →
  ∀ Br, Branch exfc_tAC Br → MkBnd (exfc_q ++ [i]) SIn ∈ Br →
    MkBnd [] SIn ∈ Br ∧ FactoredFieldConsumer DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 ∧
    exfc_FFCAt DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lo ci lo0 ∧
    (∀ Lx c E, exfc_FFCAt DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E →
       Lx = Lo ∧ c = ci ∧ E = lo0) ∧
    MkBnd ci SIn ∈ Br ∧ MkBnd ck SIn ∉ Br ∧ MkBnd (exfc_q ++ [k]) SIn ∉ Br.
Proof.
  intros Hik Br HBr Hi.
  assert (Hroot : MkBnd [] SIn ∈ Br).
  { apply (branch_in_mem (DD := DD) (FD := []) exfc_tAC Br [] (MkBnd (exfc_q ++ [i]) SIn) exfc_valid_tAC exfc_cc_tAC
      HBr); [by apply HasBnd_root|done|]. by exists (exfc_q ++ [i]). }
  pose proof HBr as [[_ HC] _].
  assert (Hnot : ∀ r, MkBnd (exfc_q ++ k :: r) SIn ∉ Br).
  { intros r Hk. apply (sibling_incomparable exfc_tAC exfc_q i k (MkBnd (exfc_q ++ [i]) SIn) (MkBnd (exfc_q ++ k :: r) SIn));
      [reflexivity|destruct Hik as [(-> & -> & _)|(-> & -> & _)]; lia|by exists []|by exists r|by apply HC]. }
  assert (Hffc : FactoredFieldConsumer DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1).
  { exact (lem_future_claim_branch DD [] exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA exfc_eAC tBx ΩBe St4 M3 (MkAtom 120)
      (MkRegion 120) [] Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA lc3 (MkLTy Tree lc2) exfc_eBz tBx ΩBe Ro [] MkBox 1 Br DD_wf wlog3
      exfc_valid_tAC exfc_cc_tAC eq_refl AOfSort_AA M3_wf storewf3 exfc_sb_eAC out_root_ΩBe (ex_intro _ lo0 obs3_lo0)
      I exfc_HJAC exfc_lc3_pos HBr Hroot). }
  assert (Hpin : ∀ Lx c E, exfc_FFCAt DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E →
    Lx = Lo ∧ c = ci ∧ E = lo0).
  { intros Lx c E HA. destruct (exfc_tAC_pin _ _ _ _ HA) as (-> & Hc & -> & HcB). split_and!; [done| |done].
    destruct Hik as [(-> & -> & -> & ->)|(-> & -> & -> & ->)]; destruct Hc as [->| ->]; try done;
      exfalso; exact (Hnot [0] HcB). }
  destruct (proj1 (exfc_FFC_iff _ _ _ _ _ _ _ _ _ _) Hffc) as (Lx & c & E & HA).
  pose proof HA as HA'. destruct (Hpin _ _ _ HA') as (-> & -> & ->).
  split_and!; [done|done|done|exact Hpin| |destruct Hik as [(_ & -> & _ & ->)|(_ & -> & _ & ->)]; exact (Hnot [0])
    |exact (Hnot [])].
  by destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc & _).
Qed.

Example exfc_case_main :
  TValid DD [] exfc_tAC ∧ ClauseComplete exfc_tAC ∧ rname_at exfc_tAC exfc_q = Some NCaseR ∧
  exfc_c1 ≠ exfc_c2 ∧ ¬ Comparable exfc_tAC (MkBnd exfc_c1 SIn) (MkBnd exfc_c2 SIn) ∧
  (∃ Br1, Branch exfc_tAC Br1 ∧ MkBnd [] SIn ∈ Br1 ∧ MkBnd (exfc_q ++ [1]) SIn ∈ Br1) ∧
  (∃ Br2, Branch exfc_tAC Br2 ∧ MkBnd [] SIn ∈ Br2 ∧ MkBnd (exfc_q ++ [2]) SIn ∈ Br2) ∧
  (∀ Br, Branch exfc_tAC Br → MkBnd (exfc_q ++ [1]) SIn ∈ Br →
     exfc_FFCAt DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lo exfc_c1 lo0 ∧
     (∀ Lx c E, exfc_FFCAt DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E →
        Lx = Lo ∧ c = exfc_c1 ∧ E = lo0) ∧ MkBnd exfc_c2 SIn ∉ Br) ∧
  (∀ Br, Branch exfc_tAC Br → MkBnd (exfc_q ++ [2]) SIn ∈ Br →
     exfc_FFCAt DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lo exfc_c2 lo0 ∧
     (∀ Lx c E, exfc_FFCAt DD exfc_tAC Θh (MkTyCtx ∅ ΣB0 CBr2) ΩA Br Ro [] MkBox 1 Lx c E →
        Lx = Lo ∧ c = exfc_c2 ∧ E = lo0) ∧ MkBnd exfc_c1 SIn ∉ Br) ∧
  (∀ c, Consumes exfc_tAC c lc3 → c = [0; 1; 0]) ∧
  (∀ c, Consumes exfc_tAC c lout → c = exfc_c1 ∨ c = exfc_c2).
Proof.
  split_and!; [exact exfc_valid_tAC|exact exfc_cc_tAC|reflexivity|done| | | | | | |].
  - apply (sibling_incomparable exfc_tAC exfc_q 1 2); [reflexivity|lia|by exists [0]|by exists [0]].
  - destruct (proj1 (comparable_iff_branch exfc_tAC (MkBnd [] SIn) (MkBnd (exfc_q ++ [1]) SIn)) ltac:(by_decide))
      as (Br & HBr & H1 & H2). by exists Br.
  - destruct (proj1 (comparable_iff_branch exfc_tAC (MkBnd [] SIn) (MkBnd (exfc_q ++ [2]) SIn)) ltac:(by_decide))
      as (Br & HBr & H1 & H2). by exists Br.
  - intros Br HBr Hi.
    destruct (exfc_tAC_branch 1 2 exfc_c1 exfc_c2 ltac:(by left) Br HBr Hi) as (_ & _ & H1 & H2 & _ & H3 & _).
    done.
  - intros Br HBr Hi.
    destruct (exfc_tAC_branch 2 1 exfc_c2 exfc_c1 ltac:(by right) Br HBr Hi) as (_ & _ & H1 & H2 & _ & H3 & _).
    done.
  - intros c Hc. exact (consumer_at exfc_tAC [lc3] [0; 1; 0] eq_refl c lc3 ltac:(by left) Hc).
  - intros c Hc. pose proof (cons_in_spec exfc_tAC [lout] [exfc_c1; exfc_c2] eq_refl c lout ltac:(by left) Hc) as Hq.
    repeat (apply elem_of_cons in Hq as [->|Hq]); [by left|by right|by apply not_elem_of_nil in Hq].
Qed.

(** ** 4. The After-preservation reading: [lem_future_claim_rooted] at [tA] inside [tW]

    [D_step = D₀ = tA], [D_root = tW], [E = let w : Box@L_o^{R_o} = □ in w]
    ([E ≠ □]), [p = [0]], [Q = ∅] ([restriction_empty]), at bootstrap
    [(Rb, Lb, Tree)] ([Θh ∋ Rb ↦ Tree]); the discharge targets
    [N_tgt = ∅], [U_tgt = {L_o^{R_o}}] (the root's own outputs). Every
    [PresHyps] field is discharged here; [tA]'s store well-formedness is
    section 1's. *)

Definition exfc_bN : Boot := MkBoot Rb Lb Tree.
Definition exfc_E : Ctx := CLet vwF tBx CHole (EVal (VVar vwF)).
Definition exfc_GA : TyCtx := MkTyCtx ∅ ΣB0 CBr2.
Definition exfc_Ut : LocSet := {[lo0]}.

Lemma exfc_static_A a : StaticOcc exfc_GA ΩA a → a ∈ [NAtom Lo; NRegion Ro; NAtom Lc1; NAtom Lc2].
Proof.
  unfold StaticOcc, exfc_GA, ΩA. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold ΣB0 in Hl. set_unfold in Hl.
    destruct Hl as [[-> | ->] | ->]; cbn in Ha; set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold CBr2 in Hl. map_cases Hl; cbn in Ha; set_solver.
  - destruct H as (R & s & HR & [->|Ho]).
    + unfold AA in HR. apply lookup_singleton_Some in HR as [<- _]. set_solver.
    + unfold AA in HR. apply lookup_singleton_Some in HR as [_ <-].
      destruct Ho as (π & L & Hf & ->). unfold fA, fam_point in Hf.
      destruct (decide (π = [κB1; κN1])); [injection Hf as <-; set_solver|].
      destruct (decide (π = [κB1])); [injection Hf as <-; set_solver|].
      apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold NA in Hl. set_unfold in Hl.
    destruct Hl as [[-> | ->] | ->]; cbn in Ha; set_solver.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold UB0 in Hl. set_unfold in Hl.
    destruct Hl as [[-> | ->] | ->]; cbn in Ha; set_solver.
Qed.

Lemma exfc_grounded_A : Grounded exfc_GA ΩA M3 (fill exfc_E eA) [].
Proof.
  intros a _ Ho. apply exfc_static_A in Ho. rewrite !elem_of_app. left. apply elem_of_menv_names. set_unfold in Ho.
  destruct Ho as [->|[->|[->|[->|[]]]]];
    [exists lo0, (cBox 0 0 0 0)|exists lo0, (cBox 0 0 0 0)|exists lc1, (cTree 0 1)|exists lc2, (cTree 1 1)];
    (split; [reflexivity|cbn; set_solver]).
Qed.

Lemma exfc_frame_regions_A R : af_occ (judg_frame exfc_GA ΩA None (Some eA) St4 M3 [] (Some exfc_bN)) R → R = Ro.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exfc_static_A in Hs. set_unfold in Hs. destruct Hs as [[=]|[[= ->]|[[=]|[[=]|[]]]]]; done.
  - unfold St4 in Hs. cbn in Hs. set_unfold in Hs. destruct Hs as [[= ->]|[[= ->]|[[= ->]|[]]]]; done.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (keys3 _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. subst r. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. done.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exfc_adq_eA : ExprAdq DD Θh eA.
Proof.
  assert (HL : ∀ l, pos_region (loc_pos l) = Ro → LocAdq DD Θh l).
  { intros l Hl. exists Box. rewrite Hl. split; [reflexivity|by_decide]. }
  unfold eA, eBz, eBw, eBnode, eBf1, eBf2, eBx. cbn.
  repeat first [apply HL; reflexivity | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split].
Qed.

Lemma exfc_adequate_A : Adequate DD Θh (judg_frame exfc_GA ΩA None (Some eA) St4 M3 [] (Some exfc_bN)).
Proof.
  split_and!.
  - intros R HR. rewrite (exfc_frame_regions_A R HR). by eexists.
  - intros b [= <-]. by eexists.
  - apply Forall_singleton. exact exfc_adq_eA.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exfc_GA in HR. cbn [tc_C] in HR.
    change (cenv_starts CBr2) with (@nil (Region * Ty)) in HR. by apply elem_of_nil in HR.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exfc_GA in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold CBr2 in Hl. map_cases Hl; cbn in Ht; [|by apply elem_of_nil in Ht].
    apply elem_of_list_singleton in Ht as ->. exists Box. split_and!; [reflexivity|by_decide|by_decide].
  - intros R HR. rewrite (exfc_frame_regions_A R HR). exists Box. split; [reflexivity|by_decide].
  - intros b [= <-]. by_decide.
Qed.

Lemma exfc_root_jW :
  ∃ j, tconcl exfc_tW = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom exfc_bN) (b_reg exfc_bN).
Proof.
  eexists. split; [reflexivity|]. split; [|by_decide]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. by apply elem_of_singleton in Hl as ->.
Qed.

Theorem exfc_hyps_W :
  PresHyps DD [] exfc_bN Θh St4 M3 exfc_E tA exfc_tW tA ∅ [0] exfc_GA ΩA eA tBx ΩBe ∅ exfc_Ut.
Proof.
  constructor.
  - reflexivity.
  - exact valid_tA.
  - split_and!; [exact wlog3|exact DD_wf|exact storewf3|exact exfc_adequate_A].
  - split; [set_solver|]. intros l Hl. unfold exfc_Ut in Hl. by apply elem_of_singleton in Hl as ->.
  - exact exfc_grounded_A.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - by_decide.
  - split_and!; [exact exfc_letpath_W|reflexivity| |exact exfc_root_jW].
    apply restriction_empty; [exact valid_tA|by eexists].
  - exact exfc_valid_tW.
  - eexists _, _, _, _. split; [reflexivity|exact AOfSort_AA].
  - exact exfc_cc_tW.
  - exact M3_wf.
Qed.

(** [lem_future_claim_rooted] at [exfc_hyps_W]: [R_f] is [D₀ = tA] at
    [p = [0]] of [tW], read at [tW]'s own input [Ω_A]; the consumer is
    the one of section 2, pinned. *)
Example exfc_rooted_main :
  PresHyps DD [] exfc_bN Θh St4 M3 exfc_E tA exfc_tW tA ∅ [0] exfc_GA ΩA eA tBx ΩBe ∅ exfc_Ut ∧
  exfc_E ≠ CHole ∧ fill exfc_E eA = exfc_eW ∧
  ∃ Ωr Ω0 Ω0', AlCtxEq Ω0 Ωr ∧ Ωr = ΩA ∧
    label_at exfc_tW [0] = Some (MkTLabel RAfter (JExp (MkEJ Θh exfc_GA Ω0 eA tBx Ω0'))) ∧
    ∃ Br, Branch exfc_tW Br ∧ MkBnd [0] SIn ∈ Br ∧
      FactoredFieldConsumer DD exfc_tW Θh exfc_GA Ωr Br Ro [] MkBox 1 ∧
      exfc_FFCAt DD exfc_tW Θh exfc_GA Ωr Br Ro [] MkBox 1 Lo exfc_cW lo0 ∧ MkBnd exfc_cW SIn ∈ Br.
Proof.
  destruct (lem_future_claim_rooted DD [] exfc_bN Θh St4 M3 exfc_E tA exfc_tW tA ∅ [0] exfc_GA ΩA lc3
    (MkLTy Tree lc2) eBz tBx ΩBe ∅ exfc_Ut Ro [] MkBox 1 exfc_hyps_W exfc_lc3_pos)
    as (Ωr & τr & Ωr' & Ω0 & Ω0' & Hc & _ & _ & Hl & HΩ & _ & Br & HBr & Hin & H).
  injection Hc as <- _ _.
  split_and!; [exact exfc_hyps_W|done|reflexivity|]. exists ΩA, Ω0, Ω0'. split_and!; [exact HΩ|done|exact Hl|].
  exists Br. split_and!; [done|done|done| |].
  - destruct (proj1 (exfc_FFC_iff _ _ _ _ _ _ _ _ _ _) H) as (Lx & c & E & HA).
    destruct (exfc_tW_pin _ _ _ _ HA) as (-> & -> & ->). exact HA.
  - destruct (proj1 (exfc_FFC_iff _ _ _ _ _ _ _ _ _ _) H) as (Lx & c & E & HA).
    destruct (exfc_tW_pin _ _ _ _ HA) as (-> & -> & ->).
    by destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc & _).
Qed.

(** ** 5. The historical counterexample, refuting the superseded statement

    [Findings/FutureClaimBranch.lean], ported: datatypes [T = K0 T | K S]
    and [S = Nil | Cons S S] ([K]'s field factored, the others
    self-recursive), [Θ = {R ↦ T}], the program
    [letloc L_x^{R.ε} = advTags(L_z^{R.ε}, K0) in
     letloc L'^{R.(K,1)} = advTags(L_x^{R.(K,1)}, Cons) in
     let v1 = Nil L'^{R.(K,1)} in
     letloc L_f^{R.(K,1)} = after(S@L'^{R.(K,1)}) in          (R_f, at [[0;0;1]])
     let v2 = Nil L_f^{R.(K,1)} in
     let s = Cons L_x^{R.(K,1)} [v1, v2] in
     letloc L_1^{R.ε} = advField(L_x^{R.ε}, K, 1, S@L_x^{R.(K,1)}) in
     let t = K L_x^{R.ε} [s] in
     K0 L_z^{R.ε} [t]]
    admitted at bootstrap [(R, L_z, T)]; its main derivation [exfc_d0] is
    read at the initial configuration ([init_storewf]). *)

Local Notation tT := (MkTy 10).
Local Notation tS := (MkTy 11).
Local Notation cK0 := (MkCon 10).
Local Notation cK := (MkCon 11).
Local Notation cNil := (MkCon 12).
Local Notation cCons := (MkCon 13).
Local Notation Rx := (MkRegion 60).
Local Notation Lz := (MkAtom 60).
Local Notation Lxx := (MkAtom 61).
Local Notation Lp := (MkAtom 62).
Local Notation Lff := (MkAtom 63).
Local Notation L1c := (MkAtom 64).
Local Notation v1 := (MkVar 60).
Local Notation v2 := (MkVar 61).
Local Notation vs := (MkVar 62).
Local Notation vt := (MkVar 63).
Local Notation κK := (MkKey cK 1).
Local Notation pε := (MkPos Rx []).
Local Notation p1 := (MkPos Rx [MkKey cK 1]).
Local Notation lz0 := (MkLoc Lz pε).
Local Notation lz1 := (MkLoc Lz p1).
Local Notation lx0 := (MkLoc Lxx pε).
Local Notation lx1 := (MkLoc Lxx p1).
Local Notation lp1 := (MkLoc Lp p1).
Local Notation lf1 := (MkLoc Lff p1).
Local Notation l10 := (MkLoc L1c pε).

Definition exfc_DD : Decls := [
  MkDataDecl tT [(cK0, [tT]); (cK, [tS])];
  MkDataDecl tS [(cNil, []); (cCons, [tS; tS])]
].

Ltac exfc_ctors_inv H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [exfc_DD] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Definition exfc_rank (τ : Ty) : nat := match ty_id τ with 10 => 1 | _ => 0 end.

Lemma exfc_DD_Packs τ τ' : Packs exfc_DD τ τ' → exfc_rank τ' < exfc_rank τ.
Proof.
  intros (K & τs & Hc & Hin & Hne). exfc_ctors_inv Hc; list_mem Hin; simplify_eq/=;
    unfold exfc_rank; cbn; lia || by destruct Hne.
Qed.

Theorem exfc_DD_wf : WfDecl exfc_DD.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [exfc_DD] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [exfc_DD] in Hd. list_mem Hd; simplify_eq/=;
      list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 1.
    + ordered 0.
    + ordered 0.
  - apply (Packs_acyclic_of_rank exfc_rank), exfc_DD_Packs.
  - intros d Hd. cbv delta [exfc_DD] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma exfc_paths_T π : PathOf exfc_DD tT π ↔ π = [] ∨ π = [κK].
Proof.
  rewrite <-(paths_of_spec _ _ exfc_DD_wf). change (paths_of exfc_DD tT) with [[]; [κK]]. set_solver.
Qed.

Lemma exfc_paths_S π : PathOf exfc_DD tS π ↔ π = [].
Proof. rewrite <-(paths_of_spec _ _ exfc_DD_wf). change (paths_of exfc_DD tS) with [@nil Key]. set_solver. Qed.

Definition exfc_Θ : Theta := {[Rx := tT]}.

Lemma exfc_tyat_S : TyAt exfc_DD exfc_Θ p1 tS.
Proof. tyat. Qed.

Lemma exfc_desc_nil π : Desc exfc_DD tT [] π ↔ π = [] ∨ π = [κK].
Proof. rewrite Desc_root. apply exfc_paths_T. Qed.

Lemma exfc_desc_K π : Desc exfc_DD tT [κK] π ↔ π = [κK].
Proof.
  split.
  - intros (τ & πc & Ht & Hp & ->). assert (τ = tS) as ->.
    { apply (TypeAt_functional _ _ _ _ Ht). apply type_at_exact_spec. reflexivity. }
    apply exfc_paths_S in Hp as ->. reflexivity.
  - intros ->. exists tS, []. split_and!; [apply type_at_exact_spec; reflexivity|constructor|reflexivity].
Qed.

Lemma exfc_DescAt_ε q : DescAt exfc_DD exfc_Θ pε q ↔ q = [] ∨ q = [κK].
Proof.
  unfold DescAt. simpl. split.
  - intros (τR & [= <-] & Hd). by apply exfc_desc_nil.
  - intros Hq. exists tT. split; [done|]. by apply exfc_desc_nil.
Qed.

Lemma exfc_DescAt_p1 q : DescAt exfc_DD exfc_Θ p1 q ↔ q = [κK].
Proof.
  unfold DescAt. simpl. split.
  - intros (τR & [= <-] & Hd). by apply exfc_desc_K.
  - intros Hq. exists tT. split; [done|]. by apply exfc_desc_K.
Qed.

Lemma exfc_PathsAt_ε πc : PathsAt exfc_DD exfc_Θ pε πc ↔ πc = [] ∨ πc = [κK].
Proof.
  unfold PathsAt. split.
  - intros (τ & (τR & [= <-] & Ht) & Hp). simpl in Ht. apply TypeAt_nil_inv in Ht as ->. by apply exfc_paths_T.
  - intros Hπ. exists tT. split; [tyat|by apply exfc_paths_T].
Qed.

Lemma exfc_PathsAt_p1 πc : PathsAt exfc_DD exfc_Θ p1 πc ↔ πc = [].
Proof.
  unfold PathsAt. split.
  - intros (τ & Hτ & Hp). assert (τ = tS) as -> by (eapply TyAt_functional; [exact Hτ|exact exfc_tyat_S]).
    by apply exfc_paths_S.
  - intros ->. exists tS. split; [exact exfc_tyat_S|constructor].
Qed.

Lemma exfc_PathsReg πc : PathsReg exfc_DD exfc_Θ Rx πc ↔ πc = [] ∨ πc = [κK].
Proof.
  unfold PathsReg. split.
  - intros (τR & [= <-] & Hp). by apply exfc_paths_T.
  - intros Hπ. exists tT. split; [done|by apply exfc_paths_T].
Qed.

Lemma exfc_tof_K : TypeOfField exfc_DD cK 1 tS.
Proof.
  apply (TypeOfField_of_InCtors tT _ [tS]); [apply wf_names_unique, exfc_DD_wf| |lia|done]. by_decide.
Qed.

(** The family update on [Desc(R, π)], at a singleton allocation environment. *)
Lemma exfc_desc_singleton (Θ : Theta) R τR π L f g : Θ !! R = Some τR → PathOf exfc_DD τR π →
  FamEq (fam_desc exfc_DD τR π L f) g →
  opt_rel AEnvEq (a_desc exfc_DD Θ {[R := Started f]} R π L) (Some {[R := Started g]}).
Proof.
  intros HΘ Hp Hfg.
  assert (a_desc exfc_DD Θ {[R := Started f]} R π L =
    Some (<[R := Started (fam_desc exfc_DD τR π L f)]> {[R := Started f]}))
    as -> by (apply a_desc_Some; exists τR, f; split_and!; [done|done|apply lookup_singleton|done]).
  simpl. rewrite insert_singleton. intros R'.
  destruct (decide (R' = R)) as [->|Hne]; [rewrite !lookup_singleton; exact Hfg|by rewrite !lookup_singleton_ne].
Qed.

Lemma exfc_PathOf_K : PathOf exfc_DD tT [κK].
Proof. apply exfc_paths_T. by right. Qed.

(** *** The contexts *)

Local Notation Acx a := ({[Rx := Started (fam_const exfc_DD tT a)]} : AEnv).

Definition exfc_A2 : AEnv := {[Rx := Started (fam_point (fam_const exfc_DD tT Lxx) [κK] Lp)]}.
Definition exfc_A4 : AEnv := {[Rx := Started (fam_point (fam_const exfc_DD tT Lxx) [κK] Lff)]}.
Definition exfc_A7 : AEnv := {[Rx := Started (fam_point (fam_const exfc_DD tT Lxx) [] L1c)]}.

Definition exfc_C0 : CEnv := {[loc_root Lz Rx := LStart Rx tT]}.
Definition exfc_C1 : CEnv := <[lx0 := LAdvTags lz0 cK0]> exfc_C0.
Definition exfc_C2 : CEnv := <[lp1 := LAdvTags lx1 cCons]> exfc_C1.
Definition exfc_C4 : CEnv := <[lf1 := LAfter (MkLTy tS lp1)]> exfc_C2.
Definition exfc_C7 : CEnv := <[l10 := LAdvField lx0 cK 1 (MkLTy tS lx1)]> exfc_C4.

Definition exfc_Γ3 : TEnv := <[v1 := MkLTy tS lp1]> ∅.
Definition exfc_Γ5 : TEnv := <[v2 := MkLTy tS lf1]> exfc_Γ3.
Definition exfc_Γ6 : TEnv := <[vs := MkLTy tS lx1]> exfc_Γ5.
Definition exfc_Γ8 : TEnv := <[vt := MkLTy tT lx0]> exfc_Γ6.
Definition exfc_Σ3 : LocSet := ∅ ∪ {[lp1]}.
Definition exfc_Σ5 : LocSet := exfc_Σ3 ∪ {[lf1]}.
Definition exfc_Σ6 : LocSet := exfc_Σ5 ∪ {[lx1]}.
Definition exfc_Σ8 : LocSet := exfc_Σ6 ∪ {[lx0]}.

Definition exfc_N0 : LocSet := {[lz0; lz1]}.
Definition exfc_N1 : LocSet := {[lz0; lx0; lx1]}.
Definition exfc_N2 : LocSet := {[lz0; lx0; lx1; lp1]}.
Definition exfc_N4 : LocSet := {[lz0; lx0; lx1; lf1]}.
Definition exfc_N6 : LocSet := {[lz0; lx0]}.
Definition exfc_N7 : LocSet := exfc_N6 ∪ {[l10]}.
Definition exfc_N8 : LocSet := {[lz0]}.
Definition exfc_U3 : LocSet := {[lp1]}.
Definition exfc_U5 : LocSet := {[lp1; lf1]}.
Definition exfc_U6 : LocSet := {[lx1]}.
Definition exfc_U8 : LocSet := {[lx0]}.
Definition exfc_U9 : LocSet := {[lz0]}.

Definition exfc_Ωf : AlCtx := MkAlCtx (Acx Lz) ∅ exfc_U9.
Definition exfc_tz : LTy := MkLTy tT lz0.

(** *** The term *)

Definition exfc_e8 : Expr := EData cK0 lz0 [VVar vt].
Definition exfc_e7 : Expr := ELet vt (MkLTy tT lx0) (EData cK lx0 [VVar vs]) exfc_e8.
Definition exfc_e6 : Expr := ELetLoc l10 (LAdvField lx0 cK 1 (MkLTy tS lx1)) exfc_e7.
Definition exfc_e5 : Expr := ELet vs (MkLTy tS lx1) (EData cCons lx1 [VVar v1; VVar v2]) exfc_e6.
Definition exfc_e4 : Expr := ELet v2 (MkLTy tS lf1) (EData cNil lf1 []) exfc_e5.
Definition exfc_e3 : Expr := ELetLoc lf1 (LAfter (MkLTy tS lp1)) exfc_e4.
Definition exfc_e2 : Expr := ELet v1 (MkLTy tS lp1) (EData cNil lp1 []) exfc_e3.
Definition exfc_e1 : Expr := ELetLoc lp1 (LAdvTags lx1 cCons) exfc_e2.
Definition exfc_e0 : Expr := ELetLoc lx0 (LAdvTags lz0 cK0) exfc_e1.

(** *** The derivation, innermost first *)

Definition exfc_jv (G : TyCtx) (Ω : AlCtx) (x : Var) (t : LTy) : rtree TLabel :=
  leaf RVar (MkEJ exfc_Θ G Ω (EVal (VVar x)) t Ω).

Definition exfc_d8 : rtree TLabel :=
  RNode (MkTLabel (RData [tT] [] [Lxx])
    (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ8 exfc_Σ8 exfc_C7) (MkAlCtx (Acx Lxx) exfc_N8 exfc_U8) exfc_e8 exfc_tz exfc_Ωf)))
    [exfc_jv (MkTyCtx exfc_Γ8 exfc_Σ8 exfc_C7) (MkAlCtx (Acx Lxx) exfc_N8 exfc_U8) vt (MkLTy tT lx0)].
Definition exfc_d7k : rtree TLabel :=
  RNode (MkTLabel (RData [tS] [L1c] [])
    (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ6 exfc_Σ6 exfc_C7) (MkAlCtx exfc_A7 exfc_N7 exfc_U6) (EData cK lx0 [VVar vs])
      (MkLTy tT lx0) (MkAlCtx (Acx Lxx) exfc_N8 exfc_U8))))
    [exfc_jv (MkTyCtx exfc_Γ6 exfc_Σ6 exfc_C7) (MkAlCtx exfc_A7 exfc_N7 exfc_U6) vs (MkLTy tS lx1)].
Definition exfc_d7 : rtree TLabel :=
  RNode (MkTLabel (RLet (MkAlCtx (Acx Lxx) exfc_N8 exfc_U8))
    (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ6 exfc_Σ6 exfc_C7) (MkAlCtx exfc_A7 exfc_N7 exfc_U6) exfc_e7 exfc_tz exfc_Ωf)))
    [exfc_d7k; exfc_d8].
Definition exfc_d6 : rtree TLabel :=
  RNode (MkTLabel RField
    (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ6 exfc_Σ6 exfc_C4) (MkAlCtx (Acx Lxx) exfc_N6 exfc_U6) exfc_e6 exfc_tz exfc_Ωf)))
    [exfc_d7].
Definition exfc_d5c : rtree TLabel :=
  RNode (MkTLabel (RData [tS; tS] [] [Lp; Lff])
    (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ5 exfc_Σ5 exfc_C4) (MkAlCtx exfc_A4 exfc_N1 exfc_U5)
      (EData cCons lx1 [VVar v1; VVar v2]) (MkLTy tS lx1) (MkAlCtx (Acx Lxx) exfc_N6 exfc_U6))))
    [exfc_jv (MkTyCtx exfc_Γ5 exfc_Σ5 exfc_C4) (MkAlCtx exfc_A4 exfc_N1 exfc_U5) v1 (MkLTy tS lp1);
     exfc_jv (MkTyCtx exfc_Γ5 exfc_Σ5 exfc_C4) (MkAlCtx exfc_A4 exfc_N1 exfc_U5) v2 (MkLTy tS lf1)].
Definition exfc_d5 : rtree TLabel :=
  RNode (MkTLabel (RLet (MkAlCtx (Acx Lxx) exfc_N6 exfc_U6))
    (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ5 exfc_Σ5 exfc_C4) (MkAlCtx exfc_A4 exfc_N1 exfc_U5) exfc_e5 exfc_tz exfc_Ωf)))
    [exfc_d5c; exfc_d6].
Definition exfc_d4n : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exfc_Θ (MkTyCtx exfc_Γ3 exfc_Σ3 exfc_C4) (MkAlCtx exfc_A4 exfc_N4 exfc_U3)
    (EData cNil lf1 []) (MkLTy tS lf1) (MkAlCtx exfc_A4 exfc_N1 exfc_U5)).
Definition exfc_d4 : rtree TLabel :=
  RNode (MkTLabel (RLet (MkAlCtx exfc_A4 exfc_N1 exfc_U5))
    (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ3 exfc_Σ3 exfc_C4) (MkAlCtx exfc_A4 exfc_N4 exfc_U3) exfc_e4 exfc_tz exfc_Ωf)))
    [exfc_d4n; exfc_d5].
Definition exfc_d3 : rtree TLabel :=
  RNode (MkTLabel RAfter
    (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ3 exfc_Σ3 exfc_C2) (MkAlCtx exfc_A2 exfc_N1 exfc_U3) exfc_e3 exfc_tz exfc_Ωf)))
    [exfc_d4].
Definition exfc_d2n : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exfc_Θ (MkTyCtx ∅ ∅ exfc_C2) (MkAlCtx exfc_A2 exfc_N2 ∅)
    (EData cNil lp1 []) (MkLTy tS lp1) (MkAlCtx exfc_A2 exfc_N1 exfc_U3)).
Definition exfc_d2 : rtree TLabel :=
  RNode (MkTLabel (RLet (MkAlCtx exfc_A2 exfc_N1 exfc_U3))
    (JExp (MkEJ exfc_Θ (MkTyCtx ∅ ∅ exfc_C2) (MkAlCtx exfc_A2 exfc_N2 ∅) exfc_e2 exfc_tz exfc_Ωf)))
    [exfc_d2n; exfc_d3].
Definition exfc_d1 : rtree TLabel :=
  RNode (MkTLabel (RTags [tS; tS] Lxx)
    (JExp (MkEJ exfc_Θ (MkTyCtx ∅ ∅ exfc_C1) (MkAlCtx (Acx Lxx) exfc_N1 ∅) exfc_e1 exfc_tz exfc_Ωf)))
    [exfc_d2].
Definition exfc_d0 : rtree TLabel :=
  RNode (MkTLabel (RTags [tT] Lz)
    (JExp (MkEJ exfc_Θ (MkTyCtx ∅ ∅ exfc_C0) (MkAlCtx (Acx Lz) exfc_N0 ∅) exfc_e0 exfc_tz exfc_Ωf)))
    [exfc_d1].

Definition exfc_P : Top := MkTop exfc_DD [] exfc_e0.
Definition exfc_b : Boot := MkBoot Rx Lz tT.
Definition exfc_tprog : rtree TLabel :=
  RNode (MkTLabel (RProgram Rx Lz) (JProg (MkPrJ exfc_Θ exfc_P exfc_tz exfc_Ωf))) [exfc_d0].

(** *** Validity *)

Ltac exfc_unf := unfold exfc_Γ8, exfc_Γ6, exfc_Γ5, exfc_Γ3, exfc_Σ8, exfc_Σ6, exfc_Σ5, exfc_Σ3, exfc_C7, exfc_C4,
  exfc_C2, exfc_C1, exfc_C0, exfc_N0, exfc_N1, exfc_N2, exfc_N4, exfc_N6, exfc_N7, exfc_N8, exfc_U3, exfc_U5, exfc_U6,
  exfc_U8, exfc_U9 in *.
Ltac exfc_fresh_set := apply Fresh_locset_iff; intros ?x ?Hx; exfc_unf; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac exfc_fresh_tenv := apply Fresh_tenv_iff; intros ?x ?t ?Hx; exfc_unf; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac exfc_fresh_cenv := apply Fresh_cenv_iff; intros ?l ?le ?Hx; exfc_unf; map_cases Hx; (split; by_decide).

Lemma exfc_valid_jv G Ω x t :
  tc_G G !! x = Some t → lty_loc t ∈ tc_S G → TyAt exfc_DD exfc_Θ (loc_pos (lty_loc t)) (lty_ty t) →
  TValid exfc_DD [] (exfc_jv G Ω x t).
Proof.
  intros H1 H2 H3. destruct G as [Γ Σ C]. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity.
Qed.

Lemma exfc_N_roots (X : LocSet) : (∀ x, x ∈ X → pos_path (loc_pos x) = []) →
  ∀ π' Lx', π' ≠ [] → MkLoc Lx' (pos_extend pε π') ∉ X.
Proof. intros HX π' Lx' Hne Hin. apply HX in Hin. simpl in Hin. done. Qed.

Lemma exfc_famdesc_K L f g :
  (∀ π, π ≠ [κK] → f π = g π) → g [κK] = Some L → FamEq (fam_desc exfc_DD tT [κK] L f) g.
Proof.
  intros H1 H2 π. unfold fam_desc. case_decide as Hd; [by apply exfc_desc_K in Hd as ->|].
  apply H1. intros ->. apply Hd, exfc_desc_K. done.
Qed.

Lemma exfc_point_ne f π π' L : π' ≠ π → fam_point f π L π' = f π'.
Proof. intros Hne. unfold fam_point. by rewrite decide_False. Qed.

Lemma exfc_point_eq f π L : fam_point f π L π = Some L.
Proof. unfold fam_point. by rewrite decide_True. Qed.

Lemma exfc_const_K L : fam_const exfc_DD tT L [κK] = Some L.
Proof. unfold fam_const. rewrite decide_True; [done|exact exfc_PathOf_K]. Qed.

(** [K0 L_z^{R.ε} [t]] *)
Lemma exfc_valid_d8 : TValid exfc_DD [] exfc_d8.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [tT] tT) with 0. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. lia.
    + intros _. exists Lxx, Lz. split_and!; reflexivity.
    + intros k H1 H2. lia.
    + exfc_unf. set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + intros jj a H1 H2. lia.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. apply exfc_N_roots; [|done].
      intros x Hx. exfc_unf. set_unfold in Hx. by subst x.
    + intros _. exists Lxx. split; [reflexivity|obs].
    + intros H. lia.
    + intros jj H1 H2. lia.
    + intros tt a Ha. destruct tt as [|tt]; simpl in Ha; simplify_eq. exfc_unf. set_solver.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. split; [set_solver|]. intros (Hx & Hne & _). exfc_unf. set_solver.
    + intros x. exfc_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & _ & Hn)| ->]; [|set_solver]. exfalso. set_unfold in Hx. subst x. by apply (Hn Lxx); [left|].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [tT] (lty_ty exfc_tz) = 0) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; simplify_eq.
    split_and!; [apply exfc_valid_jv; [reflexivity|exfc_unf; set_solver|tyat]|intros ?; lia|].
    intros _. exists Lxx. split; [done|]. eprem.
Qed.

(** [K L_x^{R.ε} [s]] *)
Lemma exfc_valid_d7k : TValid exfc_DD [] exfc_d7k.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [tS] tT) with 1. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists L1c, Lxx, tS. split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + exfc_unf. set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. exfc_unf. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. apply exfc_N_roots; [|done].
      intros x Hx. exfc_unf. set_unfold in Hx. by repeat destruct Hx as [Hx|Hx]; subst x.
    + intros H. lia.
    + intros _. exists L1c. split_and!; [done|obs|exfc_unf; set_solver].
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exfc_unf. set_solver.
    + intros tt a Ha. done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|by apply const_support in Hf].
    + intros x. exfc_unf. split.
      * intros ->%elem_of_singleton. split_and!; [set_solver|done|intros a ->%elem_of_list_singleton; done|].
        intros (K' & j' & π' & _ & _ & Heq). discriminate Heq.
      * intros (Hx & Hne & Hn & _). set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [set_solver|done|].
        exfalso. by apply (Hn L1c); [left|].
    + intros x. exfc_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & _)| ->]; [|set_solver]. exfalso. set_unfold in Hx. subst x.
        exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl).
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [tS] (lty_ty (MkLTy tT lx0)) = 1) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; simplify_eq.
    split_and!; [apply exfc_valid_jv; [reflexivity|exfc_unf; set_solver|tyat]| |intros ?; lia].
    intros _. exists tS. split; [done|]. eprem.
Qed.

Lemma exfc_valid_d7 : TValid exfc_DD [] exfc_d7.
Proof.
  apply adequacy_Let. exists exfc_d7k, exfc_d8.
  split_and!; [done|apply exfc_valid_d7k|apply exfc_valid_d8|eprem|eprem].
Qed.

Lemma exfc_fresh_d6 : FreshCtx (NAtom L1c) (MkTyCtx exfc_Γ6 exfc_Σ6 exfc_C4) (MkAlCtx (Acx Lxx) exfc_N6 exfc_U6).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [exfc_fresh_tenv|exfc_fresh_set|exfc_fresh_cenv|by apply AFresh_atom_const|exfc_fresh_set|exfc_fresh_set].
Qed.

(** [letloc L_1^{R.ε} = advField(L_x^{R.ε}, K, 1, S@L_x^{R.(K,1)})] *)
Lemma exfc_valid_d6 : TValid exfc_DD [] exfc_d6.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + exfc_unf. set_solver.
    + exfc_unf. set_solver.
    + exfc_unf. set_solver.
    + apply exfc_tof_K.
    + by apply FieldChain_one.
    + apply exfc_fresh_d6.
    + set_solver.
    + done.
  - exists exfc_d7. split_and!; [done|apply exfc_valid_d7|]. simpl. split_and!; done.
Qed.

(** [Cons L_x^{R.(K,1)} [v1, v2]] *)
Lemma exfc_valid_d5c : TValid exfc_DD [] exfc_d5c.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [tS; tS] tS) with 0. simpl. split_and!.
    + done.
    + by_decide.
    + exact exfc_tyat_S.
    + done.
    + done.
    + done.
    + intros jj H1 H2. lia.
    + intros _. exists Lp, Lxx. split_and!; reflexivity.
    + intros k H1 H2. assert (k = 1) as -> by lia. exists Lff, Lp. split_and!; reflexivity.
    + exfc_unf. set_solver.
    + apply notin_fieldlinks_none. reflexivity.
    + intros jj a H1 H2. lia.
    + intros π' Lx' Hp Hne. apply exfc_paths_S in Hp. done.
    + intros _. exists Lff. split; [reflexivity|obs].
    + intros H. lia.
    + intros jj H1 H2. lia.
    + intros tt a Ha. destruct tt as [|[|tt]]; simpl in Ha; simplify_eq; exfc_unf; set_solver.
    + apply (exfc_desc_singleton _ _ tT); [reflexivity|exact exfc_PathOf_K|].
      apply exfc_famdesc_K; [|apply exfc_const_K]. intros π Hπ. by apply exfc_point_ne.
    + intros x. exfc_unf. split.
      * intros Hx. split_and!; [set_solver|set_solver|intros a Ha; set_unfold in Ha; done|].
        intros (K' & j' & π' & Hp & _). apply exfc_paths_S in Hp. done.
      * intros (Hx & Hne & _ & _). set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [set_solver|set_solver|done].
    + intros x. exfc_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & _ & Hn)| ->]; [|set_solver]. exfalso. set_unfold in Hx.
        destruct Hx as [->| ->]; [by apply (Hn Lp); [left|]|by apply (Hn Lff); [right; left|]].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [tS; tS] (lty_ty (MkLTy tS lx1)) = 0) by reflexivity. rewrite Hm.
    destruct i as [|[|i]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [apply exfc_valid_jv; [reflexivity|exfc_unf; set_solver|exact exfc_tyat_S]|intros ?; lia|].
      intros _. exists Lp. split; [done|]. eprem.
    + split_and!; [apply exfc_valid_jv; [reflexivity|exfc_unf; set_solver|exact exfc_tyat_S]|intros ?; lia|].
      intros _. exists Lff. split; [done|]. eprem.
Qed.

Lemma exfc_valid_d5 : TValid exfc_DD [] exfc_d5.
Proof.
  apply adequacy_Let. exists exfc_d5c, exfc_d6.
  split_and!; [done|apply exfc_valid_d5c|apply exfc_valid_d6|eprem|eprem].
Qed.

(** [Nil L_f^{R.(K,1)}] *)
Lemma exfc_valid_d4n : TValid exfc_DD [] exfc_d4n.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] tS) with 0. simpl. split_and!.
  - done.
  - by_decide.
  - exact exfc_tyat_S.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - exfc_unf. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply exfc_paths_S in Hp. done.
  - intros H. lia.
  - intros _. exists Lff. split_and!; [done|obs|exfc_unf; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exfc_desc_singleton _ _ tT); [reflexivity|exact exfc_PathOf_K|].
    apply exfc_famdesc_K; [done|apply exfc_point_eq].
  - intros x. exfc_unf. split.
    + intros Hx. split_and!; [set_solver|set_solver|intros a Ha; set_unfold in Ha; done|].
      intros (K' & j' & π' & Hp & _). apply exfc_paths_S in Hp. done.
    + intros (Hx & Hne & _ & _). set_unfold in Hx.
      destruct Hx as [[[->| ->]| ->]| ->]; [set_solver|set_solver|set_solver|done].
  - intros x. exfc_unf. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left|by right].
      split_and!; [set_solver|intros jj H1 H2; lia|intros a Ha; by apply elem_of_nil in Ha].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exfc_valid_d4 : TValid exfc_DD [] exfc_d4.
Proof.
  apply adequacy_Let. exists exfc_d4n, exfc_d5.
  split_and!; [done|apply exfc_valid_d4n|apply exfc_valid_d5|eprem|eprem].
Qed.

Lemma exfc_fresh_d3 : FreshCtx (NAtom Lff) (MkTyCtx exfc_Γ3 exfc_Σ3 exfc_C2) (MkAlCtx exfc_A2 exfc_N1 exfc_U3).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [exfc_fresh_tenv|exfc_fresh_set|exfc_fresh_cenv| |exfc_fresh_set|exfc_fresh_set].
  apply AFresh_atom. intros R f π L' HA Hf. unfold exfc_A2 in HA.
  apply lookup_singleton_Some in HA as [_ [= <-]]. unfold fam_point in Hf.
  destruct (decide (π = [κK])); [by injection Hf as <-|]. by apply fam_const_Some in Hf as [-> _].
Qed.

(** [letloc L_f^{R.(K,1)} = after(S@L'^{R.(K,1)})]: [R_f] *)
Lemma exfc_valid_d3 : TValid exfc_DD [] exfc_d3.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + exfc_unf. set_solver.
    + exact exfc_tyat_S.
    + exfc_unf. set_solver.
    + exfc_unf. set_solver.
    + intros _. exists Lxx. exfc_unf. set_solver.
    + intros πc Lx' Hp Hne. apply exfc_PathsAt_p1 in Hp. done.
    + apply exfc_fresh_d3.
    + set_solver.
    + done.
  - exists exfc_d4. split_and!; [done|apply exfc_valid_d4|]. simpl. split_and!; try done.
    + apply (exfc_desc_singleton _ _ tT); [reflexivity|exact exfc_PathOf_K|].
      apply exfc_famdesc_K; [|apply exfc_point_eq]. intros π Hπ. by rewrite !exfc_point_ne.
    + intros x. exfc_unf. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by left; set_solver|by right; exists [κK]; split; [apply exfc_DescAt_p1|]].
      * intros [Hx|(q & Hq%exfc_DescAt_p1 & ->)]; [set_solver|]. subst q. set_solver.
Qed.

(** [Nil L'^{R.(K,1)}] *)
Lemma exfc_valid_d2n : TValid exfc_DD [] exfc_d2n.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] tS) with 0. simpl. split_and!.
  - done.
  - by_decide.
  - exact exfc_tyat_S.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - exfc_unf. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply exfc_paths_S in Hp. done.
  - intros H. lia.
  - intros _. exists Lp. split_and!; [done|obs|exfc_unf; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (exfc_desc_singleton _ _ tT); [reflexivity|exact exfc_PathOf_K|].
    apply exfc_famdesc_K; [done|apply exfc_point_eq].
  - intros x. exfc_unf. split.
    + intros Hx. split_and!; [set_solver|set_solver|intros a Ha; set_unfold in Ha; done|].
      intros (K' & j' & π' & Hp & _). apply exfc_paths_S in Hp. done.
    + intros (Hx & Hne & _ & _). set_unfold in Hx.
      destruct Hx as [[[->| ->]| ->]| ->]; [set_solver|set_solver|set_solver|done].
  - intros x. exfc_unf. split.
    + intros ->%elem_of_singleton. by right.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exfc_valid_d2 : TValid exfc_DD [] exfc_d2.
Proof.
  apply adequacy_Let. exists exfc_d2n, exfc_d3.
  split_and!; [done|apply exfc_valid_d2n|apply exfc_valid_d3|eprem|eprem].
Qed.

Lemma exfc_fresh_d1 : FreshCtx (NAtom Lp) (MkTyCtx ∅ ∅ exfc_C1) (MkAlCtx (Acx Lxx) exfc_N1 ∅).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [exfc_fresh_tenv|exfc_fresh_set|exfc_fresh_cenv|by apply AFresh_atom_const|exfc_fresh_set|exfc_fresh_set].
Qed.

(** [letloc L'^{R.(K,1)} = advTags(L_x^{R.(K,1)}, Cons)] *)
Lemma exfc_valid_d1 : TValid exfc_DD [] exfc_d1.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + exfc_unf. set_solver.
    + exists tS. change (num_factored [tS; tS] tS) with 0.
      split_and!; [exact exfc_tyat_S|by_decide|simpl; lia|by apply FieldChain_one].
    + apply CR_base. apply notin_fieldlinks_none. reflexivity.
    + intros κ π' Lx' Hp. apply exfc_PathsAt_p1 in Hp. done.
    + apply exfc_fresh_d1.
    + set_solver.
    + done.
  - exists exfc_d2. split_and!; [done|apply exfc_valid_d2|]. simpl. split_and!; try done.
    + apply (exfc_desc_singleton _ _ tT); [reflexivity|exact exfc_PathOf_K|].
      apply exfc_famdesc_K; [|apply exfc_point_eq]. intros π Hπ. by rewrite exfc_point_ne.
    + intros x. exfc_unf. split.
      * intros Hx. split.
        -- set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
             first [by left; set_solver|by right; exists [κK]; split; [apply exfc_DescAt_p1|]].
        -- intros (κ & π' & Hp & _). apply exfc_PathsAt_p1 in Hp. done.
      * intros [[Hx|(q & Hq%exfc_DescAt_p1 & ->)] _]; [set_solver|]. subst q. set_solver.
Qed.

Lemma exfc_fresh_d0 : FreshCtx (NAtom Lxx) (MkTyCtx ∅ ∅ exfc_C0) (MkAlCtx (Acx Lz) exfc_N0 ∅).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [exfc_fresh_tenv|exfc_fresh_set|exfc_fresh_cenv|by apply AFresh_atom_const|exfc_fresh_set|exfc_fresh_set].
Qed.

(** [letloc L_x^{R.ε} = advTags(L_z^{R.ε}, K0)] *)
Lemma exfc_valid_d0 : TValid exfc_DD [] exfc_d0.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + exfc_unf. set_solver.
    + exists tT. change (num_factored [tT] tT) with 0.
      split_and!; [tyat|by_decide|simpl; lia|by apply FieldChain_one].
    + apply CR_base. eapply notin_fieldlinks_other; [reflexivity|done].
    + intros κ π' Lx' Hp Hin. apply exfc_PathsAt_ε in Hp as [Hp|Hp]; [done|]. injection Hp as -> ->.
      exfc_unf. set_unfold in Hin. destruct Hin as [Hin|Hin]; simplify_eq Hin; intros; subst; split; [done|by simpl].
    + apply exfc_fresh_d0.
    + set_solver.
    + done.
  - exists exfc_d1. split_and!; [done|apply exfc_valid_d1|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. exfc_unf. split.
      * intros Hx. split.
        -- set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
             first [by left; set_solver
                   |by right; exists []; split; [apply exfc_DescAt_ε; by left|]
                   |by right; exists [κK]; split; [apply exfc_DescAt_ε; by right|]].
        -- intros (κ & π' & Hp & _ & Heq). set_unfold in Hx.
           repeat destruct Hx as [Hx|Hx]; subst x; simplify_eq Heq.
      * intros [[Hx|(q & Hq%exfc_DescAt_ε & ->)] Hn].
        -- set_unfold in Hx. destruct Hx as [->| ->]; [set_solver|]. exfalso. apply Hn.
           exists κK, []. split_and!; [apply exfc_PathsAt_ε; by right|done|reflexivity].
        -- destruct Hq as [->| ->]; set_solver.
Qed.

Lemma exfc_valid_tprog : TValid exfc_DD [] exfc_tprog.
Proof.
  apply adequacy_Program. split_and!.
  - unfold Rule_Program. simpl. split_and!.
    + done.
    + done.
    + apply exfc_DD_wf.
    + constructor.
    + constructor.
    + reflexivity.
    + by exists tT.
    + set_solver.
    + intros x Hx. unfold exfc_U9 in Hx. by apply elem_of_singleton in Hx as ->.
  - done.
  - intros i fd k Hfd. done.
  - exists exfc_d0. split_and!; [done|apply exfc_valid_d0|]. simpl. split_and!; try done.
    + exists tT. split; [done|reflexivity].
    + exists tT. split; [done|reflexivity].
    + intros x. unfold exfc_N0. split.
      * intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
          first [by exists []; split; [apply exfc_PathsReg; by left|]
                |by exists [κK]; split; [apply exfc_PathsReg; by right|]].
      * intros (π & Hπ%exfc_PathsReg & ->). destruct Hπ as [->| ->]; set_solver.
Qed.

(** *** Admission and the initial configuration's store well-formedness *)

Lemma exfc_started : StartedOnly exfc_DD exfc_Θ Rx Lz (Acx Lz).
Proof. exists tT. split; [done|reflexivity]. Qed.

Lemma exfc_seed : SeedSet exfc_DD exfc_Θ Rx Lz exfc_N0.
Proof.
  intros x. unfold exfc_N0. split.
  - intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
      first [by exists []; split; [apply exfc_PathsReg; by left|]
            |by exists [κK]; split; [apply exfc_PathsReg; by right|]].
  - intros (π & Hπ%exfc_PathsReg & ->). destruct Hπ as [->| ->]; set_solver.
Qed.

Lemma exfc_admitted : AdmittedWith exfc_P exfc_b exfc_Θ exfc_tprog exfc_tz exfc_Ωf.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - apply Consistent_iff. by_decide.
  - by_decide.
  - by_decide.
  - reflexivity.
  - split; [exact exfc_valid_tprog|reflexivity].
Qed.

Definition exfc_M0 : MEnv := init_menv exfc_DD exfc_b.
Definition exfc_G0 : TyCtx := MkTyCtx ∅ ∅ exfc_C0.
Definition exfc_Ω0 : AlCtx := MkAlCtx (Acx Lz) exfc_N0 ∅.

Lemma exfc_storewf0 : StoreWF exfc_DD exfc_Θ ∅ exfc_C0 (Acx Lz) exfc_N0 ∅ exfc_M0 [].
Proof. exact (init_storewf _ _ _ _ _ _ exfc_admitted (Acx Lz) exfc_N0 exfc_started exfc_seed). Qed.

Lemma exfc_wlog0 : WLog (AllocPos exfc_DD exfc_Θ exfc_M0) [].
Proof. exact (initial_wlog _ _ _ _ _ _ exfc_admitted). Qed.

Lemma exfc_mwf0 : MWF exfc_DD exfc_Θ exfc_M0.
Proof. exact (init_mwf _ _ _ _ _ _ exfc_admitted). Qed.

Lemma exfc_aofsort0 : AOfSort exfc_DD exfc_Θ (Acx Lz).
Proof. exact (init_aofsort _ _ _ _ _ _ exfc_admitted (Acx Lz) exfc_started). Qed.

Lemma exfc_cc_d0 : ClauseComplete exfc_d0.
Proof.
  unfold exfc_d0, exfc_d1, exfc_d2, exfc_d2n, exfc_d3, exfc_d4, exfc_d4n, exfc_d5, exfc_d5c, exfc_d6, exfc_d7, exfc_d7k,
    exfc_d8, exfc_jv, leaf.
  exfc_cc.
Qed.

Lemma exfc_sb_e0 : SinglyBoundAgainst exfc_e0 [] Lz Rx.
Proof. by_decide. Qed.

Lemma exfc_out_root : ∀ y, y ∈ ac_U exfc_Ωf → pos_path (loc_pos y) = [].
Proof. intros y Hy. unfold exfc_Ωf, exfc_U9 in Hy. simpl in Hy. by apply elem_of_singleton in Hy as ->. Qed.

Lemma exfc_obs0 : ObsAt exfc_DD exfc_Θ (Acx Lz) pε (OLoc lz0).
Proof. obs. Qed.

Definition exfc_aRf : NodeAddr := [0; 0; 1].

Lemma exfc_HRf : label_at exfc_d0 exfc_aRf =
  Some (MkTLabel RAfter (JExp (MkEJ exfc_Θ (MkTyCtx exfc_Γ3 exfc_Σ3 exfc_C2) (MkAlCtx exfc_A2 exfc_N1 exfc_U3)
    (ELetLoc lf1 (LAfter (MkLTy tS lp1)) exfc_e4) exfc_tz exfc_Ωf))).
Proof. reflexivity. Qed.

(** *** The statement, its failing hypothesis, and its failure here *)

(** lem:future-claim-branch as first stated: the repaired statement
    ([lem_future_claim_branch]) without [LetPath t a], [R_f] any
    T-LetLoc-After node of [t]. *)
Definition exfc_Superseded : Prop :=
  ∀ (DD : Decls) (FD : list FunDecl) t Θ G Ω e τ Ω' St M Lb Rb a Θf Gf Ωf lf tf eb τf Ωf' R π0 K j Br,
    WfDecl DD → WLog (AllocPos DD Θ M) St →
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
    StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
    SinglyBoundAgainst e FD Lb Rb →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    (∃ l, ObsAt DD Θ (ac_A Ω) (MkPos R []) (OLoc l)) →
    label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) eb) τf Ωf'))) →
    loc_pos lf = MkPos R (π0 ++ [MkKey K j]) →
    Branch t Br → MkBnd a SIn ∈ Br →
    FactoredFieldConsumer DD t Θ G Ω Br R π0 K j.

(** The repaired statement's extra hypothesis fails at [R_f]: [D]'s root
    is a T-LetLoc-Advance-Tags, so its T-Let first-premise descent is the
    root alone. *)
Lemma exfc_letpath_d0 a : LetPath exfc_d0 a ↔ a = [].
Proof.
  split; [|intros ->; done]. destruct a as [|i a]; [done|]. simpl. intros (_ & (mid & Hm) & _). discriminate Hm.
Qed.

Lemma exfc_not_letpath_Rf : ¬ LetPath exfc_d0 exfc_aRf.
Proof. rewrite exfc_letpath_d0. done. Qed.

Definition exfc_c5 : NodeAddr := [0; 0; 1; 0; 1; 0].
Definition exfc_c7 : NodeAddr := [0; 0; 1; 0; 1; 1; 0; 0].

Lemma exfc_d0_data :
  data_addrs_ok exfc_d0 [[0; 0; 0]; [0; 0; 1; 0; 0]; exfc_c5; exfc_c7; [0; 0; 1; 0; 1; 1; 0; 1]] = true.
Proof. reflexivity. Qed.

(** The conclusion fails at [D], on every branch: a consumer's destination
    [L_x^{R.ε}] in [D]'s input [N = {L_z^{R.ε}, L_z^{R.(K,1)}}] is
    [L_z^{R.ε}], and no T-DataConstructor of [D] builds [K] there (the
    [K] at [exfc_c7] builds at [L_x^{R.ε}], [L_x] bound by [D]'s own root
    [letloc]). *)
Lemma exfc_no_consumer Br : ¬ FactoredFieldConsumer exfc_DD exfc_d0 exfc_Θ exfc_G0 exfc_Ω0 Br Rx [] cK 1.
Proof.
  intros H. apply exfc_FFC_iff in H as (Lx & c & E & lC & τs & Ls & Ls' & Θc & Gc & Ωc & args & τC & Ωc' & -> & Hl & _ & HN
    & _).
  simpl in HN. unfold exfc_N0 in HN. set_unfold in HN.
  assert (Lx = Lz) as -> by (destruct HN as [HN|HN]; simplify_eq HN; done).
  pose proof (exfc_data_at exfc_d0 _ c _ exfc_d0_data Hl ltac:(by eexists _, _, _)) as Hc.
  repeat (apply elem_of_cons in Hc as [->|Hc]); [discriminate Hl..|by apply not_elem_of_nil in Hc].
Qed.

(** [D]'s own consumption of [L_f^{R.(K,1)}]: the [Cons] at [exfc_c5] at
    its chain site (destination [L_x^{R.(K,1)}]), then the [K] at
    [exfc_c7] consuming [L_x^{R.(K,1)}] as its factored field [(K,1)]
    (destination [L_x^{R.ε}]); neither [L_x] location is in [D]'s input
    [N]. *)
Lemma exfc_d0_chain :
  Consumes exfc_d0 exfc_c5 lf1 ∧ ChainConsumes exfc_DD exfc_d0 exfc_c5 lf1 lx1 ∧
  Consumes exfc_d0 exfc_c7 lx1 ∧ FieldConsumes exfc_DD exfc_d0 exfc_c7 lx1 lx0 κK ∧
  (∀ c, Consumes exfc_d0 c lf1 → c = exfc_c5) ∧ (∀ c, Consumes exfc_d0 c lx1 → c = exfc_c7) ∧
  lx0 ∉ exfc_N0 ∧ lx1 ∉ exfc_N0.
Proof.
  split_and!.
  - split; [|split; by_decide]. exists exfc_d5c, [tS; tS], [], [Lp; Lff]. split; reflexivity.
  - pose proof exfc_valid_d5c as Hv. unfold exfc_d5c in Hv. apply adequacy_Data in Hv as (Hr & _).
    exists [tS; tS], [], [Lp; Lff], exfc_Θ, exfc_Γ5, exfc_Σ5, exfc_C4, exfc_A4, exfc_N1, exfc_U5, cCons,
      [VVar v1; VVar v2], (MkLTy tS lx1), (Acx Lxx), exfc_N6, exfc_U6, 1, Lff.
    split_and!; [split; [reflexivity|exact Hr]|reflexivity|reflexivity].
  - split; [|split; by_decide]. exists exfc_d7k, [tS], [L1c], []. split; reflexivity.
  - pose proof exfc_valid_d7k as Hv. unfold exfc_d7k in Hv. apply adequacy_Data in Hv as (Hr & _).
    exists [tS], [L1c], [], exfc_Θ, exfc_Γ6, exfc_Σ6, exfc_C7, exfc_A7, exfc_N7, exfc_U6, cK, [VVar vs],
      (MkLTy tT lx0), (Acx Lxx), exfc_N8, exfc_U8, 1.
    split_and!; [split; [reflexivity|exact Hr]|reflexivity|lia|reflexivity|reflexivity].
  - intros c Hc. exact (consumer_at exfc_d0 [lf1] exfc_c5 eq_refl c lf1 ltac:(by left) Hc).
  - intros c Hc. exact (consumer_at exfc_d0 [lx1] exfc_c7 eq_refl c lx1 ltac:(by left) Hc).
  - unfold exfc_N0. set_solver.
  - unfold exfc_N0. set_solver.
Qed.

(** The superseded statement is false: at [D] every hypothesis holds — the
    store well-formedness of the initial configuration from admission
    ([init_storewf]), its write log, map and allocation environment —
    with [R_f] at [[0;0;1]], [L_f^{R.(K,1)}], [π₀ = ε], [(K, j) = (K, 1)],
    and a branch through [In(R_f)]; the conclusion does not. *)
Theorem exfc_superseded_false : ¬ exfc_Superseded.
Proof.
  intros H. destruct (branch_exists exfc_d0 (MkBnd exfc_aRf SIn) ltac:(by_decide)) as (Br & HBr & Hin).
  apply (exfc_no_consumer Br).
  exact (H exfc_DD [] exfc_d0 exfc_Θ exfc_G0 exfc_Ω0 exfc_e0 exfc_tz exfc_Ωf [] exfc_M0 Lz Rx exfc_aRf exfc_Θ
    (MkTyCtx exfc_Γ3 exfc_Σ3 exfc_C2) (MkAlCtx exfc_A2 exfc_N1 exfc_U3) lf1 (MkLTy tS lp1) exfc_e4 exfc_tz exfc_Ωf
    Rx [] cK 1 Br exfc_DD_wf exfc_wlog0 exfc_valid_d0 exfc_cc_d0 eq_refl exfc_aofsort0 exfc_mwf0 exfc_storewf0
    exfc_sb_e0 exfc_out_root (ex_intro _ lz0 exfc_obs0) exfc_HRf eq_refl HBr Hin).
Qed.

(** The instance, with each hypothesis of [lem_future_claim_branch]
    exhibited and the one that fails named: [LetPath exfc_d0 [0;0;1]]. *)
Example exfc_cex_main :
  AdmittedWith exfc_P exfc_b exfc_Θ exfc_tprog exfc_tz exfc_Ωf ∧
  WfDecl exfc_DD ∧ WLog (AllocPos exfc_DD exfc_Θ exfc_M0) [] ∧
  TValid exfc_DD [] exfc_d0 ∧ ClauseComplete exfc_d0 ∧
  tconcl exfc_d0 = JExp (MkEJ exfc_Θ exfc_G0 exfc_Ω0 exfc_e0 exfc_tz exfc_Ωf) ∧
  AOfSort exfc_DD exfc_Θ (Acx Lz) ∧ MWF exfc_DD exfc_Θ exfc_M0 ∧
  StoreWF exfc_DD exfc_Θ ∅ exfc_C0 (Acx Lz) exfc_N0 ∅ exfc_M0 [] ∧
  SinglyBoundAgainst exfc_e0 [] Lz Rx ∧ (∀ y, y ∈ ac_U exfc_Ωf → pos_path (loc_pos y) = []) ∧
  ObsAt exfc_DD exfc_Θ (Acx Lz) pε (OLoc lz0) ∧
  label_at exfc_d0 exfc_aRf = Some (rlabel exfc_d3) ∧ loc_pos lf1 = MkPos Rx ([] ++ [κK]) ∧
  (∃ Br, Branch exfc_d0 Br ∧ MkBnd exfc_aRf SIn ∈ Br) ∧
  (* the failing hypothesis *)
  ¬ LetPath exfc_d0 exfc_aRf ∧ (∀ a, LetPath exfc_d0 a ↔ a = []) ∧
  (* the conclusion fails on every branch *)
  (∀ Br, ¬ FactoredFieldConsumer exfc_DD exfc_d0 exfc_Θ exfc_G0 exfc_Ω0 Br Rx [] cK 1) ∧
  ¬ exfc_Superseded.
Proof.
  split_and!; [exact exfc_admitted|exact exfc_DD_wf|exact exfc_wlog0|exact exfc_valid_d0|exact exfc_cc_d0|reflexivity
    |exact exfc_aofsort0|exact exfc_mwf0|exact exfc_storewf0|exact exfc_sb_e0|exact exfc_out_root|exact exfc_obs0|reflexivity
    |reflexivity| |exact exfc_not_letpath_Rf|exact exfc_letpath_d0|exact exfc_no_consumer|exact exfc_superseded_false].
  apply branch_exists. by_decide.
Qed.
