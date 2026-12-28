(** * lem:call-output-stable, the ascent and the two-order refutation: examples

    Labels. "complete application": a theorem of
    [Results.CallOutputStable] or [Results.LEValueAscent] applied with
    every hypothesis discharged at an actual valid, clause-complete
    derivation (and, for [le_ascent], an actual store and map); its
    conclusion read concretely. "contradiction test": [False] derived from
    hypothetical premises describing a configuration that cannot exist.
    "hypothesis-failure test": an actual valid tree where one hypothesis
    fails and the conclusion fails with it. [lem_call_output_stable] is
    applied at [AppAt t pK l_out], [FreeAtom t (loc_atom l_out)] (by
    [rootN_free]: [l_out] pending at the root input, subject scope
    discipline) and explicit [Flow] witnesses built from [Gen] edges.

    1. [excos_case_three] (complete application; [Examples.TraceCase]'s
       [tasym = case y of Leaf → Leaf L^R | Node … → f [L^R] ()], [K] the
       call at [[2;0]], [l_out = L^R]): read at the root input [In([])],
       at the intermediate clause input [In([2])] (a pattern boundary;
       the scrutinee is a value premise with no boundary) and at [In(K)];
       each boundary's [N = {L^R, L^{R.(Node,1)}}] and [A = {R ↦ L_const}]
       named; after [K], [N(Out(K)) = ∅] and [Out(K) ⋠ In(K)].
       [excos_let_mid] (complete application; new tree [excos_tlm =
       let p = MkP L^{R.(Node,1)} in f [L^R] ()], [K] at [[1]]): read at
       the root input, at the first premise's input, at the T-Let's
       intermediate state [Out([0])] (its [N = {L^R}], [U =
       {L^{R.(Node,1)}}] differ from the root's [N₀], [∅]) and at [In(K)].
    2. [excos_let_descent] (complete application of
       [lem_call_output_stable] and [call_output_root];
       [Examples.ClaimBelow]'s [tCz = let z = f [Lc3^ρ] () in …],
       [ρ = R_o.(MkBox,1)]): [K] at [[0]], the root T-Let's first premise;
       the root [A] is pointed at [ρ] ([Lc3]) while a second location
       [L_o^ρ] is pending there too — the theorem observes [Lc3^ρ], not
       [L_o^ρ]; after [K], [Lc3^ρ ∉ N(Out(K))] ([app_node_io]) and
       [Out(K) ⋠ In(K)].
    3. [excos_sibling_clause] (on [tasym]): clause 1's four boundaries
       exist and none is [⪯ In(K)] ([sibling_no_flow]); [In([1;0])] and
       [In(K)] are incomparable; at clause 1's output [L^R ∉ N] (its
       [Leaf] built it), so the theorem's conclusion is false there and is
       not claimed.
    4. [excos_local_region] (complete application of [call_theta_nodes],
       [call_theta_agree], [lem_call_output_stable]; new tree
       [excos_tlr = letregion R₉ : P in f [L^R] ()]): the root's [Θ] is
       [Θf] ([R₉ ∉ dom]) and the call's is [Θf[R₉ ↦ P]]: they differ at
       [R₉]; every node's [Θ] agrees with the root's at [R] (the call's
       region); [K]'s input [A] holds [R₉ ↦ φ] and observes [L^R] at
       [R.ε] read at the root's [Θ].
    5. [excos_ascent_two_keys] (complete application of [le_ascent], twice):
       new declarations [excos_DD] ([A = MkA], [B = MkB A], [C = MkC B],
       all fields factored) and an admitted program [excos_P] building a
       [C] at its root region [R_z] from the empty store
       ([excos_tprog], [excos_admitted]); the root invariants are the
       initial configuration's ([init_storewf], [initial_wlog],
       [init_mwf], [init_aofsort]). From the [MkA] at [[0]], destination
       [L_z^{R.(MkC,1).(MkB,1)}] (two keys, pending at the root input),
       on any branch through its input: the ascent to [R.ε] returns
       exactly the [MkC] at [[1;0;1;0]], atom [L_z], [E = L_z^{R}]; the
       one-key ascent to [R.(MkC,1)] returns exactly the [MkB] at
       [[1;0;0]], [E = L_z^{R.(MkC,1)}] (pinned by the computed
       constructor addresses, [excos_dest_cases]).
    6. [excos_refute_data_first], [excos_refute_call_first] (contradiction
       tests, [le_refute]): hypothetical [DestAt t p_C l_out], a T-App at
       [p_K] with output [l_out], [FreeAtom]; [In(C) ⪯ In(K)] gives
       [False], and so does [In(K) ⪯ In(C)]. [excos_refute_io]: the two
       rules' pending facts the refutation reads ([data_node_io],
       [app_node_io]) under the same premises. [excos_refute_actual]
       (complete application of [le_refute] at [tasym]): the [Leaf L^R]
       at [[1;0]] and the call at [[2;0]] share [L^R]; the refutation
       yields their incomparability.
    7. [excos_bound_atom] (hypothesis-failure test; [Examples.TraceEffects]'s
       [tst6 = letloc L5^{R5} = start R5 : P in let q = g [L5^{R5}] () in w]):
       an actual T-App whose output atom the root [letloc] binds
       ([¬ FreeAtom]); at the root input [L5^{R5} ∉ N] and [A(R5) = φ], so
       the conclusion fails there.

    Not exercised.
    - A call whose output region is a local region (bound by a
      [letregion] above it): [lem_call_output_stable] needs [l_out]
      pending at the root input, so such a call is out of its scope; only
      the outer-region call under a [letregion] is built (item 4).
    - An intermediate boundary where [A] differs from the root's at
      [ρ_out] while still observing [l_out] (an entry replaced before the
      call): in items 1 and 4 [A] at [R] is the root's throughout, and in
      item 2 there is no boundary strictly between the root input and
      [In(K)]. [call_entry_eq] and [Gen_loc_appear] are exercised only
      through the theorem.
    - A call two or more T-Let first premises deep: item 2's call is at
      depth one.
    - [le_close] is not applied; the ascent's root invariants are
      exercised only at an initial configuration (empty store), not at a
      written store. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope Results.Dynamic
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimBelow
  Results.CallOutputStable Results.LEValueAscent
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.TraceCase Examples.TraceEffects.
From SoCal Require Import Results.InitCfg.

(** ** Shared helpers *)

Lemma excos_flow1 t b1 b2 : Gen t b1 b2 → Flow t b1 b2.
Proof. intros Hg. destruct (Gen_BndIn _ _ _ Hg). split_and!; [done|done|by apply rtc_once]. Qed.

Lemma excos_flow_cons t b1 b2 b3 : Gen t b1 b2 → Flow t b2 b3 → Flow t b1 b3.
Proof. intros Hg (_ & Hb3 & Hr). split_and!; [exact (proj1 (Gen_BndIn _ _ _ Hg))|done|by eapply rtc_l]. Qed.

(** A boundary strictly after [In(K)] on its own node is not before it. *)
Lemma excos_out_not_before t p : HasBnd t p → (∃ r, rname_at t p = Some r ∧ one_step r) →
  ¬ Flow t (MkBnd p SOut) (MkBnd p SIn).
Proof.
  intros Hb (r & Hr & Hone) Hf.
  assert (Hf' : Flow t (MkBnd p SIn) (MkBnd p SOut)) by (apply excos_flow1; by eapply G_step).
  pose proof (Flow_antisym _ _ _ Hf Hf') as Heq. discriminate Heq.
Qed.

(** ** 1, 3. A call in a case clause: [Examples.TraceCase]'s [tasym]

    [case y of Leaf → Leaf L^R | Node(…) → f [L^R] ()] at [Θf], input
    [A = {R ↦ L_const}], [N = {L^R, L^{R.(Node,1)}}]. [K] is the call at
    [[2;0]] (clause 2's body), [l_out = L^R]. *)

Definition excos_ecase : Expr := ECase (VVar vy) [PClause Leaf [] (EData Leaf (lr Lb) []); PClause Node bsN main_f].

Lemma excos_tasym_concl : tconcl tasym = JExp (MkEJ Θf Gk Ωi excos_ecase tT Ωm).
Proof. reflexivity. Qed.

Lemma excos_sd_case : ScopeDisc excos_ecase.
Proof. apply (SinglyBound_ScopeDisc_main _ FDf (MkAtom 120) (MkRegion 120)). by_decide. Qed.

Lemma excos_app_tasym : AppAt tasym [2; 0] (lr Lb).
Proof. eexists _, _, _, _, _, _, _, _, _, tT, _. split; reflexivity. Qed.

Lemma excos_free_tasym : FreeAtom tasym Lb.
Proof.
  exact (rootN_free (DD := DD) (FD := FDf) tasym Θf Gk Ωi excos_ecase tT Ωm valid_tasym tasym_cc excos_tasym_concl
    excos_sd_case (lr Lb) ltac:(unfold Ωi, N0; simpl; set_solver)).
Qed.

Lemma excos_tasym_b2 : HasBnd tasym [2].
Proof. hasbnd. Qed.
Lemma excos_tasym_b20 : HasBnd tasym [2; 0].
Proof. hasbnd. Qed.
Lemma excos_tasym_b1 : HasBnd tasym [1].
Proof. hasbnd. Qed.
Lemma excos_tasym_b10 : HasBnd tasym [1; 0].
Proof. hasbnd. Qed.
Lemma excos_tasym_b : HasBnd tasym [].
Proof. split; [by eexists; split; [reflexivity|exact I]|discriminate]. Qed.

(** [In(D) ◁ In([2]) ◁ In(K)]: T-Case into clause 2, the pattern into its body. *)
Lemma excos_tasym_g1 : Gen tasym (MkBnd [] SIn) (MkBnd [2] SIn).
Proof. apply (G_case_in tasym [] 2); [reflexivity|lia|exact excos_tasym_b|exact excos_tasym_b2]. Qed.

Lemma excos_tasym_g2 : Gen tasym (MkBnd [2] SIn) (MkBnd [2; 0] SIn).
Proof.
  apply (G_body_in tasym [2] NPatternR); [reflexivity|unfold body_rule; tauto|exact excos_tasym_b2|exact excos_tasym_b20].
Qed.

Lemma excos_tasym_f_mid : Flow tasym (MkBnd [2] SIn) (MkBnd [2; 0] SIn).
Proof. apply excos_flow1, excos_tasym_g2. Qed.

Lemma excos_tasym_f_root : Flow tasym (MkBnd [] SIn) (MkBnd [2; 0] SIn).
Proof. apply (excos_flow_cons _ _ _ _ excos_tasym_g1), excos_tasym_f_mid. Qed.

Lemma excos_tasym_f_K : Flow tasym (MkBnd [2; 0] SIn) (MkBnd [2; 0] SIn).
Proof. apply Flow_refl. exact excos_tasym_b20. Qed.

(** Item 1 (complete application of [lem_call_output_stable], every
    hypothesis discharged on the actual valid, clause-complete [tasym]):
    read at the root input, at the intermediate clause input [In([2])],
    and at [In(K)]; each boundary's actual [N] and [A] named. *)
Example excos_case_three :
  AppAt tasym [2; 0] (lr Lb) ∧ FreeAtom tasym Lb ∧
  (* the root input *)
  Flow tasym (MkBnd [] SIn) (MkBnd [2; 0] SIn) ∧
  lr Lb ∈ BN tasym (MkBnd [] SIn) ∧ ObsAt DD Θf (BA tasym (MkBnd [] SIn)) pR (OLoc (lr Lb)) ∧
  BN tasym (MkBnd [] SIn) = N0 ∧ BA tasym (MkBnd [] SIn) = Ac Lb ∧
  (* the intermediate boundary: clause 2's input *)
  Flow tasym (MkBnd [2] SIn) (MkBnd [2; 0] SIn) ∧ MkBnd [2] SIn ≠ MkBnd [] SIn ∧ MkBnd [2] SIn ≠ MkBnd [2; 0] SIn ∧
  lr Lb ∈ BN tasym (MkBnd [2] SIn) ∧ ObsAt DD Θf (BA tasym (MkBnd [2] SIn)) pR (OLoc (lr Lb)) ∧
  BN tasym (MkBnd [2] SIn) = N0 ∧ BA tasym (MkBnd [2] SIn) = Ac Lb ∧
  (* K's own input *)
  lr Lb ∈ BN tasym (MkBnd [2; 0] SIn) ∧ ObsAt DD Θf (BA tasym (MkBnd [2; 0] SIn)) pR (OLoc (lr Lb)) ∧
  (* after K: the location has left N, and [Out(K)] is not before [In(K)] *)
  BN tasym (MkBnd [2; 0] SOut) = ∅ ∧ ¬ Flow tasym (MkBnd [2; 0] SOut) (MkBnd [2; 0] SIn).
Proof.
  pose proof (lem_call_output_stable (DD := DD) (FD := FDf) tasym Θf Gk Ωi excos_ecase tT Ωm [2; 0] (lr Lb) valid_tasym
    tasym_cc excos_tasym_concl excos_app_tasym excos_free_tasym) as H.
  destruct (H _ excos_tasym_f_root) as [H1 H2]. destruct (H _ excos_tasym_f_mid) as [H3 H4].
  destruct (H _ excos_tasym_f_K) as [H5 H6].
  split_and!; try done.
  - exact excos_app_tasym.
  - exact excos_free_tasym.
  - exact excos_tasym_f_root.
  - exact excos_tasym_f_mid.
  - apply excos_out_not_before; [exact excos_tasym_b20|]. exists NAppR. split; [reflexivity|unfold one_step; tauto].
Qed.

(** Item 3 (sibling clause): clause 1 ([Leaf L^R], at [[1]]) has boundaries,
    none of them before [In(K)] ([sibling_no_flow]); the theorem does not
    read them, and its conclusion indeed fails at clause 1's output, where
    [L^R] has left [N] (the [Leaf] built it). *)
Example excos_sibling_clause :
  HasBnd tasym [1] ∧ HasBnd tasym [1; 0] ∧
  (∀ b, b ∈ [MkBnd [1] SIn; MkBnd [1; 0] SIn; MkBnd [1; 0] SOut; MkBnd [1] SOut] →
     BndIn tasym b ∧ ¬ Flow tasym b (MkBnd [2; 0] SIn)) ∧
  ¬ Comparable tasym (MkBnd [1; 0] SIn) (MkBnd [2; 0] SIn) ∧
  BN tasym (MkBnd [1; 0] SOut) = ∅ ∧ lr Lb ∉ BN tasym (MkBnd [1; 0] SOut) ∧
  BN tasym (MkBnd [1] SIn) = N0.
Proof.
  split_and!; [exact excos_tasym_b1|exact excos_tasym_b10| | |reflexivity|set_solver|reflexivity].
  - intros b Hb. repeat (apply elem_of_cons in Hb as [->|Hb]); [..|by apply not_elem_of_nil in Hb].
    all: split; [first [exact excos_tasym_b1|exact excos_tasym_b10]|].
    all: apply (sibling_no_flow tasym [] 1 2); [reflexivity|lia| |by exists [0]].
    all: first [by exists []|by exists [0]].
  - apply (sibling_incomparable tasym [] 1 2); [reflexivity|lia|by exists [0]|by exists [0]].
Qed.

(** ** 1. A call after a T-Let's first premise: the intermediate state

    [let p : P@L^{R.(Node,1)} = MkP L^{R.(Node,1)} in f [L^R] ()] at [Θf],
    root input [A = {R ↦ L_const}], [N = {L^R, L^{R.(Node,1)}}],
    [U = ∅]. [K] is the call at [[1]]; the T-Let's intermediate state
    [Out([0]) ◁ In([1])] has [N = {L^R}], [U = {L^{R.(Node,1)}}]. *)

Definition excos_elm : Expr := ELet vp (MkLTy P lf) (EData MkP lf []) main_f.
Definition excos_Ωlm : AlCtx := MkAlCtx (Ac Lb) ∅ (U1 ∪ {[lr Lb]}).

Definition excos_tmkp : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θf (MkTyCtx ∅ ∅ C0) Ω0 (EData MkP lf []) (MkLTy P lf) Ω1).
Definition excos_tcall1 : rtree TLabel :=
  leaf (RApp ts_f [] body_f) (MkEJ Θf (MkTyCtx Γ1 Σ1 C0) Ω1 main_f tT excos_Ωlm).
Definition excos_tlm : rtree TLabel :=
  RNode (MkTLabel (RLet Ω1) (JExp (MkEJ Θf (MkTyCtx ∅ ∅ C0) Ω0 excos_elm tT excos_Ωlm))) [excos_tmkp; excos_tcall1].

Lemma excos_valid_tmkp : TValid DD FDf excos_tmkp.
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
  - apply notin_fieldlinks_none. unfold C0. by rewrite lookup_singleton_ne.
  - intros jj a H1 H2. simpl in *. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. simpl in *. lia.
  - intros _. exists Lb. split_and!; [done|obs|unfold N0; set_solver].
  - intros jj H1 H2. simpl in *. lia.
  - intros tt a Ha. done.
  - apply desc_const_singleton; [reflexivity|apply PathOf_Tree_N1].
  - intros x. unfold N0, N1. split.
    + intros ->%elem_of_singleton. split_and!; [set_solver|done|set_solver|].
      intros (K' & j' & π' & Hp & _). apply paths_P in Hp. done.
    + intros (Hx & Hne & _ & _). set_solver.
  - intros x. unfold U1. set_solver.
Qed.

Lemma excos_valid_tcall1 : TValid DD FDf excos_tcall1.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply FunctionLookup_f.
  - split_and!; [done|intros i a Ha; done|]. exists (Lf, Rf). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - unfold N1. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - obs.
  - intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
    + apply notin_fieldlinks_none. reflexivity.
    + intros (l1 & le & Hl1 & Hs). unfold C0 in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
    + intros Lx Hin. unfold N1 in Hin. set_unfold in Hin. simpl in Hin. discriminate Hin.
  - reflexivity.
  - intros x. unfold N1. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
    set_unfold in Hx. subst x. exists []. split; [constructor|done].
  - done.
Qed.

Lemma excos_valid_tlm : TValid DD FDf excos_tlm.
Proof.
  apply adequacy_Let. exists excos_tmkp, excos_tcall1.
  split_and!; [done|apply excos_valid_tmkp|apply excos_valid_tcall1|eprem|eprem].
Qed.

Lemma excos_cc_tlm : ClauseComplete excos_tlm.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) excos_tlm)
    by (unfold excos_tlm, excos_tmkp, excos_tcall1, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma excos_sd_lm : ScopeDisc excos_elm.
Proof. apply (SinglyBound_ScopeDisc_main _ FDf (MkAtom 120) (MkRegion 120)). by_decide. Qed.

Lemma excos_app_tlm : AppAt excos_tlm [1] (lr Lb).
Proof. eexists _, _, _, _, _, _, _, _, _, tT, _. split; reflexivity. Qed.

Lemma excos_free_tlm : FreeAtom excos_tlm Lb.
Proof.
  exact (rootN_free (DD := DD) (FD := FDf) excos_tlm Θf _ Ω0 excos_elm tT excos_Ωlm excos_valid_tlm excos_cc_tlm eq_refl
    excos_sd_lm (lr Lb) ltac:(unfold Ω0, N0; simpl; set_solver)).
Qed.

Lemma excos_tlm_b : HasBnd excos_tlm [].
Proof. split; [by eexists; split; [reflexivity|exact I]|discriminate]. Qed.
Lemma excos_tlm_b0 : HasBnd excos_tlm [0].
Proof. hasbnd. Qed.
Lemma excos_tlm_b1 : HasBnd excos_tlm [1].
Proof. hasbnd. Qed.

(** [In(D) ◁ In([0]) ◁ Out([0]) ◁ In(K)]. *)
Lemma excos_tlm_f_mid : Flow excos_tlm (MkBnd [0] SOut) (MkBnd [1] SIn).
Proof. apply excos_flow1. apply (G_let_mid excos_tlm []); [reflexivity|exact excos_tlm_b0|exact excos_tlm_b1]. Qed.

Lemma excos_tlm_f_0 : Flow excos_tlm (MkBnd [0] SIn) (MkBnd [1] SIn).
Proof.
  apply (excos_flow_cons _ _ (MkBnd [0] SOut)); [|exact excos_tlm_f_mid].
  apply (G_step excos_tlm [0] NDataR); [reflexivity|unfold one_step; tauto|exact excos_tlm_b0].
Qed.

Lemma excos_tlm_f_root : Flow excos_tlm (MkBnd [] SIn) (MkBnd [1] SIn).
Proof.
  apply (excos_flow_cons _ _ (MkBnd [0] SIn)); [|exact excos_tlm_f_0].
  apply (G_let_in excos_tlm []); [reflexivity|exact excos_tlm_b|exact excos_tlm_b0].
Qed.

(** Item 1 (complete application of [lem_call_output_stable] on the
    actual valid, clause-complete [excos_tlm]): the root input, the
    T-Let's intermediate state [Out([0])] (whose [N] and [U] differ from
    the root's), and [In(K)]. *)
Example excos_let_mid :
  AppAt excos_tlm [1] (lr Lb) ∧ FreeAtom excos_tlm Lb ∧
  (* the root input *)
  Flow excos_tlm (MkBnd [] SIn) (MkBnd [1] SIn) ∧
  lr Lb ∈ BN excos_tlm (MkBnd [] SIn) ∧ ObsAt DD Θf (BA excos_tlm (MkBnd [] SIn)) pR (OLoc (lr Lb)) ∧
  BN excos_tlm (MkBnd [] SIn) = N0 ∧ BU excos_tlm (MkBnd [] SIn) = ∅ ∧
  (* the intermediate state: the first premise's output *)
  Flow excos_tlm (MkBnd [0] SOut) (MkBnd [1] SIn) ∧
  lr Lb ∈ BN excos_tlm (MkBnd [0] SOut) ∧ ObsAt DD Θf (BA excos_tlm (MkBnd [0] SOut)) pR (OLoc (lr Lb)) ∧
  BN excos_tlm (MkBnd [0] SOut) = N1 ∧ BU excos_tlm (MkBnd [0] SOut) = U1 ∧ lf ∈ N0 ∧ lf ∉ N1 ∧
  (* K's input *)
  lr Lb ∈ BN excos_tlm (MkBnd [1] SIn) ∧ ObsAt DD Θf (BA excos_tlm (MkBnd [1] SIn)) pR (OLoc (lr Lb)) ∧
  (* the first premise's input, also before K *)
  lr Lb ∈ BN excos_tlm (MkBnd [0] SIn) ∧ ObsAt DD Θf (BA excos_tlm (MkBnd [0] SIn)) pR (OLoc (lr Lb)).
Proof.
  pose proof (lem_call_output_stable (DD := DD) (FD := FDf) excos_tlm Θf _ Ω0 excos_elm tT excos_Ωlm [1] (lr Lb)
    excos_valid_tlm excos_cc_tlm eq_refl excos_app_tlm excos_free_tlm) as H.
  destruct (H _ excos_tlm_f_root) as [H1 H2]. destruct (H _ excos_tlm_f_mid) as [H3 H4].
  destruct (H _ (Flow_refl excos_tlm (MkBnd [1] SIn) excos_tlm_b1)) as [H5 H6].
  destruct (H _ excos_tlm_f_0) as [H7 H8].
  split_and!.
  - exact excos_app_tlm.
  - exact excos_free_tlm.
  - exact excos_tlm_f_root.
  - exact H1.
  - exact H2.
  - reflexivity.
  - reflexivity.
  - exact excos_tlm_f_mid.
  - exact H3.
  - exact H4.
  - reflexivity.
  - reflexivity.
  - unfold N0. set_solver.
  - unfold N1. set_solver.
  - exact H5.
  - exact H6.
  - exact H7.
  - exact H8.
Qed.

(** ** 2. A call beneath a T-Let descent: [Examples.ClaimBelow]'s [tCz]

    [let z = f [Lc3^ρ] () in …], [ρ = R_o.(MkBox,1)]: [K] at [[0]], the
    first premise of the root T-Let. The root [A] is pointed at [ρ]
    ([A(R_o.(MkBox,1)) = Lc3]), and the root [N] holds a second pending
    location at [ρ], [L_o^ρ]: the theorem names the call's. *)

Lemma excos_app_tCz : AppAt tCz [0] lc3.
Proof. eexists _, _, _, _, _, _, _, _, _, (MkLTy Tree lc3), _. split; reflexivity. Qed.

Lemma excos_free_tCz : FreeAtom tCz Lc3.
Proof.
  exact (rootN_free (DD := DD) (FD := FDf) tCz Θh _ ΩB0 eCz tBx ΩBe valid_tCz cc_tCz eq_refl sd_eCz lc3
    ltac:(unfold ΩB0, NB0; simpl; set_solver)).
Qed.

Lemma excos_tCz_b0 : HasBnd tCz [0].
Proof. hasbnd. Qed.

Lemma excos_tCz_f : Flow tCz (MkBnd [] SIn) (MkBnd [0] SIn).
Proof.
  apply excos_flow1. apply (G_let_in tCz []); [reflexivity| |exact excos_tCz_b0].
  split; [by eexists; split; [reflexivity|exact I]|discriminate].
Qed.

(** Item 2 (complete application of [lem_call_output_stable] and
    [call_output_root] on the actual valid, clause-complete [tCz]). *)
Example excos_let_descent :
  rname_at tCz [] = Some NLetR ∧ AppAt tCz [0] lc3 ∧ FreeAtom tCz Lc3 ∧
  (* the root input: the call's output is pending and observed at ρ *)
  lc3 ∈ NB0 ∧ ObsAt DD Θh AB0 ρB (OLoc lc3) ∧
  lc3 ∈ BN tCz (MkBnd [] SIn) ∧ ObsAt DD Θh (BA tCz (MkBnd [] SIn)) ρB (OLoc lc3) ∧
  (* another pending location at ρ is not the one observed *)
  lout ∈ NB0 ∧ lout ≠ lc3 ∧ ¬ ObsAt DD Θh AB0 ρB (OLoc lout) ∧
  (* K's input *)
  lc3 ∈ BN tCz (MkBnd [0] SIn) ∧ ObsAt DD Θh (BA tCz (MkBnd [0] SIn)) ρB (OLoc lc3) ∧
  (* after K: the T-Let's intermediate state no longer holds it pending *)
  lc3 ∉ BN tCz (MkBnd [0] SOut) ∧ ¬ Flow tCz (MkBnd [0] SOut) (MkBnd [0] SIn) ∧
  (* the Θ step: K's Θ is the root's at R_o *)
  Θh !! Ro = Some Box.
Proof.
  pose proof (lem_call_output_stable (DD := DD) (FD := FDf) tCz Θh _ ΩB0 eCz tBx ΩBe [0] lc3 valid_tCz cc_tCz eq_refl
    excos_app_tCz excos_free_tCz) as H.
  destruct (call_output_root (DD := DD) (FD := FDf) tCz Θh _ ΩB0 eCz tBx ΩBe [0] lc3 valid_tCz cc_tCz eq_refl
    excos_app_tCz excos_free_tCz) as [HN HO]. simpl in HN, HO.
  destruct (H _ excos_tCz_f) as [H1 H2].
  destruct (H _ (Flow_refl tCz (MkBnd [0] SIn) excos_tCz_b0)) as [H3 H4].
  assert (Hne : lout ≠ lc3) by (intros [=]).
  split_and!.
  - reflexivity.
  - exact excos_app_tCz.
  - exact excos_free_tCz.
  - exact HN.
  - exact HO.
  - exact H1.
  - exact H2.
  - unfold NB0. set_solver.
  - exact Hne.
  - intros HL. unfold ObsAt in HL, HO. pose proof (Observe_functional _ _ _ _ _ HL HO) as Heq. injection Heq. done.
  - exact H3.
  - exact H4.
  - exact (proj2 (app_node_io (DD := DD) (FD := FDf) tCz [0] ts_f [] body_f Θh _ ΩB0 vf [lc3] [] (MkLTy Tree lc3) ΩBz
      valid_tCz eq_refl)).
  - apply excos_out_not_before; [exact excos_tCz_b0|]. exists NAppR. split; [reflexivity|unfold one_step; tauto].
  - reflexivity.
Qed.

(** ** 4. A call under a local region

    [letregion R₉ : P in f [L^R] ()] at [Θf], root input
    [A = {R ↦ L_const}], [N = {L^R, L^{R.(Node,1)}}]: the call [K] at
    [[0]] is read at [Θf[R₉ ↦ P]] and [A[R₉ ↦ unstarted]]. *)

Notation R9 := (MkRegion 9).

Definition excos_Θ9 : Theta := <[R9 := P]> Θf.
Definition excos_A9 : AEnv := <[R9 := Unstarted]> (Ac Lb).
Definition excos_U9 : LocSet := ∅ ∪ {[lr Lb]}.
Definition excos_G9 : TyCtx := MkTyCtx ∅ ∅ C0.
Definition excos_elr : Expr := ELetRegion R9 P main_f.

Definition excos_tcall9 : rtree TLabel :=
  leaf (RApp ts_f [] body_f) (MkEJ excos_Θ9 excos_G9 (MkAlCtx excos_A9 N0 ∅) main_f tT (MkAlCtx excos_A9 ∅ excos_U9)).
Definition excos_tlr : rtree TLabel :=
  RNode (MkTLabel (RLetRegion excos_A9 excos_U9)
    (JExp (MkEJ Θf excos_G9 (MkAlCtx (Ac Lb) N0 ∅) excos_elr tT Ωm))) [excos_tcall9].

Lemma excos_valid_tcall9 : TValid DD FDf excos_tcall9.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply FunctionLookup_f.
  - split_and!; [done|intros i a Ha; done|]. exists (Lf, Rf). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - unfold N0. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - obs.
  - intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
    + apply notin_fieldlinks_none. reflexivity.
    + intros (l1 & le & Hl1 & Hs). unfold C0 in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
    + intros Lx Hin. unfold N0 in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
  - reflexivity.
  - intros x. unfold N0. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
    set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
  - done.
Qed.

Lemma excos_fresh_R9 : FreshCtx (NRegion R9) excos_G9 (MkAlCtx (Ac Lb) N0 ∅).
Proof.
  unfold FreshCtx, excos_G9. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
  - apply Fresh_tenv_iff. intros x t Hx. done.
  - apply Fresh_locset_iff. intros x Hx. set_solver.
  - apply Fresh_cenv_iff. intros l le Hx. unfold C0 in Hx. apply lookup_singleton_Some in Hx as [<- <-]. split; by_decide.
  - intros Ho. apply AEnvOcc_region in Ho as [s Hs]. apply lookup_singleton_Some in Hs as [Hs _]. done.
  - apply Fresh_locset_iff. intros x Hx. unfold N0 in Hx. set_unfold in Hx. destruct Hx as [->| ->]; by_decide.
  - unfold Fresh. simpl. set_solver.
Qed.

Lemma excos_valid_tlr : TValid DD FDf excos_tlr.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + done.
    + exact excos_fresh_R9.
    + done.
    + set_solver.
    + intros x Hx Hr. unfold excos_U9 in Hx. set_unfold in Hx. destruct Hx as [[]| ->]. done.
    + unfold a_remove, excos_A9. rewrite delete_insert; [done|]. rewrite lookup_singleton_ne; done.
    + apply set_eq. intros x. rewrite elem_of_filter. unfold excos_U9. split; [|set_solver]. intros Hx. split; [|done].
      set_unfold in Hx. destruct Hx as [[]| ->]. simpl. done.
  - exists excos_tcall9. split_and!; [done|apply excos_valid_tcall9|].
    simpl. split_and!; try done.
Qed.

Lemma excos_cc_tlr : ClauseComplete excos_tlr.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) excos_tlr)
    by (unfold excos_tlr, excos_tcall9, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma excos_sd_lr : ScopeDisc excos_elr.
Proof. apply (SinglyBound_ScopeDisc_main _ FDf (MkAtom 120) (MkRegion 120)). by_decide. Qed.

Lemma excos_app_tlr : AppAt excos_tlr [0] (lr Lb).
Proof. eexists _, _, _, _, _, _, _, _, _, tT, _. split; reflexivity. Qed.

Lemma excos_free_tlr : FreeAtom excos_tlr Lb.
Proof.
  exact (rootN_free (DD := DD) (FD := FDf) excos_tlr Θf excos_G9 _ excos_elr tT Ωm excos_valid_tlr excos_cc_tlr eq_refl
    excos_sd_lr (lr Lb) ltac:(unfold N0; simpl; set_solver)).
Qed.

Lemma excos_tlr_b0 : HasBnd excos_tlr [0].
Proof. hasbnd. Qed.

Lemma excos_tlr_f : Flow excos_tlr (MkBnd [] SIn) (MkBnd [0] SIn).
Proof.
  apply excos_flow1. apply (G_body_in excos_tlr [] NLetRegionR); [reflexivity|unfold body_rule; tauto| |exact excos_tlr_b0].
  split; [by eexists; split; [reflexivity|exact I]|discriminate].
Qed.

(** Item 4 (complete application of [call_theta_nodes],
    [call_theta_agree] and [lem_call_output_stable] on the actual valid,
    clause-complete [excos_tlr]): the node-local [Θ]s differ (at [R₉]),
    and agree with the root's at the call's region [R]; the call's input
    boundary, under the [letregion], is read at the root's [Θ]. *)
Example excos_local_region :
  TValid DD FDf excos_tlr ∧ ClauseComplete excos_tlr ∧
  (* the node-local Θs differ *)
  judg_theta (tconcl excos_tlr) = Θf ∧ label_at excos_tlr [0] = Some (rlabel excos_tcall9) ∧
  judg_theta (lconcl (rlabel excos_tcall9)) = excos_Θ9 ∧ Θf !! R9 = None ∧ excos_Θ9 !! R9 = Some P ∧
  (* call_theta_nodes at the call's region *)
  is_Some (Θf !! Rb) ∧
  (∀ p lab, label_at excos_tlr p = Some lab → judg_theta (lconcl lab) !! Rb = Θf !! Rb) ∧
  excos_Θ9 !! Rb = Θf !! Rb ∧
  (* call_theta_agree *)
  (∃ τR, Θf !! Rb = Some τR ∧ excos_Θ9 !! Rb = Some τR) ∧
  (* the theorem at the root input and at K's input, whose A has the local region *)
  ObsAt DD Θf (BA excos_tlr (MkBnd [] SIn)) pR (OLoc (lr Lb)) ∧
  lr Lb ∈ BN excos_tlr (MkBnd [0] SIn) ∧ ObsAt DD Θf (BA excos_tlr (MkBnd [0] SIn)) pR (OLoc (lr Lb)) ∧
  BA excos_tlr (MkBnd [0] SIn) = excos_A9 ∧ excos_A9 !! R9 = Some Unstarted ∧ Ac Lb !! R9 = None.
Proof.
  destruct (call_theta_nodes (DD := DD) (FD := FDf) excos_tlr Θf excos_G9 _ excos_elr tT Ωm [0] (lr Lb) excos_valid_tlr
    excos_cc_tlr eq_refl excos_app_tlr excos_free_tlr) as [Hs Hall].
  pose proof (call_theta_agree (DD := DD) (FD := FDf) excos_tlr Θf excos_G9 _ excos_elr tT Ωm [0] ts_f [] body_f
    excos_Θ9 excos_G9 _ vf [lr Lb] [] tT _ excos_valid_tlr excos_cc_tlr eq_refl eq_refl excos_free_tlr) as Hag.
  pose proof (lem_call_output_stable (DD := DD) (FD := FDf) excos_tlr Θf excos_G9 _ excos_elr tT Ωm [0] (lr Lb)
    excos_valid_tlr excos_cc_tlr eq_refl excos_app_tlr excos_free_tlr) as H.
  destruct (H _ excos_tlr_f) as [_ H2]. destruct (H _ (Flow_refl excos_tlr (MkBnd [0] SIn) excos_tlr_b0)) as [H3 H4].
  split_and!.
  - exact excos_valid_tlr.
  - exact excos_cc_tlr.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hs.
  - exact Hall.
  - exact (Hall [0] _ eq_refl).
  - exact Hag.
  - exact H2.
  - exact H3.
  - exact H4.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** 6. The refutation, both orders: contradiction tests

    Hypothetical premises: a T-DataConstructor whose destination is a
    T-App's output location, on an atom no [letloc] binds. Each flow
    order between the two input boundaries derives [False]
    ([le_refute]). These are contradiction tests from premises, not
    configurations shown to exist. *)

Section refute.
  Context (FD : list FunDecl) (t : rtree TLabel) (pK pC : NodeAddr) (ts : Scheme) (xs : list Var) (ef : Expr)
    (ΘK : Theta) (GK : TyCtx) (ΩK : AlCtx) (f : Var) (locs : list Loc) (args : list Val) (τo : LTy) (ΩK' : AlCtx).
  Context (Hv : TValid DD FD t)
    (Hl : label_at t pK = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK'))))
    (Hd : DestAt (DD := DD) t pC (lty_loc τo)) (Hfree : FreeAtom t (loc_atom (lty_loc τo))).

  (** The constructor first: [In(C) ⪯ In(K)]. *)
  Example excos_refute_data_first : Flow t (MkBnd pC SIn) (MkBnd pK SIn) → False.
  Proof. intros Hf. exact (le_refute (FD := FD) t pK pC ts xs ef ΘK GK ΩK f locs args τo ΩK' Hv Hl Hd Hfree (or_introl Hf)). Qed.

  (** The call first: [In(K) ⪯ In(C)]. *)
  Example excos_refute_call_first : Flow t (MkBnd pK SIn) (MkBnd pC SIn) → False.
  Proof. intros Hf. exact (le_refute (FD := FD) t pK pC ts xs ef ΘK GK ΩK f locs args τo ΩK' Hv Hl Hd Hfree (or_intror Hf)). Qed.

  (** The two rules' own pending facts, which the refutation reads. *)
  Example excos_refute_io :
    lty_loc τo ∈ BN t (MkBnd pC SIn) ∧ lty_loc τo ∉ BN t (MkBnd pC SOut) ∧
    lty_loc τo ∈ BN t (MkBnd pK SIn) ∧ lty_loc τo ∉ BN t (MkBnd pK SOut).
  Proof.
    destruct (data_node_io (DD := DD) t pC _ Hd). destruct (app_node_io (FD := FD) t pK ts xs ef ΘK GK ΩK f locs args τo ΩK' Hv Hl).
    split_and!; done.
  Qed.
End refute.

(** At an actual tree: in [tasym] the [Leaf L^R] at [[1;0]] and the call
    [f [L^R] ()] at [[2;0]] have the same location [L^R] as destination
    and as output. [le_refute] (complete application at the actual
    valid [tasym]) then says they are incomparable: clause bodies of one
    case. This agrees with [sibling_incomparable]. *)
Lemma excos_dest_tasym : DestAt (DD := DD) tasym [1; 0] (lr Lb).
Proof.
  exists [], [], [], Θf, Γc, Σc, C0, (Ac Lb), N0, ∅, Leaf, [], tT, (Ac Lb), ∅, (∅ ∪ {[lr Lb]}).
  split; [reflexivity|]. pose proof (valid_bleaf Γc Σc) as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr.
Qed.

Example excos_refute_actual :
  DestAt (DD := DD) tasym [1; 0] (lr Lb) ∧ AppAt tasym [2; 0] (lr Lb) ∧ FreeAtom tasym Lb ∧
  ¬ Comparable tasym (MkBnd [1; 0] SIn) (MkBnd [2; 0] SIn).
Proof.
  split_and!; [exact excos_dest_tasym|exact excos_app_tasym|exact excos_free_tasym|].
  exact (le_refute (FD := FDf) tasym [2; 0] [1; 0] ts_f [] body_f Θf _ Ωi vf [lr Lb] [] tT Ωm valid_tasym eq_refl
    excos_dest_tasym excos_free_tasym).
Qed.

(** ** 5. The ascent through two keys

    New declarations [excos_DD]: [A = MkA], [B = MkB A], [C = MkC B]
    (each field factored), so [paths(C) = {ε, (MkC,1), (MkC,1).(MkB,1)}].
    The program [P_z] (no functions) builds a [C] at its root region
    [R_z : C] with root atom [L_z], from the empty store:
    [let a = MkA L_z^{R.κ_C.κ_B} in
     letloc L_1^{R.κ_C} = advanceField(L_z^{R.κ_C}, MkB, 1, A@L_z^{R.κ_C.κ_B}) in
     let b = MkB L_z^{R.κ_C} [a] in
     letloc L_2^{R} = advanceField(L_z^{R}, MkC, 1, B@L_z^{R.κ_C}) in
     MkC L_z^{R} [b]].
    The program is admitted, so the root input is the initial
    configuration's and its store invariants are [init_storewf]'s,
    [initial_wlog]'s, [init_mwf]'s and [init_aofsort]'s. *)

Local Notation τA := (MkTy 60).
Local Notation τB := (MkTy 61).
Local Notation τC := (MkTy 62).
Local Notation KA := (MkCon 60).
Local Notation KB := (MkCon 61).
Local Notation KC := (MkCon 62).
Local Notation Rz := (MkRegion 60).
Local Notation Lz := (MkAtom 60).
Local Notation Lq1 := (MkAtom 61).
Local Notation Lq2 := (MkAtom 62).
Local Notation vxa := (MkVar 60).
Local Notation vxb := (MkVar 61).
Local Notation κC := (MkKey KC 1).
Local Notation κBk := (MkKey KB 1).
Local Notation pz0 := (MkPos Rz []).
Local Notation pz1 := (MkPos Rz [κC]).
Local Notation pz2 := (MkPos Rz [κC; κBk]).
Local Notation z0 := (MkLoc Lz pz0).
Local Notation z1 := (MkLoc Lz pz1).
Local Notation z2 := (MkLoc Lz pz2).
Local Notation q1 := (MkLoc Lq1 pz1).
Local Notation q2 := (MkLoc Lq2 pz0).

Definition excos_DD : Decls := [
  MkDataDecl τA [(KA, [])];
  MkDataDecl τB [(KB, [τA])];
  MkDataDecl τC [(KC, [τB])]
].

Definition excos_rank (τ : Ty) : nat := match ty_id τ with 62 => 2 | 61 => 1 | _ => 0 end.

Lemma excos_DD_Packs τ τ' : Packs excos_DD τ τ' → excos_rank τ' < excos_rank τ.
Proof.
  intros (K & τs & (d & Hd & Hn & Hc) & Hin & Hne). cbv delta [excos_DD] in Hd.
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=; list_mem Hin; simplify_eq/=;
    unfold excos_rank; cbn; lia || by destruct Hne.
Qed.

Theorem excos_DD_wf : WfDecl excos_DD.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [excos_DD] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [excos_DD] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 1.
    + ordered 1.
  - apply (Packs_acyclic_of_rank excos_rank), excos_DD_Packs.
  - intros d Hd. cbv delta [excos_DD] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma excos_paths_A π : PathOf excos_DD τA π ↔ π = [].
Proof. rewrite <-(paths_of_spec _ _ excos_DD_wf). change (paths_of excos_DD τA) with [@nil Key]. set_solver. Qed.

Lemma excos_paths_B π : PathOf excos_DD τB π ↔ π = [] ∨ π = [κBk].
Proof. rewrite <-(paths_of_spec _ _ excos_DD_wf). change (paths_of excos_DD τB) with [[]; [κBk]]. set_solver. Qed.

Lemma excos_paths_C π : PathOf excos_DD τC π ↔ π = [] ∨ π = [κC] ∨ π = [κC; κBk].
Proof. rewrite <-(paths_of_spec _ _ excos_DD_wf). change (paths_of excos_DD τC) with [[]; [κC]; [κC; κBk]]. set_solver. Qed.

Definition excos_Θz : Theta := {[Rz := τC]}.

Lemma excos_tof_B : TypeOfField excos_DD KB 1 τA.
Proof. apply (TypeOfField_of_InCtors τB _ [τA]); [apply wf_names_unique, excos_DD_wf| |lia|done]. by_decide. Qed.

Lemma excos_tof_C : TypeOfField excos_DD KC 1 τB.
Proof. apply (TypeOfField_of_InCtors τC _ [τB]); [apply wf_names_unique, excos_DD_wf| |lia|done]. by_decide. Qed.

Lemma excos_desc_C1 π : Desc excos_DD τC [κC] π ↔ π = [κC] ∨ π = [κC; κBk].
Proof.
  split.
  - intros (τ & πc & Ht & Hp & ->). assert (τ = τB) as ->.
    { apply (TypeAt_functional _ _ _ _ Ht). apply type_at_exact_spec. reflexivity. }
    apply excos_paths_B in Hp as [->| ->]; [left|right]; reflexivity.
  - intros [->| ->]; exists τB; [exists []|exists [κBk]];
      (split_and!; [apply type_at_exact_spec; reflexivity| |reflexivity]); apply excos_paths_B; tauto.
Qed.

Lemma excos_PathsReg π : PathsReg excos_DD excos_Θz Rz π ↔ π = [] ∨ π = [κC] ∨ π = [κC; κBk].
Proof.
  unfold PathsReg. split.
  - intros (τR & [= <-] & Hp). by apply excos_paths_C.
  - intros Hπ. exists τC. split; [done|by apply excos_paths_C].
Qed.

(** The [a_desc] at [R_z.κ_C] over the family pointed there. *)
Lemma excos_desc_point :
  opt_rel AEnvEq
    (a_desc excos_DD excos_Θz {[Rz := Started (fam_point (fam_const excos_DD τC Lz) [κC] Lq1)]} Rz [κC] Lz)
    (Some {[Rz := Started (fam_const excos_DD τC Lz)]}).
Proof.
  assert (Hp : PathOf excos_DD τC [κC]) by (apply excos_paths_C; tauto).
  set (f1 := fam_point (fam_const excos_DD τC Lz) [κC] Lq1).
  assert (a_desc excos_DD excos_Θz {[Rz := Started f1]} Rz [κC] Lz =
    Some (<[Rz := Started (fam_desc excos_DD τC [κC] Lz f1)]> {[Rz := Started f1]}))
    as -> by (apply a_desc_Some; exists τC, f1; split_and!; [done|done|apply lookup_singleton|done]).
  simpl. rewrite insert_singleton. intros R'.
  destruct (decide (R' = Rz)) as [->|Hne]; [rewrite !lookup_singleton|by rewrite !lookup_singleton_ne].
  simpl. intros π. unfold fam_desc. case_decide as Hd.
  - symmetry. apply fam_const_Some. split; [done|exact (Desc_PathOf _ _ _ Hd)].
  - unfold f1. rewrite fam_point_ne; [done|]. intros ->. apply Hd, excos_desc_C1. by left.
Qed.

(** *** The derivation *)

Definition excos_f0 : Family := fam_const excos_DD τC Lz.
Definition excos_A0 : AEnv := {[Rz := Started excos_f0]}.
Definition excos_A2 : AEnv := {[Rz := Started (fam_point excos_f0 [κC] Lq1)]}.
Definition excos_A4 : AEnv := {[Rz := Started (fam_point excos_f0 [] Lq2)]}.
Definition excos_C0 : CEnv := {[loc_root Lz Rz := LStart Rz τC]}.
Definition excos_C2 : CEnv := <[q1 := LAdvField z1 KB 1 (MkLTy τA z2)]> excos_C0.
Definition excos_C4 : CEnv := <[q2 := LAdvField z0 KC 1 (MkLTy τB z1)]> excos_C2.
Definition excos_Γ1 : TEnv := <[vxa := MkLTy τA z2]> ∅.
Definition excos_Σ1 : LocSet := ∅ ∪ {[z2]}.
Definition excos_Γ3 : TEnv := <[vxb := MkLTy τB z1]> excos_Γ1.
Definition excos_Σ3 : LocSet := excos_Σ1 ∪ {[z1]}.
Definition excos_N0 : LocSet := {[z0; z1; z2]}.
Definition excos_N1 : LocSet := {[z0; z1]}.
Definition excos_N2 : LocSet := excos_N1 ∪ {[q1]}.
Definition excos_N3 : LocSet := {[z0]}.
Definition excos_N4 : LocSet := excos_N3 ∪ {[q2]}.
Definition excos_U1 : LocSet := {[z2]}.
Definition excos_U3 : LocSet := {[z1]}.
Definition excos_Uf : LocSet := {[z0]}.
Definition excos_Ω0 : AlCtx := MkAlCtx excos_A0 excos_N0 ∅.
Definition excos_Ω1 : AlCtx := MkAlCtx excos_A0 excos_N1 excos_U1.
Definition excos_Ω2 : AlCtx := MkAlCtx excos_A2 excos_N2 excos_U1.
Definition excos_Ω3 : AlCtx := MkAlCtx excos_A0 excos_N3 excos_U3.
Definition excos_Ω4 : AlCtx := MkAlCtx excos_A4 excos_N4 excos_U3.
Definition excos_Ωf : AlCtx := MkAlCtx excos_A0 ∅ excos_Uf.
Definition excos_tz : LTy := MkLTy τC z0.

Definition excos_e4 : Expr := EData KC z0 [VVar vxb].
Definition excos_e3 : Expr := ELetLoc q2 (LAdvField z0 KC 1 (MkLTy τB z1)) excos_e4.
Definition excos_eB : Expr := EData KB z1 [VVar vxa].
Definition excos_e2 : Expr := ELet vxb (MkLTy τB z1) excos_eB excos_e3.
Definition excos_e1 : Expr := ELetLoc q1 (LAdvField z1 KB 1 (MkLTy τA z2)) excos_e2.
Definition excos_e0 : Expr := ELet vxa (MkLTy τA z2) (EData KA z2 []) excos_e1.

Definition excos_G0 : TyCtx := MkTyCtx ∅ ∅ excos_C0.
Definition excos_G1 : TyCtx := MkTyCtx excos_Γ1 excos_Σ1 excos_C0.
Definition excos_G2 : TyCtx := MkTyCtx excos_Γ1 excos_Σ1 excos_C2.
Definition excos_G3 : TyCtx := MkTyCtx excos_Γ3 excos_Σ3 excos_C2.
Definition excos_G4 : TyCtx := MkTyCtx excos_Γ3 excos_Σ3 excos_C4.

Definition excos_jv (G : TyCtx) (Ω : AlCtx) (x : Var) (t : LTy) : rtree TLabel :=
  leaf RVar (MkEJ excos_Θz G Ω (EVal (VVar x)) t Ω).

Definition excos_d4 : rtree TLabel :=
  RNode (MkTLabel (RData [τB] [Lq2] []) (JExp (MkEJ excos_Θz excos_G4 excos_Ω4 excos_e4 excos_tz excos_Ωf)))
    [excos_jv excos_G4 excos_Ω4 vxb (MkLTy τB z1)].
Definition excos_d3 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ excos_Θz excos_G3 excos_Ω3 excos_e3 excos_tz excos_Ωf))) [excos_d4].
Definition excos_d2b : rtree TLabel :=
  RNode (MkTLabel (RData [τA] [Lq1] []) (JExp (MkEJ excos_Θz excos_G2 excos_Ω2 excos_eB (MkLTy τB z1) excos_Ω3)))
    [excos_jv excos_G2 excos_Ω2 vxa (MkLTy τA z2)].
Definition excos_d2 : rtree TLabel :=
  RNode (MkTLabel (RLet excos_Ω3) (JExp (MkEJ excos_Θz excos_G2 excos_Ω2 excos_e2 excos_tz excos_Ωf)))
    [excos_d2b; excos_d3].
Definition excos_d1 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ excos_Θz excos_G1 excos_Ω1 excos_e1 excos_tz excos_Ωf))) [excos_d2].
Definition excos_d0a : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ excos_Θz excos_G0 excos_Ω0 (EData KA z2 []) (MkLTy τA z2) excos_Ω1).
Definition excos_d0 : rtree TLabel :=
  RNode (MkTLabel (RLet excos_Ω1) (JExp (MkEJ excos_Θz excos_G0 excos_Ω0 excos_e0 excos_tz excos_Ωf)))
    [excos_d0a; excos_d1].

Definition excos_P : Top := MkTop excos_DD [] excos_e0.
Definition excos_b : Boot := MkBoot Rz Lz τC.
Definition excos_tprog : rtree TLabel :=
  RNode (MkTLabel (RProgram Rz Lz) (JProg (MkPrJ excos_Θz excos_P excos_tz excos_Ωf))) [excos_d0].

(** *** Validity *)

Ltac excos_unf := unfold excos_G4, excos_G3, excos_G2, excos_G1, excos_G0, excos_Γ3, excos_Γ1, excos_Σ3, excos_Σ1,
  excos_C4, excos_C2, excos_C0, excos_N4, excos_N2, excos_N0, excos_N1, excos_N3, excos_U1, excos_U3, excos_Uf in *.
Ltac excos_fresh_set := apply Fresh_locset_iff; intros ?x ?Hx; excos_unf; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac excos_fresh_tenv := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold excos_Γ3, excos_Γ1 in Hx;
  repeat match type of Hx with
  | <[_ := _]> _ !! _ = Some _ => apply lookup_insert_Some in Hx as [[<- <-]|[_ Hx]]; [split; [intros [=]|by_decide]|]
  | ∅ !! _ = Some _ => by rewrite lookup_empty in Hx
  end.
Ltac excos_fresh_cenv := apply Fresh_cenv_iff; intros ?l ?le ?Hx; excos_unf; map_cases Hx; (split; by_decide).

Lemma excos_valid_jv G Ω x t :
  tc_G G !! x = Some t → lty_loc t ∈ tc_S G → TyAt excos_DD excos_Θz (loc_pos (lty_loc t)) (lty_ty t) →
  TValid excos_DD [] (excos_jv G Ω x t).
Proof.
  intros H1 H2 H3. destruct G as [Γ Σ C]. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity.
Qed.

(** [MkC L_z^{R} [b]] *)
Lemma excos_valid_d4 : TValid excos_DD [] excos_d4.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [τB] τC) with 1. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists Lq2, Lz, τB. split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + excos_unf. set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. excos_unf. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x Hx. excos_unf. set_unfold in Hx. by repeat destruct Hx as [Hx|Hx]; subst x.
    + intros H. lia.
    + intros _. exists Lq2. split_and!; [done|obs|excos_unf; set_solver].
    + intros jj H1 H2. assert (jj = 1) as -> by lia. excos_unf. set_solver.
    + intros tt a Ha. done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|by apply const_support in Hf].
    + intros x. excos_unf. split; [set_solver|]. intros (Hx & Hne & Hn & _). set_unfold in Hx.
      destruct Hx as [->| ->]; [done|]. exfalso. by apply (Hn Lq2); [left|].
    + intros x. excos_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & _)| ->]; [|set_solver]. exfalso. set_unfold in Hx. subst x.
        exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl).
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [τB] (lty_ty excos_tz) = 1) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; simplify_eq.
    split_and!; [apply excos_valid_jv; [reflexivity|excos_unf; set_solver|tyat]| |intros ?; lia].
    intros _. exists τB. split; [done|]. eprem.
Qed.

Lemma excos_fresh_d3 : FreshCtx (NAtom Lq2) excos_G3 excos_Ω3.
Proof.
  unfold FreshCtx, excos_Ω3. cbn [tc_G tc_S tc_C ac_A ac_N ac_U excos_G3].
  split_and!; [excos_fresh_tenv|excos_fresh_set|excos_fresh_cenv|by apply AFresh_atom_const|excos_fresh_set|excos_fresh_set].
Qed.

(** [letloc L_2^{R} = advanceField(L_z^{R}, MkC, 1, B@L_z^{R.κ_C})] *)
Lemma excos_valid_d3 : TValid excos_DD [] excos_d3.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + excos_unf. set_solver.
    + excos_unf. set_solver.
    + excos_unf. set_solver.
    + apply excos_tof_C.
    + by apply FieldChain_one.
    + apply excos_fresh_d3.
    + set_solver.
    + done.
  - exists excos_d4. split_and!; [done|apply excos_valid_d4|]. simpl. split_and!; done.
Qed.

(** [MkB L_z^{R.κ_C} [a]] *)
Lemma excos_valid_d2b : TValid excos_DD [] excos_d2b.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [τA] τB) with 1. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists Lq1, Lz, τA. split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + excos_unf. set_solver.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. excos_unf. set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. apply excos_paths_B in Hp as [->| ->]; [done|]. excos_unf.
      set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; simplify_eq Hin.
    + intros H. lia.
    + intros _. exists Lq1. split_and!; [done|obs|excos_unf; set_solver].
    + intros jj H1 H2. assert (jj = 1) as -> by lia. excos_unf. set_solver.
    + intros tt a Ha. done.
    + exact excos_desc_point.
    + intros x. excos_unf. split.
      * intros ->%elem_of_singleton. split_and!; [set_solver|done|intros a ->%elem_of_list_singleton; done|].
        intros (K' & j' & π' & Hp & HK & _). apply excos_paths_B in Hp as [Hp|Hp]; simplify_eq Hp. done.
      * intros (Hx & Hne & Hn & _). set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [set_solver|done|].
        exfalso. by apply (Hn Lq1); [left|].
    + intros x. excos_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & _)| ->]; [|set_solver]. exfalso. set_unfold in Hx. subst x.
        exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl).
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [τA] (lty_ty (MkLTy τB z1)) = 1) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; simplify_eq.
    split_and!; [apply excos_valid_jv; [reflexivity|excos_unf; set_solver|tyat]| |intros ?; lia].
    intros _. exists τA. split; [done|]. eprem.
Qed.

Lemma excos_valid_d2 : TValid excos_DD [] excos_d2.
Proof.
  apply adequacy_Let. exists excos_d2b, excos_d3.
  split_and!; [done|apply excos_valid_d2b|apply excos_valid_d3|eprem|eprem].
Qed.

Lemma excos_fresh_d1 : FreshCtx (NAtom Lq1) excos_G1 excos_Ω1.
Proof.
  unfold FreshCtx, excos_Ω1. cbn [tc_G tc_S tc_C ac_A ac_N ac_U excos_G1].
  split_and!; [excos_fresh_tenv|excos_fresh_set|excos_fresh_cenv|by apply AFresh_atom_const|excos_fresh_set|excos_fresh_set].
Qed.

(** [letloc L_1^{R.κ_C} = advanceField(L_z^{R.κ_C}, MkB, 1, A@L_z^{R.κ_C.κ_B})] *)
Lemma excos_valid_d1 : TValid excos_DD [] excos_d1.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + excos_unf. set_solver.
    + excos_unf. set_solver.
    + excos_unf. set_solver.
    + apply excos_tof_B.
    + by apply FieldChain_one.
    + apply excos_fresh_d1.
    + set_solver.
    + done.
  - exists excos_d2. split_and!; [done|apply excos_valid_d2|]. simpl. split_and!; done.
Qed.

(** [MkA L_z^{R.κ_C.κ_B}] *)
Lemma excos_valid_d0a : TValid excos_DD [] excos_d0a.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] τA) with 0. simpl. split_and!.
  - done.
  - by_decide.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - excos_unf. set_solver.
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply excos_paths_A in Hp. done.
  - intros H. lia.
  - intros _. exists Lz. split_and!; [done|obs|excos_unf; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_const_singleton; [reflexivity|apply excos_paths_C; tauto].
  - intros x. excos_unf. split.
    + intros Hx. split_and!; [set_solver|set_solver|intros a Ha; by apply elem_of_nil in Ha|].
      intros (K' & j' & π' & Hp & _). apply excos_paths_A in Hp. done.
    + intros (Hx & Hne & _ & _). set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [set_solver|set_solver|done].
  - intros x. excos_unf. split.
    + intros ->%elem_of_singleton. by right.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma excos_valid_d0 : TValid excos_DD [] excos_d0.
Proof.
  apply adequacy_Let. exists excos_d0a, excos_d1.
  split_and!; [done|apply excos_valid_d0a|apply excos_valid_d1|eprem|eprem].
Qed.

Lemma excos_cc_d0 : ClauseComplete excos_d0.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) excos_d0)
    by (unfold excos_d0, excos_d0a, excos_d1, excos_d2, excos_d2b, excos_d3, excos_d4, excos_jv, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma excos_seed : SeedSet excos_DD excos_Θz Rz Lz excos_N0.
Proof.
  intros x. unfold excos_N0. split.
  - intros Hx. set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
      first [by exists []; split; [apply excos_PathsReg; by left|]
            |by exists [κC]; split; [apply excos_PathsReg; by right; left|]
            |by exists [κC; κBk]; split; [apply excos_PathsReg; by right; right|]].
  - intros (π & Hπ%excos_PathsReg & ->). destruct Hπ as [->|[->| ->]]; set_solver.
Qed.

Lemma excos_valid_tprog : TValid excos_DD [] excos_tprog.
Proof.
  apply adequacy_Program. split_and!.
  - unfold Rule_Program. simpl. split_and!.
    + done.
    + done.
    + apply excos_DD_wf.
    + constructor.
    + constructor.
    + reflexivity.
    + by exists τC.
    + set_solver.
    + intros x Hx. unfold excos_Uf in Hx. by apply elem_of_singleton in Hx as ->.
  - done.
  - intros i fd k Hfd. done.
  - exists excos_d0. split_and!; [done|apply excos_valid_d0|]. simpl. split_and!; try done.
    + exists τC. split; [done|reflexivity].
    + exists τC. split; [done|reflexivity].
    + exact excos_seed.
Qed.

(** *** Admission and the initial configuration's invariants *)

Lemma excos_admitted : AdmittedWith excos_P excos_b excos_Θz excos_tprog excos_tz excos_Ωf.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - apply Consistent_iff. by_decide.
  - by_decide.
  - by_decide.
  - reflexivity.
  - split; [exact excos_valid_tprog|reflexivity].
Qed.

Definition excos_M0 : MEnv := init_menv excos_DD excos_b.

Lemma excos_started : StartedOnly excos_DD excos_Θz Rz Lz excos_A0.
Proof. exists τC. split; [done|reflexivity]. Qed.

Lemma excos_storewf0 : StoreWF excos_DD excos_Θz ∅ excos_C0 excos_A0 excos_N0 ∅ excos_M0 [].
Proof. exact (init_storewf _ _ _ _ _ _ excos_admitted excos_A0 excos_N0 excos_started excos_seed). Qed.

Lemma excos_wlog0 : WLog (AllocPos excos_DD excos_Θz excos_M0) [].
Proof. exact (initial_wlog _ _ _ _ _ _ excos_admitted). Qed.

Lemma excos_mwf0 : MWF excos_DD excos_Θz excos_M0.
Proof. exact (init_mwf _ _ _ _ _ _ excos_admitted). Qed.

Lemma excos_aofsort0 : AOfSort excos_DD excos_Θz excos_A0.
Proof. exact (init_aofsort _ _ _ _ _ _ excos_admitted excos_A0 excos_started). Qed.

Lemma excos_sb_e0 : SinglyBoundAgainst excos_e0 [] Lz Rz.
Proof. by_decide. Qed.

Lemma excos_out_root : ∀ y, y ∈ ac_U excos_Ωf → pos_path (loc_pos y) = [].
Proof. intros y Hy. unfold excos_Ωf, excos_Uf in Hy. simpl in Hy. by apply elem_of_singleton in Hy as ->. Qed.

Lemma excos_obs_root : Observe excos_DD excos_Θz (ac_A excos_Ω0) Rz [] (OLoc z0).
Proof. apply observe_spec. reflexivity. Qed.

(** *** The constructors of [excos_d0], computed *)

Lemma excos_dest_cases c d : DestAt (DD := excos_DD) excos_d0 c d →
  (c = [0] ∧ d = z2) ∨ (c = [1; 0; 0] ∧ d = z1) ∨ (c = [1; 0; 1; 0] ∧ d = z0).
Proof.
  intros (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & Hl & _).
  assert (Hc : c ∈ [[0]; [1; 0; 0]; [1; 0; 1; 0]]).
  { apply (data_addrs_spec excos_d0 [[0]; [1; 0; 0]; [1; 0; 1; 0]] eq_refl c).
    - unfold label_at in Hl. destruct (subtree_at excos_d0 c); [done|discriminate].
    - unfold rname_at. by rewrite Hl. }
  repeat (apply elem_of_cons in Hc as [->|Hc]); [| | |by apply not_elem_of_nil in Hc].
  - left. assert (H0 : label_at excos_d0 [0] = Some (rlabel excos_d0a)) by reflexivity. rewrite H0 in Hl.
    unfold excos_d0a, leaf in Hl. cbn [rlabel] in Hl. simplify_eq Hl. intros. subst. done.
  - right; left. assert (H0 : label_at excos_d0 [1; 0; 0] = Some (rlabel excos_d2b)) by reflexivity. rewrite H0 in Hl.
    unfold excos_d2b in Hl. cbn [rlabel] in Hl. simplify_eq Hl. intros. subst. done.
  - right; right. assert (H0 : label_at excos_d0 [1; 0; 1; 0] = Some (rlabel excos_d4)) by reflexivity. rewrite H0 in Hl.
    unfold excos_d4 in Hl. cbn [rlabel] in Hl. simplify_eq Hl. intros. subst. done.
Qed.

Lemma excos_dest_a : DestAt (DD := excos_DD) excos_d0 [0] z2.
Proof.
  exists [], [], [], excos_Θz, ∅, ∅, excos_C0, excos_A0, excos_N0, ∅, KA, [], (MkLTy τA z2), excos_A0, excos_N1, excos_U1.
  split; [reflexivity|]. pose proof excos_valid_d0a as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr.
Qed.

Lemma excos_dest_b : DestAt (DD := excos_DD) excos_d0 [1; 0; 0] z1.
Proof.
  exists [τA], [Lq1], [], excos_Θz, excos_Γ1, excos_Σ1, excos_C2, excos_A2, excos_N2, excos_U1, KB, [VVar vxa],
    (MkLTy τB z1), excos_A0, excos_N3, excos_U3.
  split; [reflexivity|]. pose proof excos_valid_d2b as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr.
Qed.

Lemma excos_dest_c : DestAt (DD := excos_DD) excos_d0 [1; 0; 1; 0] z0.
Proof.
  exists [τB], [Lq2], [], excos_Θz, excos_Γ3, excos_Σ3, excos_C4, excos_A4, excos_N4, excos_U3, KC, [VVar vxb],
    excos_tz, excos_A0, ∅, excos_Uf.
  split; [reflexivity|]. pose proof excos_valid_d4 as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr.
Qed.

Lemma excos_obs_A0 ρ E : pos_region ρ = Rz → ObsAt excos_DD excos_Θz excos_A0 ρ (OLoc E) → E = MkLoc Lz ρ.
Proof.
  intros HR HO. destruct ρ as [R π]. simpl in HR. subst R. unfold ObsAt in HO.
  apply Observe_loc_iff in HO as (τR & f & L & HΘ & Hp & HA & Hf & ->).
  unfold excos_A0 in HA. apply lookup_singleton_Some in HA as [_ [= <-]].
  unfold excos_f0 in Hf. apply fam_const_Some in Hf as [-> _]. done.
Qed.

(** Item 5 (complete application of [le_ascent] through two keys, every
    hypothesis discharged at the admitted program's actual derivation and
    initial state): from the [MkA] at [[0]], destination
    [L_z^{R.κ_C.κ_B}] (pending at the root input), on any branch through
    its input, to the [MkC] at [[1;0;1;0]] at [R.ε]; and the one-key
    step from the same constructor to the [MkB] at [[1;0;0]] at
    [R.κ_C]. Each returned constructor, its atom and the observation are
    pinned. *)
Example excos_ascent_two_keys :
  AdmittedWith excos_P excos_b excos_Θz excos_tprog excos_tz excos_Ωf ∧
  WfDecl excos_DD ∧ WLog (AllocPos excos_DD excos_Θz excos_M0) [] ∧ MWF excos_DD excos_Θz excos_M0 ∧
  AOfSort excos_DD excos_Θz excos_A0 ∧
  StoreWF excos_DD excos_Θz ∅ excos_C0 excos_A0 excos_N0 ∅ excos_M0 [] ∧
  TValid excos_DD [] excos_d0 ∧ ClauseComplete excos_d0 ∧
  (* the starting constructor: two keys below R_z.ε, pending at the root input *)
  DestAt (DD := excos_DD) excos_d0 [0] (MkLoc Lz (pos_extend pz0 [κC; κBk])) ∧ z2 ∈ excos_N0 ∧
  (∃ Sb, Branch excos_d0 Sb ∧ MkBnd [0] SIn ∈ Sb) ∧
  ∀ Sb, Branch excos_d0 Sb → MkBnd [0] SIn ∈ Sb →
    (* two keys up: R.κ_C.κ_B to R.ε *)
    (∃ cz z E, DestAt (DD := excos_DD) excos_d0 cz (MkLoc z pz0) ∧ MkBnd cz SIn ∈ Sb ∧
       ObsAt excos_DD excos_Θz excos_A0 pz0 (OLoc E) ∧ ChainRoot excos_C0 E (MkLoc z pz0)) ∧
    (∀ cz z E, DestAt (DD := excos_DD) excos_d0 cz (MkLoc z pz0) → ObsAt excos_DD excos_Θz excos_A0 pz0 (OLoc E) →
       cz = [1; 0; 1; 0] ∧ z = Lz ∧ E = z0) ∧
    (* one key up: R.κ_C.κ_B to R.κ_C *)
    (∃ cz z E, DestAt (DD := excos_DD) excos_d0 cz (MkLoc z pz1) ∧ MkBnd cz SIn ∈ Sb ∧
       ObsAt excos_DD excos_Θz excos_A0 pz1 (OLoc E) ∧ ChainRoot excos_C0 E (MkLoc z pz1)) ∧
    (∀ cz z E, DestAt (DD := excos_DD) excos_d0 cz (MkLoc z pz1) → ObsAt excos_DD excos_Θz excos_A0 pz1 (OLoc E) →
       cz = [1; 0; 0] ∧ z = Lz ∧ E = z1).
Proof.
  split_and!; [exact excos_admitted|exact excos_DD_wf|exact excos_wlog0|exact excos_mwf0|exact excos_aofsort0
    |exact excos_storewf0|exact excos_valid_d0|exact excos_cc_d0|exact excos_dest_a|unfold excos_N0; set_solver
    |apply branch_exists; by_decide|].
  intros Sb HSb HS.
  split_and!.
  - exact (le_ascent (DD := excos_DD) (FD := []) excos_d0 excos_Θz excos_G0 excos_Ω0 excos_e0 excos_tz excos_Ωf [] excos_M0
      Lz Rz Sb pz0 z0 excos_DD_wf excos_wlog0 excos_valid_d0 excos_cc_d0 eq_refl excos_aofsort0 excos_mwf0
      excos_storewf0 excos_sb_e0 excos_out_root HSb excos_obs_root [κC; κBk] [0] Lz ltac:(discriminate)
      excos_dest_a ltac:(unfold excos_N0; simpl; set_solver) HS).
  - intros cz z E Hd HO. destruct (excos_dest_cases _ _ Hd) as [[_ Hz]|[[_ Hz]|[-> Hz]]]; simplify_eq Hz.
    intros ->. split_and!; [done|done|exact (excos_obs_A0 pz0 E eq_refl HO)].
  - exact (le_ascent (DD := excos_DD) (FD := []) excos_d0 excos_Θz excos_G0 excos_Ω0 excos_e0 excos_tz excos_Ωf [] excos_M0
      Lz Rz Sb pz1 z0 excos_DD_wf excos_wlog0 excos_valid_d0 excos_cc_d0 eq_refl excos_aofsort0 excos_mwf0
      excos_storewf0 excos_sb_e0 excos_out_root HSb excos_obs_root [κBk] [0] Lz ltac:(discriminate)
      excos_dest_a ltac:(unfold excos_N0; simpl; set_solver) HS).
  - intros cz z E Hd HO. destruct (excos_dest_cases _ _ Hd) as [[_ Hz]|[[-> Hz]|[_ Hz]]]; simplify_eq Hz.
    intros ->. split_and!; [done|done|exact (excos_obs_A0 pz1 E eq_refl HO)].
Qed.

(** ** The atom hypothesis, at an actual tree where it fails

    [Examples.TraceEffects]'s [tst6]:
    [letloc L5^{R5} = start R5 : P in let q = g [L5^{R5}] () in w]. The
    call at [[0;0]] is an actual T-App whose output atom [L5] is bound by
    the root [letloc] ([¬ FreeAtom]); the theorem's conclusion fails at the
    root input: [L5^{R5} ∉ N] there, and [A(R5)] is unstarted (no
    location). A hypothesis-failure test on a valid tree, not a positive
    example of the theorem. *)
Lemma excos_cc_tst6 : ClauseComplete tst6.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tst6)
    by (unfold tst6, tlet6, tcall5, tw3, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Example excos_bound_atom :
  TValid DD FDs tst6 ∧ ClauseComplete tst6 ∧ AppAt tst6 [0; 0] l5 ∧ ¬ FreeAtom tst6 L5 ∧
  Flow tst6 (MkBnd [] SIn) (MkBnd [0; 0] SIn) ∧
  l5 ∉ BN tst6 (MkBnd [] SIn) ∧ BA tst6 (MkBnd [] SIn) !! R5 = Some Unstarted ∧
  ¬ (l5 ∈ BN tst6 (MkBnd [] SIn) ∧ ObsAt DD Θd' (BA tst6 (MkBnd [] SIn)) (loc_pos l5) (OLoc l5)).
Proof.
  assert (Hn : l5 ∉ BN tst6 (MkBnd [] SIn)) by (change (BN tst6 (MkBnd [] SIn)) with (∅ : LocSet); set_solver).
  assert (Hb : HasBnd tst6 []) by (split; [by eexists; split; [reflexivity|exact I]|discriminate]).
  assert (Hb0 : HasBnd tst6 [0]) by hasbnd.
  assert (Hb00 : HasBnd tst6 [0; 0]) by hasbnd.
  split_and!.
  - exact valid_tst6.
  - exact excos_cc_tst6.
  - eexists _, _, _, _, _, _, _, _, _, (MkLTy P l5), _. split; reflexivity.
  - intros HF. refine (HF [] l5 (LStart R5 P) _ eq_refl). eexists _, _, _, _, _, _, _. split_and!; reflexivity.
  - apply (excos_flow_cons _ _ (MkBnd [0] SIn)).
    + apply (G_body_in tst6 [] NStartR); [reflexivity|unfold body_rule; tauto|exact Hb|exact Hb0].
    + apply excos_flow1. apply (G_let_in tst6 [0]); [reflexivity|exact Hb0|exact Hb00].
  - exact Hn.
  - reflexivity.
  - intros [H _]. exact (Hn H).
Qed.
