(** * lem:letloc-rename and lem:clause-complete-stable: examples

    Labels: "complete theorem application" means the conclusion is read
    off the general theorem applied to an actual derivation with every
    hypothesis discharged; "counterexample" means a stronger or different
    reading is refuted on an actual derivation.

    lem:letloc-rename, the four static [letloc] rules, each at the actual
    D-LetLoc-* step of an existing preservation example, with the step's own
    pick for [L_f] and [W = E[redex]] ([lem_letloc_rename_at]; complete
    theorem applications; the continuation is the rule's own child, read
    at its own intermediate [A₁], [N₁]):
    - [exlr_start]: T-LetLoc-Start ([Examples.PreservationLS]);
    - [exlr_tags]: T-LetLoc-Advance-Tags ([Examples.PreservationLT]);
    - [exlr_field]: T-LetLoc-Advance-Field ([Examples.PreservationLF]);
    - [exlr_after]: T-LetLoc-After ([Examples.PreservationLA]).

    [exlr_redex_only] (counterexample to the reading in which [L_f] avoids
    the redex only; Lean: [Findings.LetlocRename.literal_false]): the redex
    [letloc L^R = start R P in let x : P@L^R = MkP L^R in m] at inputs
    [∅; {m}; ∅; {R ↦ φ}; {L_f^R}; ∅], in
    [W = let y : P@L_f^R = □ in y]. [L_f] occurs in neither the redex nor
    [M = ∅] nor the declarations, and containment holds for [W] at the
    continuation's inputs, but [L_f^R] is pending there, so lem:rename-atom's
    freshness hypothesis fails, and the tree the renaming builds is not
    valid: its T-DataConstructor removes its destination [L_f^R] from a
    pending set whose image still holds it. (Lean shows that no derivation
    of the renamed judgment exists; this example refutes the built tree.)

    lem:clause-complete-stable:
    - [excs_case_clauses] (complete theorem application through a T-Case
      whose clause vector has two clauses, one with binders): lem:rename-var of the scrutinee
      variable of [Examples.TypingMore.tcase]; the built tree is valid,
      clause-complete, and its root keeps two clauses;
    - [excs_capture] (complete theorem applications, one built tree fed to
      the next): lem:weaken-gs adds [x₇ : tw] to that derivation's [Γ]
      ([cc_stable_weaken_gs]); lem:subst-val then substitutes [w ↦ x₇]
      into the built tree ([cc_stable_subst_val]). The [Node] clause binds
      [x₇], which would capture the substituted variable: the built tree's
      subject renames that binder to a fresh [y_f];
    - [excs_local_region] (complete theorem application): lem:world-weaken
      on [Examples.ClaimMask.tb], a T-LetRegion at the root: the built tree
      is clause-complete, its root is read at [Θ'], and the region's body
      at [Θ'[R₅ ↦ P]]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms
  Rename Results.Rename Prepare Results.Prepare Admission Results.Admission
  AtomMap Results.AtomMap Results.RenameAtom Results.NameCensus Results.AllocDomain
  ValSubst Results.ValSubst Results.SubstVal Results.SubstValTree Results.Weaken Results.WorldWeaken
  Results.LetlocRename Results.ClauseCompleteStable Results.PreservationLV Results.MapFresh
  Examples.Foundations Examples.TypingLib Examples.Typing.
From SoCal Require Examples.TypingMore Examples.ClaimFlow Examples.ClaimMask Examples.PendingOut
  Examples.PreservationLS Examples.PreservationLT Examples.PreservationLF Examples.PreservationLA.

(** ** lem:letloc-rename at the four rules *)

Ltac exlr_at hyps cc fr :=
  eapply lem_letloc_rename_at;
  [exact (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hyps)|exact cc|exact (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hyps)|exact (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hyps)|exact fr|by do 3 eexists].

Example exlr_start : RenamedAt DD [] Examples.PreservationLS.exls_tstep (MkAtom 410).
Proof. exlr_at Examples.PreservationLS.exls_hyps Examples.PreservationLS.exls_cc_tstep Examples.PreservationLS.exls_freshF. Qed.

Example exlr_tags : RenamedAt DD [] Examples.PreservationLT.tstep (MkAtom 440).
Proof. exlr_at Examples.PreservationLT.hyps Examples.PreservationLT.cc_tstep Examples.PreservationLT.freshF. Qed.

Example exlr_field : RenamedAt DD [] Examples.PreservationLF.exlf_tstepC (MkAtom 470).
Proof.
  exlr_at Examples.PreservationLF.exlf_hypsC Examples.PreservationLF.exlf_cc_tstepC Examples.PreservationLF.exlf_freshC.
Qed.

Example exlr_after : RenamedAt DD [] Examples.PreservationLA.exla_tstep (MkAtom 450).
Proof. exlr_at Examples.PreservationLA.exla_hyps Examples.PreservationLA.exla_cc_tstep Examples.PreservationLA.exla_fresh. Qed.

(** ** Freshness against the redex alone is not enough *)

Notation RX := (MkRegion 91).
Notation LX := (MkAtom 91).
Notation LfX := (MkAtom 92).
Notation MX := (MkAtom 93).
Notation vxX := (MkVar 91).
Notation vyX := (MkVar 92).
Notation lX := (MkLoc LX (MkPos RX [])).
Notation lfX := (MkLoc LfX (MkPos RX [])).
Notation mX := (MkLoc MX (MkPos RX [])).

Definition ΘX : Theta := <[RX := P]> ∅.
Definition AX : AEnv := <[RX := Unstarted]> ∅.
Definition ASX : AEnv := <[RX := Started (fam_const DD P LX)]> ∅.
Definition CX : CEnv := <[lX := LStart RX P]> ∅.
Definition eX : Expr := ELet vxX (MkLTy P lX) (EData MkP lX []) (EVal (VLoc mX)).
Definition redexX : Expr := ELetLoc lX (LStart RX P) eX.
Definition EX : Ctx := CLet vyX (MkLTy P lfX) CHole (EVal (VVar vyX)).

Definition tdX : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ ΘX (MkTyCtx ∅ {[mX]} CX) (MkAlCtx ASX {[lfX; lX]} ∅) (EData MkP lX []) (MkLTy P lX)
    (MkAlCtx ASX {[lfX]} {[lX]})).
Definition tmX : rtree TLabel :=
  leaf RConcLoc (MkEJ ΘX (MkTyCtx (<[vxX := MkLTy P lX]> ∅) ({[mX]} ∪ {[lX]}) CX) (MkAlCtx ASX {[lfX]} {[lX]})
    (EVal (VLoc mX)) (MkLTy P mX) (MkAlCtx ASX {[lfX]} {[lX]})).
Definition kX : rtree TLabel :=
  RNode (MkTLabel (RLet (MkAlCtx ASX {[lfX]} {[lX]})) (JExp (MkEJ ΘX (MkTyCtx ∅ {[mX]} CX) (MkAlCtx ASX {[lfX; lX]} ∅) eX
    (MkLTy P mX) (MkAlCtx ASX {[lfX]} {[lX]})))) [tdX; tmX].
Definition tX : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ ΘX (MkTyCtx ∅ {[mX]} ∅) (MkAlCtx AX {[lfX]} ∅) redexX (MkLTy P mX)
    (MkAlCtx ASX {[lfX]} {[lX]})))) [kX].

Lemma exlr_desc_keep : opt_rel AEnvEq (a_desc DD ΘX ASX RX [] LX) (Some ASX).
Proof.
  assert (a_desc DD ΘX ASX RX [] LX = Some (<[RX := Started (fam_desc DD P [] LX (fam_const DD P LX))]> ASX))
    as -> by (apply a_desc_Some; eexists _, _; split_and!; [by unfold ΘX; rewrite lookup_insert|constructor|
      by unfold ASX; rewrite lookup_insert|done]).
  simpl. intros r. destruct (decide (r = RX)) as [->|Hne].
  - unfold ASX. rewrite !lookup_insert. simpl. intros π. unfold fam_desc, fam_const.
    destruct (decide (Desc DD P [] π)) as [Hd|Hd]; [by rewrite decide_True by (by apply Desc_root)|].
    by rewrite decide_False by (by rewrite <-Desc_root).
  - rewrite lookup_insert_ne by done. destruct (ASX !! r) as [[]|]; simpl; done.
Qed.

Lemma valid_tdX : TValid DD [] tdX.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - eexists. split; [by unfold ΘX; rewrite lookup_insert|constructor].
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - eapply notin_fieldlinks_other; [by unfold CX; rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists LX. split_and!; [done| |set_solver].
    exists P. split_and!; [by unfold ΘX; rewrite lookup_insert|constructor|]. right. exists (fam_const DD P LX), LX.
    split_and!; [by unfold ASX; rewrite lookup_insert|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - exact exlr_desc_keep.
  - intros x. split.
    + intros ->%elem_of_singleton. split_and!; [set_solver|intros [=]|intros a Ha; by apply elem_of_nil in Ha|].
      intros (K' & j' & π' & Hp & _). apply paths_P in Hp. discriminate.
    + intros (Hx & Hne & _). set_unfold in Hx. destruct Hx as [->| ->]; [set_solver|done].
  - intros x. split; [intros ->%elem_of_singleton; by right|]. intros [(Hx & _)| ->]; set_solver.
Qed.

Lemma valid_tmX : TValid DD [] tmX.
Proof.
  apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|set_solver| |unfold AlCtxEq; split_and!; first [done|reflexivity]].
  eexists. split; [by unfold ΘX; rewrite lookup_insert|constructor].
Qed.

Lemma valid_kX : TValid DD [] kX.
Proof. apply adequacy_Let. exists tdX, tmX. split_and!; [done|exact valid_tdX|exact valid_tmX|eprem|eprem]. Qed.

Lemma valid_tX : TValid DD [] tX.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + exists P. split_and!; [by unfold ΘX; rewrite lookup_insert|constructor|]. left.
      split; [by unfold AX; rewrite lookup_insert|done].
    + by unfold ΘX; rewrite lookup_insert.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
      * apply Fresh_tenv_iff. intros x t Hx. by rewrite lookup_empty in Hx.
      * apply Fresh_locset_iff. intros x Hx. apply elem_of_singleton in Hx as ->. by_decide.
      * unfold Fresh. simpl. set_solver.
      * apply AFresh_atom. intros r f π L' HA Hf. unfold AX in HA.
        apply lookup_insert_Some in HA as [[_ [=]]|[_ HA]]. by rewrite lookup_empty in HA.
      * apply Fresh_locset_iff. intros x Hx. apply elem_of_singleton in Hx as ->. by_decide.
      * unfold Fresh. simpl. set_solver.
    + set_solver.
    + intros [=].
  - exists kX. split_and!; [done|exact valid_kX|].
    simpl. split_and!; try done.
    all: try (unfold a_start, AX, ASX; rewrite lookup_insert; simpl; intros r; destruct (decide (r = RX)) as [->|Hne];
      [by rewrite !lookup_insert|by rewrite !lookup_insert_ne]).
    intros x. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left; set_solver|].
      right. exists []. split; [|done]. exists P. split; [by unfold ΘX; rewrite lookup_insert|constructor].
    + intros [Hx|(π & (τR & HΘ & Hp) & ->)]; [set_solver|].
      unfold ΘX in HΘ. rewrite lookup_insert in HΘ. injection HΘ as <-. apply paths_P in Hp as ->. set_solver.
Qed.

Lemma cc_kX : ClauseComplete kX.
Proof.
  apply ClauseComplete_node. split; [intros n Hn; simpl in Hn; discriminate|].
  repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; simpl in Hn; discriminate|constructor]).
Qed.

(** Containment at the redex's inputs, for [W = E[redex]]. *)
Lemma exlr_grounded : Grounded (MkTyCtx ∅ {[mX]} ∅) (MkAlCtx AX {[lfX]} ∅) ∅ (fill EX redexX) [].
Proof.
  intros a Ha Hs. destruct Hs as [H|[H|[H|[H|[H|H]]]]]; cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in H.
  - apply elem_of_tenv_names in H as (z & t & Hz & _). by rewrite lookup_empty in Hz.
  - apply elem_of_locset_names in H as (x & Hx & Hn). apply elem_of_singleton in Hx as ->.
    unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn. destruct Hn as [->| [->|[]]]; by_decide.
  - apply elem_of_cenv_names in H as (k & le & Hk & _). by rewrite lookup_empty in Hk.
  - destruct H as (R & s & HR & Hn). unfold AX in HR.
    apply lookup_insert_Some in HR as [[<- <-]|[_ HR]]; [|by rewrite lookup_empty in HR].
    destruct Hn as [->|[]]. by_decide.
  - apply elem_of_locset_names in H as (x & Hx & Hn). apply elem_of_singleton in Hx as ->.
    unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn. destruct Hn as [->| [->|[]]]; by_decide.
  - apply elem_of_locset_names in H as (x & Hx & _). set_solver.
Qed.

(** The renamed T-DataConstructor leaf is not valid. *)
Lemma exlr_renamed_data_invalid : ¬ TValid DD [] (am_tree (repl LX LfX) tdX).
Proof.
  intros Hv.
  assert (Heq : am_tree (repl LX LfX) tdX = RNode (MkTLabel (RData [] [] []) (JExp (am_ej (repl LX LfX)
    (MkEJ ΘX (MkTyCtx ∅ {[mX]} CX) (MkAlCtx ASX {[lfX; lX]} ∅) (EData MkP lX []) (MkLTy P lX)
      (MkAlCtx ASX {[lfX]} {[lX]}))))) []) by reflexivity.
  rewrite Heq in Hv. apply adequacy_Data in Hv as (Hr & _ & _).
  unfold Rule_Data, am_ej in Hr. simpl in Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _).
  destruct (proj1 (HN' lfX)) as (_ & Hne & _).
  - rewrite elem_of_am_locset. exists lfX. split; [|set_solver]. unfold am_loc, repl. simpl.
    first [done|rewrite decide_False; [done|intros [=]]].
  - apply Hne. unfold am_loc, repl. simpl. first [done|by rewrite decide_True].
Qed.

Example exlr_redex_only :
  TValid DD [] tX ∧ tX = RNode (rlabel tX) [kX] ∧ ClauseComplete kX ∧
  tconcl tX = JExp (MkEJ ΘX (MkTyCtx ∅ {[mX]} ∅) (MkAlCtx AX {[lfX]} ∅) redexX (MkLTy P mX) (MkAlCtx ASX {[lfX]} {[lX]})) ∧
  (∀ a, NAtom a ∈ expr_names redexX → NAtom a ∈ expr_names (fill EX redexX)) ∧
  (* the redex-only reading's hypotheses *)
  NAtom LfX ∉ expr_names redexX ∧ NAtom LfX ∉ menv_names ∅ ∧ NAtom LfX ∉ fundecls_names [] ∧
  (∀ j, tconcl kX = JExp j → Grounded (ej_ty j) (ej_in j) ∅ (fill EX redexX) []) ∧
  (* the source's freshness against [W] fails *)
  NAtom LfX ∈ expr_names (fill EX redexX) ∧
  (* lem:rename-atom's hypothesis fails at the continuation's inputs *)
  StaticOcc (MkTyCtx ∅ {[mX]} CX) (MkAlCtx ASX {[lfX; lX]} ∅) (NAtom LfX) ∧
  tconcl kX = JExp (MkEJ ΘX (MkTyCtx ∅ {[mX]} CX) (MkAlCtx ASX {[lfX; lX]} ∅) eX (MkLTy P mX) (MkAlCtx ASX {[lfX]} {[lX]})) ∧
  (* the tree the renaming builds is not valid *)
  ¬ TValid DD [] (am_tree (repl LX LfX) kX).
Proof.
  split_and!.
  - exact valid_tX.
  - done.
  - exact cc_kX.
  - done.
  - intros a Ha. by apply expr_names_fill.
  - by_decide.
  - intros H. apply elem_of_menv_names in H as (l & c & Hl & _). by rewrite lookup_empty in Hl.
  - by_decide.
  - apply (grounded_cont DD [] tX (rlabel tX) kX ΘX ∅ {[mX]} ∅ AX {[lfX]} ∅ lX (LStart RX P) eX (MkLTy P mX)
      (MkAlCtx ASX {[lfX]} {[lX]}) ∅ (fill EX redexX)); [exact valid_tX|done|exact cc_kX|done|exact exlr_grounded|].
    intros n Hn. by apply expr_names_fill.
  - by_decide.
  - do 4 right; left. apply elem_of_locset_names. exists lfX. split; [set_solver|by left].
  - done.
  - intros Hv. apply exlr_renamed_data_invalid. exact (TValid_child _ _ 0 _ Hv eq_refl).
Qed.

(** ** lem:clause-complete-stable *)

(** Through a T-Case with two clauses: lem:rename-var of the scrutinee. *)
Example excs_case_clauses :
  let t' := tst (MkVar 1) (VVar (MkVar 10)) (tsub_fresh (MkVar 1) (VVar (MkVar 10)) Examples.TypingMore.ecase) true false
              (<[MkVar 10 := MkLTy Tree Examples.TypingMore.ly]> {[MkVar 6 := Examples.TypingMore.tw]})
              Examples.TypingMore.tcase in
  TValid DD [] t' ∧ ClauseComplete t' ∧
  tconcl t' = JExp (MkEJ Examples.TypingMore.Θg
    (MkTyCtx (<[MkVar 10 := MkLTy Tree Examples.TypingMore.ly]> {[MkVar 6 := Examples.TypingMore.tw]})
      Examples.TypingMore.Σc ∅) Examples.TypingMore.Ωc (var_rename (MkVar 1) (MkVar 10) Examples.TypingMore.ecase)
    Examples.TypingMore.tw Examples.TypingMore.Ωc) ∧
  case_clauses (rlabel t') = Some 2.
Proof.
  intros t'. destruct (cc_stable_rename_var DD [] Examples.TypingMore.tcase Examples.TypingMore.Θg
    {[MkVar 6 := Examples.TypingMore.tw]} Examples.TypingMore.Σc ∅ Examples.TypingMore.Ωc (MkVar 1) (MkVar 10)
    (MkLTy Tree Examples.TypingMore.ly) Examples.TypingMore.ecase Examples.TypingMore.tw Examples.TypingMore.Ωc)
    as (H1 & H2 & H3).
  - exact Examples.TypingMore.valid_tcase.
  - exact Examples.ClaimFlow.cc_tcase.
  - reflexivity.
  - by rewrite lookup_singleton_ne.
  - by_decide.
  - unfold Examples.TypingMore.Σc. set_solver.
  - intros y s Hy. apply lookup_singleton_Some in Hy as [_ <-]. unfold Examples.TypingMore.Σc. set_solver.
  - split_and!; [done|done|done|]. unfold t', Examples.TypingMore.tcase. cbn [tst rlabel]. rewrite case_clauses_tslab. reflexivity.
Qed.

(** A built tree fed to the next transformation, with a capturing binder:
    lem:weaken-gs adds [x₇ : tw], then lem:subst-val substitutes [w ↦ x₇];
    the [Node] clause's binder [x₇] is renamed to [y_f]. *)
Definition Γ'c : TEnv := <[MkVar 1 := MkLTy Tree Examples.TypingMore.ly]> {[MkVar 7 := Examples.TypingMore.tw]}.
Definition Γ1c : TEnv := <[MkVar 6 := Examples.TypingMore.tw]> Γ'c.
Definition twk : rtree TLabel := wk_tree (MkWk Γ1c Examples.TypingMore.Σc ∅ ∅) Examples.TypingMore.tcase.

Example excs_capture :
  let t' := tst (MkVar 6) (VVar (MkVar 7)) (tsub_fresh (MkVar 6) (VVar (MkVar 7)) Examples.TypingMore.ecase) true false
              Γ'c twk in
  (TValid DD [] twk ∧ ClauseComplete twk) ∧
  TValid DD [] t' ∧ ClauseComplete t' ∧
  tconcl t' = JExp (MkEJ Examples.TypingMore.Θg (MkTyCtx Γ'c Examples.TypingMore.Σc ∅) Examples.TypingMore.Ωc
    (tsubst (MkVar 6) (VVar (MkVar 7)) Examples.TypingMore.ecase) Examples.TypingMore.tw Examples.TypingMore.Ωc) ∧
  ∃ yf, yf ≠ MkVar 7 ∧ tsubst (MkVar 6) (VVar (MkVar 7)) Examples.TypingMore.ecase =
    ECase (VVar (MkVar 1)) [PClause Leaf [] (EVal (VVar (MkVar 7)));
      PClause Node [(yf, MkLTy P (MkLoc (MkAtom 7) pRN)); (MkVar 8, MkLTy Tree (MkLoc (MkAtom 8) pR));
                    (MkVar 9, MkLTy Tree (MkLoc (MkAtom 9) pR))] (EVal (VVar (MkVar 7)))].
Proof.
  intros t'.
  destruct (cc_stable_weaken_gs DD [] Examples.TypingMore.tcase Examples.TypingMore.Θg Examples.TypingMore.Γc
    Examples.TypingMore.Σc ∅ Examples.TypingMore.Ωc Examples.TypingMore.ecase Examples.TypingMore.tw
    Examples.TypingMore.Ωc Γ1c Examples.TypingMore.Σc) as (Hw1 & Hw2 & Hw3).
  - exact Examples.TypingMore.valid_tcase.
  - exact Examples.ClaimFlow.cc_tcase.
  - reflexivity.
  - apply map_subseteq_spec. intros i x Hi. unfold Examples.TypingMore.Γc in Hi. map_cases Hi; unfold Γ1c, Γ'c.
    + rewrite lookup_insert_ne; [by rewrite lookup_insert|intros [=]].
    + by rewrite lookup_insert.
  - done.
  - intros y s Hy Hn. unfold Γ1c, Γ'c in Hy. map_cases Hy; unfold Examples.TypingMore.Γc in Hn.
    + rewrite lookup_insert_ne, lookup_singleton in Hn by (intros [=]). discriminate.
    + by rewrite lookup_insert in Hn.
    + intros n Hn'. unfold loc_names, pos_names in Hn'. simpl in Hn'. set_unfold in Hn'.
      destruct Hn' as [->| [->|[]]]; by_decide.
  - intros l Hl Hl'. done.
  - intros l Hl Hl'. done.
  - destruct (cc_stable_subst_val DD [] twk Examples.TypingMore.Θg Γ'c Examples.TypingMore.Σc ∅ Examples.TypingMore.Ωc
      (MkVar 6) Examples.TypingMore.tw Examples.TypingMore.ecase Examples.TypingMore.tw Examples.TypingMore.Ωc
      (VVar (MkVar 7)) Hw1 Hw2 Hw3) as (Hs1 & Hs2 & Hs3).
    + apply T_Var. simpl. split_and!.
      * unfold Γ'c. rewrite lookup_insert_ne; [by rewrite lookup_singleton|intros [=]].
      * unfold Examples.TypingMore.Σc. set_solver.
      * eexists. split; [reflexivity|constructor].
      * unfold AlCtxEq. split_and!; first [done|reflexivity].
    + intros y s Hy. unfold Γ'c in Hy. map_cases Hy; unfold Examples.TypingMore.Σc; set_solver.
    + split_and!; [done|done|done|done|done|].
      exists (tsub_fresh (MkVar 6) (VVar (MkVar 7)) Examples.TypingMore.ecase). split; [|reflexivity].
      pose proof (tsub_fresh_v (MkVar 6) (VVar (MkVar 7)) Examples.TypingMore.ecase) as H. unfold is_y in H.
      by apply bool_decide_eq_false in H.
Qed.

(** A local region's body read at the extended [Θ]: lem:world-weaken. *)
Notation Rn := (MkRegion 95).
Definition Θw : Theta := <[Rn := Tree]> Examples.PendingOut.Θg.

Example excs_local_region :
  TValid DD Examples.PendingOut.FDg (ww_tree Θw Examples.ClaimMask.tb) ∧
  ClauseComplete (ww_tree Θw Examples.ClaimMask.tb) ∧
  judg_theta (tconcl (ww_tree Θw Examples.ClaimMask.tb)) = Θw ∧
  ∃ lab', label_at (ww_tree Θw Examples.ClaimMask.tb) [0] = Some lab' ∧ judg_theta (lconcl lab') = <[MkRegion 82 := P]> Θw.
Proof.
  destruct (cc_stable_world_weaken DD Examples.PendingOut.FDg Examples.ClaimMask.tb Examples.PendingOut.Θg Θw _ _ _ _ _
    Examples.ClaimMask.valid_tb Examples.ClaimMask.cc_tb eq_refl) as (Hv & Hcc & Hc & Hcorr).
  - intros R τ H. unfold Θw. rewrite lookup_insert_ne; [done|]. intros Heq. subst R. revert H. by_decide.
  - intros R H1 H2. unfold Θw in H2. destruct (decide (R = Rn)) as [->|Hne]; [by_decide|].
    rewrite lookup_insert_ne in H2 by done. rewrite H1 in H2. by destruct H2.
  - split_and!; [done|done|by rewrite Hc|].
    destruct (Hcorr [0] _ eq_refl) as (lab' & Hl & _ & Hj). exists lab'. split; [done|]. rewrite Hj. reflexivity.
Qed.
