(** * lem:preservation-lr: examples

    Structural examples run [lem_preservation_lr] (or the strengthening
    and the step relation it reads) on actual valid trees and actual
    [BasicStep]s, every [PresHyps] field discharged.

    The state is [Examples.PreservationLV]'s: [Θ = {R_b ↦ Tree, R₂ ↦ P}],
    [S = [(R_b.ε[0], Leaf)]], [M = {L_b^{R_b} ↦ ⟨0⟩(⟨0⟩)}], [Σ = {L_b^{R_b}}],
    [C = ∅], [N = ∅], [U = {L_b^{R_b}}], no declaration, boot [bN].

    - [exlr_unused] (structural; item 1): [letregion R_U : P in
      let y = L_b^{R_b} in y] at [E_out = □], [Q = ∅]. The theorem gives
      [A'' = A], [𝒱 = ∅], reduct = body; [A[R_f ↦ φ]] is not grounded at
      the reduct, [R_f] occurring nowhere in [M], the reduct or [FD].
    - [exlr_strengthen_removes] (structural; item 7): the unused branch's
      body, strengthened off [{R_U}]: its input, intermediate and output
      [A] key [R_U ↦ φ]; the masked ones are [∅], strictly smaller.
    - [exlr_used] (structural; items 2–4): [letregion R : P in
      letregion R' : P in letloc L^R = start R in let q = MkP L^R in
      L_b^{R_b}]. The reduct has [start R_f] (lexically and textually),
      [A'' = A[R_f ↦ φ]], [𝒱 = {L^{R_f}}] and output [U = U_oρ ∪ 𝒱]; the
      reduct derivation's inner node stands at [Θ''[R' ↦ P]].
    - [exlr_rooted_general] (structural; item 5): the same step rooted
      under [let z = □ in …] with [Q = {R₉}], through [PresHyps] directly.
    - [exlr_context_fresh] (structural, step relation only; item 6): a
      region occurring only in [E_out] is no [FreshForTransition] pick and
      no step adds it; a fresh one is, and its step exists.

    The used branch's renamed body is not a useful strengthening example:
    after lem:subst-reg its allocation environments key [R_f], not [R]
    ([rg_aenv_swp]), and its [U] holds nothing at [R], so strengthening off
    [{R}] removes only [Θ]'s [R] entry. Item 7 uses the unused branch. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Subst Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc Admission Results.Admission
  Rename Dynamic Results.Dynamic StoreWF Results.StoreWF Package Prepare Results.Prepare
  Results.Restriction Results.InertRestore Results.InertWeaken Results.Rooted Results.PreservationLV
  RegionMap Results.RegionMap Results.StrengthenMasks Results.LRBridge Results.PreservationLR
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission
  Examples.PreservationLV.

(** ** 1 and 7. An unused region (structural)

    [e_U = letregion R_U : P in let y : tT = L_b^{R_b} in y] at [Γ = ∅],
    [A = ∅], [E_out = □], [Q = ∅]. *)

Notation RU := (MkRegion 300).
Notation RfU := (MkRegion 301).
Notation yU := (MkVar 300).

Definition exlr_bU : Expr := ELet yU tT (EVal (VLoc (lr Lb))) (EVal (VVar yU)).
Definition exlr_eU : Expr := ELetRegion RU P exlr_bU.
Definition exlr_ΘU : Theta := <[RU := P]> exlv_Θ.
Definition exlr_AU : AEnv := <[RU := Unstarted]> ∅.
Definition exlr_ΩbU : AlCtx := MkAlCtx exlr_AU ∅ exlv_U.

Definition exlr_tbU : rtree TLabel :=
  RNode (MkTLabel (RLet exlr_ΩbU) (JExp (MkEJ exlr_ΘU exlv_G1 exlr_ΩbU exlr_bU tT exlr_ΩbU)))
    [leaf RConcLoc (MkEJ exlr_ΘU exlv_G1 exlr_ΩbU (EVal (VLoc (lr Lb))) tT exlr_ΩbU);
     leaf RVar (MkEJ exlr_ΘU (MkTyCtx (<[yU := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) ∅) exlr_ΩbU (EVal (VVar yU)) tT exlr_ΩbU)].

Definition exlr_tU : rtree TLabel :=
  RNode (MkTLabel (RLetRegion exlr_AU exlv_U) (JExp (MkEJ exlv_Θ exlv_G1 exlv_Ω1 exlr_eU tT exlv_Ω1))) [exlr_tbU].

Lemma exlr_valid_tbU : TValid DD [] exlr_tbU.
Proof.
  unfold exlr_tbU, exlv_G1, exlr_bU. apply adequacy_Let. eexists _, _. split_and!; [done|exlv_loc|exlv_var|eprem|eprem].
Qed.

Lemma exlr_filter_U R : R ≠ Rb → filter (λ x, pos_region (loc_pos x) ≠ R) exlv_U = exlv_U.
Proof.
  intros HR. apply set_eq. intros x. rewrite elem_of_filter. unfold exlv_U. rewrite elem_of_singleton.
  split; [tauto|]. intros ->. split; [simpl; congruence|done].
Qed.

Lemma exlr_U_root R x : x ∈ exlv_U → pos_region (loc_pos x) = R → pos_path (loc_pos x) = [].
Proof. unfold exlv_U. intros ->%elem_of_singleton _. done. Qed.

Lemma exlr_valid_tU : TValid DD [] exlr_tU.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exlv_G1 exlv_Ω1].
      split_and!; [fresh_lists|fresh_lists|fresh_lists|apply AFresh_region_empty|fresh_lists|fresh_lists].
    + discriminate.
    + set_solver.
    + apply exlr_U_root.
    + unfold a_remove, exlr_AU. rewrite delete_insert by apply lookup_empty. done.
    + symmetry. by apply exlr_filter_U.
  - exists exlr_tbU. split_and!; [done|exact exlr_valid_tbU|]. simpl. split_and!; try done.
Qed.

Lemma exlr_cc_tU : ClauseComplete exlr_tU.
Proof. unfold exlr_tU, exlr_tbU, leaf. exlv_cc_tac. Qed.

Ltac exlr_adq_tT := split; [exists Tree; split; [reflexivity|exact exlv_declared_Tree]|
  exists Tree; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]].

Lemma exlr_adq_eU : ExprAdq DD exlv_Θ exlr_eU.
Proof.
  cbn. split_and!; [reflexivity|exact exlv_declared_P|exlr_adq_tT| |done].
  exists Tree. split; [reflexivity|exact exlv_declared_Tree].
Qed.

Lemma exlr_root_jU :
  ∃ j, tconcl exlr_tU = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [set_solver|].
  intros l Hl. cbn in Hl. unfold exlv_U in Hl. by apply elem_of_singleton in Hl as ->.
Qed.

Theorem exlr_hypsU :
  PresHyps DD [] bN exlv_Θ exlv_S exlv_M CHole exlr_tU exlr_tU exlr_tU ∅ [] exlv_G1 exlv_Ω1 exlr_eU tT exlv_Ω1 ∅ exlv_U.
Proof.
  constructor.
  - reflexivity.
  - exact exlr_valid_tU.
  - apply exlv_wfinv; [exact exlv_ΓOk_empty|exact exlv_AOk_empty|exact exlr_adq_eU].
  - split; [set_solver|]. intros l Hl. unfold exlv_U in Hl. by apply elem_of_singleton in Hl as ->.
  - apply exlv_grounded; [exact exlv_ΓOk_empty|exact exlv_AOk_empty|intros [? H]; by rewrite lookup_empty in H].
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - split_and!; [done|reflexivity| |exact exlr_root_jU]. apply restriction_empty; [exact exlr_valid_tU|by eexists].
  - exact exlr_valid_tU.
  - eexists _, _, _, _. split; [reflexivity|apply exlv_aofsort, exlv_AOk_empty].
  - exact exlr_cc_tU.
  - exact exlv_mwf.
Qed.

Lemma exlr_freshU : FreshForTransition exlv_Θ exlv_S exlv_M CHole exlr_eU [] (NRegion RfU).
Proof. split; [fresh_lists|]. intros R [= <-]. apply not_elem_of_dom. reflexivity. Qed.

Lemma exlr_stepU :
  BasicStep DD [] exlv_Θ exlv_S exlv_M CHole exlr_eU (<[RfU := P]> exlv_Θ) exlv_S exlv_M (region_rename RU RfU exlr_bU).
Proof. apply D_LetRegion, exlr_freshU. Qed.

Lemma exlr_rU : region_rename RU RfU exlr_bU = exlr_bU.
Proof. reflexivity. Qed.

(** The region a D-LetRegion step adds is determined by its post-[Θ]. *)
Lemma exlr_pick_unique (Θ : Theta) Rf Rf' τ : Θ !! Rf' = None → <[Rf' := τ]> Θ = <[Rf := τ]> Θ → Rf = Rf'.
Proof.
  intros HN HΘ. apply (f_equal (lookup Rf')) in HΘ. rewrite lookup_insert in HΘ.
  destruct (decide (Rf = Rf')) as [|Hne]; [done|]. rewrite lookup_insert_ne in HΘ by done. congruence.
Qed.

(** The step adds [R_f = RfU]. [R_U] does not occur in the body, so the
    theorem gives [A'' = A = ∅], [A''' = A_o = ∅] and [𝒱 = ∅], and the
    reduct is the body itself. The unstarted key is not retained:
    [A[R_f ↦ φ]] is not grounded at the reduct, since [R_f] occurs nowhere
    in [M], in the context-filled reduct, or in the (empty) declarations. *)
Theorem exlr_unused :
  NRegion RU ∉ expr_names exlr_bU ∧ region_rename RU RfU exlr_bU = exlr_bU ∧
  lrA (ac_A exlv_Ω1) RU RfU exlr_bU = ∅ ∧ lr_V RU RfU exlv_U = ∅ ∧
  (∃ D'', ReductPackageAt DD [] bN exlr_tU (MkEJ exlv_Θ exlv_G1 exlv_Ω1 exlr_eU tT exlv_Ω1) ∅ exlv_U exlv_S exlv_M
    (<[RfU := P]> exlv_Θ) exlv_S exlv_M exlr_bU CHole CHole (lr_sd RU RfU) exlv_Σ ∅ ∅ ∅ exlv_U ∅ ∅ D'') ∧
  NRegion RfU ∉ menv_names exlv_M ∧ NRegion RfU ∉ expr_names (fill CHole exlr_bU) ∧ NRegion RfU ∉ fundecls_names [] ∧
  ¬ Grounded exlv_G1 (MkAlCtx (<[RfU := Unstarted]> ∅) ∅ exlv_U) exlv_M (fill CHole exlr_bU) [].
Proof.
  destruct (lem_preservation_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlr_hypsU exlr_stepU)
    as (Rf & A2 & U2 & A3 & D'' & _ & HΘ & _ & _ & _ & _ & _ & Hl & HA3 & _ & HV0 & _ & _ & _ & Hpkg).
  apply exlr_pick_unique in HΘ as ->; [|reflexivity].
  cbn in Hl. injection Hl as <- <-.
  assert (HnR : NRegion RU ∉ expr_names exlr_bU) by by_decide.
  rewrite decide_False in HA3 by done. subst A3.
  assert (HlrA : lrA (ac_A exlv_Ω1) RU RfU exlr_bU = ∅) by (unfold lrA; by rewrite decide_False).
  specialize (HV0 HnR). rewrite HlrA, HV0, exlr_rU in Hpkg.
  split_and!; [done|exact exlr_rU|done|done|by exists D''|by_decide|by_decide|by_decide|].
  intros Hg.
  assert (Hn : NRegion RfU ∉ menv_names exlv_M ++ expr_names (fill CHole exlr_bU) ++ fundecls_names []) by by_decide.
  apply Hn, Hg; [cbn; lia|]. do 3 right. left. exists RfU, Unstarted. split; [reflexivity|by left].
Qed.

(** Strengthening that removes allocation material (structural; the
    examples of [SoCal.Examples.SupportLR] mask nothing in [A]). The unused branch strengthens the body
    [exlr_tbU] off [{R_U}]: its input, its T-Let's intermediate state and
    its output all key [R_U ↦ φ]; the masked tree, valid at [Θ] with no
    [R_U] entry, has [∅] there, strictly smaller, which is the redex's own
    input [A]. *)
Definition exlr_Q7 : gset Region := {[RU]}.
Notation exlr_Q7p := (λ R, R ∈ exlr_Q7).
Definition exlr_tS7 : rtree TLabel := sq_tree exlr_Q7p exlv_Θ exlr_tbU.

Lemma exlr_mask_AU : a_mask exlr_Q7p exlr_AU = ∅.
Proof.
  apply map_eq. intros R. rewrite lookup_empty. pose proof (a_mask_spec exlr_Q7p exlr_AU R) as [H1 H2].
  destruct (decide (R = RU)) as [->|Hne]; [apply H1; unfold exlr_Q7; set_solver|].
  rewrite H2 by (unfold exlr_Q7; set_solver). unfold exlr_AU. by rewrite lookup_insert_ne.
Qed.

Example exlr_strengthen_removes :
  TValid DD [] exlr_tS7 ∧
  tconcl exlr_tS7 = JExp (MkEJ exlv_Θ exlv_G1 (o_mask exlr_Q7p exlr_ΩbU) exlr_bU tT (o_mask exlr_Q7p exlr_ΩbU)) ∧
  exlr_ΘU !! RU = Some P ∧ exlv_Θ !! RU = None ∧
  (* the input and output: R_U ↦ φ removed, the domain strictly smaller *)
  exlr_AU !! RU = Some Unstarted ∧ ac_A (o_mask exlr_Q7p exlr_ΩbU) = ∅ ∧
  dom (ac_A (o_mask exlr_Q7p exlr_ΩbU)) ⊂ dom exlr_AU ∧
  (* the T-Let's intermediate state, rule data of the root *)
  lrule <$> label_at exlr_tbU [] = Some (RLet exlr_ΩbU) ∧ ac_A exlr_ΩbU !! RU = Some Unstarted ∧
  lrule <$> label_at exlr_tS7 [] = Some (RLet (o_mask exlr_Q7p exlr_ΩbU)) ∧
  ac_A (o_mask exlr_Q7p exlr_ΩbU) !! RU = None ∧
  (* the masked input is the redex's own *)
  ac_A (o_mask exlr_Q7p exlr_ΩbU) = ac_A exlv_Ω1.
Proof.
  destruct (lem_strengthen_region_fin DD [] exlr_Q7 exlr_tbU exlr_ΘU exlv_Θ exlv_G1 exlr_ΩbU exlr_bU tT exlr_ΩbU
    exlr_valid_tbU eq_refl) as [Hv Hc].
  - intros R HR. unfold exlr_Q7 in HR. apply elem_of_singleton in HR as ->. by_decide.
  - intros l Hl. cbn in Hl. unfold exlv_Σ in Hl. apply elem_of_singleton in Hl as ->. unfold exlr_Q7. simpl. set_solver.
  - intros R HR. unfold exlr_Q7 in HR. unfold exlr_ΘU. rewrite lookup_insert_ne by set_solver. done.
  - assert (HA : ac_A (o_mask exlr_Q7p exlr_ΩbU) = ∅) by exact exlr_mask_AU.
    split_and!; [exact Hv|exact Hc|reflexivity|reflexivity|reflexivity|exact HA| |reflexivity|reflexivity|reflexivity|
      by rewrite HA|exact HA].
    rewrite HA, dom_empty_L. unfold exlr_AU. rewrite dom_insert_L. set_solver.
Qed.

(** ** 2–5. A used region with a bare [start R], a nested unrelated region,
    a nonempty [𝒱], rooted under [let z = □ in …] with [Q = {R₉}]
    (structural)

    [e_B = letregion R : P in letregion R' : P in
       letloc L^R = start R in let q : P@L^R = MkP L^R in L_b^{R_b}]
    at [Γ = {w ↦ tT}], [A = {R₂ ↦ φ}], under [Examples.PreservationLV]'s
    [E₃ = let z : tT = □ in letloc L₂^{R₂} = start R₂ in let q = MkP L₂^{R₂} in z],
    whose continuation derivation [exlv_tk] is reused. The body leaves the
    constructed [L^R] consumable: [U₂ = {L_b^{R_b}, L^R}]. *)

Notation Rr := (MkRegion 302).
Notation Rn := (MkRegion 303).
Notation Rfr := (MkRegion 304).
Notation Lr := (MkAtom 302).
Notation qB := (MkVar 302).
Notation lR := (MkLoc Lr (MkPos Rr [])).

Definition exlr_eS : Expr :=
  ELetLoc lR (LStart Rr P) (ELet qB (MkLTy P lR) (EData MkP lR []) (EVal (VLoc (lr Lb)))).
Definition exlr_eN : Expr := ELetRegion Rn P exlr_eS.
Definition exlr_eB : Expr := ELetRegion Rr P exlr_eN.

Definition exlr_Θ1 : Theta := <[Rr := P]> exlv_Θ.
Definition exlr_Θ2 : Theta := <[Rn := P]> exlr_Θ1.
Definition exlr_A1 : AEnv := <[Rr := Unstarted]> exlv_A2.
Definition exlr_A2 : AEnv := <[Rn := Unstarted]> exlr_A1.
Definition exlr_AS : AEnv := <[Rr := Started (fam_const DD P Lr)]> exlr_A2.
Definition exlr_AD : AEnv := <[Rr := Started (fam_desc DD P [] Lr (fam_const DD P Lr))]> exlr_AS.
Definition exlr_AN : AEnv := a_remove exlr_AD Rn.
Definition exlr_UD : LocSet := exlv_U ∪ {[lR]}.
Definition exlr_GC : TyCtx := MkTyCtx exlv_Γ3 exlv_Σ (<[lR := LStart Rr P]> ∅).
Definition exlr_GV : TyCtx := MkTyCtx (<[qB := MkLTy P lR]> exlv_Γ3) (exlv_Σ ∪ {[lR]}) (<[lR := LStart Rr P]> ∅).
Definition exlr_ΩS : AlCtx := MkAlCtx exlr_AS {[lR]} exlv_U.
Definition exlr_ΩD : AlCtx := MkAlCtx exlr_AD ∅ exlr_UD.
Definition exlr_ΩN : AlCtx := MkAlCtx exlr_AN ∅ exlr_UD.

Definition exlr_tdB : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exlr_Θ2 exlr_GC exlr_ΩS (EData MkP lR []) (MkLTy P lR) exlr_ΩD).
Definition exlr_tvB : rtree TLabel :=
  leaf RConcLoc (MkEJ exlr_Θ2 exlr_GV exlr_ΩD (EVal (VLoc (lr Lb))) tT exlr_ΩD).
Definition exlr_tlB : rtree TLabel :=
  RNode (MkTLabel (RLet exlr_ΩD) (JExp (MkEJ exlr_Θ2 exlr_GC exlr_ΩS
    (ELet qB (MkLTy P lR) (EData MkP lR []) (EVal (VLoc (lr Lb)))) tT exlr_ΩD))) [exlr_tdB; exlr_tvB].
Definition exlr_tsB : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ exlr_Θ2 exlv_G3 (MkAlCtx exlr_A2 ∅ exlv_U) exlr_eS tT exlr_ΩD))) [exlr_tlB].
Definition exlr_tnB : rtree TLabel :=
  RNode (MkTLabel (RLetRegion exlr_AD exlr_UD) (JExp (MkEJ exlr_Θ1 exlv_G3 (MkAlCtx exlr_A1 ∅ exlv_U) exlr_eN tT exlr_ΩN)))
    [exlr_tsB].
Definition exlr_tB : rtree TLabel :=
  RNode (MkTLabel (RLetRegion exlr_AN exlr_UD) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3 exlr_eB tT exlv_Ω3))) [exlr_tnB].

(** Allocation environments with only unstarted entries. *)
Definition exlr_Unst (A : AEnv) : Prop := ∀ R s, A !! R = Some s → s = Unstarted.

Lemma exlr_Unst_A2 : exlr_Unst exlr_A2.
Proof.
  intros R s H. unfold exlr_A2, exlr_A1 in H.
  apply lookup_insert_Some in H as [[_ <-]|[_ H]]; [done|].
  apply lookup_insert_Some in H as [[_ <-]|[_ H]]; [done|]. by destruct (exlv_AOk_A2 _ _ H) as [_ ->].
Qed.

Lemma exlr_AFresh_atom A L : exlr_Unst A → AFresh (NAtom L) A.
Proof. intros HA (R & s & HR & [H|H]); [discriminate H|]. rewrite (HA _ _ HR) in H. done. Qed.

Lemma exlr_AFresh_region A R : A !! R = None → (∀ R' s, A !! R' = Some s → s = Unstarted) → AFresh (NRegion R) A.
Proof. intros HN HA (R' & s & HR & [[= <-]|H]); [congruence|]. rewrite (HA _ _ HR) in H. done. Qed.

Lemma exlr_desc : a_desc DD exlr_Θ2 exlr_AS Rr [] Lr = Some exlr_AD.
Proof.
  unfold a_desc. change (exlr_Θ2 !! Rr) with (Some P). cbn [mbind option_bind].
  destruct (decide _) as [_|Hn]; [|exfalso; apply Hn; constructor]. unfold exlr_AS. by rewrite lookup_insert.
Qed.

Lemma exlr_valid_tdB : TValid DD [] exlr_tdB.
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
  - set_solver.
  - apply (notin_fieldlinks_other _ _ (LStart Rr P)); [by rewrite lookup_insert|done].
  - intros jj a H1 H2. simpl in *. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. simpl in *. lia.
  - intros _. exists Lr. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. simpl in *. lia.
  - intros tt a Ha. done.
  - rewrite exlr_desc. reflexivity.
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). apply elem_of_singleton in Hx. done.
  - intros x. unfold exlr_UD, exlv_U. set_solver.
Qed.

Lemma exlr_valid_tsB : TValid DD [] exlr_tsB.
Proof.
  unfold exlr_tsB, exlv_G3. apply adequacy_Start. split.
  - simpl. split_and!.
    + reflexivity.
    + obs.
    + reflexivity.
    + split_and!; [fresh_lists|fresh_lists|fresh_lists|apply exlr_AFresh_atom, exlr_Unst_A2|fresh_lists|fresh_lists].
    + set_solver.
    + discriminate.
  - eexists. split_and!; [done| |].
    + unfold exlr_tlB, exlr_GC. apply adequacy_Let. eexists _, _.
      split_and!; [done|exact exlr_valid_tdB|unfold exlr_tvB, exlr_GV; exlv_loc|eprem|eprem].
    + simpl. split_and!; try done; try reflexivity.
      intros x. split.
      * intros Hx. apply elem_of_singleton in Hx as ->. right. exists []. split; [|reflexivity].
        exists P. split; [reflexivity|constructor].
      * intros [Hx|(π & (τR & HR & Hp) & ->)]; [set_solver|]. injection HR as <-. apply paths_P in Hp as ->. set_solver.
Qed.

Lemma exlr_UD_root R x : x ∈ exlr_UD → pos_region (loc_pos x) = R → pos_path (loc_pos x) = [].
Proof. unfold exlr_UD, exlv_U. intros Hx _. set_unfold in Hx. by destruct Hx as [->| ->]. Qed.

Lemma exlr_UD_regions x : x ∈ exlr_UD → pos_region (loc_pos x) = Rb ∨ pos_region (loc_pos x) = Rr.
Proof. unfold exlr_UD, exlv_U. intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [by left|by right]. Qed.

Lemma exlr_valid_tnB : TValid DD [] exlr_tnB.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exlv_G3].
      split_and!; [fresh_lists|fresh_lists|fresh_lists| |fresh_lists|fresh_lists].
      apply exlr_AFresh_region; [reflexivity|]. intros R s H. apply (exlr_Unst_A2 R s). unfold exlr_A2.
      rewrite lookup_insert_ne; [done|]. intros <-. assert (HN : exlr_A1 !! Rn = None) by reflexivity. congruence.
    + discriminate.
    + set_solver.
    + apply exlr_UD_root.
    + done.
    + apply set_eq. intros x. rewrite elem_of_filter. split; [|tauto]. intros Hx. split; [|done].
      destruct (exlr_UD_regions x Hx) as [-> | ->]; discriminate.
  - exists exlr_tsB. split_and!; [done|exact exlr_valid_tsB|]. simpl. split_and!; try done.
Qed.

Lemma exlr_AN_remove : a_remove exlr_AN Rr = exlv_A2.
Proof.
  unfold exlr_AN, a_remove, exlr_AD, exlr_AS, exlr_A2, exlr_A1. apply map_eq. intros R.
  destruct (decide (R = Rr)) as [->|H1]; [rewrite lookup_delete; reflexivity|].
  rewrite lookup_delete_ne by congruence. destruct (decide (R = Rn)) as [->|H2]; [rewrite lookup_delete; reflexivity|].
  rewrite lookup_delete_ne, !lookup_insert_ne by congruence. done.
Qed.

Lemma exlr_valid_tB : TValid DD [] exlr_tB.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exlv_G3 exlv_Ω3].
      split_and!; [fresh_lists|fresh_lists|fresh_lists| |fresh_lists|fresh_lists].
      apply exlr_AFresh_region; [reflexivity|]. intros R s H. by destruct (exlv_AOk_A2 _ _ H) as [_ ->].
    + discriminate.
    + set_solver.
    + apply exlr_UD_root.
    + rewrite exlr_AN_remove. done.
    + apply set_eq. intros x. rewrite elem_of_filter. unfold exlr_UD, exlv_U. set_unfold. split.
      * intros ->. split; [discriminate|by left].
      * intros [Hr [->| ->]]; [done|]. by exfalso.
  - exists exlr_tnB. split_and!; [done|exact exlr_valid_tnB|]. simpl. split_and!; try done.
Qed.

Lemma exlr_adq_eB : ExprAdq DD exlv_Θ exlr_eB.
Proof.
  assert (HP : ∀ Θ l, Θ !! pos_region (loc_pos l) = Some P → LocAdq DD Θ l)
    by (intros Θ l H; exists P; split; [done|exact exlv_declared_P]).
  assert (HT : ∀ Θ l, Θ !! pos_region (loc_pos l) = Some Tree → LocAdq DD Θ l)
    by (intros Θ l H; exists Tree; split; [done|exact exlv_declared_Tree]).
  cbn. split_and!; [reflexivity|exact exlv_declared_P|reflexivity|exact exlv_declared_P|apply HP; reflexivity|
    reflexivity|exact exlv_declared_P| | |apply Forall_nil_2|apply HT; reflexivity].
  - split; [apply HP; reflexivity|]. exists P. split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity].
  - apply HP; reflexivity.
Qed.

(** The whole expression, its derivation, and the rooted data. *)
Definition exlr_troot : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω3) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (fill exlv_E3 exlr_eB) tT exlv_Ωd)))
    [exlr_tB; exlv_tk].

Lemma exlr_fill : fill exlv_E3 exlr_eB = ELet exlv_z tT exlr_eB exlv_k3.
Proof. reflexivity. Qed.

Lemma exlr_valid_troot : TValid DD [] exlr_troot.
Proof.
  unfold exlr_troot, exlv_G3. rewrite exlr_fill. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exlr_valid_tB|exact exlv_valid_tk|eprem|eprem].
Qed.

Definition exlr_Droot : rtree TLabel := rq_tree exlv_Q exlr_troot.
Definition exlr_D0 : rtree TLabel := rq_tree exlv_Q exlr_tB.

Lemma exlr_drop9 A : A !! exlv_R9 = None → a_drop exlv_Q A = A.
Proof.
  intros H. apply map_eq. intros R. rewrite a_drop_lookup. destruct (decide (R ∈ exlv_Q)) as [HR|]; [|done].
  unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. by rewrite H.
Qed.

Lemma exlr_rs_tB : rs_tree exlv_Q exlr_tB = exlr_tB.
Proof.
  unfold exlr_tB, exlr_tnB, exlr_tsB, exlr_tlB, exlr_tdB, exlr_tvB, leaf.
  repeat (rewrite !rs_tree_node; cbn [fmap list_fmap]).
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al, exlr_ΩS, exlr_ΩD, exlr_ΩN, exlv_Ω3. cbn [ac_A ac_N ac_U].
  repeat (rewrite exlr_drop9 by reflexivity). reflexivity.
Qed.

Lemma exlr_subj_tB : SubjAvoid exlv_Q (tconcl exlr_tB).
Proof. intros R HR Hin. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. revert Hin. by_decide. Qed.

Lemma exlr_subj_root : SubjAvoid exlv_Q (tconcl exlr_troot).
Proof. intros R HR Hin. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. revert Hin. by_decide. Qed.

Lemma exlr_valid_D0 : TValid DD [] exlr_D0.
Proof. apply TValid_rq; [exact exlr_valid_tB|exact exlr_subj_tB]. Qed.

Lemma exlr_valid_Droot : TValid DD [] exlr_Droot.
Proof. apply TValid_rq; [exact exlr_valid_troot|exact exlr_subj_root]. Qed.

Lemma exlr_inert : InertJ exlv_R9 (tconcl exlr_D0).
Proof.
  cbn [exlr_D0 tconcl rq_tree tmap rlabel rq_lab lconcl exlr_tB rq_judg InertJ]. unfold AlInert, CtxInert, rq_al.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region exlv_G3 exlv_Ω3 tT]. split_and!.
  - apply a_restore_new; [by apply lookup_singleton_ne|set_solver].
  - intros l Hl. set_solver.
  - intros l Hl. unfold exlv_U in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - by_decide.
  - intros x s Hx. unfold exlv_Γ3 in Hx. apply lookup_singleton_Some in Hx as [_ <-]. discriminate.
  - intros l Hl. unfold exlv_Σ in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - intros k le Hk. by rewrite lookup_empty in Hk.
  - discriminate.
Qed.

Lemma exlr_restriction : InertRestriction DD [] exlv_Q exlv_M exlr_tB exlr_D0.
Proof.
  split_and!.
  - exact exlr_valid_D0.
  - by eexists.
  - intros R HR. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->. split; [exact exlr_inert|apply exlv_unresolved].
  - unfold exlr_D0. rewrite rs_rq_tree, exlr_rs_tB. apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exlr_root_j :
  ∃ j, tconcl exlr_Droot = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
  intros l Hl. cbn in Hl. unfold exlv_U in Hl. set_unfold in Hl. by destruct Hl as [->| ->].
Qed.

Lemma exlr_rooted : RootedAt DD [] bN exlv_M exlr_tB exlr_Droot exlr_D0 exlv_Q [0].
Proof.
  split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold exlr_Droot, exlr_D0. rewrite subtree_at_rq. reflexivity.
  - exact exlr_restriction.
  - exact exlr_root_j.
Qed.

Lemma exlr_cc_troot : ClauseComplete exlr_troot.
Proof.
  unfold exlr_troot, exlr_tB, exlr_tnB, exlr_tsB, exlr_tlB, exlr_tdB, exlr_tvB, exlv_tk, exlv_tdata, leaf. exlv_cc_tac.
Qed.

Theorem exlr_hypsB :
  PresHyps DD [] bN exlv_Θ exlv_S exlv_M exlv_E3 exlr_tB exlr_Droot exlr_D0 exlv_Q [0]
    exlv_G3 exlv_Ω3 exlr_eB tT exlv_Ω3 ∅ exlv_Utgt.
Proof.
  constructor.
  - reflexivity.
  - exact exlr_valid_tB.
  - apply exlv_wfinv; [apply exlv_ΓOk_one|exact exlv_AOk_A2|exact exlr_adq_eB].
  - split; [set_solver|]. intros l Hl. unfold exlv_Utgt, exlv_U in Hl. set_unfold in Hl. by destruct Hl as [->| ->].
  - apply exlv_grounded; [apply exlv_ΓOk_one|exact exlv_AOk_A2|intros _; by_decide].
  - intros z s Hz. cbn in Hz. unfold exlv_Γ3 in Hz. apply lookup_singleton_Some in Hz as [_ <-]. unfold exlv_Σ. set_solver.
  - sb_ok.
  - exact exlr_rooted.
  - exact exlr_valid_Droot.
  - eexists _, _, _, _. split; [reflexivity|]. apply exlv_sort_restore, exlv_aofsort, exlv_AOk_A2.
  - apply ClauseComplete_rq, exlr_cc_troot.
  - exact exlv_mwf.
Qed.

(** The step: [R_f = RfR] is fresh for the state, the whole expression
    and [dom Θ]. *)
Lemma exlr_freshB : FreshForTransition exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB [] (NRegion Rfr).
Proof. split; [fresh_lists|]. intros R [= <-]. apply not_elem_of_dom. reflexivity. Qed.

Lemma exlr_stepB :
  BasicStep DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB (<[Rfr := P]> exlv_Θ) exlv_S exlv_M (region_rename Rr Rfr exlr_eN).
Proof. apply D_LetRegion, exlr_freshB. Qed.

Notation lRf := (MkLoc Lr (MkPos Rfr [])).

(** The exact reduct: the nested binder [R'] kept, [start R_f]. *)
Definition exlr_rB : Expr :=
  ELetRegion Rn P (ELetLoc lRf (LStart Rfr P) (ELet qB (MkLTy P lRf) (EData MkP lRf []) (EVal (VLoc (lr Lb))))).
Definition exlr_Θ'' : Theta := <[Rfr := P]> exlv_Θ.

Lemma exlr_rB_lex : region_rename Rr Rfr exlr_eN = exlr_rB.
Proof. reflexivity. Qed.

Lemma exlr_rB_text : rg_expr (rrepl Rr Rfr) exlr_eN = exlr_rB.
Proof. reflexivity. Qed.

Lemma exlr_V : lr_V Rr Rfr exlr_UD = {[lRf]}.
Proof.
  apply set_eq. intros x. rewrite elem_of_lr_V, elem_of_singleton. split.
  - intros (y & Hy & HyR & ->). unfold exlr_UD, exlv_U in Hy. set_unfold in Hy.
    destruct Hy as [->| ->]; [discriminate HyR|reflexivity].
  - intros ->. exists lR. split_and!; [unfold exlr_UD; set_solver|reflexivity|reflexivity].
Qed.

(** Items 2–4. [R] occurs in the body, so [A'' = A[R_f ↦ φ]]; the reduct
    is [start R_f], lexically and textually, under the kept nested binder
    [R']; [U₂ = {L_b^{R_b}, L^R}] gives [𝒱 = {L^{R_f}}], and the reduct's
    output [U] is [U_oρ ∪ 𝒱 = {L_b^{R_b}, L^{R_f}}]; [A''' = A₂ρ] keys [R_f]
    with [A₂]'s [R] entry and has no [R] entry. The reduct derivation's
    inner node (the nested [letregion]'s body) stands at [Θ''[R' ↦ P]],
    which contains [R_f] and differs from [Θ'' = Θ[R_f ↦ P]]; the source's
    inner node stands at [Θ[R ↦ P][R' ↦ P]], which has [R] and not [R_f]. *)
Theorem exlr_used :
  region_rename Rr Rfr exlr_eN = exlr_rB ∧ rg_expr (rrepl Rr Rfr) exlr_eN = exlr_rB ∧
  NRegion Rr ∉ expr_names exlr_rB ∧ NRegion Rfr ∈ expr_names exlr_rB ∧
  lrA (ac_A exlv_Ω3) Rr Rfr exlr_eN = <[Rfr := Unstarted]> exlv_A2 ∧
  lr_V Rr Rfr exlr_UD = {[lRf]} ∧ lRf ∉ ac_U exlv_Ω3 ∧
  ∃ A3 D'',
    A3 = rg_aenv (rrepl Rr Rfr) exlr_AN ∧ A3 !! Rr = None ∧ A3 !! Rfr = exlr_AN !! Rr ∧ is_Some (A3 !! Rfr) ∧
    exlv_A2 !! Rfr = None ∧
    ReductPackageAt DD [] bN exlr_tB (MkEJ exlv_Θ exlv_G3 exlv_Ω3 exlr_eB tT exlv_Ω3) ∅ exlv_Utgt exlv_S exlv_M
      exlr_Θ'' exlv_S exlv_M exlr_rB exlv_E3 CHole (lr_sd Rr Rfr) exlv_Σ ∅ (<[Rfr := Unstarted]> exlv_A2) ∅ exlv_U A3
      {[lRf]} D'' ∧
    tconcl D'' = JExp (MkEJ exlr_Θ'' exlv_G3 (MkAlCtx (<[Rfr := Unstarted]> exlv_A2) ∅ exlv_U) exlr_rB tT
      (MkAlCtx A3 ∅ (exlv_U ∪ {[lRf]}))) ∧
    (∃ k j, subtree_at D'' [0] = Some k ∧ tconcl k = JExp j ∧ ej_theta j = <[Rn := P]> exlr_Θ'' ∧
       ej_theta j ≠ exlr_Θ'' ∧ ej_theta j !! Rfr = Some P ∧ ej_theta j !! Rr = None) ∧
    exlr_Θ2 !! Rfr = None ∧ exlr_Θ2 !! Rr = Some P ∧ exlr_Θ2 !! Rn = Some P.
Proof.
  destruct (lem_preservation_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlr_hypsB exlr_stepB)
    as (Rf & A2 & U2 & A3 & D'' & _ & HΘ & _ & _ & _ & _ & _ & Hl & HA3 & _ & _ & _ & _ & _ & Hpkg).
  apply exlr_pick_unique in HΘ as ->; [|reflexivity].
  cbn in Hl. injection Hl as <- <-.
  assert (HRe : NRegion Rr ∈ expr_names exlr_eN) by by_decide.
  rewrite decide_True in HA3 by done.
  assert (HlrA : lrA (ac_A exlv_Ω3) Rr Rfr exlr_eN = <[Rfr := Unstarted]> exlv_A2) by (unfold lrA; by rewrite decide_True).
  rewrite HlrA, exlr_V, exlr_rB_lex in Hpkg.
  assert (Ht : rg_lty (rrepl Rr Rfr) tT = tT) by (apply rg_lty_fix; by_decide).
  assert (HN : rg_locset (rrepl Rr Rfr) ∅ = ∅) by (apply rg_locset_fix; by_decide).
  assert (HU : rg_locset (rrepl Rr Rfr) exlv_U = exlv_U) by (apply rg_locset_fix; by_decide).
  pose proof Hpkg as (_ & _ & HvD & HcD & _).
  assert (HcD' : tconcl D'' = JExp (MkEJ exlr_Θ'' exlv_G3 (MkAlCtx (<[Rfr := Unstarted]> exlv_A2) ∅ exlv_U) exlr_rB tT
      (MkAlCtx A3 ∅ (exlv_U ∪ {[lRf]})))).
  { rewrite HcD. cbn [sd_ren lr_sd lr_ren rn_locset rn_lty ac_N ac_U exlv_Ω3 ej_t ej_out]. rewrite Ht, HN, HU. reflexivity. }
  assert (HAN : exlr_AN !! Rfr = None) by reflexivity.
  assert (HA3' : A3 = rg_aenv (rswp Rr Rfr) exlr_AN) by (rewrite HA3; by apply rg_aenv_swp).
  split_and!; [exact exlr_rB_lex|exact exlr_rB_text|by_decide|by_decide|exact HlrA|exact exlr_V| |].
  { cbn. unfold exlv_U. rewrite elem_of_singleton. discriminate. }
  exists A3, D''. split_and!.
  - exact HA3.
  - rewrite HA3', rg_aenv_swp_R. exact HAN.
  - rewrite HA3'. apply rg_aenv_swp_Rf.
  - rewrite HA3', rg_aenv_swp_Rf. eexists. reflexivity.
  - reflexivity.
  - exact Hpkg.
  - exact HcD'.
  - destruct (lr_inversion DD [] D'' _ _ _ _ _ Rn P _ _ _ _ _ HvD HcD')
      as (A2' & U2' & k & Ab & Ob & -> & Hvk & Hck & _).
    exists k, (MkEJ (<[Rn := P]> exlr_Θ'') exlv_G3 (MkAlCtx Ab ∅ exlv_U)
      (ELetLoc lRf (LStart Rfr P) (ELet qB (MkLTy P lRf) (EData MkP lRf []) (EVal (VLoc (lr Lb))))) tT Ob).
    split_and!; [reflexivity|exact Hck|reflexivity| |reflexivity|reflexivity].
    intros H. cbn [ej_theta] in H. apply (f_equal (lookup Rn)) in H. rewrite lookup_insert in H.
    assert (HΘn : exlr_Θ'' !! Rn = None) by reflexivity. congruence.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Item 5. The same step as a general rooted instance, read through
    [PresHyps] directly (no [CfgWF]): [Q = {R₉}] nonempty, [R₉] restored at
    the root's input and absent from D_step's; [E_out = let z = □ in …]; the
    target pair is the root's own outputs, whose [U] holds [L₂^{R₂}], not in
    D_step's own output [U]. The package's containment clause holds at the
    whole context-filled reduct, with [A'' = A[R_f ↦ φ]]. *)
Theorem exlr_rooted_general :
  exlv_Q ≠ ∅ ∧ exlv_E3 ≠ CHole ∧ exlv_A2 !! exlv_R9 = None ∧ ac_A (rq_al exlv_Q exlv_Ω3) !! exlv_R9 = Some Unstarted ∧
  tconcl exlr_Droot = JExp (MkEJ exlv_Θ exlv_G3 (rq_al exlv_Q exlv_Ω3) (fill exlv_E3 exlr_eB) tT (rq_al exlv_Q exlv_Ωd)) ∧
  exlv_l2 ∈ exlv_Utgt ∧ exlv_l2 ∉ ac_U exlv_Ω3 ∧
  PresHyps DD [] bN exlv_Θ exlv_S exlv_M exlv_E3 exlr_tB exlr_Droot exlr_D0 exlv_Q [0]
    exlv_G3 exlv_Ω3 exlr_eB tT exlv_Ω3 ∅ exlv_Utgt ∧
  BasicStep DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB exlr_Θ'' exlv_S exlv_M exlr_rB ∧
  Grounded exlv_G3 (MkAlCtx (<[Rfr := Unstarted]> exlv_A2) ∅ exlv_U) exlv_M (fill exlv_E3 exlr_rB) [].
Proof.
  destruct exlr_used as (_ & _ & _ & _ & _ & _ & _ & A3 & D'' & _ & _ & _ & _ & _ & Hpkg & _).
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & Hgr & _).
  split_and!.
  - unfold exlv_Q. apply non_empty_singleton_L.
  - discriminate.
  - by apply lookup_singleton_ne.
  - apply a_restore_new; [by apply lookup_singleton_ne|set_solver].
  - reflexivity.
  - unfold exlv_Utgt. set_solver.
  - unfold exlv_Ω3, exlv_U. cbn. rewrite elem_of_singleton. discriminate.
  - exact exlr_hypsB.
  - rewrite <-exlr_rB_lex. exact exlr_stepB.
  - exact Hgr.
Qed.

(** ** 6. Freshness against a region occurring only in the surrounding
    context (structural, at the step relation)

    [E₆ = let z : tT = □ in letregion R₇ : P in z] around [e_U]. [R₇] is
    not in [dom Θ], [S], [M] or [e_U], but occurs in [E₆]: it is no
    [FreshForTransition] pick, and no D-LetRegion step of [E₆[e_U]] adds
    it. [R_f = RfU] is fresh, and the step adding it exists. At example B's
    typed context [E₃], [R₂] occurs in [E₃] and not in [e_B]: freshness
    against the whole expression already excludes it. *)

Notation R7 := (MkRegion 305).
Definition exlr_E6 : Ctx := CLet exlv_z tT CHole (ELetRegion R7 P (EVal (VVar exlv_z))).

Theorem exlr_context_fresh :
  NRegion R7 ∉ expr_names exlr_eU ∧ NRegion R7 ∈ expr_names (fill exlr_E6 exlr_eU) ∧ exlv_Θ !! R7 = None ∧
  NRegion R7 ∉ store_names exlv_S ∧ NRegion R7 ∉ menv_names exlv_M ∧
  ¬ FreshForTransition exlv_Θ exlv_S exlv_M exlr_E6 exlr_eU [] (NRegion R7) ∧
  (∀ Θ' S' M' r', BasicStep DD [] exlv_Θ exlv_S exlv_M exlr_E6 exlr_eU Θ' S' M' r' → Θ' ≠ <[R7 := P]> exlv_Θ) ∧
  FreshForTransition exlv_Θ exlv_S exlv_M exlr_E6 exlr_eU [] (NRegion RfU) ∧
  BasicStep DD [] exlv_Θ exlv_S exlv_M exlr_E6 exlr_eU (<[RfU := P]> exlv_Θ) exlv_S exlv_M exlr_bU ∧
  (* the typed context of example B *)
  NRegion exlv_R2 ∉ expr_names exlr_eB ∧ NRegion exlv_R2 ∈ expr_names (fill exlv_E3 exlr_eB) ∧
  ¬ Fresh (NRegion exlv_R2) (transition_names exlv_S exlv_M (fill exlv_E3 exlr_eB) []).
Proof.
  assert (Hnf : ¬ FreshForTransition exlv_Θ exlv_S exlv_M exlr_E6 exlr_eU [] (NRegion R7)).
  { intros [Hf _]. revert Hf. unfold Fresh. by_decide. }
  assert (Hf : FreshForTransition exlv_Θ exlv_S exlv_M exlr_E6 exlr_eU [] (NRegion RfU)).
  { split; [fresh_lists|]. intros R [= <-]. apply not_elem_of_dom. reflexivity. }
  split_and!; [by_decide|by_decide|reflexivity|by_decide|by_decide|exact Hnf| |exact Hf| |by_decide|by_decide|].
  - intros Θ' S' M' r' Hst ->. unfold exlr_eU in Hst.
    destruct (LetRegionStepOf_step DD [] exlv_Θ exlv_S exlv_M exlr_E6 RU P exlr_bU _ _ _ _ Hst) as (Rf & HfR & HΘ & _).
    apply exlr_pick_unique in HΘ as ->; [exact (Hnf HfR)|reflexivity].
  - rewrite <-exlr_rU. by apply D_LetRegion.
  - unfold Fresh. by_decide.
Qed.
