(** * lem:call-disjoint at a call at a nonempty prefix, and reconstruction: examples

    [Examples.ResultRoot]'s [h : P@L_x^{R_x} → Tree@L^R], called as
    [h [L_o^{R_o.(MkBox,2)}; L_o^{R_o.(MkBox,1)}] (L_o^{R_o.(MkBox,2)})] — the
    output at the nonempty prefix [(MkBox,1)] of [R_o : Box], the argument
    on the same atom and region at the other field — inside a [MkBox]
    builder, the derivation [tE] of
    [let b : Tree@L_o^{R_o.(MkBox,1)} = h […] (…) in
     letloc L₁^{R_o} = advanceField(L_o^{R_o}, MkBox, 1, Tree@L_o^{R_o.(MkBox,1)}) in
     letloc L₂^{R_o} = advanceField(L₁^{R_o}, MkBox, 2, P@L_o^{R_o.(MkBox,2)}) in
     MkBox L_o^{R_o} [b; L_o^{R_o.(MkBox,2)}]]
    at input [U = {L_o^{R_o.(MkBox,2)}}], ending at [U = {L_o^{R_o}}] — the
    empty path.
    - [ex_call_disjoint_prefix]: lem:call-disjoint at the call's actual
      node ([[0]]): the call's proper output-family member
      [L_o^{R_o.(MkBox,1).(Node,1)}] is not in its input [U] — derived from
      [tE], not checked against the set.
    - [ex_reconstruct_enclosed]: [reconstruct_dapp_enclosed] at the D-App
      step of [E[h […] (…)]], [E = let b = [] in …] ([step_B]): the reduct
      typed at the caller's [Γ], [Σ], [C] and [U], the output-family
      exclusion derived from [tE] (no exclusion, consumption-disjointness
      or census hypothesis supplied).
    The configuration-level corollary [reconstruct_dapp_cfg_disjoint] is not
    run here: it needs a whole configuration witness ([CfgWFAt]: store,
    location map, invariant), which no example builds at a call. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage Results.SimSubst Results.ArgStage Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus Flow Results.Flow Results.Nursery Results.ClaimFlow
  Results.CEnv Results.CallDisjoint Results.DAppDisjoint
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.ResultRoot.

Notation lp := (MkLoc Lo (MkPos Ro [κB2])).
Notation lo0 := (MkLoc Lo (MkPos Ro [])).
Notation L1b := (MkAtom 104).
Notation L2b := (MkAtom 105).
Notation l1b := (MkLoc L1b (MkPos Ro [])).
Notation l2b := (MkLoc L2b (MkPos Ro [])).
Notation vb := (MkVar 106).

(** ** The builder *)

Definition AB : AEnv := {[Ro := Started (fam_const DD Box Lo)]}.
Definition NB : LocSet := {[lo0; lout; loutN]}.
Definition UB : LocSet := {[lp]}.
Definition ΣB : LocSet := {[lp]}.
Definition ΩB : AlCtx := MkAlCtx AB NB UB.
Definition main2 : Expr := EApp vh [lp; lout] [VLoc lp].
Definition Nm : LocSet := {[lo0]}.
Definition Um : LocSet := UB ∪ {[lout]}.
Definition Ωm : AlCtx := MkAlCtx AB Nm Um.
Definition ΓB1 : TEnv := <[vb := MkLTy Tree lout]> ∅.
Definition ΣB1 : LocSet := ΣB ∪ {[lout]}.
Definition CB1 : CEnv := <[l1b := LAdvField lo0 MkBox 1 (MkLTy Tree lout)]> ∅.
Definition CB2 : CEnv := <[l2b := LAdvField l1b MkBox 2 (MkLTy P lp)]> CB1.
Definition AB1 : AEnv := {[Ro := Started (fam_point (fam_const DD Box Lo) [] L1b)]}.
Definition AB2 : AEnv := {[Ro := Started (fam_point (fam_point (fam_const DD Box Lo) [] L1b) [] L2b)]}.
Definition NB1 : LocSet := Nm ∪ {[l1b]}.
Definition NB2 : LocSet := NB1 ∪ {[l2b]}.
Definition Ω1F : AlCtx := MkAlCtx AB1 NB1 Um.
Definition Ω2F : AlCtx := MkAlCtx AB2 NB2 Um.
Definition ΩfE : AlCtx := MkAlCtx AB ∅ {[lo0]}.
Definition tBox : LTy := MkLTy Box lo0.

Definition eBox : Expr := EData MkBox lo0 [VVar vb; VLoc lp].
Definition eF2 : Expr := ELetLoc l2b (LAdvField l1b MkBox 2 (MkLTy P lp)) eBox.
Definition eF1 : Expr := ELetLoc l1b (LAdvField lo0 MkBox 1 (MkLTy Tree lout)) eF2.
Definition E_B : Ctx := CLet vb (MkLTy Tree lout) CHole eF1.
Definition eE : Expr := fill E_B main2.

Definition tapp_B : rtree TLabel :=
  RNode (MkTLabel (RApp ts_h [vx] e1) (JExp (MkEJ Θh (MkTyCtx ∅ ΣB ∅) ΩB main2 (MkLTy Tree lout) Ωm)))
    [leaf RConcLoc (MkEJ Θh (MkTyCtx ∅ ΣB ∅) ΩB (EVal (VLoc lp)) (MkLTy P lp) ΩB)].

Definition jB (v : Val) (t : LTy) : EJ := MkEJ Θh (MkTyCtx ΓB1 ΣB1 CB2) Ω2F (EVal v) t Ω2F.
Definition tBoxN : rtree TLabel :=
  RNode (MkTLabel (RData [Tree; P] [L1b; L2b] []) (JExp (MkEJ Θh (MkTyCtx ΓB1 ΣB1 CB2) Ω2F eBox tBox ΩfE)))
    [leaf RVar (jB (VVar vb) (MkLTy Tree lout)); leaf RConcLoc (jB (VLoc lp) (MkLTy P lp))].
Definition tF2 : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ΓB1 ΣB1 CB1) Ω1F eF2 tBox ΩfE))) [tBoxN].
Definition tF1 : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θh (MkTyCtx ΓB1 ΣB1 ∅) Ωm eF1 tBox ΩfE))) [tF2].
Definition tE : rtree TLabel := RNode (MkTLabel (RLet Ωm) (JExp (MkEJ Θh (MkTyCtx ∅ ΣB ∅) ΩB eE tBox ΩfE))) [tapp_B; tF1].

Lemma InCtors_Box_MkBox : InCtors DD Box MkBox [Tree; P].
Proof. by_decide. Qed.

Lemma paths_Box π : PathOf DD Box π ↔ π = [] ∨ π = [κB1] ∨ π = [κB1; κN1] ∨ π = [κB2].
Proof. rewrite <-(paths_of_spec _ _ DD_wf). change (paths_of DD Box) with [[]; [κB1]; [κB1; κN1]; [κB2]]. set_solver. Qed.

Ltac unfold_B := unfold ΓB1, ΣB1, ΣB, CB1, CB2, Nm, NB1, NB2, NB, Um, UB in *.
Ltac fresh_set_B := apply Fresh_locset_iff; intros ?x ?Hx; unfold_B; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv_B := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold_B; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac fresh_cenv_B := apply Fresh_cenv_iff; intros ?l ?le ?Hx; unfold_B; map_cases Hx; (split; by_decide).

(** *** The call *)

Lemma cons_B : ∀ i k qi qk li lk, sch_quant ts_h !! i = Some qi → sch_quant ts_h !! k = Some qk →
  [lp; lout] !! i = Some li → [lp; lout] !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk.
Proof. intros [|[|i]] [|[|k]] qi qk li lk Hi Hk Hli Hlk Hr; simpl in *; simplify_eq; done. Qed.

Lemma valid_tapp_B : TValid DD FDh tapp_B.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply lookup_h.
    + apply form_h.
    + done.
    + done.
    + apply cons_B.
    + done.
    + done.
    + tyat.
    + unfold NB. set_solver.
    + by apply notin_fieldlinks_none.
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * by apply notin_fieldlinks_none.
      * intros (l1 & le & Hl1 & _). done.
      * intros Lx' Hin. unfold NB in Hin. set_unfold in Hin. repeat destruct Hin as [Hin|Hin]; simplify_eq; done.
    + reflexivity.
    + intros x. unfold NB, Nm. split.
      * intros ->%elem_of_singleton. split; [set_solver|]. intros (π'' & Hp & Heq). injection Heq as Heq.
        apply (f_equal length) in Heq. simpl in Heq. lia.
      * intros (Hx & Hn). set_unfold in Hx. repeat destruct Hx as [Hx|Hx]; subst x;
          [set_solver|exfalso; apply Hn; exists []; split; [constructor|done]|exfalso; apply Hn; exists [κN1]; split; [apply PathOf_Tree_N1|done]].
    + done.
  - done.
  - intros [|i] v k Hv Hk; simpl in *; simplify_eq. split.
    + apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold ΣB; set_solver|tyat|reflexivity].
    + exists (MkLTy P lx), lp. split_and!; [done|done|]. eprem.
Qed.

(** *** The constructor *)

Lemma valid_tBoxN : TValid DD FDh tBoxN.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [Tree; P] Box) with 2. simpl. split_and!.
    + done.
    + apply InCtors_Box_MkBox.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia.
      * exists L1b, Lo, Tree. split_and!; reflexivity.
      * exists L2b, L1b, P. split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + unfold NB2, NB1, Nm. set_solver.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia; injection Ha as <-;
        unfold NB2, NB1; set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x Hx. unfold NB2, NB1, Nm in Hx. set_unfold in Hx. by repeat destruct Hx as [Hx|Hx]; subst x.
    + intros H. lia.
    + intros _. exists L2b. split_and!; [done|obs|unfold NB2; set_solver].
    + intros jj H1 H2. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia; unfold Um, UB; set_solver.
    + intros tt a Ha. done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|].
      destruct (decide (π = [])) as [->|]; [constructor|]. by apply const_support in Hf.
    + intros x. split; [set_solver|]. intros (Hx & Hne & Hn & _). unfold NB2, NB1, Nm in Hx.
      set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [done|exfalso; by apply (Hn L1b); [left|]|exfalso; by apply (Hn L2b); [right; left|]].
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & Hn)| ->]; [|set_solver]. exfalso. unfold Um, UB in Hx. set_unfold in Hx.
        destruct Hx as [->| ->]; [exact (Hj 2 ltac:(lia) ltac:(lia) eq_refl)|exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl)].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [Tree; P] (lty_ty tBox) = 2) by reflexivity. rewrite Hm.
    destruct i as [|[|i]]; simpl in Hv, Hk; simplify_eq.
    + split_and!.
      * apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold ΣB1, ΣB; set_solver|tyat|reflexivity].
      * intros _. exists Tree. split; [done|]. eprem.
      * intros ?; lia.
    + split_and!.
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold ΣB1, ΣB; set_solver|tyat|reflexivity].
      * intros _. exists P. split; [done|]. eprem.
      * intros ?; lia.
Qed.

(** *** The two field links *)

Lemma fresh_F2 : FreshCtx (NAtom L2b) (MkTyCtx ΓB1 ΣB1 CB1) Ω1F.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U Ω1F].
  split_and!; [fresh_tenv_B|fresh_set_B|fresh_cenv_B| |fresh_set_B|fresh_set_B].
  apply AFresh_atom. intros R f π L' HA Hf. unfold AB1 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
  unfold fam_point in Hf. destruct (decide (π = [])); [by injection Hf as <-|]. apply fam_const_Some in Hf as [-> _]. done.
Qed.

Lemma fresh_F1 : FreshCtx (NAtom L1b) (MkTyCtx ΓB1 ΣB1 ∅) Ωm.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U Ωm].
  split_and!; [fresh_tenv_B|fresh_set_B|unfold Fresh; by_decide|by apply AFresh_atom_const|fresh_set_B|fresh_set_B].
Qed.

Lemma valid_tF2 : TValid DD FDh tF2.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold NB1. set_solver.
    + unfold ΣB1, ΣB. set_solver.
    + unfold Um, UB. set_solver.
    + apply tof_MkBox_2.
    + split_and!; [lia|done|]. exists [Lo; L1b]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists L1b, Lo, Tree. split_and!; [done|done|apply tof_MkBox_1|reflexivity].
    + apply fresh_F2.
    + set_solver.
    + done.
  - exists tBoxN. split_and!; [done|apply valid_tBoxN|]. simpl. split_and!; try done.
Qed.

Lemma valid_tF1 : TValid DD FDh tF1.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + unfold Nm. set_solver.
    + unfold ΣB1, ΣB. set_solver.
    + unfold Um, UB. set_solver.
    + apply tof_MkBox_1.
    + by apply FieldChain_one.
    + apply fresh_F1.
    + set_solver.
    + done.
  - exists tF2. split_and!; [done|apply valid_tF2|]. simpl. split_and!; try done.
Qed.

Lemma valid_tE : TValid DD FDh tE.
Proof. apply adequacy_Let. exists tapp_B, tF1. split_and!; [done|apply valid_tapp_B|apply valid_tF1|eprem|eprem]. Qed.

Lemma cc_tE : ClauseComplete tE.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tE)
    by (unfold tE, tapp_B, tF1, tF2, tBoxN, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

(** ** lem:call-disjoint at the call *)

Example ex_call_disjoint_prefix :
  TValid DD FDh tE ∧ ClauseComplete tE ∧ (∀ y, y ∈ ac_U ΩfE → pos_path (loc_pos y) = []) ∧
  subtree_at tE [0] = Some tapp_B ∧ pos_path (loc_pos lout) = [κB1] ∧
  pos_region (loc_pos lp) = pos_region (loc_pos lout) ∧
  loutN ∉ UB.
Proof.
  assert (Hout : ∀ y, y ∈ ac_U ΩfE → pos_path (loc_pos y) = []) by (intros y Hy; unfold ΩfE in Hy; simpl in Hy; apply elem_of_singleton in Hy as ->; done).
  split_and!; [apply valid_tE|apply cc_tE|done|reflexivity|reflexivity|reflexivity|].
  pose proof (lem_call_disjoint_core (DD := DD) (FD := FDh) tE _ _ _ _ _ valid_tE cc_tE eq_refl Hout [0] _ eq_refl) as H.
  unfold CallDisjoint in H. simpl in H. apply (H [κN1] PathOf_Tree_N1). done.
Qed.

(** ** Reconstruction at the step, the exclusion derived *)

Lemma picks_B : FreshPicks Θh [] ∅ E_B main2 FDh sup_h.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [apply fresh_transition_iff; by_decide|]). apply Forall_nil_2. Qed.

Lemma sb_main_B : SinglyBoundAgainst (fill E_B main2) FDh (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma step_B θ : vec_subst [vx] [VLoc lp] = Some θ →
  BasicStep DD FDh Θh [] ∅ E_B main2 Θh [] ∅ (vsub θ (dapp_stage2 ts_h [lp; lout] e1')).
Proof.
  intros Hθ.
  apply (D_App DD FDh Θh [] ∅ E_B vh [lp; lout] [VLoc lp] ts_h [vx] e1 [(Lx, Rx); (Lb, Rb)] [MkLTy P lx] tT sup_h).
  - apply lookup_h.
  - reflexivity.
  - apply form_h.
  - done.
  - done.
  - done.
  - apply cons_B.
  - apply dapp_sigma_wf; [done|by_decide|apply cons_B].
  - apply picks_B.
  - apply freshen_h.
  - exact Hθ.
  - by_decide.
Qed.

Example ex_reconstruct_enclosed :
  ∃ θ, vec_subst [vx] [VLoc lp] = Some θ ∧
    BasicStep DD FDh Θh [] ∅ E_B main2 Θh [] ∅ (vsub θ (dapp_stage2 ts_h [lp; lout] e1')) ∧
    ∃ D5 Ωin Ωout, TValid DD FDh D5 ∧ ClauseComplete D5 ∧
      tconcl D5 = JExp (MkEJ Θh (MkTyCtx ∅ ΣB ∅) Ωin (vsub θ (dapp_stage2 ts_h [lp; lout] e1')) (MkLTy Tree lout) Ωout) ∧
      ac_U Ωin = UB.
Proof.
  eexists. split; [reflexivity|]. split; [apply step_B; reflexivity|].
  pose proof (reconstruct_dapp_enclosed DD FDh Θh [] ∅ E_B vh [lp; lout] [VLoc lp] ts_h [vx] e1 sup_h e1' _
    (MkAtom 120) (MkRegion 120) ts_h [vx] e1 ∅ ΣB ∅ AB NB UB (MkLTy Tree lout) Ωm
    [leaf RConcLoc (MkEJ Θh (MkTyCtx ∅ ΣB ∅) ΩB (EVal (VLoc lp)) (MkLTy P lp) ΩB)] fd_h ∅ [h1]
    tE Θh (MkTyCtx ∅ ΣB ∅) ΩB tBox ΩfE [0]
    lookup_h form_h eq_refl cons_B picks_B freshen_h eq_refl valid_tapp_B sb_main_B ok_h agree_h ltac:(by left) eq_refl
    valid_tfun_h cc_tfun_h DD_wf) as H.
  destruct H as (k & A2' & N0' & Ω2' & _ & HU & _ & HV & HC & HT).
  - intros z s Hz. by rewrite lookup_empty in Hz.
  - intros n Hn. split_and!.
    + unfold ΣB. rewrite locset_names_singleton. revert n Hn. apply Forall_forall. by_decide.
    + intros Hin. apply elem_of_cenv_names in Hin as (l & le & Hl & _). by rewrite lookup_empty in Hl.
    + unfold UB. rewrite locset_names_singleton. revert n Hn. apply Forall_forall. by_decide.
  - apply valid_tE.
  - apply cc_tE.
  - reflexivity.
  - intros y Hy. unfold ΩfE in Hy. simpl in Hy. apply elem_of_singleton in Hy as ->. done.
  - reflexivity.
  - eexists _, _, _. split_and!; [exact HV|exact HC|exact HT|exact HU].
Qed.
