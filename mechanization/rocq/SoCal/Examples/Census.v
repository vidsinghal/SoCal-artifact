(** * The consumption census at an actual call: examples

    [Examples.ResultRoot]'s [h : ∀_{L_x^{R_x}, L^R}. P@L_x^{R_x} → Tree@L^R],
    whose body builds [Node(MkP, Leaf, Leaf)] through letlocs, called as
    [h [L_a^{R_o.(MkBox,2)}; L_o^{R_o.(MkBox,1)}] (a)]: the output at the
    nonempty prefix [(MkBox,1)], the argument sharing the actual region
    [R_o]. The caller's constraints hold one permitted unrelated entry, a
    field link [L₉^{R_o}] advanced from [L₈^{R_o}]; its consumable set one
    unrelated location.
    - [ex_h_census]: [dapp_census] on the exact [D₃]: [CRootOK] for the
      caller's [C], every consumed location a proper output-family member
      or on a bound atom, the output location itself not consumed.
    - [ex_h_factored]: the final constructor consumes the proper factored
      descendant [L_o^{R_o.(MkBox,1).(Node,1)}], a non-root member of the
      output family.
    - [ex_h_chain]: it consumes the self-recursive chain locations
      [L₂'^{R_o.(MkBox,1)}], [L₃'^{R_o.(MkBox,1)}], on the supply's atoms.
    - [ex_h1_let_census]: the body derivation's root T-Let has an
      intermediate state other than its input (pending [{L^R}] against
      [{L^R, L^{R.(Node,1)}}], consumable [{L^{R.(Node,1)}}] against [∅]);
      the general census ([census_G]) holds of that derivation.
    - [ex_h_state]: [dapp_state]'s normalized input: [A_s] observes [L_o]
      exactly at the output family's two positions, nothing at [R_o.ε] or
      [R_o.(MkBox,2)].
    - [ex_h_reconstruct]: [reconstruct_dapp_census] at the step
      ([step_h]), the output-family exclusion discharged for this caller's
      [U] by its one unrelated member: the reduct typed at the caller's
      [Γ_c], [Σ_c], [C_c] and [U_c].
    Rule-level rejections, on actual T-App nodes:
    - [ex_reject_link], [ex_reject_source]: a caller whose [C] makes a proper
      output-family member a field link, or names one as a predecessor, has
      no valid T-App node.
    Raw predicate tests (no derivation):
    - [raw_census_link], [raw_census_source]: the census's hypotheses
      [GNoLink], [GNoSrc] fail at those [C]s;
    - [raw_exclusion_needed]: a [U] holding the consumed descendant meets
      [D₃]'s consumed set (the set alone; no caller's T-App node is built
      here). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage Results.SimSubst Results.ArgStage Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.ResultRoot.

Notation L8 := (MkAtom 101).
Notation L9 := (MkAtom 102).
Notation Lu := (MkAtom 103).
Notation l8 := (MkLoc L8 (MkPos Ro [])).
Notation l9 := (MkLoc L9 (MkPos Ro [])).
Notation lu := (MkLoc Lu (MkPos Rx [])).

(** ** The caller *)

(** One permitted unrelated entry: a field link at [L₉^{R_o}], off the
    output family, whose predecessor [L₈^{R_o}] is no proper member of it. *)
Definition Cc2 : CEnv := {[l9 := LAdvField l8 MkBox 1 (MkLTy Tree (MkLoc L8 (MkPos Ro [κB1])))]}.
Definition Uc2 : LocSet := {[lu]}.
Definition Ωcall2 : AlCtx := MkAlCtx Acall Ncall Uc2.

Definition tapp_C (C : CEnv) : rtree TLabel :=
  RNode (MkTLabel (RApp ts_h [vx] e1)
    (JExp (MkEJ Θh (MkTyCtx Γc Σc C) Ωcall2 main_h (MkLTy Tree lout) (MkAlCtx Acall ∅ (Uc2 ∪ {[lout]})))))
    [leaf RVar (MkEJ Θh (MkTyCtx Γc Σc C) Ωcall2 (EVal (VVar va)) (MkLTy P la) Ωcall2)].

Lemma valid_tapp_C2 : TValid DD FDh (tapp_C Cc2).
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply lookup_h.
    + apply form_h.
    + done.
    + done.
    + apply cons_h.
    + done.
    + done.
    + tyat.
    + unfold Ncall. set_solver.
    + by apply notin_fieldlinks_none.
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * by apply notin_fieldlinks_none.
      * intros (l1 & le & Hl1 & Hs). unfold Cc2 in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-].
        simpl in Hs. simplify_eq.
      * intros Lx' Hin. unfold Ncall in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
    + reflexivity.
    + intros x. unfold Ncall. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
      set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
    + done.
  - done.
  - intros [|i] v k Hv Hk; simpl in *; simplify_eq. split.
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σc; set_solver|tyat|reflexivity].
    + exists (MkLTy P lx), la. split_and!; [done|done|]. eprem.
Qed.

(** ** The exact [D₃] *)

Definition e2h : Expr := dapp_stage2 ts_h [la; lout] e1'.

Definition D3h : rtree TLabel :=
  rl_tree (par_loc (dapp_sigma ts_h [la; lout]) Rb Ro)
    (sl_tree Lb Rb Lo Ro [κB1] (subst_fresh_tree sup_h (tc_G (fun_ctx fd_h)) e1 Θh h1)).

Lemma binders_e2h : expr_binders e2h = sup_h.
Proof. reflexivity. Qed.

Lemma fresh_C2 : ∀ n, n ∈ expr_binders e2h → n ∉ cenv_names Cc2.
Proof.
  intros n Hn. unfold Cc2. rewrite cenv_names_singleton. revert n Hn. apply Forall_forall. by_decide.
Qed.

Example ex_h_census :
  TValid DD FDh (tapp_C Cc2) ∧
  CRootOK DD Cc2 D3h ∧ (∀ x, x ∈ consumed D3h → CallGP DD lout Tree e2h x) ∧ lout ∉ consumed D3h.
Proof.
  split; [apply valid_tapp_C2|].
  destruct (dapp_census DD FDh Θh [] ∅ CHole vh [la; lout] [VVar va] ts_h [vx] e1 sup_h e1'
    (MkAtom 120) (MkRegion 120) ts_h [vx] e1 Γc Σc Cc2 Acall Ncall Uc2 (MkLTy Tree lout)
    (MkAlCtx Acall ∅ (Uc2 ∪ {[lout]})) _ fd_h ∅ [h1]
    lookup_h form_h eq_refl cons_h picks_h freshen_h valid_tapp_C2 sb_main_h ok_h agree_h ltac:(by left) eq_refl
    valid_tfun_h cc_tfun_h DD_wf fresh_C2) as (k & Hk & H).
  injection Hk as <-. exact H.
Qed.

(** ** What [D₃] consumes *)

Example ex_h_factored :
  loutN ∈ consumed D3h ∧
  ∃ πc, PathOf DD Tree πc ∧ πc ≠ [] ∧ loutN = MkLoc Lo (pos_extend (MkPos Ro [κB1]) πc).
Proof.
  split; [by_decide|]. exists [κN1]. split_and!; [apply PathOf_Tree_N1|done|reflexivity].
Qed.

Example ex_h_chain :
  MkLoc L2' (MkPos Ro [κB1]) ∈ consumed D3h ∧ MkLoc L3' (MkPos Ro [κB1]) ∈ consumed D3h ∧
  NAtom L2' ∈ expr_binders e2h ∧ NAtom L3' ∈ expr_binders e2h.
Proof. split_and!; by_decide. Qed.

(** ** T-Let's intermediate state, and the census on the body itself *)

(** [h]'s body derivation [h1] (before [Freshen] and [σ]): its root T-Let's
    intermediate state differs from its input (the constructor [MkP]
    consumes the pending [L^{R.(Node,1)}] and makes it consumable), and the
    general census ([census_G]) holds of it at [G] = [L^R]'s family and the
    body's bound atoms, for an empty [C₁]. *)
Example ex_h1_let_census :
  rlabel h1 = MkTLabel (RLet Ω1) (JExp (MkEJ Θh (MkTyCtx Γ0 Σ0 ∅) Ω0 e1 tT Ωf)) ∧
  ac_N Ω0 = {[lr Lb; lf]} ∧ ac_U Ω0 = ∅ ∧ ac_N Ω1 = {[lr Lb]} ∧ ac_U Ω1 = {[lf]} ∧
  GInvAN DD Θh (CallG DD (lr Lb) Tree e1) (Ac Lb) ∅ ∧
  (∀ x, x ∈ consumed h1 → CallG DD (lr Lb) Tree e1 x) ∧ CRootOK DD ∅ h1.
Proof.
  destruct (census_G DD FDh Θh (CallG DD (lr Lb) Tree e1) ∅ DD_wf
    (callG_ext DD Θh (lr Lb) Tree Tree e1 eq_refl (TypeAt_nil _ Tree)) ltac:(intros k _ (l' & K & j & t & H); done)
    ltac:(intros Θ' a ρ τR τρ π _ _ _ _ _ _ (l1 & le & H & _); done)
    h1 Γ0 Σ0 ∅ (Ac Lb) N0 ∅ e1 tT (Ac Lb) ∅ {[lr Lb]} valid_h1 cc_h1 eq_refl) as (H1 & H2 & H3).
  - intros a ρ Ha. by right.
  - split; intros k le; by rewrite lookup_empty.
  - split.
    + intros x Hx. unfold N0 in Hx. set_unfold in Hx. left.
      destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|reflexivity|apply PathOf_Tree_N1|reflexivity].
    + intros R π x (τR & HΘ & Hp & [[_ Ho]|(f & L & Ha & Hf & Ho)]); [done|]. injection Ho as ->.
      apply lookup_singleton_Some in Ha as [<- Hf']. injection Hf' as <-. apply fam_const_Some in Hf as [-> Hp'].
      left. exists π. split; [done|reflexivity].
  - split_and!; try reflexivity; done.
Qed.

(** ** The normalized input state *)

Example ex_h_state :
  (∀ R0 π0 o, Observe DD Θh (sl_aenv Lb Rb Lo Ro [κB1] (Ac Lb)) R0 π0 o ↔
     R0 = Ro ∧ (π0 = [κB1] ∨ π0 = [κB1; κN1]) ∧ o = OLoc (MkLoc Lo (MkPos Ro π0))) ∧
  (∀ o, ¬ Observe DD Θh (sl_aenv Lb Rb Lo Ro [κB1] (Ac Lb)) Ro [] o) ∧
  (∀ o, ¬ Observe DD Θh (sl_aenv Lb Rb Lo Ro [κB1] (Ac Lb)) Ro [κB2] o).
Proof.
  assert (HSO : StartedOnly DD Θh Rb Lb (Ac Lb)) by (exists Tree; split; [reflexivity|done]).
  assert (HT : TypeAt DD Box [κB1] Tree) by (apply type_at_exact_spec; reflexivity).
  pose proof (boot_obs DD Θh Lb Rb Lo Ro [κB1] Tree (Ac Lb) Box ltac:(done) eq_refl eq_refl HT HSO) as H.
  split_and!.
  - intros R0 π0 o. rewrite H. split.
    + intros (-> & (πc & Hp & ->) & ->). apply paths_Tree in Hp as [->| ->]; [by split_and!; [|left|]|].
      by split_and!; [|right|].
    + intros (-> & Hπ & ->). split_and!; [done| |done].
      destruct Hπ as [->| ->]; [exists []; split; [constructor|done]|exists [κN1]; split; [apply PathOf_Tree_N1|done]].
  - intros o Ho. apply H in Ho as (_ & (πc & _ & Hπ) & _). by apply (f_equal length) in Hπ.
  - intros o Ho. apply H in Ho as (_ & (πc & _ & Hπ) & _). simpl in Hπ. by injection Hπ.
Qed.

(** ** Reconstruction at the step, the census discharged *)

Example ex_h_reconstruct :
  ∃ θ, vec_subst [vx] [VVar va] = Some θ ∧
    BasicStep DD FDh Θh [] ∅ CHole main_h Θh [] ∅ (vsub θ e2h) ∧
    ∃ D5 Ωin Ωout, TValid DD FDh D5 ∧ ClauseComplete D5 ∧
      tconcl D5 = JExp (MkEJ Θh (MkTyCtx Γc Σc Cc2) Ωin (vsub θ e2h) (MkLTy Tree lout) Ωout) ∧
      ac_U Ωin = Uc2.
Proof.
  eexists. split; [reflexivity|]. split; [apply step_h; reflexivity|].
  pose proof (reconstruct_dapp_census DD FDh Θh [] ∅ CHole vh [la; lout] [VVar va] ts_h [vx] e1 sup_h e1' _
    (MkAtom 120) (MkRegion 120) ts_h [vx] e1 Γc Σc Cc2 Acall Ncall Uc2 (MkLTy Tree lout)
    (MkAlCtx Acall ∅ (Uc2 ∪ {[lout]})) _ fd_h ∅ [h1]
    lookup_h form_h eq_refl cons_h picks_h freshen_h eq_refl valid_tapp_C2 sb_main_h ok_h agree_h ltac:(by left) eq_refl
    valid_tfun_h cc_tfun_h DD_wf) as H.
  destruct H as (k & A2' & N0' & Ω2' & _ & HU & _ & HV & HC & HT).
  - intros z s Hz. unfold Γc in Hz. apply lookup_singleton_Some in Hz as [_ <-]. unfold Σc. simpl. set_solver.
  - intros n Hn. split_and!; [|by apply fresh_C2|].
    + unfold Σc. rewrite locset_names_singleton. revert n Hn. apply Forall_forall. by_decide.
    + unfold Uc2. rewrite locset_names_singleton. revert n Hn. apply Forall_forall. by_decide.
  - (* the output-family exclusion, for this [U]: its one member is unrelated *)
    intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. unfold Uc2. by_decide.
  - eexists _, _, _. split_and!; [exact HV|exact HC|exact HT|exact HU].
Qed.

(** ** Rule-level rejections *)

(** A field link at the proper output-family member [L_o^{ρ.(Node,1)}]. *)
Definition Cbad1 : CEnv := {[loutN := LAdvField l8 Node 1 (MkLTy P (MkLoc L8 (MkPos Ro [κN1])))]}.
(** An entry naming [L_o^{ρ.(Node,1)}] as its predecessor. *)
Definition Cbad2 : CEnv := {[l9 := LAfter (MkLTy P loutN)]}.

Example ex_reject_link : ¬ TValid DD FDh (tapp_C Cbad1).
Proof.
  intros Hv. apply adequacy_App in Hv as (Hr & _). simpl in Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HD & _).
  destruct (HD [κN1] PathOf_Tree_N1 ltac:(done)) as (Hl & _ & _). apply Hl. by do 4 eexists.
Qed.

Example ex_reject_source : ¬ TValid DD FDh (tapp_C Cbad2).
Proof.
  intros Hv. apply adequacy_App in Hv as (Hr & _). simpl in Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HD & _).
  destruct (HD [κN1] PathOf_Tree_N1 ltac:(done)) as (_ & Hs & _). apply Hs. exists l9, (LAfter (MkLTy P loutN)).
  split; reflexivity.
Qed.

(** ** Raw predicate tests *)

Example raw_census_link : ¬ GNoLink (CallG DD lout Tree e2h) Cbad1.
Proof.
  intros H. apply (H loutN); [left; exists [κN1]; split; [apply PathOf_Tree_N1|reflexivity]|].
  by do 4 eexists.
Qed.

Example raw_census_source : ¬ GNoSrc DD Θh (CallG DD lout Tree e2h) Cbad2.
Proof.
  intros H. assert (HT : TypeAt DD Box [κB1] Tree) by (apply type_at_exact_spec; reflexivity).
  apply (H Θh Lo (MkPos Ro [κB1]) Box Tree [κN1]); [done| |reflexivity|exact HT|apply PathOf_Tree_N1|done|].
  - left. exists []. split; [constructor|reflexivity].
  - exists l9, (LAfter (MkLTy P loutN)). split; reflexivity.
Qed.

Example raw_exclusion_needed : ¬ ∀ l, l ∈ ({[loutN]} : LocSet) → l ∉ consumed D3h.
Proof. intros H. apply (H loutN); [set_solver|by_decide]. Qed.
