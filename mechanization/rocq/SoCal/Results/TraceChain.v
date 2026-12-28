(** * D-App trace transport along the actual chain (Lean's [ap_chain_sigma])

    At a D-App step, with the declaration's own T-FunctionDef derivation
    and its body child [k] (the original tree, which supplies the trace
    sets), the chain is the one [call_stage_dapp] and [reconstruct_dapp]
    build:
    - [D₁ = subst_fresh_tree sup Γ_b e Θ k], the exact Freshen output at
      the step's own supply ([SoCal.Results.TraceFreshen]);
    - [D₂ = sl_tree L R L' R' π D₁], its σ_out image, [L^R] the scheme's
      result root and [L'^{R'.π}] the call's output location
      ([SoCal.Results.TraceSubstLoc]);
    - [D₃ = rl_tree (par_loc σ R R') D₂], the σ_par relocation, [σ] the
      step's own [dapp_sigma ts locs] ([SoCal.Results.TraceRelocate]);
    - [D₄ = wk_tree w D₃] and [D₅ = stree θ Γ' D₄], weakening and the
      simultaneous argument substitution (a T-Var leaf may become a
      T-Concrete-Loc leaf), which keep every trace
      ([IsTrace_wk], [IsTrace_stree]).

    [dapp_trace_chain] states, with [sp = sl_pos R R' π] (σ_out's position
    map: [R.π₀ ↦ R'.(π ++ π₀)], every other position fixed):
    - every key of every trace of [k], and every member of [MustAgree(k)],
      stands at the result region [R], where [sp] is injective;
    - the traces of [D₃] and of [k] correspond in both directions, block
      for block under [sp] (a read of [q] to a read of [sp q], a write set
      to exactly its [sp]-image);
    - [W], [W_all], [FirstRead] and [MustAgree] of [D₃] are the
      [sp]-images of [k]'s;
    - weakening and argument substitution keep the traces and the four
      sets, so [D₅] has the same.
    Hypotheses are those of [call_stage_dapp]; nothing about traces, shape
    or trace compatibility is assumed. lem:transport, allocation-state
    reconciliation, the reduct package and invariant preservation are not
    treated here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.Traces Results.SimSubst Results.ArgStage Results.Weaken Flow Results.Flow
  Results.TraceMap Results.TraceDom Results.TraceFreshen Results.TraceSubstLoc Results.TraceRelocate.

(** ** Weakening and argument substitution keep every trace *)

Theorem wk_stree_traces DD w θ Γ' t :
  (∀ tr, IsTrace DD (stree θ Γ' (wk_tree w t)) tr ↔ IsTrace DD t tr) ∧
  ∀ q, (W DD (stree θ Γ' (wk_tree w t)) q ↔ W DD t q) ∧ (W_all DD (stree θ Γ' (wk_tree w t)) q ↔ W_all DD t q) ∧
       (FirstRead DD (stree θ Γ' (wk_tree w t)) q ↔ FirstRead DD t q) ∧
       (MustAgree DD (stree θ Γ' (wk_tree w t)) q ↔ MustAgree DD t q).
Proof.
  assert (Ht : ∀ tr, IsTrace DD (stree θ Γ' (wk_tree w t)) tr ↔ IsTrace DD t tr).
  { intros tr. by rewrite IsTrace_stree, IsTrace_wk. }
  split; [done|]. intros q. split_and!.
  - unfold W. by setoid_rewrite Ht.
  - unfold W_all. by setoid_rewrite Ht.
  - unfold FirstRead. by setoid_rewrite Ht.
  - by rewrite MustAgree_stree, MustAgree_wk.
Qed.

(** ** The node relations of the last two stages

    Weakening keeps every node's rule, own block and bound region
    ([wk_rel]). Argument substitution keeps every node's own block and
    bound region; its rule is kept, except that a T-Var leaf whose variable
    is sent to a location becomes a T-Concrete-Loc leaf ([stree_rel]):
    both are leaves with no own events, so the traces are the same. The
    relation is stated as it is, not as identical rule labels. *)

Definition SubstLeaf (DD : Decls) (lab lab' : TLabel) : Prop :=
  (rule_name (lrule lab') = rule_name (lrule lab) ∨
   rule_name (lrule lab) = NVarR ∧ rule_name (lrule lab') = NConcLocR) ∧
  own_block DD lab' = own_block DD lab ∧ letregion_of lab' = letregion_of lab.

Lemma stree_rel DD t : ∀ θ Γ', rtree_rel (SubstLeaf DD) t (stree θ Γ' t).
Proof.
  induction t as [lab ks IH] using rtree_ind'. intros θ Γ'. rewrite stree_node, rtree_rel_node. split.
  - split_and!; [|apply own_block_slab|apply letregion_of_slab].
    destruct (rule_name_slab θ Γ' lab) as [H|H]; [by left|by right].
  - apply Forall2_same_length_lookup. split; [by rewrite length_imap|].
    intros i k k' Hk Hk'. rewrite list_lookup_imap, Hk in Hk'. injection Hk' as <-.
    rewrite Forall_forall in IH. apply IH. by eapply elem_of_list_lookup_2.
Qed.

Lemma wk_rel DD w t : rtree_rel (NodeKeeps DD) t (wk_tree w t).
Proof.
  apply (rtree_rel_mono (λ a b, b = wk_lab w a)); [|apply rtree_rel_tmap].
  intros a b ->. split_and!; [by destruct a as [[] ?]|rewrite own_block_wk; apply TE_refl|apply letregion_of_wk].
Qed.

(** ** Facts at the call *)

Lemma started_only_none DD Θ R L A R' : StartedOnly DD Θ R L A → R' ≠ R → A !! R' = None.
Proof.
  intros (τR & _ & HA) Hne. apply not_elem_of_dom. rewrite (AEnvEq_dom_eq _ _ HA), dom_singleton_L. set_solver.
Qed.

Lemma started_only_dom DD Θ R L A R' : StartedOnly DD Θ R L A → is_Some (A !! R') → R' = R.
Proof. intros HA [st Hst]. destruct (decide (R' = R)) as [|Hne]; [done|]. by rewrite (started_only_none _ _ _ _ _ _ HA Hne) in Hst. Qed.

Lemma res_in_quant ts : SchemeForm ts → pos_region (loc_pos (lty_loc (sch_res ts))) ∈ (sch_quant ts).*2.
Proof.
  intros (_ & _ & (q & Hq & Hres)). rewrite Hres. simpl. apply elem_of_list_fmap. exists q. split; [done|].
  by eapply elem_of_list_lookup_2.
Qed.

(** ** The chain *)

Theorem dapp_trace_chain DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
  FunctionLookup FD fn ts xs e → SchemeForm ts → length locs = length (sch_args ts) + 1 →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
  TValid DD FD (RNode (MkTLabel (RApp ts0 xs0 ef0)
    (JExp (MkEJ Θ (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EApp fn locs vs) t Ωc))) ks) →
  SinglyBoundAgainst (fill E (EApp fn locs vs)) FD Lb Rb →
  (∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (∀ fd, fd ∈ FD → SchemeAgree DD Θ (fd_scheme fd)) →
  fd ∈ FD → fd_name fd = fn →
  TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) kf) →
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) kf) →
  let lout := lty_loc t in
  let R := res_region ts in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
  let sp := sl_pos R R' π in
  ∃ k, kf = [k] ∧
    (* the original tree: T-FunctionDef's body premise *)
    fd_body fd = e ∧ TValid DD FD k ∧ ClauseComplete k ∧
    (∃ A0 N0 Oc, tconcl k = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc)) ∧
    let D1 := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    let D2 := sl_tree (res_atom ts) R (loc_atom lout) R' π D1 in
    let D3 := rl_tree (par_loc (dapp_sigma ts locs) R R') D2 in
    (* where the original tree's keys stand *)
    (∀ tr q, IsTrace DD k tr → TrKey tr q → pos_region q = R) ∧
    (∀ q, MustAgree DD k q → pos_region q = R) ∧
    InjOn sp (λ q, pos_region q = R) ∧
    (* traces, both directions, block for block *)
    (∀ tr, IsTrace DD k tr → ∃ tr3, IsTrace DD D3 tr3 ∧ TraceMap sp tr tr3) ∧
    (∀ tr3, IsTrace DD D3 tr3 → ∃ tr, IsTrace DD k tr ∧ TraceMap sp tr tr3) ∧
    (* the four sets *)
    (∀ q', (W DD D3 q' ↔ ∃ q, sp q = q' ∧ W DD k q) ∧ (W_all DD D3 q' ↔ ∃ q, sp q = q' ∧ W_all DD k q) ∧
           (FirstRead DD D3 q' ↔ ∃ q, sp q = q' ∧ FirstRead DD k q) ∧
           (MustAgree DD D3 q' ↔ ∃ q, sp q = q' ∧ MustAgree DD k q)) ∧
    (* weakening and argument substitution *)
    ∀ w θ Γ',
      (∀ tr, IsTrace DD k tr → ∃ tr5, IsTrace DD (stree θ Γ' (wk_tree w D3)) tr5 ∧ TraceMap sp tr tr5) ∧
      (∀ tr5, IsTrace DD (stree θ Γ' (wk_tree w D3)) tr5 → ∃ tr, IsTrace DD k tr ∧ TraceMap sp tr tr5) ∧
      ∀ q', (W DD (stree θ Γ' (wk_tree w D3)) q' ↔ ∃ q, sp q = q' ∧ W DD k q) ∧
            (W_all DD (stree θ Γ' (wk_tree w D3)) q' ↔ ∃ q, sp q = q' ∧ W_all DD k q) ∧
            (FirstRead DD (stree θ Γ' (wk_tree w D3)) q' ↔ ∃ q, sp q = q' ∧ FirstRead DD k q) ∧
            (MustAgree DD (stree θ Γ' (wk_tree w D3)) q' ↔ ∃ q, sp q = q' ∧ MustAgree DD k q).
Proof.
  intros Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf lout R R' π sp. subst lout R R' π sp.
  destruct (call_fresh_hyps_at DD FD Θ S M E fn locs vs ts xs e Lb Rb sup fd Nb kf Hsb Hfl Hfd Hname Hvf Hccf Hpk)
    as (_ & k & A0 & N0 & Oc & -> & Hts & Hxs & Hbody & Hvk & Hcck & Hck & HA0 & HN0 & HAo & HNo & HUo &
        Hgr & Hsc & Hout & Hreg & Hlocs).
  destruct (call_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb [k]
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf)
    as (Hts0 & Hty & Hlo & k' & A2 & N2 & Ω2 & _ & Hkf & _ & _ & _ & H).
  injection Hkf as <-. subst ts0. cbv zeta in H.
  destruct H as (Hv1 & Hcc1 & Hc1 & HA2 & HN2 & HAo2 & HNo2 & HUo2 & Haf & HD2v & HD2cc & HD2c & HD3v & HD3cc & HD3c).
  exists k. split; [done|]. cbv zeta.
  set (lout := lty_loc t) in *. set (R := pos_region (loc_pos (lty_loc (sch_res ts)))) in *.
  set (R' := pos_region (loc_pos lout)) in *. set (π := pos_path (loc_pos lout)) in *. set (sp := sl_pos R R' π) in *.
  (* the call's facts *)
  assert (Hτ : ∃ τro, Θ !! R' = Some τro ∧ TypeAt DD τro π (lty_ty (sch_res ts))).
  { destruct Ωc as [Ac' Nc' Uc']. pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hr & _). simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & Hty' & _ & HTy & _). destruct HTy as (τro & HR' & Hτ).
    exists τro. split; [done|]. by rewrite <-Hty'. }
  destruct Hτ as (τro & HΘR' & Hτ).
  assert (HΘR : Θ !! R = Some (lty_ty (sch_res ts))) by (destruct (Hadq fd Hfd) as [_ H]; rewrite Hts in H; exact H).
  destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
  assert (Hlout : lout ∈ locs) by (by eapply elem_of_list_lookup_2).
  destruct (call_separation FD E fn locs vs Lb Rb Θ S M sup i fd lout Hsb Hi Hpk Hlout) as (HR'q & _ & _ & _).
  rewrite Hts in HR'q.
  assert (HRR : R ≠ R') by (intros He; apply HR'q; change (R' ∈ (sch_quant ts).*2); rewrite <-He; by apply res_in_quant).
  (* stage 1 *)
  destruct (freshen_root DD FD k Θ (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅ (MkAlCtx A0 N0 ∅) Oc e (sch_res ts) Θ S M E
    (EApp fn locs vs) fd sup e1 Hvk Hcck Hck Hfd Hbody Hgr Hpk (λ _ H, H) Hsc Hout Hreg Hlocs Hfr) as (F1 & F2 & F3).
  (* stage 2 *)
  destruct (trace_subst_loc DD FD (res_atom ts) R (loc_atom lout) R' π (lty_ty (sch_res ts)) τro HRR Hτ
    (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) Θ (fun_ctx fd) A2 N2 ∅ e1 (sch_res ts) Ω2 Hv1 Hcc1 Hc1 HΘR HΘR'
    (started_only_started _ _ _ _ _ HA2) (started_only_none _ _ _ _ _ _ HA2 (not_eq_sym HRR))) as (S1 & S2 & _ & S4).
  (* stage 3 *)
  assert (HX : ∀ r, par_MR (dapp_sigma ts locs) R r →
    is_Some (judg_theta (tconcl (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))) !! r) ∧
    sl_aenv (res_atom ts) R (loc_atom lout) R' π A2 !! r = None).
  { intros r (Hs & Hne). apply ls_pos_quant in Hs. simpl in Hs.
    destruct (quant_arg_region ts r HSF Hs Hne) as (a & Ha & Har). rewrite HD2c. simpl. split.
    - destruct (Hadq fd Hfd) as [Hag _]. rewrite Hts in Hag. rewrite <-Har, (Hag a Ha). by eexists.
    - unfold sl_aenv. rewrite lookup_insert_ne; [|intros <-; by apply HR'q].
      rewrite lookup_delete_ne; [|done]. by apply (started_only_none _ _ _ _ _ _ HA2). }
  assert (Hin2 : jin (tconcl (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k)))
    = Some (sl_aenv (res_atom ts) R (loc_atom lout) R' π A2)) by (by rewrite HD2c).
  destruct (trace_relocate DD FD (par_loc (dapp_sigma ts locs) R R') (par_MR (dapp_sigma ts locs) R)
    (par_loc_pos (dapp_sigma ts locs) R R') _ _ HD2v HD2cc Hin2 HX) as (R1 & R2 & R3).
  (* where [k]'s keys stand *)
  assert (Hink : jin (tconcl k) = Some A0) by (by rewrite Hck).
  assert (Kk : ∀ tr q, IsTrace DD k tr → TrKey tr q → pos_region q = R).
  { intros tr q Ht Hq. exact (started_only_dom DD Θ _ _ A0 _ HA0 (trace_keys_dom k tr Ht Hvk Hcck A0 Hink q Hq)). }
  assert (Mk : ∀ q, MustAgree DD k q → pos_region q = R).
  { intros q Hq. exact (started_only_dom DD Θ _ _ A0 _ HA0 (MustAgree_dom k Hvk Hcck A0 Hink q Hq)). }
  assert (Fwd : ∀ tr, IsTrace DD k tr → ∃ tr3,
    IsTrace DD (rl_tree (par_loc (dapp_sigma ts locs) R R')
      (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))) tr3 ∧ TraceMap sp tr tr3).
  { intros tr Ht. destruct (F1 tr Ht) as (tr1 & Ht1 & He1). destruct (S1 tr1 Ht1) as (tr2 & Ht2 & Hm2).
    destruct (R1 tr2 Ht2) as (tr3 & Ht3 & He3). exists tr3. split; [done|].
    apply (TraceMap_eq_r _ _ tr2); [|done]. apply (TraceMap_eq_l _ _ tr1); [by apply TE_sym|done]. }
  assert (Bwd : ∀ tr3, IsTrace DD (rl_tree (par_loc (dapp_sigma ts locs) R R')
      (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))) tr3 →
    ∃ tr, IsTrace DD k tr ∧ TraceMap sp tr tr3).
  { intros tr3 Ht3. destruct (R2 tr3 Ht3) as (tr2 & Ht2 & He3). destruct (S2 tr2 Ht2) as (tr1 & Ht1 & Hm2).
    destruct (F2 tr1 Ht1) as (tr & Ht & He1). exists tr. split; [done|].
    apply (TraceMap_eq_r _ _ tr2); [|done]. apply (TraceMap_eq_l _ _ tr1); [done|done]. }
  assert (Sets : ∀ q', (W DD (rl_tree (par_loc (dapp_sigma ts locs) R R')
      (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))) q' ↔ ∃ q, sp q = q' ∧ W DD k q) ∧
    (W_all DD (rl_tree (par_loc (dapp_sigma ts locs) R R')
      (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))) q' ↔ ∃ q, sp q = q' ∧ W_all DD k q) ∧
    (FirstRead DD (rl_tree (par_loc (dapp_sigma ts locs) R R')
      (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))) q' ↔ ∃ q, sp q = q' ∧ FirstRead DD k q) ∧
    (MustAgree DD (rl_tree (par_loc (dapp_sigma ts locs) R R')
      (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))) q' ↔ ∃ q, sp q = q' ∧ MustAgree DD k q)).
  { intros q'. destruct (R3 q') as (HW3 & HWa3 & HF3 & HM3). destruct (S4 q') as (HW2 & HWa2 & HF2 & HM2).
    split_and!.
    - rewrite HW3, HW2. setoid_rewrite (λ q, proj1 (F3 q)). done.
    - rewrite HWa3, HWa2. setoid_rewrite (λ q, proj1 (proj2 (F3 q))). done.
    - rewrite HF3, HF2. setoid_rewrite (λ q, proj1 (proj2 (proj2 (F3 q)))). done.
    - rewrite HM3, HM2. setoid_rewrite (λ q, proj2 (proj2 (proj2 (F3 q)))). done. }
  split_and!; [done|done|done|by exists A0, N0, Oc|done|done| |done|done|done|].
  - intros q1 q2 H1 H2. apply sp_inj; [done|by rewrite H1|by rewrite H2].
  - intros w θ Γ'. destruct (wk_stree_traces DD w θ Γ' (rl_tree (par_loc (dapp_sigma ts locs) R R')
      (sl_tree (res_atom ts) R (loc_atom lout) R' π (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k)))) as (T5 & S5).
    split_and!.
    + intros tr Ht. destruct (Fwd tr Ht) as (tr3 & Ht3 & Hm). exists tr3. split; [by apply T5|done].
    + intros tr5 Ht5. apply T5 in Ht5. by apply Bwd.
    + intros q'. destruct (S5 q') as (A1 & A2' & A3 & A4). destruct (Sets q') as (B1 & B2 & B3 & B4).
      split_and!; [by rewrite A1|by rewrite A2'|by rewrite A3|by rewrite A4].
Qed.
