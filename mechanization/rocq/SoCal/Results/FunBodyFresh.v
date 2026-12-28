(** * The typed freshened body at a call (lem:preservation-ap, Freshening)

    At a call [f [locs] vs] standing in a configuration's term, the
    selected declaration's actual T-FunctionDef derivation meets every
    hypothesis of lem:subst-fresh ([lem_subst_fresh]) for
    the call's own supply and Freshen result, at the call's [Θ]. Lean:
    [funBody_subst_fresh_discharge] (Results/SubstFreshDischarge.lean).

    Each hypothesis is derived:
    - the body derivation is the T-FunctionDef node's own child, valid
      and clause-complete, its output pending set empty
      ([fun_body_pending_empty], read on the original body before any
      renaming);
    - [Grounded]: the six components name only scheme-quantified names
      ([fun_inputs_names]), which occur in the declarations;
    - sf:scope: the body's atom binders are pairwise distinct
      (def:singlybound's uniqueness, [sb_body_atoms]), and none is free in
      the body: a free name of the typed, scope-disciplined body occurs in
      its inputs ([free_static]), which name only scheme names, and
      declaration scope keeps the body's binders apart from the scheme's
      names ([body_binder_not_scheme]);
    - sf:outputs, sf:regs: the outputs [A_b], [∅], [{L^R}] and the result
      name only scheme names, the bound regions are pairwise distinct
      ([sb_body_regions]);
    - sf:locs: [Γ_b]'s locations are in [Σ_b] ([fun_ctx_locs]).
    Term-variable binders are not constrained: the body may repeat a
    variable's spelling. Nothing reads the freshened tree's typing,
    lem:clause-complete-stable or application preservation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Rename Results.Rename Prepare Results.Prepare Admission Results.Admission Results.SubstFresh Results.CallCensus
  Results.PendingOut.

(** ** The scope discipline at a declaration's body *)

Section scope.
  Context (e : Expr) (FD : list FunDecl) (Lb : Atom) (Rb : Region) (Hsb : SinglyBoundAgainst e FD Lb Rb).

  Lemma sb_body_atoms i fd : FD !! i = Some fd → NoDup (ab (fd_body fd)).
  Proof.
    intros Hi. destruct Hsb as (Ha & _ & _ & _). unfold sb_atoms in Ha.
    apply NoDup_app in Ha as (_ & _ & Ha). apply NoDup_app in Ha as [Ha _].
    pose proof (NoDup_mjoin_fmap _ _ _ _ Ha Hi) as H. by apply NoDup_app in H as (_ & _ & ?).
  Qed.

  Lemma sb_body_regions i fd : FD !! i = Some fd → NoDup (regions_of (expr_binders (fd_body fd))).
  Proof.
    intros Hi. destruct Hsb as (_ & Hr & _ & _). unfold sb_regions in Hr.
    apply NoDup_app in Hr as (_ & _ & Hr). apply NoDup_app in Hr as [Hr _].
    pose proof (NoDup_mjoin_fmap _ _ _ _ Hr Hi) as H. by apply NoDup_app in H as (_ & _ & ?).
  Qed.

  (** A body binder's name is no name of the declaration's scheme. *)
  Lemma body_binder_not_scheme i fd n : FD !! i = Some fd → n ∈ expr_binders (fd_body fd) → sort_of n ≠ 2 →
    n ∉ scheme_names (fd_scheme fd).
  Proof.
    intros Hi Hn Hs. destruct (binders_sites _ _ Hn Hs) as (bd & o & Hsite).
    destruct Hsb as (_ & _ & _ & Hd). by destruct (proj2 (Hd i fd Hi) n bd o Hsite) as (_ & ? & _).
  Qed.
End scope.

Lemma qname_scheme ts n : QName ts n → n ∈ scheme_names ts.
Proof.
  intros (q & Hq & [->| ->]); unfold scheme_names; apply elem_of_app; left; apply elem_of_list_join;
    exists [NAtom q.1; NRegion q.2]; (split; [set_solver|]); apply elem_of_list_fmap; by exists q.
Qed.

Lemma scheme_fundecls FD fd n : fd ∈ FD → n ∈ scheme_names (fd_scheme fd) → n ∈ fundecls_names FD.
Proof.
  intros Hfd Hn. apply elem_of_list_join. exists (fundecl_names fd). split; [|by apply elem_of_list_fmap_1].
  unfold fundecl_names. apply elem_of_cons. right. apply elem_of_app. by left.
Qed.

Lemma fun_ctx_locs fd : SFLocs (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)).
Proof.
  intros y s Hy. cbn [fun_ctx tc_G tc_S] in *. apply elem_of_list_to_map_2, elem_of_zip_r in Hy.
  apply elem_of_list_to_set, elem_of_list_fmap. by exists s.
Qed.

(** ** The body's outputs name only scheme names *)

Lemma body_out_names DD Θ fd A0 N0 Oc :
  SchemeForm (fd_scheme fd) →
  StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) (loc_atom (lty_loc (sch_res (fd_scheme fd)))) A0 →
  SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) (loc_atom (lty_loc (sch_res (fd_scheme fd)))) N0 →
  AEnvEq (ac_A Oc) A0 → ac_N Oc = ∅ → ac_U Oc = {[lty_loc (sch_res (fd_scheme fd))]} →
  ∀ n, OutOcc Oc n ∨ n ∈ lty_names (sch_res (fd_scheme fd)) → sort_of n ≠ 2 → QName (fd_scheme fd) n.
Proof.
  intros Hsf HA0 HN0 HAo HNo HUo n [[Ho|[Ho|Ho]]|Ho] Hs.
  - apply (fun_inputs_names DD Θ fd A0 N0 Hsf HA0 HN0 n); [|done]. right; right; right; left. simpl.
    by apply (AEnvOcc_proper _ _ _ HAo).
  - rewrite HNo in Ho. apply elem_of_locset_names in Ho as (l & Hl & _). by apply elem_of_empty in Hl.
  - rewrite HUo in Ho. apply elem_of_locset_names in Ho as (l & ->%elem_of_singleton & Hn).
    apply res_qname; [done|]. done.
  - by apply res_qname.
Qed.

(** ** The discharge *)

(** The selected declaration's actual T-FunctionDef derivation at the
    call's [Θ], and lem:subst-fresh's hypotheses at its body child [k],
    derived from the call. [_at]: at a given derivation of the declaration
    named [f] (it is the lookup's, by [FunctionLookup]'s uniqueness). *)
Theorem call_fresh_hyps_at DD FD Θ S M E f locs vs ts xs e Lb Rb sup fd Nb ks :
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  fd ∈ FD → fd_name fd = f →
  TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  FreshPicks Θ S M E (EApp f locs vs) FD sup →
  Nb = ∅ ∧ ∃ k A0 N0 Oc, ks = [k] ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    TValid DD FD k ∧ ClauseComplete k ∧
    tconcl k = JExp (MkEJ Θ (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc) ∧
    StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) A0 ∧
    SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) N0 ∧
    AEnvEq (ac_A Oc) A0 ∧ ac_N Oc = ∅ ∧ ac_U Oc = {[lty_loc (sch_res ts)]} ∧
    Grounded (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A0 N0 ∅) M (fill E (EApp f locs vs)) FD ∧
    SFScope e ∧ SFOutputs (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc ∧
    SFRegs (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc ∧
    SFLocs (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)).
Proof.
  intros Hsb Hfun Hfd Hname Hv Hcc Hpk.
  destruct Hfun as (fd0 & Hfd0 & Hname0 & Hts & Hxs & Hbody & Hu).
  rewrite <-(Hu fd Hfd Hname) in Hts, Hxs, Hbody. clear fd0 Hfd0 Hname0 Hu. subst ts xs e.
  destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
  pose proof Hv as Hv'. apply adequacy_FunDef in Hv' as (Hr & _). destruct Hr as (Hsf & _).
  destruct (fun_body_pending_empty Θ fd Nb ks Hv Hcc (sb_body_atoms _ _ _ _ Hsb i fd Hi))
    as (-> & k & -> & Hvk & Hcck & A0 & N0 & Oc & Hc & HA0 & HN0 & _ & HAo & HNo & HUo).
  (* every name of the inputs, the outputs and the result is a scheme name *)
  assert (Hin : ∀ n, StaticOcc (fun_ctx fd) (MkAlCtx A0 N0 ∅) n → sort_of n ≠ 2 → n ∈ scheme_names (fd_scheme fd)).
  { intros n Hn Hs. apply qname_scheme. by apply (fun_inputs_names DD Θ fd A0 N0). }
  assert (Hout : ∀ n, OutOcc Oc n ∨ n ∈ lty_names (sch_res (fd_scheme fd)) → sort_of n ≠ 2 →
            n ∈ scheme_names (fd_scheme fd)).
  { intros n Hn Hs. apply qname_scheme. by apply (body_out_names DD Θ fd A0 N0 Oc). }
  assert (Hbn : ∀ n, n ∈ expr_binders (fd_body fd) → sort_of n ≠ 2 → n ∉ scheme_names (fd_scheme fd))
    by (intros n Hn Hs; by apply (body_binder_not_scheme _ _ _ _ Hsb i fd)).
  assert (Hsd : ScopeDisc (fd_body fd)) by (by eapply SinglyBound_ScopeDisc_body).
  pose proof (free_static (DD := DD) (FD := FD) k Hvk Hcck) as HFS. rewrite Hc in HFS. simpl in HFS.
  split; [done|]. exists k, A0, N0, Oc. split_and!; try done.
  - intros n Hs Hn. rewrite !elem_of_app. right. right. by apply (scheme_fundecls FD fd n Hfd), Hin.
  - split; [apply (sb_body_atoms _ _ _ _ Hsb i fd Hi)|]. intros a Ha Hfree.
    apply (Hbn (NAtom a) Ha ltac:(done)). apply Hin; [by apply HFS|done].
  - intros a Ha. split_and!.
    + intros Hn. apply (Hbn (NAtom a) Ha ltac:(done)). by apply Hin.
    + intros Hn. apply (Hbn (NAtom a) Ha ltac:(done)). apply Hout; [by left|done].
    + intros Hn. apply (Hbn (NAtom a) Ha ltac:(done)). apply Hout; [by right|done].
  - split; [apply (sb_body_regions _ _ _ _ Hsb i fd Hi)|]. intros R Ha. split_and!.
    + intros Hn. apply (Hbn (NRegion R) Ha ltac:(done)). by apply Hin.
    + intros Hn. apply (Hbn (NRegion R) Ha ltac:(done)). apply Hout; [by left|done].
    + intros Hn. apply (Hbn (NRegion R) Ha ltac:(done)). apply Hout; [by right|done].
  - apply fun_ctx_locs.
Qed.

Theorem call_fresh_hyps DD FD Θ S M E f locs vs ts xs e Lb Rb sup :
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd, fd ∈ FD → fd_name fd = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  FreshPicks Θ S M E (EApp f locs vs) FD sup →
  ∃ fd k A0 N0 Oc, fd ∈ FD ∧ fd_name fd = f ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    TValid DD FD (RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θ fd))) [k]) ∧
    ClauseComplete (RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θ fd))) [k]) ∧
    TValid DD FD k ∧ ClauseComplete k ∧
    tconcl k = JExp (MkEJ Θ (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc) ∧
    StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) A0 ∧
    SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) N0 ∧
    AEnvEq (ac_A Oc) A0 ∧ ac_N Oc = ∅ ∧ ac_U Oc = {[lty_loc (sch_res ts)]} ∧
    Grounded (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A0 N0 ∅) M (fill E (EApp f locs vs)) FD ∧
    SFScope e ∧ SFOutputs (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc ∧
    SFRegs (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc ∧
    SFLocs (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)).
Proof.
  intros Hsb Hfun Hok Hpk. pose proof Hfun as (fd & Hfd & Hname & _).
  destruct (Hok fd Hfd Hname) as (Nb & ks & Hv & Hcc).
  destruct (call_fresh_hyps_at DD FD Θ S M E f locs vs ts xs e Lb Rb sup fd Nb ks Hsb Hfun Hfd Hname Hv Hcc Hpk)
    as (-> & k & A0 & N0 & Oc & -> & H). exists fd, k, A0, N0, Oc. split_and!; try done; apply H.
Qed.

(** The typed freshened body: lem:subst-fresh at those hypotheses, for
    the call's supply and Freshen result. The freshened body [e₀] has a
    valid, clause-complete derivation at T-FunctionDef's six components,
    with the outputs [A_b], [∅], [{L^R}] and the type [τ@L^R], built from
    the body child [k] by [subst_fresh_tree]; its nodes and roles are
    [k]'s ([lem_subst_fresh_nodes]). The labels and keyed positions
    ([lem_subst_fresh_nodes], [lem_subst_fresh_keyed]) follow from
    [call_fresh_hyps] with those corollaries. *)
Theorem call_fresh_body_at DD FD Θ S M E f locs vs ts xs e Lb Rb sup e0 fd Nb ks :
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  fd ∈ FD → fd_name fd = f →
  TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  FreshPicks Θ S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  Nb = ∅ ∧ ∃ k A0 N0 Oc, ks = [k] ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    tconcl k = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc) ∧
    StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) A0 ∧
    SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) N0 ∧
    AEnvEq (ac_A Oc) A0 ∧ ac_N Oc = ∅ ∧ ac_U Oc = {[lty_loc (sch_res ts)]} ∧
    TValid DD FD (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) ∧
    ClauseComplete (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) ∧
    JudgEq (tconcl (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))
      (JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e0 (sch_res ts) Oc)) ∧
    (∀ p, (IsNode (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) p ↔ IsNode k p) ∧
          role_at (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) p = role_at k p).
Proof.
  intros Hsb Hfun Hfd Hname Hv0 Hcc0 Hpk Hfr.
  destruct (call_fresh_hyps_at DD FD Θ S M E f locs vs ts xs e Lb Rb sup fd Nb ks Hsb Hfun Hfd Hname Hv0 Hcc0 Hpk)
    as (-> & k & A0 & N0 & Oc & -> & Hts & Hxs & Hbody & Hvk & Hcck & Hc & HA0 & HN0 & HAo & HNo & HUo &
        Hgr & Hsc & Hout & Hreg & Hlocs).
  subst ts.
  destruct (lem_subst_fresh DD FD k Θ (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅ (MkAlCtx A0 N0 ∅) e
    (sch_res (fd_scheme fd)) Oc Θ S M E (EApp f locs vs) fd sup e0 Hvk Hcck Hc Hfd Hbody Hgr Hpk (λ _ H, H)
    Hsc Hout Hreg Hlocs Hfr) as (H1 & H2 & H3).
  split; [done|]. exists k, A0, N0, Oc. split_and!; try done.
  intros p. destruct (lem_subst_fresh_nodes DD FD k Θ (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅ (MkAlCtx A0 N0 ∅) Oc e
    (sch_res (fd_scheme fd)) Θ S M E (EApp f locs vs) fd sup e0 Hvk Hcck Hc Hfd Hbody Hgr Hpk (λ _ H, H)
    Hsc Hout Hreg Hlocs Hfr p) as (Hn1 & Hn2 & _). done.
Qed.

Theorem call_fresh_body DD FD Θ S M E f locs vs ts xs e Lb Rb sup e0 :
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd, fd ∈ FD → fd_name fd = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  FreshPicks Θ S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  ∃ fd k A0 N0 Oc, fd ∈ FD ∧ fd_name fd = f ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    TValid DD FD (RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θ fd))) [k]) ∧
    ClauseComplete (RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θ fd))) [k]) ∧
    tconcl k = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc) ∧
    StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) A0 ∧
    SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) N0 ∧
    AEnvEq (ac_A Oc) A0 ∧ ac_N Oc = ∅ ∧ ac_U Oc = {[lty_loc (sch_res ts)]} ∧
    TValid DD FD (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) ∧
    ClauseComplete (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) ∧
    JudgEq (tconcl (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))
      (JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e0 (sch_res ts) Oc)) ∧
    (∀ p, (IsNode (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) p ↔ IsNode k p) ∧
          role_at (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) p = role_at k p).
Proof.
  intros Hsb Hfun Hok Hpk Hfr. pose proof Hfun as (fd & Hfd & Hname & _).
  destruct (Hok fd Hfd Hname) as (Nb & ks & Hv & Hcc).
  destruct (call_fresh_body_at DD FD Θ S M E f locs vs ts xs e Lb Rb sup e0 fd Nb ks Hsb Hfun Hfd Hname Hv Hcc Hpk Hfr)
    as (-> & k & A0 & N0 & Oc & -> & H). exists fd, k, A0, N0, Oc. split_and!; try done; apply H.
Qed.

(** The root as an equation: the freshened tree concludes the Freshen
    output at representatives pointwise equal to T-FunctionDef's, its input
    allocation environment still [A_b]'s ([StartedOnly]). This is the form
    lem:subst-loc ([lem_subst_loc]) and lem:sigma-split's [D₂] read. *)
Lemma JudgEq_exp_inv J Θ G A0 N0 U0 e τ Oc :
  JudgEq J (JExp (MkEJ Θ G (MkAlCtx A0 N0 U0) e τ Oc)) →
  ∃ A2 Ω2, AEnvEq A2 A0 ∧ AlCtxEq Ω2 Oc ∧ J = JExp (MkEJ Θ G (MkAlCtx A2 N0 U0) e τ Ω2).
Proof.
  destruct J as [[Θ' G' [A2 N2 U2] e' τ' Ω2]| | |]; simpl; try done.
  intros (H1 & H2 & (HA & HN & HU) & H4 & H5 & HO). simpl in *. subst. by exists A2, Ω2.
Qed.

Theorem call_fresh_body_exact DD FD Θ S M E f locs vs ts xs e Lb Rb sup e0 :
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd, fd ∈ FD → fd_name fd = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  FreshPicks Θ S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  ∃ fd t' A2 N0 Ω2, fd ∈ FD ∧ fd_name fd = f ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    TValid DD FD t' ∧ ClauseComplete t' ∧
    tconcl t' = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A2 N0 ∅) e0 (sch_res ts) Ω2) ∧
    StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) A2 ∧
    SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res ts)))) (loc_atom (lty_loc (sch_res ts))) N0 ∧
    AEnvEq (ac_A Ω2) A2 ∧ ac_N Ω2 = ∅ ∧ ac_U Ω2 = {[lty_loc (sch_res ts)]}.
Proof.
  intros Hsb Hfun Hok Hpk Hfr.
  destruct (call_fresh_body DD FD Θ S M E f locs vs ts xs e Lb Rb sup e0 Hsb Hfun Hok Hpk Hfr)
    as (fd & k & A0 & N0 & Oc & Hfd & Hname & Hts & Hxs & Hbody & _ & _ & _ & HA0 & HN0 & HAo & HNo & HUo & Hv & Hcc & Hc & _).
  destruct (JudgEq_exp_inv _ _ _ _ _ _ _ _ _ Hc) as (A2 & Ω2 & HA2 & (HOA & HON & HOU) & Hc').
  exists fd, (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k), A2, N0, Ω2. split_and!; try done.
  - by eapply StartedOnly_closed; [exact HA0|symmetry].
  - by rewrite HOA, HAo, HA2.
  - by rewrite HON.
  - by rewrite HOU.
Qed.
