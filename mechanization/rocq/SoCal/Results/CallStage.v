(** * D-App's location substitution at a typed call: [D₂] and [D₃]

    At an actual D-App step [⟨Θ; S; M; E[f [locs] vs]⟩ → …] ([inv_app])
    whose call is typed by an actual T-App node at the same [Θ], the
    freshened body's derivation ([call_fresh_body]) meets the
    seven conditions of lem:subst-loc at [σ_out = [L^R ↦ L'_out^{R'_out.π}]]
    ([subst_loc_conditions]):
    1. [R'_out] occurs in neither the freshened body nor its six inputs;
    2. [L'_out] likewise;
    3. the target avoids the freshened body's binders;
    4. the freshened body neither binds [R] nor starts it ([start_sub_bound]);
    5. every T-LetLoc-After node of the freshened tree at [R.ε] has a
       location at [R.ε] in its own input pending set ([after_root_of_out],
       on the freshened tree itself);
    6. [typeAt(τ_{R'_out}, π) = τ_R]: T-App's output-type premise with the
       scheme agreement;
    7. a started family at [R]: T-FunctionDef's input.
    [call_stage] then applies lem:subst-loc ([D₂]) and lem:sigma-split's
    ss:carry ([D₃]): a valid, clause-complete derivation of [σ]'s image of
    the freshened body — the term D-App's second stage computes,
    [dapp_stage2] — at [σ]'s image of [Γ_b], [Σ_b], [σ_out]'s images of
    [C_b], [A_b], [N_b], [U_b] and the outputs, its result at the call's
    output location. D-App's third stage, the argument substitution, and
    the reduct's typing are not part of it.

    The surrounding hypotheses of [call_stage] are exactly: the step; the
    T-App node, valid, at the step's [Θ]; [SinglyBoundAgainst] at the
    configuration's term; every declaration named [f] typed by a valid,
    clause-complete T-FunctionDef node at [Θ]; region adequacy's scheme
    agreement at every declaration. [call_stage_at] adds one given
    T-FunctionDef node of the declaration named [f]; [call_stage_dapp]
    takes D-App's premises it reads in place of the step. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound.

Lemma FunctionLookup_unique FD f ts xs e ts' xs' e' :
  FunctionLookup FD f ts xs e → FunctionLookup FD f ts' xs' e' → ts = ts' ∧ xs = xs' ∧ e = e'.
Proof.
  intros (fd & Hfd & Hn & <- & <- & <- & Hu) (fd' & Hfd' & Hn' & <- & <- & <- & _).
  by rewrite (Hu fd' Hfd' Hn').
Qed.

(** The names Freshen writes are supply names or free in its input. *)
Lemma freshen_names sup e e' : freshen sup e = Some e' →
  ∀ n, n ∈ expr_names e' → sort_of n ≠ 2 → n ∈ sup ∨ FreeIn n e.
Proof.
  unfold freshen. destruct (fr [] e sup) as [[e0 [|? ?]]|] eqn:E; intros H; try done. injection H as <-.
  intros n Hn Hs. destruct (proj1 fr_names _ _ _ _ _ E ltac:(by intros ? ? ?%elem_of_nil) n Hn Hs) as [H|(m & Hm & ->)];
    [by left|by right].
Qed.

Lemma started_only_started DD Θ R L A : StartedOnly DD Θ R L A → ∃ f, A !! R = Some (Started f).
Proof.
  intros (τR & _ & HA). specialize (HA R). rewrite lookup_singleton in HA.
  destruct (A !! R) as [[|f]|]; simpl in HA; try done. by exists f.
Qed.

Lemma qname_not_sup Θc S M E r FD sup fd ts n :
  FreshPicks Θc S M E r FD sup → fd ∈ FD → fd_scheme fd = ts → QName ts n → n ∉ sup.
Proof.
  intros Hpk Hfd <- Hq Hn. apply (pick_fresh_fd _ _ _ _ _ _ _ _ fd Hpk Hn Hfd). by apply qname_scheme.
Qed.

Lemma res_quant_name ts : SchemeForm ts →
  QName ts (NAtom (loc_atom (lty_loc (sch_res ts)))) ∧ QName ts (NRegion (pos_region (loc_pos (lty_loc (sch_res ts))))).
Proof.
  intros Hsf. split; apply res_qname; [done| |done|]; unfold lty_names, loc_names, pos_names; set_solver.
Qed.

Lemma atoms_of_elem a l : a ∈ atoms_of l → NAtom a ∈ l.
Proof. unfold atoms_of. intros (n & Hn & Hs)%elem_of_list_omap. destruct n; simplify_eq; done. Qed.

(** ** lem:function-result-root-pending at the source's hypotheses *)

(** At declaration [i] of a configuration's term satisfying
    [SinglyBoundAgainst] (the program's binder uniqueness and declaration
    scope), a valid, clause-complete T-FunctionDef node's body child: every
    T-LetLoc-After node of it at the result root has a location there in
    its own input pending set. [WfDecl] is not needed. *)
Theorem lem_function_result_root_pending DD FD Θ e Lb Rb i fd Nb ks :
  SinglyBoundAgainst e FD Lb Rb → FD !! i = Some fd →
  TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  ∃ k, ks = [k] ∧ AllNodes (AfterOK (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))) k.
Proof.
  intros Hsb Hi Hv Hcc. pose proof Hv as Hv'. apply adequacy_FunDef in Hv' as (Hr & _). destruct Hr as (HSF & _).
  destruct (res_quant_name _ HSF) as [HLq HRq].
  apply (function_result_root_pending DD FD Θ fd Nb ks Hv Hcc (sb_body_atoms _ _ _ _ Hsb i fd Hi)).
  - intros Ha. apply (body_binder_not_scheme _ _ _ _ Hsb i fd (NAtom (loc_atom (lty_loc (sch_res (fd_scheme fd)))))); [done|by apply atoms_of_elem|done|by apply qname_scheme].
  - intros Hn. apply (body_binder_not_scheme _ _ _ _ Hsb i fd _ Hi Hn); [done|by apply qname_scheme].
Qed.

(** ** The seven conditions *)

Section conds.
  Context (DD : Decls) (FD : list FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx).
  Context (fn : Var) (locs : list Loc) (vs : list Val) (ts : Scheme) (e : Expr).
  Context (Lb : Atom) (Rb : Region) (sup : list Name) (e1 : Expr) (lout : Loc).
  Context (Hsb : SinglyBoundAgainst (fill E (EApp fn locs vs)) FD Lb Rb).
  Context (Hpk : FreshPicks Θ S M E (EApp fn locs vs) FD sup) (Hfr : freshen sup e = Some e1).
  Context (Hlo : lout ∈ locs).
  Notation L := (loc_atom (lty_loc (sch_res ts))).
  Notation R := (pos_region (loc_pos (lty_loc (sch_res ts)))).
  Notation L' := (loc_atom lout).
  Notation R' := (pos_region (loc_pos lout)).
  Notation π := (pos_path (loc_pos lout)).

  Theorem subst_loc_conditions fd k t' A2 N0 Ω2 :
    fd ∈ FD → fd_name fd = fn → fd_scheme fd = ts → fd_body fd = e →
    SchemeForm ts →
    TValid DD FD k → ClauseComplete k →
    (∃ A0 Oc, tconcl k = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e (sch_res ts) Oc) ∧ StartedOnly DD Θ R L A0) →
    TValid DD FD t' → ClauseComplete t' →
    tconcl t' = JExp (MkEJ Θ (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A2 N0 ∅) e1 (sch_res ts) Ω2) →
    StartedOnly DD Θ R L A2 → SeedSet DD Θ R L N0 → ac_N Ω2 = ∅ → ac_U Ω2 = {[lty_loc (sch_res ts)]} →
    (∃ τro, Θ !! R' = Some τro ∧ TypeAt DD τro π (lty_ty (sch_res ts))) →
    Θ !! R = Some (lty_ty (sch_res ts)) →
    (* 1 *) ¬ (NRegion R' ∈ expr_names e1 ∨
                StaticOcc (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A2 N0 ∅) (NRegion R')) ∧
    (* 2 *) ¬ (NAtom L' ∈ expr_names e1 ∨
                StaticOcc (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A2 N0 ∅) (NAtom L')) ∧
    (* 3 *) TargetAvoids (MkLoc L' (MkPos R' π)) e1 ∧
    (* 4 *) NRegion R ∉ expr_binders e1 ∧ R ∉ start_regions e1 ∧
    (* 5 *) AllNodes (AfterOK R) t' ∧
    (* 6 *) (∃ τR τR', Θ !! R = Some τR ∧ Θ !! R' = Some τR' ∧ TypeAt DD τR' π τR) ∧
    (* 7 *) (∃ f, A2 !! R = Some (Started f)).
  Proof.
    intros Hfd Hname Hts Hbody HSF Hvk Hcck (A0 & Oc & Hck & HA0) Hv' Hcc' Hc' HA2 HN0 HNo HUo (τro & HR' & Hτ) HΘR.
    destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
    destruct (call_separation FD E fn locs vs Lb Rb Θ S M sup i fd lout Hsb Hi Hpk Hlo) as (HR'q & HL'q & HR's & HL's).
    rewrite Hts in HR'q, HL'q.
    assert (Hbin : expr_binders e1 = sup) by (by apply (freshen_binders sup e)).
    (* every name the freshened body or its inputs carry is a supply name or a scheme name *)
    assert (Hsd : ScopeDisc e) by (rewrite <-Hbody; by eapply SinglyBound_ScopeDisc_body).
    pose proof (free_static (DD := DD) (FD := FD) k Hvk Hcck) as HFS. rewrite Hck in HFS. simpl in HFS.
    assert (Hnm : ∀ n, n ∈ expr_names e1 ∨ StaticOcc (MkTyCtx (tc_G (fun_ctx fd)) (tc_S (fun_ctx fd)) ∅) (MkAlCtx A2 N0 ∅) n →
              sort_of n ≠ 2 → n ∈ sup ∨ QName ts n).
    { intros n [Hn|Hn] Hs.
      - destruct (freshen_names sup e e1 Hfr n Hn Hs) as [H|H]; [by left|right].
        rewrite <-Hts. apply (fun_inputs_names DD Θ fd A0 N0); [by rewrite Hts|by rewrite Hts|by rewrite Hts| |done].
        by apply HFS.
      - right. rewrite <-Hts. apply (fun_inputs_names DD Θ fd A2 N0); [by rewrite Hts|by rewrite Hts|by rewrite Hts|done|done]. }
    assert (HqR : ∀ r, QName ts (NRegion r) → r ∈ (sch_quant ts).*2).
    { intros r (q & Hq & [[=]|[= ->]]). apply elem_of_list_fmap. by exists q. }
    assert (HqA : ∀ a, QName ts (NAtom a) → a ∈ (sch_quant ts).*1).
    { intros a (q & Hq & [[= ->]|[=]]). apply elem_of_list_fmap. by exists q. }
    destruct (res_quant_name ts HSF) as [HLq HRq].
    assert (HLs : NAtom L ∉ sup) by (eapply qname_not_sup; [exact Hpk|exact Hfd|exact Hts|exact HLq]).
    assert (HRs : NRegion R ∉ sup) by (eapply qname_not_sup; [exact Hpk|exact Hfd|exact Hts|exact HRq]).
    assert (H4a : NRegion R ∉ expr_binders e1) by (by rewrite Hbin).
    split_and!.
    - intros Hn. destruct (Hnm _ Hn ltac:(done)) as [H|H]; [done|]. by apply HR'q, HqR.
    - intros Hn. destruct (Hnm _ Hn ltac:(done)) as [H|H]; [done|]. by apply HL'q, HqA.
    - intros n Hn. rewrite Hbin. unfold loc_names, pos_names in Hn. simpl in Hn.
      apply elem_of_cons in Hn as [->|Hn]; [done|]. apply elem_of_list_singleton in Hn as ->. done.
    - done.
    - intros Hst. apply H4a. apply (start_sub_bound DD FD t' _ _ _ _ _ _ Hv' Hcc' Hc'); [|done].
      apply (started_only_no_unstarted DD Θ R L A2 HA2).
    - apply (after_root_of_out DD FD t' _ _ _ _ _ _ R L Hv' Hcc' Hc').
      + intros Ha. apply HLs. rewrite <-Hbin. by apply atoms_of_elem.
      + done.
      + intros l Hl. rewrite HNo in Hl. by apply elem_of_empty in Hl.
      + intros l Hl _. rewrite HUo in Hl. by apply elem_of_singleton in Hl as ->.
    - by exists (lty_ty (sch_res ts)), τro.
    - by apply (started_only_started DD Θ R L A2).
  Qed.
End conds.

(** ** [D₂] and [D₃] at the step *)

(** At a D-App step whose call is typed by a T-App node at the same [Θ]: the
    step's freshened body [e₁] has the freshened tree [t'] (built from the
    selected declaration's body child [k], [call_fresh_body]); lem:subst-loc
    at [σ_out] gives [D₂ = sl_tree … t']; lem:sigma-split's ss:carry gives
    [D₃ = rl_tree σ_par D₂], deriving [dapp_stage2 ts locs e₁], the term the
    step substitutes its arguments into.
    - [call_stage_dapp]: at D-App's premises that the stage reads (the
      lookup, the scheme's form, the call's length and prefix consistency,
      the supply and its Freshen result) and a given T-FunctionDef
      derivation of the called declaration, whose body child [k] the
      freshened tree is built from;
    - [call_stage_at]: at a D-App step (its premises by inversion) and a
      given T-FunctionDef derivation;
    - [call_stage]: at a D-App step, the derivation the hypothesis on [FD]
      provides. *)
Theorem call_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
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
  ts0 = ts ∧ lty_ty t = lty_ty (sch_res ts) ∧ locs !! length (sch_args ts) = Some lout ∧
  ∃ k A2 N0 Ω2,
    (* the declaration and its body child *)
    Nb = ∅ ∧ kf = [k] ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    (* the freshened tree: the step's Freshen stage *)
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    TValid DD FD t' ∧ ClauseComplete t' ∧
    tconcl t' = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A2 N0 ∅) e1 (sch_res ts) Ω2) ∧
    StartedOnly DD Θ (res_region ts) (res_atom ts) A2 ∧ SeedSet DD Θ (res_region ts) (res_atom ts) N0 ∧
    AEnvEq (ac_A Ω2) A2 ∧ ac_N Ω2 = ∅ ∧ ac_U Ω2 = {[lty_loc (sch_res ts)]} ∧
    AllNodes (AfterOK (res_region ts)) t' ∧
    (* D₂: lem:subst-loc at σ_out *)
    let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
    let D2 := sl_tree (res_atom ts) (res_region ts) L' R' π t' in
    TValid DD FD D2 ∧ ClauseComplete D2 ∧
    tconcl D2 = JExp (sl_ej (res_atom ts) (res_region ts) L' R' π
      (MkEJ Θ (fun_ctx fd) (MkAlCtx A2 N0 ∅) e1 (sch_res ts) Ω2)) ∧
    (* D₃: ss:carry, deriving D-App's location-substitution stage *)
    let σ := dapp_sigma ts locs in
    let D3 := rl_tree (par_loc σ (res_region ts) R') D2 in
    TValid DD FD D3 ∧ ClauseComplete D3 ∧
    tconcl D3 =
      JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                     (sl_cenv (res_atom ts) (res_region ts) L' R' π ∅))
        (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A2 N0 ∅))
        (dapp_stage2 ts locs e1) (MkLTy (lty_ty (sch_res ts)) lout)
        (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2)).
Proof.
  intros Hfl HSF Hll Hcons' Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf lout.
  destruct Ωc as [Ac' Nc' Uc'].
  pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hr & _). simpl in Hr.
  destruct Hr as (Hfl0 & _ & Hla & _ & _ & Hty & Hout & HTy & _).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl0 Hfl) as (-> & -> & ->).
  assert (Hlo : locs !! length (sch_args ts) = Some lout) by (rewrite <-Hla; exact Hout).
  assert (Hlout : lout ∈ locs) by (by eapply elem_of_list_lookup_2).
  destruct (call_fresh_body_at DD FD Θ S M E fn locs vs ts xs e Lb Rb sup e1 fd Nb kf Hsb Hfl Hfd Hname Hvf Hccf Hpk Hfr)
    as (-> & k & A0 & N0 & Oc & -> & Hfts & Hxs & Hbody & Hck & HA0 & HN0 & HAo & HNo & HUo & Hv' & Hcc' & Hc' & _).
  destruct (JudgEq_exp_inv _ _ _ _ _ _ _ _ _ Hc') as (A2 & Ω2 & HA2 & (HOA & HON & HOU) & Hc2).
  assert (HA2' : StartedOnly DD Θ (res_region ts) (res_atom ts) A2)
    by (eapply StartedOnly_closed; [exact HA0|by symmetry]).
  assert (HAo2 : AEnvEq (ac_A Ω2) A2) by (rewrite HOA, HAo; by symmetry).
  assert (HNo2 : ac_N Ω2 = ∅) by (by rewrite HON).
  assert (HUo2 : ac_U Ω2 = {[lty_loc (sch_res ts)]}) by (by rewrite HOU).
  assert (Hvk : TValid DD FD k) by (by eapply (TValid_child _ _ 0)).
  assert (Hcck : ClauseComplete k) by (by eapply (ClauseComplete_child _ _ 0)).
  destruct HTy as (τro & HR' & Hτ). rewrite Hty in Hτ.
  destruct (Hadq fd Hfd) as [Hag HΘR]. rewrite Hfts in Hag, HΘR.
  destruct (subst_loc_conditions DD FD Θ S M E fn locs vs ts e Lb Rb sup e1 lout Hsb Hpk Hfr Hlout
    fd k (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) A2 N0 Ω2 Hfd Hname Hfts Hbody HSF Hvk Hcck
    (ex_intro _ A0 (ex_intro _ Oc (conj Hck HA0))) Hv' Hcc' Hc2 HA2' HN0 HNo2 HUo2
    (ex_intro _ τro (conj HR' Hτ)) HΘR) as (C1 & C2 & C3 & C4a & C4b & C5 & C6 & C7).
  destruct (lem_subst_loc DD FD (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k) Θ (tc_G (fun_ctx fd))
    (tc_S (fun_ctx fd)) ∅ A2 N0 ∅ e1 (sch_res ts) Ω2 (res_atom ts) (res_region ts) (loc_atom lout)
    (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) Hv' Hcc' Hc2 C1 (or_intror C2) C3 C4a C4b C5 C6 C7)
    as (HD2v & HD2cc & HD2c).
  assert (Hlen : length (sch_quant ts) = length locs).
  { pose proof HSF as Hsf. unfold SchemeForm in Hsf. destruct Hsf as (Hql & _). rewrite Hql, Hll. lia. }
  destruct (sigma_par_carry_call_core DD FD Θ Θ S M E fn locs vs ts xs e Lb Rb sup e1 lout fd A2 N0 Ω2
    (sl_tree (res_atom ts) (res_region ts) (loc_atom lout) (pos_region (loc_pos lout)) (pos_path (loc_pos lout))
      (subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k))
    Hsb Hfl Hok Hpk Hfr Hlen Hcons' Hlo (app_args_TyAt DD FD ts xs e Θ _ _ fn locs vs t _ ks Happ) Hag Hfd Hname
    HA2' HN0 HD2v HD2cc HD2c) as (HD3v & HD3cc & HD3c).
  cbv zeta. split_and!; try done. exists k, A2, N0, Ω2. split_and!; try done.
Qed.

Theorem call_stage_at DD FD Θ S M E fn locs vs Θ' S' M' r' Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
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
  ∃ ts xs e sup e1 θ k A2 N0 Ω2,
    (* the step *)
    FunctionLookup FD fn ts xs e ∧ FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧
    vec_subst xs vs = Some θ ∧ Θ' = Θ ∧ S' = S ∧ M' = M ∧ r' = vsub θ (dapp_stage2 ts locs e1) ∧
    dapp_prepare FD fn locs vs sup = Some r' ∧
    ts0 = ts ∧ lty_ty t = lty_ty (sch_res ts) ∧ locs !! length (sch_args ts) = Some lout ∧
    (* the declaration and its body child *)
    Nb = ∅ ∧ kf = [k] ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    (* the freshened tree: the step's Freshen stage *)
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    TValid DD FD t' ∧ ClauseComplete t' ∧
    tconcl t' = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A2 N0 ∅) e1 (sch_res ts) Ω2) ∧
    StartedOnly DD Θ (res_region ts) (res_atom ts) A2 ∧ SeedSet DD Θ (res_region ts) (res_atom ts) N0 ∧
    AEnvEq (ac_A Ω2) A2 ∧ ac_N Ω2 = ∅ ∧ ac_U Ω2 = {[lty_loc (sch_res ts)]} ∧
    AllNodes (AfterOK (res_region ts)) t' ∧
    (* D₂: lem:subst-loc at σ_out *)
    let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
    let D2 := sl_tree (res_atom ts) (res_region ts) L' R' π t' in
    TValid DD FD D2 ∧ ClauseComplete D2 ∧
    tconcl D2 = JExp (sl_ej (res_atom ts) (res_region ts) L' R' π
      (MkEJ Θ (fun_ctx fd) (MkAlCtx A2 N0 ∅) e1 (sch_res ts) Ω2)) ∧
    (* D₃: ss:carry, deriving D-App's location-substitution stage *)
    let σ := dapp_sigma ts locs in
    let D3 := rl_tree (par_loc σ (res_region ts) R') D2 in
    TValid DD FD D3 ∧ ClauseComplete D3 ∧
    tconcl D3 =
      JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                     (sl_cenv (res_atom ts) (res_region ts) L' R' π ∅))
        (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A2 N0 ∅))
        (dapp_stage2 ts locs e1) (MkLTy (lty_ty (sch_res ts)) lout)
        (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2)).
Proof.
  intros Hstep Happ Hsb Hok Hadq Hfd Hname Hvf Hccf lout.
  destruct (inv_app _ _ _ _ _ _ _ _ _ _ _ Hstep)
    as (ts & xs & e & quant & args & res & sup & e1 & θ & Hfl & Hts & HSF & Hlvx & Hlxa & Hll & Hcons & _ & Hpk & Hfr & Hθ &
        -> & -> & -> & ->).
  assert (Hll' : length locs = length (sch_args ts) + 1) by (by subst ts).
  assert (Hcons' : ∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) by (subst ts; exact Hcons).
  destruct (call_stage_dapp DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll' Hcons' Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf) as (H1 & H2 & H3 & k & A2 & N0 & Ω2 & H).
  assert (Hprep : dapp_prepare FD fn locs vs sup = Some (vsub θ (dapp_stage2 ts locs e1))).
  { apply dapp_prepare_spec. exists ts, xs, e, e1, θ. split_and!; [by apply function_lookup_agree|exact Hfr|exact Hθ|done]. }
  exists ts, xs, e, sup, e1, θ, k, A2, N0, Ω2. cbv zeta in *. split_and!; try done; apply H.
Qed.

Theorem call_stage DD FD Θ S M E fn locs vs Θ' S' M' r' Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks :
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  TValid DD FD (RNode (MkTLabel (RApp ts0 xs0 ef0)
    (JExp (MkEJ Θ (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EApp fn locs vs) t Ωc))) ks) →
  SinglyBoundAgainst (fill E (EApp fn locs vs)) FD Lb Rb →
  (∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (∀ fd, fd ∈ FD → SchemeAgree DD Θ (fd_scheme fd)) →
  let lout := lty_loc t in
  ∃ ts xs e sup e1 θ fd k A2 N0 Ω2,
    (* the step *)
    FunctionLookup FD fn ts xs e ∧ FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧
    vec_subst xs vs = Some θ ∧ Θ' = Θ ∧ S' = S ∧ M' = M ∧ r' = vsub θ (dapp_stage2 ts locs e1) ∧
    dapp_prepare FD fn locs vs sup = Some r' ∧
    ts0 = ts ∧ lty_ty t = lty_ty (sch_res ts) ∧ locs !! length (sch_args ts) = Some lout ∧
    (* the declaration and its body child *)
    fd ∈ FD ∧ fd_name fd = fn ∧ fd_scheme fd = ts ∧ fd_params fd = xs ∧ fd_body fd = e ∧
    TValid DD FD (RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θ fd))) [k]) ∧
    ClauseComplete (RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θ fd))) [k]) ∧
    (* the freshened tree: the step's Freshen stage *)
    let t' := subst_fresh_tree sup (tc_G (fun_ctx fd)) e Θ k in
    TValid DD FD t' ∧ ClauseComplete t' ∧
    tconcl t' = JExp (MkEJ Θ (fun_ctx fd) (MkAlCtx A2 N0 ∅) e1 (sch_res ts) Ω2) ∧
    StartedOnly DD Θ (res_region ts) (res_atom ts) A2 ∧ SeedSet DD Θ (res_region ts) (res_atom ts) N0 ∧
    AEnvEq (ac_A Ω2) A2 ∧ ac_N Ω2 = ∅ ∧ ac_U Ω2 = {[lty_loc (sch_res ts)]} ∧
    AllNodes (AfterOK (res_region ts)) t' ∧
    (* D₂: lem:subst-loc at σ_out *)
    let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
    let D2 := sl_tree (res_atom ts) (res_region ts) L' R' π t' in
    TValid DD FD D2 ∧ ClauseComplete D2 ∧
    tconcl D2 = JExp (sl_ej (res_atom ts) (res_region ts) L' R' π
      (MkEJ Θ (fun_ctx fd) (MkAlCtx A2 N0 ∅) e1 (sch_res ts) Ω2)) ∧
    (* D₃: ss:carry, deriving D-App's location-substitution stage *)
    let σ := dapp_sigma ts locs in
    let D3 := rl_tree (par_loc σ (res_region ts) R') D2 in
    TValid DD FD D3 ∧ ClauseComplete D3 ∧
    tconcl D3 =
      JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                     (sl_cenv (res_atom ts) (res_region ts) L' R' π ∅))
        (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A2 N0 ∅))
        (dapp_stage2 ts locs e1) (MkLTy (lty_ty (sch_res ts)) lout)
        (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω2)).
Proof.
  intros Hstep Happ Hsb Hok Hadq lout.
  destruct (inv_app _ _ _ _ _ _ _ _ _ _ _ Hstep) as (ts & xs & e & _ & _ & _ & _ & _ & _ & Hfl & _).
  pose proof Hfl as (fd & Hfd & Hname & _).
  destruct (Hok fd Hfd Hname) as (Nb & kf & Hvf & Hccf).
  destruct (call_stage_at DD FD Θ S M E fn locs vs Θ' S' M' r' Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hstep Happ Hsb Hok Hadq Hfd Hname Hvf Hccf)
    as (ts1 & xs1 & e1' & sup & e1 & θ & k & A2 & N0 & Ω2 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H8' & H9 & H10 & H11 &
        -> & -> & H).
  exists ts1, xs1, e1', sup, e1, θ, fd, k, A2, N0, Ω2. cbv zeta in *. split_and!; try done; apply H.
Qed.
