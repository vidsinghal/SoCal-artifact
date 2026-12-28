(** * D-App: the exact reduct's scope, binders and names

    At an actual D-App step ([dapp_state]'s hypotheses), the reduct is
    [r' = vsub θ (σ(Freshen_sup(body)))], read at the step's own supply,
    location substitution and simultaneous [vsub], not an α-variant.
    [reduct_scope_core]:
    - [ScopeDisc] of the σ-stage [σ(e₁)] and of [r'], so [MainScope r']
      (def:singlybound's main-expression scope);
    - [r']'s binders are exactly the supply, in order;
    - every atom or region of [r'] is a supply name or a name of the call
      [f [L⃗] v⃗]. The σ-stage's free names are read off its typing ([D₃] of
      [dapp_state], by [free_static]): its inputs name only the call's
      locations, the σ-images of the scheme's argument roots and of its
      result family. The values [vsub] substitutes are the call's
      arguments.

    Freshen's picks are pairwise distinct and fresh for the transition, so
    no pick is a free name of the body ([fr_scope]); σ keeps the picks'
    atoms (they are no scheme atom) and brings in only the call's names,
    which are no pick ([lm_scope]); [vsub] brings in only the arguments'
    names ([vsub_scope]). σ is not assumed injective. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause Results.InitPrereq Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Results.DAppDisjoint Results.TraceMap Results.TraceChain
  Results.CrealWF Results.Adequacy Results.DAppCensus Results.DAppDisjoint Results.Descent Results.TraceMap
  Results.TraceDom Results.TraceChain Results.DAppCfg Results.TransportDefs Results.Transport Results.PendingCensus
  Results.WritesIn Results.CallTransport Effects Results.Effects Results.StoreWF Alloc Resolve Results.Resolve
  Results.DAppTransport Results.FreshenInv Results.ScopeTransport.

(** ** Freshness of the picks *)

Section picks.
  Context (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) (FD : list FunDecl) (sup : list Name).
  Context (Hpk : FreshPicks Θ S M E r FD sup).

  Lemma pick_trans n : n ∈ sup → n ∉ transition_names S M (fill E r) FD.
  Proof. intros Hn. destruct Hpk as [_ H]. rewrite Forall_forall in H. apply (proj1 (H n Hn)). Qed.

  Lemma pick_not_expr n : n ∈ sup → n ∉ expr_names (fill E r).
  Proof. intros Hn H. apply (pick_trans n Hn). unfold transition_names. set_solver. Qed.

  Lemma pick_not_redex n : n ∈ sup → n ∉ expr_names r.
  Proof. intros Hn H. apply (pick_not_expr n Hn). by apply expr_names_fill. Qed.

  Lemma pick_not_fd n : n ∈ sup → n ∉ fundecls_names FD.
  Proof. intros Hn H. apply (pick_trans n Hn). unfold transition_names. set_solver. Qed.

  Lemma pick_not_menv n : n ∈ sup → n ∉ menv_names M.
  Proof. intros Hn H. apply (pick_trans n Hn). unfold transition_names. set_solver. Qed.

  Lemma pick_region n R : n ∈ sup → n = NRegion R → R ∉ dom Θ.
  Proof. intros Hn ->. destruct Hpk as [_ H]. rewrite Forall_forall in H. by apply (proj2 (H _ Hn)). Qed.
End picks.

Lemma fundecl_names_sub FD fd n : fd ∈ FD → n ∈ fundecl_names fd → n ∈ fundecls_names FD.
Proof. intros Hfd Hn. unfold fundecls_names. apply elem_of_list_join. exists (fundecl_names fd). split; [done|]. by apply elem_of_list_fmap_1. Qed.

Lemma body_names_fd FD fd n : fd ∈ FD → n ∈ expr_names (fd_body fd) → n ∈ fundecls_names FD.
Proof. intros Hfd Hn. apply (fundecl_names_sub FD fd); [done|]. unfold fundecl_names. set_solver. Qed.

(** ** The location substitution's names *)

Lemma ls_loc_names σ l n : n ∈ loc_names (ls_loc σ l) → n ∈ loc_names l ∨ n ∈ mjoin (loc_names <$> ls_targets σ).
Proof.
  unfold ls_loc. destruct (ls_pos σ (pos_region (loc_pos l))) as [ρ'|] eqn:E; [|by left].
  apply ls_pos_Some in E as (i & L & t & Hr & Ht & ->).
  assert (Htn : ∀ m, m ∈ loc_names t → m ∈ mjoin (loc_names <$> ls_targets σ)).
  { intros m Hm. apply elem_of_list_join. exists (loc_names t). split; [done|]. apply elem_of_list_fmap_1.
    by eapply elem_of_list_lookup_2. }
  unfold loc_names, pos_names. simpl. intros Hn. apply elem_of_cons in Hn as [->|Hn].
  - destruct (ls_atom_cases σ (pos_region (loc_pos l)) (loc_atom l)) as [->|(k & t' & _ & Ht' & ->)]; [left; by left|].
    right. apply elem_of_list_join. exists (loc_names t'). split; [by left|]. apply elem_of_list_fmap_1.
    by eapply elem_of_list_lookup_2.
  - apply elem_of_list_singleton in Hn as ->. right. apply Htn. unfold loc_names, pos_names. by right; left.
Qed.

(** A root of a well-formed σ goes to its own target. *)
Lemma ls_loc_root_target σ i q t : LSWF σ → ls_roots σ !! i = Some q → ls_targets σ !! i = Some t →
  ls_loc σ (loc_root q.1 q.2) = t.
Proof.
  intros Hwf Hr Ht. destruct q as [L R]. unfold loc_root. simpl.
  rewrite (ls_loc_root σ Hwf i L R t [] Hr Ht), pos_extend_nil. by destruct t.
Qed.

Lemma vsub_SubNamed_args xs vs θ n : vec_subst xs vs = Some θ → SubNamed θ n → n ∈ mjoin (val_names <$> vs).
Proof.
  unfold vec_subst. destruct (decide _) as [[Hl Hnd]|]; [|done]. intros [= <-] (x & v & Hx & Hn).
  apply elem_of_list_to_map_2, elem_of_zip_r in Hx. apply elem_of_list_join. exists (val_names v). split; [done|].
  by apply elem_of_list_fmap_1.
Qed.

(** ** The reduct *)

Theorem reduct_scope_core DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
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
  vec_subst xs vs = Some θ →
  let r' := vsub θ (dapp_stage2 ts locs e1) in
  ScopeDisc (dapp_stage2 ts locs e1) ∧ ScopeDisc r' ∧ MainScope r' ∧ expr_binders r' = sup ∧
  (∀ n, n ∈ expr_names r' → sort_of n ≠ 2 → n ∈ sup ∨ n ∈ expr_names (EApp fn locs vs)).
Proof.
  intros Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf Hθ r'.
  pose proof Hfl as (fd' & Hfd' & Hname' & Hts & Hxs & Hbody & Huniq).
  assert (Hlocs : ∀ n, n ∈ mjoin (loc_names <$> locs) → n ∈ expr_names (EApp fn locs vs)).
  { intros n Hn. simpl. right. apply elem_of_app. by left. }
  assert (Hargs : ∀ n, n ∈ mjoin (val_names <$> vs) → n ∈ expr_names (EApp fn locs vs)).
  { intros n Hn. simpl. right. apply elem_of_app. by right. }
  (* Freshen *)
  assert (Hfr' : fr [] e sup = Some (e1, [])).
  { unfold freshen in Hfr. destruct (fr [] e sup) as [[e0 [|? ?]]|]; try done. by injection Hfr as ->. }
  assert (HS1 : ScopeDisc e1).
  { apply (proj1 fr_scope e [] sup e1 [] Hfr'); [by intros ? ? ?%elem_of_nil|apply Hpk|].
    intros q m Hq Hs Hm ->. simpl in Hq. apply (pick_not_fd Θ S M E _ FD sup Hpk m Hq).
    apply (body_names_fd FD fd'); [done|]. rewrite Hbody. by apply FreeIn_names. }
  assert (Hb1 : expr_binders e1 = sup) by exact (freshen_binders _ _ _ Hfr).
  (* σ *)
  set (σ := dapp_sigma ts locs).
  assert (Hkeep : ∀ l, NAtom (loc_atom l) ∈ expr_binders e1 → loc_atom (ls_loc σ l) = loc_atom l).
  { intros l Hl. apply ls_loc_atom_not_root. rewrite Hb1 in Hl. intros Hq. simpl in Hq.
    apply elem_of_list_fmap in Hq as (q & Hq & Hqin).
    apply (qname_not_sup Θ S M E (EApp fn locs vs) FD sup fd' ts (NAtom (loc_atom l)) Hpk Hfd' Hts); [|done].
    exists q. split; [done|]. left. by rewrite Hq. }
  assert (HY : ∀ n, n ∈ ar (expr_binders e1) → n ∉ mjoin (loc_names <$> ls_targets σ)).
  { intros n Hn Hl. apply elem_of_ar in Hn as [Hn _]. rewrite Hb1 in Hn.
    apply (pick_not_redex Θ S M E _ FD sup Hpk n Hn). by apply Hlocs. }
  assert (HS2 : ScopeDisc (dapp_stage2 ts locs e1)).
  { unfold dapp_stage2. rewrite (proj1 (lm_expr_ls σ)).
    exact (proj1 (lm_scope (ls_loc σ) _ (ls_loc_names σ)) e1 HS1 Hkeep HY). }
  assert (Hb2 : expr_binders (dapp_stage2 ts locs e1) = sup).
  { unfold dapp_stage2. rewrite (proj1 (lm_expr_ls σ)). rewrite (proj1 (lm_binders (ls_loc σ) _ (ls_loc_names σ)) e1 Hkeep).
    exact Hb1. }
  (* vsub *)
  assert (HnS : ∀ n, n ∈ ar (expr_binders (dapp_stage2 ts locs e1)) → ¬ SubNamed θ n).
  { intros n Hn Hs. apply elem_of_ar in Hn as [Hn _]. rewrite Hb2 in Hn.
    apply (pick_not_redex Θ S M E _ FD sup Hpk n Hn). apply Hargs. by eapply vsub_SubNamed_args. }
  assert (HS3 : ScopeDisc r') by exact (proj1 vsub_scope _ θ HS2 HnS).
  assert (Hb3 : expr_binders r' = sup) by (unfold r'; rewrite (proj1 (proj1 vsub_binders_calls _ _)); exact Hb2).
  split_and!; [done|done|by apply ScopeDisc_MainScope_main|done|].
  (* the names: the σ-stage's free names from its typing [D₃] *)
  destruct (dapp_state DD FD Θ S M E fn locs vs ts xs e sup e1 Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf) as (k & A2 & N0 & Ω2 & _ & H).
  cbv zeta in H. destruct H as (HD3v & HD3cc & HD3c & HSO & HAin & _ & HNin & HUin & _).
  pose proof (free_static (DD := DD) (FD := FD) _ HD3v HD3cc) as HFS. rewrite HD3c in HFS. specialize (HFS HS2).
  (* the call's output location and the result region *)
  destruct Ωc as [Ac' Nc' Uc']. pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hr & _). simpl in Hr.
  destruct Hr as (Hfl0 & _ & Hla & _ & _ & Hty & Hout & _).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl0 Hfl) as (-> & -> & ->).
  assert (Hlo : lty_loc t ∈ locs) by (eapply elem_of_list_lookup_2; exact Hout).
  assert (Hfdeq : fd = fd') by (by apply Huniq). subst fd'.
  assert (HRR : res_region ts ≠ pos_region (loc_pos (lty_loc t))).
  { destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
    destruct (call_separation FD E fn locs vs Lb Rb Θ S M sup i fd (lty_loc t) Hsb Hi Hpk Hlo) as (HR'q & _).
    rewrite Hts in HR'q. destruct HSF as (_ & _ & (q & Hq & Hres)). intros Heq. apply HR'q.
    rewrite <-Heq, Hres. simpl. apply elem_of_list_fmap. exists q. split; [done|].
    by eapply elem_of_list_lookup_2. }
  assert (Hout_names : ∀ n, n ∈ loc_names (lty_loc t) → n ∈ mjoin (loc_names <$> locs)).
  { intros n Hn. apply elem_of_list_join. exists (loc_names (lty_loc t)). split; [done|]. by apply elem_of_list_fmap_1. }
  assert (Hwfσ : LSWF σ).
  { apply dapp_sigma_wf; [destruct HSF as (Hql & _); lia| |done].
    pose proof Hvf as Hvf'. apply adequacy_FunDef in Hvf' as (Hr' & _). destruct Hr' as (_ & _ & Hnd & _).
    by rewrite <-Hts. }
  (* the σ-image of a scheme argument root is the call's argument location *)
  assert (Harg : ∀ a, a ∈ sch_args ts → ∀ n, n ∈ loc_names (ls_loc σ (lty_loc a)) → n ∈ mjoin (loc_names <$> locs)).
  { intros a Ha n Hn. destruct HSF as (Hql & Hargs' & _). apply elem_of_list_lookup in Ha as (i & Hi).
    destruct (Hargs' i a Hi) as (q & Hq & Hl). rewrite Hl in Hn.
    assert (Hi' : i < length locs) by (apply lookup_lt_Some in Hi; lia).
    destruct (lookup_lt_is_Some_2 locs i Hi') as [ti Hti].
    rewrite (ls_loc_root_target σ i q ti Hwfσ Hq Hti) in Hn. apply elem_of_list_join. exists (loc_names ti).
    split; [done|]. apply elem_of_list_fmap_1. by eapply elem_of_list_lookup_2. }
  assert (Hstatic : ∀ n, StaticOcc (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd))) ∅)
      (sl_alctx (res_atom ts) (res_region ts) (loc_atom (lty_loc t)) (pos_region (loc_pos (lty_loc t)))
        (pos_path (loc_pos (lty_loc t))) (MkAlCtx A2 N0 ∅)) n → sort_of n ≠ 2 → n ∈ mjoin (loc_names <$> locs)).
  { intros n Hn Hs. unfold StaticOcc in Hn. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in Hn.
    destruct Hn as [Hn|[Hn|[Hn|[Hn|[Hn|Hn]]]]].
    - apply elem_of_tenv_names in Hn as (x & t' & Hx & [->|Hn]); [done|].
      rewrite lookup_fmap in Hx. destruct (tc_G (fun_ctx fd) !! x) as [a|] eqn:Ea; [|done]. injection Hx as <-.
      unfold fun_ctx in Ea. simpl in Ea. apply elem_of_list_to_map_2, elem_of_zip_r in Ea. rewrite Hts in Ea.
      by apply (Harg a Ea).
    - apply elem_of_locset_names in Hn as (l & Hl & Hn). apply elem_of_map in Hl as (l0 & -> & Hl0).
      unfold fun_ctx in Hl0. simpl in Hl0. apply elem_of_list_to_set, elem_of_list_fmap in Hl0 as (a & -> & Ha).
      rewrite Hts in Ha. by apply (Harg a Ha).
    - apply elem_of_cenv_names in Hn as (l & le & Hl & _). by rewrite lookup_empty in Hl.
    - rewrite HAin in Hn. unfold sl_aenv in Hn. apply AEnvOcc_insert in Hn as [->|[Hn|Hn]].
      + apply Hout_names. unfold loc_names, pos_names. by right; left.
      + destruct Hn as (q & L0 & Hq & ->). unfold sl_tgt in Hq. destruct HSO as (τR & _ & HA2).
        pose proof (HA2 (res_region ts)) as HR. pose proof (HA2 (pos_region (loc_pos (lty_loc t)))) as HR'.
        rewrite lookup_singleton in HR. rewrite lookup_singleton_ne in HR' by done.
        destruct (strip_prefix _ q) as [q0|].
        * destruct (A2 !! res_region ts) as [[|f]|] eqn:EA; simpl in HR; try done.
          destruct (f q0) as [L1|] eqn:Ef; simpl in Hq; [|done]. injection Hq as <-. rewrite HR in Ef.
          unfold fam_const in Ef. destruct (decide _); [|done]. injection Ef as <-. unfold sl_atom.
          rewrite decide_True by done. apply Hout_names. by left.
        * destruct (A2 !! pos_region (loc_pos (lty_loc t))) as [s|]; [done|]. done.
      + apply AEnvOcc_delete in Hn as (R0 & s & _ & HA & _). apply lookup_delete_Some in HA as [HR0 HA].
        destruct HSO as (τR & _ & HA2).
        pose proof (HA2 R0) as H0. rewrite lookup_singleton_ne in H0 by done. by rewrite HA in H0.
    - apply elem_of_locset_names in Hn as (l & Hl & Hn). apply HNin in Hl as (πc & _ & ->).
      unfold loc_names, pos_names in Hn. simpl in Hn. apply Hout_names. unfold loc_names, pos_names.
      apply elem_of_cons in Hn as [->|Hn]; [by left|]. apply elem_of_list_singleton in Hn as ->. by right; left.
    - apply elem_of_locset_names in Hn as (l & Hl & _). rewrite HUin in Hl. by apply not_elem_of_empty in Hl. }
  intros n Hn Hs. destruct (proj1 names_split r' n Hn Hs) as [Hb|Hf]; [rewrite Hb3 in Hb; by left|right].
  destruct (proj1 vsub_FreeIn_d _ θ n Hf) as [Hf2|(x & v & Hx & _ & Hv)].
  - apply Hlocs. apply (Hstatic n); [exact (HFS n Hf2 Hs)|done].
  - apply Hargs. apply (vsub_SubNamed_args xs vs θ n Hθ). by exists x, v.
Qed.
