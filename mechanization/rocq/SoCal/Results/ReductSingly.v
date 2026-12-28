(** * D-App: global binder uniqueness and scope discipline for the reduct

    def:singlybound for the exact reduct, isolated (item rp:singly) and
    back in its evaluation context [E[r']] (the whole reduct expression),
    against the configuration's declarations and bootstrap.

    [SinglyBound_replace] is the general statement: in [E[e₀]], replace a
    binder-free [e₀] by a scope-disciplined [e₁] whose binders are pairwise
    distinct and fresh (for [E[e₀]], the declarations and the bootstrap
    names), and every other atom or region of which is one of [e₀]. Then
    [E[e₁]] and [e₁] satisfy def:singlybound. Variable binders are not
    constrained; atom and region binders are counted separately, as the
    definition counts them. [dapp_singly] instantiates it at the D-App
    reduct ([reduct_scope_core]): the binders are Freshen's picks, the
    other names the call's. Names occurring only in the context stay
    where they were and are disjoint from the picks. *)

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
  Results.DAppTransport Results.FreshenInv Results.ScopeTransport Results.ReductScope.

Lemma atoms_of_NoDup l : NoDup l → NoDup (atoms_of l).
Proof.
  induction 1 as [|n l Hn Hnd IH]; [constructor|]. unfold atoms_of. simpl. destruct n as [L| |]; [|done|done].
  constructor; [|done]. intros HL. apply Hn. by apply elem_of_atoms_of in HL.
Qed.

Lemma regions_of_NoDup l : NoDup l → NoDup (regions_of l).
Proof.
  induction 1 as [|n l Hn Hnd IH]; [constructor|]. unfold regions_of. simpl. destruct n as [|R|]; [done| |done].
  constructor; [|done]. intros HR. apply Hn. by apply elem_of_regions_of in HR.
Qed.

Lemma atoms_of_perm l k : l ≡ₚ k → atoms_of l ≡ₚ atoms_of k.
Proof. unfold atoms_of. apply omap_Permutation. Qed.

Lemma regions_of_perm l k : l ≡ₚ k → regions_of l ≡ₚ regions_of k.
Proof. unfold regions_of. apply omap_Permutation. Qed.

(** ** Names and binders of a filled context *)

Lemma fill_names_inv E e e' n : n ∈ expr_names (fill E e) → n ∈ expr_names (fill E e') ∨ n ∈ expr_names e.
Proof.
  induction E as [|x t E IH e2]; cbn [fill expr_names]; [by right|]. intros Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
  apply elem_of_app in Hn as [Hn|Hn]; [left; right; set_solver|]. apply elem_of_app in Hn as [Hn|Hn].
  - destruct (IH Hn); [left; right; set_solver|by right].
  - left. right. set_solver.
Qed.

Lemma fill_binders_perm E e0 e : expr_binders e0 = [] →
  expr_binders (fill E e) ≡ₚ expr_binders (fill E e0) ++ expr_binders e.
Proof.
  intros H0. induction E as [|x t E IH e2]; simpl; [by rewrite H0|]. rewrite IH. by rewrite <-app_assoc, (Permutation_app_comm (expr_binders e)), app_assoc.
Qed.

Lemma elem_of_fill_binders E e0 e n : expr_binders e0 = [] →
  n ∈ expr_binders (fill E e) ↔ n ∈ expr_binders (fill E e0) ∨ n ∈ expr_binders e.
Proof. intros H0. rewrite (fill_binders_perm E e0 e H0). by rewrite elem_of_app. Qed.

(** ** Scope discipline in context *)

Lemma ScopeDisc_fill_replace E e0 e1 : expr_binders e0 = [] → ScopeDisc (fill E e0) → ScopeDisc e1 →
  (∀ n, n ∈ expr_binders e1 → n ∉ expr_names (fill E e0)) →
  (∀ n, n ∈ expr_names e1 → sort_of n ≠ 2 → n ∈ expr_names e0 ∨ n ∈ expr_binders e1) →
  ScopeDisc (fill E e1).
Proof.
  intros H0. induction E as [|x t E IH e2]; simpl; [done|]. intros (Hf & H2 & H12 & H21) H1 Hfr Hnm.
  assert (Hfr' : ∀ n, n ∈ expr_binders e1 → n ∉ expr_names (fill E e0)) by (intros n Hn Hm; apply (Hfr n Hn); set_solver).
  split_and!.
  - by apply IH.
  - done.
  - intros n Hn. apply elem_of_ar in Hn as [Hn Hs]. apply (elem_of_fill_binders E e0 e1 n H0) in Hn as [Hn|Hn].
    + by apply H12, elem_of_ar.
    + split; intros Hm; apply (Hfr n Hn); set_solver.
  - intros n Hn. destruct (H21 n Hn) as [Ht He]. split; [done|]. apply elem_of_ar in Hn as [Hn Hs].
    intros Hm. destruct (fill_names_inv E e1 e0 n Hm) as [Hm'|Hm']; [done|].
    destruct (Hnm n Hm' Hs) as [He0|Hb].
    + apply He. by apply expr_names_fill.
    + apply (Hfr n Hb). pose proof (proj1 binders_names e2 n Hn). set_solver.
Qed.

(** ** Declaration scope *)

Lemma quant_names_fd fd n : n ∈ quant_names (fd_scheme fd) → n ∈ fundecl_names fd ∧ sort_of n ≠ 2.
Proof.
  intros Hn. assert (H : ∃ q, q ∈ sch_quant (fd_scheme fd) ∧ (n = NAtom q.1 ∨ n = NRegion q.2)).
  { unfold quant_names in Hn. apply elem_of_app in Hn as [Hn|Hn].
    - apply elem_of_list_fmap in Hn as (a & -> & Ha). apply elem_of_list_fmap in Ha as (q & -> & Hq).
      exists q. split; [done|by left].
    - apply elem_of_list_fmap in Hn as (a & -> & Ha). apply elem_of_list_fmap in Ha as (q & -> & Hq).
      exists q. split; [done|by right]. }
  destruct H as (q & Hq & Hnq). split; [|by destruct Hnq as [->| ->]].
  unfold fundecl_names, scheme_names. apply elem_of_cons. right. apply elem_of_app. left. apply elem_of_app. left.
  apply elem_of_mjoin_fmap. exists q. split; [done|]. destruct Hnq as [->| ->]; set_solver.
Qed.

Lemma DeclScope_replace e e' FD : DeclScope e FD →
  (∀ n, n ∈ expr_names e' → sort_of n ≠ 2 → n ∈ expr_names e ∨ n ∉ fundecls_names FD) → DeclScope e' FD.
Proof.
  intros Hd Hn i fd Hi. destruct (Hd i fd Hi) as [Hq Hb].
  assert (Hfd : fd ∈ FD) by (by eapply elem_of_list_lookup_2).
  assert (Hiso : ∀ n, Isolated e FD i n → n ∈ fundecls_names FD → sort_of n ≠ 2 → Isolated e' FD i n).
  { intros n [Hne Hoth] HF Hs. split; [|done]. intros Hm. by destruct (Hn n Hm Hs). }
  split.
  - intros n Hnq. destruct (quant_names_fd fd n Hnq) as [HF Hs]. apply Hiso; [by apply Hq| |done].
    by apply (fundecl_names_sub FD fd).
  - intros n bd o Hs. destruct (Hb n bd o Hs) as (H1 & H2 & H3). split_and!; [done|done|].
    destruct (proj1 sites_binders _ _ _ _ Hs) as [Hbn Hsn]. apply Hiso; [done| |done].
    apply (body_names_fd FD fd); [done|]. by apply binders_names.
Qed.

(** ** The general replacement *)

Theorem SinglyBound_replace E e0 e1 FD Lb Rb :
  SinglyBoundAgainst (fill E e0) FD Lb Rb → expr_binders e0 = [] → ScopeDisc e1 → NoDup (expr_binders e1) →
  (∀ n, n ∈ expr_binders e1 → n ∉ expr_names (fill E e0) ∧ n ∉ fundecls_names FD ∧ n ≠ NAtom Lb ∧ n ≠ NRegion Rb) →
  (∀ n, n ∈ expr_names e1 → sort_of n ≠ 2 → n ∈ expr_names e0 ∨ n ∈ expr_binders e1) →
  SinglyBoundAgainst (fill E e1) FD Lb Rb.
Proof.
  intros (Ha & Hr & Hm & Hd) H0 HS1 Hnd Hfr Hnm.
  assert (HSD : ScopeDisc (fill E e0)) by (by eapply SinglyBound_ScopeDisc_main; split_and!).
  assert (Hdecl_atoms : ∀ a, a ∈ mjoin ((λ fd, (sch_quant (fd_scheme fd)).*1 ++ atoms_of (expr_binders (fd_body fd))) <$> FD) →
            NAtom a ∈ fundecls_names FD).
  { intros a (l & Ha' & (fd & -> & Hfd)%elem_of_list_fmap)%elem_of_list_join. apply elem_of_app in Ha' as [Ha'|Ha'].
    - apply (fundecl_names_sub FD fd); [done|]. apply elem_of_list_fmap in Ha' as (q & -> & Hq).
      refine (proj1 (quant_names_fd fd (NAtom q.1) _)). unfold quant_names. apply elem_of_app. left.
      apply elem_of_list_fmap_1. by apply elem_of_list_fmap_1.
    - apply (body_names_fd FD fd); [done|]. apply binders_names. by apply elem_of_atoms_of. }
  assert (Hdecl_regions : ∀ r, r ∈ mjoin ((λ fd, remove_dups (sch_quant (fd_scheme fd)).*2 ++ regions_of (expr_binders (fd_body fd))) <$> FD) →
            NRegion r ∈ fundecls_names FD).
  { intros r (l & Hr' & (fd & -> & Hfd)%elem_of_list_fmap)%elem_of_list_join. apply elem_of_app in Hr' as [Hr'|Hr'].
    - apply (fundecl_names_sub FD fd); [done|]. rewrite elem_of_remove_dups in Hr'. apply elem_of_list_fmap in Hr' as (q & -> & Hq).
      refine (proj1 (quant_names_fd fd (NRegion q.2) _)). unfold quant_names. apply elem_of_app. right.
      apply elem_of_list_fmap_1. by apply elem_of_list_fmap_1.
    - apply (body_names_fd FD fd); [done|]. apply binders_names. by apply elem_of_regions_of. }
  split_and!.
  - unfold sb_atoms in *. rewrite (atoms_of_perm _ _ (fill_binders_perm E e0 e1 H0)), atoms_of_app, <-app_assoc.
    rewrite (Permutation_app_comm (atoms_of (expr_binders e1))), app_assoc.
    apply NoDup_app. split_and!; [done| |by apply atoms_of_NoDup].
    intros a Hold Ha1. apply elem_of_atoms_of in Ha1. destruct (Hfr _ Ha1) as (Hx & HF & HL & _).
    apply elem_of_app in Hold as [Hold|Hold]; [apply Hx, binders_names; by apply elem_of_atoms_of|].
    apply elem_of_app in Hold as [Hold|Hold]; [apply HF; by apply Hdecl_atoms|].
    apply elem_of_list_singleton in Hold as ->. done.
  - unfold sb_regions in *. rewrite (regions_of_perm _ _ (fill_binders_perm E e0 e1 H0)), regions_of_app, <-app_assoc.
    rewrite (Permutation_app_comm (regions_of (expr_binders e1))), app_assoc.
    apply NoDup_app. split_and!; [done| |by apply regions_of_NoDup].
    intros r Hold Hr1. apply elem_of_regions_of in Hr1. destruct (Hfr _ Hr1) as (Hx & HF & _ & HR).
    apply elem_of_app in Hold as [Hold|Hold]; [apply Hx, binders_names; by apply elem_of_regions_of|].
    apply elem_of_app in Hold as [Hold|Hold]; [apply HF; by apply Hdecl_regions|].
    apply elem_of_list_singleton in Hold as ->. done.
  - apply ScopeDisc_MainScope_main. apply (ScopeDisc_fill_replace E e0 e1 H0 HSD HS1); [|done].
    intros n Hn. by destruct (Hfr n Hn).
  - apply (DeclScope_replace _ _ FD Hd). intros n Hn Hs. destruct (fill_names_inv E e1 e0 n Hn) as [H|H]; [by left|].
    destruct (Hnm n H Hs) as [He|Hb]; [left; by apply expr_names_fill|right; by destruct (Hfr n Hb) as (_ & ? & _)].
Qed.

(** The binder-free subject alone. *)
Lemma SinglyBound_fill_inner E e0 FD Lb Rb : expr_binders e0 = [] →
  SinglyBoundAgainst (fill E e0) FD Lb Rb → SinglyBoundAgainst e0 FD Lb Rb.
Proof.
  intros H0 (Ha & Hr & _ & Hd). split_and!.
  - unfold sb_atoms in *. rewrite H0. simpl. by apply NoDup_app in Ha as (_ & _ & ?).
  - unfold sb_regions in *. rewrite H0. simpl. by apply NoDup_app in Hr as (_ & _ & ?).
  - intros n bd o Hs. destruct (proj1 sites_binders _ _ _ _ Hs) as [Hb _]. rewrite H0 in Hb. by apply elem_of_nil in Hb.
  - apply (DeclScope_replace _ _ FD Hd). intros n Hn _. left. by apply expr_names_fill.
Qed.

(** ** At the D-App step *)

Lemma MDef_names DD Θ M l : MDef DD Θ M l →
  NAtom (loc_atom l) ∈ menv_names M ∧ NRegion (pos_region (loc_pos l)) ∈ menv_names M.
Proof.
  intros (c & π0 & π1 & τR & τ0 & c0 & Hk & _). unfold menv_names.
  assert (Hin : MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0) ∈ (map_to_list M).*1).
  { apply elem_of_list_fmap. exists (MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0), c0). split; [done|].
    by apply elem_of_map_to_list. }
  split; apply elem_of_list_join; exists (loc_names (MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0)));
    (split; [unfold loc_names, pos_names; simpl; set_solver|by apply elem_of_list_fmap_1]).
Qed.

Theorem dapp_singly DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf :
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
  vec_subst xs vs = Some θ → MDef DD Θ M (loc_root Lb Rb) →
  let r' := vsub θ (dapp_stage2 ts locs e1) in
  SinglyBoundAgainst r' FD Lb Rb ∧ SinglyBoundAgainst (fill E r') FD Lb Rb.
Proof.
  intros Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf Hθ Hboot r'.
  destruct (reduct_scope_core DD FD Θ S M E fn locs vs ts xs e sup e1 θ Lb Rb ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc t Ωc ks fd Nb kf
    Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hadq Hfd Hname Hvf Hccf Hθ) as (_ & HS & _ & Hb & Hnm).
  fold r' in HS, Hb, Hnm.
  destruct (MDef_names DD Θ M _ Hboot) as [HLb HRb]. simpl in HLb, HRb.
  assert (Hnd : NoDup (expr_binders r')) by (rewrite Hb; apply Hpk).
  assert (Hfr' : ∀ n, n ∈ expr_binders r' → n ∉ expr_names (fill E (EApp fn locs vs)) ∧ n ∉ fundecls_names FD ∧
             n ≠ NAtom Lb ∧ n ≠ NRegion Rb).
  { intros n Hn. rewrite Hb in Hn. split_and!.
    - by apply (pick_not_expr Θ S M E _ FD sup Hpk).
    - by apply (pick_not_fd Θ S M E _ FD sup Hpk).
    - intros ->. by apply (pick_not_menv Θ S M E _ FD sup Hpk _ Hn).
    - intros ->. by apply (pick_not_menv Θ S M E _ FD sup Hpk _ Hn). }
  assert (Hnm' : ∀ n, n ∈ expr_names r' → sort_of n ≠ 2 → n ∈ expr_names (EApp fn locs vs) ∨ n ∈ expr_binders r').
  { intros n Hn Hs. destruct (Hnm n Hn Hs) as [H|H]; [right; by rewrite Hb|by left]. }
  split.
  - apply (SinglyBound_replace CHole (EApp fn locs vs) r' FD Lb Rb); [|done|done|done| |done].
    + by apply (SinglyBound_fill_inner E).
    + intros n Hn. destruct (Hfr' n Hn) as (H1 & H2 & H3 & H4). split_and!; [|done|done|done].
      intros Hm. apply H1. by apply expr_names_fill.
  - by apply (SinglyBound_replace E (EApp fn locs vs) r' FD Lb Rb).
Qed.
