(** * Transition freshness, supplies, and the substitution steps: facts

    - [fresh_transition_iff]: freshness for a transition is avoidance of
      one finite list of names: [S], [M], [E[r]], [FD], and [dom Θ] for
      regions. [fresh_picks_exist]: picks of any sorts exist, pairwise
      distinct and each fresh. These are runtime objects. Nothing here
      concerns static allocation families, which can hold infinitely many
      atoms.
    - D-App: [dapp_prepare_spec] exposes the three stages. Under fresh
      picks, [dapp_avoidance] gives the following.
      - The freshened body's binders are the supply, and the freshened
        body is α-equivalent to the declared one.
      - [σ] renames no binder and moves no target into a binder's scope.
      - The argument substitution captures nothing.
      - The contractum's binders are the supply, and its calls are the
        body's.

      [dapp_sigma_wf]: [σ] is well formed from D-App's prefix premise and
      the declaration's distinct quantified atoms.
    - D-Case: [case_inst_defined]; [case_atoms] (each annotation atom
      becomes its fresh atom, nothing else changes); [case_nocapture]
      (under [ScopeDisc] and fresh atoms).
    - D-Let-Val: [letval_spec] and [letval_FreeIn] for the capture-avoiding
      [letval_inst], with no hypothesis; [letval_fast_agree] for the simple
      [letval_fast] under [NoCapture], which [letval_nocapture] obtains from
      [ScopeDisc] and a value with no free variable.
    - [dapp_stage3_casubst]: D-App's simple last stage is a capture-avoiding
      substitution under fresh picks. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Results.Names Envs Rename Results.Rename
  Subst Results.Subst CASubst Results.CASubst Prepare.

(** ** Freshness *)

Lemma theta_names_dom Θ R : NRegion R ∈ theta_names Θ ↔ R ∈ dom Θ.
Proof.
  unfold theta_names. rewrite elem_of_list_fmap, elem_of_dom. split.
  - intros (R' & [= <-] & HR). apply elem_of_list_fmap in HR as ([R'' τ] & -> & Hin).
    apply elem_of_map_to_list in Hin. by eexists.
  - intros [τ Hτ]. exists R. split; [done|]. apply elem_of_list_fmap. exists (R, τ). split; [done|].
    by apply elem_of_map_to_list.
Qed.

Theorem fresh_transition_iff Θ S M E r FD a :
  FreshForTransition Θ S M E r FD a ↔ a ∉ transition_names S M (fill E r) FD ++ theta_names Θ.
Proof.
  unfold FreshForTransition, Fresh. rewrite elem_of_app. split.
  - intros [H1 H2] [H|H]; [done|]. destruct a as [| R |]; try (by apply elem_of_list_fmap in H as (? & [=] & _)).
    by apply (H2 R eq_refl), theta_names_dom.
  - intros H. split; [intros H'; apply H; by left|]. intros R -> HR. apply H. right. by apply theta_names_dom.
Qed.

Lemma fresh_of_sort (n : Name) (avoid : list Name) : ∃ a, sort_of a = sort_of n ∧ a ∉ avoid.
Proof.
  destruct n.
  - eexists. split; [|apply fresh_atom_exists]. done.
  - eexists. split; [|apply fresh_region_exists]. done.
  - eexists. split; [|apply fresh_var_exists]. done.
Qed.

Lemma names_exist (avoid tmpl : list Name) : ∃ picks, SameSorts picks tmpl ∧ NoDup picks ∧ ∀ a, a ∈ picks → a ∉ avoid.
Proof.
  induction tmpl as [|n tmpl IH].
  - exists []. split_and!; [constructor|constructor|set_solver].
  - destruct IH as (picks & Hs & Hnd & Hav). destruct (fresh_of_sort n (avoid ++ picks)) as (a & Ha & Hfa).
    exists (a :: picks). split_and!; [by constructor| |].
    + constructor; [|done]. intros Hin. apply Hfa. apply elem_of_app. by right.
    + intros b [->|Hb]%elem_of_cons; [intros Hin; apply Hfa; apply elem_of_app; by left|by apply Hav].
Qed.

(** Picks of any sorts exist, distinct and fresh for the transition. *)
Theorem fresh_picks_exist Θ S M E r FD (tmpl : list Name) :
  ∃ picks, SameSorts picks tmpl ∧ FreshPicks Θ S M E r FD picks.
Proof.
  destruct (names_exist (transition_names S M (fill E r) FD ++ theta_names Θ) tmpl) as (picks & Hs & Hnd & Hav).
  exists picks. split; [done|]. split; [done|]. apply Forall_forall. intros a Ha. by apply fresh_transition_iff, Hav.
Qed.

(** A fresh name avoids the whole context-filled term, not only the redex. *)
Lemma expr_names_fill E e n : n ∈ expr_names e → n ∈ expr_names (fill E e).
Proof. induction E as [|x t E IH e2]; simpl; [done|]. intros Hn. apply elem_of_cons. right. set_solver. Qed.

Lemma fresh_redex Θ S M E r FD a : FreshForTransition Θ S M E r FD a → a ∉ expr_names r.
Proof. intros [H _] Hin. apply H. unfold transition_names. apply elem_of_app. right. apply elem_of_app. right.
  apply elem_of_app. left. by apply expr_names_fill. Qed.

Lemma fresh_fds Θ S M E r FD a : FreshForTransition Θ S M E r FD a → a ∉ fundecls_names FD.
Proof. intros [H _] Hin. apply H. unfold transition_names. set_solver. Qed.

(** ** Scope discipline *)

Lemma ScopeDisc_fill E e : ScopeDisc (fill E e) → ScopeDisc e.
Proof. induction E as [|x t E IH e2]; simpl; [done|]. intros (H & _). by apply IH. Qed.

(** ** D-App *)

Lemma function_lookup_names FD f ts xs body :
  function_lookup FD f = Some (ts, xs, body) →
  (∀ n, n ∈ expr_names body → n ∈ fundecls_names FD) ∧ (∀ n, n ∈ scheme_names ts → n ∈ fundecls_names FD).
Proof.
  unfold function_lookup. destruct (head (filter _ FD)) as [fd|] eqn:E; simpl; [|done]. intros [= <- <- <-].
  apply head_filter_Some in E as [Hfd _].
  assert (Hsub : ∀ n, n ∈ fundecl_names fd → n ∈ fundecls_names FD).
  { intros n Hn. unfold fundecls_names. apply elem_of_mjoin_fmap. by exists fd. }
  split; intros n Hn; apply Hsub; unfold fundecl_names; set_solver.
Qed.

Theorem dapp_prepare_spec FD f locs args sup e' :
  dapp_prepare FD f locs args sup = Some e' ↔
  ∃ ts xs body e1 θ, function_lookup FD f = Some (ts, xs, body) ∧ dapp_stage1 sup body = Some e1 ∧
    vec_subst xs args = Some θ ∧ e' = vsub θ (dapp_stage2 ts locs e1).
Proof.
  unfold dapp_prepare, dapp_stage3. split.
  - destruct (function_lookup FD f) as [[[ts xs] body]|]; simpl; [|done].
    destruct (dapp_stage1 sup body) as [e1|] eqn:E1; simpl; [|done].
    destruct (vec_subst xs args) as [θ|] eqn:E2; simpl; [|done]. intros [= <-]. by exists ts, xs, body, e1, θ.
  - intros (ts & xs & body & e1 & θ & -> & E1 & E2 & ->). simpl. rewrite E1. simpl. by rewrite E2.
Qed.

Theorem dapp_defined FD f locs args sup ts xs body :
  function_lookup FD f = Some (ts, xs, body) → SameSorts sup (expr_binders body) →
  length xs = length args → NoDup xs → is_Some (dapp_prepare FD f locs args sup).
Proof.
  intros Hf Hs Hl Hnd. destruct (proj2 (freshen_defined sup body) Hs) as [e1 He1].
  destruct (vec_subst_Some xs args Hl Hnd) as [θ Hθ]. eexists. apply dapp_prepare_spec.
  by exists ts, xs, body, e1, θ.
Qed.

(** [σ] is well formed: D-App's prefix premise, and the declaration's
    pairwise-distinct quantified atoms (T-FunctionDef). *)
Theorem dapp_sigma_wf ts locs :
  length (sch_quant ts) = length locs → NoDup (sch_quant ts).*1 →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  LSWF (dapp_sigma ts locs).
Proof.
  intros Hl Hnd Hpre. split_and!; [done|done|done|]. simpl.
  intros i k ri rk ti tk Hi Hk Hti Htk Hr.
  assert (i = k) as ->; [|congruence].
  apply (NoDup_lookup (sch_quant ts).*1 i k ri.1); [done| |]; rewrite list_lookup_fmap; [by rewrite Hi|by rewrite Hk, Hr].
Qed.

Lemma vec_subst_range xs vs θ x v : vec_subst xs vs = Some θ → θ !! x = Some v → v ∈ vs.
Proof.
  unfold vec_subst. destruct (decide _) as [[Hl _]|]; [|done]. intros [= <-] Hx.
  apply elem_of_list_to_map_2 in Hx. apply elem_of_zip_r in Hx. done.
Qed.

(** Under fresh picks, the pipeline is capture-free at every stage. *)
Theorem dapp_avoidance Θ S M E FD f locs args sup ts xs body e1 :
  FreshPicks Θ S M E (EApp f locs args) FD sup → function_lookup FD f = Some (ts, xs, body) →
  dapp_stage1 sup body = Some e1 →
  expr_binders e1 = sup ∧ alpha [] body e1 ∧
  LSApplicable (dapp_sigma ts locs) e1 ∧ expr_binders (dapp_stage2 ts locs e1) = sup ∧
  (∀ θ, vec_subst xs args = Some θ → NoCapture θ (dapp_stage2 ts locs e1)) ∧
  ∀ e', dapp_stage3 xs args (dapp_stage2 ts locs e1) = Some e' → expr_binders e' = sup.
Proof.
  intros [Hnd Hfr] Hf He1. rewrite Forall_forall in Hfr.
  destruct (function_lookup_names _ _ _ _ _ Hf) as [Hbody Hsch].
  assert (Hav : ∀ n, n ∈ sup → n ∉ fundecls_names FD ∧ n ∉ expr_names (EApp f locs args)).
  { intros n Hn. split; [by eapply fresh_fds, Hfr|by eapply fresh_redex, Hfr]. }
  pose proof (freshen_binders _ _ _ He1) as Hb.
  assert (Happ : LSApplicable (dapp_sigma ts locs) e1).
  { intros n Hn Hσ. rewrite Hb in Hn. destruct (Hav n Hn) as [H1 H2]. unfold ls_names in Hσ. simpl in Hσ.
    apply elem_of_app in Hσ as [Hσ|Hσ].
    - apply H1, Hsch. unfold scheme_names. apply elem_of_app. by left.
    - apply H2. cbn [expr_names]. right. apply elem_of_app. by left. }
  assert (Hb2 : expr_binders (dapp_stage2 ts locs e1) = sup) by (unfold dapp_stage2; by rewrite (proj1 (ls_expr_binders _) e1 Happ)).
  split_and!.
  - done.
  - apply (freshen_alpha sup); [done|done|]. intros n Hn Hin. by apply (proj1 (Hav n Hin)), Hbody.
  - done.
  - done.
  - intros θ Hθ n Hn x v Hx Hv. rewrite Hb2 in Hn. apply (proj2 (Hav n Hn)). cbn [expr_names]. right.
    apply elem_of_app. right. apply elem_of_mjoin_fmap. exists v. split; [by eapply vec_subst_range|done].
  - intros e' He'. unfold dapp_stage3 in He'. destruct (vec_subst xs args) as [θ|]; [|done]. simpl in He'.
    injection He' as <-. by rewrite (proj1 (proj1 vsub_binders_calls _ θ)).
Qed.

(** The contractum calls exactly what the declared body calls. *)
Corollary dapp_calls sup body ts locs xs args e1 e' :
  dapp_stage1 sup body = Some e1 → dapp_stage3 xs args (dapp_stage2 ts locs e1) = Some e' →
  NoDup sup → (∀ n, n ∈ expr_names body → n ∉ sup) → expr_calls e' = expr_calls body.
Proof.
  intros H1 H3 Hnd Hav. unfold dapp_stage3 in H3. destruct (vec_subst xs args) as [θ|]; [|done]. simpl in H3.
  injection H3 as <-. rewrite (proj2 (proj1 vsub_binders_calls _ θ)). unfold dapp_stage2.
  rewrite (proj2 (proj1 (ls_expr_fv_calls _) _)).
  pose proof (freshen_alpha _ _ _ H1 Hnd Hav) as Ha. clear -Ha.
  revert Ha. generalize (@nil (Name * Name)). revert e1.
  apply (Expr_ind' (λ e, ∀ e1 Γ, alpha Γ e e1 → expr_calls e1 = expr_calls e)
    (λ p, ∀ p1 Γ, alpha_pat Γ p p1 → pat_calls p1 = pat_calls p)); simpl.
  - intros v [] Γ H; done.
  - intros f locs args [] Γ H; try done. by destruct H as [-> _].
  - intros K l args [] Γ H; done.
  - intros x t e1 e2 IH1 IH2 [] Γ H; try done. destruct H as (_ & H1 & H2). simpl. by rewrite (IH1 _ _ H1), (IH2 _ _ H2).
  - intros l le e IH [] Γ H; try done. destruct H as (_ & _ & H). simpl. by rewrite (IH _ _ H).
  - intros R τ e IH [] Γ H; try done. destruct H as (_ & H). simpl. by rewrite (IH _ _ H).
  - intros v pats IH [] Γ H; try done. destruct H as [_ H]. simpl. revert pats0 H.
    induction IH as [|p ps IHp _ IHps]; intros [|p' ps'] H; simpl in *; try done.
    destruct H as [Hp Hps]. by rewrite (IHp _ _ Hp), (IHps _ Hps).
  - intros K bs e IH [K' bs' e'] Γ (_ & _ & H). simpl. by rewrite (IH _ _ H).
Qed.

(** ** D-Case *)

Theorem case_inst_defined bs Lfs poss e :
  length Lfs = length bs → length poss = length bs → NoDup (binder_atoms bs) → NoDup Lfs → NoDup bs.*1 →
  is_Some (case_inst bs Lfs poss e).
Proof.
  intros H1 H2 H3 H4 H5. unfold case_inst. rewrite decide_True by done.
  destruct (vec_subst_Some bs.*1 (case_vals Lfs poss)) as [θ Hθ].
  { rewrite length_fmap. unfold case_vals. rewrite length_zip_with. lia. }
  { done. }
  rewrite Hθ. simpl. by eexists.
Qed.

Lemma case_ren_SortOK bs Lfs : SortOK (case_ren bs Lfs).
Proof.
  unfold case_ren, SortOK. apply Forall_forall. intros [a b] Hab. apply elem_of_zip_l in Hab as Ha.
  apply elem_of_zip_r in Hab as Hb. apply elem_of_list_fmap in Ha as (L & -> & _).
  apply elem_of_list_fmap in Hb as (L' & -> & _). done.
Qed.

Lemma case_ren_rights bs Lfs n : n ∈ (case_ren bs Lfs).*2 → ∃ L, n = NAtom L ∧ L ∈ Lfs.
Proof.
  unfold case_ren. intros Hn. apply elem_of_list_fmap in Hn as ([a b] & -> & Hab). apply elem_of_zip_r in Hab.
  apply elem_of_list_fmap in Hab as (L & -> & HL). by exists L.
Qed.

(** The atom replacement, with fresh atoms that no binder of the branch
    takes: every free occurrence is renamed, and the result's free
    occurrences are exactly the renamed ones. *)
Theorem case_atoms bs Lfs e :
  (∀ L, L ∈ Lfs → NAtom L ∉ expr_binders e) →
  (∀ n0, FreeIn n0 e → FreeIn (ren_lookup (case_ren bs Lfs) n0) (rn (case_ren bs Lfs) e)) ∧
  (∀ n, FreeIn n (rn (case_ren bs Lfs) e) → ∃ n0, FreeIn n0 e ∧ n = ren_lookup (case_ren bs Lfs) n0).
Proof.
  intros HL. split.
  - intros n0 Hf. apply (proj1 rn_FreeIn_a); [apply case_ren_SortOK| |done].
    intros n Hn Hr. destruct (case_ren_rights _ _ _ Hr) as (L & -> & HLin). by apply (HL L).
  - intros n Hf. by apply (proj1 rn_FreeIn_d); [apply case_ren_SortOK|].
Qed.

(** No capture at D-Case: the substituted location values name a fresh
    atom and the scrutinee's region, which no binder of the branch takes
    by [ScopeDisc]. *)
Theorem case_nocapture v pats k K bs e ls Lfs poss θ :
  ScopeDisc (ECase v pats) → pats !! k = Some (PClause K bs e) → v = VLoc ls →
  (∀ ρ, ρ ∈ poss → pos_region ρ = pos_region (loc_pos ls)) →
  (∀ L, L ∈ Lfs → NAtom L ∉ expr_binders e) →
  vec_subst bs.*1 (case_vals Lfs poss) = Some θ → NoCapture θ (rn (case_ren bs Lfs) e).
Proof.
  intros (_ & Hsc & _) Hk -> Hposs HL Hθ n Hn x w Hx Hw.
  rewrite (proj1 (proj1 rn_binders_calls _ _)) in Hn.
  pose proof (vec_subst_range _ _ _ _ _ Hθ Hx) as Hwin. unfold case_vals in Hwin.
  apply elem_of_lookup_zip_with in Hwin as (h & L & ρ & -> & HLh & Hρh).
  simpl in Hw. unfold loc_names, pos_names in Hw. apply elem_of_cons in Hw as [->|Hw].
  - by apply (HL L); [eapply elem_of_list_lookup_2|].
  - apply elem_of_list_singleton in Hw as ->. simpl in Hn.
    apply (Hsc k _ Hk (NRegion (pos_region ρ))).
    + simpl. apply elem_of_list_filter. split; [done|]. apply elem_of_app. by right.
    + simpl. unfold loc_names, pos_names. rewrite (Hposs ρ); [set_solver|by eapply elem_of_list_lookup_2].
Qed.

(** ** D-Let-Val *)

(** [letval_inst] is a capture-avoiding substitution, with no hypothesis. *)
Theorem letval_spec x v e2 : CaSubst {[x := v]} e2 (letval_inst x v e2).
Proof. apply csub_spec. Qed.

(** Its free occurrences: [e₂]'s other than [x], and [v]'s where [x] is free. *)
Theorem letval_FreeIn x v e2 n :
  FreeIn n (letval_inst x v e2) ↔ (FreeIn n e2 ∧ n ≠ NVar x) ∨ (FreeIn (NVar x) e2 ∧ n ∈ val_names v).
Proof.
  unfold letval_inst. rewrite csub_FreeIn. split.
  - intros [[Hf Hx]|(y & w & Hy & Hf & Hw)].
    + left. split; [done|]. intros ->. specialize (Hx x eq_refl). by rewrite lookup_singleton in Hx.
    + apply lookup_singleton_Some in Hy as [<- <-]. by right.
  - intros [[Hf Hne]|[Hf Hn]].
    + left. split; [done|]. intros y ->. rewrite lookup_singleton_ne; [done|congruence].
    + right. exists x, v. split_and!; [by rewrite lookup_singleton|done|done].
Qed.

(** The simple substitution meets the specification when no binder of
    [e₂] names a name of [v]; [ScopeDisc] and a value with no free
    variable are one way to obtain that. *)
Theorem letval_nocapture x t v e2 :
  ScopeDisc (ELet x t (EVal v) e2) → val_fv v = [] → NoCapture {[x := v]} e2.
Proof.
  intros (_ & _ & _ & Hsc) Hfv n Hn y w Hy Hw. apply lookup_singleton_Some in Hy as [<- <-].
  destruct (decide (sort_of n = 2)) as [Hs|Hs].
  - destruct n as [L|R|z]; try done. destruct v as [z'|l]; simpl in Hw, Hfv; [discriminate|].
    unfold loc_names, pos_names in Hw. set_solver.
  - apply (Hsc n); [apply elem_of_list_filter; by split|]. exact Hw.
Qed.

Corollary letval_fast_agree x v e2 :
  NoCapture {[x := v]} e2 → CaSubst {[x := v]} e2 (letval_fast x v e2) ∧ alpha [] (letval_fast x v e2) (letval_inst x v e2).
Proof. intros Hc. split; [by apply vsub_casub|by apply vsub_csub_alpha]. Qed.

(** D-Case: the fast variant agrees with [case_inst] up to α-equivalence
    where [case_nocapture]'s conditions hold. *)
Corollary case_fast_agree bs Lfs poss e θ :
  vec_subst bs.*1 (case_vals Lfs poss) = Some θ → NoCapture θ (rn (case_ren bs Lfs) e) →
  CaSubst θ (rn (case_ren bs Lfs) e) (vsub θ (rn (case_ren bs Lfs) e)) ∧
  alpha [] (vsub θ (rn (case_ren bs Lfs) e)) (csub θ (rn (case_ren bs Lfs) e)).
Proof. intros _ Hc. split; [by apply vsub_casub|by apply vsub_csub_alpha]. Qed.

(** D-App's last stage: under fresh picks, [vsub] gives a capture-avoiding
    substitution. *)
Theorem dapp_stage3_casubst Θ S M E FD f locs args sup ts xs body e1 e' :
  FreshPicks Θ S M E (EApp f locs args) FD sup → function_lookup FD f = Some (ts, xs, body) →
  dapp_stage1 sup body = Some e1 → dapp_stage3 xs args (dapp_stage2 ts locs e1) = Some e' →
  ∃ θ, vec_subst xs args = Some θ ∧ CaSubst θ (dapp_stage2 ts locs e1) e' ∧
    alpha [] e' (csub θ (dapp_stage2 ts locs e1)).
Proof.
  intros Hf Hl H1 H3. destruct (dapp_avoidance _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Hl H1) as (_ & _ & _ & _ & Hnc & _).
  unfold dapp_stage3 in H3. destruct (vec_subst xs args) as [θ|] eqn:Eθ; [|done]. simpl in H3. injection H3 as <-.
  exists θ. split_and!; [done|by apply vsub_casub, Hnc|by apply vsub_csub_alpha, Hnc].
Qed.

(** ** The renamings of D-LetLoc-* and D-LetRegion *)

(** With a fresh target, every free occurrence of [L] becomes [L_f], every
    other free occurrence stays, and nothing is captured. *)
Theorem atom_rename_spec La Lf e :
  NAtom Lf ∉ expr_binders e →
  (FreeIn (NAtom La) e → FreeIn (NAtom Lf) (atom_rename La Lf e)) ∧
  (∀ n, n ≠ NAtom La → FreeIn n e → FreeIn n (atom_rename La Lf e)) ∧
  (∀ n, FreeIn n (atom_rename La Lf e) → (n = NAtom Lf ∧ FreeIn (NAtom La) e) ∨ (n ≠ NAtom La ∧ FreeIn n e)).
Proof.
  intros Hf. assert (HS : SortOK [(NAtom La, NAtom Lf)]) by (repeat constructor).
  assert (Hb : ∀ n, n ∈ expr_binders e → n ∉ [(NAtom La, NAtom Lf)].*2) by (intros n Hn; simpl; set_solver).
  split_and!.
  - intros H. pose proof (proj1 rn_FreeIn_a e _ _ HS Hb H) as H'. simpl in H'. by rewrite decide_True in H'.
  - intros n Hn H. pose proof (proj1 rn_FreeIn_a e _ _ HS Hb H) as H'. simpl in H'. by rewrite decide_False in H'.
  - intros n H. destruct (proj1 rn_FreeIn_d e _ _ HS H) as (n0 & Hf0 & ->). simpl.
    destruct (decide (NAtom La = n0)) as [<-|Hne]; [by left|right; split; [congruence|done]].
Qed.

Theorem region_rename_spec R Rf e :
  NRegion Rf ∉ expr_binders e →
  (FreeIn (NRegion R) e → FreeIn (NRegion Rf) (region_rename R Rf e)) ∧
  (∀ n, n ≠ NRegion R → FreeIn n e → FreeIn n (region_rename R Rf e)) ∧
  (∀ n, FreeIn n (region_rename R Rf e) → (n = NRegion Rf ∧ FreeIn (NRegion R) e) ∨ (n ≠ NRegion R ∧ FreeIn n e)).
Proof.
  intros Hf. assert (HS : SortOK [(NRegion R, NRegion Rf)]) by (repeat constructor).
  assert (Hb : ∀ n, n ∈ expr_binders e → n ∉ [(NRegion R, NRegion Rf)].*2) by (intros n Hn; simpl; set_solver).
  split_and!.
  - intros H. pose proof (proj1 rn_FreeIn_a e _ _ HS Hb H) as H'. simpl in H'. by rewrite decide_True in H'.
  - intros n Hn H. pose proof (proj1 rn_FreeIn_a e _ _ HS Hb H) as H'. simpl in H'. by rewrite decide_False in H'.
  - intros n H. destruct (proj1 rn_FreeIn_d e _ _ HS H) as (n0 & Hf0 & ->). simpl.
    destruct (decide (NRegion R = n0)) as [<-|Hne]; [by left|right; split; [congruence|done]].
Qed.

(** A target fresh for the transition is no binder of the term. *)
Lemma fresh_not_binder Θ S M E r FD a : FreshForTransition Θ S M E r FD a → a ∉ expr_binders r.
Proof. intros Hf Hb. apply (fresh_redex _ _ _ _ _ _ _ Hf). by apply expr_binders_names. Qed.

(** ** From transition freshness *)

(** D-LetLoc-*'s fresh atom is no binder of the continuation. *)
Corollary atom_rename_fresh Θ S M E FD l le e Lf :
  FreshForTransition Θ S M E (ELetLoc l le e) FD (NAtom Lf) → NAtom Lf ∉ expr_binders e.
Proof. intros Hf Hb. apply (fresh_not_binder _ _ _ _ _ _ _ Hf). simpl. by right. Qed.

(** D-LetRegion's fresh region is no binder of the body. *)
Corollary region_rename_fresh Θ S M E FD R τ e Rf :
  FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf) → NRegion Rf ∉ expr_binders e.
Proof. intros Hf Hb. apply (fresh_not_binder _ _ _ _ _ _ _ Hf). simpl. by right. Qed.

(** D-Case's fresh atoms are no binders of the selected branch, so
    [case_atoms] and [case_nocapture] apply. *)
Corollary case_atoms_fresh Θ S M E FD v pats k K bs e Lfs :
  FreshPicks Θ S M E (ECase v pats) FD (NAtom <$> Lfs) → pats !! k = Some (PClause K bs e) →
  ∀ L, L ∈ Lfs → NAtom L ∉ expr_binders e.
Proof.
  intros [_ Hf] Hk L HL Hb. rewrite Forall_forall in Hf.
  apply (fresh_not_binder _ _ _ _ _ _ _ (Hf (NAtom L) ltac:(apply elem_of_list_fmap; by exists L))).
  simpl. apply elem_of_list_join. exists (pat_binders_names (PClause K bs e)). split.
  - simpl. apply elem_of_app. by right.
  - apply elem_of_list_In, in_map_iff. exists (PClause K bs e). split; [done|]. apply elem_of_list_In.
    by eapply elem_of_list_lookup_2.
Qed.

Corollary case_nocapture_fresh Θ S M E FD v pats k K bs e ls Lfs poss θ :
  FreshPicks Θ S M E (ECase v pats) FD (NAtom <$> Lfs) → ScopeDisc (ECase v pats) →
  pats !! k = Some (PClause K bs e) → v = VLoc ls →
  (∀ ρ, ρ ∈ poss → pos_region ρ = pos_region (loc_pos ls)) →
  vec_subst bs.*1 (case_vals Lfs poss) = Some θ → NoCapture θ (rn (case_ren bs Lfs) e).
Proof.
  intros Hf Hsc Hk Hv Hposs Hθ. eapply case_nocapture; try done. by eapply case_atoms_fresh.
Qed.

(** D-Case's capture-avoiding helper: its result is a capture-avoiding
    substitution of the location values into the renamed branch. *)
Theorem case_inst_spec bs Lfs poss e e' :
  case_inst bs Lfs poss e = Some e' →
  ∃ θ, vec_subst bs.*1 (case_vals Lfs poss) = Some θ ∧ CaSubst θ (rn (case_ren bs Lfs) e) e'.
Proof.
  unfold case_inst. destruct (decide _); [|done]. destruct (vec_subst _ _) as [θ|] eqn:E; [|done]. simpl.
  intros [= <-]. exists θ. split; [done|apply csub_spec].
Qed.

(** The two helpers' results agree up to α-equivalence where the simple
    substitution captures nothing. *)
Theorem case_fast_agree_results bs Lfs poss e e1 e2 :
  case_inst_fast bs Lfs poss e = Some e1 → case_inst bs Lfs poss e = Some e2 →
  (∀ θ, vec_subst bs.*1 (case_vals Lfs poss) = Some θ → NoCapture θ (rn (case_ren bs Lfs) e)) →
  alpha [] e1 e2.
Proof.
  unfold case_inst_fast, case_inst. destruct (decide _); [|done]. destruct (vec_subst _ _) as [θ|] eqn:E; [|done].
  simpl. intros [= <-] [= <-] Hc. by apply vsub_csub_alpha, Hc.
Qed.
