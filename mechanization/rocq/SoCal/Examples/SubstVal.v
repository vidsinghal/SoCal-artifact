(** * Value substitution and variable renaming: examples

    **Valid derivations** (typing claims through actual derivations):
    - [ex_shadow]: [let x = x in x] at [x ↦ τ̂_w]. Substituting the location
      [L_w] reaches the bound expression, not the body, whose [x] is the
      inner binder's.
    - [ex_conflict]: substituting the variable [y] for [x] under a binder of
      [y]. The binder is renamed to the fresh [y_f], and [y] stays free. The
      naive [vsub] captures [y] and is not a capture-avoiding substitution.
    - [ex_hidden_entry]: the base [Γ] binds [x] to [τ̂'], hidden by the
      substituted override. Under a [letregion], the substituted
      derivation exposes [τ̂'], which is located in [Σ], so the region
      binder stays fresh. Substitution beneath a local-region binder.
    - [ex_intermediate]: [Examples.TypingMore.tlet5]: substitution into a
      [let] whose first premise changes the allocation state ([N] loses
      [L₅], [U] gains it). Both the variable and the location value case
      are exercised across the examples.
    - [ex_rename_var_counterexample]: the source proof's counterexample.
      Under [x ↦ τ@L^{R₇.ε}], whose location is not in [Σ],
      [let x = L_w in letregion R₇ in L_w] types, but renamed to [x'] it
      does not: the entry is no longer hidden, and [R₇] is not fresh for
      it.

    **Typed representative versus all-binder freshening**
    ([ex_interfaces]):
    - at [Examples.TypingMore.tst], [letloc L₅ = start R₅ in …], the typed
      substitution keeps the atom binder [L₅], and its derivation's output
      [U = {L₅^{R₅}}] names it;
    - [csub] freshens every binder, [L₅] included. Its term binds a
      different atom, and at the typed representative's interface it has
      no derivation ([ex_csub_interface]). Informally, its interface is
      the typed one transported by the atom renaming; that is not proved
      here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Rename Subst CASubst Results.CASubst
  ValSubst Results.ValSubst Results.SubstVal Examples.Foundations Examples.TypingLib Examples.Typing
  Examples.TypingMore.

Notation vx := (MkVar 30).
Notation vy := (MkVar 31).
Notation vx' := (MkVar 32).
Notation R7 := (MkRegion 7).
Notation l40 := (MkLoc (MkAtom 40) (MkPos R2 [])).
Notation t40 := (MkLTy P l40).

Definition Σw : LocSet := {[lw]}.

Lemma TyAt_w Θ : Θ !! R2 = Some P → TyAt DD Θ (MkPos R2 []) P.
Proof. intros H. exists P. split; [done|]. apply type_at_exact_spec. reflexivity. Qed.

Lemma tyat_w : TyAt DD Θg (MkPos R2 []) P.
Proof. by apply TyAt_w. Qed.

(** ** Beneath a shadowing variable binder (valid) *)

Definition e_sh : Expr := ELet vx tw (EVal (VVar vx)) (EVal (VVar vx)).

Lemma typing_e_sh : Typing DD [] (JExp (MkEJ Θg (MkTyCtx (<[vx := tw]> ∅) Σw ∅) Ωc e_sh tw Ωc)).
Proof.
  eapply T_Let.
  - apply T_Var. simpl. split_and!; [reflexivity|unfold Σw; set_solver|apply tyat_w|reflexivity].
  - apply T_Var. simpl. split_and!; [reflexivity|set_solver|apply tyat_w|reflexivity].
Qed.

Lemma typing_lw Θ Γ Σ C Ω : Θ !! R2 = Some P → lw ∈ Σ → Typing DD [] (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal (VLoc lw)) tw Ω)).
Proof. intros HΘ HΣ. apply T_ConcLoc. simpl. split_and!; [done|done|by apply TyAt_w|reflexivity]. Qed.

Example ex_shadow :
  tsubst vx (VLoc lw) e_sh = ELet vx tw (EVal (VLoc lw)) (EVal (VVar vx)) ∧
  Typing DD [] (JExp (MkEJ Θg (MkTyCtx ∅ Σw ∅) Ωc (tsubst vx (VLoc lw) e_sh) tw Ωc)).
Proof.
  split; [reflexivity|]. apply (lem_subst_val DD [] Θg ∅ Σw ∅ Ωc vx tw e_sh tw Ωc (VLoc lw) typing_e_sh).
  - apply typing_lw; [reflexivity|unfold Σw; set_solver].
  - intros y s Hy. by rewrite lookup_empty in Hy.
Qed.

(** ** A conflicting binder (valid, and raw) *)

Definition Γy : TEnv := {[vy := tw]}.
Definition e_cf : Expr := ELet vy tw (EVal (VVar vy)) (EVal (VVar vx)).

Lemma typing_e_cf : Typing DD [] (JExp (MkEJ Θg (MkTyCtx (<[vx := tw]> Γy) Σw ∅) Ωc e_cf tw Ωc)).
Proof.
  eapply T_Let.
  - apply T_Var. simpl. split_and!; [reflexivity|unfold Σw; set_solver|apply tyat_w|reflexivity].
  - apply T_Var. simpl. split_and!; [reflexivity|set_solver|apply tyat_w|reflexivity].
Qed.

Example ex_conflict :
  let yf := tsub_fresh vx (VVar vy) e_cf in
  yf ≠ vy ∧ tsubst vx (VVar vy) e_cf = ELet yf tw (EVal (VVar vy)) (EVal (VVar vy)) ∧
  CaSubst {[vx := VVar vy]} e_cf (tsubst vx (VVar vy) e_cf) ∧
  ¬ CaSubst {[vx := VVar vy]} e_cf (vsub {[vx := VVar vy]} e_cf) ∧
  Typing DD [] (JExp (MkEJ Θg (MkTyCtx Γy Σw ∅) Ωc (tsubst vx (VVar vy) e_cf) tw Ωc)).
Proof.
  intros yf. assert (Hyf : yf ≠ vy).
  { intros H. apply (tsub_fresh_spec' vx (VVar vy) e_cf). fold yf. rewrite H. right. by left. }
  split_and!.
  - done.
  - unfold tsubst. fold yf. reflexivity.
  - apply tsubst_CaSubst, ArFree_var.
  - intros (_ & _ & H). simpl in H. destruct H as [_ H]. by apply (H (NVar vy)); [left|left].
  - apply (lem_subst_val DD [] Θg Γy Σw ∅ Ωc vx tw e_cf tw Ωc (VVar vy) typing_e_cf).
    + apply T_Var. simpl. split_and!; [reflexivity|unfold Σw; set_solver|apply tyat_w|reflexivity].
    + intros y s Hy. unfold Γy in Hy. apply lookup_singleton_Some in Hy as [_ <-]. unfold Σw. set_solver.
Qed.

(** ** A base entry hidden by the override, beneath a local region (valid) *)

Definition Γh : TEnv := {[vx := t40]}.
Definition Σh : LocSet := {[lw; l40]}.
Definition e_lr (w : Val) : Expr := ELetRegion R7 P (EVal w).

Lemma typing_lr (Γ : TEnv) w (t : LTy) :
  (∀ z s, Γ !! z = Some s → pos_region (loc_pos (lty_loc s)) = R2) →
  Typing DD [] (JExp (MkEJ (<[R7 := P]> Θg) (MkTyCtx Γ Σh ∅) (MkAlCtx {[R7 := Unstarted]} ∅ ∅) (EVal w) t
    (MkAlCtx {[R7 := Unstarted]} ∅ ∅))) →
  pos_region (loc_pos (lty_loc t)) = R2 →
  Typing DD [] (JExp (MkEJ Θg (MkTyCtx Γ Σh ∅) Ωc (e_lr w) t Ωc)).
Proof.
  intros HΓ Hb Ht.
  apply (T_LetRegion DD [] Θg (MkTyCtx Γ Σh ∅) ∅ ∅ ∅ R7 P (EVal w) t ∅ ∅ ∅ {[R7 := Unstarted]} {[R7 := Unstarted]} ∅);
    [|simpl; reflexivity|exact Hb]. simpl. split_and!.
  - reflexivity.
  - unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
    split_and!; [| |unfold Fresh; by_decide|apply AFresh_region_empty|unfold Fresh; by_decide|unfold Fresh; by_decide].
    + apply Fresh_tenv_iff. intros z s Hz. split; [intros [=]|]. intros Hin.
      unfold lty_names, loc_names, pos_names in Hin. rewrite (HΓ z s Hz) in Hin. set_solver.
    + apply Fresh_locset_iff. intros l Hl. unfold Σh in Hl. set_unfold in Hl. destruct Hl as [->| ->]; by_decide.
  - rewrite Ht. discriminate.
  - set_solver.
  - set_solver.
  - unfold a_remove. by rewrite delete_singleton.
  - apply leibniz_equiv. set_solver.
Qed.

Lemma typing_e_hidden : Typing DD [] (JExp (MkEJ Θg (MkTyCtx (<[vx := tw]> Γh) Σh ∅) Ωc (e_lr (VVar vx)) tw Ωc)).
Proof.
  apply typing_lr; [| |done].
  - intros z s Hz. unfold Γh in Hz. rewrite insert_singleton in Hz. apply lookup_singleton_Some in Hz as [_ <-]. done.
  - apply T_Var. simpl. split_and!; [reflexivity|unfold Σh; set_solver|by apply TyAt_w|reflexivity].
Qed.

Example ex_hidden_entry :
  Γh !! vx = Some t40 ∧ (<[vx := tw]> Γh) !! vx = Some tw ∧
  tsubst vx (VLoc lw) (e_lr (VVar vx)) = e_lr (VLoc lw) ∧
  Typing DD [] (JExp (MkEJ Θg (MkTyCtx Γh Σh ∅) Ωc (tsubst vx (VLoc lw) (e_lr (VVar vx))) tw Ωc)).
Proof.
  split_and!; [reflexivity|reflexivity|reflexivity|].
  apply (lem_subst_val DD [] Θg Γh Σh ∅ Ωc vx tw (e_lr (VVar vx)) tw Ωc (VLoc lw) typing_e_hidden).
  - apply typing_lw; [reflexivity|unfold Σh; set_solver].
  - intros y s Hy. unfold Γh in Hy. apply lookup_singleton_Some in Hy as [_ <-]. unfold Σh. set_solver.
Qed.

(** ** An intermediate allocation state (valid) *)

Notation F5 := (fam_const DD P L5).

Lemma typing_tlet5 : Typing DD [] (tconcl (tlet5 F5)).
Proof. apply tree_Typing. by apply valid_tlet5. Qed.

Example ex_intermediate :
  tsubst vw (VLoc lw) elet = ELet vq (MkLTy P l5) (EData MkP l5 []) (EVal (VLoc lw)) ∧
  Typing DD [] (JExp (MkEJ Θd' (MkTyCtx ∅ Σd C5) (MkAlCtx {[R5 := Started F5]} {[l5]} ∅)
    (tsubst vw (VLoc lw) elet) tw (MkAlCtx {[R5 := Started F5]} ∅ U5))).
Proof.
  split; [reflexivity|]. pose proof typing_tlet5 as H. unfold tlet5, tconcl in H. simpl in H.
  unfold Γd in H. rewrite <-insert_empty in H.
  apply (lem_subst_val DD [] _ ∅ Σd C5 _ vw tw elet tw _ (VLoc lw) H).
  - apply typing_lw; [reflexivity|unfold Σd; set_solver].
  - intros y s Hy. by rewrite lookup_empty in Hy.
Qed.

(** ** The counterexample to lem:rename-var without the location hypothesis *)

Notation t7 := (MkLTy P (MkLoc (MkAtom 3) (MkPos R7 []))).
Definition e_ce : Expr := ELet vx tw (EVal (VLoc lw)) (e_lr (VLoc lw)).

Lemma typing_e_ce : Typing DD [] (JExp (MkEJ Θg (MkTyCtx (<[vx := t7]> ∅) Σh ∅) Ωc e_ce tw Ωc)).
Proof.
  eapply T_Let; [apply typing_lw; [reflexivity|unfold Σh; set_solver]|].
  assert (HΣ : Σh ∪ {[lty_loc tw]} = Σh) by (apply leibniz_equiv; unfold Σh; set_solver). rewrite HΣ.
  apply typing_lr; [| |done].
  - intros z s Hz. rewrite insert_insert in Hz. apply lookup_insert_Some in Hz as [[_ <-]|[_ Hz]]; [done|].
    by rewrite lookup_empty in Hz.
  - apply typing_lw; [reflexivity|unfold Σh; set_solver].
Qed.

Lemma Typing_letregion_inv Θ G Ω R τa e t Ω' :
  Typing DD [] (JExp (MkEJ Θ G Ω (ELetRegion R τa e) t Ω')) → FreshCtx (NRegion R) G Ω.
Proof.
  intros H. destruct G. inversion H; subst; simpl in *; try contradiction.
  match goal with Hr : _ ∧ FreshCtx _ _ _ ∧ _ |- _ => destruct Hr as (_ & HF & _) end. done.
Qed.

Example ex_rename_var_counterexample :
  lty_loc t7 ∉ Σh ∧ NVar vx' ∉ expr_names e_ce ∧ (∅ : TEnv) !! vx' = None ∧
  (∀ y s, (∅ : TEnv) !! y = Some s → lty_loc s ∈ Σh) ∧ var_rename vx vx' e_ce = e_ce ∧
  Typing DD [] (JExp (MkEJ Θg (MkTyCtx (<[vx := t7]> ∅) Σh ∅) Ωc e_ce tw Ωc)) ∧
  ¬ Typing DD [] (JExp (MkEJ Θg (MkTyCtx (<[vx' := t7]> ∅) Σh ∅) Ωc (var_rename vx vx' e_ce) tw Ωc)).
Proof.
  assert (Hr : var_rename vx vx' e_ce = e_ce) by reflexivity.
  split_and!; [unfold Σh; set_solver|by_decide|done|intros y s Hy; by rewrite lookup_empty in Hy|done|apply typing_e_ce|].
  rewrite Hr. intros H.
  destruct (Typing_let_inv DD [] _ _ _ _ _ _ _ _ _ _ _ H) as (Ω1 & _ & H2). apply Typing_letregion_inv in H2.
  destruct H2 as (Hf & _). apply Hf. apply elem_of_tenv_names. exists vx', t7. split; [reflexivity|].
  right. by right; left.
Qed.

(** ** Typed representative versus all-binder freshening (raw and valid) *)

Lemma typing_tst : Typing DD [] (tconcl (tst F5)).
Proof. apply tree_Typing. by apply valid_tst. Qed.

Example ex_interfaces :
  NAtom L5 ∈ expr_binders estart ∧ l5 ∈ U5 ∧
  (∃ e', tsubst vw (VLoc lw) estart = ELetLoc l5 (LStart R5 P) e') ∧
  Typing DD [] (JExp (MkEJ Θd' (MkTyCtx ∅ Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅)
    (tsubst vw (VLoc lw) estart) tw (MkAlCtx {[R5 := Started F5]} ∅ U5))) ∧
  (∃ l' le e', csub {[vw := VLoc lw]} estart = ELetLoc l' le e' ∧ loc_atom l' ≠ L5) ∧
  alpha [] (tsubst vw (VLoc lw) estart) (csub {[vw := VLoc lw]} estart).
Proof.
  split_and!.
  - by left.
  - unfold U5. set_solver.
  - eexists. reflexivity.
  - pose proof typing_tst as H. unfold tst, tconcl in H. simpl in H. unfold Γd in H. rewrite <-insert_empty in H.
    apply (lem_subst_val DD [] _ ∅ Σd ∅ _ vw tw estart tw _ (VLoc lw) H).
    + apply typing_lw; [reflexivity|unfold Σd; set_solver].
    + intros y s Hy. by rewrite lookup_empty in Hy.
  - do 3 eexists. split; [reflexivity|]. by_decide.
  - apply tsubst_csub_alpha. intros n Hn Hv. exfalso. revert Hn Hv. simpl. set_unfold.
    intros Hn Hv. repeat match goal with H : _ ∨ _ |- _ => destruct H end; subst; try done; congruence.
Qed.

(** [csub]'s term binds [L₁₆] where the typed representative binds [L₅]. It
    has no derivation at the typed representative's interface: the
    constructor at the bound location puts that location, not [L₅^{R₅}],
    in the output [U]. *)
Notation l16 := (MkLoc (MkAtom 16) (MkPos R5 [])).
Definition e_csub : Expr :=
  ELetLoc l16 (LStart R5 P) (ELet (MkVar 16) (MkLTy P l16) (EData MkP l16 []) (EVal (VLoc lw))).

Lemma csub_estart : csub {[vw := VLoc lw]} estart = e_csub.
Proof. reflexivity. Qed.

Lemma Typing_start_inv Θ Γ Σ C A N U l R τ e t Ω' :
  Typing DD [] (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t Ω')) →
  ∃ A1 N1, Typing DD [] (JExp (MkEJ Θ (MkTyCtx Γ Σ (<[l := LStart R τ]> C)) (MkAlCtx A1 N1 U) e t Ω')).
Proof. intros H. inversion H; subst; simpl in *; try contradiction. by do 2 eexists. Qed.

Lemma Typing_data_U Θ G A N U K l t A' N' U' :
  Typing DD [] (JExp (MkEJ Θ G (MkAlCtx A N U) (EData K l []) t (MkAlCtx A' N' U'))) → l ∈ U'.
Proof.
  intros H. destruct G as [Γ Σ C]. inversion H; subst; simpl in *; try contradiction.
  match goal with Hr : lty_loc _ = _ ∧ _ |- _ =>
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HU) end.
  apply HU. by right.
Qed.

Example ex_csub_interface :
  e_csub ≠ tsubst vw (VLoc lw) estart ∧
  ¬ Typing DD [] (JExp (MkEJ Θd' (MkTyCtx ∅ Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅)
      (csub {[vw := VLoc lw]} estart) tw (MkAlCtx {[R5 := Started F5]} ∅ U5))).
Proof.
  split; [discriminate|]. rewrite csub_estart. intros H.
  destruct (Typing_start_inv _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (A1 & N1 & Hb).
  destruct (Typing_let_inv DD [] _ _ _ _ _ _ _ _ _ _ _ Hb) as ([A2 N2 U2] & H1 & H2).
  apply Typing_data_U in H1.
  destruct (Typing_val_inv' DD [] _ _ _ _ _ _ H2) as [Hr|Hr]; simpl in Hr; [done|].
  destruct Hr as (_ & _ & _ & (_ & _ & HU)). simpl in HU. rewrite <-HU in H1. unfold U5 in H1.
  apply elem_of_singleton in H1. discriminate.
Qed.

(** ** lem:rename-var, positively (valid): [x] rebound beneath, [x']
    visible there, located in [Σ] *)

Definition e_rb : Expr := ELet vx tw (EVal (VVar vx)) (e_lr (VVar vx)).

Lemma typing_e_rb : Typing DD [] (JExp (MkEJ Θg (MkTyCtx (<[vx := tw]> ∅) Σh ∅) Ωc e_rb tw Ωc)).
Proof.
  eapply T_Let; [apply T_Var; simpl; split_and!; [reflexivity|unfold Σh; set_solver|apply tyat_w|reflexivity]|].
  assert (HΣ : Σh ∪ {[lty_loc tw]} = Σh) by (apply leibniz_equiv; unfold Σh; set_solver). rewrite HΣ.
  apply typing_lr; [| |done].
  - intros z s Hz. rewrite insert_insert in Hz. apply lookup_insert_Some in Hz as [[_ <-]|[_ Hz]]; [done|].
    by rewrite lookup_empty in Hz.
  - apply T_Var. simpl. split_and!; [reflexivity|unfold Σh; set_solver|by apply TyAt_w|reflexivity].
Qed.

Example ex_rename_var :
  var_rename vx vx' e_rb = ELet vx tw (EVal (VVar vx')) (e_lr (VVar vx)) ∧
  Typing DD [] (JExp (MkEJ Θg (MkTyCtx (<[vx' := tw]> ∅) Σh ∅) Ωc (var_rename vx vx' e_rb) tw Ωc)).
Proof.
  split; [reflexivity|]. apply (lem_rename_var DD [] Θg ∅ Σh ∅ Ωc vx vx' tw e_rb tw Ωc typing_e_rb).
  - done.
  - by_decide.
  - unfold Σh. set_solver.
  - intros y s Hy. by rewrite lookup_empty in Hy.
Qed.
