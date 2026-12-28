(** * Examples: capture-avoiding substitution

    Generic syntax examples, no typing derivation. Each states the binding
    property, free occurrences or α-equivalence that the substitution must
    have, and checks it. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Results.Names Envs Rename Results.Rename
  Subst Results.Subst CASubst Results.CASubst Prepare Results.Prepare Examples.Foundations Examples.Subst.

(** ** [y] for [x] in [let y = z in x] *)

Definition e_cap : Expr := ELet y (tR L) (EVal (VVar z)) (EVal (VVar x)).
Notation θ_xy := ({[x := VVar y]} : gmap Var Val).

(** The replacement [y] stays free in the capture-avoiding result; the
    simple substitution captures it under the [let y]. *)
Example ex_cap_var :
  FreeIn (NVar y) (csub θ_xy e_cap) ∧ ¬ FreeIn (NVar x) (csub θ_xy e_cap) ∧ FreeIn (NVar z) (csub θ_xy e_cap) ∧
  vsub θ_xy e_cap = ELet y (tR L) (EVal (VVar z)) (EVal (VVar y)) ∧ ¬ FreeIn (NVar y) (vsub θ_xy e_cap) ∧
  ¬ NoCapture θ_xy e_cap.
Proof.
  split_and!.
  - apply csub_FreeIn. right. exists x, (VVar y). split_and!; [by rewrite lookup_singleton| |simpl; set_solver].
    simpl. right; right. split; [set_solver|done].
  - rewrite csub_FreeIn. intros [[_ Hx]|(w & v & Hw & Hf & Hv)].
    + specialize (Hx x eq_refl). by rewrite lookup_singleton in Hx.
    + apply lookup_singleton_Some in Hw as [<- <-]. simpl in Hv. set_solver.
  - apply csub_FreeIn. left. split; [simpl; right; left; set_solver|]. intros w [= <-].
    by rewrite lookup_singleton_ne.
  - reflexivity.
  - simpl. by_decide.
  - intros H. apply (H (NVar y) ltac:(simpl; set_solver) x (VVar y)); [by rewrite lookup_singleton|simpl; set_solver].
Qed.

(** ** A simultaneous swap *)

Example ex_cap_swap :
  csub {[x := VVar y; y := VVar x]} (EApp fN [] [VVar x; VVar y]) = EApp fN [] [VVar y; VVar x] ∧
  expr_calls (csub {[x := VVar y; y := VVar x]} (EApp fN [] [VVar x; VVar y])) = [fN].
Proof. split; reflexivity. Qed.

(** ** Shadowing of the substituted variable

    In [let x = x in x], only the right-hand side's [x] is free: it is
    replaced, and the body's [x] stays bound by the (freshened) binder. *)
Definition e_shx : Expr := ELet x (tR L) (EVal (VVar x)) (EVal (VVar x)).

(** Binding correctness: the result is (α-equivalent to)
    [let x1 = v0 in x1], whose body is bound by its own binder. A wrong
    [let x1 = v0 in v0] would have the same free names, but is no result
    of the specification. *)
Example ex_cap_shadow_binding :
  CaSubst {[x := v0]} e_shx (ELet x1 (tR L) (EVal v0) (EVal (VVar x1))) ∧
  alpha [] (ELet x1 (tR L) (EVal v0) (EVal (VVar x1))) (csub {[x := v0]} e_shx) ∧
  ¬ CaSubst {[x := v0]} e_shx (ELet x1 (tR L) (EVal v0) (EVal v0)).
Proof.
  assert (Hs : CaSubst {[x := v0]} e_shx (ELet x1 (tR L) (EVal v0) (EVal (VVar x1)))).
  { unfold CaSubst. simpl. split_and!; try done. rewrite lookup_singleton. split; [done|set_solver]. }
  split_and!; [done|by apply (casub_unique _ _ _ _ Hs (csub_spec _ _))|].
  unfold CaSubst. simpl. intros (_ & _ & H). exact H.
Qed.

Example ex_cap_shadow n :
  FreeIn n (csub {[x := v0]} e_shx) ↔ n ∈ val_names v0.
Proof.
  rewrite csub_FreeIn. split.
  - intros [[Hf Hx]|(w & v & Hw & Hf & Hv)].
    + simpl in Hf. destruct Hf as [Hf|[Hf|[Hf Hne]]]; [unfold lty_names, loc_names in Hf; simpl in *; set_solver| |].
      * apply elem_of_list_singleton in Hf as ->. specialize (Hx x eq_refl). by rewrite lookup_singleton in Hx.
      * apply elem_of_list_singleton in Hf as ->. done.
    + by apply lookup_singleton_Some in Hw as [<- <-].
  - intros Hn. right. exists x, v0. split_and!; [by rewrite lookup_singleton| |done]. simpl. right; left. set_solver.
Qed.

(** ** An unused substitution: [NoCapture] fails, nothing is captured

    [x] does not occur in [letloc L^R = start R in w]; the binder [L]
    shares a name with the substituted value, so [NoCapture] fails, yet the
    term itself is a capture-avoiding result: [NoCapture] is sufficient,
    not necessary. *)
Notation w := (MkVar 5).
Definition e_unused : Expr := ELetLoc (lR L) (LStart R τ) (EVal (VVar w)).

Example ex_cap_unused :
  ¬ NoCapture {[x := v0]} e_unused ∧ CaSubst {[x := v0]} e_unused e_unused ∧ alpha [] e_unused (csub {[x := v0]} e_unused).
Proof.
  assert (Hs : CaSubst {[x := v0]} e_unused e_unused).
  { unfold CaSubst. simpl. split_and!; try done. }
  split_and!; [|done|by apply (casub_unique _ _ _ _ Hs (csub_spec _ _))].
  intros H. apply (H (NAtom L) ltac:(simpl; set_solver) x v0); [by rewrite lookup_singleton|simpl; set_solver].
Qed.

(** ** A location value beneath a conflicting atom binder *)

Definition e_catom : Expr := ELetLoc (lR L) (LStart R τ) (EVal (VVar x)).

Example ex_cap_atom :
  FreeIn (NAtom L) (csub {[x := v0]} e_catom) ∧ FreeIn (NRegion R) (csub {[x := v0]} e_catom) ∧
  ¬ FreeIn (NAtom L) (vsub {[x := v0]} e_catom).
Proof.
  split_and!.
  - apply csub_FreeIn. right. exists x, v0. split_and!; [by rewrite lookup_singleton| |simpl; set_solver].
    simpl. right; right. split; [set_solver|done].
  - apply csub_FreeIn. left. split; [simpl; by left|]. by intros ? [=].
  - simpl. by_decide.
Qed.

(** ** A location value beneath a conflicting region binder *)

Definition e_creg : Expr := ELetRegion R τ (EVal (VVar x)).

Example ex_cap_region :
  FreeIn (NRegion R) (csub {[x := v0]} e_creg) ∧ FreeIn (NAtom L) (csub {[x := v0]} e_creg) ∧
  ¬ FreeIn (NRegion R) (vsub {[x := v0]} e_creg).
Proof.
  split_and!.
  - apply csub_FreeIn. right. exists x, v0. split_and!; [by rewrite lookup_singleton| |simpl; set_solver].
    simpl. split; [set_solver|done].
  - apply csub_FreeIn. right. exists x, v0. split_and!; [by rewrite lookup_singleton| |simpl; set_solver].
    simpl. split; [set_solver|done].
  - simpl. by_decide.
Qed.

(** ** Two admissible supplies, α-equivalent results *)

Notation y1 := (MkVar 31).
Notation y2 := (MkVar 32).

Example ex_cap_supplies :
  freshen [NVar y1] e_cap = Some (ELet y1 (tR L) (EVal (VVar z)) (EVal (VVar x))) ∧
  freshen [NVar y2] e_cap = Some (ELet y2 (tR L) (EVal (VVar z)) (EVal (VVar x))) ∧
  alpha [] (vsub θ_xy (ELet y1 (tR L) (EVal (VVar z)) (EVal (VVar x))))
           (vsub θ_xy (ELet y2 (tR L) (EVal (VVar z)) (EVal (VVar x)))) ∧
  CaSubst θ_xy e_cap (ELet y1 (tR L) (EVal (VVar z)) (EVal (VVar y))).
Proof.
  assert (H1 : freshen [NVar y1] e_cap = Some (ELet y1 (tR L) (EVal (VVar z)) (EVal (VVar x)))) by reflexivity.
  assert (H2 : freshen [NVar y2] e_cap = Some (ELet y2 (tR L) (EVal (VVar z)) (EVal (VVar x)))) by reflexivity.
  assert (Ha1 : ∀ n, n ∈ [NVar y1] → n ∉ csub_avoid θ_xy e_cap).
  { intros n ->%elem_of_list_singleton. unfold csub_avoid. by_decide. }
  assert (Ha2 : ∀ n, n ∈ [NVar y2] → n ∉ csub_avoid θ_xy e_cap).
  { intros n ->%elem_of_list_singleton. unfold csub_avoid. by_decide. }
  split_and!; [done|done| |].
  - eapply (csub_with_alpha θ_xy e_cap [NVar y1] [NVar y2]); try done; by_decide.
  - exact (csub_with_spec θ_xy e_cap [NVar y1] _ H1 ltac:(by_decide) Ha1).
Qed.

(** ** Agreement with [SoCal.Examples.Subst] where no binder captures *)

(** The simultaneous swap of [ex_simultaneous], with no binder: [vsub]
    and [csub] coincide. *)
Example ex_cap_agree_swap :
  vsub {[x := VVar y; y := VVar x]} (EApp fN [] [VVar x; VVar y]) =
  csub {[x := VVar y; y := VVar x]} (EApp fN [] [VVar x; VVar y]).
Proof. reflexivity. Qed.

(** D-App's simple last stage in [ex_dapp_stages] is a
    capture-avoiding substitution, α-equivalent to [csub]'s. *)
Example ex_cap_agree_dapp :
  ∃ e1 e' θ, dapp_stage1 sup_g body_g = Some e1 ∧ dapp_stage3 [p] args_g (dapp_stage2 ts_g locs_g e1) = Some e' ∧
    vec_subst [p] args_g = Some θ ∧ CaSubst θ (dapp_stage2 ts_g locs_g e1) e' ∧
    alpha [] e' (csub θ (dapp_stage2 ts_g locs_g e1)).
Proof.
  destruct ex_dapp_avoidance as [Hfp _].
  destruct (dapp_stage1 sup_g body_g) as [e1|] eqn:He1; [|discriminate].
  destruct (dapp_stage3 [p] args_g (dapp_stage2 ts_g locs_g e1)) as [e'|] eqn:He'; [|discriminate].
  destruct (dapp_stage3_casubst _ _ _ _ _ _ _ _ _ ts_g [p] body_g e1 e' Hfp eq_refl He1 He') as (θ & Hθ & Hc & Ha).
  exists e1, e', θ. done.
Qed.
