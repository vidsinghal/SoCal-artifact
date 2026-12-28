(** * [osub]: regression examples

    Each example carries a label.
    - **Raw**: a term and a substitution, with no typing.
      - [ex_raw_conflict]: a conflicting variable binder is renamed to a
        fresh variable. Plain [vsub] captures.
      - [ex_raw_keep]: [osub] keeps an existing atom binder that cannot
        capture, where [csub_avoiding] freshens it.
      - [ex_raw_atom_capture], [ex_raw_region_capture]: an atom or region
        binder that would capture the substituted location. [osub] takes
        its fallback and stays capture-avoiding; plain [vsub] captures.
      - [ex_raw_swap]: the simultaneous [{x ↦ y, y ↦ x}]. Naive sequential
        composition, by [vsub] or by [tsubst], gives a different
        term that is no capture-avoiding substitution of the swap.
        [ex_raw_sequential_loc]: with location values, the sequential form
        is the simultaneous one ([vsub_union_loc]).
      - [ex_raw_exact_noclash]: without a clash a result is the plain
        replacement exactly; an α-variant is not one.
      - [ex_raw_renamed_apart]: two binders with different names renamed
        to one fresh name: a capture-avoiding instance, but not a result.
    - **Typed redex**: [ex_typed_counterexample]. The interface
      counterexample on [SoCal.Examples.TypingMore]'s [estart] (typed by
      [tst]): [let vw = L_w in letloc L₅ = start R₅ in let q = MkP L₅ in
      vw]. The exact reduct
      [osub] computes binds the redex's own [L₅], and it is derivable at the
      redex's interface, whose output [U] holds [L₅^{R₅}]. The superseded
      representative [csub_avoiding]
      (CORRESPONDENCE-HISTORY.md#milestone-17.1) binds [L₁₆], and it has no
      derivation there.
    - **Configuration**: [ex_config_letval]. The D-Let-Val step from
      [⟨Θ; []; ∅; let vw = L_w in …⟩]; its reduct is typed at the unchanged
      interface through [dletval_bridge]. The typed multi-field D-Case
      configuration is [SoCal.Examples.OpSubstCase]. The
      fresh-variable choice against an outer context is
      [SoCal.Examples.Dynamic.ex_letval_ambient]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Envs Typing Results.Typing Rename Results.Rename
  Subst Results.Subst CASubst Results.CASubst ValSubst Results.ValSubst Results.SubstVal OpSubst Results.OpSubst
  Prepare Dynamic Results.Dynamic Results.SubstBridge Examples.Foundations Examples.TypingLib Examples.Typing
  Examples.TypingMore Examples.SubstVal.

Notation ox := (MkVar 100).
Notation oy := (MkVar 101).
Notation oz := (MkVar 102).
Notation oL := (MkAtom 100).
Notation oR := (MkRegion 100).
Notation ρo := (MkPos oR []).
Notation lo := (MkLoc oL ρo).
Notation to := (MkLTy P lo).

(** ** Raw *)

Definition e_conf : Expr := ELet oy to (EVal (VVar oz)) (EVal (VVar ox)).

(** Raw. [y] is rebound beneath. [osub] renames that binder to the fresh
    [MkVar 103], and the substituted [y] stays free. *)
Example ex_raw_conflict :
  osub [] {[ox := VVar oy]} e_conf = ELet (MkVar 103) to (EVal (VVar oz)) (EVal (VVar oy)) ∧
  CaSubst {[ox := VVar oy]} e_conf (osub [] {[ox := VVar oy]} e_conf) ∧
  vsub {[ox := VVar oy]} e_conf = ELet oy to (EVal (VVar oz)) (EVal (VVar oy)) ∧
  ¬ CaSubst {[ox := VVar oy]} e_conf (vsub {[ox := VVar oy]} e_conf).
Proof.
  split_and!; [reflexivity|apply osub_CaSubst|reflexivity|].
  intros (_ & _ & H). simpl in H. try (rewrite decide_False in H by by_decide). rewrite lookup_singleton in H.
  destruct H as [_ Hn]. apply (Hn (NVar oy)); by left.
Qed.

Definition e_keep : Expr :=
  ELetLoc (MkLoc (MkAtom 101) ρo) (LStart oR P) (ELet oy to (EVal (VVar oz)) (EVal (VVar ox))).

(** Raw. An atom binder that cannot capture is kept: [osub] renames only
    the conflicting [y]. [csub_avoiding] freshens the atom binder too. *)
Example ex_raw_keep :
  SafeAR {[ox := VVar oy]} e_keep ∧
  osub [] {[ox := VVar oy]} e_keep =
    ELetLoc (MkLoc (MkAtom 101) ρo) (LStart oR P) (ELet (MkVar 103) to (EVal (VVar oz)) (EVal (VVar oy))) ∧
  csub_avoiding [] {[ox := VVar oy]} e_keep =
    ELetLoc (MkLoc (MkAtom 102) ρo) (LStart oR P) (ELet (MkVar 103) to (EVal (VVar oz)) (EVal (VVar oy))) ∧
  alpha [] (osub [] {[ox := VVar oy]} e_keep) (csub_avoiding [] {[ox := VVar oy]} e_keep).
Proof. split_and!; [by_decide|reflexivity|reflexivity|apply osub_csub_avoiding_alpha]. Qed.

Definition e_acap : Expr := ELetLoc lo (LStart oR P) (EVal (VVar ox)).

(** Raw. The [letloc] binder is the substituted location's atom: [osub]
    falls back and freshens it to [MkAtom 101]. Plain [vsub] captures. *)
Example ex_raw_atom_capture :
  ¬ SafeAR {[ox := VLoc lo]} e_acap ∧
  osub [] {[ox := VLoc lo]} e_acap = ELetLoc (MkLoc (MkAtom 101) ρo) (LStart oR P) (EVal (VLoc lo)) ∧
  CaSubst {[ox := VLoc lo]} e_acap (osub [] {[ox := VLoc lo]} e_acap) ∧
  vsub {[ox := VLoc lo]} e_acap = ELetLoc lo (LStart oR P) (EVal (VLoc lo)) ∧
  ¬ CaSubst {[ox := VLoc lo]} e_acap (vsub {[ox := VLoc lo]} e_acap).
Proof.
  split_and!; [by_decide|reflexivity|apply osub_CaSubst|reflexivity|].
  intros (_ & _ & H). simpl in H. try (rewrite decide_False in H by by_decide). rewrite lookup_singleton in H.
  destruct H as [_ Hn]. apply (Hn (NAtom oL)); by left.
Qed.

Definition e_rcap : Expr := ELetRegion oR P (EVal (VVar ox)).

(** Raw. The [letregion] binder is the substituted location's region. *)
Example ex_raw_region_capture :
  ¬ SafeAR {[ox := VLoc lo]} e_rcap ∧
  osub [] {[ox := VLoc lo]} e_rcap = ELetRegion (MkRegion 101) P (EVal (VLoc lo)) ∧
  CaSubst {[ox := VLoc lo]} e_rcap (osub [] {[ox := VLoc lo]} e_rcap) ∧
  vsub {[ox := VLoc lo]} e_rcap = ELetRegion oR P (EVal (VLoc lo)) ∧
  ¬ CaSubst {[ox := VLoc lo]} e_rcap (vsub {[ox := VLoc lo]} e_rcap).
Proof.
  split_and!; [by_decide|reflexivity|apply osub_CaSubst|reflexivity|].
  intros (_ & H). simpl in H. try (rewrite decide_False in H by by_decide). rewrite lookup_singleton in H.
  destruct H as [_ Hn]. apply (Hn (NRegion oR)); [by right; left|by left].
Qed.

Definition θ_swap : gmap Var Val := {[ox := VVar oy; oy := VVar ox]}.
Definition e_swap : Expr := EData Node lo [VVar ox; VVar oy].

(** Raw. The swap, simultaneously, then sequentially by [vsub] and by
    [tsubst]. Both sequential results identify the two variables. *)
Example ex_raw_swap :
  osub [] θ_swap e_swap = EData Node lo [VVar oy; VVar ox] ∧
  CaSubst θ_swap e_swap (osub [] θ_swap e_swap) ∧
  vsub {[oy := VVar ox]} (vsub {[ox := VVar oy]} e_swap) = EData Node lo [VVar ox; VVar ox] ∧
  tsubst oy (VVar ox) (tsubst ox (VVar oy) e_swap) = EData Node lo [VVar ox; VVar ox] ∧
  ¬ CaSubst θ_swap e_swap (EData Node lo [VVar ox; VVar ox]).
Proof.
  split_and!; [reflexivity|apply osub_CaSubst|reflexivity|reflexivity|].
  intros H. pose proof (casub_unique θ_swap e_swap _ _ (osub_CaSubst [] θ_swap e_swap) H) as Ha.
  change (osub [] θ_swap e_swap) with (EData Node lo [VVar oy; VVar ox]) in Ha.
  destruct Ha as (_ & _ & Hargs). inversion Hargs as [|? ? ? ? Hxy]; subst. simpl in Hxy. congruence.
Qed.

(** Raw. With location values, the sequential form is the simultaneous
    one, under [vsub_union_loc]'s condition. *)
Example ex_raw_sequential_loc :
  vsub {[oy := VLoc lo]} (vsub {[ox := VLoc lo]} e_swap) = vsub ({[ox := VLoc lo]} ∪ {[oy := VLoc lo]}) e_swap ∧
  vsub ({[ox := VLoc lo]} ∪ {[oy := VLoc lo]}) e_swap = EData Node lo [VLoc lo; VLoc lo].
Proof.
  split; [|reflexivity]. apply (proj1 vsub_union_loc). intros z u (_ & <-)%lookup_singleton_Some. by eexists.
Qed.

(** ** Results: exactness and binder names *)

Definition l_nc : Loc := MkLoc (MkAtom 101) ρo.
Definition θ_nc : gmap Var Val := {[ox := VLoc l_nc]}.
Definition e_nc : Expr := ELet oz to (EVal (VLoc lo)) (EVal (VVar ox)).
Definition e_nc_alt : Expr := ELet oy to (EVal (VLoc lo)) (EVal (VLoc l_nc)).

(** Raw. No binder clashes, so the plain replacement is the only result.
    Renaming the unclashing [z] to [y] gives a capture-avoiding instance
    α-equivalent to it, but a different term, and not a result. *)
Example ex_raw_exact_noclash :
  NoCapture θ_nc e_nc ∧
  vsub θ_nc e_nc = ELet oz to (EVal (VLoc lo)) (EVal (VLoc l_nc)) ∧
  CaSubst θ_nc e_nc e_nc_alt ∧ alpha [] e_nc_alt (vsub θ_nc e_nc) ∧ e_nc_alt ≠ vsub θ_nc e_nc ∧
  VResult (λ _, True) θ_nc e_nc (vsub θ_nc e_nc) ∧ ¬ VResult (λ _, True) θ_nc e_nc e_nc_alt.
Proof.
  assert (Hnc : NoCapture θ_nc e_nc) by by_decide.
  assert (Hv : vsub θ_nc e_nc = ELet oz to (EVal (VLoc lo)) (EVal (VLoc l_nc))) by reflexivity.
  assert (Hc : CaSubst θ_nc e_nc e_nc_alt).
  { unfold CaSubst, e_nc, e_nc_alt, θ_nc. simpl. split_and!; try done.
    try (rewrite !decide_False by by_decide). try rewrite lookup_singleton. split; [done|].
    intros n Hn Hin. simpl in Hin. apply elem_of_list_singleton in Hin as ->. revert Hn. by_decide. }
  split_and!; [done|done|done| | |by apply vsub_result|].
  - apply (casub_unique θ_nc e_nc); [done|by apply vsub_casub].
  - rewrite Hv. unfold e_nc_alt. congruence.
  - intros H. apply (vresult_nocapture_exact _ _ _ _ Hnc) in H. rewrite Hv in H. unfold e_nc_alt in H. congruence.
Qed.

Definition θ_two : gmap Var Val := {[ox := VVar oy]}.
Definition e_two : Expr := ELet oy to (EVal (VLoc lo)) (ELet oz to (EVal (VLoc lo)) (EVal (VVar ox))).
Definition e_two_shared : Expr :=
  ELet (MkVar 104) to (EVal (VLoc lo)) (ELet (MkVar 104) to (EVal (VLoc lo)) (EVal (VVar oy))).

(** Raw. [y] clashes. Renaming both [y] and [z] to one fresh [w] keeps
    every binding (neither is used), so it is a capture-avoiding instance
    whose renamed binders occur nowhere in the term; it is no result,
    because two binders that bore different names now share one
    ([RenamedApart], def:fresh-dynamic). [osub]'s representative is one. *)
Example ex_raw_renamed_apart :
  CaSubst θ_two e_two e_two_shared ∧
  Forall2 (λ n n', n' ≠ n → ¬ NoCapture θ_two e_two ∧ n' ∉ expr_names e_two)
    (expr_binders e_two) (expr_binders e_two_shared) ∧
  ¬ RenamedApart (expr_binders e_two) (expr_binders e_two_shared) ∧
  ¬ VResult (λ _, True) θ_two e_two e_two_shared ∧
  VResult (λ n, n ∉ []) θ_two e_two (osub [] θ_two e_two).
Proof.
  assert (Hcl : ¬ NoCapture θ_two e_two) by by_decide.
  assert (Hra : ¬ RenamedApart (expr_binders e_two) (expr_binders e_two_shared)).
  { intros H. apply (H 0 1 (NVar oy) (NVar oz) (NVar (MkVar 104)) (NVar (MkVar 104))); try done; by_decide. }
  split_and!; [| |done| |apply osub_result].
  - unfold CaSubst, e_two, e_two_shared, θ_two. simpl. split_and!; try done; try by_decide.
    try (rewrite !decide_False by by_decide). try rewrite lookup_singleton. split; [done|].
    intros n Hn Hin. simpl in Hn. apply elem_of_list_singleton in Hn as ->. revert Hin. by_decide.
  - simpl. constructor; [intros _; split; [done|by_decide]|].
    constructor; [intros _; split; [done|by_decide]|]. constructor.
  - intros (_ & _ & H). exact (Hra H).
Qed.

(** ** Typed redex: the interface counterexample on [SoCal.Examples.TypingMore]'s [estart] *)

Definition e_old : Expr := csub_avoiding (footprint [] Θd' [] ∅ CHole (ELet vw tw (EVal (VLoc lw)) estart))
  {[vw := VLoc lw]} estart.
Definition e_new : Expr := osub (footprint [] Θd' [] ∅ CHole (ELet vw tw (EVal (VLoc lw)) estart))
  {[vw := VLoc lw]} estart.

(** Typed redex. The new reduct is the typed representative, which binds
    [L₅]. The old one is [csub]'s [e_csub], which binds [L₁₆]. *)
Example ex_typed_counterexample :
  e_new = tsubst vw (VLoc lw) estart ∧
  e_new = ELetLoc l5 (LStart R5 P) (ELet vq (MkLTy P l5) (EData MkP l5 []) (EVal (VLoc lw))) ∧
  e_old = e_csub ∧
  Typing DD [] (JExp (MkEJ Θd' (MkTyCtx ∅ Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) e_new tw
    (MkAlCtx {[R5 := Started F5]} ∅ U5))) ∧
  ¬ Typing DD [] (JExp (MkEJ Θd' (MkTyCtx ∅ Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) e_old tw
    (MkAlCtx {[R5 := Started F5]} ∅ U5))) ∧
  alpha [] e_new e_old.
Proof.
  assert (Hn : e_new = tsubst vw (VLoc lw) estart) by reflexivity.
  assert (Ho : e_old = e_csub) by reflexivity.
  destruct ex_interfaces as (_ & _ & _ & Ht & _). destruct ex_csub_interface as (_ & Hc).
  split_and!; [done|reflexivity|done|by rewrite Hn| |apply osub_csub_avoiding_alpha].
  rewrite Ho, <-csub_estart. exact Hc.
Qed.

(** ** Configuration: D-Let-Val *)

Lemma typing_redex_cx :
  Typing DD [] (JExp (MkEJ Θd' (MkTyCtx ∅ Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) (ELet vw tw (EVal (VLoc lw)) estart)
    tw (MkAlCtx {[R5 := Started F5]} ∅ U5))).
Proof.
  apply T_Let with (Ω1 := MkAlCtx {[R5 := Unstarted]} ∅ ∅).
  - apply typing_lw; [reflexivity|unfold Σd; set_solver].
  - assert (HΣ : Σd ∪ {[lty_loc tw]} = Σd) by (unfold Σd; apply leibniz_equiv; set_solver). rewrite HΣ.
    pose proof typing_tst as H. unfold tst, tconcl in H. simpl in H. unfold Γd in H. rewrite <-insert_empty in H.
    exact H.
Qed.

(** Configuration. The step from [⟨Θ; []; ∅; let vw = L_w in …⟩], and the
    bridge's derivation of its exact reduct at the redex's interface. *)
Example ex_config_letval :
  Step DD [] (MkCfg Θd' [] ∅ (ELet vw tw (EVal (VLoc lw)) estart)) (MkCfg Θd' [] ∅ e_new) ∧
  Typing DD [] (JExp (MkEJ Θd' (MkTyCtx ∅ Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) e_new tw
    (MkAlCtx {[R5 := Started F5]} ∅ U5))).
Proof.
  assert (Hs : BasicStep DD [] Θd' [] ∅ CHole (ELet vw tw (EVal (VLoc lw)) estart) Θd' [] ∅ e_new) by (constructor; by_decide).
  split; [by apply (D_Ctx DD [] Θd' [] ∅ CHole)|].
  destruct (dletval_bridge DD [] _ _ _ _ ∅ Σd ∅ _ _ _ _ _ _ _ _ _ _ _ Hs typing_redex_cx) as (_ & _ & _ & H).
  - intros y s Hy. by rewrite lookup_empty in Hy.
  - exact H.
Qed.
