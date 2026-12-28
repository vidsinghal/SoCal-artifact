(** * Simultaneous typed value substitution: tests of the general theorem

    [Γ = {x ↦ P@L_a^{R_a}, y ↦ P@L_b^{R_b}}], [Σ = {L_a^{R_a}, L_b^{R_b}}].
    - [ex_swap]: [let z : P@L_a = x in y] under [θ = {x ↦ y, y ↦ x}], at
      [Γ' = {x ↦ P@L_b, y ↦ P@L_a}]: [sim_subst] types the exact
      [vsub θ] term [let z = y in x]. Substituting one variable at a time
      on the original names ([x ↦ y], then [y ↦ x]) rewrites the inserted
      [y] and gives [let z = x in x], another term ([ex_swap_sequential]).
    - [ex_shadow]: [let x : P@L_b = y in x] under [θ = {x ↦ w}]: the
      [let] deletes [x] from [θ] for its body; the body's [x] is the bound
      one and is kept.
    - [ex_clause]: [Examples.TypingMore]'s two-clause case, under [θ =
      {w ↦ q, n₇ ↦ q}]: the clause bodies' free [w] becomes [q]; [n₇],
      bound by the [Node] clause, is deleted from [θ] there (and free
      nowhere).
    - Raw test [raw_capture] (the capture hypothesis is necessary):
      [let z : P@L_b = y in x] under [θ = {x ↦ z}] at [Γ' = {z ↦ P@L_a,
      y ↦ P@L_b}]. [SubRel] and [LocsIn] hold, [VCap] fails, [vsub θ]
      captures [z], and the judgment [sim_subst] would conclude is not
      derivable. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Names Results.Names
  Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Rename Results.Rename
  Subst Traces ValSubst Results.ValSubst Results.Subst Results.SubstVal Results.SimSubst
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.

Notation Ra := (MkRegion 101).
Notation Rb := (MkRegion 102).
Notation La := (MkAtom 101).
Notation Lb := (MkAtom 102).
Notation x := (MkVar 101).
Notation y := (MkVar 102).
Notation z := (MkVar 103).
Notation w := (MkVar 104).
Notation la := (MkLoc La (MkPos Ra [])).
Notation lb := (MkLoc Lb (MkPos Rb [])).
Notation ta := (MkLTy P la).
Notation tb := (MkLTy P lb).

Definition Θs : Theta := {[Ra := P; Rb := P]}.
Definition Γs : TEnv := {[x := ta; y := tb]}.
Definition Σs : LocSet := {[la; lb]}.
Definition Ωs : AlCtx := MkAlCtx ∅ ∅ ∅.

(** A two-premise [let] whose premises are variable leaves. *)
Definition tlet (Γ : TEnv) (v : Var) (t1 : LTy) (x1 x2 : Var) (t2 : LTy) : rtree TLabel :=
  RNode (MkTLabel (RLet Ωs) (JExp (MkEJ Θs (MkTyCtx Γ Σs ∅) Ωs (ELet v t1 (EVal (VVar x1)) (EVal (VVar x2))) t2 Ωs)))
    [leaf RVar (MkEJ Θs (MkTyCtx Γ Σs ∅) Ωs (EVal (VVar x1)) t1 Ωs);
     leaf RVar (MkEJ Θs (MkTyCtx (<[v := t1]> Γ) (Σs ∪ {[lty_loc t1]}) ∅) Ωs (EVal (VVar x2)) t2 Ωs)].

Lemma valid_tlet Γ v t1 x1 x2 t2 :
  Γ !! x1 = Some t1 → (<[v := t1]> Γ) !! x2 = Some t2 → lty_loc t1 ∈ Σs → lty_loc t2 ∈ Σs →
  TyAt DD Θs (loc_pos (lty_loc t1)) (lty_ty t1) → TyAt DD Θs (loc_pos (lty_loc t2)) (lty_ty t2) →
  TValid DD [] (tlet Γ v t1 x1 x2 t2).
Proof.
  intros H1 H2 HS1 HS2 HT1 HT2. apply adequacy_Let. eexists _, _. split_and!; [done| | |eprem|eprem].
  - apply adequacy_Var. split; [|done]. simpl. by split_and!.
  - apply adequacy_Var. split; [|done]. simpl. split_and!; [done|set_solver|done|done].
Qed.

Lemma TyAt_P R : Θs !! R = Some P → TyAt DD Θs (MkPos R []) P.
Proof. intros H. exists P. split; [done|constructor]. Qed.

Lemma la_in : la ∈ Σs. Proof. unfold Σs. set_solver. Qed.
Lemma lb_in : lb ∈ Σs. Proof. unfold Σs. set_solver. Qed.

(** ** The swap *)

Definition t_sw : rtree TLabel := tlet Γs z ta x y tb.
Definition θsw : gmap Var Val := {[x := VVar y; y := VVar x]}.
Definition Γsw : TEnv := {[x := tb; y := ta]}.

Lemma valid_t_sw : TValid DD [] t_sw.
Proof. apply valid_tlet; try reflexivity; try apply la_in; try apply lb_in; apply TyAt_P; reflexivity. Qed.

Lemma Γs_cases v s : Γs !! v = Some s → (v = x ∧ s = ta) ∨ (v = y ∧ s = tb).
Proof. unfold Γs. intros H. map_cases H; [by left|by right]. Qed.

Example ex_swap :
  let e := ELet z ta (EVal (VVar x)) (EVal (VVar y)) in
  TValid DD [] (stree θsw Γsw t_sw) ∧ ClauseComplete (stree θsw Γsw t_sw) ∧
  tconcl (stree θsw Γsw t_sw) = JExp (MkEJ Θs (MkTyCtx Γsw Σs ∅) Ωs (vsub θsw e) tb Ωs) ∧
  vsub θsw e = ELet z ta (EVal (VVar y)) (EVal (VVar x)).
Proof.
  cbv zeta. destruct (sim_subst DD [] t_sw Θs Γs Σs ∅ Ωs (ELet z ta (EVal (VVar x)) (EVal (VVar y))) tb Ωs θsw Γsw
    valid_t_sw eq_refl) as (Hv & Hc & Hcc & _).
  - intros v s _ Hs. apply Γs_cases in Hs as [[-> ->]|[-> ->]]; reflexivity.
  - intros v s Hs. unfold Γsw in Hs. map_cases Hs; [apply lb_in|apply la_in].
  - apply (proj1 VCap_of_avoid). intros b v0 y0 Hb Hv0. simpl in Hb. apply elem_of_list_singleton in Hb as [= ->].
    unfold θsw in Hv0. apply lookup_insert_Some in Hv0 as [[_ [= <-]]|[_ Hv0]]; [by intros [=]|].
    apply lookup_singleton_Some in Hv0 as [_ [= <-]]. by intros [=].
  - split_and!; [done| |done|reflexivity]. apply Hcc. intros p lab n Hl Hn.
    assert (H : AllNodes (λ lab, case_clauses lab = None) t_sw)
      by (unfold t_sw, tlet, leaf; repeat match goal with
          | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
          | |- Forall _ _ => constructor
          end).
    by rewrite (H p lab Hl) in Hn.
Qed.

(** One variable at a time: the second substitution rewrites the [y]
    the first inserted. *)
Example ex_swap_sequential :
  let e := ELet z ta (EVal (VVar x)) (EVal (VVar y)) in
  vsub {[y := VVar x]} (vsub {[x := VVar y]} e) = ELet z ta (EVal (VVar x)) (EVal (VVar x)) ∧
  vsub {[y := VVar x]} (vsub {[x := VVar y]} e) ≠ vsub θsw e.
Proof. split; [reflexivity|]. cbv zeta. intros H. injection H. done. Qed.

(** ** Shadowing *)

Definition t_sh : rtree TLabel := tlet Γs x tb y x tb.
Definition θsh : gmap Var Val := {[x := VVar w]}.
Definition Γsh : TEnv := {[w := ta; y := tb]}.

Example ex_shadow :
  let e := ELet x tb (EVal (VVar y)) (EVal (VVar x)) in
  TValid DD [] (stree θsh Γsh t_sh) ∧
  tconcl (stree θsh Γsh t_sh) = JExp (MkEJ Θs (MkTyCtx Γsh Σs ∅) Ωs (vsub θsh e) tb Ωs) ∧
  vsub θsh e = e.
Proof.
  cbv zeta. destruct (sim_subst DD [] t_sh Θs Γs Σs ∅ Ωs (ELet x tb (EVal (VVar y)) (EVal (VVar x))) tb Ωs θsh Γsh)
    as (Hv & Hc & _).
  - apply valid_tlet; try reflexivity; try apply lb_in; apply TyAt_P; reflexivity.
  - reflexivity.
  - (* [x] is not free: only [y] is asked, and [θ] leaves it *)
    intros v s Hf Hs. simpl in Hf. destruct Hf as [Hf|[Hf|[Hf Hne]]].
    + unfold lty_names, loc_names, pos_names in Hf. simpl in Hf. set_solver.
    + apply elem_of_list_singleton in Hf as [= ->]. apply Γs_cases in Hs as [[? _]|[_ ->]]; [done|reflexivity].
    + apply elem_of_list_singleton in Hf as [= ->]. done.
  - intros v s Hs. unfold Γsh in Hs. map_cases Hs; [apply la_in|apply lb_in].
  - apply (proj1 VCap_of_avoid). intros b v0 y0 Hb Hv0. simpl in Hb. apply elem_of_list_singleton in Hb as [= ->].
    unfold θsh in Hv0. apply lookup_singleton_Some in Hv0 as [_ [= <-]]. by intros [=].
  - split_and!; [done|done|reflexivity].
Qed.

(** ** Raw test: capture *)

Definition e_cf : Expr := ELet z tb (EVal (VVar y)) (EVal (VVar x)).
Definition θcf : gmap Var Val := {[x := VVar z]}.
Definition Γcf : TEnv := {[z := ta; y := tb]}.

Example raw_capture :
  TValid DD [] (tlet Γs z tb y x ta) ∧
  SubRel θcf (λ v, FreeIn (NVar v) e_cf) Γs Γcf ∧ LocsIn Γcf Σs ∧ ¬ VCap θcf e_cf ∧
  vsub θcf e_cf = ELet z tb (EVal (VVar y)) (EVal (VVar z)) ∧
  ¬ Typing DD [] (JExp (MkEJ Θs (MkTyCtx Γcf Σs ∅) Ωs (vsub θcf e_cf) ta Ωs)).
Proof.
  split_and!.
  - apply valid_tlet; try reflexivity; try apply la_in; try apply lb_in; apply TyAt_P; reflexivity.
  - intros v s _ Hs. apply Γs_cases in Hs as [[-> ->]|[-> ->]]; reflexivity.
  - intros v s Hs. unfold Γcf in Hs. map_cases Hs; [apply la_in|apply lb_in].
  - intros (_ & _ & Hcap). apply (Hcap x z); [simpl; by left|set_solver|reflexivity|by left].
  - reflexivity.
  - intros H. apply (Typing_let_inv DD []) in H as (Ω1 & _ & H2).
    apply (Typing_val_inv' DD []) in H2 as [Hr|Hr]; simpl in Hr; [|done].
    destruct Hr as (Hz & _). rewrite lookup_insert in Hz. injection Hz as Hz. done.
Qed.

(** ** Clause binders *)

Example ex_clause :
  let θc : gmap Var Val := {[MkVar 6 := VVar (MkVar 120); MkVar 7 := VVar (MkVar 120)]} in
  let Γq : TEnv := {[MkVar 1 := MkLTy Tree ly; MkVar 120 := tw]} in
  TValid DD [] (stree θc Γq tcase) ∧ ClauseComplete (stree θc Γq tcase) ∧
  tconcl (stree θc Γq tcase) = JExp (MkEJ Θg (MkTyCtx Γq Σc ∅) Ωc (vsub θc ecase) tw Ωc) ∧
  vsub θc ecase = ECase (VVar (MkVar 1)) [PClause Leaf [] (EVal (VVar (MkVar 120))); PClause Node bsN (EVal (VVar (MkVar 120)))].
Proof.
  cbv zeta. destruct (sim_subst DD [] tcase Θg Γc Σc ∅ Ωc ecase tw Ωc
    {[MkVar 6 := VVar (MkVar 120); MkVar 7 := VVar (MkVar 120)]} {[MkVar 1 := MkLTy Tree ly; MkVar 120 := tw]}
    valid_tcase eq_refl) as (Hv & Hc & Hcc & _).
  - intros v s _ Hs. unfold Γc in Hs. map_cases Hs; reflexivity.
  - intros v s Hs. map_cases Hs; unfold Σc; set_solver.
  - apply (proj1 VCap_of_avoid). intros b v0 y0 Hb Hv0.
    apply lookup_insert_Some in Hv0 as [[_ [= <-]]|[_ Hv0]]; [|apply lookup_singleton_Some in Hv0 as [_ [= <-]]];
      intros <-; revert Hb; by_decide.
  - split_and!; [done| |done|reflexivity]. apply Hcc. intros p lab n Hl Hn.
    assert (H : AllNodes (λ lab, ∀ n, case_clauses lab = Some n → 1 ≤ n) tcase)
      by (unfold tcase, tscr, tcl, leaf; repeat match goal with
          | |- AllNodes _ (RNode _ _) =>
              apply AllNodes_node; split; [intros ? Hn0; simpl in Hn0; first [discriminate|injection Hn0 as <-; lia]|]
          | |- Forall _ _ => constructor
          end).
    exact (H p lab Hl n Hn).
Qed.
