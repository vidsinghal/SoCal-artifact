(** * lem:subst-fresh: examples

    **Valid derivations**, each renamed by [subst_fresh_tree] through
    [lem_subst_fresh] and checked to derive the exact Freshen output:
    - [ex_body]: [Examples.TypingMore.tlr] as a declaration's body,
      [letregion R₅ in letloc L₅^{R₅} = start R₅ in let q = MkP L₅^{R₅} in w],
      with a local region binder and an atom binder. At the supply
      [R₉, L₁₉, y₁₉] the letregion node binds [R₉] and the letloc node
      [L₁₉^{R₉}] ([ex_body_keyed]).
    - [ex_two_supplies]: the same body at a second supply gives a
      different, also typed, freshening.
    - [ex_shadow]: [let q = w in let q = q in q], the term variable [q]
      bound twice. Freshen renames each occurrence to its own binder's
      pick: [let y₂₁ = w in let y₂₂ = y₂₁ in y₂₂] (checked on the Freshen
      output; both binders have the same type).
    - [ex_retained]: [letregion R₅ in let z = (letloc L₅ = start R₅ in …)
      in w]. T-Let's intermediate state, the input of [w], holds
      [L₅^{R₅}] after the letloc's scope. The renamed tree holds the
      pick there ([ex_retained_mid]).
    - [ex_clauses]: [Examples.TypingMore.tcase], a case with two clauses
      and a common output. The second clause's binders [x₇ … x₉] and
      atoms [L₇ … L₉] are freshened in order, each variable then its atom,
      and both renamed clause nodes keep the case's output (empty here).

    **Negative** ([ex_output_exclusion]): the interface counterexample
    [Examples.TypingMore.tst]. Its bound atom [L₅] is in the output [U],
    so sf:outputs fails. The exact Freshen output at the supply
    [L₁₆, q₁₆] has no derivation at that interface.

    **Raw** ([ex_raw_sorts]), no derivation claimed: Freshen is undefined
    at a supply whose sorts are out of order or short. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Rename Results.Rename
  AtomMap RegionMap Results.AtomMap Results.RegionMap Results.AtomEquiv Results.RegionEquiv Results.SubstBridge
  Results.OutputAtoms Results.SubstVal Results.FreshenVar Results.SubstFresh
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.SubstVal.

(** ** Derivations without calls, at any declarations *)

Definition NoCall (lab : TLabel) : Prop :=
  match lrule lab with RApp _ _ _ | RFunDef _ | RProgram _ _ => False | _ => True end.

Lemma TValid_FD FD1 FD2 t : AllNodes NoCall t → TValid DD FD1 t → TValid DD FD2 t.
Proof.
  induction t as [lab ks IH] using rtree_ind'. intros Hn Hv. apply AllNodes_node in Hn as [Hl Hks].
  rewrite TValid_node in Hv. rewrite TValid_node. destruct Hv as [[Hr Hp] Hv]. split; [split; [|exact Hp]|].
  - destruct lab as [r J]. unfold NoCall in Hl. simpl in Hl. destruct r; simpl in Hl; try contradiction; exact Hr.
  - rewrite Forall_forall in IH, Hks, Hv |- *. intros k Hk. apply IH; [done|by apply Hks|by apply Hv].
Qed.

Lemma ClauseComplete_nocase t : AllNodes (λ lab, case_clauses lab = None) t → ClauseComplete t.
Proof. intros H p lab n Hl Hn. by rewrite (H p lab Hl) in Hn. Qed.

Ltac fresh_picks :=
  split; [by_decide|]; repeat apply Forall_cons_2; try apply Forall_nil_2;
    (split; [unfold Fresh, transition_names; by_decide|]); intros ? [= <-]; by_decide.

Ltac allnodes :=
  repeat match goal with
  | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [exact I || reflexivity|]
  | |- Forall _ _ => constructor
  end.

(** At empty allocation components, a static occurrence is a member of
    three computed lists. *)
Lemma static_empty Γ Σ C a :
  StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx ∅ ∅ ∅) a ↔ a ∈ tenv_names Γ ++ locset_names Σ ++ cenv_names C.
Proof.
  unfold StaticOcc. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. rewrite !elem_of_app.
  assert (HA : ¬ AEnvOcc ∅ a) by (intros (R & s & Hs & _); by rewrite lookup_empty in Hs).
  assert (HN : a ∉ locset_names ∅) by (by intros (l & Hl & _)%elem_of_locset_names). tauto.
Qed.

Lemma out_empty a : ¬ OutOcc (MkAlCtx ∅ ∅ ∅) a.
Proof.
  intros [(R & s & Hs & _)|[(l & Hl & _)%elem_of_locset_names|(l & Hl & _)%elem_of_locset_names]];
    [simpl in Hs; by rewrite lookup_empty in Hs|set_solver|set_solver].
Qed.

Lemma grounded_sub Γ Σ C M e FD :
  tenv_names Γ ++ locset_names Σ ++ cenv_names C ⊆ menv_names M ++ expr_names e ++ fundecls_names FD →
  Grounded (MkTyCtx Γ Σ C) (MkAlCtx ∅ ∅ ∅) M e FD.
Proof. intros H a _ Hs. apply static_empty in Hs. by apply H. Qed.

(** ** A body with a local region and an atom binder *)

Definition F5c : Family := fam_const DD P L5.
Lemma HF5c : FamEq F5c (fam_const DD P L5).
Proof. by intros π. Qed.

Notation vA := (MkVar 40).
Definition fd_A : FunDecl := MkFunDecl vA (MkScheme [] [tw] tw) [vw] elr.
Definition FD_A : list FunDecl := [fd_A].
Definition r_A : Expr := EApp vA [] [VLoc lw].

Definition GA : TyCtx := MkTyCtx Γd Σd ∅.

Lemma valid_tlrc : TValid DD FD_A (tlr F5c).
Proof. apply (TValid_FD []); [unfold tlr, tst, tlet5, tmkp, tw2, leaf; allnodes|apply valid_tlr, HF5c]. Qed.

Lemma cc_tlrc : ClauseComplete (tlr F5c).
Proof. apply ClauseComplete_nocase. unfold tlr, tst, tlet5, tmkp, tw2, leaf. allnodes. Qed.

Lemma grounded_A : Grounded GA Ωc ∅ (fill CHole r_A) FD_A.
Proof. apply grounded_sub. by_decide. Qed.

Lemma scope_A : SFScope elr.
Proof.
  split; [by_decide|]. intros a Ha. assert (a = L5) as -> by (revert Ha; simpl; set_unfold; naive_solver).
  simpl. intros [[H|[H|[_ H]]] _]; [discriminate|revert H; by_decide|done].
Qed.

Lemma outputs_A : SFOutputs GA Ωc elr tw Ωc.
Proof.
  intros a Ha. assert (a = L5) as -> by (revert Ha; simpl; set_unfold; naive_solver).
  split_and!; [unfold GA, Ωc; rewrite static_empty; unfold Γd, Σd; by_decide|apply out_empty|by_decide].
Qed.

Lemma regs_A : SFRegs GA Ωc elr tw Ωc.
Proof.
  split; [by_decide|]. intros R HR. assert (R = R5) as -> by (revert HR; simpl; set_unfold; naive_solver).
  split_and!; [unfold GA, Ωc; rewrite static_empty; unfold Γd, Σd; by_decide|apply out_empty|by_decide].
Qed.

Lemma locs_A : SFLocs Γd Σd.
Proof. intros y s Hy. unfold Γd in Hy. map_cases Hy. unfold Σd. set_solver. Qed.

Lemma theta_A : ∀ R, is_Some (Θg !! R) → is_Some (Θg !! R).
Proof. done. Qed.

Notation R9 := (MkRegion 9).
Notation L19 := (MkAtom 19).
Notation y19 := (MkVar 19).
Notation l19 := (MkLoc L19 (MkPos R9 [])).
Definition supA : list Name := [NRegion R9; NAtom L19; NVar y19].

Definition elrA : Expr :=
  ELetRegion R9 P (ELetLoc l19 (LStart R9 P) (ELet y19 (MkLTy P l19) (EData MkP l19 []) (EVal (VVar vw)))).

Lemma picks_A : FreshPicks Θg [] ∅ CHole r_A FD_A supA.
Proof.
  split; [by_decide|]. repeat apply Forall_cons_2; try apply Forall_nil_2;
    (split; [unfold Fresh, transition_names; by_decide|]); intros R [= <-]; by_decide.
Qed.

Lemma freshen_A : freshen supA elr = Some elrA.
Proof. reflexivity. Qed.

Example ex_body :
  freshen supA elr = Some elrA ∧
  TValid DD FD_A (subst_fresh_tree supA Γd elr Θg (tlr F5c)) ∧ ClauseComplete (subst_fresh_tree supA Γd elr Θg (tlr F5c)) ∧
  JudgEq (tconcl (subst_fresh_tree supA Γd elr Θg (tlr F5c))) (JExp (MkEJ Θg GA Ωc elrA tw Ωc)).
Proof.
  split; [exact freshen_A|].
  exact (lem_subst_fresh DD FD_A (tlr F5c) Θg Γd Σd ∅ Ωc elr tw Ωc Θg [] ∅ CHole r_A fd_A supA elrA
    valid_tlrc cc_tlrc eq_refl ltac:(by left) eq_refl grounded_A picks_A theta_A scope_A outputs_A regs_A locs_A freshen_A).
Qed.

(** The keyed positions: the letregion node binds the region pick [R₉],
    the letloc node's location is [L₁₉^{R₉}] and its start is at [R₉].
    The located type [w : P@L_w^{R₂}] is kept. *)
Example ex_body_keyed :
  (∃ lab' b, label_at (subst_fresh_tree supA Γd elr Θg (tlr F5c)) [] = Some lab' ∧
     ∃ Θ1 G1 Ω1 Ω1', lconcl lab' = JExp (MkEJ Θ1 G1 Ω1 (ELetRegion R9 P b) tw Ω1')) ∧
  (∃ lab' b, label_at (subst_fresh_tree supA Γd elr Θg (tlr F5c)) [0] = Some lab' ∧
     ∃ Θ1 G1 Ω1 Ω1', lconcl lab' = JExp (MkEJ Θ1 G1 Ω1 (ELetLoc l19 (LStart R9 P) b) tw Ω1')).
Proof.
  pose proof (lem_subst_fresh_keyed DD FD_A (tlr F5c) Θg Γd Σd ∅ Ωc Ωc elr tw Θg [] ∅ CHole r_A fd_A supA elrA
    valid_tlrc cc_tlrc eq_refl ltac:(by left) eq_refl grounded_A picks_A theta_A scope_A outputs_A regs_A locs_A freshen_A)
    as Hk.
  split.
  - destruct (Hk [] (rlabel (tlr F5c)) eq_refl) as (lab' & Hl & _ & Hj).
    destruct (Hj _ _ _ _ _ _ eq_refl) as (Θ1 & G1 & Ω1 & e1 & Ω1' & He & b & ->).
    exists lab', b. split; [done|]. exists Θ1, G1, Ω1, Ω1'. rewrite He. reflexivity.
  - destruct (Hk [0] (rlabel (tst F5c)) eq_refl) as (lab' & Hl & _ & Hj).
    destruct (Hj _ _ _ _ _ _ eq_refl) as (Θ1 & G1 & Ω1 & e1 & Ω1' & He & b & ->).
    exists lab', b. split; [done|]. exists Θ1, G1, Ω1, Ω1'. rewrite He. reflexivity.
Qed.

(** ** Two supplies *)

Notation R10 := (MkRegion 10).
Notation l20 := (MkLoc (MkAtom 20) (MkPos R10 [])).
Definition supA2 : list Name := [NRegion R10; NAtom (MkAtom 20); NVar (MkVar 20)].
Definition elrA2 : Expr :=
  ELetRegion R10 P (ELetLoc l20 (LStart R10 P) (ELet (MkVar 20) (MkLTy P l20) (EData MkP l20 []) (EVal (VVar vw)))).

Lemma picks_A2 : FreshPicks Θg [] ∅ CHole r_A FD_A supA2.
Proof. fresh_picks. Qed.

Example ex_two_supplies :
  freshen supA2 elr = Some elrA2 ∧ elrA2 ≠ elrA ∧
  TValid DD FD_A (subst_fresh_tree supA2 Γd elr Θg (tlr F5c)) ∧
  JudgEq (tconcl (subst_fresh_tree supA2 Γd elr Θg (tlr F5c))) (JExp (MkEJ Θg GA Ωc elrA2 tw Ωc)).
Proof.
  destruct (lem_subst_fresh DD FD_A (tlr F5c) Θg Γd Σd ∅ Ωc elr tw Ωc Θg [] ∅ CHole r_A fd_A supA2 elrA2
    valid_tlrc cc_tlrc eq_refl ltac:(by left) eq_refl grounded_A picks_A2 theta_A scope_A outputs_A regs_A locs_A
    eq_refl) as (Hv & _ & Hj).
  split_and!; [reflexivity|discriminate|done|done].
Qed.

(** ** A term variable bound twice *)

Definition e_sh : Expr := ELet vq tw (EVal (VVar vw)) (ELet vq tw (EVal (VVar vq)) (EVal (VVar vq))).
Definition Γ1 : TEnv := <[vq := tw]> Γd.
Definition Σ1 : LocSet := Σd ∪ {[lty_loc tw]}.
Definition Γ2 : TEnv := <[vq := tw]> Γ1.
Definition Σ2 : LocSet := Σ1 ∪ {[lty_loc tw]}.

Definition t_sh : rtree TLabel :=
  RNode (MkTLabel (RLet Ωc) (JExp (MkEJ Θg GA Ωc e_sh tw Ωc)))
    [leaf RVar (MkEJ Θg GA Ωc (EVal (VVar vw)) tw Ωc);
     RNode (MkTLabel (RLet Ωc) (JExp (MkEJ Θg (MkTyCtx Γ1 Σ1 ∅) Ωc (ELet vq tw (EVal (VVar vq)) (EVal (VVar vq))) tw Ωc)))
       [leaf RVar (MkEJ Θg (MkTyCtx Γ1 Σ1 ∅) Ωc (EVal (VVar vq)) tw Ωc);
        leaf RVar (MkEJ Θg (MkTyCtx Γ2 Σ2 ∅) Ωc (EVal (VVar vq)) tw Ωc)]].

Notation vS := (MkVar 41).
Definition fd_sh : FunDecl := MkFunDecl vS (MkScheme [] [tw] tw) [vw] e_sh.
Definition FD_sh : list FunDecl := [fd_sh].
Definition r_sh : Expr := EApp vS [] [VLoc lw].

Lemma valid_var_g FD Γ Σ x : Γ !! x = Some tw → lw ∈ Σ → TValid DD FD (leaf RVar (MkEJ Θg (MkTyCtx Γ Σ ∅) Ωc (EVal (VVar x)) tw Ωc)).
Proof. intros. apply adequacy_Var. split; [|done]. simpl. split_and!; [done|done|tyat|reflexivity]. Qed.

Lemma valid_t_sh : TValid DD FD_sh t_sh.
Proof.
  apply adequacy_Let. eexists _, _. split_and!; [done|apply valid_var_g; [reflexivity|unfold Σd; set_solver]| |eprem|eprem].
  apply adequacy_Let. eexists _, _. split_and!; [done| | |eprem|eprem]; apply valid_var_g;
    try reflexivity; unfold Σ1, Σ2, Σd; set_solver.
Qed.

Lemma cc_t_sh : ClauseComplete t_sh.
Proof. apply ClauseComplete_nocase. unfold t_sh, leaf. allnodes. Qed.

Definition sup_sh : list Name := [NVar (MkVar 21); NVar (MkVar 22)].

(** Each occurrence of [q] is renamed to its own binder's pick: the second
    let's bound value reads the first binder, its body the second. *)
Example ex_shadow :
  freshen sup_sh e_sh =
    Some (ELet (MkVar 21) tw (EVal (VVar vw)) (ELet (MkVar 22) tw (EVal (VVar (MkVar 21))) (EVal (VVar (MkVar 22))))) ∧
  TValid DD FD_sh (subst_fresh_tree sup_sh Γd e_sh Θg t_sh) ∧
  JudgEq (tconcl (subst_fresh_tree sup_sh Γd e_sh Θg t_sh))
    (JExp (MkEJ Θg GA Ωc (ELet (MkVar 21) tw (EVal (VVar vw)) (ELet (MkVar 22) tw (EVal (VVar (MkVar 21)))
      (EVal (VVar (MkVar 22))))) tw Ωc)).
Proof.
  destruct (lem_subst_fresh DD FD_sh t_sh Θg Γd Σd ∅ Ωc e_sh tw Ωc Θg [] ∅ CHole r_sh fd_sh sup_sh _
    valid_t_sh cc_t_sh eq_refl ltac:(by left) eq_refl ltac:(apply grounded_sub; by_decide) ltac:(fresh_picks) theta_A
    ltac:(split; [constructor|intros a Ha; exfalso; revert Ha; simpl; set_unfold; naive_solver])
    ltac:(intros a Ha; exfalso; revert Ha; simpl; set_unfold; naive_solver)
    ltac:(split; [constructor|intros R HR; exfalso; revert HR; simpl; set_unfold; naive_solver])
    locs_A eq_refl) as (Hv & _ & Hj).
  split_and!; [reflexivity|done|done].
Qed.

(** ** An earlier binder's atom in a later environment *)

Notation vz := (MkVar 17).
Notation A5c := ({[R5 := Started F5c]} : AEnv).
Definition Ωmid : AlCtx := MkAlCtx A5c ∅ U5.
Definition e_in : Expr := ELet vz tw estart (EVal (VVar vw)).
Definition e_ret : Expr := ELetRegion R5 P e_in.

Definition t_w5 : rtree TLabel := leaf RVar (MkEJ Θd' (MkTyCtx (<[vz := tw]> Γd) (Σd ∪ {[lty_loc tw]}) ∅) Ωmid (EVal (VVar vw)) tw Ωmid).
Definition t_in : rtree TLabel :=
  RNode (MkTLabel (RLet Ωmid) (JExp (MkEJ Θd' (MkTyCtx Γd Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) e_in tw Ωmid)))
    [tst F5c; t_w5].
Definition t_ret : rtree TLabel := RNode (MkTLabel (RLetRegion A5c U5) (JExp (MkEJ Θg GA Ωc e_ret tw Ωc))) [t_in].

Notation vR := (MkVar 43).
Definition fd_ret : FunDecl := MkFunDecl vR (MkScheme [] [tw] tw) [vw] e_ret.
Definition FD_ret : list FunDecl := [fd_ret].
Definition r_ret : Expr := EApp vR [] [VLoc lw].

Lemma valid_t_ret : TValid DD FD_ret t_ret.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx, GA. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
      split_and!; [| |unfold Fresh; by_decide|apply AFresh_region_empty|unfold Fresh; by_decide|unfold Fresh; by_decide].
      * apply Fresh_tenv_iff. intros x t Hx. unfold Γd in Hx. map_cases Hx. split; [intros [=]|by_decide].
      * apply Fresh_locset_iff. intros x Hx. unfold Σd in Hx. apply elem_of_singleton in Hx as ->. by_decide.
    + done.
    + set_solver.
    + intros x Hx _. unfold U5 in Hx. by apply elem_of_singleton in Hx as ->.
    + unfold a_remove. by rewrite delete_singleton.
    + unfold U5. apply set_eq. intros x. rewrite elem_of_filter. set_solver.
  - exists t_in. split_and!; [done| |simpl; split_and!; try done].
    apply adequacy_Let. exists (tst F5c), t_w5. split_and!; [done| | |eprem|eprem].
    + apply (TValid_FD []); [unfold tst, tlet5, tmkp, tw2, leaf; allnodes|apply valid_tst, HF5c].
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σd; set_solver|tyat|reflexivity].
Qed.

Lemma cc_t_ret : ClauseComplete t_ret.
Proof. apply ClauseComplete_nocase. unfold t_ret, t_in, t_w5, tst, tlet5, tmkp, tw2, leaf. allnodes. Qed.

Notation y23 := (MkVar 23).
Notation y24 := (MkVar 24).
Definition sup_ret : list Name := [NRegion R9; NVar y23; NAtom L19; NVar y24].

Lemma scope_ret : SFScope e_ret.
Proof.
  split; [by_decide|]. intros a Ha. assert (a = L5) as -> by (revert Ha; simpl; set_unfold; naive_solver).
  simpl. set_unfold. naive_solver.
Qed.

Lemma outputs_ret : SFOutputs GA Ωc e_ret tw Ωc.
Proof.
  intros a Ha. assert (a = L5) as -> by (revert Ha; simpl; set_unfold; naive_solver).
  split_and!; [unfold GA, Ωc; rewrite static_empty; unfold Γd, Σd; by_decide|apply out_empty|by_decide].
Qed.

Lemma regs_ret : SFRegs GA Ωc e_ret tw Ωc.
Proof.
  split; [by_decide|]. intros R HR. assert (R = R5) as -> by (revert HR; simpl; set_unfold; naive_solver).
  split_and!; [unfold GA, Ωc; rewrite static_empty; unfold Γd, Σd; by_decide|apply out_empty|by_decide].
Qed.

Definition e_retF : Expr :=
  ELetRegion R9 P (ELet y23 tw (ELetLoc l19 (LStart R9 P) (ELet y24 (MkLTy P l19) (EData MkP l19 []) (EVal (VVar vw))))
    (EVal (VVar vw))).

Example ex_retained :
  freshen sup_ret e_ret = Some e_retF ∧
  TValid DD FD_ret (subst_fresh_tree sup_ret Γd e_ret Θg t_ret) ∧
  JudgEq (tconcl (subst_fresh_tree sup_ret Γd e_ret Θg t_ret)) (JExp (MkEJ Θg GA Ωc e_retF tw Ωc)).
Proof.
  destruct (lem_subst_fresh DD FD_ret t_ret Θg Γd Σd ∅ Ωc e_ret tw Ωc Θg [] ∅ CHole r_ret fd_ret sup_ret e_retF
    valid_t_ret cc_t_ret eq_refl ltac:(by left) eq_refl ltac:(apply grounded_sub; by_decide) ltac:(fresh_picks) theta_A
    scope_ret outputs_ret regs_ret locs_A eq_refl) as (Hv & _ & Hj).
  split_and!; [reflexivity|done|done].
Qed.

(** The intermediate state: T-Let's second premise, [w], has input [U] =
    [{L₅^{R₅}}] in the original, after the letloc binding [L₅] has closed.
    Its subject names no atom. In the renamed tree that input is
    [{L₁₉^{R₉}}]: the environment maps rename the retained atom, and the
    subject is still a variable. *)
Example ex_retained_mid :
  label_at t_ret [0; 1] = Some (rlabel t_w5) ∧ ac_U Ωmid = {[l5]} ∧
  ∃ lab', label_at (subst_fresh_tree sup_ret Γd e_ret Θg t_ret) [0; 1] = Some lab' ∧
    match lconcl lab' with JExp j => ac_U (ej_in j) = {[l19]} ∧ ∃ x, ej_e j = EVal (VVar x) | _ => False end.
Proof.
  split_and!; [reflexivity|reflexivity|].
  destruct (proj2 (proj2 (lem_subst_fresh_nodes DD FD_ret t_ret Θg Γd Σd ∅ Ωc Ωc e_ret tw Θg [] ∅ CHole r_ret fd_ret
    sup_ret e_retF valid_t_ret cc_t_ret eq_refl ltac:(by left) eq_refl ltac:(apply grounded_sub; by_decide)
    ltac:(fresh_picks) theta_A scope_ret outputs_ret regs_ret locs_A eq_refl [0; 1])) (rlabel t_w5) eq_refl)
    as (Θp & st & Hl & _).
  eexists. split; [exact Hl|]. unfold vlab, am_lab, rg_lab, t_w5, leaf. cbn. split; [|by eexists].
  unfold U5. rewrite rg_locset_singleton, am_locset_singleton. reflexivity.
Qed.

(** ** Two clauses with a common output *)

Notation vC := (MkVar 42).
(** The scrutinee variable of [Examples.TypingMore.ecase]. *)
Notation vyc := (MkVar 1).
Definition fd_c : FunDecl := MkFunDecl vC (MkScheme [] [sc; tw] tw) [vyc; vw] ecase.
Definition FD_c : list FunDecl := [fd_c].
Definition r_c : Expr := EApp vC [] [VLoc ly; VLoc lw].

Lemma valid_tcase_c : TValid DD FD_c tcase.
Proof. apply (TValid_FD []); [unfold tcase, tscr, tcl, leaf; allnodes|apply valid_tcase]. Qed.

Lemma cc_tcase : ClauseComplete tcase.
Proof. apply ex_case_two. Qed.

Definition sup_c : list Name :=
  [NVar (MkVar 50); NAtom (MkAtom 50); NVar (MkVar 51); NAtom (MkAtom 51); NVar (MkVar 52); NAtom (MkAtom 52)].
Definition bsN' : list (Var * LTy) :=
  [(MkVar 50, MkLTy P (MkLoc (MkAtom 50) pRN)); (MkVar 51, MkLTy Tree (MkLoc (MkAtom 51) pR));
   (MkVar 52, MkLTy Tree (MkLoc (MkAtom 52) pR))].
Definition ecaseF : Expr := ECase (VVar vyc) [pLeaf; PClause Node bsN' (EVal (VVar vw))].

Lemma scope_c : SFScope ecase.
Proof.
  split; [by_decide|]. intros a Ha.
  assert (a = MkAtom 7 ∨ a = MkAtom 8 ∨ a = MkAtom 9) as Ha' by (revert Ha; simpl; set_unfold; naive_solver).
  simpl. set_unfold. naive_solver.
Qed.

Lemma outputs_c : SFOutputs Gc Ωc ecase tw Ωc.
Proof.
  intros a Ha. assert (a = MkAtom 7 ∨ a = MkAtom 8 ∨ a = MkAtom 9) as [->|[->| ->]]
    by (revert Ha; simpl; set_unfold; naive_solver);
    (split_and!; [unfold Gc, Ωc; rewrite static_empty; unfold Γc, Σc; by_decide|apply out_empty|by_decide]).
Qed.

Lemma regs_c : SFRegs Gc Ωc ecase tw Ωc.
Proof. split; [by_decide|]. intros R HR. exfalso. revert HR. simpl. set_unfold. naive_solver. Qed.

Lemma locs_c : SFLocs Γc Σc.
Proof. intros y s Hy. unfold Γc in Hy. map_cases Hy; unfold Σc; set_solver. Qed.

(** The second clause's binders are freshened in order, each variable
    then its atom; the first clause has none. Both clauses keep the
    case's output. *)
Example ex_clauses :
  freshen sup_c ecase = Some ecaseF ∧
  TValid DD FD_c (subst_fresh_tree sup_c Γc ecase Θg tcase) ∧
  JudgEq (tconcl (subst_fresh_tree sup_c Γc ecase Θg tcase)) (JExp (MkEJ Θg Gc Ωc ecaseF tw Ωc)) ∧
  ∀ i, i = 1 ∨ i = 2 → ∃ lab', label_at (subst_fresh_tree sup_c Γc ecase Θg tcase) [i] = Some lab' ∧
    match lconcl lab' with JPat j => AlCtxEq (pj_out j) Ωc | _ => False end.
Proof.
  assert (Hgr : Grounded Gc Ωc ∅ (fill CHole r_c) FD_c) by (apply grounded_sub; by_decide).
  assert (Hpk : FreshPicks Θg [] ∅ CHole r_c FD_c sup_c) by fresh_picks.
  destruct (lem_subst_fresh DD FD_c tcase Θg Γc Σc ∅ Ωc ecase tw Ωc Θg [] ∅ CHole r_c fd_c sup_c ecaseF
    valid_tcase_c cc_tcase eq_refl ltac:(by left) eq_refl Hgr Hpk theta_A scope_c outputs_c regs_c locs_c eq_refl)
    as (Hv & _ & Hj).
  split_and!; [reflexivity|done|done|]. intros i Hi.
  assert (Hl : ∃ lab, label_at tcase [i] = Some lab ∧ lconcl lab = JPat (MkPJ Θg sc Gc Ωc (if decide (i = 1) then pLeaf else pNode) tw Ωc))
    by (destruct Hi as [-> | ->]; eexists; split; reflexivity).
  destruct Hl as (lab & Hl & Hc).
  destruct (proj2 (proj2 (lem_subst_fresh_nodes DD FD_c tcase Θg Γc Σc ∅ Ωc Ωc ecase tw Θg [] ∅ CHole r_c fd_c
    sup_c ecaseF valid_tcase_c cc_tcase eq_refl ltac:(by left) eq_refl Hgr Hpk theta_A scope_c outputs_c regs_c locs_c
    eq_refl [i])) lab Hl) as (Θp & st & Hl' & _).
  eexists. split; [exact Hl'|]. unfold vlab, am_lab, rg_lab. rewrite Hc. cbn.
  rewrite rg_alctx_id.
  etransitivity; [apply (am_alctx_agree _ (λ a, a))|apply am_alctx_id]. intros L HL. exfalso. revert HL. apply out_empty.
Qed.

(** ** Negative: a bound atom in the output *)

(** [estart], [letloc L₅ = start R₅ in let q = MkP L₅^{R₅} in w], at its
    derivation's interface ([Examples.TypingMore.tst]): the output [U] is
    [{L₅^{R₅}}], so sf:outputs fails. The exact Freshen output at the
    supply [L₁₆, q₁₆] binds [L₁₆], and it has no derivation at that
    interface. *)
Notation l16 := (MkLoc (MkAtom 16) (MkPos R5 [])).
Definition sup_x : list Name := [NAtom (MkAtom 16); NVar (MkVar 16)].
Definition e_x : Expr :=
  ELetLoc l16 (LStart R5 P) (ELet (MkVar 16) (MkLTy P l16) (EData MkP l16 []) (EVal (VVar vw))).

Example ex_output_exclusion :
  TValid DD [] (tst F5c) ∧
  ¬ SFOutputs (MkTyCtx Γd Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) estart tw Ωmid ∧
  freshen sup_x estart = Some e_x ∧
  ¬ Typing DD [] (JExp (MkEJ Θd' (MkTyCtx Γd Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) e_x tw Ωmid)).
Proof.
  split_and!.
  - apply valid_tst, HF5c.
  - intros H. destruct (H L5 ltac:(by left)) as (_ & Ho & _). apply Ho. right. right.
    apply elem_of_locset_names. exists l5. split; [unfold Ωmid, U5; simpl; set_solver|by left].
  - reflexivity.
  - intros H. destruct (Typing_start_inv _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (A1 & N1 & Hb).
    destruct (Typing_let_inv DD [] _ _ _ _ _ _ _ _ _ _ _ Hb) as ([A2 N2 U2] & H1 & H2).
    apply Typing_data_U in H1.
    destruct (Typing_val_inv' DD [] _ _ _ _ _ _ H2) as [Hr|Hr]; simpl in Hr; [|done].
    destruct Hr as (_ & _ & _ & (_ & _ & HU)). simpl in HU. rewrite <-HU in H1. unfold U5 in H1.
    apply elem_of_singleton in H1. discriminate.
Qed.

(** ** Raw: the supply's sorts *)

(** Freshen is defined exactly when the supply has one name per binding
    occurrence, of its sort, in order. *)
Example ex_raw_sorts :
  freshen [NAtom L19; NRegion R9; NVar y19] elr = None ∧ freshen [NRegion R9; NAtom L19] elr = None ∧
  is_Some (freshen supA elr).
Proof. split_and!; [reflexivity|reflexivity|by eexists]. Qed.
