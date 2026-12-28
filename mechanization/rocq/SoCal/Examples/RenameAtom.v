(** * Output-atom containment and atom renaming: examples

    **Valid derivations** (each a checked typing tree):
    - [ex_let_intermediate]: containment through T-Let's intermediate
      context in the derivation [t4] of [Examples.Typing]: the first
      premise's output [U] gains [L₂^R], named by that premise's subject,
      and T-Let's rule datum (the intermediate context) names only the
      node's own atoms.
    - [ex_zero_clause]: [Examples.TypingMore.tzero], a valid case with no
      clause, outputs [N = {L_w^{R₂}}], whose atom is in neither subject
      nor inputs. Unrestricted containment fails; the tree is not
      clause-complete.
    - [ex_rename_alloc]: [t1] of [Examples.Typing] (T-Let, constructors,
      T-LetLoc-Advance-Field/-Tags/-After) renamed at its bootstrap atom
      [L ↦ L₆₀]: a valid clause-complete tree with the exact renamed
      conclusion; T-LetLoc-Advance-Tags' chain-root datum is renamed.
    - [ex_app_shared_region]: a call at a scheme with two argument
      locations in one region, both actual locations [L_w^{R₂}]; renamed
      at [L_w ↦ L₆₁]. The declaration, and so T-App's rule datum, is the
      same; the call-site locations are renamed. [ex_app_target_in_decl]
      renames to an atom the declaration's scheme quantifies.
    - [ex_trace_case_rename]: the case [tasym] of [Examples.TraceCase],
      whose clauses write differently ([Leaf] writes [Desc(R, ε)], the call
      only reads), renamed: [W ∋ R.ε], [W_all ∌ R.ε], [Asym] and
      [MustAgree] as before.

    **Predicate examples** (no derivation claimed):
    - [ex_infinite_support]: a family returning one atom at every path
      (infinite support): a different atom is fresh, and the renamed
      family returns its image everywhere. [ex_no_fresh_atom]: a family
      returning [MkAtom (length π)] names every atom; no atom is fresh for
      it, so a fresh atom is not assumed to exist.
    - [ex_collision]: a constraint environment with keys [L^R] and
      [L₆₀^R]; under [L ↦ L₆₀] both collide and the image has no entry at
      [L₆₀^R], explicitly.
    - [ex_noninjective]: [L ↦ L₆₀] identifies [L] and [L₆₀], yet is
      injective on the atoms of every node of [t1]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Results.AllocDomain Traces Coherent Results.Coherent Prepare
  AtomMap Results.AtomMap Results.OutputAtoms Results.AtomEquiv Results.RenameAtom Results.TraceRename
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.TraceCase.

Notation L60 := (MkAtom 60).
Notation L61 := (MkAtom 61).

Lemma fresh_static a G Ω : FreshCtx a G Ω → ¬ StaticOcc G Ω a.
Proof. intros (H1 & H2 & H3 & H4 & H5 & H6) [H|[H|[H|[H|[H|H]]]]]; contradiction. Qed.

Ltac cc := match goal with
  | |- ClauseComplete _ =>
      apply ClauseComplete_node; split;
        [let n := fresh "n" in let Hn := fresh "Hn" in intros n Hn; simpl in Hn;
           first [discriminate Hn|injection Hn as <-; lia]|cc]
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => constructor; [cc|cc]
  end.

Ltac fresh_set := apply Fresh_locset_iff; intros ?x ?Hx; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.

(** ** Containment through T-Let's intermediate context (valid) *)

Lemma cc_t4 : ClauseComplete t4.
Proof. cc. Qed.

Example ex_let_intermediate :
  (∀ L, OutOcc Ω4 (NAtom L) →
     NAtom L ∈ expr_names (EData Leaf (lr L2) []) ∨ StaticOcc (MkTyCtx Γ1 Σ1 C2) Ω3 (NAtom L)) ∧
  OutOcc Ω4 (NAtom L2) ∧ NAtom L2 ∈ expr_names (EData Leaf (lr L2) []) ∧
  (∀ L, RuleOcc (RLet Ω4) L → NAtom L ∈ expr_names e4 ∨ StaticOcc (MkTyCtx Γ1 Σ1 C2) Ω3 (NAtom L)).
Proof.
  assert (Hcc0 : ClauseComplete t4leaf) by cc.
  split_and!.
  - exact (lem_output_atoms (DD := DD) (FD := []) t4leaf _ _ _ _ _ _ DD_wf valid_t4leaf Hcc0 eq_refl).
  - right. right. apply atom_locset. exists (lr L2). split; [unfold U4; set_solver|done].
  - by_decide.
  - exact (rule_atoms (DD := DD) (FD := []) _ _ _ _ _ _ _ _ valid_t4 cc_t4 eq_refl).
Qed.

(** ** A case with no clause defeats unrestricted containment (valid) *)

Lemma fresh_zero : FreshCtx (NAtom Lw) Gz Ωc.
Proof.
  unfold FreshCtx, Gz, Ωc. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
  - apply Fresh_tenv_iff. intros x t Hx. map_cases Hx. split; [intros [=]|by_decide].
  - fresh_set.
  - apply Fresh_cenv_iff. intros l le Hl. by rewrite lookup_empty in Hl.
  - apply AFresh_empty.
  - fresh_set.
  - fresh_set.
Qed.

Example ex_zero_clause :
  TValid DD [] tzero ∧ ¬ ClauseComplete tzero ∧
  tconcl tzero = JExp (MkEJ Θz Gz Ωc (ECase (VVar vu) []) tw Ωany) ∧ OutOcc Ωany (NAtom Lw) ∧
  NAtom Lw ∉ expr_names (ECase (VVar vu) []) ∧ ¬ StaticOcc Gz Ωc (NAtom Lw) ∧
  ¬ (∀ L, OutOcc Ωany (NAtom L) → NAtom L ∈ expr_names (ECase (VVar vu) []) ∨ StaticOcc Gz Ωc (NAtom L)).
Proof.
  destruct ex_case_zero as [Hv Hcc].
  assert (Ho : OutOcc Ωany (NAtom Lw)) by (right; left; apply atom_locset; exists lw; split; [set_solver|done]).
  assert (He : NAtom Lw ∉ expr_names (ECase (VVar vu) [])) by by_decide.
  assert (Hs : ¬ StaticOcc Gz Ωc (NAtom Lw)) by apply fresh_static, fresh_zero.
  split_and!; try done. intros H. by destruct (H Lw Ho).
Qed.

(** ** Renaming a derivation with allocation updates (valid) *)

Lemma cc_t1 : ClauseComplete t1.
Proof. cc. Qed.

Lemma fresh_t1 : NAtom L60 ∉ expr_names e1 ∧ ¬ StaticOcc (MkTyCtx ∅ ∅ C0) Ω0 (NAtom L60).
Proof.
  split; [by_decide|]. apply fresh_static. unfold FreshCtx, Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
  - apply Fresh_tenv_iff. intros x t Hx. by rewrite lookup_empty in Hx.
  - fresh_set.
  - apply Fresh_cenv_iff. intros l le Hl. unfold C0 in Hl. apply lookup_singleton_Some in Hl as [<- <-].
    split; by_decide.
  - by apply AFresh_atom_const.
  - unfold N0. fresh_set.
  - fresh_set.
Qed.

Example ex_rename_alloc :
  TValid DD [] (am_tree (repl Lb L60) t1) ∧ ClauseComplete (am_tree (repl Lb L60) t1) ∧
  tconcl (am_tree (repl Lb L60) t1) =
    JExp (MkEJ Θb (am_tyctx (repl Lb L60) (MkTyCtx ∅ ∅ C0)) (am_alctx (repl Lb L60) Ω0)
            (atom_rename Lb L60 e1) (am_lty (repl Lb L60) tT) (am_alctx (repl Lb L60) Ωf)) ∧
  lty_loc (am_lty (repl Lb L60) tT) = lr L60 ∧
  ∃ J, label_at (am_tree (repl Lb L60) t1) [1; 0] = Some (MkTLabel (RTags [P; Tree; Tree] L60) J).
Proof.
  destruct fresh_t1 as [He Hs].
  destruct (lem_rename_atom DD [] Lb L60 t1 _ _ _ _ _ _ valid_t1 cc_t1 eq_refl He Hs ltac:(by_decide))
    as (Hv & Hcc & Hc & _).
  split_and!; [done|done|done|reflexivity|]. rewrite label_at_am. eexists. reflexivity.
Qed.

(** ** A call at a scheme sharing a region (valid) *)

Definition ts_sr : Scheme :=
  MkScheme [(MkAtom 11, MkRegion 6); (MkAtom 12, MkRegion 6); (MkAtom 13, MkRegion 8)]
    [MkLTy P (loc_root (MkAtom 11) (MkRegion 6)); MkLTy P (loc_root (MkAtom 12) (MkRegion 6))]
    (MkLTy Tree (loc_root (MkAtom 13) (MkRegion 8))).
Definition fd_sr : FunDecl := MkFunDecl vg ts_sr [MkVar 12; MkVar 13] body_g.
Definition FDsr : list FunDecl := [fd_sr].

Definition jsr : EJ :=
  MkEJ Θg (MkTyCtx Γg Σg C0) Ωg (EApp vg [lw; lw; lr Lb] [VVar vw; VVar vw]) tT (MkAlCtx (Ac Lb) ∅ (∅ ∪ {[lr Lb]})).
Definition tsr : rtree TLabel :=
  RNode (MkTLabel (RApp ts_sr [MkVar 12; MkVar 13] body_g) (JExp jsr)) [leaf RVar jw; leaf RVar jw].

Lemma valid_jw_sr : TValid DD FDsr (leaf RVar jw).
Proof. apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σg; set_solver|tyat|reflexivity]. Qed.

Lemma valid_tsr : TValid DD FDsr tsr.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + exists fd_sr. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'.
    + split_and!; [done| |].
      * intros [|[|i]] a Ha; simpl in Ha; simplify_eq; by eexists.
      * by eexists.
    + done.
    + done.
    + intros i k qi qk li lk Hi Hk Hli Hlk Hr.
      destruct i as [|[|[|i]]], k as [|[|[|k]]]; simpl in *; simplify_eq; done.
    + done.
    + done.
    + tyat.
    + unfold N0. set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * apply notin_fieldlinks_none. reflexivity.
      * intros (l1 & le & Hl1 & Hs). unfold C0 in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
      * intros Lx Hin. unfold N0 in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
    + reflexivity.
    + intros x. unfold N0. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
      set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
    + done.
  - done.
  - intros [|[|i]] v k Hv Hk; simpl in *; simplify_eq; split; try apply valid_jw_sr.
    + exists (MkLTy P (loc_root (MkAtom 11) (MkRegion 6))), lw. split_and!; [done|done|]. eprem.
    + exists (MkLTy P (loc_root (MkAtom 12) (MkRegion 6))), lw. split_and!; [done|done|]. eprem.
Qed.

Lemma fresh_sr : NAtom L61 ∉ expr_names (ej_e jsr) ∧ ¬ StaticOcc (MkTyCtx Γg Σg C0) Ωg (NAtom L61).
Proof.
  split; [by_decide|]. apply fresh_static. unfold FreshCtx, Ωg. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
  - apply Fresh_tenv_iff. intros x t Hx. unfold Γg in Hx. map_cases Hx. split; [intros [=]|by_decide].
  - unfold Σg. fresh_set.
  - apply Fresh_cenv_iff. intros l le Hl. unfold C0 in Hl. apply lookup_singleton_Some in Hl as [<- <-].
    split; by_decide.
  - by apply AFresh_atom_const.
  - unfold N0. fresh_set.
  - fresh_set.
Qed.

Example ex_app_shared_region :
  TValid DD FDsr tsr ∧
  TValid DD FDsr (am_tree (repl Lw L61) tsr) ∧ ClauseComplete (am_tree (repl Lw L61) tsr) ∧
  label_at (am_tree (repl Lw L61) tsr) [] =
    Some (MkTLabel (RApp ts_sr [MkVar 12; MkVar 13] body_g) (JExp (am_ej (repl Lw L61) jsr))) ∧
  ej_e (am_ej (repl Lw L61) jsr) =
    EApp vg [MkLoc L61 (MkPos R2 []); MkLoc L61 (MkPos R2 []); lr Lb] [VVar vw; VVar vw].
Proof.
  destruct fresh_sr as [He Hs].
  assert (Hcc : ClauseComplete tsr) by cc.
  destruct (lem_rename_atom DD FDsr Lw L61 tsr _ _ _ _ _ _ valid_tsr Hcc eq_refl He Hs ltac:(by_decide))
    as (Hv & Hcc' & _).
  split_and!; [apply valid_tsr|done|done|reflexivity|reflexivity].
Qed.

(** The target may occur in the declarations: [L_w ↦ MkAtom 11], an atom
    the declaration's scheme quantifies. Only the call site is renamed. *)
Example ex_app_target_in_decl :
  NAtom (MkAtom 11) ∈ scheme_names ts_sr ∧
  TValid DD FDsr (am_tree (repl Lw (MkAtom 11)) tsr) ∧
  label_at (am_tree (repl Lw (MkAtom 11)) tsr) [] =
    Some (MkTLabel (RApp ts_sr [MkVar 12; MkVar 13] body_g) (JExp (am_ej (repl Lw (MkAtom 11)) jsr))).
Proof.
  assert (He : NAtom (MkAtom 11) ∉ expr_names (ej_e jsr)) by by_decide.
  assert (Hs : ¬ StaticOcc (MkTyCtx Γg Σg C0) Ωg (NAtom (MkAtom 11))).
  { apply fresh_static. unfold FreshCtx, Ωg. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
    - apply Fresh_tenv_iff. intros x t Hx. unfold Γg in Hx. map_cases Hx. split; [intros [=]|by_decide].
    - unfold Σg. fresh_set.
    - apply Fresh_cenv_iff. intros l le Hl. unfold C0 in Hl. apply lookup_singleton_Some in Hl as [<- <-].
      split; by_decide.
    - by apply AFresh_atom_const.
    - unfold N0. fresh_set.
    - fresh_set. }
  assert (Hcc : ClauseComplete tsr) by cc.
  destruct (lem_rename_atom DD FDsr Lw (MkAtom 11) tsr _ _ _ _ _ _ valid_tsr Hcc eq_refl He Hs ltac:(by_decide))
    as (Hv & _ & _).
  split_and!; [by_decide|done|reflexivity].
Qed.

(** ** Families with infinite support (predicate) *)

Definition F_inf : Family := λ _, Some Lb.
Definition A_inf : AEnv := {[Rb := Started F_inf]}.

Example ex_infinite_support :
  (∀ π, F_inf π = Some Lb) ∧ AFresh (NAtom L60) A_inf ∧
  am_aenv (repl Lb L60) A_inf !! Rb = Some (Started (am_fam (repl Lb L60) F_inf)) ∧
  (∀ π, am_fam (repl Lb L60) F_inf π = Some L60).
Proof.
  split_and!.
  - done.
  - apply AFresh_atom. intros R f π L' HA Hf. unfold A_inf in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold F_inf in Hf. injection Hf as <-. done.
  - by rewrite lookup_am_aenv.
  - intros π. reflexivity.
Qed.

Definition F_all : Family := λ π, Some (MkAtom (length π)).
Definition A_all : AEnv := {[Rb := Started F_all]}.

Example ex_no_fresh_atom : ∀ a, ¬ AFresh (NAtom a) A_all.
Proof.
  intros [n] Hf. apply Hf. exists Rb, (Started F_all). split; [reflexivity|]. right.
  exists (replicate n κN1), (MkAtom (length (replicate n κN1))). split; [done|]. by rewrite length_replicate.
Qed.

(** ** Located-key collision (predicate) *)

Definition C_col : CEnv := {[MkLoc Lb pR := LStart Rb Tree; MkLoc L60 pR := LStart Rb P]}.

Example ex_collision :
  C_col !! MkLoc Lb pR = Some (LStart Rb Tree) ∧ C_col !! MkLoc L60 pR = Some (LStart Rb P) ∧
  collides (repl Lb L60) C_col (MkLoc Lb pR) = true ∧ collides (repl Lb L60) C_col (MkLoc L60 pR) = true ∧
  am_cenv (repl Lb L60) C_col !! MkLoc L60 pR = None.
Proof.
  assert (H0 : C_col !! MkLoc Lb pR = Some (LStart Rb Tree)) by reflexivity.
  assert (H1 : C_col !! MkLoc L60 pR = Some (LStart Rb P)) by reflexivity.
  assert (Hc0 : collides (repl Lb L60) C_col (MkLoc Lb pR) = true).
  { apply collides_spec. exists (MkLoc L60 pR), (LStart Rb P). split_and!; [done|intros [=]|reflexivity]. }
  assert (Hc1 : collides (repl Lb L60) C_col (MkLoc L60 pR) = true).
  { apply collides_spec. exists (MkLoc Lb pR), (LStart Rb Tree). split_and!; [done|intros [=]|reflexivity]. }
  split_and!; [done|done|done|done|].
  destruct (am_cenv (repl Lb L60) C_col !! MkLoc L60 pR) as [v|] eqn:E; [|done].
  apply lookup_am_cenv in E as (k & v0 & Hk & Hc & _). unfold C_col in Hk.
  apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [congruence|].
  apply lookup_singleton_Some in Hk as [<- _]. congruence.
Qed.

(** ** Non-injective, yet injective on the support (predicate and valid) *)

Example ex_noninjective :
  Lb ≠ L60 ∧ repl Lb L60 Lb = repl Lb L60 L60 ∧
  ∀ p1 p2 lab1 lab2 a b, label_at t1 p1 = Some lab1 → label_at t1 p2 = Some lab2 →
    LabelOcc lab1 a → LabelOcc lab2 b → repl Lb L60 a = repl Lb L60 b → a = b.
Proof.
  assert (Hne : Lb ≠ L60) by (intros [=]).
  split_and!; [done|by apply repl_not_injective|].
  destruct fresh_t1 as [He Hs]. apply (repl_inj_support DD [] Lb L60 t1 valid_t1 cc_t1 I). simpl.
  by intros [?|?].
Qed.

(** ** Traces and MustAgree of a renamed case (valid) *)

Lemma fresh_tasym : NAtom L60 ∉ expr_names (ECase (VVar vy) [PClause Leaf [] (EData Leaf (lr Lb) []); PClause Node bsN main_f]) ∧
  ¬ StaticOcc Gk Ωi (NAtom L60).
Proof.
  split; [by_decide|]. apply fresh_static. unfold FreshCtx, Gk, Gs, Ωi. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [| | | | |unfold Fresh; by_decide].
  - fresh_tenv_k.
  - fresh_set_k.
  - apply Fresh_cenv_iff. intros x le Hx. unfold C0 in Hx. apply lookup_singleton_Some in Hx as [<- <-].
    split; by_decide.
  - by apply AFresh_atom_const.
  - fresh_set_k.
Qed.

Example ex_trace_case_rename :
  TValid DD FDf (am_tree (repl Lb L60) tasym) ∧ ClauseComplete (am_tree (repl Lb L60) tasym) ∧
  tconcl (am_tree (repl Lb L60) tasym) =
    JExp (MkEJ Θf (am_tyctx (repl Lb L60) Gk) (am_alctx (repl Lb L60) Ωi)
      (ECase (VVar vy) [PClause Leaf [] (EData Leaf (lr L60) []); PClause Node bsN (EApp vf [lr L60] [])])
      (am_lty (repl Lb L60) tT) (am_alctx (repl Lb L60) Ωm)) ∧
  W DD (am_tree (repl Lb L60) tasym) pR ∧ ¬ W_all DD (am_tree (repl Lb L60) tasym) pR ∧
  Asym DD (rkids (am_tree (repl Lb L60) tasym)) pR ∧ MustAgree DD (am_tree (repl Lb L60) tasym) pR ∧
  (∀ q, W DD (am_tree (repl Lb L60) tasym) q ↔ W DD tasym q) ∧
  (∀ q, W_all DD (am_tree (repl Lb L60) tasym) q ↔ W_all DD tasym q) ∧
  (∀ q, FirstRead DD (am_tree (repl Lb L60) tasym) q ↔ FirstRead DD tasym q) ∧
  (∀ q, MustAgree DD (am_tree (repl Lb L60) tasym) q ↔ MustAgree DD tasym q).
Proof.
  destruct ex_asym_W as (Hv & Hcc & HW & HWa & HA & HM & _). destruct fresh_tasym as [He Hs].
  destruct (lem_mustagree_rename_atom DD FDf Lb L60 tasym _ _ _ _ _ _ Hv Hcc eq_refl He Hs)
    as (Hv' & Hcc' & EW & EWa & EF & EM).
  split_and!; try done.
  - by apply EW.
  - by rewrite EWa.
  - exact (proj2 (Asym_relabel DD (am_lab (repl Lb L60)) (Keeps_am DD _) (rkids tasym) pR) HA).
  - by apply EM.
Qed.
