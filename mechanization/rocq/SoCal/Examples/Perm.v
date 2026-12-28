(** * Name permutations on actual derivations (def:name-permutation, thm:equivariance typing item)

    Complete applications of [SoCal.Results.PermTyping] to valid trees of
    [SoCal.Examples.TypingMore]:
    - [ex_perm_local_region]: [letregion R5 : P in letloc L5^{R5} = start R5 : P in
      let q = MkP L5^{R5} in w] at [Γ = {w ↦ P@L_w^{R2}}], under the swaps
      [w ↔ q], [L_w ↔ L5], [R2 ↔ R5]. The local binder [R5] becomes [R2], a
      region of the root's [Θ]; the body is read at its own permuted [Θ],
      which differs from the root's; T-Let's intermediate state is permuted;
      the let binder and the free variable exchange names.
    - [ex_perm_case]: a case with two clauses, one with three binders, at a
      nonempty [Γ], under swaps that exchange a clause binder with the free
      variable, a binder atom with the scrutinee's atom, and the two regions.
      Clause-completeness is kept.
    - [ex_perm_program]: T-Program and T-FunctionDef, under a permutation whose
      variable bijection moves the declared function name [f] and whose atom
      bijection moves every atom (infinite support). The call and the
      declaration keep the name [f]; renaming the call's name instead breaks
      [Function(f)]; [FixesFuns] fails and the occurrence lists differ, and
      typing is carried all the same.
    - [ex_perm_roundtrip]: the inverse undoes the tree action up to
      equivalence, and the converse theorem returns a derivation of the
      original judgment from the permuted one.
    - [ex_perm_partial_family]: a partial family, undefined at a valid path:
      the observation there stays undefined after permutation; an infinite
      family stays a function, pointwise permuted. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Perm Results.PermLaws Results.PermTyping
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.

(** ** Permutations *)

Definition sw {A} `{EqDecision A} (a b x : A) : A := if decide (x = a) then b else if decide (x = b) then a else x.

Lemma sw_invol {A} `{EqDecision A} (a b x : A) : sw a b (sw a b x) = x.
Proof. unfold sw. repeat case_decide; subst; try done; congruence. Qed.

Definition swap_perm (x y : Var) (L L' : Atom) (R R' : Region) : NamePerm :=
  MkNamePerm (sw x y) (sw x y) (sw_invol x y) (sw_invol x y)
    (sw L L') (sw L L') (sw_invol L L') (sw_invol L L')
    (sw R R') (sw R R') (sw_invol R R') (sw_invol R R').

(** Every atom moves: [L_{2n} ↔ L_{2n+1}]. *)
Definition flip_nat (n : nat) : nat := if Nat.even n then S n else Nat.pred n.

Lemma flip_nat_invol n : flip_nat (flip_nat n) = n.
Proof.
  unfold flip_nat. destruct (Nat.even n) eqn:E.
  - rewrite Nat.even_succ, <-Nat.negb_even, E. done.
  - destruct n as [|n]; [discriminate|]. rewrite Nat.even_succ, <-Nat.negb_even in E.
    apply negb_false_iff in E. simpl. by rewrite E.
Qed.

Lemma flip_nat_moves n : flip_nat n ≠ n.
Proof.
  unfold flip_nat. destruct (Nat.even n) eqn:E; [lia|]. destruct n as [|n]; [discriminate|]. simpl. lia.
Qed.

Definition flip_atom (a : Atom) : Atom := MkAtom (flip_nat (atom_id a)).
Lemma flip_atom_invol a : flip_atom (flip_atom a) = a.
Proof. destruct a. unfold flip_atom. simpl. by rewrite flip_nat_invol. Qed.

(** The three permutations of the examples. *)
Definition exp_pm : NamePerm := swap_perm vw vq Lw L5 R2 R5.
Definition exc_pm : NamePerm := swap_perm vw (MkVar 7) Ly (MkAtom 8) Rb R2.
Definition exf_pm : NamePerm :=
  MkNamePerm (sw vf (MkVar 11)) (sw vf (MkVar 11)) (sw_invol _ _) (sw_invol _ _)
    flip_atom flip_atom flip_atom_invol flip_atom_invol
    (sw Rb Rf) (sw Rb Rf) (sw_invol _ _) (sw_invol _ _).

(** [exf_pm]'s atom bijection has infinite support: it moves every atom. *)
Lemma exf_infinite_support a : pa exf_pm a ≠ a.
Proof. destruct a as [n]. simpl. unfold flip_atom. simpl. intros [= H]. by apply (flip_nat_moves n). Qed.

(** ** A local region: binder exchanged with a region of the root's [Θ] *)

Lemma exp_theta_g : pm_theta exp_pm Θg = {[Rb := Tree; R5 := P]}.
Proof.
  apply map_eq. intros R. rewrite lookup_pm_theta'. simpl. unfold sw, Θg.
  destruct (decide (R = R2)) as [->|H2]; [done|]. destruct (decide (R = R5)) as [->|H5]; [done|].
  destruct (decide (R = Rb)) as [->|Hb]; [done|].
  rewrite !lookup_insert_ne, !lookup_singleton_ne; congruence.
Qed.

Theorem ex_perm_local_region :
  let t := tlr F5c in
  (* the permuted tree is valid (no declarations: [pm ∅ = ∅]) *)
  TValid DD [] (pm_tree exp_pm t) ∧
  (* the root's subject: the binder [R5] became [R2], and the root's Θ has no [R2] *)
  (∃ e0, ej_e (pm_ej exp_pm (MkEJ Θg (MkTyCtx Γd Σd ∅) Ωc elr tw Ωc)) = ELetRegion R2 P e0) ∧
  judg_theta (tconcl (pm_tree exp_pm t)) = ({[Rb := Tree; R5 := P]} : Theta) ∧
  ({[Rb := Tree; R5 := P]} : Theta) !! R2 = None ∧
  (* the body is read at its own permuted Θ, which binds [R2] *)
  (∃ lab, label_at (pm_tree exp_pm t) [0] = Some lab ∧
     judg_theta (lconcl lab) = <[R2 := P]> ({[Rb := Tree; R5 := P]} : Theta)) ∧
  (* T-Let's intermediate state, permuted: [U = {L5^{R5}}] became [{L_w^{R2}}] *)
  label_at (pm_tree exp_pm t) [0; 0] =
    Some (pm_lab exp_pm (MkTLabel (RLet (MkAlCtx {[R5 := Started F5c]} ∅ U5))
      (JExp (MkEJ Θd' (MkTyCtx Γd Σd C5) (MkAlCtx {[R5 := Started F5c]} {[l5]} ∅) elet tw
        (MkAlCtx {[R5 := Started F5c]} ∅ U5))))) ∧
  pm_locset exp_pm U5 = {[MkLoc Lw (MkPos R2 [])]} ∧
  (* the nonempty Γ: [w ↦ P@L_w^{R2}] became [q ↦ P@L5^{R5}]; the let binder [q] became [w] *)
  pm_tenv exp_pm Γd = {[vq := MkLTy P (MkLoc L5 (MkPos R5 []))]} ∧
  pm_expr exp_pm elet = ELet vw (MkLTy P (MkLoc Lw (MkPos R2 []))) (EData MkP (MkLoc Lw (MkPos R2 [])) [])
    (EVal (VVar vq)).
Proof.
  intros t. split_and!.
  - change ([] : list FunDecl) with (pm_funs exp_pm []). apply TValid_pm. apply valid_tlr. done.
  - by eexists.
  - simpl. apply exp_theta_g.
  - done.
  - eexists. split; [rewrite label_at_pm; reflexivity|]. simpl. unfold Θd'. by rewrite pm_theta_insert, exp_theta_g.
  - rewrite label_at_pm. reflexivity.
  - unfold U5. rewrite pm_locset_singleton. reflexivity.
  - unfold Γd, pm_tenv. rewrite map_fmap_singleton, kmap_singleton by apply _. reflexivity.
  - reflexivity.
Qed.

(** ** A case with two clauses: a binder exchanged with a free variable *)

Theorem ex_perm_case :
  TValid DD [] (pm_tree exc_pm tcase) ∧ ClauseComplete (pm_tree exc_pm tcase) ∧
  (* the second clause: its first binder [x7] became [w], its body's free [w] became [x7], and the
     binder atom [L8] became the scrutinee's old atom [L_y]; positions moved from [R_b] to [R2] *)
  label_at (pm_tree exc_pm tcase) [2] =
    Some (MkTLabel RPattern (JPat (MkPJ (pm_theta exc_pm Θg) (MkLTy Tree (MkLoc (MkAtom 8) (MkPos R2 [])))
      (pm_tyctx exc_pm Gc) (pm_alctx exc_pm Ωc)
      (PClause Node [(vw, MkLTy P (MkLoc (MkAtom 7) (MkPos R2 [MkKey Node 1])));
                     (MkVar 8, MkLTy Tree (MkLoc Ly (MkPos R2 [])));
                     (MkVar 9, MkLTy Tree (MkLoc (MkAtom 9) (MkPos R2 [])))] (EVal (VVar (MkVar 7))))
      (pm_lty exc_pm tw) (pm_alctx exc_pm Ωc)))) ∧
  (* the clause's typing context binds [x7] (the old [w]) *)
  pm_tenv exc_pm Γc !! MkVar 7 = Some (pm_lty exc_pm tw).
Proof.
  destruct ex_case_two as (Hv & _ & _ & _ & _ & Hcc). split_and!.
  - change ([] : list FunDecl) with (pm_funs exc_pm []). by apply TValid_pm.
  - by apply ClauseComplete_pm.
  - rewrite label_at_pm. reflexivity.
  - change (MkVar 7) with (pv exc_pm vw). rewrite lookup_pm_tenv. reflexivity.
Qed.

(** ** A program and a function: the variable bijection moves the declared
    function name *)

Theorem ex_perm_program :
  TValid DD (pm_funs exf_pm FDf) (pm_tree exf_pm tprog_f) ∧
  (* the declaration keeps its name, and the call keeps it *)
  pm_funs exf_pm FDf = [MkFunDecl vf (pm_scheme exf_pm ts_f) [] (pm_expr exf_pm body_f)] ∧
  pm_expr exf_pm main_f = EApp vf [MkLoc (MkAtom 1) (MkPos Rf [])] [] ∧
  (* although the variable bijection moves [f], so the source's condition fails *)
  pv exf_pm vf = MkVar 11 ∧ ¬ FixesFuns exf_pm FDf ∧
  (* reading the call's name as a variable would break [Function(f)] *)
  (∀ ts xs e, ¬ FunctionLookup (pm_funs exf_pm FDf) (pv exf_pm vf) ts xs e) ∧
  (* and the occurrence lists then differ from the permuted ones *)
  expr_names (pm_expr exf_pm main_f) ≠ pm_name exf_pm <$> expr_names main_f ∧
  (* the program node: bootstrap data permuted, the declaration's premise at [0] *)
  label_at (pm_tree exf_pm tprog_f) [] =
    Some (MkTLabel (RProgram Rf (MkAtom 1)) (JProg (MkPrJ (pm_theta exf_pm Θf) (pm_top exf_pm prog_f) (pm_lty exf_pm tT)
      (pm_alctx exf_pm Ωm)))) ∧
  label_at (pm_tree exf_pm tprog_f) [0] =
    Some (MkTLabel (RFunDef ∅) (JFun (MkFJ (pm_theta exf_pm Θf) (pm_fd exf_pm fd_f)))) ∧
  (∀ a, pa exf_pm a ≠ a).
Proof.
  split_and!.
  - apply TValid_pm. apply valid_tprog_f.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros H. specialize (H fd_f ltac:(by left)). simpl in H. discriminate.
  - intros ts xs e (fd & Hin & Hn & _). unfold pm_funs, FDf in Hin. simpl in Hin.
    apply elem_of_list_singleton in Hin as ->. simpl in Hn. discriminate.
  - apply expr_names_call_pm. simpl. discriminate.
  - rewrite label_at_pm. reflexivity.
  - rewrite label_at_pm. simpl. unfold pm_lab. simpl. by rewrite pm_locset_empty.
  - apply exf_infinite_support.
Qed.

(** ** The inverse: round trip and converse *)

Theorem ex_perm_roundtrip :
  let t := tlr F5c in
  rtree_rel LabelEq (pm_tree (perm_inv exp_pm) (pm_tree exp_pm t)) t ∧
  (* the converse, from the permuted derivation alone *)
  (∃ t0, Derives DD [] t0 (tconcl t) ∧ rtree_rel LabelEq t0 (pm_tree (perm_inv exp_pm) (pm_tree exp_pm t))) ∧
  (* syntax and finite maps return exactly; an allocation environment pointwise *)
  pm_expr (perm_inv exp_pm) (pm_expr exp_pm elr) = elr ∧
  pm_theta (perm_inv exp_pm) (pm_theta exp_pm Θd') = Θd' ∧
  AEnvEq (pm_aenv (perm_inv exp_pm) (pm_aenv exp_pm {[R5 := Started F5c]})) {[R5 := Started F5c]}.
Proof.
  intros t. split_and!.
  - apply pm_tree_inv.
  - assert (Hd : Derives DD (pm_funs exp_pm []) (pm_tree exp_pm t) (pm_judg exp_pm (tconcl t))).
    { split; [apply TValid_pm, valid_tlr; done|apply tconcl_pm]. }
    destruct (Derives_pm_converse exp_pm DD [] _ _ Hd) as (t0 & Ht0 & Hrel & _). by exists t0.
  - apply pm_expr_inv.
  - apply pm_theta_inv.
  - apply pm_aenv_inv.
Qed.

(** ** A partial family: undefined observations stay undefined *)

Definition Θpart : Theta := {[Rb := Tree]}.
Definition Fpart : Family := λ q, if decide (q = []) then Some Lb else None.
Definition Apart : AEnv := {[Rb := Started Fpart]}.
(** An infinite family: defined at every path, also off [paths(Tree)]. *)
Definition Finf : Family := λ _, Some Lb.

Lemma Fp_undef_obs : observe DD Θpart Apart Rb [MkKey Node 1] = None.
Proof.
  destruct (observe DD Θpart Apart Rb [MkKey Node 1]) as [o|] eqn:E; [|done]. exfalso.
  apply observe_spec in E as (τR & _ & _ & [(HA & _)|(F & L & HA & HF & _)]); unfold Apart in HA;
    rewrite lookup_singleton in HA; [discriminate|]. injection HA as <-. unfold Fpart in HF. by case_decide.
Qed.

Theorem ex_perm_partial_family :
  (* [Node,1] is a path of [Tree], and the family is undefined there *)
  PathOf DD Tree [MkKey Node 1] ∧ Fpart [MkKey Node 1] = None ∧
  observe DD Θpart Apart Rb [MkKey Node 1] = None ∧
  (* after permutation: still undefined at the image region *)
  observe DD (pm_theta exf_pm Θpart) (pm_aenv exf_pm Apart) (pr exf_pm Rb) [MkKey Node 1] = None ∧
  pm_fam exf_pm Fpart [MkKey Node 1] = None ∧
  (* defined at ε, before and after, at the permuted location [L_1^{R_f}] *)
  observe DD Θpart Apart Rb [] = Some (OLoc (MkLoc Lb (MkPos Rb []))) ∧
  observe DD (pm_theta exf_pm Θpart) (pm_aenv exf_pm Apart) Rf [] = Some (OLoc (MkLoc (MkAtom 1) (MkPos Rf []))) ∧
  (* an infinite family: permuted pointwise at every path, returned pointwise by the inverse *)
  (∀ q, pm_fam exf_pm Finf q = Some (MkAtom 1)) ∧ FamEq (pm_fam (perm_inv exf_pm) (pm_fam exf_pm Finf)) Finf.
Proof.
  split_and!.
  - apply paths_Tree. by right.
  - done.
  - apply Fp_undef_obs.
  - by rewrite observe_pm, Fp_undef_obs.
  - by apply pm_fam_None.
  - apply observe_spec. exists Tree. split_and!; [done|apply paths_Tree; by left|]. right.
    exists Fpart, Lb. by split_and!.
  - change Rf with (pr exf_pm Rb). rewrite observe_pm.
    assert (Hd : observe DD Θpart Apart Rb [] = Some (OLoc (MkLoc Lb (MkPos Rb [])))).
    { apply observe_spec. exists Tree. split_and!; [done|apply paths_Tree; by left|]. right.
      exists Fpart, Lb. by split_and!. }
    by rewrite Hd.
  - done.
  - apply pm_fam_inv.
Qed.
