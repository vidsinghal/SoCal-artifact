(** * Pending provenance, disjointness and result classification: examples

    - **Typed derivations**, on the document's program [t1]
      ([SoCal.Examples.Typing]):
      - [ex_let_intermediate]: T-Let's intermediate state. [L^{R.(Node,1)}]
        is pending at the [let]'s input and complete in its continuation's
        [Σ], and the continuation's input pending set, the first premise's
        output, no longer holds it. [disjoint_descends] gives disjointness
        at that occurrence.
      - [ex_strict_descendant]: T-LetLoc-Advance-Tags adds [L₂^{R.(Node,1)}]
        at its continuation's input, a strict descendant of the position
        [R.ε] it binds at ([nursery_intro_at]). [pending_prov] shows that
        [L₃^{R.(Node,1)}], pending deeper in the tree and not at the root, is
        added by some [letloc] occurrence. [nursery_intro_at] at the
        T-LetLoc-After occurrence [t5], address [[1;0;0;1]], shows that
        occurrence is the one that adds it.
      - [ex_result_first_premise]: [let p : P@L^{R.(Node,1)} = MkP L^{R.(Node,1)} in p].
        The result is outside [Σ] and equal to the bound expression's
        result. [result_dest] names a constructor occurrence requiring it
        pending. The only such occurrence is the first premise's, at
        address [[0]].
    - **Typed derivation, not clause-complete**: [ex_zero_clause_obstruction].
      A case whose clauses are zero-clause cases is valid, concludes at a
      result naming the Node clause's annotation atom [L₇], and is not
      clause-complete; [CaseAtomsFixed] fails for it. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Traversal Syntax Names Results.Names Envs Results.Envs Deriv Results.Deriv Prepare
  Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms Results.Inversion Results.SubstBridge
  Results.SubstVal Results.Nursery Results.CaseAtoms Examples.Foundations Examples.TypingLib Examples.Typing.

Ltac cc_tac := repeat lazymatch goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split; [intros ? Hn; discriminate Hn|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end.

Lemma cc_t1 : ClauseComplete t1.
Proof. unfold t1, t1leaf, t2, t3, t4, t4leaf, t5, t6, t6leaf, t7, leaf. cc_tac. Qed.

(** ** T-Let's intermediate state *)

Example ex_let_intermediate :
  lf ∈ N0 ∧ lf ∉ N1 ∧ lf ∈ Σ1 ∧ label_at t1 [1] = Some (rlabel t2) ∧ Σ1 ## N1 ∧ AllNodes NodeDisj t1.
Proof.
  assert (Hall : AllNodes NodeDisj t1).
  { apply (disjoint_descends (DD := DD) (FD := [])); [apply valid_t1|apply cc_t1|done|]. intros ? ? ? ? ? Hs. simpl in Hs.
    injection Hs as <- <- <- <- <-. set_solver. }
  assert (Hl : label_at t1 [1] = Some (rlabel t2)) by reflexivity.
  split_and!; [unfold N0; set_solver|unfold N1; set_solver|unfold Σ1; set_solver|done| |done].
  destruct (Hall [1] _ Hl Θb (MkTyCtx Γ1 Σ1 C0) Ω1 tT Ωf eq_refl) as (H & _). exact H.
Qed.

(** ** Provenance at a strict descendant *)

Example ex_strict_descendant :
  label_at t1 [1; 0] = Some (rlabel t3) ∧
  letloc_bind (rlabel t3) = Some (L2, pR) ∧ ValidDesc DD Θb pR pRN ∧ pRN ≠ pR ∧
  (∃ ρ Θ G Ω τ Ω', letloc_bind (rlabel t3) = Some (loc_atom (MkLoc L2 pRN), ρ) ∧
     JStat (lconcl (rlabel t3)) = Some (Θ, G, Ω, τ, Ω') ∧ ValidDesc DD Θ ρ pRN ∧
     ∀ u, u ∈ ac_U Ω → loc_atom u ≠ L2) ∧
  MkLoc L3 pRN ∈ N5 ∧ MkLoc L3 pRN ∉ N0 ∧ IntroIn DD t1 (MkLoc L3 pRN) ∧
  label_at t1 [1; 0; 0; 1] = Some (rlabel t5) ∧ LocalAdd t5 0 (MkLoc L3 pRN) ∧
  (∃ ρ Θ G Ω τ Ω', letloc_bind (rlabel t5) = Some (L3, ρ) ∧ JStat (lconcl (rlabel t5)) = Some (Θ, G, Ω, τ, Ω') ∧
     ValidDesc DD Θ ρ pRN ∧ ρ = pR).
Proof.
  assert (Hadd : LocalAdd t3 0 (MkLoc L2 pRN)).
  { exists t4, Θb, (MkTyCtx Γ1 Σ1 C2), Ω3, tT, Ωf. split_and!; [done|done|unfold N3; simpl; set_solver|].
    unfold ThreadN. simpl. intros (Θ & G & Ω & τ & Ω' & Hs & Hx). injection Hs as <- <- <- <- <-.
    unfold N2, N1 in Hx. simpl in Hx. set_solver. }
  destruct (nursery_intro_at (DD := DD) (FD := []) t1 [1; 0] t3 0 _ valid_t1 eq_refl ltac:(done) Hadd)
    as (ρ & Θ & G & Ω & τ & Ω' & Hl & Hb & Hs & Hd & Hu).
  assert (Hpp : PendProv (DD := DD) t1 N0).
  { apply (pending_prov (DD := DD) (FD := []) t1 valid_t1 cc_t1 ltac:(done)). intros ? ? ? ? ? Hs'. simpl in Hs'.
    injection Hs' as <- <- <- <- <-. done. }
  assert (Hl6 : label_at t1 [1; 0; 0; 1; 0] = Some (rlabel t6)) by reflexivity.
  destruct (Hpp [1; 0; 0; 1; 0] _ Hl6 Θb (MkTyCtx Γ4 Σ4 C3) Ω5 tT Ωf eq_refl (MkLoc L3 pRN)
    ltac:(left; unfold Ω5, N5; simpl; set_solver)) as [Hin|Hin]; [unfold N0 in Hin; set_solver|].
  assert (Hadd5 : LocalAdd t5 0 (MkLoc L3 pRN)).
  { exists t6, Θb, (MkTyCtx Γ4 Σ4 C3), Ω5, tT, Ωf. split_and!; [done|done|unfold Ω5, N5; simpl; set_solver|].
    unfold ThreadN. simpl. intros (Θ' & G' & Ω'' & τ' & Ω''' & Hs' & Hx). injection Hs' as <- <- <- <- <-.
    unfold Ω4, N4 in Hx. simpl in Hx. set_solver. }
  destruct (nursery_intro_at (DD := DD) (FD := []) t1 [1; 0; 0; 1] t5 0 _ valid_t1 eq_refl ltac:(done) Hadd5)
    as (ρ5 & Θ5 & G5 & Ω5' & τ5 & Ω5'' & Hl5 & Hb5 & Hs5 & Hd5 & _).
  assert (Hρ5 : ρ5 = pR) by (simpl in Hb5; by injection Hb5).
  split_and!; [done|reflexivity| |discriminate|by exists ρ, Θ, G, Ω, τ, Ω'|unfold N5; set_solver|unfold N0; set_solver|done
    |done|done|by exists ρ5, Θ5, G5, Ω5', τ5, Ω5''].
  split; [done|]. right. exists Tree. split; [reflexivity|]. exists Tree, [MkKey Node 1]. split_and!; [constructor|apply PathOf_Tree_N1|done].
Qed.

(** ** A result through T-Let's first premise *)

Definition e_ret : Expr := ELet vp (MkLTy P lf) (EData MkP lf []) (EVal (VVar vp)).
Definition tret : rtree TLabel :=
  RNode (MkTLabel (RLet Ω1) (JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 e_ret (MkLTy P lf) Ω1)))
    [t1leaf; leaf RVar (MkEJ Θb (MkTyCtx Γ1 Σ1 C0) Ω1 (EVal (VVar vp)) (MkLTy P lf) Ω1)].

Lemma valid_tret : TValid DD [] tret.
Proof.
  apply (adequacy_Let Ω1). eexists _, _. split_and!; [done|apply valid_t1leaf| |eprem|eprem].
  apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σ1; set_solver|tyat|reflexivity].
Qed.

Example ex_result_first_premise :
  lf ∉ (∅ : LocSet) ∧
  (∃ p lab, label_at tret p = Some lab ∧ DestReq lab lf) ∧
  label_at tret [0] = Some (rlabel t1leaf) ∧ DestReq (rlabel t1leaf) lf ∧
  (∀ p lab, label_at tret p = Some lab → DestReq lab lf → p = [0]).
Proof.
  assert (Hcc : ClauseComplete tret) by (unfold tret, t1leaf, leaf; cc_tac).
  split_and!; [set_solver| |reflexivity| |].
  3:{ intros [|[|[|i]] p] lab Hl Hd; unfold label_at in Hl; simpl in Hl.
      - injection Hl as <-. simpl in Hd. done.
      - destruct p; simpl in Hl; [done|]. destruct n; simpl in Hl; discriminate.
      - destruct p as [|n p]; simpl in Hl; [injection Hl as <-; simpl in Hd; done|]. destruct n; simpl in Hl; discriminate.
      - discriminate. }
  - apply (result_dest (DD := DD) (FD := []) tret valid_tret Hcc ltac:(done) _ _ _ _ _ eq_refl). simpl. set_solver.
  - split; [done|]. unfold N0. simpl. set_solver.
Qed.

(** ** Clause-completeness matters *)

Notation T7 := (MkTy 7).
Notation R3 := (MkRegion 3).
Notation zy := (MkVar 40).
Notation zu := (MkVar 41).
Notation zly := (MkLoc (MkAtom 41) pR).
Notation zlu := (MkLoc (MkAtom 42) (MkPos R3 [])).
Notation L7 := (MkAtom 7).

Definition Θo : Theta := {[Rb := Tree; R3 := T7]}.
Definition Γo : TEnv := {[zy := MkLTy Tree zly; zu := MkLTy T7 zlu]}.
Definition Σo : LocSet := {[zly; zlu]}.
Definition Go : TyCtx := MkTyCtx Γo Σo ∅.
Definition Ωe : AlCtx := MkAlCtx ∅ ∅ ∅.
Definition so : LTy := MkLTy Tree zly.
Definition tstar : LTy := MkLTy Tree (MkLoc L7 pR).

Definition bsO : list (Var * LTy) :=
  [(MkVar 7, MkLTy P (MkLoc L7 pRN)); (MkVar 8, MkLTy Tree (MkLoc (MkAtom 8) pR));
   (MkVar 9, MkLTy Tree (MkLoc (MkAtom 9) pR))].
Definition ezero : Expr := ECase (VVar zu) [].
Definition patsO : list Pat := [PClause Leaf [] ezero; PClause Node bsO ezero].

Definition tz (G : TyCtx) : rtree TLabel :=
  RNode (MkTLabel (RCase (MkLTy T7 zlu)) (JExp (MkEJ Θo G Ωe ezero tstar Ωe)))
    [leaf RVar (MkEJ Θo G Ωe (EVal (VVar zu)) (MkLTy T7 zlu) Ωe)].
Definition tclO (p : Pat) (bs : list (Var * LTy)) : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θo so Go Ωe p tstar Ωe))) [tz (MkTyCtx (bind_vars Γo bs) (bind_locs Σo bs) ∅)].
Definition tobs : rtree TLabel :=
  RNode (MkTLabel (RCase so) (JExp (MkEJ Θo Go Ωe (ECase (VVar zy) patsO) tstar Ωe)))
    [leaf RVar (MkEJ Θo Go Ωe (EVal (VVar zy)) so Ωe); tclO (PClause Leaf [] ezero) []; tclO (PClause Node bsO ezero) bsO].

Lemma tyat_T7 : TyAt DD Θo (MkPos R3 []) T7.
Proof. exists T7. split; [reflexivity|constructor]. Qed.

Lemma tyat_Tree_o : TyAt DD Θo pR Tree.
Proof. exists Tree. split; [reflexivity|constructor]. Qed.

Lemma valid_tz bs : (∀ b, b ∈ bs → b.1 ≠ zu) → TValid DD [] (tz (MkTyCtx (bind_vars Γo bs) (bind_locs Σo bs) ∅)).
Proof.
  intros Hbs. apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [constructor|]. intros K' τs' H. exfalso. ctors_inv H.
  - done.
  - eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl. split_and!; [| | |reflexivity].
    + rewrite lookup_bind_vars_notin; [reflexivity|]. intros (b & Hb1 & Hb)%elem_of_list_fmap. exact (Hbs b Hb (eq_sym Hb1)).
    + apply bind_locs_elem. left. unfold Σo. set_solver.
    + apply tyat_T7.
  - intros i p k Hp. done.
Qed.

Lemma fresh_o a : a = L7 ∨ a = MkAtom 8 ∨ a = MkAtom 9 → FreshCtx (NAtom a) Go Ωe.
Proof.
  intros Ha. unfold FreshCtx, Go, Ωe. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [| |unfold Fresh; by_decide|apply AFresh_empty|unfold Fresh; by_decide|unfold Fresh; by_decide].
  - unfold Fresh. rewrite elem_of_tenv_names. intros (x & t & Hx & Hn). unfold Γo in Hx.
    apply lookup_insert_Some in Hx as [(<- & <-)|(_ & Hx)].
    + destruct Ha as [->|[->| ->]]; simpl in Hn; set_solver.
    + apply lookup_singleton_Some in Hx as [<- <-]. destruct Ha as [->|[->| ->]]; simpl in Hn; set_solver.
  - unfold Fresh, Σo. rewrite elem_of_locset_names. intros (l & Hl & Hn). set_unfold in Hl.
    destruct Hl as [->| ->]; destruct Ha as [->|[->| ->]]; simpl in Hn; set_solver.
Qed.

Lemma valid_tobs : TValid DD [] tobs.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl.
    split_and!; [reflexivity|unfold Σo; set_solver|apply tyat_Tree_o|reflexivity].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!; try done.
        -- apply InCtors_Tree_Leaf.
        -- constructor.
        -- constructor.
      * eexists. split_and!; [done|apply valid_tz; set_solver|eprem].
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
        -- apply InCtors_Tree_Node.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; apply fresh_o; auto.
        -- by_decide.
        -- by_decide.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; discriminate.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; done.
      * eexists. split_and!; [done|apply valid_tz|eprem]. unfold bsO. set_solver.
Qed.

(** Typed derivation, not clause-complete. The clause bodies are
    zero-clause cases, which conclude at any result and outputs, here a
    result on the Node clause's annotation atom [L₇]. *)
Example ex_zero_clause_obstruction :
  TValid DD [] tobs ∧ ¬ ClauseComplete tobs ∧ ¬ CaseAtomsFixed patsO tstar Ωe.
Proof.
  split_and!; [apply valid_tobs| |].
  - intros Hcc. unfold tobs, tclO, tz in Hcc.
    specialize (Hcc [1; 0] _ 0 eq_refl eq_refl). lia.
  - intros H. destruct (H 1 Node bsO ezero eq_refl L7 ltac:(unfold binder_atoms, bsO; simpl; set_solver)) as [Hn _].
    apply Hn. unfold tstar, lty_names, loc_names. simpl. by left.
Qed.
