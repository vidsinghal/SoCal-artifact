(** * lem:body-local-regions: examples, and two derivations, [ta] and [tun]

    Labels. "complete application": a theorem of [Results.BodyLocalRegions]
    applied at an actual valid derivation, every hypothesis discharged, its
    conclusion read off at concrete addresses; "counterexample": an actual
    valid derivation at which a source hypothesis fails and the conclusion
    fails with it.

    Two derivations are built here (and reused by [Examples.BodyAfter] and
    [Examples.ReadWantsNursery]):
    - [ta] (valid, clause-complete), at [Examples.Typing]'s [Θ_b = {R_b ↦
      Tree}], from exactly the inputs a T-FunctionDef body for a result
      [Tree@L_b^{R_b}] with no parameters starts at ([A = {R_b ↦ F_{L_b}}],
      [N] the family of [L_b], [U = ∅]):
      [let y : Tree@L_b^{R_b} = Leaf L_b^{R_b} in
       let w : Tree@L_b^{R_b} =
         (letloc L_q^{R_b} = after(Tree@L_b^{R_b}) in
          let z : Tree@L_q^{R_b} = Leaf L_q^{R_b} in y) in w].
      Its output allocation environment is [{R_b ↦ F_{L_q}}], so it is not
      a T-FunctionDef body ([ta_not_body]).
    - [tun] (valid, not clause-complete), at [Θ_u = {R_u ↦ T_u, R_z ↦ P}]
      ([T_u] has no constructors), with input [A = ∅], [N = U = ∅]:
      [let y : P@L_z^{R_z} = case u of {} in
       letloc L_v^{R_z} = after(P@L_z^{R_z}) in
       let q : P@L_v^{R_z} = MkP L_v^{R_z} in y].
      The clause-less case concludes at an output of our choosing,
      [{R_z ↦ F_{L_z}}, N = ∅, U = {L_z^{R_z}}].

    The examples of lem:body-local-regions:
    - [exbl_fun_local] (complete application of [lem_body_local_regions]
      at [Examples.PendingOut]'s T-FunctionDef derivation of
      [g () = letregion R₅ : P in letloc L₅^{R₅} = start R₅ in …]): the
      body's root is read at keys [{R_h}]; the [start] node under the
      [letregion] at keys [{R_h, R₅}], [R₅] being outside [Θ_g];
      [R_o ∈ dom Θ_g] is keyed at neither node.
    - [exbl_fun_enclosing] (complete application of
      [lem_body_local_regions_enclosing] and [letregion_exit], same
      derivation): [R₅] is keyed at the [start] node through the
      [letregion] at body address [[]], [R_o] through no binder; on exit the
      body's output keys [R₅] and the T-LetRegion node's own output does
      not.
    - [exbl_nested] (complete application of [node_keys] and
      [enclosing_letregions], at [Examples.WorldWeaken]'s
      [letregion R₁₄₁ : P in letregion R₁₄₂ : Tree in w]): three nodes,
      three [Θ]s; the node at [[0]] keys [R₁₄₁] only, the node at [[0;0]]
      keys [R₁₄₁] and [R₁₄₂], bound at [[]] and [[0]].
    - [exbl_let_mid] (complete application of [node_keys] at [ta]): the
      continuation of the inner T-Let ([[1;1]]) reads the first premise's
      output [{R_b ↦ F_{L_q}}], an allocation update of the input
      [{R_b ↦ F_{L_b}}]: the same keys, different environments.
    - [exbl_clause] (complete application of [node_keys] at
      [Examples.ClaimDescends]' two-clause T-Case [tcB]): the clause node
      at [[2]] and its body at [[2;0]] are read at the root's keys.
    - [exbl_unclosed] (counterexample, clause-completeness): at [tun] the
      After node at [[1]] reads an environment keying [R_z ∈ dom Θ_u],
      which the root's [A = ∅] does not key.

    Unexercised: a function body containing a clause (the clause example is
    the general form at a non-function derivation); [node_keys_out] is not
    applied here ([letregion_exit] is). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Decide
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Results.AllocDomain Results.OutputAtoms Flow Results.Flow Traces Results.Traces Results.ClaimFlow Results.TraceDom
  Results.Nursery Coherent Results.Coherent Results.BodyLocalRegions
  Examples.Foundations Examples.TypingLib Examples.Typing.
From SoCal Require Examples.PendingOut Examples.WorldWeaken Examples.ResultRoot Examples.ClaimDescends.

(** ** [ta]: an After on the bootstrap atom *)

Notation Lq := (MkAtom 160).
Notation vy1 := (MkVar 160).
Notation vw1 := (MkVar 161).
Notation vz1 := (MkVar 162).

Definition tq : LTy := MkLTy Tree (lr Lq).
Definition ΓA1 : TEnv := <[vy1 := tT]> ∅.
Definition ΣA1 : LocSet := ∅ ∪ {[lr Lb]}.
Definition CA : CEnv := <[lr Lq := LAfter tT]> ∅.
Definition ΓA3 : TEnv := <[vz1 := tq]> ΓA1.
Definition ΣA3 : LocSet := ΣA1 ∪ {[lr Lq]}.
Definition ΓA2 : TEnv := <[vw1 := tT]> ΓA1.
Definition ΣA2 : LocSet := ΣA1 ∪ {[lr Lb]}.
Definition NA2 : LocSet := {[lr Lq; MkLoc Lq pRN]}.
Definition ΩA0 : AlCtx := MkAlCtx (Ac Lb) N0 ∅.
Definition ΩA1 : AlCtx := MkAlCtx (Ac Lb) ∅ {[lr Lb]}.
Definition ΩA2 : AlCtx := MkAlCtx (Ac Lq) NA2 {[lr Lb]}.
Definition ΩA3 : AlCtx := MkAlCtx (Ac Lq) ∅ {[lr Lb; lr Lq]}.

Definition eA4 : Expr := ELet vz1 tq (EData Leaf (lr Lq) []) (EVal (VVar vy1)).
Definition eA3 : Expr := ELetLoc (lr Lq) (LAfter tT) eA4.
Definition eA2 : Expr := ELet vw1 tT eA3 (EVal (VVar vw1)).
Definition eA1 : Expr := ELet vy1 tT (EData Leaf (lr Lb) []) eA2.

Definition ta_leafz : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θb (MkTyCtx ΓA1 ΣA1 CA) ΩA2 (EData Leaf (lr Lq) []) tq ΩA3).
Definition ta_y : rtree TLabel := leaf RVar (MkEJ Θb (MkTyCtx ΓA3 ΣA3 CA) ΩA3 (EVal (VVar vy1)) tT ΩA3).
Definition ta_let3 : rtree TLabel :=
  RNode (MkTLabel (RLet ΩA3) (JExp (MkEJ Θb (MkTyCtx ΓA1 ΣA1 CA) ΩA2 eA4 tT ΩA3))) [ta_leafz; ta_y].
Definition ta_after : rtree TLabel :=
  RNode (MkTLabel RAfter (JExp (MkEJ Θb (MkTyCtx ΓA1 ΣA1 ∅) ΩA1 eA3 tT ΩA3))) [ta_let3].
Definition ta_w : rtree TLabel := leaf RVar (MkEJ Θb (MkTyCtx ΓA2 ΣA2 ∅) ΩA3 (EVal (VVar vw1)) tT ΩA3).
Definition ta_let2 : rtree TLabel :=
  RNode (MkTLabel (RLet ΩA3) (JExp (MkEJ Θb (MkTyCtx ΓA1 ΣA1 ∅) ΩA1 eA2 tT ΩA3))) [ta_after; ta_w].
Definition ta_leafb : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θb (MkTyCtx ∅ ∅ ∅) ΩA0 (EData Leaf (lr Lb) []) tT ΩA1).
Definition ta : rtree TLabel :=
  RNode (MkTLabel (RLet ΩA1) (JExp (MkEJ Θb (MkTyCtx ∅ ∅ ∅) ΩA0 eA1 tT ΩA3))) [ta_leafb; ta_let2].

Lemma DescAt_root_Tree_b q : DescAt DD Θb pR q ↔ q = [] ∨ q = [κN1].
Proof.
  unfold DescAt. simpl. split.
  - intros (τR & [= <-] & Hd). by apply paths_Tree, Desc_root.
  - intros Hq. exists Tree. split; [done|]. by apply Desc_root, paths_Tree.
Qed.

Lemma valid_ta_var Γ Σ C Ω x t : Γ !! x = Some t → lty_loc t ∈ Σ → TyAt DD Θb (loc_pos (lty_loc t)) (lty_ty t) →
  TValid DD [] (leaf RVar (MkEJ Θb (MkTyCtx Γ Σ C) Ω (EVal (VVar x)) t Ω)).
Proof. intros. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity. Qed.

Lemma valid_ta_leafb : TValid DD [] ta_leafb.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold N0. set_solver.
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold N0 in Hin. set_unfold in Hin. destruct Hin as [[=]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lb. split_and!; [done|obs|unfold N0; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold N0. split; [set_solver|].
    intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [->| ->]; [done|].
    exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. split; [intros ->%elem_of_singleton; by right|]. intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_ta_leafz : TValid DD [] ta_leafz.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold NA2. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold NA2 in Hin. set_unfold in Hin. destruct Hin as [[=]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lq. split_and!; [done|obs|unfold NA2; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold NA2. split; [set_solver|].
    intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [->| ->]; [done|].
    exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left|by right]; split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_ta_let3 : TValid DD [] ta_let3.
Proof.
  apply adequacy_Let. exists ta_leafz, ta_y. split_and!; [done|apply valid_ta_leafz| |eprem|eprem].
  apply valid_ta_var; [reflexivity|unfold ΣA3, ΣA1; set_solver|tyat].
Qed.

Lemma fresh_ta : FreshCtx (NAtom Lq) (MkTyCtx ΓA1 ΣA1 ∅) ΩA1.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U ΩA1].
  split_and!; [|unfold Fresh, ΣA1; by_decide|unfold Fresh; by_decide|by apply AFresh_atom_const
    |unfold Fresh; by_decide|unfold Fresh; by_decide].
  apply Fresh_tenv_iff. intros x t Hx. unfold ΓA1 in Hx. map_cases Hx. split; [intros [=]|by_decide].
Qed.

Lemma valid_ta_after : TValid DD [] ta_after.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold ΣA1. set_solver.
    + tyat.
    + set_solver.
    + set_solver.
    + done.
    + intros πc Lx' _ _. set_solver.
    + apply fresh_ta.
    + set_solver.
    + done.
  - exists ta_let3. split_and!; [done|apply valid_ta_let3|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. unfold NA2. split.
      * intros Hx. set_unfold in Hx. right. destruct Hx as [->| ->];
          [exists []; split; [apply DescAt_root_Tree_b; by left|done]
          |exists [κN1]; split; [apply DescAt_root_Tree_b; by right|done]].
      * intros [Hx|(q & Hq%DescAt_root_Tree_b & ->)]; [set_solver|destruct Hq as [->| ->]; set_solver].
Qed.

Lemma valid_ta_let2 : TValid DD [] ta_let2.
Proof.
  apply adequacy_Let. exists ta_after, ta_w. split_and!; [done|apply valid_ta_after| |eprem|eprem].
  apply valid_ta_var; [reflexivity|unfold ΣA2, ΣA1; set_solver|tyat].
Qed.

Lemma valid_ta : TValid DD [] ta.
Proof. apply adequacy_Let. exists ta_leafb, ta_let2. split_and!; [done|apply valid_ta_leafb|apply valid_ta_let2|eprem|eprem]. Qed.

Lemma cc_ta : ClauseComplete ta.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) ta)
    by (unfold ta, ta_leafb, ta_let2, ta_after, ta_let3, ta_leafz, ta_y, ta_w, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

(** [ta]'s root inputs are T-FunctionDef's bootstrap for a result
    [Tree@L_b^{R_b}], and its output is not that rule's: it is not a
    function body. *)
Lemma ta_not_body :
  StartedOnly DD Θb Rb Lb (Ac Lb) ∧ (∀ x, x ∈ N0 ↔ ∃ π, PathsReg DD Θb Rb π ∧ x = MkLoc Lb (MkPos Rb π)) ∧
  ¬ StartedOnly DD Θb Rb Lb (ac_A ΩA3).
Proof.
  split_and!.
  - exists Tree. split; [reflexivity|]. reflexivity.
  - intros x. unfold N0. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]];
        (split; [exists Tree; split; [reflexivity|]; apply paths_Tree; tauto|done]).
    + intros (π & (τR & [= <-] & Hp) & ->). apply paths_Tree in Hp as [->| ->]; set_solver.
  - intros (τR & [= <-] & HA). specialize (HA Rb). simpl in HA. rewrite !lookup_singleton in HA. simpl in HA.
    specialize (HA []). unfold fam_const in HA. rewrite decide_True in HA by constructor. by injection HA.
Qed.

(** ** [tun]: a clause-less case before an After *)

Notation Ru := (MkRegion 161).
Notation Tu := (MkTy 7).
Notation Rz := (MkRegion 162).
Notation Lz := (MkAtom 162).
Notation Lv := (MkAtom 163).
Notation vu := (MkVar 163).
Notation vyu := (MkVar 164).
Notation vqu := (MkVar 165).
Notation lu := (MkLoc (MkAtom 161) (MkPos Ru [])).
Notation lz := (MkLoc Lz (MkPos Rz [])).
Notation lv := (MkLoc Lv (MkPos Rz [])).

Definition Θu : Theta := {[Ru := Tu; Rz := P]}.
Definition Γu0 : TEnv := {[vu := MkLTy Tu lu]}.
Definition Σu0 : LocSet := {[lu]}.
Definition Γu1 : TEnv := <[vyu := MkLTy P lz]> Γu0.
Definition Σu1 : LocSet := Σu0 ∪ {[lz]}.
Definition Cu : CEnv := <[lv := LAfter (MkLTy P lz)]> ∅.
Definition Γu2 : TEnv := <[vqu := MkLTy P lv]> Γu1.
Definition Σu2 : LocSet := Σu1 ∪ {[lv]}.
Definition Az : AEnv := {[Rz := Started (fam_const DD P Lz)]}.
Definition Av : AEnv := {[Rz := Started (fam_const DD P Lv)]}.
Definition Ωu0 : AlCtx := MkAlCtx ∅ ∅ ∅.
Definition Ωum : AlCtx := MkAlCtx Az ∅ {[lz]}.
Definition Ωuv : AlCtx := MkAlCtx Av {[lv]} {[lz]}.
Definition Ωuf : AlCtx := MkAlCtx Av ∅ {[lz; lv]}.

Definition eU3 : Expr := ELet vqu (MkLTy P lv) (EData MkP lv []) (EVal (VVar vyu)).
Definition eU2 : Expr := ELetLoc lv (LAfter (MkLTy P lz)) eU3.
Definition eU1 : Expr := ELet vyu (MkLTy P lz) (ECase (VVar vu) []) eU2.

Definition tun_mkp : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θu (MkTyCtx Γu1 Σu1 Cu) Ωuv (EData MkP lv []) (MkLTy P lv) Ωuf).
Definition tun_y : rtree TLabel := leaf RVar (MkEJ Θu (MkTyCtx Γu2 Σu2 Cu) Ωuf (EVal (VVar vyu)) (MkLTy P lz) Ωuf).
Definition tun_let2 : rtree TLabel :=
  RNode (MkTLabel (RLet Ωuf) (JExp (MkEJ Θu (MkTyCtx Γu1 Σu1 Cu) Ωuv eU3 (MkLTy P lz) Ωuf))) [tun_mkp; tun_y].
Definition tun_after : rtree TLabel :=
  RNode (MkTLabel RAfter (JExp (MkEJ Θu (MkTyCtx Γu1 Σu1 ∅) Ωum eU2 (MkLTy P lz) Ωuf))) [tun_let2].
Definition tun_case : rtree TLabel :=
  RNode (MkTLabel (RCase (MkLTy Tu lu)) (JExp (MkEJ Θu (MkTyCtx Γu0 Σu0 ∅) Ωu0 (ECase (VVar vu) []) (MkLTy P lz) Ωum)))
    [leaf RVar (MkEJ Θu (MkTyCtx Γu0 Σu0 ∅) Ωu0 (EVal (VVar vu)) (MkLTy Tu lu) Ωu0)].
Definition tun : rtree TLabel :=
  RNode (MkTLabel (RLet Ωum) (JExp (MkEJ Θu (MkTyCtx Γu0 Σu0 ∅) Ωu0 eU1 (MkLTy P lz) Ωuf))) [tun_case; tun_after].

Lemma paths_P' π : PathOf DD P π → π = [].
Proof. apply paths_P. Qed.

Lemma valid_tun_mkp : TValid DD [] tun_mkp.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp%paths_P' Hne. done.
  - intros H. lia.
  - intros _. exists Lv. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [left|by right]; split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_tun_let2 : TValid DD [] tun_let2.
Proof.
  apply adequacy_Let. exists tun_mkp, tun_y. split_and!; [done|apply valid_tun_mkp| |eprem|eprem].
  apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σu2, Σu1; set_solver|tyat|reflexivity].
Qed.

Lemma fresh_tun : FreshCtx (NAtom Lv) (MkTyCtx Γu1 Σu1 ∅) Ωum.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U Ωum].
  split.
  { apply Fresh_tenv_iff. intros x t Hx. unfold Γu1, Γu0 in Hx. map_cases Hx; (split; [intros [=]|by_decide]). }
  split.
  { apply Fresh_locset_iff. intros x Hx. unfold Σu1, Σu0 in Hx. set_unfold in Hx.
    destruct Hx as [->| ->]; by_decide. }
  split.
  { unfold Fresh. by_decide. }
  split.
  { unfold Az. by apply AFresh_atom_const. }
  split.
  { apply Fresh_locset_iff. intros x Hx. set_solver. }
  { apply Fresh_locset_iff. intros x Hx. apply elem_of_singleton in Hx as ->. by_decide. }
Qed.

Lemma valid_tun_after : TValid DD [] tun_after.
Proof.
  apply adequacy_After. split.
  - unfold Rule_After. simpl. split_and!.
    + done.
    + obs.
    + unfold Σu1. set_solver.
    + tyat.
    + set_solver.
    + set_solver.
    + done.
    + intros πc Lx' _ _. set_solver.
    + apply fresh_tun.
    + set_solver.
    + done.
  - exists tun_let2. split_and!; [done|apply valid_tun_let2|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. split.
      * intros Hx. apply elem_of_singleton in Hx as ->. right. exists []. split; [|done].
        exists P. split; [reflexivity|]. exists P, []. split_and!; [constructor|constructor|done].
      * intros [Hx|(q & (τR & [= <-] & Hd) & ->)]; [set_solver|].
        destruct Hd as (τ & πc & Ht & Hp & ->). apply TypeAt_nil_inv in Ht as ->. apply paths_P' in Hp as ->.
        set_solver.
Qed.

Lemma valid_tun_case : TValid DD [] tun_case.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [constructor|]. intros K' τs' H. exfalso. ctors_inv H.
  - done.
  - eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl.
    split_and!; [reflexivity|unfold Σu0; set_solver|tyat|reflexivity].
  - intros i p k Hp. done.
Qed.

Lemma valid_tun : TValid DD [] tun.
Proof. apply adequacy_Let. exists tun_case, tun_after. split_and!; [done|apply valid_tun_case|apply valid_tun_after|eprem|eprem]. Qed.

Lemma tun_not_cc : ¬ ClauseComplete tun.
Proof. intros Hc. specialize (Hc [0] _ 0 eq_refl eq_refl). lia. Qed.

(** ** Examples *)

Notation Rh := (MkRegion 81).
Notation R5 := (MkRegion 82).
Notation Ro := (MkRegion 84).

Lemma PendingOut_body_cc : ∀ k, subtree_at PendingOut.tfun_g [0] = Some k → ClauseComplete k.
Proof. intros k Hk. exact (ClauseComplete_subtree _ _ _ PendingOut.cc_tfun_g Hk). Qed.

Example exbl_fun_local :
  (∃ A, jin (tconcl (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83))) = Some A ∧
     ∀ R1, is_Some (A !! R1) ↔ R1 = Rh) ∧
  (∃ A, jin (tconcl (PendingOut.t_start R5 (MkAtom 82) (MkVar 82) (MkVar 83))) = Some A ∧
     ∀ R1, is_Some (A !! R1) ↔ R1 = Rh ∨ R1 = R5) ∧
  PendingOut.Θg !! R5 = None ∧ is_Some (PendingOut.Θg !! Ro) ∧
  label_at PendingOut.tfun_g [0] = Some (rlabel (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83))) ∧
  letregion_of (rlabel (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83))) = Some R5.
Proof.
  pose proof (lem_body_local_regions PendingOut.tfun_g PendingOut.Θg PendingOut.fd_g PendingOut.valid_tfun_g eq_refl
    PendingOut_body_cc) as H.
  split_and!; [| |reflexivity|by eexists|reflexivity|reflexivity].
  - destruct (H [] (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83)) eq_refl) as (A & HA & Hk).
    exists A. split; [exact HA|]. intros R1. rewrite Hk.
    change (judg_theta (tconcl (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83)))) with PendingOut.Θg.
    split; [|by left]. intros [->|[H1 H2]]; [done|]. by rewrite H1 in H2; destruct H2.
  - destruct (H [0] (PendingOut.t_start R5 (MkAtom 82) (MkVar 82) (MkVar 83)) eq_refl) as (A & HA & Hk).
    exists A. split; [exact HA|]. intros R1. rewrite Hk.
    change (judg_theta (tconcl (PendingOut.t_start R5 (MkAtom 82) (MkVar 82) (MkVar 83)))) with (<[R5 := P]> PendingOut.Θg).
    split.
    + intros [->|[H1 H2]]; [by left|right]. destruct (decide (R1 = R5)) as [->|Hne]; [done|].
      rewrite lookup_insert_ne in H2 by done. rewrite H1 in H2. by destruct H2.
    + intros [->| ->]; [by left|right]. split; [reflexivity|]. rewrite lookup_insert. by eexists.
Qed.

(** The same through the enclosing [letregion], and its exit. *)
Example exbl_fun_enclosing :
  (∃ A, jin (tconcl (PendingOut.t_start R5 (MkAtom 82) (MkVar 82) (MkVar 83))) = Some A ∧ is_Some (A !! R5) ∧
     A !! Ro = None) ∧
  (∃ A' k Ok, jout (tconcl (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83))) = Some A' ∧ A' !! R5 = None ∧
     rkids (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83)) = [k] ∧ jout (tconcl k) = Some (ac_A Ok) ∧
     is_Some (ac_A Ok !! R5)).
Proof.
  split.
  - destruct (lem_body_local_regions_enclosing PendingOut.tfun_g PendingOut.Θg PendingOut.fd_g PendingOut.valid_tfun_g
      eq_refl PendingOut_body_cc [0] _ eq_refl) as (A & HA & Hk).
    exists A. split_and!; [exact HA| |].
    + apply Hk. right. exists [], 0, [], (rlabel (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83))).
      split_and!; reflexivity.
    + destruct (A !! Ro) eqn:E; [|done]. exfalso.
      assert (Hs : is_Some (A !! Ro)) by (by eexists). apply Hk in Hs as [Heq|(q & i & r & lab & Hp & Hl & Hlr)];
        [done|]. destruct q as [|? q]; [|destruct q; simpl in Hp; discriminate].
      simpl in Hp. injection Hp as <- <-. unfold label_at in Hl. simpl in Hl. injection Hl as <-. simpl in Hlr.
      by injection Hlr.
  - pose proof (TValid_subtree _ [0] (PendingOut.t_body R5 (MkAtom 82) (MkVar 82) (MkVar 83))
      PendingOut.valid_tfun_g eq_refl) as Hv.
    unfold PendingOut.t_body in Hv |- *.
    destruct (letregion_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv) as (HA' & k & Ok & Hks & Hout & _ & Hkey).
    eexists _, k, Ok. split_and!; [reflexivity|exact HA'|exact Hks|exact Hout|].
    apply Hkey. pose proof (PendingOut_body_cc _ eq_refl) as Hc. unfold PendingOut.t_body in Hc.
    injection Hks as <-. exact (ClauseComplete_child _ _ 0 _ Hc eq_refl).
Qed.

Notation Rw1 := (MkRegion 141).
Notation Rw2 := (MkRegion 142).

Example exbl_nested :
  (∃ A, jin (tconcl WorldWeaken.wn_mid) = Some A ∧ ∀ R1, is_Some (A !! R1) ↔ R1 = Rw1) ∧
  (∃ A, jin (tconcl WorldWeaken.wn_leaf) = Some A ∧ ∀ R1, is_Some (A !! R1) ↔ R1 = Rw1 ∨ R1 = Rw2) ∧
  judg_theta (tconcl WorldWeaken.wn_t) ≠ judg_theta (tconcl WorldWeaken.wn_mid) ∧
  judg_theta (tconcl WorldWeaken.wn_mid) ≠ judg_theta (tconcl WorldWeaken.wn_leaf) ∧
  (∀ R1, (judg_theta (tconcl WorldWeaken.wn_t) !! R1 = None ∧ is_Some (judg_theta (tconcl WorldWeaken.wn_leaf) !! R1)) ↔
     ∃ q i r lab, [0; 0] = q ++ i :: r ∧ label_at WorldWeaken.wn_t q = Some lab ∧ letregion_of lab = Some R1).
Proof.
  pose proof WorldWeaken.valid_wn_t as Hv. pose proof WorldWeaken.cc_wn_t as Hc.
  assert (Hroot : ∀ R1, is_Some ((∅ : AEnv) !! R1) → False) by (intros R1 [? H]; by rewrite lookup_empty in H).
  split_and!.
  - destruct (node_keys [0] _ _ ∅ Hv Hc eq_refl eq_refl) as (A & HA & Hk). exists A. split; [exact HA|].
    intros R1. rewrite Hk. simpl. split.
    + intros [H|[H1 H2]]; [by apply Hroot in H|]. destruct (decide (R1 = Rw1)) as [->|Hne]; [done|].
      unfold WorldWeaken.wnΘ1 in H2. rewrite lookup_insert_ne in H2 by done. rewrite H1 in H2. by destruct H2.
    + intros ->. right. split; [reflexivity|]. unfold WorldWeaken.wnΘ1. rewrite lookup_insert. by eexists.
  - destruct (node_keys [0; 0] _ _ ∅ Hv Hc eq_refl eq_refl) as (A & HA & Hk). exists A. split; [exact HA|].
    intros R1. rewrite Hk. simpl. split.
    + intros [H|[H1 H2]]; [by apply Hroot in H|]. unfold WorldWeaken.wnΘ12, WorldWeaken.wnΘ1 in H2.
      destruct (decide (R1 = Rw2)) as [->|Hne2]; [by right|]. destruct (decide (R1 = Rw1)) as [->|Hne1]; [by left|].
      rewrite !lookup_insert_ne in H2 by done. rewrite H1 in H2. by destruct H2.
    + intros [->| ->]; right; (split; [reflexivity|]); unfold WorldWeaken.wnΘ12, WorldWeaken.wnΘ1;
        [rewrite lookup_insert_ne by done; rewrite lookup_insert|rewrite lookup_insert]; by eexists.
  - simpl. unfold WorldWeaken.wnΘ1. intros Heq. apply (f_equal (λ Θ : Theta, Θ !! Rw1)) in Heq.
    rewrite lookup_insert in Heq. discriminate.
  - simpl. unfold WorldWeaken.wnΘ12, WorldWeaken.wnΘ1. intros Heq. apply (f_equal (λ Θ : Theta, Θ !! Rw2)) in Heq.
    rewrite lookup_insert, lookup_insert_ne in Heq by done. discriminate.
  - intros R1. exact (enclosing_letregions [0; 0] _ _ R1 Hv I eq_refl).
Qed.

Example exbl_let_mid :
  label_at ta [1; 1] = Some (rlabel ta_w) ∧
  (∃ A, jin (tconcl ta_w) = Some A ∧ (∀ R1, is_Some (A !! R1) ↔ R1 = Rb) ∧ ¬ AEnvEq A (Ac Lb)) ∧
  jin (tconcl ta) = Some (Ac Lb).
Proof.
  split_and!; [reflexivity| |reflexivity].
  destruct (node_keys [1; 1] ta _ (Ac Lb) valid_ta cc_ta eq_refl eq_refl) as (A & HA & Hk).
  exists A. split_and!; [exact HA| |].
  - intros R1. rewrite Hk. split.
    + intros [H|[H1 H2]].
      * destruct (decide (R1 = Rb)) as [->|Hne]; [done|]. destruct H as [x Hx]. change (Ac Lb !! R1 = Some x) in Hx. apply lookup_singleton_Some in Hx as [-> _]. done.
      * destruct H2 as [τ H2]. assert (H3 : Θb !! R1 = Some τ) by exact H2. assert (H4 : Θb !! R1 = None) by exact H1. congruence.
    + intros ->. left. change (is_Some (Ac Lb !! Rb)). rewrite lookup_singleton. by eexists.
  - simpl in HA. injection HA as <-. intros HE. specialize (HE Rb). rewrite !lookup_singleton in HE. simpl in HE.
    specialize (HE []). unfold fam_const in HE. rewrite !decide_True in HE by constructor. by injection HE.
Qed.

Example exbl_clause :
  (∃ lab, label_at ClaimDescends.tcB [2] = Some lab ∧ ∃ j, lconcl lab = JPat j) ∧
  (∃ A, jin (tconcl ClaimDescends.tcB) = Some A ∧
     (∃ s A2, subtree_at ClaimDescends.tcB [2] = Some s ∧ jin (tconcl s) = Some A2 ∧
        ∀ R1, is_Some (A2 !! R1) ↔ is_Some (A !! R1)) ∧
     (∃ s A3, subtree_at ClaimDescends.tcB [2; 0] = Some s ∧ jin (tconcl s) = Some A3 ∧
        ∀ R1, is_Some (A3 !! R1) ↔ is_Some (A !! R1))).
Proof.
  pose proof ClaimDescends.valid_tcB as Hv. pose proof ClaimDescends.cc_tcB as Hc.
  split; [eexists; split; [reflexivity|by eexists]|].
  eexists. split; [reflexivity|]. split.
  - eexists. destruct (node_keys [2] _ _ _ Hv Hc eq_refl eq_refl) as (A2 & HA & Hk). exists A2.
    split_and!; [reflexivity|exact HA|].
    intros R1. rewrite Hk. split; [|by left]. intros [H|[H1 H2]]; [done|]. destruct H2 as [τ H2]. assert (H3 : ResultRoot.Θh !! R1 = Some τ) by exact H2.
    assert (H4 : ResultRoot.Θh !! R1 = None) by exact H1. congruence.
  - eexists. destruct (node_keys [2; 0] _ _ _ Hv Hc eq_refl eq_refl) as (A3 & HA & Hk). exists A3.
    split_and!; [reflexivity|exact HA|]. intros R1. rewrite Hk. split; [|by left].
    intros [H|[H1 H2]]; [done|]. destruct H2 as [τ H2]. assert (H3 : ResultRoot.Θh !! R1 = Some τ) by exact H2.
    assert (H4 : ResultRoot.Θh !! R1 = None) by exact H1. congruence.
Qed.

Example exbl_unclosed :
  TValid DD [] tun ∧ ¬ ClauseComplete tun ∧ jin (tconcl tun) = Some ∅ ∧
  label_at tun [1] = Some (rlabel tun_after) ∧ judg_theta (lconcl (rlabel tun_after)) = Θu ∧
  jin (tconcl tun_after) = Some Az ∧ is_Some (Az !! Rz) ∧ is_Some (Θu !! Rz) ∧
  ¬ (is_Some ((∅ : AEnv) !! Rz) ∨ (Θu !! Rz = None ∧ is_Some (judg_theta (tconcl tun_after) !! Rz))).
Proof.
  split_and!; [apply valid_tun|apply tun_not_cc|reflexivity|reflexivity|reflexivity|reflexivity| | |].
  - unfold Az. rewrite lookup_singleton. by eexists.
  - by eexists.
  - intros [[? H]|[H _]]; [by rewrite lookup_empty in H|discriminate].
Qed.
