(** * Output pending sets of declaration bodies, and the typed freshened body at a call: examples

    [g : ∀_{L_h^{R_h}}. → Tree@L_h^{R_h}],
    [g () = letregion R₅ : P in letloc L₅^{R₅} = start R₅ in
            let y : Tree@L_h^{R_h} = Leaf L_h^{R_h} in
            let q : P@L₅^{R₅} = MkP L₅^{R₅} in y].
    - [ex_body_pending_empty]: the body's input pending set is the result
      family [{L_h^{R_h}, L_h^{R_h.(Node,1)}}], nonempty; every
      T-FunctionDef derivation of [g] has an empty output pending set
      ([fun_body_pending_empty]), and one exists ([valid_tfun_g]).
    - [ex_let_mid]: the outer T-Let's intermediate pending set is
      [{L₅^{R₅}}], a location on the atom the enclosing [letloc] binds and
      the T-Let's own subject does not: [bound_not_pending]'s T-Let case
      says nothing about it there; it is the [letloc] case, through the
      census at the continuation, that excludes it, and the continuation's
      output is empty.
    - [ex_call_fresh]: the call [g [L_o^{R_o}] ()] with the supply
      [R₅', L₅', y', q'] (nonempty): [call_fresh_body] returns the typed
      freshened body, every lem:subst-fresh hypothesis derived.
    - [ex_unclosed_pending] (a necessary hypothesis): without
      clause-completeness, [letloc L^{R_t} = start in case u of {}] is
      valid with a location on its bound atom in its output pending set
      ([bound_not_pending]'s conclusion fails). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms
  Rename Results.Rename Prepare Results.Prepare Admission Results.Admission Results.SubstFresh
  Results.PendingOut Results.FunBodyFresh
  Examples.Foundations Examples.TypingLib Examples.Typing.

Notation Rh := (MkRegion 81).
Notation Lh := (MkAtom 81).
Notation R5 := (MkRegion 82).
Notation L5 := (MkAtom 82).
Notation Ro := (MkRegion 84).
Notation Lo := (MkAtom 84).
Notation R5' := (MkRegion 85).
Notation L5' := (MkAtom 85).
Notation vg := (MkVar 81).
Notation vy := (MkVar 82).
Notation vq := (MkVar 83).
Notation vy' := (MkVar 84).
Notation vq' := (MkVar 85).
Notation lh := (MkLoc Lh (MkPos Rh [])).
Notation lhN := (MkLoc Lh (MkPos Rh [κN1])).
Notation lout := (MkLoc Lo (MkPos Ro [])).

Definition ts_g : Scheme := MkScheme [(Lh, Rh)] [] (MkLTy Tree (loc_root Lh Rh)).
Definition body_g (R : Region) (L : Atom) (y q : Var) : Expr :=
  ELetRegion R P (ELetLoc (MkLoc L (MkPos R [])) (LStart R P)
    (ELet y (MkLTy Tree lh) (EData Leaf lh [])
      (ELet q (MkLTy P (MkLoc L (MkPos R []))) (EData MkP (MkLoc L (MkPos R [])) []) (EVal (VVar y))))).
Definition fd_g : FunDecl := MkFunDecl vg ts_g [] (body_g R5 L5 vy vq).
Definition FDg : list FunDecl := [fd_g].

Definition Θg : Theta := {[Rh := Tree; Ro := Tree]}.
Definition A0 : AEnv := {[Rh := Started (fam_const DD Tree Lh)]}.
Definition N0 : LocSet := {[lh; lhN]}.

(** ** The body's derivation, at a fresh region [R], atom [L], variables [y ≠ q] *)

Section body.
  Context (R : Region) (L : Atom) (y q : Var).
  Context (HR : Θg !! R = None) (HRh : R ≠ Rh) (HLh : L ≠ Lh) (Hyq : y ≠ q).
  Notation l := (MkLoc L (MkPos R [])).
  Notation ΘR := (<[R := P]> Θg).
  Notation AR := (<[R := Unstarted]> A0).
  Notation AS := (<[R := Started (fam_const DD P L)]> A0).
  Notation C1 := (<[l := LStart R P]> (∅ : CEnv)).
  Notation N1 := ({[lh; lhN; l]} : LocSet).
  Notation G1 := (MkTyCtx ∅ ∅ C1).
  Notation G2 := (MkTyCtx (<[y := MkLTy Tree lh]> ∅) (∅ ∪ {[lh]}) C1).
  Notation G3 := (MkTyCtx (<[q := MkLTy P l]> (<[y := MkLTy Tree lh]> ∅)) ((∅ ∪ {[lh]}) ∪ {[l]}) C1).

  Definition t_leaf : rtree TLabel :=
    leaf (RData [] [] []) (MkEJ ΘR G1 (MkAlCtx AS N1 ∅) (EData Leaf lh []) (MkLTy Tree lh) (MkAlCtx AS {[l]} {[lh]})).
  Definition t_mkp : rtree TLabel :=
    leaf (RData [] [] []) (MkEJ ΘR G2 (MkAlCtx AS {[l]} {[lh]}) (EData MkP l []) (MkLTy P l) (MkAlCtx AS ∅ {[lh; l]})).
  Definition t_y : rtree TLabel :=
    leaf RVar (MkEJ ΘR G3 (MkAlCtx AS ∅ {[lh; l]}) (EVal (VVar y)) (MkLTy Tree lh) (MkAlCtx AS ∅ {[lh; l]})).
  Definition t_let2 : rtree TLabel :=
    RNode (MkTLabel (RLet (MkAlCtx AS ∅ {[lh; l]})) (JExp (MkEJ ΘR G2 (MkAlCtx AS {[l]} {[lh]})
      (ELet q (MkLTy P l) (EData MkP l []) (EVal (VVar y))) (MkLTy Tree lh) (MkAlCtx AS ∅ {[lh; l]})))) [t_mkp; t_y].
  Definition t_let1 : rtree TLabel :=
    RNode (MkTLabel (RLet (MkAlCtx AS {[l]} {[lh]})) (JExp (MkEJ ΘR G1 (MkAlCtx AS N1 ∅)
      (ELet y (MkLTy Tree lh) (EData Leaf lh []) (ELet q (MkLTy P l) (EData MkP l []) (EVal (VVar y))))
      (MkLTy Tree lh) (MkAlCtx AS ∅ {[lh; l]})))) [t_leaf; t_let2].
  Definition t_start : rtree TLabel :=
    RNode (MkTLabel RStart (JExp (MkEJ ΘR (MkTyCtx ∅ ∅ ∅) (MkAlCtx AR N0 ∅)
      (ELetLoc l (LStart R P) (ELet y (MkLTy Tree lh) (EData Leaf lh []) (ELet q (MkLTy P l) (EData MkP l []) (EVal (VVar y)))))
      (MkLTy Tree lh) (MkAlCtx AS ∅ {[lh; l]})))) [t_let1].
  Definition t_body : rtree TLabel :=
    RNode (MkTLabel (RLetRegion AS {[lh; l]}) (JExp (MkEJ Θg (fun_ctx fd_g) (MkAlCtx A0 N0 ∅) (body_g R L y q)
      (MkLTy Tree lh) (MkAlCtx A0 ∅ {[lh]})))) [t_start].

  Lemma ΘR_Rh : ΘR !! Rh = Some Tree.
  Proof. rewrite lookup_insert_ne by done. reflexivity. Qed.

  Lemma AS_Rh : AS !! Rh = Some (Started (fam_const DD Tree Lh)).
  Proof. rewrite lookup_insert_ne by done. reflexivity. Qed.

  (** A descent at a root of a constant family keeps it, pointwise. *)
  Lemma desc_root_keep Rr τ La :
    ΘR !! Rr = Some τ → AS !! Rr = Some (Started (fam_const DD τ La)) →
    opt_rel AEnvEq (a_desc DD ΘR AS Rr [] La) (Some AS).
  Proof.
    intros HΘ HA.
    assert (a_desc DD ΘR AS Rr [] La = Some (<[Rr := Started (fam_desc DD τ [] La (fam_const DD τ La))]> AS))
      as -> by (apply a_desc_Some; eexists _, _; split_and!; [done|constructor|done|done]).
    simpl. intros r. destruct (decide (r = Rr)) as [->|Hne].
    - rewrite lookup_insert, HA. simpl. intros π. unfold fam_desc, fam_const.
      destruct (decide (Desc DD τ [] π)) as [Hd|Hd]; [by rewrite decide_True by (by apply Desc_root)|].
      by rewrite decide_False by (by rewrite <-Desc_root).
    - rewrite lookup_insert_ne by done. destruct (AS !! r) as [[]|]; simpl; done.
  Qed.

  Lemma valid_t_leaf : TValid DD FDg t_leaf.
  Proof.
    apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
    unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
    - done.
    - apply InCtors_Tree_Leaf.
    - eexists. split; [apply ΘR_Rh|constructor].
    - done.
    - done.
    - done.
    - intros jj H1 H2. lia.
    - intros H. lia.
    - intros k H1 H2. lia.
    - set_solver.
    - apply notin_fieldlinks_none. rewrite lookup_insert_ne; [done|]. intros [=]; done.
    - intros jj a H1 H2. lia.
    - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. set_unfold in Hin.
      assert (Lx = Lh) as -> by (destruct Hin as [[H|H]|H]; inversion H; done).
      split; [done|]. by exists Node, 1, [].
    - intros H. lia.
    - intros _. exists Lh. split_and!; [done| |set_solver].
      exists Tree. split_and!; [apply ΘR_Rh|constructor|]. right. exists (fam_const DD Tree Lh), Lh.
      split_and!; [apply AS_Rh|apply fam_const_Some; split; [done|constructor]|done].
    - intros jj H1 H2. lia.
    - intros tt a Ha. done.
    - apply (desc_root_keep Rh Tree Lh); [apply ΘR_Rh|apply AS_Rh].
    - intros x. split.
      + intros ->%elem_of_singleton. split; [set_solver|]. split; [intros [=]; done|]. split; [intros a Ha; set_solver|].
        intros (K' & j' & π' & _ & _ & He). injection He as HL _. by apply HLh.
      + intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [done| |set_solver].
        exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
    - intros x. split.
      + intros ->%elem_of_singleton. by right.
      + intros [(Hx & _ & _)| ->]; set_solver.
  Qed.

  Lemma valid_t_mkp : TValid DD FDg t_mkp.
  Proof.
    apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
    unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
    - done.
    - apply InCtors_P_MkP.
    - eexists. split; [by rewrite lookup_insert|constructor].
    - done.
    - done.
    - done.
    - intros jj H1 H2. lia.
    - intros H. lia.
    - intros k H1 H2. lia.
    - set_solver.
    - eapply notin_fieldlinks_other; [by rewrite lookup_insert|done].
    - intros jj a H1 H2. lia.
    - intros π' Lx Hp Hne. apply paths_P in Hp. done.
    - intros H. lia.
    - intros _. exists L. split_and!; [done| |set_solver].
      exists P. split_and!; [by rewrite lookup_insert|constructor|]. right. exists (fam_const DD P L), L.
      split_and!; [by rewrite lookup_insert|apply fam_const_Some; split; [done|constructor]|done].
    - intros jj H1 H2. lia.
    - intros tt a Ha. done.
    - apply (desc_root_keep R P L); by rewrite lookup_insert.
    - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
    - intros x. split; [intros Hx; set_unfold in Hx; destruct Hx as [->| ->]; [left; split_and!; [set_solver|intros jj H1 H2; lia|intros a Ha; set_solver]|by right]|].
      intros [(Hx & _ & _)| ->]; set_solver.
  Qed.

  Lemma valid_t_y : TValid DD FDg t_y.
  Proof.
    apply adequacy_Var. split; [|done]. simpl. split_and!; [|set_solver| |reflexivity].
    - rewrite lookup_insert_ne by done. by rewrite lookup_insert.
    - eexists. split; [apply ΘR_Rh|constructor].
  Qed.

  Lemma valid_t_start : TValid DD FDg t_start.
  Proof.
    apply adequacy_Start. split.
    - unfold Rule_Start. simpl. split_and!.
      + done.
      + exists P. split_and!; [by rewrite lookup_insert|constructor|]. left. split; [by rewrite lookup_insert|done].
      + by rewrite lookup_insert.
      + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
        * apply Fresh_tenv_iff. intros x t Hx. by rewrite lookup_empty in Hx.
        * unfold Fresh. simpl. set_solver.
        * unfold Fresh. simpl. set_solver.
        * apply AFresh_atom. intros r f π L' HA Hf. apply lookup_insert_Some in HA as [[_ [=]]|[_ HA]].
          unfold A0 in HA. apply lookup_singleton_Some in HA as [_ [= <-]]. apply fam_const_Some in Hf as [-> _]. done.
        * apply Fresh_locset_iff. intros x Hx. unfold N0 in Hx. set_unfold in Hx.
          destruct Hx as [->| ->]; unfold loc_names, pos_names; simpl; set_solver.
        * unfold Fresh. simpl. set_solver.
      + set_solver.
      + intros [=]. done.
    - exists t_let1. split_and!; [done| |].
      + apply adequacy_Let. exists t_leaf, t_let2. split_and!; [done|apply valid_t_leaf| |eprem|eprem].
        apply adequacy_Let. exists t_mkp, t_y. split_and!; [done|apply valid_t_mkp|apply valid_t_y|eprem|eprem].
      + simpl. split_and!; try done.
        * unfold a_start. rewrite lookup_insert. simpl. intros r. destruct (decide (r = R)) as [->|Hne].
          -- by rewrite !lookup_insert.
          -- rewrite !lookup_insert_ne by done. destruct (A0 !! r) as [[]|]; simpl; done.
        * intros x. split.
          -- intros Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [left; set_solver|left; set_solver|].
             right. exists []. split; [|done]. exists P. split; [by rewrite lookup_insert|constructor].
          -- intros [Hx|(π & (τR & HΘ & Hp) & ->)]; [unfold N0 in Hx; set_solver|].
             rewrite lookup_insert in HΘ. injection HΘ as <-. apply paths_P in Hp as ->. set_solver.
  Qed.

  Lemma valid_t_body : TValid DD FDg t_body.
  Proof.
    apply adequacy_LetRegion. split.
    - unfold Rule_LetRegion. simpl. split_and!.
      + done.
      + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U fun_ctx fd_g fd_params fd_scheme ts_g sch_args]. split_and!.
        * apply Fresh_tenv_iff. intros x t Hx. change ((∅ : TEnv) !! x = Some t) in Hx. by rewrite lookup_empty in Hx.
        * unfold Fresh. simpl. set_solver.
        * unfold Fresh. simpl. set_solver.
        * intros Ho. apply AEnvOcc_region in Ho as [s Hs]. unfold A0 in Hs. apply lookup_singleton_Some in Hs as [? _]. done.
        * apply Fresh_locset_iff. intros x Hx. unfold N0 in Hx. set_unfold in Hx.
          destruct Hx as [->| ->]; unfold loc_names, pos_names; simpl; set_solver.
        * unfold Fresh. simpl. set_solver.
      + simpl. done.
      + set_solver.
      + intros x Hx Hr. set_unfold in Hx. destruct Hx as [->| ->]; [done|done].
      + unfold a_remove. rewrite delete_insert; [done|]. unfold A0. by rewrite lookup_singleton_ne.
      + apply set_eq. intros x. rewrite elem_of_filter. split.
        * intros ->%elem_of_singleton. split; [simpl; done|set_solver].
        * intros [Hr Hx]. set_unfold in Hx. destruct Hx as [->| ->]; [set_solver|done].
    - exists t_start. split_and!; [done|apply valid_t_start|]. simpl. split_and!; try done.
      unfold a_insert, A0. rewrite lookup_singleton_ne by done. done.
  Qed.

  Lemma cc_t_body : ClauseComplete t_body.
  Proof.
    intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) t_body)
      by (unfold t_body, t_start, t_let1, t_let2, t_leaf, t_mkp, t_y, leaf;
          repeat match goal with
          | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
          | |- Forall _ _ => constructor
          end).
    by rewrite (H p lab Hl) in Hn.
  Qed.
End body.

Lemma N0_iff x : x ∈ N0 ↔ ∃ π, PathsReg DD Θg Rh π ∧ x = MkLoc Lh (MkPos Rh π).
Proof.
  unfold N0, PathsReg. assert (HΘ : Θg !! Rh = Some Tree) by reflexivity. rewrite HΘ. split.
  - intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [MkKey Node 1]];
      (split; [|done]); exists Tree; (split; [done|]); apply paths_Tree; by (left + right).
  - intros (π & (τR & [= <-] & Hp%paths_Tree) & ->). destruct Hp as [->| ->]; set_solver.
Qed.

Definition tfun_g : rtree TLabel := RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θg fd_g))) [t_body R5 L5 vy vq].

Lemma valid_tfun_g : TValid DD FDg tfun_g.
Proof.
  apply adequacy_FunDef. split.
  - unfold Rule_FunDef. simpl. split_and!.
    + split_and!; [done|intros i a Ha; done|by exists (Lh, Rh)].
    + done.
    + apply NoDup_singleton.
    + constructor.
    + by exists Tree.
    + set_solver.
  - exists (t_body R5 L5 vy vq). split_and!; [done|apply valid_t_body; [reflexivity|done|done|done]|].
    simpl. split_and!; try done.
    + exists Tree. split; done.
    + intros x. apply N0_iff.
    + exists Tree. split; done.
Qed.

Lemma cc_tfun_g : ClauseComplete tfun_g.
Proof. apply ClauseComplete_node. split; [by intros n Hn|]. constructor; [|constructor]. apply cc_t_body. Qed.

(** ** The body's output pending set is empty *)

Example ex_body_pending_empty :
  N0 ≠ ∅ ∧ TValid DD FDg tfun_g ∧
  ∀ Nb ks, TValid DD FDg (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θg fd_g))) ks) →
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θg fd_g))) ks) → Nb = ∅.
Proof.
  split_and!; [|apply valid_tfun_g|].
  - intros H. assert (lh ∈ N0) by (unfold N0; set_solver). set_solver.
  - intros Nb ks Hv Hcc. destruct (fun_body_pending_empty Θg fd_g Nb ks Hv Hcc) as [? _]; [by_decide|done].
Qed.

(** ** The intermediate state of a T-Let *)

Lemma cc_t_start : ClauseComplete (t_start R5 L5 vy vq).
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) (t_start R5 L5 vy vq))
    by (unfold t_start, t_let1, t_let2, t_leaf, t_mkp, t_y, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

(** The outer T-Let's first premise leaves [L₅^{R₅}] pending, on the atom
    the enclosing [letloc] binds and the T-Let's own subject does not; the
    second premise discharges it. At the [letloc] node no output pending
    location is on a bound atom. *)
Example ex_let_mid :
  label_at tfun_g [0; 0; 0] = Some (rlabel (t_let1 R5 L5 vy vq)) ∧
  lrule (rlabel (t_let1 R5 L5 vy vq)) =
    RLet (MkAlCtx (<[R5 := Started (fam_const DD P L5)]> A0) {[MkLoc L5 (MkPos R5 [])]} {[lh]}) ∧
  (∃ j, lconcl (rlabel (t_let1 R5 L5 vy vq)) = JExp j ∧ L5 ∉ ab (ej_e j)) ∧
  (∃ j, lconcl (rlabel (t_start R5 L5 vy vq)) = JExp j ∧ L5 ∈ ab (ej_e j) ∧
     ∀ x, x ∈ ac_N (ej_out j) → loc_atom x ∉ ab (ej_e j)).
Proof.
  split_and!; [reflexivity|reflexivity|eexists; split; [reflexivity|by_decide]|].
  eexists. split; [reflexivity|]. split; [by_decide|].
  pose proof (bound_not_pending (FD := FDg) (t_start R5 L5 vy vq)
    (valid_t_start R5 L5 vy vq ltac:(reflexivity) ltac:(done) ltac:(done) ltac:(done)) cc_t_start) as H.
  simpl in H. apply H. by_decide.
Qed.

(** ** The typed freshened body at a call, with a nonempty supply *)

Definition main_g : Expr := EApp vg [lout] [].
Definition sup_g : list Name := [NRegion R5'; NAtom L5'; NVar vy'; NVar vq'].

Lemma freshen_g : freshen sup_g (body_g R5 L5 vy vq) = Some (body_g R5' L5' vy' vq').
Proof. reflexivity. Qed.

Lemma picks_g : FreshPicks Θg [] ∅ CHole main_g FDg sup_g.
Proof.
  split; [by_decide|]. repeat constructor.
  - unfold Fresh. by_decide.
  - intros R0 [= <-]. rewrite not_elem_of_dom. reflexivity.
  - unfold Fresh. by_decide.
  - by intros R0 [=].
  - unfold Fresh. by_decide.
  - by intros R0 [=].
  - unfold Fresh. by_decide.
  - by intros R0 [=].
Qed.

Lemma sb_main_g : SinglyBoundAgainst (fill CHole main_g) FDg (MkAtom 89) (MkRegion 89).
Proof. by_decide. Qed.

Lemma lookup_g : FunctionLookup FDg vg ts_g [] (body_g R5 L5 vy vq).
Proof. exists fd_g. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'. Qed.

Example ex_call_fresh :
  ∃ t' A N Oc, TValid DD FDg t' ∧ ClauseComplete t' ∧
    JudgEq (tconcl t') (JExp (MkEJ Θg (fun_ctx fd_g) (MkAlCtx A N ∅) (body_g R5' L5' vy' vq') (sch_res ts_g) Oc)) ∧
    ac_N Oc = ∅ ∧ ac_U Oc = {[lh]}.
Proof.
  destruct (call_fresh_body DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) (MkAtom 89) (MkRegion 89)
    sup_g (body_g R5' L5' vy' vq') sb_main_g lookup_g) as (fd & k & A & N & Oc & Hfd & _ & Hts & _ & _ & _ & _ & _ & _ & _ &
      _ & HNo & HUo & Hv & Hcc & Hc & _).
  - intros fd' Hfd' _. apply elem_of_list_singleton in Hfd' as ->. exists ∅, [t_body R5 L5 vy vq].
    split; [apply valid_tfun_g|apply cc_tfun_g].
  - apply picks_g.
  - apply freshen_g.
  - apply elem_of_list_singleton in Hfd as ->.
    exists (subst_fresh_tree sup_g (tc_G (fun_ctx fd_g)) (body_g R5 L5 vy vq) Θg k), A, N, Oc.
    split_and!; [done|done|exact Hc|done|exact HUo].
Qed.

(** ** Clause-completeness is necessary *)

Notation Ru := (MkRegion 86).
Notation Tu := (MkTy 7).
Notation vu := (MkVar 86).
Notation lu := (MkLoc (MkAtom 86) (MkPos Ru [])).
Notation Rt := (MkRegion 87).
Notation Lt := (MkAtom 87).
Notation lt := (MkLoc Lt (MkPos Rt [])).
Notation ltN := (MkLoc Lt (MkPos Rt [κN1])).

Definition Θu : Theta := {[Rt := Tree; Ru := Tu]}.
Definition Γu : TEnv := {[vu := MkLTy Tu lu]}.
Definition Abad : AEnv := {[Rt := Started (fam_const DD Tree Lt)]}.
Definition Ωbad : AlCtx := MkAlCtx Abad {[ltN]} ∅.
Definition Cu : CEnv := <[lt := LStart Rt Tree]> ∅.

Definition t_bad : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ Θu (MkTyCtx Γu {[lu]} ∅) (MkAlCtx {[Rt := Unstarted]} ∅ ∅)
      (ELetLoc lt (LStart Rt Tree) (ECase (VVar vu) [])) (MkLTy Tu lu) Ωbad)))
    [RNode (MkTLabel (RCase (MkLTy Tu lu)) (JExp (MkEJ Θu (MkTyCtx Γu {[lu]} Cu) (MkAlCtx Abad {[lt; ltN]} ∅)
        (ECase (VVar vu) []) (MkLTy Tu lu) Ωbad)))
      [leaf RVar (MkEJ Θu (MkTyCtx Γu {[lu]} Cu) (MkAlCtx Abad {[lt; ltN]} ∅) (EVal (VVar vu)) (MkLTy Tu lu)
         (MkAlCtx Abad {[lt; ltN]} ∅))]].

(** A clause-less case at an undeclared scrutinee type concludes at any
    output; under the [letloc], that output holds [L_t^{R_t.(Node,1)}],
    on the bound atom. *)
Example ex_unclosed_pending :
  TValid DD [] t_bad ∧ ¬ ClauseComplete t_bad ∧
  ltN ∈ ac_N Ωbad ∧ Lt ∈ ab (ELetLoc lt (LStart Rt Tree) (ECase (VVar vu) [])) ∧
  NoDup (ab (ELetLoc lt (LStart Rt Tree) (ECase (VVar vu) []))).
Proof.
  split_and!; [|intros Hc; specialize (Hc [0] _ 0 eq_refl eq_refl); lia|unfold Ωbad; simpl; set_solver|by_decide|by_decide].
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + obs.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
      split_and!; [| |unfold Fresh; by_decide| |unfold Fresh; by_decide|unfold Fresh; by_decide].
      * apply Fresh_tenv_iff. intros x t Hx. unfold Γu in Hx. map_cases Hx. split; [intros [=]|by_decide].
      * apply Fresh_locset_iff. intros x Hx. apply elem_of_singleton in Hx as ->. by_decide.
      * apply AFresh_atom. intros R f π L' HA. apply lookup_singleton_Some in HA as [_ [=]].
    + unfold Ωbad. simpl. intros Hin. apply elem_of_singleton in Hin. discriminate.
    + intros [=].
  - eexists. split_and!; [done| |].
    + apply adequacy_Case. split_and!.
      * unfold Rule_Case. simpl. split; [constructor|]. intros K' τs' H. exfalso. ctors_inv H.
      * done.
      * eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl.
        split_and!; [reflexivity|set_solver| |reflexivity]. exists Tu. split; [reflexivity|constructor].
      * intros i p k Hp. done.
    + simpl. split_and!; try done.
      intros x. split.
      -- intros Hx. set_unfold in Hx. right. destruct Hx as [->| ->]; [exists []|exists [κN1]];
           (split; [|done]); exists Tree; (split; [reflexivity|]); apply paths_Tree; by (left + right).
      -- intros [Hx|(π & (τR & HΘ & Hp) & ->)]; [set_solver|]. injection HΘ as <-.
         apply paths_Tree in Hp as [->| ->]; set_solver.
Qed.
