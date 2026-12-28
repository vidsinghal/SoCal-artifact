(** * Inversion and descent examples

    **Full derivations** (every node checked by [TValid]):
    - [tN] types [let vp : P@lf = (let vxN : P@lf = MkP lf [] in vxN) in e₂],
      [prog_node]'s main expression with its first bound expression wrapped
      in an inner [let]. It reuses [prog_node]'s own leaf [t1leaf] and
      continuation [t2] ([Examples.Typing]).
    - [ex_descent_nested]: the two-layer context selects address [[0; 0]].
      The innermost layer is the inner [let] at [[0]]; its first child's
      output and its second child's input are the two slots.
    - [ex_descent_nonmaximal], [ex_descent_nonmaximal_link]: the one-layer
      context, whose hole holds the inner [let], selects [[0]]; its last
      layer is the root [let], not the subject's innermost one.
    - [ex_equal_triples]: the outer [let]'s first premise (at [[0]]) returns
      the same triple [Ω1] as the selected node (at [[0; 0]]), at another
      slot, which the lemma does not name.
    - [ex_descent_focus]: the maximal decomposition selects [[0; 0]].
    - [ex_inversion_t1]: inversion at [prog_node]'s own main judgment.

    No step, safety or preservation claim is made here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename
  Admission Coherent Results.Coherent Results.Inversion Results.Descent
  Examples.Foundations Examples.TypingLib Examples.Typing.

Notation vxN := (MkVar 9).

Definition einner : Expr := ELet vxN (MkLTy P lf) (EData MkP lf []) (EVal (VVar vxN)).
Definition eN : Expr := ELet vp (MkLTy P lf) einner e2.

Definition tvar : rtree TLabel :=
  RNode (MkTLabel RVar (JExp (MkEJ Θb (MkTyCtx (<[vxN := MkLTy P lf]> ∅) (∅ ∪ {[lf]}) C0) Ω1
    (EVal (VVar vxN)) (MkLTy P lf) Ω1))) [].
Definition tinner : rtree TLabel :=
  RNode (MkTLabel (RLet Ω1) (JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 einner (MkLTy P lf) Ω1))) [t1leaf; tvar].
Definition tN : rtree TLabel :=
  RNode (MkTLabel (RLet Ω1) (JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 eN tT Ωf))) [tinner; t2].

Lemma valid_tN : TValid DD [] tN.
Proof.
  pose proof valid_t1 as Hv1. apply adequacy_Let in Hv1 as (k0 & k1 & [= <- <-] & Hv0 & Hv2 & H0 & H2).
  apply adequacy_Let. exists tinner, t2. split_and!; [done| | |done|done].
  - apply adequacy_Let. exists t1leaf, tvar. split_and!; [done|done| |exact H0|].
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [by rewrite lookup_insert|set_solver|tyat|reflexivity].
    + simpl. split_and!; done.
  - done.
Qed.

Lemma concl_tN : tconcl tN = JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 eN tT Ωf).
Proof. reflexivity. Qed.

(** Nested descent: [E = let vp = (let vxN = [] in vxN) in e₂]. *)
Definition E_nested : Ctx := CLet vp (MkLTy P lf) (CLet vxN (MkLTy P lf) CHole (EVal (VVar vxN))) e2.

Example ex_descent_nested :
  fill E_nested (EData MkP lf []) = eN ∧ ctx_addr E_nested = [0; 0] ∧
  subtree_at tN [0; 0] = Some t1leaf ∧
  tconcl t1leaf = JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 (EData MkP lf []) (MkLTy P lf) Ω1) ∧
  (* the innermost context layer is the inner [let] at [[0]]: its children
     are the selected node and the continuation [tvar], linked by [mid] *)
  ∃ E1 mid Jl k1, ctx_addr E1 = [0] ∧ subtree_at tN [0] = Some (RNode (MkTLabel (RLet mid) Jl) [t1leaf; k1]) ∧
    k1 = tvar ∧ AlCtxEq Ω1 mid.
Proof.
  split_and!; [reflexivity|reflexivity|reflexivity|reflexivity|].
  destruct (lem_descent tN Θb (MkTyCtx ∅ ∅ C0) Ω0 E_nested (EData MkP lf []) tT Ωf valid_tN concl_tN)
    as (k & Ω00 & t0 & Ω0' & Hk & _ & Hck & _ & _ & Hlink).
  simpl in Hk. injection Hk as <-. simpl in Hck. injection Hck as _ _ HO. subst Ω0'.
  destruct (Hlink ltac:(discriminate)) as (E1 & x & t1' & e2' & mid & Ωl & tl & Ωl' & k1 & Ω1' & Ω1'' &
    HE & Ha & Hs & _ & _ & Hmid & _).
  assert (Ha1 : ctx_addr E1 = [0]).
  { change (ctx_addr E_nested) with ([0] ++ [0]) in Ha. by apply app_inj_tail in Ha as [<- _]. }
  rewrite Ha1 in Hs. exists E1, mid, (JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ωl (ELet x t1' (EData MkP lf []) e2') tl Ωl')), k1.
  split_and!; [done|done| |done]. simpl in Hs. unfold tinner in Hs. by injection Hs as _ <-.
Qed.

(** Non-maximal descent with its link: the context's last layer is the
    root [let] (address [[]]), whose first child is the inner [let]; the
    subject's innermost [let] is not the one named. *)
Example ex_descent_nonmaximal_link :
  ∃ E1 mid Jl k1, ctx_addr E1 = [] ∧ subtree_at tN [] = Some (RNode (MkTLabel (RLet mid) Jl) [tinner; k1]) ∧
    k1 = t2.
Proof.
  destruct (lem_descent tN Θb (MkTyCtx ∅ ∅ C0) Ω0 (CLet vp (MkLTy P lf) CHole e2) einner tT Ωf valid_tN concl_tN)
    as (k & Ω00 & t0 & Ω0' & Hk & _ & _ & _ & _ & Hlink).
  simpl in Hk. injection Hk as <-.
  destruct (Hlink ltac:(discriminate)) as (E1 & x & t1' & e2' & mid & Ωl & tl & Ωl' & k1 & Ω1' & Ω1'' &
    HE & Ha & Hs & _).
  assert (Ha1 : ctx_addr E1 = []).
  { change (ctx_addr (CLet vp (MkLTy P lf) CHole e2)) with ([] ++ [0]) in Ha. by apply app_inj_tail in Ha as [<- _]. }
  rewrite Ha1 in Hs. exists E1, mid, (JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ωl (ELet x t1' einner e2') tl Ωl')), k1.
  split_and!; [done|done|]. simpl in Hs. unfold tN in Hs. by injection Hs as _ _ <-.
Qed.

(** Non-maximal descent: one layer, the hole holding the inner [let]. *)
Example ex_descent_nonmaximal :
  fill (CLet vp (MkLTy P lf) CHole e2) einner = eN ∧
  ∃ k Ω00 t0 Ω0', subtree_at tN (ctx_addr (CLet vp (MkLTy P lf) CHole e2)) = Some k ∧ k = tinner ∧
    tconcl k = JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω00 einner t0 Ω0') ∧ AlCtxEq Ω00 Ω0.
Proof.
  split; [reflexivity|].
  destruct (lem_descent tN Θb (MkTyCtx ∅ ∅ C0) Ω0 (CLet vp (MkLTy P lf) CHole e2) einner tT Ωf valid_tN concl_tN)
    as (k & Ω00 & t0 & Ω0' & Hk & _ & Hck & HΩ & _).
  exists k, Ω00, t0, Ω0'. split_and!; [done| |done|done]. simpl in Hk. by injection Hk as <-.
Qed.

(** Equal triples at distinct slots: the outer [let]'s first premise (the
    inner [let], at [[0]]) returns [Ω1], and so does the selected node (at
    [[0; 0]]). The descent lemma names the latter's output slot and the
    inner [let]'s second child's input slot, not the former. *)
Example ex_equal_triples :
  (∃ Θ1 G1 Ω1' e1' t1', tconcl tinner = JExp (MkEJ Θ1 G1 Ω1' e1' t1' Ω1)) ∧
  (∃ Θ1 G1 Ω1' e1' t1', tconcl t1leaf = JExp (MkEJ Θ1 G1 Ω1' e1' t1' Ω1)) ∧
  subtree_at tN [0] = Some tinner ∧ subtree_at tN [0; 0] = Some t1leaf ∧ ([0] : NodeAddr) ≠ [0; 0].
Proof. split_and!; try (by do 5 eexists); done. Qed.

(** The maximal decomposition of [eN]: its focus [MkP lf []], at [[0; 0]]. *)
Example ex_descent_focus :
  focus eN = EData MkP lf [] ∧ ctx_addr (max_ctx eN) = [0; 0] ∧
  ∃ k Ω00 t0 Ω0', subtree_at tN (ctx_addr (max_ctx eN)) = Some k ∧ k = t1leaf ∧
    tconcl k = JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω00 (focus eN) t0 Ω0') ∧ AlCtxEq Ω00 Ω0.
Proof.
  split_and!; [reflexivity|reflexivity|].
  destruct (descent_focus (DD := DD) (FD := []) tN Θb (MkTyCtx ∅ ∅ C0) Ω0 eN tT Ωf valid_tN concl_tN)
    as (k & Ω00 & t0 & Ω0' & Hk & _ & Hck & HΩ).
  exists k, Ω00, t0, Ω0'. split_and!; [done| |done|done]. simpl in Hk. by injection Hk as <-.
Qed.

(** Inversion at [prog_node]'s main judgment: T-Let, with its intermediate
    triple [Ω1] (rule data) and its two ordered children. *)
Example ex_inversion_t1 :
  rule_name (lrule (rlabel t1)) = expr_rule e1 ∧
  ∃ mid k0 k1, t1 = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 e1 tT Ωf))) [k0; k1] ∧
    k0 = t1leaf ∧ k1 = t2 ∧ mid = Ω1.
Proof.
  split; [exact (lem_inversion_rule (DD := DD) (FD := []) t1 (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 e1 tT Ωf) valid_t1 eq_refl)|].
  destruct (tinv_let (DD := DD) (FD := []) t1 Θb ∅ ∅ C0 Ω0 vp (MkLTy P lf) (EData MkP lf []) e2 tT Ωf valid_t1 eq_refl)
    as (mid & k0 & k1 & Heq & _).
  exists mid, k0, k1. split; [done|]. unfold t1 in Heq. by injection Heq as <- <- <-.
Qed.
