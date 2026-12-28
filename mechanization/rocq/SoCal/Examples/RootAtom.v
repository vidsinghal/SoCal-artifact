(** * Root-atom nonbinding: examples

    Checked instances of lem:root-atom-unbound ([lem_root_atom_unbound],
    [rootN_free], [rootC_free], [free_pending_root], [free_not_reenter])
    and of [Results.BinderScope]'s [letloc_unique], on actual valid,
    clause-complete derivations, with address-based binding occurrences
    ([Binds], [LetlocAt]).

    - [ex_root_C_value_atom] (an atom occurring only in a root constraint
      value): [Examples.TypingMore]'s [letloc L5 = start R5 : P in …], its
      root [C] extended by [Lk^{R2} = advanceTags(Lv^{R2}, MkP)]. [Lv] is in
      no key of [C] and in no root [N] or [U]; the source theorem's item 1
      ([C] case) makes it free. The [letloc]-bound [L5]: [Binds] at [[]]
      only ([letloc_unique]), not free, not a name of the root [C]
      ([letloc_not_rootC]).
    - [ex_free_pending_h1] (item 2): at [Examples.ResultRoot]'s [h1], the
      free [L]'s location pending at the constructor's input is pending at
      the root input ([free_pending_root]); the payload, once written at
      [Out([0])], is not pending again at the later [In(pN)]
      ([free_not_reenter]). The bound [L1] ([Binds h1 [1] L1], unique) is
      pending at [In(pN)] but not at the root input.
    - Raw tests (no validity claimed): [raw_equal_letloc_subtrees] — two
      equal clause subtrees each binding [La'] by a [letloc]: two [Binds] at
      distinct addresses, and the term violates scope discipline, the
      hypothesis [letloc_unique] reads; [ex_equal_subtrees_addresses] — on
      [Examples.Flow]'s equal-clause tree (not a valid derivation) equal
      subtrees have equal boundary sets yet incomparable boundaries, so no
      chain (in particular no branch) through one clause holds the other's
      boundaries. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Prepare Admission Results.Admission Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope Results.RootAtom
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.ResultRoot Examples.TypingMore Examples.Flow
  Examples.ClaimFlow.

(** ** 1. An atom occurring only in a root constraint value

    [Examples.TypingMore]'s [letloc L5^{R5} = start R5 : P in
    let q : P@L5^{R5} = MkP L5^{R5} in w], at [Θ[R5 ↦ P]], but with a root
    [C] holding one extra entry [Lk^{R2} = advanceTags(Lv^{R2}, MkP)]:
    [Lv] occurs in that entry's value only — in no key of [C] and in no
    root [N] or [U] (both empty). [T-Var] and [T-DataConstructor] read
    [C] only at the keys they name, so the extra entry is carried through
    unchanged. *)

Notation Lk := (MkAtom 230).
Notation Lv := (MkAtom 231).
Notation lk := (MkLoc Lk (MkPos R2 [])).
Notation lv := (MkLoc Lv (MkPos R2 [])).

Definition Cx : CEnv := {[lk := LAdvTags lv MkP]}.
Definition C5x : CEnv := <[l5 := LStart R5 P]> Cx.
Definition A5c : AEnv := {[R5 := Started (fam_const DD P L5)]}.

Definition tw2x : rtree TLabel :=
  leaf RVar (MkEJ Θd' (MkTyCtx (<[vq := MkLTy P l5]> Γd) (Σd ∪ {[l5]}) C5x) (MkAlCtx A5c ∅ U5) (EVal (VVar vw)) tw
    (MkAlCtx A5c ∅ U5)).
Definition tmkpx : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θd' (MkTyCtx Γd Σd C5x) (MkAlCtx A5c {[l5]} ∅) (EData MkP l5 []) (MkLTy P l5)
    (MkAlCtx A5c ∅ U5)).
Definition tlet5x : rtree TLabel :=
  RNode (MkTLabel (RLet (MkAlCtx A5c ∅ U5)) (JExp (MkEJ Θd' (MkTyCtx Γd Σd C5x) (MkAlCtx A5c {[l5]} ∅) elet tw
    (MkAlCtx A5c ∅ U5)))) [tmkpx; tw2x].
Definition tstx : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ Θd' (MkTyCtx Γd Σd Cx) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) estart tw
    (MkAlCtx A5c ∅ U5)))) [tlet5x].

Lemma valid_tmkpx : TValid DD [] tmkpx.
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
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists L5. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_const_singleton; [reflexivity|constructor].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. unfold U5. split; [intros ->%elem_of_singleton; by right|intros [(Hx & _ & _)| ->]; set_solver].
Qed.

Lemma valid_tw2x : TValid DD [] tw2x.
Proof. apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σd; set_solver|tyat|reflexivity]. Qed.

Lemma valid_tlet5x : TValid DD [] tlet5x.
Proof. apply adequacy_Let. exists tmkpx, tw2x. split_and!; [done|apply valid_tmkpx|apply valid_tw2x|eprem|eprem]. Qed.

Lemma valid_tstx : TValid DD [] tstx.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + obs.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
      split_and!; [| |unfold Fresh; by_decide| |unfold Fresh; by_decide|unfold Fresh; by_decide].
      * apply Fresh_tenv_iff. intros x t Hx. unfold Γd in Hx. map_cases Hx. split; [intros [=]|by_decide].
      * apply Fresh_locset_iff. intros x Hx. unfold Σd in Hx. apply elem_of_singleton in Hx as ->. by_decide.
      * apply AFresh_atom. intros R f π L' HA. apply lookup_singleton_Some in HA as [_ [=]].
    + set_solver.
    + done.
  - exists tlet5x. split_and!; [done|apply valid_tlet5x|]. simpl. split_and!; try done.
    + intros x. split.
      * intros ->%elem_of_singleton. right. exists []. split; [|done]. exists P. split; [done|constructor].
      * intros [Hx|(π & (τR & [= <-] & Hp%paths_P) & ->)]; [set_solver|subst; set_solver].
Qed.

Lemma cc_tstx : ClauseComplete tstx.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tstx)
    by (unfold tstx, tlet5x, tmkpx, tw2x, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma sb_estart : SinglyBoundAgainst estart [] (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

Lemma sd_estart : ScopeDisc estart.
Proof. exact (SinglyBound_ScopeDisc_main _ _ _ _ sb_estart). Qed.

(** lem:root-atom-unbound, item 1's [C] case, at [tstx]: [Lv] is free.
    The [letloc]-bound [L5] of the same derivation, by contrast, is bound
    exactly at the root ([letloc_unique]), so it is not free; and it is no
    name of the root [C] ([letloc_not_rootC], lem:cenv). Actual derivation
    (no store is involved in item 1). *)
Example ex_root_C_value_atom :
  TValid DD [] tstx ∧ ClauseComplete tstx ∧
  NAtom Lv ∈ cenv_names Cx ∧ (∀ k le, Cx !! k = Some le → loc_atom k ≠ Lv) ∧
  (∀ l, l ∈ (∅ : LocSet) → loc_atom l ≠ Lv) ∧
  FreeAtom tstx Lv ∧ FreeAtom tstx Lk ∧
  Binds tstx [] L5 ∧ (∀ a, Binds tstx a L5 → a = []) ∧ ¬ FreeAtom tstx L5 ∧ NAtom L5 ∉ cenv_names Cx.
Proof.
  destruct (lem_root_atom_unbound DD [] tstx Θd' (MkTyCtx Γd Σd Cx) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) estart tw
    (MkAlCtx A5c ∅ U5) (MkAtom 120) (MkRegion 120) valid_tstx cc_tstx eq_refl sb_estart) as [H1 _].
  assert (HB : Binds tstx [] L5) by (exists (rlabel tstx), l5, (LStart R5 P); split_and!; reflexivity).
  split_and!.
  - exact valid_tstx.
  - exact cc_tstx.
  - by_decide.
  - intros k le Hk. unfold Cx in Hk. map_cases Hk. done.
  - intros l Hl. by apply not_elem_of_empty in Hl.
  - apply H1. right; right. by_decide.
  - exact (rootC_free (DD := DD) (FD := []) tstx Θd' (MkTyCtx Γd Σd Cx) _ estart tw _ valid_tstx eq_refl Lk
      ltac:(by_decide)).
  - exact HB.
  - intros a (lab & l & le & Hl & He & Ha).
    exact (letloc_unique (DD := DD) (FD := []) a tstx (SExp estart) [] lab (rlabel tstx) l le l5 (LStart R5 P)
      valid_tstx I eq_refl sd_estart Hl He eq_refl eq_refl Ha).
  - intros Hf. apply (Hf [] l5 (LStart R5 P)); [|reflexivity]. by apply (entry_LetlocAt _ _ (rlabel tstx)).
  - apply (letloc_not_rootC (DD := DD) (FD := []) tstx Cx [] l5 (LStart R5 P) valid_tstx eq_refl).
    by apply (entry_LetlocAt _ _ (rlabel tstx)).
Qed.

(** ** 2. Item 2 at [Examples.ResultRoot]'s [h1], and a bound atom by contrast

    [h1] (the function body [let p = MkP L^{R.(Node,1)} in letloc L1 = … in
    … in Node L^R [p; y; z]], root input [N0 = {L^R, L^{R.(Node,1)}}],
    [U = ∅], [C = ∅]). [L] is free ([rootN_free]); at the constructor's
    input [In(pN)] its location [L^R] is pending, and item 2 puts it at the
    root input ([free_pending_root]). [L^{R.(Node,1)}] leaves [N] at the
    payload [MkP] ([Out([0])]) and does not re-enter on any later boundary
    ([free_not_reenter]; [In(pN)] follows [Out([0])]). [L1] is bound
    ([Binds h1 [1] L1], only there: [letloc_unique]); its location [L1^R]
    is pending at [In(pN)] but not at the root input, so item 2's reading
    is specific to free atoms. Actual derivation. *)

Lemma sd_e1 : ScopeDisc e1.
Proof. apply (SinglyBound_ScopeDisc_main _ [] (MkAtom 120) (MkRegion 120)). by_decide. Qed.

Example ex_free_pending_h1 :
  FreeAtom h1 Lb ∧
  lr Lb ∈ BN h1 (MkBnd pN SIn) ∧ lr Lb ∈ N0 ∧
  lf ∈ N0 ∧ lf ∉ BN h1 (MkBnd [0] SOut) ∧ Flow h1 (MkBnd [0] SOut) (MkBnd pN SIn) ∧ lf ∉ BN h1 (MkBnd pN SIn) ∧
  Binds h1 [1] L1 ∧ (∀ a, Binds h1 a L1 → a = [1]) ∧ ¬ FreeAtom h1 L1 ∧
  lr L1 ∈ BN h1 (MkBnd pN SIn) ∧ lr L1 ∉ N0.
Proof.
  assert (Hf : FreeAtom h1 Lb)
    by exact (rootN_free (DD := DD) (FD := FDh) h1 Θh _ Ω0 e1 tT Ωf valid_h1 cc_h1 eq_refl sd_e1 (lr Lb) ltac:(by_decide)).
  assert (HB : Binds h1 [1] L1) by (eexists _, _, _; split_and!; reflexivity).
  assert (Hfl : Flow h1 (MkBnd [0] SOut) (MkBnd pN SIn)) by by_decide.
  split_and!.
  - exact Hf.
  - by_decide.
  - exact (free_pending_root (DD := DD) (FD := FDh) h1 Θh _ Ω0 e1 tT Ωf valid_h1 cc_h1 eq_refl (lr Lb) (MkBnd pN SIn) Hf
      ltac:(by_decide) ltac:(by_decide)).
  - by_decide.
  - by_decide.
  - exact Hfl.
  - exact (free_not_reenter (DD := DD) (FD := FDh) h1 valid_h1 lf (MkBnd [0] SOut) (MkBnd pN SIn) Hf Hfl ltac:(by_decide)).
  - exact HB.
  - intros a (lab & l & le & Hl & He & Ha). destruct HB as (lab1 & l1 & le1 & Hl1 & He1 & Ha1).
    exact (letloc_unique (DD := DD) (FD := FDh) a h1 (SExp e1) [1] lab lab1 l le l1 le1 valid_h1 I eq_refl sd_e1
      Hl He Hl1 He1 ltac:(by rewrite Ha, Ha1)).
  - intros HF. destruct HB as (lab1 & l1 & le1 & Hl1 & He1 & Ha1).
    exact (HF [1] l1 le1 (entry_LetlocAt _ _ _ _ _ Hl1 He1) Ha1).
  - by_decide.
  - by_decide.
Qed.

(** ** 3. Equal subtrees at distinct addresses (raw test)

    Raw rule-instance tree, not claimed valid: a two-clause case whose two
    clause subtrees are equal, each a [letloc La^{R5} = start R5 : P]. The
    two [letloc] nodes bind the same atom, at distinct addresses [[1;0]]
    and [[2;0]] ([Binds] is address-based); the case term violates scope
    discipline (clause 1's binder [La] is named by clause 2), which is
    exactly the hypothesis [letloc_unique] (and lem:root-atom-unbound)
    reads — its conclusion fails here. *)

Notation La' := (MkAtom 240).
Notation la' := (MkLoc La' (MkPos R5 [])).

Definition eLa : Expr := ELetLoc la' (LStart R5 P) (EVal (VVar vw)).
Definition pLa : Pat := PClause Leaf [] eLa.
Definition ecase_eq : Expr := ECase (VVar vy) [pLa; pLa].

Definition jraw (e : Expr) : EJ := MkEJ Θd' (MkTyCtx ∅ ∅ ∅) (MkAlCtx ∅ ∅ ∅) e tw (MkAlCtx ∅ ∅ ∅).
Definition tcl_raw : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θd' sc (MkTyCtx ∅ ∅ ∅) (MkAlCtx ∅ ∅ ∅) pLa tw (MkAlCtx ∅ ∅ ∅))))
    [RNode (MkTLabel RStart (JExp (jraw eLa))) []].
Definition traw : rtree TLabel :=
  RNode (MkTLabel (RCase sc) (JExp (jraw ecase_eq))) [leaf RVar (jraw (EVal (VVar vy))); tcl_raw; tcl_raw].

Example raw_equal_letloc_subtrees :
  subtree_at traw [1] = subtree_at traw [2] ∧
  Binds traw [1; 0] La' ∧ Binds traw [2; 0] La' ∧ ([1; 0] : NodeAddr) ≠ [2; 0] ∧
  ¬ ScopeDisc ecase_eq ∧ ¬ s_scope (SExp ecase_eq).
Proof.
  assert (Hns : ¬ ScopeDisc ecase_eq).
  { intros (_ & _ & H). apply (H 0 1 pLa pLa eq_refl eq_refl ltac:(lia) (NAtom La')); by_decide. }
  split_and!; [reflexivity|eexists _, _, _; split_and!; reflexivity|eexists _, _, _; split_and!; reflexivity|done|done|done].
Qed.

(** On [Examples.Flow]'s equal-clause tree the boundary sets coincide while
    the boundaries stay apart and incomparable ([ex_equal_subtrees]): a
    branch through one clause holds neither boundary of the other, so a
    first consumer ([FirstAfter], read along a branch) is determined by
    address, not by the subtree's content. *)
Example ex_equal_subtrees_addresses :
  subtree_at tcase_eq [1] = subtree_at tcase_eq [2] ∧ BU tcase_eq (MkBnd [1] SIn) = BU tcase_eq (MkBnd [2] SIn) ∧
  ¬ Comparable tcase_eq (MkBnd [1] SIn) (MkBnd [2] SIn) ∧
  ∀ S, Chain tcase_eq S → MkBnd [1] SIn ∈ S → MkBnd [2] SIn ∉ S ∧ MkBnd [2] SOut ∉ S.
Proof.
  destruct ex_equal_subtrees as (H1 & H2 & _ & _ & H5). split_and!; [done|done|done|].
  intros S [_ HC] Hin. split; intros H.
  - exact (H5 (HC _ _ Hin H)).
  - apply (sibling_incomparable tcase_eq [] 1 2 (MkBnd [1] SIn) (MkBnd [2] SOut)); [reflexivity|lia|done|done|by apply HC].
Qed.
