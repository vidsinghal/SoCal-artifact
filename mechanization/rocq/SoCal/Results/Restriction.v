(** * Removing unused unstarted keys, and inert restriction

    lem:strengthen-a, def:inert-restriction, lem:restriction-premise and
    lem:restriction-compose (Lean [Results/StrengthenA.lean],
    [Results/StrengthenQ.lean], [Results/Restriction.lean]).

    - [a_drop Q A]: [A] with the keys of the finite region set [Q] removed,
      the whole family entry at each ([A ∖ R] of def:aenv-core, once per
      member).
    - [rs_tree Q t]: the derivation tree [t] with [Q]'s keys removed from
      every allocation environment it carries: every node's input and
      output, T-Let's intermediate state and T-LetRegion's body output [A''].
      Nothing else changes: the subject, the rule, the address and order of
      every child, [Θ], [Γ, Σ, C], the pending and consumable sets, the
      located type.
    - [TValid_rs]: the transformed tree is valid when no member of [Q]
      occurs in the root's subject. This is all lem:strengthen-a's proof
      uses; its other hypotheses are not needed for derivability
      ([lem_strengthen_a] states the source's hypotheses and derives its
      conclusion from this).
    - [InertJ R J]: def:inert-restriction's items inert:unstarted and
      inert:absent at one region and one judgment, read exactly: [A(R) = φ]
      as the map's value at the key; [R] in none of the subject, [Γ], [Σ],
      [N], [U] and the located type; at no key and no recorded argument of
      an entry of [C]. An [advanceField] entry's located-type location is
      an annotation, not a recorded argument: it is not asked
      ([CEntryAvoids]).
    - [inert_step]: in a valid clause-complete derivation, inertness at a
      judgment holds at every premise and at the outputs. Clause-completeness
      is needed for that (T-Let's second premise is read at the first
      premise's outputs, and a T-Case without clauses concludes at
      unconstrained outputs); it is not needed for [TValid_rs].
    - [InertRestriction DD Q M D D₀]: def:inert-restriction. [D₀] a valid
      expression derivation; every [R ∈ Q] inert at its root judgment and
      unresolved by [M] (inert:unresolved: [MDef] at no [L^{R.π}]); and [D]
      related to [rs_tree Q D₀] node by node ([rtree_rel LabelEq]: the same
      addresses and child order, the same rule and data at every node,
      environments compared pointwise).
    - [lem_restriction_premise], [lem_restriction_compose]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Store Resolve Alloc.

(** ** Removing a finite set of keys *)

Definition a_drop (Q : gset Region) (A : AEnv) : AEnv := filter (λ kv : Region * AState, kv.1 ∉ Q) A.

Lemma a_drop_lookup Q A R : a_drop Q A !! R = if decide (R ∈ Q) then None else A !! R.
Proof.
  unfold a_drop. destruct (decide (R ∈ Q)) as [HR|HR].
  - apply map_lookup_filter_None. right. intros x _. simpl. tauto.
  - destruct (A !! R) as [s|] eqn:E.
    + apply map_lookup_filter_Some. by split.
    + apply map_lookup_filter_None. by left.
Qed.

Lemma a_drop_in Q A R : R ∈ Q → a_drop Q A !! R = None.
Proof. intros H. rewrite a_drop_lookup. by destruct (decide (R ∈ Q)). Qed.

Lemma a_drop_out Q A R : R ∉ Q → a_drop Q A !! R = A !! R.
Proof. intros H. rewrite a_drop_lookup. by destruct (decide (R ∈ Q)). Qed.

Lemma a_drop_empty A : a_drop ∅ A = A.
Proof. apply map_eq. intros R. by rewrite a_drop_out by set_solver. Qed.

Lemma a_drop_singleton A R : a_drop {[R]} A = a_remove A R.
Proof.
  apply map_eq. intros R'. unfold a_remove. destruct (decide (R' = R)) as [->|Hne].
  - rewrite a_drop_in by set_solver. by rewrite lookup_delete.
  - rewrite a_drop_out by set_solver. by rewrite lookup_delete_ne by done.
Qed.

Lemma a_drop_drop Q Q' A : a_drop Q' (a_drop Q A) = a_drop (Q ∪ Q') A.
Proof.
  apply map_eq. intros R. rewrite !a_drop_lookup.
  destruct (decide (R ∈ Q')), (decide (R ∈ Q)), (decide (R ∈ Q ∪ Q')); set_solver.
Qed.

Lemma AEnvEq_drop Q A B : AEnvEq A B → AEnvEq (a_drop Q A) (a_drop Q B).
Proof. intros H R. rewrite !a_drop_lookup. destruct (decide (R ∈ Q)); [done|apply H]. Qed.

Lemma a_drop_insert Q A R s : R ∉ Q → a_drop Q (<[R := s]> A) = <[R := s]> (a_drop Q A).
Proof.
  intros HR. apply map_eq. intros R'. destruct (decide (R' = R)) as [->|Hne].
  - rewrite a_drop_out by done. by rewrite !lookup_insert.
  - rewrite lookup_insert_ne by done. rewrite !a_drop_lookup. destruct (decide (R' ∈ Q)); [done|].
    by rewrite lookup_insert_ne.
Qed.

Lemma a_drop_delete Q A R : a_drop Q (delete R A) = delete R (a_drop Q A).
Proof.
  apply map_eq. intros R'. destruct (decide (R' = R)) as [->|Hne].
  - rewrite !lookup_delete. rewrite a_drop_lookup. destruct (decide (R ∈ Q)); [done|by rewrite lookup_delete].
  - rewrite (lookup_delete_ne (a_drop Q A)) by done. rewrite !a_drop_lookup. destruct (decide (R' ∈ Q)); [done|].
    by rewrite lookup_delete_ne.
Qed.

Lemma opt_rel_drop Q (o : option AEnv) A1 :
  opt_rel AEnvEq o (Some A1) → opt_rel AEnvEq (a_drop Q <$> o) (Some (a_drop Q A1)).
Proof. destruct o; simpl; [apply AEnvEq_drop|done]. Qed.

(** Removing keys only removes names. *)
Lemma AFresh_drop Q a A : AFresh a A → AFresh a (a_drop Q A).
Proof.
  intros H (R & s & Hs & Ho). apply H. exists R, s. split; [|done].
  rewrite a_drop_lookup in Hs. by destruct (decide (R ∈ Q)).
Qed.

Section ops.
  Context (DD : Decls) (Θ : Theta).

  Lemma Observe_drop Q A R π o : R ∉ Q → Observe DD Θ (a_drop Q A) R π o ↔ Observe DD Θ A R π o.
  Proof. intros HR. unfold Observe. by rewrite a_drop_out. Qed.

  Lemma a_start_drop Q A R L : R ∉ Q → a_start DD Θ (a_drop Q A) R L = a_drop Q <$> a_start DD Θ A R L.
  Proof. intros HR. unfold a_start. destruct (Θ !! R); simpl; [by rewrite a_drop_insert|done]. Qed.

  Lemma a_point_drop Q A R π L : R ∉ Q → a_point DD Θ (a_drop Q A) R π L = a_drop Q <$> a_point DD Θ A R π L.
  Proof.
    intros HR. unfold a_point. destruct (Θ !! R) as [τR|]; simpl; [|done].
    destruct (decide (PathOf DD τR π)); [|done]. rewrite a_drop_out by done.
    destruct (A !! R) as [[|f]|]; simpl; try done. by rewrite a_drop_insert.
  Qed.

  Lemma a_desc_drop Q A R π L : R ∉ Q → a_desc DD Θ (a_drop Q A) R π L = a_drop Q <$> a_desc DD Θ A R π L.
  Proof.
    intros HR. unfold a_desc. destruct (Θ !! R) as [τR|]; simpl; [|done].
    destruct (decide (PathOf DD τR π)); [|done]. rewrite a_drop_out by done.
    destruct (A !! R) as [[|f]|]; simpl; try done. by rewrite a_drop_insert.
  Qed.

  Lemma a_insert_drop Q A R : R ∉ Q → a_insert (a_drop Q A) R = a_drop Q <$> a_insert A R.
  Proof.
    intros HR. unfold a_insert. rewrite a_drop_out by done.
    destruct (A !! R); simpl; [done|]. by rewrite a_drop_insert.
  Qed.
End ops.

(** ** The transform *)

Definition rs_al (Q : gset Region) (Ω : AlCtx) : AlCtx := MkAlCtx (a_drop Q (ac_A Ω)) (ac_N Ω) (ac_U Ω).

Definition rs_judg (Q : gset Region) (J : Judg) : Judg :=
  match J with
  | JExp (MkEJ Θ G Ω e t Ω') => JExp (MkEJ Θ G (rs_al Q Ω) e t (rs_al Q Ω'))
  | JPat (MkPJ Θ s G Ω p t Ω') => JPat (MkPJ Θ s G (rs_al Q Ω) p t (rs_al Q Ω'))
  | _ => J
  end.

Definition rs_rule (Q : gset Region) (r : TRule) : TRule :=
  match r with
  | RLet mid => RLet (rs_al Q mid)
  | RLetRegion A2 U2 => RLetRegion (a_drop Q A2) U2
  | r => r
  end.

Definition rs_lab (Q : gset Region) (lab : TLabel) : TLabel := MkTLabel (rs_rule Q (lrule lab)) (rs_judg Q (lconcl lab)).

Definition rs_tree (Q : gset Region) (t : rtree TLabel) : rtree TLabel := tmap (rs_lab Q) t.

Lemma rs_tree_node Q lab ks : rs_tree Q (RNode lab ks) = RNode (rs_lab Q lab) (rs_tree Q <$> ks).
Proof. done. Qed.

Lemma tconcl_rs Q t : tconcl (rs_tree Q t) = rs_judg Q (tconcl t).
Proof. by destruct t. Qed.

Lemma AlCtxEq_rs Q O1 O2 : AlCtxEq O1 O2 → AlCtxEq (rs_al Q O1) (rs_al Q O2).
Proof. intros (HA & HN & HU). split_and!; [by apply AEnvEq_drop|done|done]. Qed.

Lemma JudgEq_rs Q J1 J2 : JudgEq J1 J2 → JudgEq (rs_judg Q J1) (rs_judg Q J2).
Proof.
  destruct J1 as [[]|[]|[]|[]], J2 as [[]|[]|[]|[]]; simpl; try done.
  - intros (? & ? & ? & ? & ? & ?). split_and!; try done; by apply AlCtxEq_rs.
  - intros (? & ? & ? & ? & ? & ? & ?). split_and!; try done; by apply AlCtxEq_rs.
Qed.

Lemma LabelEq_rs Q l1 l2 : LabelEq l1 l2 → LabelEq (rs_lab Q l1) (rs_lab Q l2).
Proof.
  destruct l1 as [r1 J1], l2 as [r2 J2]. intros [Hr HJ]. split; [|by apply JudgEq_rs]. simpl.
  destruct r1, r2; simpl in *; try done; try (by injection Hr as -> ->); try (by subst; done); try discriminate.
  - by apply AlCtxEq_rs.
  - destruct Hr as [HA ->]. split; [by apply AEnvEq_drop|done].
Qed.

Lemma rs_tree_proper Q t u : rtree_rel LabelEq t u → rtree_rel LabelEq (rs_tree Q t) (rs_tree Q u).
Proof.
  revert u. induction t as [a ks IH] using rtree_ind'. intros [b ls]. rewrite rs_tree_node, rs_tree_node, !rtree_rel_node.
  intros [Hab Hk]. split; [by apply LabelEq_rs|]. revert ls Hk. induction IH as [|k ks Hk1 _ IHks]; intros ls Hl;
    inversion Hl; subst; constructor; auto.
Qed.

(** Removing [Q] then [Q'] is removing [Q ∪ Q']. *)
Lemma rs_tree_comp Q Q' t : rs_tree Q' (rs_tree Q t) = rs_tree (Q ∪ Q') t.
Proof.
  induction t as [a ks IH] using rtree_ind'. rewrite !rs_tree_node. f_equal.
  - destruct a as [r J]. unfold rs_lab. simpl. f_equal.
    + destruct r; simpl; try done; unfold rs_al; simpl; by rewrite a_drop_drop.
    + destruct J as [[Θ G Ω e t Ω']|[Θ s G Ω p t Ω']| |]; simpl; try done; unfold rs_al; simpl;
        by rewrite !a_drop_drop.
  - rewrite <-list_fmap_compose. by apply Forall_fmap_ext_1.
Qed.

Lemma AlCtxEq_drop_empty O : AlCtxEq (rs_al ∅ O) O.
Proof. destruct O as [A N U]. unfold rs_al. cbn [ac_A ac_N ac_U]. rewrite a_drop_empty. split_and!; reflexivity. Qed.

Lemma rs_tree_empty t : rtree_rel LabelEq (rs_tree ∅ t) t.
Proof.
  induction t as [[r J] ks IH] using rtree_ind'. rewrite rs_tree_node, rtree_rel_node. split.
  - split.
    + destruct r; cbn [rs_lab rs_rule lrule RuleEq]; try reflexivity; [apply AlCtxEq_drop_empty|].
      split; [rewrite a_drop_empty; reflexivity|done].
    + destruct J as [[]|[]| |]; cbn [rs_lab rs_judg lconcl JudgEq EJEq PJEq]; try reflexivity;
        split_and!; try reflexivity; apply AlCtxEq_drop_empty.
  - induction IH as [|k ks Hk _ IHks]; simpl; constructor; done.
Qed.

(** ** Structure *)

Lemma label_at_rs Q t p : label_at (rs_tree Q t) p = rs_lab Q <$> label_at t p.
Proof. apply label_at_tmap. Qed.

Lemma subtree_at_rs Q t p : subtree_at (rs_tree Q t) p = rs_tree Q <$> subtree_at t p.
Proof. apply subtree_at_tmap. Qed.

Lemma child_role_rs Q lab i : child_role (rs_lab Q lab) i = child_role lab i.
Proof. destruct lab as [r J]. unfold child_role, rs_lab. simpl. destruct r; try done. by destruct J as [[]|[]|[]|[]]. Qed.

Lemma case_clauses_rs Q lab : case_clauses (rs_lab Q lab) = case_clauses lab.
Proof. destruct lab as [r J]. unfold case_clauses, rs_lab. simpl. destruct r; try done; by destruct J as [[]|[]|[]|[]]. Qed.

Lemma rule_name_rs Q r : rule_name (rs_rule Q r) = rule_name r.
Proof. by destruct r. Qed.

Theorem ClauseComplete_rs Q t : ClauseComplete t ↔ ClauseComplete (rs_tree Q t).
Proof.
  unfold ClauseComplete. split.
  - intros H p lab n Hl Hn. rewrite label_at_rs in Hl. destruct (label_at t p) as [l0|] eqn:E; [|done].
    injection Hl as <-. rewrite case_clauses_rs in Hn. by apply (H p l0).
  - intros H p lab n Hl Hn. apply (H p (rs_lab Q lab)); [by rewrite label_at_rs, Hl|by rewrite case_clauses_rs].
Qed.

(** ** Avoidance of the subject *)

(** No member of [Q] occurs, as a region name, among [ns]. *)
Definition QAvoids (Q : gset Region) (ns : list Name) : Prop := ∀ R, R ∈ Q → NRegion R ∉ ns.

Lemma QAvoids_sub Q ns ns' : QAvoids Q ns → (∀ n, n ∈ ns' → n ∈ ns) → QAvoids Q ns'.
Proof. intros H Hs R HR Hn. by apply (H R HR), Hs. Qed.

Lemma QAvoids_loc Q ns l : QAvoids Q ns → (∀ n, n ∈ loc_names l → n ∈ ns) → pos_region (loc_pos l) ∉ Q.
Proof. intros H Hs HR. apply (H _ HR), Hs. destruct l as [a [R π]]. unfold loc_names, pos_names. simpl. set_solver. Qed.

(** The subject of an expression or clause judgment avoids [Q]. *)
Definition SubjAvoid (Q : gset Region) (J : Judg) : Prop :=
  match J with
  | JExp j => QAvoids Q (expr_names (ej_e j))
  | JPat j => QAvoids Q (pat_names (pj_pat j))
  | _ => False
  end.

Lemma SubjAvoid_ExpPrem Q Θ PG PA PN PU e t PO c :
  ExpPrem Θ PG PA PN PU e t PO c → QAvoids Q (expr_names e) → SubjAvoid Q c.
Proof. destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done. by intros (_ & _ & _ & _ & _ & -> & _). Qed.

Lemma SubjAvoid_PatPrem Q Θ s PG PA PN PU p t PO c :
  PatPrem Θ s PG PA PN PU p t PO c → QAvoids Q (pat_names p) → SubjAvoid Q c.
Proof. destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done. by intros (_ & _ & _ & _ & _ & _ & -> & _). Qed.

(** ** Transformed premises *)

Lemma ExpPrem_rs Q Θ PG PA PN PU e t PO c (PA' : AEnv → Prop) (PO' : AlCtx → Prop) :
  ExpPrem Θ PG PA PN PU e t PO c → (∀ A, PA A → PA' (a_drop Q A)) → (∀ O, PO O → PO' (rs_al Q O)) →
  ExpPrem Θ PG PA' PN PU e t PO' (rs_judg Q c).
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & HG & HA & HN & HU & -> & -> & HO) H1 H2. split_and!; try done; [by apply H1|by apply H2].
Qed.

Lemma PatPrem_rs Q Θ s PG PA PN PU p t PO c (PA' : AEnv → Prop) (PO' : AlCtx → Prop) :
  PatPrem Θ s PG PA PN PU p t PO c → (∀ A, PA A → PA' (a_drop Q A)) → (∀ O, PO O → PO' (rs_al Q O)) →
  PatPrem Θ s PG PA' PN PU p t PO' (rs_judg Q c).
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & HG & HA & HN & HU & -> & -> & HO) H1 H2. split_and!; try done; [by apply H1|by apply H2].
Qed.

Lemma FreshCtx_rs Q a G Ω : FreshCtx a G Ω → FreshCtx a G (rs_al Q Ω).
Proof.
  destruct Ω as [A N U]. intros (H1 & H2 & H3 & H4 & H5 & H6). unfold FreshCtx, rs_al. simpl.
  split_and!; try done. by apply AFresh_drop.
Qed.

(** The premise readings the rules make of an allocation environment. *)
Lemma rs_eqA Q A : ∀ A0, AEnvEq A A0 → AEnvEq (a_drop Q A) (a_drop Q A0).
Proof. intros A0. apply AEnvEq_drop. Qed.

Lemma rs_eqO Q Ω : ∀ O, AlCtxEq Ω O → AlCtxEq (rs_al Q Ω) (rs_al Q O).
Proof. intros O. apply AlCtxEq_rs. Qed.

Lemma elem_of_mjoin_fmap_r {X Y} (f : X → list Y) (l : list X) x y : x ∈ l → y ∈ f x → y ∈ mjoin (f <$> l).
Proof. intros Hx Hy. apply elem_of_list_join. exists (f x). split; [done|]. by apply elem_of_list_fmap_1. Qed.

(** ** lem:strengthen-a's construction: derivability *)

Section valid.
  Context (DD : Decls) (FD : list FunDecl) (Q : gset Region).

  Theorem TValid_rs t : TValid DD FD t → SubjAvoid Q (tconcl t) → TValid DD FD (rs_tree Q t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv HJ.
    assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → SubjAvoid Q (tconcl k) → TValid DD FD (rs_tree Q k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH. by eapply elem_of_list_lookup_2. }
    rewrite rs_tree_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ G Ω e t Ω']. apply adequacy_Var in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct G as [Γ Σ C]. destruct Hr as (Hz & HS & HT & HΩ).
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl]. apply adequacy_Var. split; [|done]. simpl.
      split_and!; [done|done|done|by apply AlCtxEq_rs].
    - (* T-Concrete-Loc *)
      destruct j as [Θ G Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct G as [Γ Σ C]. destruct Hr as (Hl & HS & HT & HΩ).
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl]. apply adequacy_ConcLoc. split; [|done]. simpl.
      split_and!; [done|done|done|by apply AlCtxEq_rs].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl rs_al ac_A ac_N ac_U].
      apply adequacy_App. split_and!.
      + simpl in Hr |- *. destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
        assert (HR : pos_region (loc_pos (lty_loc t)) ∉ Q).
        { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. apply elem_of_cons. right. apply elem_of_app. left.
          eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|done]. }
        split_and!; try done.
        * unfold ObsAt. by apply Observe_drop.
        * by apply AEnvEq_drop.
      + by rewrite length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk as <-. destruct (Hks i v k0 Hvi Hk0) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply (IHk i k0 Hk0 Hv0). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. apply elem_of_cons. right. apply elem_of_app. right.
          eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|done].
        * exists a, l'. split_and!; [done|done|]. rewrite tconcl_rs.
          eapply ExpPrem_rs; [exact Hp|apply rs_eqA|apply rs_eqO].
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : pos_region (loc_pos l) ∉ Q).
      { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names]. set_solver. }
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl rs_al ac_A ac_N ac_U].
      apply adequacy_Data. split_and!.
      + simpl in Hr |- *.
        destruct Hr as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17 & D18 & D19 & D20).
        split_and!; try done.
        * intros Hp. destruct (D14 Hp) as (a & ? & Ho). exists a. split; [done|]. unfold ObsAt. by apply Observe_drop.
        * intros Hp. destruct (D15 Hp) as (a & ? & Ho & ?). exists a. split_and!; [done| |done].
          unfold ObsAt. by apply Observe_drop.
        * rewrite a_desc_drop by done. by apply opt_rel_drop.
      + by rewrite length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk as <-. destruct (Hks i v k0 Hvi Hk0) as (Hv0 & H1 & H2).
        assert (Hsub : QAvoids Q (expr_names (EVal v))).
        { eapply QAvoids_sub; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. apply elem_of_app. right.
          eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|done]. }
        split_and!.
        * apply (IHk i k0 Hk0 Hv0). destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). by eapply SubjAvoid_ExpPrem.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply SubjAvoid_ExpPrem.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. rewrite tconcl_rs.
          eapply ExpPrem_rs; [exact Hp|apply rs_eqA|apply rs_eqO].
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. rewrite tconcl_rs.
          eapply ExpPrem_rs; [exact Hp|apply rs_eqA|apply rs_eqO].
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl].
      apply adequacy_Let. exists (rs_tree Q k0), (rs_tree Q k1). split_and!.
      + done.
      + apply (IHk 0 k0 eq_refl Hv0). eapply SubjAvoid_ExpPrem; [exact H0|]. eapply QAvoids_sub; [exact HJ|].
        intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
      + apply (IHk 1 k1 eq_refl Hv1). eapply SubjAvoid_ExpPrem; [exact H1|]. eapply QAvoids_sub; [exact HJ|].
        intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
      + rewrite tconcl_rs. eapply ExpPrem_rs; [exact H0|apply rs_eqA|apply rs_eqO].
      + rewrite tconcl_rs. eapply ExpPrem_rs; [exact H1|apply rs_eqA|apply rs_eqO].
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl].
      apply adequacy_Pattern. split.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
        intros i b Hb. by apply FreshCtx_rs, (H2 i b).
      + exists (rs_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rs. eapply ExpPrem_rs; [exact Hp|apply rs_eqA|apply rs_eqO].
    - (* T-Case *)
      destruct Hs as (s0 & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hks). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl].
      apply adequacy_Case. split_and!.
      + exact Hr.
      + by rewrite length_fmap.
      + exists (rs_tree Q k0). split_and!.
        * by rewrite list_lookup_fmap, Hk0.
        * apply (IHk 0 k0 Hk0 Hv0). eapply SubjAvoid_ExpPrem; [exact Hp0|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rs. eapply ExpPrem_rs; [exact Hp0|apply rs_eqA|apply rs_eqO].
      + intros i p k Hpi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! S i) as [k1|] eqn:Hk1; [|done].
        injection Hk as <-. destruct (Hks i p k1 Hpi Hk1) as (Hv1 & Hp1). split.
        * apply (IHk _ k1 Hk1 Hv1). eapply SubjAvoid_PatPrem; [exact Hp1|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p).
          split; [done|]. apply elem_of_list_In, in_map_iff. exists p. split; [done|].
          apply elem_of_list_In. by eapply elem_of_list_lookup_2.
        * rewrite tconcl_rs. eapply PatPrem_rs; [exact Hp1|apply rs_eqA|apply rs_eqO].
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : R ∉ Q).
      { intros HRQ. apply (HJ R HRQ). cbn [expr_names locexpr_names]. set_solver. }
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl rs_al ac_A ac_N ac_U].
      apply adequacy_Start. split.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
        * unfold ObsAt in *. simpl in *. by apply Observe_drop.
        * change (MkAlCtx (a_drop Q A) N U) with (rs_al Q (MkAlCtx A N U)). by apply FreshCtx_rs.
      + exists (rs_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rs. eapply ExpPrem_rs; [exact Hp| |apply rs_eqO].
          intros A0 HA0. rewrite a_start_drop by done. by apply opt_rel_drop.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : pos_region (loc_pos l) ∉ Q).
      { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver. }
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl rs_al ac_A ac_N ac_U].
      apply adequacy_Tags. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). split_and!; try done.
        * unfold ObsAt in *. by apply Observe_drop.
        * change (MkAlCtx (a_drop Q A) N U) with (rs_al Q (MkAlCtx A N U)). by apply FreshCtx_rs.
      + exists (rs_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rs. eapply ExpPrem_rs; [exact Hp| |apply rs_eqO].
          intros A0 HA0. rewrite a_desc_drop by done. by apply opt_rel_drop.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : pos_region (loc_pos l) ∉ Q).
      { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver. }
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl rs_al ac_A ac_N ac_U].
      apply adequacy_Field. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!; try done.
        * unfold ObsAt in *. by apply Observe_drop.
        * change (MkAlCtx (a_drop Q A) N U) with (rs_al Q (MkAlCtx A N U)). by apply FreshCtx_rs.
      + exists (rs_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rs. eapply ExpPrem_rs; [exact Hp| |apply rs_eqO].
          intros A0 HA0. rewrite a_point_drop by done. by apply opt_rel_drop.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : pos_region (loc_pos l) ∉ Q).
      { eapply QAvoids_loc; [exact HJ|]. intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver. }
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl rs_al ac_A ac_N ac_U].
      apply adequacy_After. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!; try done.
        * unfold ObsAt in *. by apply Observe_drop.
        * change (MkAlCtx (a_drop Q A) N U) with (rs_al Q (MkAlCtx A N U)). by apply FreshCtx_rs.
      + exists (rs_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. set_solver.
        * rewrite tconcl_rs. eapply ExpPrem_rs; [exact Hp| |apply rs_eqO].
          intros A0 HA0. rewrite a_desc_drop by done. by apply opt_rel_drop.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp). cbn [SubjAvoid tconcl rlabel lconcl ej_e pj_pat] in HJ.
      assert (HR : R ∉ Q).
      { intros HRQ. apply (HJ R HRQ). cbn [expr_names]. by left. }
      unfold rs_lab. cbn [rs_rule rs_judg lrule lconcl rs_al ac_A ac_N ac_U].
      apply adequacy_LetRegion. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7). split_and!; try done.
        * change (MkAlCtx (a_drop Q A) N U) with (rs_al Q (MkAlCtx A N U)). by apply FreshCtx_rs.
        * unfold a_remove in *. rewrite <-a_drop_delete. by apply AEnvEq_drop.
      + exists (rs_tree Q k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply SubjAvoid_ExpPrem; [exact Hp|]. eapply QAvoids_sub; [exact HJ|].
          intros n Hn. cbn [expr_names pat_names locexpr_names]. by right.
        * rewrite tconcl_rs. eapply ExpPrem_rs; [exact Hp| |].
          -- intros A0 HA0. rewrite a_insert_drop by done. by apply opt_rel_drop.
          -- intros O (HO1 & HO2 & HO3). unfold rs_al. simpl. split_and!; [by apply AEnvEq_drop|done|done].
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End valid.

(** ** Inertness of a region at a judgment (def:inert-restriction, items
    inert:unstarted and inert:absent) *)

(** An entry of [C] avoids [R] at its key and at its recorded argument: the
    bare region of [start], the predecessor of [advanceTags], [after] and
    [advanceField]. An [advanceField] entry's located-type location is its
    annotation; it is not asked. *)
Definition CEntryAvoids (R : Region) (k : Loc) (le : LocExpr) : Prop :=
  pos_region (loc_pos k) ≠ R ∧
  match le with
  | LStart R' _ => R' ≠ R
  | LAdvTags l' _ => pos_region (loc_pos l') ≠ R
  | LAfter t' => pos_region (loc_pos (lty_loc t')) ≠ R
  | LAdvField l' _ _ _ => pos_region (loc_pos l') ≠ R
  end.

Definition LocsAvoid (R : Region) (X : LocSet) : Prop := ∀ l, l ∈ X → pos_region (loc_pos l) ≠ R.

(** [R] occurs in none of [Γ] (its located types), [Σ], and at no key and
    no recorded argument of [C]. *)
Definition CtxInert (R : Region) (G : TyCtx) : Prop :=
  (∀ x s, tc_G G !! x = Some s → pos_region (loc_pos (lty_loc s)) ≠ R) ∧
  LocsAvoid R (tc_S G) ∧
  (∀ k le, tc_C G !! k = Some le → CEntryAvoids R k le).

(** [A(R) = φ], the value the map holds at the key, and [R] in neither
    [N] nor [U]. *)
Definition AlInert (R : Region) (Ω : AlCtx) : Prop :=
  ac_A Ω !! R = Some Unstarted ∧ LocsAvoid R (ac_N Ω) ∧ LocsAvoid R (ac_U Ω).

(** Items inert:unstarted and inert:absent at an expression or clause
    judgment: the input allocation context, the subject, the typing
    context, the located type. *)
Definition InertJ (R : Region) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ G Ω e t _) => AlInert R Ω ∧ NRegion R ∉ expr_names e ∧ CtxInert R G ∧ pos_region (loc_pos (lty_loc t)) ≠ R
  | JPat (MkPJ _ _ G Ω p t _) => AlInert R Ω ∧ NRegion R ∉ pat_names p ∧ CtxInert R G ∧ pos_region (loc_pos (lty_loc t)) ≠ R
  | _ => False
  end.

(** The same readings at the outputs. *)
Definition OutInert (R : Region) (J : Judg) : Prop :=
  match J with JExp j => AlInert R (ej_out j) | JPat j => AlInert R (pj_out j) | _ => False end.

Lemma InertJ_subj Q J : (∀ R, R ∈ Q → InertJ R J) → (∃ j, J = JExp j) → SubjAvoid Q J.
Proof. intros H [[Θ G Ω e t Ω'] ->] R HR. by destruct (H R HR) as (_ & He & _). Qed.

Lemma AlInert_eq R O1 O2 : AlCtxEq O1 O2 → AlInert R O1 → AlInert R O2.
Proof.
  intros (HA & HN & HU) (H1 & H2 & H3). split_and!; [exact (proj1 (AEnvEq_unstarted _ _ R HA) H1)| |].
  - by rewrite <-HN. - by rewrite <-HU.
Qed.

Lemma reg_ne_of_names R l (ns : list Name) : NRegion R ∉ ns → NRegion (pos_region (loc_pos l)) ∈ ns → pos_region (loc_pos l) ≠ R.
Proof. intros H Hin Heq. rewrite Heq in Hin. contradiction. Qed.

Lemma loc_region_names l : NRegion (pos_region (loc_pos l)) ∈ loc_names l.
Proof. destruct l as [a [R π]]. unfold loc_names, pos_names. simpl. set_solver. Qed.

Lemma rs_unst_insert R A A1 R' s : AEnvEq A1 (<[R' := s]> A) → R' ≠ R → A !! R = Some Unstarted → A1 !! R = Some Unstarted.
Proof. intros H Hne HA. apply (proj2 (AEnvEq_unstarted _ _ R H)). by rewrite lookup_insert_ne. Qed.

Section unst.
  Context (DD : Decls) (Θ : Theta) (R : Region).

  Lemma rs_unst_start A R' L A1 : opt_rel AEnvEq (a_start DD Θ A R' L) (Some A1) → R' ≠ R →
    A !! R = Some Unstarted → A1 !! R = Some Unstarted.
  Proof.
    destruct (a_start DD Θ A R' L) eqn:E; [|done]. simpl. apply a_start_Some in E as (τR & _ & ->).
    intros H. eapply rs_unst_insert. by symmetry.
  Qed.

  Lemma rs_unst_desc A R' π L A1 : opt_rel AEnvEq (a_desc DD Θ A R' π L) (Some A1) → R' ≠ R →
    A !! R = Some Unstarted → A1 !! R = Some Unstarted.
  Proof.
    destruct (a_desc DD Θ A R' π L) eqn:E; [|done]. simpl. apply a_desc_Some in E as (τR & f & _ & _ & _ & ->).
    intros H. eapply rs_unst_insert. by symmetry.
  Qed.

  Lemma rs_unst_point A R' π L A1 : opt_rel AEnvEq (a_point DD Θ A R' π L) (Some A1) → R' ≠ R →
    A !! R = Some Unstarted → A1 !! R = Some Unstarted.
  Proof.
    destruct (a_point DD Θ A R' π L) eqn:E; [|done]. simpl. apply a_point_Some in E as (τR & f & _ & _ & _ & ->).
    intros H. eapply rs_unst_insert. by symmetry.
  Qed.
End unst.

Lemma bind_vars_lookup Γ bs x s : bind_vars Γ bs !! x = Some s → Γ !! x = Some s ∨ ∃ b, b ∈ bs ∧ b.2 = s.
Proof.
  unfold bind_vars. revert Γ. induction bs as [|b bs IH]; intros Γ H; simpl in H; [by left|].
  destruct (IH _ H) as [Hx|(b' & Hb' & <-)]; [|right; exists b'; split; [by right|done]].
  apply lookup_insert_Some in Hx as [[<- <-]|[_ Hx]]; [right; exists b; split; [by left|done]|by left].
Qed.

(** The scrutinee premise of T-Case: a variable of [Γ] or a location value
    of the subject. *)
Lemma val_premise_loc DD FD k Θ G Ω v s Ω' :
  TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal v) s Ω') →
  (∃ x, v = VVar x ∧ tc_G G !! x = Some s) ∨ (∃ l, v = VLoc l ∧ lty_loc s = l).
Proof.
  destruct k as [[r J] ks]. unfold tconcl. simpl. intros Hv ->. destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
  destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
  - apply adequacy_Var in Hv as [Hr _]. destruct v as [x|l]; simpl in Hr; [|done]. left. exists x.
    by destruct Hr as (? & _).
  - apply adequacy_ConcLoc in Hv as [Hr _]. destruct v as [x|l]; simpl in Hr; [done|]. right. exists l.
    by destruct Hr as (? & _).
Qed.

Section inert.
  Context {DD : Decls} {FD : list FunDecl} (R : Region).

  Lemma inert_exp_child Θ PG PA PN PU e t PO c :
    ExpPrem Θ PG PA PN PU e t PO c →
    (∀ G, PG G → CtxInert R G) → (∀ A, PA A → A !! R = Some Unstarted) → (∀ N, PN N → LocsAvoid R N) →
    (∀ U, PU U → LocsAvoid R U) → NRegion R ∉ expr_names e → pos_region (loc_pos (lty_loc t)) ≠ R →
    (InertJ R c ∧ judg_theta c = Θ) ∧ (OutInert R c → ∃ O, PO O ∧ AlInert R O).
  Proof.
    intros (G & A & N & U & O & -> & HG & HA & HN & HU & HO)%ExpPrem_inv H1 H2 H3 H4 H5 H6.
    split; [split; [|done]|intros Ho; by exists O]. cbn [InertJ]. split_and!; [unfold AlInert; simpl; split_and!; auto|auto..].
  Qed.

  Lemma inert_pat_child Θ s PG PA PN PU p t PO c :
    PatPrem Θ s PG PA PN PU p t PO c →
    (∀ G, PG G → CtxInert R G) → (∀ A, PA A → A !! R = Some Unstarted) → (∀ N, PN N → LocsAvoid R N) →
    (∀ U, PU U → LocsAvoid R U) → NRegion R ∉ pat_names p → pos_region (loc_pos (lty_loc t)) ≠ R →
    (InertJ R c ∧ judg_theta c = Θ) ∧ (OutInert R c → ∃ O, PO O ∧ AlInert R O).
  Proof.
    intros (G & A & N & U & O & -> & HG & HA & HN & HU & HO)%PatPrem_inv H1 H2 H3 H4 H5 H6.
    split; [split; [|done]|intros Ho; by exists O]. cbn [InertJ]. split_and!; [unfold AlInert; simpl; split_and!; auto|auto..].
  Qed.

  Lemma CtxInert_loc Γ Σ C l le : CtxInert R (MkTyCtx Γ Σ C) → CEntryAvoids R l le → CtxInert R (MkTyCtx Γ Σ (<[l := le]> C)).
  Proof.
    intros (HΓ & HΣ & HC) Hle. split_and!; [done|done|]. simpl. intros k le' Hk.
    apply lookup_insert_Some in Hk as [[<- <-]|[_ Hk]]; [done|by apply HC].
  Qed.

  Lemma theta_at c Θ (P : Prop) : P ∧ judg_theta c = Θ → P ∧ judg_theta c !! R = Θ !! R.
  Proof. by intros [? ->]. Qed.

  (** Inertness at a judgment holds at every premise, at the same [Θ(R)],
      and at the outputs, in a valid clause-complete derivation. *)
  Theorem inert_step t :
    TValid DD FD t → ClauseComplete t → InertJ R (tconcl t) →
    OutInert R (tconcl t) ∧
    ∀ k, k ∈ rkids t → InertJ R (tconcl k) ∧ judg_theta (tconcl k) !! R = judg_theta (tconcl t) !! R.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc HI.
    assert (IHk : ∀ k, k ∈ ks → InertJ R (tconcl k) → OutInert R (tconcl k)).
    { pose proof Hv as Hv'. rewrite TValid_node in Hv'. pose proof Hcc as Hcc'. apply ClauseComplete_node in Hcc' as [_ Hcck].
      intros k Hk. rewrite Forall_forall in IH, Hcck. destruct Hv' as [_ Hall]. rewrite Forall_forall in Hall.
      intros Hi. by apply (IH k Hk (Hall k Hk) (Hcck k Hk) Hi). }
    assert (Hccr : ∀ n, case_clauses lab = Some n → 1 ≤ n) by (apply ClauseComplete_node in Hcc; apply Hcc).
    cbn [rkids]. unfold tconcl in HI |- *. cbn [rlabel] in HI |- *.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_Var in Hv as [Hr ->]. cbn [lconcl] in HI |- *.
      destruct e as [[z|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & HΩ).
      split; [|by intros k ?%elem_of_nil]. destruct HI as (HA & _). simpl. eapply AlInert_eq; [|exact HA]. by symmetry.
    - (* T-Concrete-Loc *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr ->]. cbn [lconcl] in HI |- *.
      destruct e as [[z|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & HΩ).
      split; [|by intros k ?%elem_of_nil]. destruct HI as (HA & _). simpl. eapply AlInert_eq; [|exact HA]. by symmetry.
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & HG & Ht). simpl in Hr.
      destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
      split.
      + simpl. split_and!.
        * exact (proj2 (AEnvEq_unstarted _ _ R R13) HA).
        * intros x Hx. apply R14 in Hx as [Hx _]. by apply HN.
        * rewrite R15. intros x [Hx| ->%elem_of_singleton]%elem_of_union; [by apply HU|done].
      + intros k Hk. apply elem_of_list_lookup_1 in Hk as [i Hk].
        destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hks i v k Hvi Hk) as (_ & a & l' & _ & Hl' & Hp).
        refine (theta_at _ _ _ (proj1 (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp _ _ _ _ _ _))).
        * by intros G <-.
        * intros A0 HA0. exact (proj1 (AEnvEq_unstarted _ _ R HA0) HA).
        * by intros ? <-.
        * by intros ? <-.
        * intros Hin. apply He. cbn [expr_names]. apply elem_of_cons. right. apply elem_of_app. right.
          eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|done].
        * simpl. eapply reg_ne_of_names; [exact He|]. cbn [expr_names]. apply elem_of_cons. right.
          apply elem_of_app. left. eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|apply loc_region_names].
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & HG & Ht).
      assert (Hl : pos_region (loc_pos l) ≠ R).
      { eapply reg_ne_of_names; [exact He|]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_names. }
      unfold Rule_Data in Hr. simpl in Hr.
      destruct Hr as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17 & D18 & D19 & D20).
      split.
      + simpl. split_and!.
        * by eapply rs_unst_desc.
        * intros x Hx. apply D19 in Hx as [Hx _]. by apply HN.
        * intros x Hx. apply D20 in Hx as [[Hx _]| ->]; [by apply HU|done].
      + intros k Hk. apply elem_of_list_lookup_1 in Hk as [i Hk].
        destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hks i v k Hvi Hk) as (_ & H1 & H2).
        assert (Hv0 : NRegion R ∉ expr_names (EVal v)).
        { intros Hin. apply He. cbn [expr_names]. apply elem_of_app. right.
          eapply elem_of_mjoin_fmap_r; [by eapply elem_of_list_lookup_2|done]. }
        destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
        * destruct (H1 Hi) as (τj & _ & Hp).
          refine (theta_at _ _ _ (proj1 (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp _ _ _ _ Hv0 _))).
          -- by intros G <-.
          -- intros A0 HA0. exact (proj1 (AEnvEq_unstarted _ _ R HA0) HA).
          -- by intros ? <-.
          -- by intros ? <-.
          -- done.
        * destruct (H2 ltac:(lia)) as (a & _ & Hp).
          refine (theta_at _ _ _ (proj1 (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp _ _ _ _ Hv0 _))).
          -- by intros G <-.
          -- intros A0 HA0. exact (proj1 (AEnvEq_unstarted _ _ R HA0) HA).
          -- by intros ? <-.
          -- by intros ? <-.
          -- done.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & [A N U] & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & (HΓ & HΣ & HC) & Ht).
      assert (Ht1 : pos_region (loc_pos (lty_loc t1)) ≠ R).
      { eapply reg_ne_of_names; [exact He|]. cbn [expr_names]. apply elem_of_cons. right. apply elem_of_app. left.
        apply loc_region_names. }
      destruct (inert_exp_child Θ _ _ _ _ _ _ _ _ H0) as [[Hi0 Hθ0] Ho0].
      { intros G <-. split_and!; done. }
      { intros A0 HA0. exact (proj1 (AEnvEq_unstarted _ _ R HA0) HA). }
      { by intros ? <-. }
      { by intros ? <-. }
      { intros Hin. apply He. cbn [expr_names]. set_solver. }
      { done. }
      destruct (Ho0 (IHk k0 ltac:(left) Hi0)) as (O0 & HO0 & (HmA & HmN & HmU)).
      destruct HO0 as (HOA & HON & HOU).
      destruct (inert_exp_child Θ _ _ _ _ _ _ _ _ H1) as [[Hi1 Hθ1] Ho1].
      { intros G <-. split_and!; simpl.
        - intros y s Hy. apply lookup_insert_Some in Hy as [[_ <-]|[_ Hy]]; [done|by apply (HΓ y)].
        - intros l [Hl| ->%elem_of_singleton]%elem_of_union; [by apply HΣ|done].
        - exact HC. }
      { intros A0 HA0. apply (proj1 (AEnvEq_unstarted _ _ R HA0)). exact (proj2 (AEnvEq_unstarted _ _ R HOA) HmA). }
      { intros ? <-. by rewrite HON. }
      { intros ? <-. by rewrite HOU. }
      { intros Hin. apply He. cbn [expr_names]. set_solver. }
      { done. }
      destruct (Ho1 (IHk k1 ltac:(right; left) Hi1)) as (O1 & HO1 & HI1).
      split; [simpl; eapply AlInert_eq; [symmetry; exact HO1|exact HI1]|].
      intros k Hk. apply elem_of_cons in Hk as [->|Hk]; [split; [done|unfold tconcl in Hθ0; by rewrite Hθ0]|].
      apply elem_of_list_singleton in Hk as ->. split; [done|unfold tconcl in Hθ1; by rewrite Hθ1].
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & [A N U] & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & (HΓ & HΣ & HC) & Ht).
      assert (Hb : ∀ b, b ∈ bs → pos_region (loc_pos (lty_loc b.2)) ≠ R).
      { intros b Hb. eapply reg_ne_of_names; [exact He|]. cbn [pat_names]. apply elem_of_app. left.
        eapply elem_of_mjoin_fmap_r; [exact Hb|]. apply elem_of_cons. right. apply loc_region_names. }
      destruct (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp) as [[Hi Hθ] Ho].
      { intros G <-. split_and!; simpl.
        - intros y s Hy. apply bind_vars_lookup in Hy as [Hy|(b & Hb' & <-)]; [by apply (HΓ y)|by apply Hb].
        - unfold bind_locs. intros l [Hl|Hl]%elem_of_union; [by apply HΣ|].
          apply elem_of_list_to_set, elem_of_list_fmap in Hl as (b & -> & Hb'). by apply Hb.
        - exact HC. }
      { intros A0 HA0. exact (proj1 (AEnvEq_unstarted _ _ R HA0) HA). }
      { by intros ? <-. }
      { by intros ? <-. }
      { intros Hin. apply He. cbn [pat_names]. set_solver. }
      { done. }
      destruct (Ho (IHk k ltac:(left) Hi)) as (O & HO & HIo).
      split; [simpl; eapply AlInert_eq; [symmetry; exact HO|exact HIo]|].
      intros k' Hk'. apply elem_of_list_singleton in Hk' as ->. split; [done|unfold tconcl in Hθ; by rewrite Hθ].
    - (* T-Case *)
      destruct Hs as (s0 & Θ & [Γ Σ C] & [A N U] & v & pats & t & Ω' & ->).
      specialize (Hccr (length pats) eq_refl).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hks). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & HG & Ht).
      assert (Hs0 : pos_region (loc_pos (lty_loc s0)) ≠ R).
      { apply ExpPrem_inv in Hp0 as Hp0'. destruct Hp0' as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
        destruct (val_premise_loc DD FD k0 _ _ _ _ _ _ Hv0 Hc0) as [(z & -> & Hz)|(l & -> & Hl)].
        - by apply (proj1 HG z).
        - rewrite Hl. eapply reg_ne_of_names; [exact He|]. cbn [expr_names val_names]. apply elem_of_app. left.
          apply loc_region_names. }
      assert (Hpi : ∀ i p k, pats !! i = Some p → ks !! S i = Some k →
                 (InertJ R (tconcl k) ∧ judg_theta (tconcl k) = Θ) ∧
                 (OutInert R (tconcl k) → ∃ O, AlCtxEq Ω' O ∧ AlInert R O)).
      { intros i p k Hp Hk. destruct (Hks i p k Hp Hk) as (_ & Hpp).
        apply (inert_pat_child Θ _ _ _ _ _ _ _ _ _ Hpp).
        - by intros G <-.
        - intros A0 HA0. exact (proj1 (AEnvEq_unstarted _ _ R HA0) HA).
        - by intros ? <-.
        - by intros ? <-.
        - intros Hin. apply He. cbn [expr_names]. apply elem_of_app. right. apply elem_of_list_join.
          exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map_iff. exists p. split; [done|].
          apply elem_of_list_In. by eapply elem_of_list_lookup_2.
        - done. }
      split.
      + destruct pats as [|p0 pats]; [simpl in Hccr; lia|].
        destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [rewrite Hlen; simpl; lia|].
        destruct (Hpi 0 p0 k eq_refl Hk) as [[Hik _] Hok].
        destruct (Hok (IHk k ltac:(by eapply elem_of_list_lookup_2) Hik)) as (O & HO & HIo).
        simpl. eapply AlInert_eq; [symmetry; exact HO|exact HIo].
      + intros k Hk. apply elem_of_list_lookup_1 in Hk as [[|i] Hk].
        * rewrite Hk0 in Hk. injection Hk as <-.
          destruct (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp0) as [[Hi0 Hθ0] _]; [..|split; [exact Hi0|unfold tconcl in Hθ0; by rewrite Hθ0]].
          -- by intros G <-.
          -- intros A0 HA0. exact (proj1 (AEnvEq_unstarted _ _ R HA0) HA).
          -- by intros ? <-.
          -- by intros ? <-.
          -- intros Hin. apply He. cbn [expr_names]. apply elem_of_app. by left.
          -- done.
        * destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; rewrite Hlen in Hk; simpl in Hk; lia|].
          destruct (Hpi i p k Hp Hk) as [[Hik Hθk] _]. split; [done|unfold tconcl in Hθk; by rewrite Hθk].
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R0 & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & HG & Ht).
      assert (HR0 : R0 ≠ R) by (intros ->; apply He; cbn [expr_names locexpr_names]; set_solver).
      assert (Hl : pos_region (loc_pos l) ≠ R).
      { eapply reg_ne_of_names; [exact He|]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_names. }
      destruct (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp) as [[Hi Hθ] Ho].
      { intros G <-. apply CtxInert_loc; [done|]. by split. }
      { intros A0 HA0. by eapply rs_unst_start. }
      { intros N0 HN0 x Hx. apply HN0 in Hx as [Hx|(π & _ & ->)]; [by apply HN|done]. }
      { by intros ? <-. }
      { intros Hin. apply He. cbn [expr_names]. set_solver. }
      { done. }
      destruct (Ho (IHk k ltac:(left) Hi)) as (O & HO & HIo).
      split; [simpl; eapply AlInert_eq; [symmetry; exact HO|exact HIo]|].
      intros k' Hk'. apply elem_of_list_singleton in Hk' as ->. split; [done|unfold tconcl in Hθ; by rewrite Hθ].
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & HG & Ht).
      assert (Hl : pos_region (loc_pos l) ≠ R).
      { eapply reg_ne_of_names; [exact He|]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_names. }
      destruct Hr as (H1 & _).
      destruct (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp) as [[Hi Hθ] Ho].
      { intros G <-. apply CtxInert_loc; [done|]. split; [done|]. simpl. by rewrite H1. }
      { intros A0 HA0. by eapply rs_unst_desc. }
      { intros N0 HN0 x Hx. apply HN0 in Hx as [[Hx|(q & _ & ->)] _]; [by apply HN|done]. }
      { by intros ? <-. }
      { intros Hin. apply He. cbn [expr_names]. set_solver. }
      { done. }
      destruct (Ho (IHk k ltac:(left) Hi)) as (O & HO & HIo).
      split; [simpl; eapply AlInert_eq; [symmetry; exact HO|exact HIo]|].
      intros k' Hk'. apply elem_of_list_singleton in Hk' as ->. split; [done|unfold tconcl in Hθ; by rewrite Hθ].
    - (* T-LetLoc-Advance-Field: the entry's annotation [t0] is not asked *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & HG & Ht).
      assert (Hl : pos_region (loc_pos l) ≠ R).
      { eapply reg_ne_of_names; [exact He|]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_names. }
      destruct Hr as (H1 & _).
      destruct (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp) as [[Hi Hθ] Ho].
      { intros G <-. apply CtxInert_loc; [done|]. split; [done|]. simpl. by rewrite H1. }
      { intros A0 HA0. by eapply rs_unst_point. }
      { intros ? <- x [Hx| ->%elem_of_singleton]%elem_of_union; [by apply HN|done]. }
      { by intros ? <-. }
      { intros Hin. apply He. cbn [expr_names]. set_solver. }
      { done. }
      destruct (Ho (IHk k ltac:(left) Hi)) as (O & HO & HIo).
      split; [simpl; eapply AlInert_eq; [symmetry; exact HO|exact HIo]|].
      intros k' Hk'. apply elem_of_list_singleton in Hk' as ->. split; [done|unfold tconcl in Hθ; by rewrite Hθ].
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & HG & Ht).
      assert (Hl : pos_region (loc_pos l) ≠ R).
      { eapply reg_ne_of_names; [exact He|]. cbn [expr_names]. apply elem_of_app. left. apply loc_region_names. }
      destruct Hr as (H1 & _).
      destruct (inert_exp_child Θ _ _ _ _ _ _ _ _ Hp) as [[Hi Hθ] Ho].
      { intros G <-. apply CtxInert_loc; [done|]. split; [done|]. simpl. by rewrite H1. }
      { intros A0 HA0. by eapply rs_unst_desc. }
      { intros N0 HN0 x Hx. apply HN0 in Hx as [Hx|(q & _ & ->)]; [by apply HN|done]. }
      { by intros ? <-. }
      { intros Hin. apply He. cbn [expr_names]. set_solver. }
      { done. }
      destruct (Ho (IHk k ltac:(left) Hi)) as (O & HO & HIo).
      split; [simpl; eapply AlInert_eq; [symmetry; exact HO|exact HIo]|].
      intros k' Hk'. apply elem_of_list_singleton in Hk' as ->. split; [done|unfold tconcl in Hθ; by rewrite Hθ].
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R0 & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp). cbn [lconcl] in HI |- *.
      destruct HI as ((HA & HN & HU) & He & HG & Ht).
      assert (HR0 : R0 ≠ R) by (intros ->; apply He; cbn [expr_names]; by left).
      simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & H6 & H7).
      destruct (inert_exp_child (<[R0 := τa]> Θ) _ _ _ _ _ _ _ _ Hp) as [[Hi Hθ] Ho].
      { by intros ? <-. }
      { intros A0 HA0. apply insert_cases in HA0 as [_ HA0]. by eapply rs_unst_insert. }
      { by intros ? <-. }
      { by intros ? <-. }
      { intros Hin. apply He. cbn [expr_names]. by right. }
      { done. }
      destruct (Ho (IHk k ltac:(left) Hi)) as (O & (HOA & HON & HOU) & (HoA & HoN & HoU)).
      split.
      + simpl. split_and!.
        * apply (proj2 (AEnvEq_unstarted _ _ R H6)). unfold a_remove. rewrite lookup_delete_ne by done.
          exact (proj1 (AEnvEq_unstarted _ _ R HOA) HoA).
        * rewrite <-HON. done.
        * rewrite H7. intros x [_ Hx]%elem_of_filter. rewrite <-HOU in Hx. by apply HoU.
      + intros k' Hk'. apply elem_of_list_singleton in Hk' as ->. split; [done|]. unfold tconcl in Hθ. rewrite Hθ.
        by rewrite lookup_insert_ne.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L & Θ & P & t & Ω' & ->). done.
  Qed.

  (** Every node of a valid clause-complete derivation is inert where its
      root is, at the root's [Θ(R)]. *)
  Theorem inert_nodes t p s :
    TValid DD FD t → ClauseComplete t → InertJ R (tconcl t) → subtree_at t p = Some s →
    InertJ R (tconcl s) ∧ judg_theta (tconcl s) !! R = judg_theta (tconcl t) !! R.
  Proof.
    revert t. induction p as [|i p IHp]; intros t Hv Hcc HI Hs; [simpl in Hs; injection Hs as <-; by split|].
    destruct t as [lab ks]. simpl in Hs. destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs.
    destruct (inert_step (RNode lab ks) Hv Hcc HI) as [_ Hkids].
    destruct (Hkids k ltac:(by eapply elem_of_list_lookup_2)) as [Hik Hθ].
    destruct (IHp k (TValid_child (DD := DD) (FD := FD) _ _ _ _ Hv Hk) (ClauseComplete_child _ _ _ _ Hcc Hk) Hik Hs)
      as [Hs' Hθ']. split; [done|]. by rewrite Hθ', Hθ.
  Qed.
End inert.

(** ** lem:strengthen-a *)

(** As the source states it: [R] inert at the judgment (its value at the key
    [φ], absent from the subject, [Γ], [Σ], [N], [U], the located type, and
    from every key and recorded argument of [C], an [advanceField]
    annotation not asked). The removal is the transformed tree; the proof
    uses only the subject's absence ([TValid_rs]). *)
Theorem lem_strengthen_a DD FD t Θ G A N U e τ A' N' U' R :
  Derives DD FD t (JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U'))) →
  InertJ R (JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U'))) →
  Derives DD FD (rs_tree {[R]} t) (JExp (MkEJ Θ G (MkAlCtx (a_remove A R) N U) e τ (MkAlCtx (a_remove A' R) N' U'))).
Proof.
  intros [Hv Hc] HI. split.
  - apply TValid_rs; [done|]. rewrite Hc. intros R' ->%elem_of_singleton. by destruct HI as (_ & He & _).
  - rewrite tconcl_rs, Hc. cbn [rs_judg]. unfold rs_al. cbn [ac_A ac_N ac_U]. by rewrite !a_drop_singleton.
Qed.

(** Removal only needs the subject's absence: the stronger form. *)
Theorem strengthen_subject DD FD t Θ G A N U e τ A' N' U' (Q : gset Region) :
  Derives DD FD t (JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U'))) → QAvoids Q (expr_names e) →
  Derives DD FD (rs_tree Q t) (JExp (MkEJ Θ G (MkAlCtx (a_drop Q A) N U) e τ (MkAlCtx (a_drop Q A') N' U'))).
Proof.
  intros [Hv Hc] He. split; [apply TValid_rs; [done|by rewrite Hc]|]. by rewrite tconcl_rs, Hc.
Qed.

(** ** def:inert-restriction *)

(** Item inert:unresolved: [M] resolves no [L^{R.π}], at any atom and any
    path, read at [Θ]. *)
Definition Unresolved (DD : Decls) (Θ : Theta) (M : MEnv) (R : Region) : Prop :=
  ∀ L π, ¬ MDef DD Θ M (MkLoc L (MkPos R π)).

Lemma Unresolved_theta DD Θ1 Θ2 M R : Θ1 !! R = Θ2 !! R → Unresolved DD Θ1 M R → Unresolved DD Θ2 M R.
Proof.
  intros HΘ H L π (c & π0 & π1 & τR & τ0 & c0 & HM & Hp & HR & HT & HP & Hc). apply (H L π).
  exists c, π0, π1, τR, τ0, c0. simpl in *. rewrite HΘ. done.
Qed.

(** [D] is the [Q]-restriction of [D₀] against [M]: [D₀] a valid
    expression derivation, every member of [Q] inert at its root judgment
    and unresolved by [M], and [D] the removal of [Q]'s keys from every
    allocation environment of [D₀], node by node. *)
Definition InertRestriction (DD : Decls) (FD : list FunDecl) (Q : gset Region) (M : MEnv) (D D0 : rtree TLabel) : Prop :=
  TValid DD FD D0 ∧ (∃ j, tconcl D0 = JExp j) ∧
  (∀ R, R ∈ Q → InertJ R (tconcl D0) ∧ Unresolved DD (judg_theta (tconcl D0)) M R) ∧
  rtree_rel LabelEq D (rs_tree Q D0).

(** The subject of a judgment. *)
Definition judg_subject (J : Judg) : option (Expr + Pat) :=
  match J with JExp j => Some (inl (ej_e j)) | JPat j => Some (inr (pj_pat j)) | _ => None end.

Lemma JudgEq_subject J1 J2 : JudgEq J1 J2 → judg_subject J1 = judg_subject J2.
Proof.
  destruct J1 as [[Θ1 G1 Ω1 e1 t1 O1]|[Θ1 s1 G1 Ω1 p1 t1 O1]|j1|j1],
    J2 as [[Θ2 G2 Ω2 e2 t2 O2]|[Θ2 s2 G2 Ω2 p2 t2 O2]|j2|j2]; simpl; try done.
  - intros (_ & _ & _ & He & _). simpl in He. by subst.
  - intros (_ & _ & _ & _ & Hp & _). simpl in Hp. by subst.
Qed.

Lemma judg_subject_rs Q J : judg_subject (rs_judg Q J) = judg_subject J.
Proof. by destruct J as [[]|[]|[]|[]]. Qed.

Section restriction.
  Context {DD : Decls} {FD : list FunDecl}.

  Theorem restriction_valid Q M D D0 : InertRestriction DD FD Q M D D0 → TValid DD FD D.
  Proof.
    intros (Hv & Hexp & HQ & Hrel). eapply TValid_proper; [symmetry; exact Hrel|].
    apply TValid_rs; [done|]. apply InertJ_subj; [|done]. intros R HR. by apply HQ.
  Qed.

  Theorem restriction_cc Q M D D0 : InertRestriction DD FD Q M D D0 → ClauseComplete D0 → ClauseComplete D.
  Proof.
    intros (_ & _ & _ & Hrel) Hcc. eapply ClauseComplete_proper; [symmetry; exact Hrel|].
    by apply ClauseComplete_rs.
  Qed.

  (** The root judgments. *)
  Theorem restriction_root Q M D D0 : InertRestriction DD FD Q M D D0 → JudgEq (tconcl D) (rs_judg Q (tconcl D0)).
  Proof. intros (_ & _ & _ & Hrel). rewrite <-tconcl_rs. by apply rtree_rel_label in Hrel as [_ ?]. Qed.

  (** The node correspondence: the same addresses; at each, the label of
      [D] is [D₀]'s with [Q]'s keys removed, environments pointwise. *)
  Theorem restriction_node Q M D D0 p :
    InertRestriction DD FD Q M D D0 →
    (IsNode D p ↔ IsNode D0 p) ∧
    ∀ lab0, label_at D0 p = Some lab0 → ∃ lab, label_at D p = Some lab ∧ LabelEq lab (rs_lab Q lab0).
  Proof.
    intros (_ & _ & _ & Hrel). split.
    - rewrite (rtree_rel_IsNode _ _ _ p Hrel). apply IsNode_tmap.
    - intros lab0 Hl0. assert (Hl : label_at (rs_tree Q D0) p = Some (rs_lab Q lab0)) by (by rewrite label_at_rs, Hl0).
      symmetry in Hrel. destruct (rtree_rel_label_at _ _ _ _ _ Hrel Hl) as (lab & Hlab & Heq).
      exists lab. split; [done|]. by symmetry.
  Qed.

  (** At an expression node: the same rule, [Θ], typing context, subject,
      located type, pending and consumable sets; the allocation
      environments are [D₀]'s less [Q]'s keys. *)
  Corollary restriction_node_exp Q M D D0 p r Θ G Ω e t Ω' :
    InertRestriction DD FD Q M D D0 → label_at D0 p = Some (MkTLabel r (JExp (MkEJ Θ G Ω e t Ω'))) →
    ∃ r' Ω1 Ω1', label_at D p = Some (MkTLabel r' (JExp (MkEJ Θ G Ω1 e t Ω1'))) ∧
      RuleEq r' (rs_rule Q r) ∧ rule_name r' = rule_name r ∧ AlCtxEq Ω1 (rs_al Q Ω) ∧ AlCtxEq Ω1' (rs_al Q Ω').
  Proof.
    intros Hr Hl. destruct (proj2 (restriction_node Q M D D0 p Hr) _ Hl) as ([r' J'] & Hl' & Hrr & HJ).
    simpl in Hrr, HJ. destruct J' as [[Θ1 G1 Ω1 e1 t1 Ω1']| | |]; try done.
    destruct HJ as (H1 & H2 & HΩ & H4 & H5 & HΩ'). cbn in H1, H2, H4, H5, HΩ, HΩ'. subst Θ1 G1 e1 t1.
    exists r', Ω1, Ω1'. split_and!; try done.
    by rewrite (RuleEq_name _ _ Hrr), rule_name_rs.
  Qed.

  (** ** lem:restriction-premise *)

  (** [D₀] clause-complete. At every address, the two nodes carry the same
      rule and the same subject; at every expression premise, [D]'s
      subderivation is the [Q]-restriction, against the same [M], of
      [D₀]'s. *)
  Theorem lem_restriction_premise Q M D D0 :
    InertRestriction DD FD Q M D D0 → ClauseComplete D0 →
    ∀ p s s0, subtree_at D p = Some s → subtree_at D0 p = Some s0 →
      rule_name (lrule (rlabel s)) = rule_name (lrule (rlabel s0)) ∧
      judg_subject (tconcl s) = judg_subject (tconcl s0) ∧
      ∀ i k k0, rkids s !! i = Some k → rkids s0 !! i = Some k0 → (∃ j, tconcl k0 = JExp j) →
        InertRestriction DD FD Q M k k0.
  Proof.
    intros Hr Hcc p s s0 Hs Hs0. pose proof Hr as (Hv & Hexp & HQ & Hrel).
    assert (Hrs : rtree_rel LabelEq s (rs_tree Q s0)).
    { destruct (rtree_rel_subtree _ _ _ p s Hrel Hs) as (v & Hv' & Hsv). rewrite subtree_at_rs, Hs0 in Hv'.
      by injection Hv' as <-. }
    split_and!.
    - apply rtree_rel_label in Hrs as [Hrr _]. destruct s0 as [[r J] ks]. simpl in *.
      by rewrite (RuleEq_name _ _ Hrr), rule_name_rs.
    - apply rtree_rel_label in Hrs as [_ HJ]. unfold tconcl. rewrite (JudgEq_subject _ _ HJ).
      destruct s0 as [lab0 ks0]. simpl. apply judg_subject_rs.
    - intros i k k0 Hk Hk0 Hexp0.
      assert (Hs0k : subtree_at D0 (p ++ [i]) = Some k0) by (rewrite subtree_at_app, Hs0; simpl; by rewrite Hk0).
      split_and!.
      + by eapply TValid_subtree.
      + done.
      + intros R HR. destruct (HQ R HR) as [HI Hu].
        destruct (inert_nodes R D0 _ _ Hv Hcc HI Hs0k) as [HIk Hθ]. split; [done|].
        by eapply Unresolved_theta; [symmetry; exact Hθ|].
      + destruct (rtree_rel_child _ _ _ i k Hrs Hk) as (v & Hv' & Hkv). destruct s0 as [lab0 ks0].
        simpl in Hv', Hk0. rewrite list_lookup_fmap, Hk0 in Hv'. by injection Hv' as <-.
  Qed.

  (** ** lem:restriction-compose *)

  Theorem lem_restriction_compose Q Q' M D0 D D' :
    InertRestriction DD FD Q M D D0 → InertRestriction DD FD Q' M D' D →
    Q ## Q' ∧ InertRestriction DD FD (Q ∪ Q') M D' D0.
  Proof.
    intros H1 H2. pose proof (restriction_root Q M D D0 H1) as Hroot.
    pose proof H1 as (Hv0 & Hexp0 & HQ0 & Hrel1). pose proof H2 as (Hv & _ & HQ & Hrel2).
    destruct Hexp0 as [[Θ G Ω e t Ω'] Hc0]. rewrite Hc0 in Hroot, HQ0.
    destruct (tconcl D) as [[Θ1 G1 Ω1 e1 t1 Ω1']| | |] eqn:Hc; try done.
    destruct Hroot as (H1' & H2' & HΩ & H4' & H5' & HΩ'). cbn in H1', H2', H4', H5', HΩ, HΩ'. subst Θ1 G1 e1 t1.
    assert (HA : ∀ R, R ∉ Q → ac_A Ω1 !! R = Some Unstarted ↔ ac_A Ω !! R = Some Unstarted).
    { intros R HR. rewrite (AEnvEq_unstarted _ _ R (proj1 HΩ)). unfold rs_al. simpl. by rewrite a_drop_out. }
    assert (Hdis : Q ## Q').
    { intros R HR HR'. destruct (HQ R HR') as [((HA1 & _) & _) _]. pose proof (proj1 (AEnvEq_unstarted _ _ R (proj1 HΩ)) HA1) as H.
      unfold rs_al in H. simpl in H. by rewrite a_drop_in in H. }
    split; [done|]. split_and!.
    - done.
    - by exists (MkEJ Θ G Ω e t Ω').
    - intros R [HR|HR']%elem_of_union.
      + rewrite Hc0. by apply HQ0.
      + assert (HRQ : R ∉ Q) by (intros HR; by apply (Hdis R)). rewrite Hc0.
        destruct (HQ R HR') as [((HA1 & HN1 & HU1) & He & HG & Ht) Hu]. split; [|done].
        destruct HΩ as (_ & HNe & HUe). unfold rs_al in HNe, HUe. simpl in HNe, HUe.
        assert (HAR : ac_A Ω !! R = Some Unstarted) by (by apply HA).
        assert (HNR : LocsAvoid R (ac_N Ω)) by (by rewrite <-HNe).
        assert (HUR : LocsAvoid R (ac_U Ω)) by (by rewrite <-HUe).
        exact (conj (conj HAR (conj HNR HUR)) (conj He (conj HG Ht))).
    - eapply rtree_rel_compose; [|exact Hrel2|]; [intros a b c Hab Hbc; by etrans|].
      rewrite <-rs_tree_comp. by apply rs_tree_proper.
  Qed.
End restriction.
