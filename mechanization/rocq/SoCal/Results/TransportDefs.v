(** * lem:transport: the contract

    The hypotheses and conclusion of lem:transport (allocation-environment
    and pending-location transport), read rule by rule off a derivation
    tree, and the facts about them that the induction in
    [SoCal.Results.Transport] uses.

    The pending-location extension [Δ_N] is restricted by premises of the
    derivation. Each restriction is a node-local predicate ([NodeSub],
    [NodeReq], [NodeOcc], [NodeAbs]), quantified over the nodes of the tree
    ([AtNode]): no finite support and no decidable occurrence is asked of
    them, and each node is read at its own [Θ]. They are the rules' own
    premises, as Rocq states them in [SoCal.Typing]:
    - restriction (1), [Subtracted]: the locations a rule subtracts from
      [N], whether or not [N] holds them there: T-LetLoc-Advance-Tags's
      chain-root members at another constructor's paths, read at
      [paths(typeAt(τ_R, π))]; T-DataConstructor's destination, its chain
      atoms at the destination and its other-constructor members;
      T-App's output family;
    - restriction (2), [Required]: the locations a premise positively
      requires in [N]: T-LetLoc-Advance-Tags's and
      T-LetLoc-Advance-Field's argument, T-DataConstructor's destination
      and chain locations (the [p = 0] disjunct's location is one of them),
      T-App's output. T-LetLoc-After's [π ≠ ε → ∃ L_x, L_x^ρ ∈ N] names no
      location; it is not counted. The restriction is not used: a premise
      that only asks a member to be present survives every superset;
    - restriction (3), [Occupied]: positions whose occupancy a premise
      constrains, whatever members stand there:
      T-LetLoc-Advance-Tags's [ρ.κπ'] at every [κπ' ∈ paths(typeAt(τ_R,
      π))], T-DataConstructor's proper descendants of its destination,
      T-LetLoc-After's proper descendants, T-App's positions strictly
      beneath its output;
    - restriction (5), [Absent]: the single location T-LetLoc-After's
      [l' ∉ N] premise names. Occupancy is restriction (3), a position;
      this is one location;
    - restriction (4), [DAvoid]: every member of [Δ_N] avoids the subject
      (def:avoids, [Avd]: no atom or region of it is bound by a [letloc],
      [letregion] or clause annotation of the subject).

    [Δ_N] is a [gset]: [N] is a finite set in this representation, so a
    union [N ∪ Δ_N] is one only at a finite [Δ_N]. The restriction sets
    themselves are predicates.

    Agreement ([Agree]) at a set of positions: both observations defined,
    and the same ([obs_at], compared as options; [φ] and a location alike).
    Avoidance ([TAvoid]): an entry [q ↦ A₁(q)] defined where [A] is
    undefined or different avoids the subject, position and value both
    read ([obs_names]); a region [A₁] keys and [A] does not avoids it, key
    alone (a key outside [dom Θ] shows at no position).

    The output relation ([TOut]): at [W(D)] the replacement output
    observes the original output, elsewhere the replacement input,
    undefinedness included.

    Structural correspondence ([TrLab]): the transported tree has the
    original's shape, and at each node the same rule tag but for T-Let's
    intermediate allocation environment and pending set and T-LetRegion's
    body output environment, and the same judgment but for its two
    allocation environments and two pending sets ([N ∪ Δ_N]); [Θ], the
    typing context, the subject, the located type and both consumable sets
    are unchanged. So the trace blocks, the rule names, the bound regions,
    clause-completeness and the roles are kept ([TrLab_keeps],
    [TrLab_cc], [TrLab_role]).

    Support lemmas:
    - [W_leaf], [W_prefix], [W_pattern], [W_letregion_iff], [W_let], [W_case]:
      [W] rule by rule (symbolic traces; nothing is flattened);
    - [MustAgree_defined]: every [MustAgree] position is observed at the
      input (no [⊢data] needed);
    - [AEnvEq_of_obs]: two environments of their sort with the same keys
      and the same observations are equal pointwise — the key equality is
      needed (a missing region and an unstarted one outside [dom Θ] observe
      alike), and so is [AOfSort] (an empty started family and an
      unstarted entry outside [dom Θ] observe alike; [Examples.Transport]);
    - [AFresh_transport]: freshness for [A] and avoidance give freshness for
      [A₁] at a binder of the subject. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Traces Results.Traces Effects Results.Effects Results.StoreWF
  Results.OutputAtoms Results.Weaken Results.TraceMap.

(** ** Constructive case analysis on a proposition, for a decidable goal *)

Lemma nn_lem (P : Prop) : ¬ ¬ (P ∨ ¬ P).
Proof. intros H. apply H. right. intros Hp. apply H. by left. Qed.

Lemma dec_by_cases (G P : Prop) `{Decision G} : (P → G) → (¬ P → G) → G.
Proof.
  intros H1 H2. destruct (decide G) as [Hg|Hg]; [done|]. exfalso.
  apply (nn_lem P). intros [Hp|Hp]; apply Hg; [by apply H1|by apply H2].
Qed.

(** ** The restriction sets, node by node *)

Section restrictions.
  Context (DD : Decls).

  (** Restriction (1): the locations the node's rule subtracts from [N]. *)
  Definition NodeSub (lab : TLabel) (x : Loc) : Prop :=
    match lrule lab, lconcl lab with
    | RTags _ L0, JExp j =>
        match ej_e j with
        | ELetLoc l (LAdvTags _ K) _ =>
            ∃ κ π', PathsAt DD (ej_theta j) (loc_pos l) (κ :: π') ∧ kcon κ ≠ K ∧
              x = MkLoc L0 (pos_extend (loc_pos l) (κ :: π'))
        | _ => False
        end
    | RData _ Ls _, JExp j =>
        match ej_e j with
        | EData K l _ =>
            x = l ∨ (∃ a, a ∈ Ls ∧ x = MkLoc a (loc_pos l)) ∨
            ∃ K' j' π', PathOf DD (lty_ty (ej_t j)) (MkKey K' j' :: π') ∧ K' ≠ K ∧
              x = MkLoc (loc_atom l) (pos_extend (loc_pos l) (MkKey K' j' :: π'))
        | _ => False
        end
    | RApp _ _ _, JExp j =>
        ∃ π'', PathOf DD (lty_ty (ej_t j)) π'' ∧
          x = MkLoc (loc_atom (lty_loc (ej_t j))) (pos_extend (loc_pos (lty_loc (ej_t j))) π'')
    | _, _ => False
    end.

  (** Restriction (2): the locations a premise of the node requires in [N]. *)
  Definition NodeReq (lab : TLabel) (x : Loc) : Prop :=
    match lrule lab, lconcl lab with
    | RTags _ _, JExp j => match ej_e j with ELetLoc _ (LAdvTags l' _) _ => x = l' | _ => False end
    | RField, JExp j => match ej_e j with ELetLoc _ (LAdvField l' _ _ _) _ => x = l' | _ => False end
    | RData _ Ls _, JExp j =>
        match ej_e j with EData _ l _ => x = l ∨ ∃ a, a ∈ Ls ∧ x = MkLoc a (loc_pos l) | _ => False end
    | RApp _ _ _, JExp j => x = lty_loc (ej_t j)
    | _, _ => False
    end.

  (** Restriction (3): the positions whose occupancy a premise of the node
      constrains. *)
  Definition NodeOcc (lab : TLabel) (q : Pos) : Prop :=
    match lrule lab, lconcl lab with
    | RTags _ _, JExp j =>
        match ej_e j with
        | ELetLoc l (LAdvTags _ _) _ =>
            ∃ κ π', PathsAt DD (ej_theta j) (loc_pos l) (κ :: π') ∧ q = pos_extend (loc_pos l) (κ :: π')
        | _ => False
        end
    | RAfter, JExp j =>
        match ej_e j with
        | ELetLoc l (LAfter _) _ =>
            ∃ πc, PathsAt DD (ej_theta j) (loc_pos l) πc ∧ πc ≠ [] ∧ q = pos_extend (loc_pos l) πc
        | _ => False
        end
    | RData _ _ _, JExp j =>
        match ej_e j with
        | EData _ l _ => ∃ π', PathOf DD (lty_ty (ej_t j)) π' ∧ π' ≠ [] ∧ q = pos_extend (loc_pos l) π'
        | _ => False
        end
    | RApp _ _ _, JExp j =>
        ∃ πc, PathOf DD (lty_ty (ej_t j)) πc ∧ πc ≠ [] ∧ q = pos_extend (loc_pos (lty_loc (ej_t j))) πc
    | _, _ => False
    end.

  (** Restriction (5): the single location a premise of the node requires
      absent from [N]. *)
  Definition NodeAbs (lab : TLabel) (x : Loc) : Prop :=
    match lrule lab, lconcl lab with
    | RAfter, JExp j => match ej_e j with ELetLoc _ (LAfter t') _ => x = lty_loc t' | _ => False end
    | _, _ => False
    end.
End restrictions.

(** A node of the tree satisfies [P]. *)
Definition AtNode (P : TLabel → Prop) (t : rtree TLabel) : Prop := ∃ p lab, label_at t p = Some lab ∧ P lab.

Definition Subtracted DD t x := AtNode (λ lab, NodeSub DD lab x) t.
Definition Required t x := AtNode (λ lab, NodeReq lab x) t.
Definition Occupied DD t q := AtNode (λ lab, NodeOcc DD lab q) t.
Definition Absent t x := AtNode (λ lab, NodeAbs lab x) t.

Lemma AtNode_root (P : TLabel → Prop) lab ks : P lab → AtNode P (RNode lab ks).
Proof. intros H. by exists [], lab. Qed.

Lemma AtNode_child (P : TLabel → Prop) lab ks i k : ks !! i = Some k → AtNode P k → AtNode P (RNode lab ks).
Proof.
  intros Hk (p & lab' & Hl & HP). exists (i :: p), lab'. split; [|done].
  unfold label_at in *. simpl. by rewrite Hk.
Qed.

(** Every node's label, in preorder: a node of a concrete tree is one of
    finitely many. *)
Fixpoint labels (t : rtree TLabel) : list TLabel :=
  match t with RNode a ks => a :: mjoin (List.map labels ks) end.

Lemma label_at_labels t p lab : label_at t p = Some lab → lab ∈ labels t.
Proof.
  revert t. induction p as [|i p IH]; intros [a ks] Hl.
  - unfold label_at in Hl. simpl in Hl. injection Hl as <-. apply elem_of_cons. by left.
  - unfold label_at in Hl. simpl in Hl. destruct (ks !! i) as [k|] eqn:Hk; simpl in Hl; [|done].
    apply elem_of_cons. right. apply elem_of_list_join. exists (labels k). split; [by apply IH|].
    apply elem_of_list_In, in_map_iff. exists k. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

Lemma AtNode_labels (P : TLabel → Prop) t : AtNode P t → ∃ lab, lab ∈ labels t ∧ P lab.
Proof. intros (p & lab & Hl & HP). exists lab. split; [by apply (label_at_labels t p)|done]. Qed.

Lemma cc_of_labels t : (∀ lab, lab ∈ labels t → ∀ n, case_clauses lab = Some n → 1 ≤ n) → ClauseComplete t.
Proof. intros H p lab n Hl Hn. by apply (H lab (label_at_labels t p lab Hl)). Qed.

(** The subject's binders. *)
Definition jbinders (J : Judg) : list Name :=
  match J with JExp j => expr_binders (ej_e j) | JPat j => pat_binders_names (pj_pat j) | _ => [] end.

(** ** Agreement, avoidance, the output relation *)

(** The names an entry [q ↦ o] reads: the position's region, and the
    location's atom. *)
Definition obs_names (q : Pos) (o : Obs) : list Name :=
  match o with OPhi => pos_names q | OLoc l => loc_names l end.

Section contract.
  Context (DD : Decls).

  (** Agreement at [M]: both observations defined, and the same. *)
  Definition Agree (Θ : Theta) (M : Pos → Prop) (A A1 : AEnv) : Prop :=
    ∀ q, M q → obs_at DD Θ A1 q = obs_at DD Θ A q ∧ is_Some (obs_at DD Θ A q).

  (** Avoidance: of the entries [A₁] does not share with [A], and of the
      regions [A₁] keys and [A] does not. *)
  Definition TAvoid (Θ : Theta) (A A1 : AEnv) (bs : list Name) : Prop :=
    (∀ q o, obs_at DD Θ A1 q = Some o → obs_at DD Θ A q ≠ Some o → ∀ n, n ∈ obs_names q o → n ∉ bs) ∧
    (∀ R, is_Some (A1 !! R) → A !! R = None → NRegion R ∉ bs).

  (** Restriction (4). *)
  Definition DAvoid (ΔN : LocSet) (bs : list Name) : Prop := ∀ x, x ∈ ΔN → Avd x bs.

  (** The output relation: [A₁'] observes [A'] at [W], [A₁] elsewhere. *)
  Definition TOut (Θ : Theta) (Wt : Pos → Prop) (A' A1 A1' : AEnv) : Prop :=
    (∀ q, Wt q → obs_at DD Θ A1' q = obs_at DD Θ A' q) ∧ (∀ q, ¬ Wt q → obs_at DD Θ A1' q = obs_at DD Θ A1 q).

  Lemma Agree_mono Θ (M M' : Pos → Prop) A A1 : (∀ q, M' q → M q) → Agree Θ M A A1 → Agree Θ M' A A1.
  Proof. intros HM H q Hq. by apply H, HM. Qed.

  Lemma TAvoid_mono Θ A A1 bs bs' : bs' ⊆ bs → TAvoid Θ A A1 bs → TAvoid Θ A A1 bs'.
  Proof.
    intros Hs [H1 H2]. split.
    - intros q o Ho Hn n Hm Hb. by apply (H1 q o Ho Hn n Hm), Hs.
    - intros R HR HA Hb. by apply (H2 R HR HA), Hs.
  Qed.

  Lemma DAvoid_mono ΔN bs bs' : bs' ⊆ bs → DAvoid ΔN bs → DAvoid ΔN bs'.
  Proof. intros Hs H x Hx n Hn Hb. by apply (H x Hx n Hn), Hs. Qed.

  (** Both sides up to pointwise equality. *)
  Lemma TAvoid_proper Θ A A' A1 A1' bs : AEnvEq A A' → AEnvEq A1 A1' → TAvoid Θ A A1 bs → TAvoid Θ A' A1' bs.
  Proof.
    intros HA HA1 [H1 H2]. split.
    - intros q o Ho Hn. rewrite <-(obs_proper _ _ _ q HA1) in Ho. rewrite <-(obs_proper _ _ _ q HA) in Hn.
      by apply (H1 q o).
    - intros R HR HN. apply (H2 R); [by apply (AEnvEq_dom _ _ R HA1)|].
      apply eq_None_not_Some. intros Hs. apply (AEnvEq_dom _ _ R HA) in Hs. rewrite HN in Hs. by destruct Hs.
  Qed.

  Lemma Agree_proper Θ M A A' A1 A1' : AEnvEq A A' → AEnvEq A1 A1' → Agree Θ M A A1 → Agree Θ M A' A1'.
  Proof.
    intros HA HA1 H q Hq. rewrite <-(obs_proper _ _ _ q HA), <-(obs_proper _ _ _ q HA1). by apply H.
  Qed.
End contract.

(** ** The label relation *)

Definition TrCtx (ΔN : LocSet) (Ω Ω' : AlCtx) : Prop := ac_N Ω' = ac_N Ω ∪ ΔN ∧ ac_U Ω' = ac_U Ω.

(** The rule tag: the same, but for T-Let's intermediate context (its
    allocation environment free, its pending set extended) and
    T-LetRegion's body output environment. *)
Definition TrRule (ΔN : LocSet) (r r' : TRule) : Prop :=
  match r with
  | RLet m => ∃ m', r' = RLet m' ∧ TrCtx ΔN m m'
  | RLetRegion _ U2 => ∃ A2', r' = RLetRegion A2' U2
  | _ => r' = r
  end.

(** The judgment: the same, but for its two allocation environments and
    its two pending sets. *)
Definition TrJ (ΔN : LocSet) (J J' : Judg) : Prop :=
  match J with
  | JExp j =>
      ∃ j', J' = JExp j' ∧ ej_theta j' = ej_theta j ∧ ej_ty j' = ej_ty j ∧ ej_e j' = ej_e j ∧ ej_t j' = ej_t j ∧
        TrCtx ΔN (ej_in j) (ej_in j') ∧ TrCtx ΔN (ej_out j) (ej_out j')
  | JPat j =>
      ∃ j', J' = JPat j' ∧ pj_theta j' = pj_theta j ∧ pj_scrut j' = pj_scrut j ∧ pj_ty j' = pj_ty j ∧
        pj_pat j' = pj_pat j ∧ pj_t j' = pj_t j ∧ TrCtx ΔN (pj_in j) (pj_in j') ∧ TrCtx ΔN (pj_out j) (pj_out j')
  | _ => False
  end.

Definition TrLab (ΔN : LocSet) (lab lab' : TLabel) : Prop := TrRule ΔN (lrule lab) (lrule lab') ∧ TrJ ΔN (lconcl lab) (lconcl lab').

Section trlab.
  Context (DD : Decls) (ΔN : LocSet).

  Lemma TrRule_name r r' : TrRule ΔN r r' → rule_name r' = rule_name r.
  Proof. destruct r; simpl; try (intros ->; done); [intros (m' & -> & _)|intros (A2' & ->)]; done. Qed.

  Lemma TrJ_theta J J' : TrJ ΔN J J' → judg_theta J' = judg_theta J.
  Proof. destruct J as [j|j|j|j]; simpl; [intros (j' & -> & H & _)|intros (j' & -> & H & _)|done|done]; done. Qed.

  Lemma TrLab_own lab lab' : TrLab ΔN lab lab' → own_block DD lab' = own_block DD lab.
  Proof.
    destruct lab as [r J], lab' as [r' J']. intros [Hr HJ]. simpl in *. unfold own_block. simpl.
    destruct J as [j|j|j|j]; simpl in HJ; [|destruct HJ as (j' & -> & _)|done|done].
    - destruct HJ as (j' & -> & HΘ & _ & He & Ht & _). rewrite HΘ, He, Ht.
      destruct r; simpl in Hr; try (subst r'; done); [destruct Hr as (m' & -> & _)|destruct Hr as (A2' & ->)]; done.
    - destruct r; simpl in Hr; try (subst r'; done); [destruct Hr as (m' & -> & _)|destruct Hr as (A2' & ->)]; done.
  Qed.

  Lemma TrLab_letregion lab lab' : TrLab ΔN lab lab' → letregion_of lab' = letregion_of lab.
  Proof.
    destruct lab as [r J], lab' as [r' J']. intros [_ HJ]. unfold letregion_of. simpl in *.
    destruct J as [j|j|j|j]; simpl in HJ; [destruct HJ as (j' & -> & _ & _ & He & _)|destruct HJ as (j' & -> & _)|done|done];
      [by rewrite He|done].
  Qed.

  Lemma TrLab_keeps lab lab' : TrLab ΔN lab lab' → NodeKeeps DD lab lab'.
  Proof.
    intros H. split_and!; [apply (TrRule_name _ _ (proj1 H))| |by apply TrLab_letregion].
    rewrite (TrLab_own _ _ H). apply TE_refl.
  Qed.

  Lemma TrLab_case_clauses lab lab' : TrLab ΔN lab lab' → case_clauses lab' = case_clauses lab.
  Proof.
    destruct lab as [r J], lab' as [r' J']. intros [Hr HJ]. unfold case_clauses. simpl in *.
    destruct r; simpl in Hr; try subst r';
      try (destruct Hr as (m' & -> & _)); try (destruct Hr as (A2' & ->)); try done.
    destruct J as [j|j|j|j]; simpl in HJ; [destruct HJ as (j' & -> & _ & _ & He & _)|destruct HJ as (j' & -> & _)|done|done];
      [by rewrite He|done].
  Qed.

  Lemma TrLab_child_role lab lab' i : TrLab ΔN lab lab' → child_role lab' i = child_role lab i.
  Proof.
    destruct lab as [r J], lab' as [r' J']. intros [Hr HJ]. unfold child_role. simpl in *.
    destruct r; simpl in Hr; try subst r'; try (destruct Hr as (m' & -> & _)); try (destruct Hr as (A2' & ->)); try done.
    destruct J as [j|j|j|j]; simpl in HJ; [destruct HJ as (j' & -> & _)|destruct HJ as (j' & -> & _)|done|done]; done.
  Qed.

  Lemma TrLab_label_at t t' p lab : rtree_rel (TrLab ΔN) t t' → label_at t p = Some lab →
    ∃ lab', label_at t' p = Some lab' ∧ TrLab ΔN lab lab'.
  Proof. apply rtree_rel_label_at. Qed.

  Lemma TrLab_label_at_back t t' p lab' : rtree_rel (TrLab ΔN) t t' → label_at t' p = Some lab' →
    ∃ lab, label_at t p = Some lab ∧ TrLab ΔN lab lab'.
  Proof.
    revert t' p. induction t as [a ks IH] using rtree_ind'. intros [b ls] p Hr Hl.
    apply rtree_rel_node in Hr as [Hab Hks]. destruct p as [|i p].
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. by exists a.
    - unfold label_at in Hl |- *. simpl in Hl |- *. destruct (ls !! i) as [l|] eqn:El; simpl in Hl; [|done].
      destruct (Forall2_lookup_r _ _ _ i l Hks El) as (k & Hk & Hkl). rewrite Hk. simpl.
      rewrite Forall_forall in IH. apply (IH k ltac:(by eapply elem_of_list_lookup_2) l p Hkl Hl).
  Qed.

  Lemma TrLab_cc t t' : rtree_rel (TrLab ΔN) t t' → ClauseComplete t → ClauseComplete t'.
  Proof.
    intros Hr Hcc p lab' n Hl Hn. destruct (TrLab_label_at_back t t' p lab' Hr Hl) as (lab & Hl0 & HL).
    rewrite (TrLab_case_clauses _ _ HL) in Hn. exact (Hcc p lab n Hl0 Hn).
  Qed.

  Lemma TrLab_role t t' p : rtree_rel (TrLab ΔN) t t' → role_at t' p = role_at t p.
  Proof.
    intros Hr. unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [n|]; [|done].
    destruct (label_at t (take (length (i :: p) - 1) (i :: p))) as [lab|] eqn:E.
    - destruct (TrLab_label_at t t' _ lab Hr E) as (lab' & -> & HL). simpl. by rewrite (TrLab_child_role _ _ n HL).
    - destruct (label_at t' (take (length (i :: p) - 1) (i :: p))) as [lab'|] eqn:E'; [|done].
      destruct (TrLab_label_at_back t t' _ lab' Hr E') as (lab & Hl & _). congruence.
  Qed.

  (** Traces, block for block up to extensional equality; [W], [W_all],
      [FirstRead] and [MustAgree] equal. *)
  Corollary TrLab_traces t t' : rtree_rel (TrLab ΔN) t t' →
    (∀ tr, IsTrace DD t tr → ∃ tr', IsTrace DD t' tr' ∧ TraceEq tr tr') ∧
    (∀ tr', IsTrace DD t' tr' → ∃ tr, IsTrace DD t tr ∧ TraceEq tr tr') ∧
    ∀ q, (W DD t' q ↔ W DD t q) ∧ (W_all DD t' q ↔ W_all DD t q) ∧ (FirstRead DD t' q ↔ FirstRead DD t q) ∧
         (MustAgree DD t' q ↔ MustAgree DD t q).
  Proof. intros Hr. apply keeps_traces. apply (rtree_rel_mono (TrLab ΔN)); [apply TrLab_keeps|done]. Qed.
End trlab.

(** ** Observations: decidable equality, the computed reading *)

#[global] Instance Obs_eq_dec : EqDecision Obs.
Proof. solve_decision. Defined.

Lemma obs_at_spec DD Θ A q o : obs_at DD Θ A q = Some o ↔ ObsAt DD Θ A q o.
Proof. unfold obs_at, ObsAt. apply observe_spec. Qed.

Lemma obs_at_started DD Θ A R π τR f : Θ !! R = Some τR → PathOf DD τR π → A !! R = Some (Started f) →
  obs_at DD Θ A (MkPos R π) = (λ L, OLoc (MkLoc L (MkPos R π))) <$> f π.
Proof. intros HΘ Hp HA. unfold obs_at, observe. simpl. rewrite HΘ. simpl. case_decide; [|contradiction]. by rewrite HA. Qed.

Lemma obs_at_unstarted DD Θ A R π τR : Θ !! R = Some τR → PathOf DD τR π → A !! R = Some Unstarted →
  obs_at DD Θ A (MkPos R π) = Some OPhi.
Proof. intros HΘ Hp HA. unfold obs_at, observe. simpl. rewrite HΘ. simpl. case_decide; [|contradiction]. by rewrite HA. Qed.

(** ** [W], rule by rule *)

Section w_rules.
  Context (DD : Decls).

  Ltac rule_absurd := exfalso; unfold leaf_rule, prefix_rule in *;
    repeat match goal with H : _ ∨ _ |- _ => destruct H end; congruence.

  Lemma W_leaf lab ks q : leaf_rule (rule_name (lrule lab)) → W DD (RNode lab ks) q ↔ OwnWrite DD lab q.
  Proof.
    intros Hl. rewrite <-writes_own. split.
    - intros (tr & Ht & Hw). by rewrite <-(IsTrace_leaf_inv DD lab ks tr Hl Ht).
    - intros Hw. exists (own_block DD lab). split; [by constructor|done].
  Qed.

  Lemma W_prefix lab k q : prefix_rule (rule_name (lrule lab)) → (∃ tr, IsTrace DD k tr) →
    W DD (RNode lab [k]) q ↔ OwnWrite DD lab q ∨ W DD k q.
  Proof.
    intros Hp [tr0 Ht0]. split.
    - intros (tr & Ht & Hw). destruct (IsTrace_prefix_inv DD lab k tr Hp Ht) as (tr1 & Ht1 & ->).
      apply writes_app in Hw as [Hw|Hw]; [left; by apply writes_own|right; by exists tr1].
    - intros [Hw|(tr1 & Ht1 & Hw)].
      + exists (own_block DD lab ++ tr0). split; [by constructor|]. apply writes_app. left. by apply writes_own.
      + exists (own_block DD lab ++ tr1). split; [by constructor|]. apply writes_app. by right.
  Qed.

  Lemma W_pattern lab k q : rule_name (lrule lab) = NPatternR → W DD (RNode lab [k]) q ↔ W DD k q.
  Proof.
    intros Hp. split.
    - intros (tr & Ht & Hw). inversion Ht; subst; try rule_absurd. by exists tr.
    - intros (tr & Ht & Hw). exists tr. split; [by constructor|done].
  Qed.

  Lemma W_letregion_iff lab k R q : rule_name (lrule lab) = NLetRegionR → letregion_of lab = Some R →
    W DD (RNode lab [k]) q ↔ W DD k q ∧ pos_region q ≠ R.
  Proof.
    intros Hp HR. split.
    - intros (tr & Ht & Hw). inversion Ht; subst; try rule_absurd.
      match goal with H : letregion_of lab = Some ?R0 |- _ => rewrite HR in H; injection H as <- end.
      assert (HqR : pos_region q ≠ R) by (intros Hq; by apply (writes_erase_same q R tr0)).
      split; [|done]. exists tr0. split; [done|]. by apply (writes_erase q R).
    - intros [(tr & Ht & Hw) HqR]. exists (erase R tr). split; [by apply IT_letregion|]. by apply writes_erase.
  Qed.

  Lemma W_let lab k0 k1 q : rule_name (lrule lab) = NLetR → (∃ tr, IsTrace DD k0 tr) → (∃ tr, IsTrace DD k1 tr) →
    W DD (RNode lab [k0; k1]) q ↔ W DD k0 q ∨ W DD k1 q.
  Proof.
    intros Hp [tr0 Ht0] [tr1 Ht1]. split.
    - intros (tr & Ht & Hw). destruct (IsTrace_let_inv DD lab k0 k1 tr Hp Ht) as (u0 & u1 & Hu0 & Hu1 & ->).
      apply writes_app in Hw as [Hw|Hw]; [left; by exists u0|right; by exists u1].
    - intros [(u0 & Hu0 & Hw)|(u1 & Hu1 & Hw)].
      + exists (u0 ++ tr1). split; [by constructor|]. apply writes_app. by left.
      + exists (tr0 ++ u1). split; [by constructor|]. apply writes_app. by right.
  Qed.

  Lemma W_case lab ks q : rule_name (lrule lab) = NCaseR →
    W DD (RNode lab ks) q ↔ ∃ i k, 1 ≤ i ∧ ks !! i = Some k ∧ W DD k q.
  Proof.
    intros Hp. split.
    - intros (tr & Ht & Hw). inversion Ht; subst; try rule_absurd.
      match goal with H : ks !! ?i = Some ?k |- _ => exists i, k end. split_and!; [done|done|]. by exists tr.
    - intros (i & k & Hi & Hk & tr & Ht & Hw). exists tr. split; [by apply (IT_case _ _ _ i k)|done].
  Qed.
End w_rules.

(** Double negation commutes with a conjunction over a list. *)
Lemma nn_forall_list {X} (P : nat → X → Prop) (l : list X) :
  (∀ i x, l !! i = Some x → ¬ ¬ P i x) → ¬ ¬ (∀ i x, l !! i = Some x → P i x).
Proof.
  revert P. induction l as [|y l IH]; intros P H Hn.
  - apply Hn. intros i x Hx. by rewrite lookup_nil in Hx.
  - apply (H 0 y eq_refl). intros Hy. apply (IH (λ i, P (S i))); [intros i x Hx; by apply (H (S i))|].
    intros Hl. apply Hn. intros [|i] x Hx; simpl in Hx; [by injection Hx as <-|by apply Hl].
Qed.

(** ** [MustAgree] positions are observed at the input *)

Section defined.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A rule's own read is observed at its input. *)
  Lemma own_read_defined lab ks A q : TValid DD FD (RNode lab ks) → jin (lconcl lab) = Some A → OwnRead DD lab q →
    is_Some (obs_at DD (judg_theta (lconcl lab)) A q).
  Proof.
    intros Hv Hin Ho. unfold OwnRead, own_block in Ho.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]];
      simpl in Ho, Hin |- *.
    - by apply not_elem_of_nil in Ho.
    - by apply not_elem_of_nil in Ho.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A0 N U] & f & locs & args & t & [A' N' U'] & ->). simpl in *.
      injection Hin as <-. apply elem_of_list_singleton in Ho. injection Ho as ->.
      apply adequacy_App in Hv as (Hr & _). unfold Rule_App in Hr. simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hobs & _). eexists. by apply obs_at_spec.
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A0 N U] & K & l & args & t & [A' N' U'] & ->). simpl in *.
      injection Hin as <-. apply elem_of_cons in Ho as [Ho|Ho]; [injection Ho as ->|by apply elem_of_list_singleton in Ho].
      apply adequacy_Data in Hv as (Hr & _). unfold Rule_Data in Hr. simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp1 & Hp0 & _).
      destruct (Nat.eq_dec (length args - num_factored τs (lty_ty t)) 0) as [Hg|Hg].
      + destruct (Hp0 Hg) as (a & _ & Hobs & _). eexists. by apply obs_at_spec.
      + destruct (Hp1 ltac:(lia)) as (a & _ & Hobs). eexists. by apply obs_at_spec.
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->). by apply not_elem_of_nil in Ho.
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->). by apply not_elem_of_nil in Ho.
    - destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->). by apply not_elem_of_nil in Ho.
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & R & τ & e & t & Ω' & ->). simpl in *.
      injection Hin as <-. apply elem_of_cons in Ho as [Ho|Ho]; [injection Ho as ->|by apply elem_of_list_singleton in Ho].
      apply adequacy_Start in Hv as (Hr & _). destruct Hr as (_ & Hobs & _). eexists. by apply obs_at_spec.
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A0 & N & U & l & l' & K & e & t & Ω' & ->). simpl in *.
      injection Hin as <-. apply elem_of_cons in Ho as [Ho|Ho]; [injection Ho as ->|by apply elem_of_list_singleton in Ho].
      apply adequacy_Tags in Hv as (Hr & _). destruct Hr as (_ & Hobs & _). eexists. by apply obs_at_spec.
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->). simpl in *.
      injection Hin as <-. apply elem_of_cons in Ho as [Ho|Ho]; [injection Ho as ->|by apply elem_of_list_singleton in Ho].
      apply adequacy_Field in Hv as (Hr & _). destruct Hr as (_ & _ & Hobs & _). eexists. by apply obs_at_spec.
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & t' & e & t & Ω' & ->). simpl in *.
      injection Hin as <-. apply elem_of_cons in Ho as [Ho|Ho]; [injection Ho as ->|by apply elem_of_list_singleton in Ho].
      apply adequacy_After in Hv as (Hr & _). destruct Hr as (_ & Hobs & _). eexists. by apply obs_at_spec.
    - destruct Hs as (A2 & U2 & Θ & G & A0 & N & U & R0 & τa & e & t & Ω' & ->). by apply not_elem_of_nil in Ho.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End defined.

Section defined2.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A written key is observed at the output (lem:trace-last-write). *)
  Lemma W_out_defined t Ak q : TValid DD FD t → W DD t q → jout (tconcl t) = Some Ak →
    is_Some (obs_at DD (judg_theta (tconcl t)) Ak q).
  Proof.
    intros Hv (tr & Ht & Hw) Ho. destruct (IsTrace_witness t tr Ht) as (wtr & Hwt & <-).
    destruct (proj2 (last_writer_Some q wtr) Hw) as [p Hp].
    destruct (lem_trace_last_write_core (FD := FD) t wtr q p Ak Hv Hwt Hp Ho) as (lab & o & _ & _ & Hobs). by eexists.
  Qed.

  (** A key no trace writes is kept, given one trace. *)
  Lemma not_W_silent t A Ak q : TValid DD FD t → ClauseComplete t → ¬ W DD t q →
    jin (tconcl t) = Some A → jout (tconcl t) = Some Ak →
    obs_at DD (judg_theta (tconcl t)) A q = obs_at DD (judg_theta (tconcl t)) Ak q.
  Proof.
    intros Hv Hcc HW Hi Ho. destruct (traces_nonempty (FD := FD) t Hv Hcc (ExpClause_of_jin _ _ Hi)) as [tr Htr].
    apply (trace_silent (FD := FD) t tr q Hv Htr); [|done|done]. intros Hw. apply HW. by exists tr.
  Qed.

  Lemma jout_of_jin J A : jin J = Some A → ∃ A', jout J = Some A'.
  Proof. destruct J; simpl; try discriminate; intros _; by eexists. Qed.

  Lemma prefix_defined lab k A q : TValid DD FD (RNode lab [k]) → prefix_rule (rule_name (lrule lab)) →
    jin (lconcl lab) = Some A →
    (∀ Ak, jin (tconcl k) = Some Ak → MustAgree DD k q → is_Some (obs_at DD (judg_theta (tconcl k)) Ak q)) →
    MustAgree DD (RNode lab [k]) q → is_Some (obs_at DD (judg_theta (lconcl lab)) A q).
  Proof.
    intros Hv Hp Hin IH HM. destruct (jout_of_jin _ _ Hin) as [A' Hout].
    assert (HM' : OwnRead DD lab q ∨ (MustAgree DD k q ∧ ¬ OwnWrite DD lab q)).
    { simpl in HM. unfold prefix_rule in Hp.
      destruct Hp as [Hn|[Hn|[Hn|Hn]]]; rewrite Hn in HM; (destruct HM as [HM|((M & [= <-] & HM) & Hw)]; [by left|by right]). }
    destruct HM' as [Ho|[HMk Hw]]; [by apply (own_read_defined (FD := FD) lab [k])|].
    destruct (io_prefix lab k A A' Hv Hp Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk).
    destruct (local_update DD lab) as [A0|] eqn:E; [|done]. simpl in HA.
    rewrite <-(local_update_off lab A A0 q Hin E Hw), (obs_proper _ _ _ q HA), <-Hth. by apply IH.
  Qed.

  Theorem MustAgree_defined t : TValid DD FD t → ClauseComplete t →
    ∀ A q, jin (tconcl t) = Some A → MustAgree DD t q → is_Some (obs_at DD (judg_theta (tconcl t)) A q).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc A q Hin HM. rewrite Forall_forall in IH.
    assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → ∀ Ak, jin (tconcl k) = Some Ak → MustAgree DD k q →
      is_Some (obs_at DD (judg_theta (tconcl k)) Ak q)).
    { intros i k Hk Hvk Ak Hik HMk. apply (IH k); [by eapply elem_of_list_lookup_2|done|by eapply ClauseComplete_child|done|done]. }
    rewrite tconcl_node in Hin |- *. destruct (jout_of_jin _ _ Hin) as [A' Hout].
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - done.
    - done.
    - destruct Hs as (ts & xs & ef & Θ & G & Ω & f & locs & args & t & Ω' & ->). by apply (own_read_defined (FD := FD) _ ks).
    - destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->). by apply (own_read_defined (FD := FD) _ ks).
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Let in Hv' as (k0 & k1 & -> & _).
      destruct (io_let _ k0 k1 A A' Hv eq_refl Hin Hout)
        as (Hk0 & Hk1 & Hth0 & Hth1 & A0 & M0 & M1 & A1 & Hi0 & HA0 & Ho0 & Hi1 & HM01 & Ho1 & HA1).
      simpl in HM. destruct HM as [(M & [= <-] & HM)|((M & [= <-] & HM) & (k0' & [= <-] & HW))].
      + rewrite (obs_proper _ _ _ q HA0), <-Hth0. by apply (IHk 0 k0).
      + rewrite (obs_proper _ _ _ q HA0), <-Hth0.
        rewrite (not_W_silent k0 A0 M0 q Hk0 (ClauseComplete_child _ _ 0 k0 Hcc eq_refl) HW Hi0 Ho0).
        rewrite (obs_proper _ _ _ q HM01), Hth0, <-Hth1. by apply (IHk 1 k1).
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Pattern in Hv' as (_ & k & -> & _).
      destruct (io_pattern _ k A A' Hv eq_refl Hin Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      simpl in HM. destruct HM as (M & [= <-] & HM). rewrite (obs_proper _ _ _ q HA), <-Hth. by apply (IHk 0 k).
    - destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      simpl in HM. destruct HM as [(i & M & Hi & HMi & HM)|((i & k & Hi & Hk & HWk) & Hnall)].
      + destruct (proj1 (mas_lookup DD ks i q) (ex_intro _ M (conj HMi HM))) as (k & Hk & HMk).
        destruct (io_case _ ks i k A A' Hv eq_refl Hi Hk Hin Hout) as (Hvk & Hth & Ac & Ak & Hi' & HA & Ho & HAk).
        rewrite (obs_proper _ _ _ q HA), <-Hth. by apply (IHk i k).
      + destruct (decide (is_Some (obs_at DD Θ A q))) as [|Hns]; [done|exfalso].
        destruct (io_case _ ks i k A A' Hv eq_refl Hi Hk Hin Hout) as (Hvk & Hth & Ac & Ak & Hi' & HA & Ho & HAk).
        assert (HdA' : is_Some (obs_at DD Θ A' q)).
        { rewrite <-(obs_proper _ _ _ q HAk). simpl in Hth. rewrite <-Hth. by apply (W_out_defined k). }
        apply (nn_forall_list (λ i k, 1 ≤ i → W DD k q) ks); [|intros Hall; apply Hnall; intros i2 k2 Hi2 Hk2; by apply (Hall i2 k2)].
        intros κ kκ Hkκ Hneg. destruct (decide (1 ≤ κ)) as [Hκ|Hκ]; [|apply Hneg; intros; lia].
        assert (HnW : ¬ W DD kκ q) by (intros Hw; by apply Hneg).
        pose proof (silent_clause_one (FD := FD) _ ks κ kκ q A A' Hv eq_refl Hκ Hkκ
          (ClauseComplete_child _ _ κ kκ Hcc Hkκ) HnW Hin Hout) as Hsil. simpl in Hsil.
        apply Hns. by rewrite Hsil.
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & R & τ & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Start in Hv' as (_ & k & -> & Hvk & _).
      apply (prefix_defined _ k); [done|unfold prefix_rule; simpl; tauto|done| |done]. intros Ak Hik HMk. by apply (IHk 0 k).
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A0 & N & U & l & l' & K & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Tags in Hv' as (_ & k & -> & Hvk & _).
      apply (prefix_defined _ k); [done|unfold prefix_rule; simpl; tauto|done| |done]. intros Ak Hik HMk. by apply (IHk 0 k).
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_Field in Hv' as (_ & k & -> & Hvk & _).
      apply (prefix_defined _ k); [done|unfold prefix_rule; simpl; tauto|done| |done]. intros Ak Hik HMk. by apply (IHk 0 k).
    - destruct Hs as (Θ & Γ & Σ & C & A0 & N & U & l & t' & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_After in Hv' as (_ & k & -> & Hvk & _).
      apply (prefix_defined _ k); [done|unfold prefix_rule; simpl; tauto|done| |done]. intros Ak Hik HMk. by apply (IHk 0 k).
    - destruct Hs as (A2 & U2 & Θ & G & A0 & N & U & R & τa & e & t & Ω' & ->).
      pose proof Hv as Hv'. apply adequacy_LetRegion in Hv' as (_ & k & -> & _).
      destruct (io_letregion _ k R A A' Hv eq_refl eq_refl Hin Hout) as (Hk & HΘ & Hth & Ac & Ak & Hi & HA & Ho & HAk).
      simpl in HM. destruct HM as ((M & [= <-] & HM) & HR).
      assert (HqR : pos_region q ≠ R) by (intros <-; by apply HR).
      rewrite <-(obs_insert_ne _ A R Unstarted q HqR), <-(obs_proper _ _ _ q HA).
      rewrite (obs_theta_agree _ (judg_theta (tconcl k))) by (symmetry; by apply Hth). by apply (IHk 0 k).
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R0 & L0 & Θ & P & t & Ω' & ->). done.
  Qed.
End defined2.

(** ** Environments from observations, keys and sort *)

(** Two environments of their sort, with the same keys and the same
    observation at every position, are pointwise equal. Keys are needed: an
    unstarted region outside [dom Θ] observes nothing. Sort is needed: an
    empty started family observes nothing either, and a family's raw
    entries off [paths(τ_R)] are not observed. *)
Lemma AEnvEq_of_obs DD Θ A1 A2 :
  AOfSort DD Θ A1 → AOfSort DD Θ A2 → (∀ R, is_Some (A1 !! R) ↔ is_Some (A2 !! R)) →
  (∀ q, obs_at DD Θ A1 q = obs_at DD Θ A2 q) → AEnvEq A1 A2.
Proof.
  intros H1 H2 Hd Ho R.
  destruct (A1 !! R) as [s1|] eqn:E1, (A2 !! R) as [s2|] eqn:E2; simpl.
  - destruct s1 as [|f1], s2 as [|f2]; simpl; [done| | |].
    + destruct (H2 R f2 E2) as (τR & HΘ & Hf). destruct (proj2 (Hf []) ltac:(constructor)) as [L HL].
      pose proof (Ho (MkPos R [])) as Hq.
      rewrite (obs_at_unstarted DD Θ A1 R [] τR HΘ ltac:(constructor) E1),
        (obs_at_started DD Θ A2 R [] τR f2 HΘ ltac:(constructor) E2), HL in Hq. discriminate.
    + destruct (H1 R f1 E1) as (τR & HΘ & Hf). destruct (proj2 (Hf []) ltac:(constructor)) as [L HL].
      pose proof (Ho (MkPos R [])) as Hq.
      rewrite (obs_at_unstarted DD Θ A2 R [] τR HΘ ltac:(constructor) E2),
        (obs_at_started DD Θ A1 R [] τR f1 HΘ ltac:(constructor) E1), HL in Hq. discriminate.
    + destruct (H1 R f1 E1) as (τR & HΘ & Hf1), (H2 R f2 E2) as (τR' & HΘ' & Hf2).
      rewrite HΘ in HΘ'. injection HΘ' as <-. intros π.
      destruct (decide (PathOf DD τR π)) as [Hp|Hp].
      * pose proof (Ho (MkPos R π)) as Hq.
        rewrite (obs_at_started DD Θ A1 R π τR f1 HΘ Hp E1), (obs_at_started DD Θ A2 R π τR f2 HΘ Hp E2) in Hq.
        destruct (f1 π) as [L1|], (f2 π) as [L2|]; simpl in Hq; try discriminate; [|done]. by injection Hq as ->.
      * destruct (f1 π) as [L1|] eqn:F1; [exfalso; apply Hp, Hf1; by eexists|].
        destruct (f2 π) as [L2|] eqn:F2; [exfalso; apply Hp, Hf2; by eexists|]. done.
  - exfalso. assert (H : is_Some (A1 !! R)) by (by eexists). apply Hd in H. rewrite E2 in H. by destruct H.
  - exfalso. assert (H : is_Some (A2 !! R)) by (by eexists). apply Hd in H. rewrite E1 in H. by destruct H.
  - done.
Qed.

(** ** Freshness under avoidance *)

Lemma AFresh_transport DD Θ A A1 bs a : AOfSort DD Θ A1 → TAvoid DD Θ A A1 bs → a ∈ bs → AFresh a A → AFresh a A1.
Proof.
  intros Hs [He Hk] Ha Hf (R & s & HR & Hocc). destruct Hocc as [->|Hocc].
  - destruct (A !! R) as [s'|] eqn:EA.
    + apply Hf. exists R, s'. split; [done|by left].
    + by apply (Hk R ltac:(by eexists) EA).
  - destruct s as [|f]; [done|]. destruct Hocc as (π & L & HfL & ->).
    destruct (Hs R f HR) as (τR & HΘ & Hp). assert (Hπ : PathOf DD τR π) by (apply Hp; by eexists).
    assert (Ho1 : obs_at DD Θ A1 (MkPos R π) = Some (OLoc (MkLoc L (MkPos R π)))).
    { by rewrite (obs_at_started DD Θ A1 R π τR f HΘ Hπ HR), HfL. }
    destruct (decide (obs_at DD Θ A (MkPos R π) = Some (OLoc (MkLoc L (MkPos R π))))) as [Ho|Ho].
    + apply Hf. destruct (A !! R) as [[|g]|] eqn:EA.
      * by rewrite (obs_at_unstarted DD Θ A R π τR HΘ Hπ EA) in Ho.
      * rewrite (obs_at_started DD Θ A R π τR g HΘ Hπ EA) in Ho.
        apply fmap_Some in Ho as (L' & Hg & Heq). injection Heq as <-. exists R, (Started g). split; [done|].
        right. by exists π, L.
      * unfold obs_at, observe in Ho. simpl in Ho. rewrite HΘ in Ho. simpl in Ho. rewrite EA in Ho.
        by case_decide.
    + apply (He _ _ Ho1 Ho (NAtom L)); [by apply elem_of_cons; left|done].
Qed.

Lemma Fresh_locset_transport a N ΔN bs : DAvoid ΔN bs → a ∈ bs → Fresh a (locset_names N) →
  Fresh a (locset_names (N ∪ ΔN)).
Proof.
  intros HΔ Ha Hf Hin. apply elem_of_locset_names in Hin as (l & Hl & Hn).
  apply elem_of_union in Hl as [Hl|Hl].
  - apply Hf, elem_of_locset_names. by exists l.
  - by apply (HΔ l Hl a Hn).
Qed.

Lemma FreshCtx_transport DD Θ a G A N U A1 ΔN bs :
  AOfSort DD Θ A1 → TAvoid DD Θ A A1 bs → DAvoid ΔN bs → a ∈ bs →
  FreshCtx a G (MkAlCtx A N U) → FreshCtx a G (MkAlCtx A1 (N ∪ ΔN) U).
Proof.
  intros Hs Hav HΔ Ha (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done; simpl in *.
  - by apply (AFresh_transport DD Θ A A1 bs).
  - by apply (Fresh_locset_transport a N ΔN bs).
Qed.

(** A member of [Δ_N] differs from every location on a binder atom, and
    stands off every bound region. *)
Lemma DAvoid_atom ΔN bs x l : DAvoid ΔN bs → NAtom (loc_atom l) ∈ bs → x ∈ ΔN → x ≠ l.
Proof. intros HΔ Hb Hx ->. apply (HΔ l Hx (NAtom (loc_atom l))); [by apply elem_of_cons; left|done]. Qed.

Lemma DAvoid_region ΔN bs x R : DAvoid ΔN bs → NRegion R ∈ bs → x ∈ ΔN → pos_region (loc_pos x) ≠ R.
Proof.
  intros HΔ Hb Hx <-. apply (HΔ x Hx (NRegion (pos_region (loc_pos x)))); [|done].
  apply elem_of_cons. right. by apply elem_of_list_singleton.
Qed.

(** ** Composition: one rule-local update, T-Let, T-Case *)

Lemma avoid_by_cases (P : Prop) (l bs : list Name) :
  (P → ∀ n, n ∈ l → n ∉ bs) → (¬ P → ∀ n, n ∈ l → n ∉ bs) → ∀ n, n ∈ l → n ∉ bs.
Proof.
  intros H1 H2. apply Forall_forall. apply (dec_by_cases _ P); intros H; apply Forall_forall; auto.
Qed.

Section compose.
  Context (DD : Decls) (Θ : Theta).
  Notation obs := (obs_at DD Θ).

  Lemma TOut_proper Wt A' A'' A1 A1' B B' :
    (∀ q, obs A' q = obs A'' q) → (∀ q, obs A1 q = obs A1' q) → (∀ q, obs B q = obs B' q) →
    TOut DD Θ Wt A' A1 B → TOut DD Θ Wt A'' A1' B'.
  Proof.
    intros H1 H2 H3 [T1 T2]. split; intros q Hq; rewrite <-H3; [rewrite <-H1; by apply T1|rewrite <-H2; by apply T2].
  Qed.

  (** A rule-local update writing [w]: agreement and avoidance for the
      continuation. *)
  Lemma step_agree (w : Pos → bool) (Mk Mt : Pos → Prop) A A1 Ac A1c :
    (∀ q, w q = true → obs A1c q = obs Ac q ∧ is_Some (obs Ac q)) →
    (∀ q, w q = false → obs Ac q = obs A q ∧ obs A1c q = obs A1 q) →
    (∀ q, Mk q → w q = false → Mt q) → Agree DD Θ Mt A A1 → Agree DD Θ Mk Ac A1c.
  Proof.
    intros Hon Hoff HM Hag q Hq. destruct (w q) eqn:E; [by apply Hon|].
    destruct (Hoff q E) as [-> ->]. by apply Hag, HM.
  Qed.

  Lemma step_avoid (w : Pos → bool) A A1 Ac A1c bs :
    (∀ q, w q = true → obs A1c q = obs Ac q) →
    (∀ q, w q = false → obs Ac q = obs A q ∧ obs A1c q = obs A1 q) →
    (∀ R, is_Some (A1c !! R) → Ac !! R = None → is_Some (A1 !! R) ∧ A !! R = None) →
    TAvoid DD Θ A A1 bs → TAvoid DD Θ Ac A1c bs.
  Proof.
    intros Hon Hoff Hk [H1 H2]. split.
    - intros q o Ho Hn. destruct (w q) eqn:E.
      + exfalso. apply Hn. by rewrite <-(Hon q E).
      + destruct (Hoff q E) as [E1 E2]. rewrite E2 in Ho. rewrite E1 in Hn. by apply (H1 q o).
    - intros R HR HN. destruct (Hk R HR HN) as [H3 H4]. by apply H2.
  Qed.

  (** Its output: the update's own write, then the continuation's. *)
  Lemma step_out (w : Pos → bool) (Wk Wt : Pos → Prop) A' A1 Ac Ak A1c B :
    (∀ q, Wt q ↔ w q = true ∨ Wk q) →
    (∀ q, w q = true → obs A1c q = obs Ac q) →
    (∀ q, w q = false → obs A1c q = obs A1 q) →
    (∀ q, ¬ Wk q → obs Ac q = obs Ak q) →
    (∀ q, obs Ak q = obs A' q) →
    TOut DD Θ Wk Ak A1c B → TOut DD Θ Wt A' A1 B.
  Proof.
    intros HW Hon Hoff Hs HAk [T1 T2]. split.
    - intros q Hq. apply (dec_by_cases _ (Wk q)).
      + intros Hk. by rewrite (T1 q Hk), HAk.
      + intros Hk. assert (Hwq : w q = true) by (destruct (proj1 (HW q) Hq); [done|contradiction]).
        by rewrite (T2 q Hk), (Hon q Hwq), (Hs q Hk), HAk.
    - intros q Hq. assert (Hk : ¬ Wk q) by (intros Hk; apply Hq, HW; by right).
      assert (Hwq : w q = false) by (destruct (w q) eqn:E; [exfalso; apply Hq, HW; by left|done]).
      by rewrite (T2 q Hk), (Hoff q Hwq).
  Qed.

  (** T-Let: the continuation's agreement and avoidance at the first
      premise's transported output [B]. Agreement subtracts [W(D₁)]. *)
  Lemma let_agree (W0 Mk1 Mt : Pos → Prop) A A1 A0 M0 M1 B :
    (∀ q, obs A0 q = obs A q) → (∀ q, obs M1 q = obs M0 q) → (∀ q, ¬ W0 q → obs M0 q = obs A0 q) →
    (∀ q, W0 q → is_Some (obs M0 q)) → (∀ q, Mk1 q → ¬ W0 q → Mt q) →
    TOut DD Θ W0 M0 A1 B → Agree DD Θ Mt A A1 → Agree DD Θ Mk1 M1 B.
  Proof.
    intros HA0 HM Hs Hd HMk [T1 T2] Hag q Hq. rewrite HM. apply (dec_by_cases _ (W0 q)).
    - intros Hw. rewrite (T1 q Hw). split; [done|by apply Hd].
    - intros Hw. rewrite (T2 q Hw), (Hs q Hw), HA0. by apply Hag, HMk.
  Qed.

  Lemma let_avoid (W0 : Pos → Prop) A A1 A0 M0 M1 B bs :
    (∀ q, obs A0 q = obs A q) → (∀ q, obs M1 q = obs M0 q) → (∀ q, ¬ W0 q → obs M0 q = obs A0 q) →
    (∀ R, is_Some (B !! R) → is_Some (A1 !! R)) → (∀ R, M1 !! R = None → A !! R = None) →
    TOut DD Θ W0 M0 A1 B → TAvoid DD Θ A A1 bs → TAvoid DD Θ M1 B bs.
  Proof.
    intros HA0 HM Hs HdB HdM [T1 T2] [H1 H2]. split.
    - intros q o Ho Hn. rewrite HM in Hn. apply (avoid_by_cases (W0 q)).
      + intros Hw. exfalso. apply Hn. by rewrite <-(T1 q Hw).
      + intros Hw. rewrite (T2 q Hw) in Ho. rewrite (Hs q Hw), HA0 in Hn. by apply (H1 q o).
    - intros R HR HN. apply H2; [by apply HdB|by apply HdM].
  Qed.

  Lemma let_out (W0 W1 Wt : Pos → Prop) A' A1 M0 M1 A1o B C :
    (∀ q, Wt q ↔ W0 q ∨ W1 q) → (∀ q, obs M1 q = obs M0 q) → (∀ q, ¬ W1 q → obs M1 q = obs A1o q) →
    (∀ q, obs A1o q = obs A' q) →
    TOut DD Θ W0 M0 A1 B → TOut DD Θ W1 A1o B C → TOut DD Θ Wt A' A1 C.
  Proof.
    intros HW HM Hs HA [T1 T2] [U1 U2]. split.
    - intros q Hq. apply (dec_by_cases _ (W1 q)).
      + intros Hw. by rewrite (U1 q Hw), HA.
      + intros Hw. assert (Hw0 : W0 q) by (destruct (proj1 (HW q) Hq); [done|contradiction]).
        by rewrite (U2 q Hw), (T1 q Hw0), <-HM, (Hs q Hw), HA.
    - intros q Hq. assert (Hw0 : ¬ W0 q) by (intros H; apply Hq, HW; by left).
      assert (Hw1 : ¬ W1 q) by (intros H; apply Hq, HW; by right). by rewrite (U2 q Hw1), (T2 q Hw0).
  Qed.

  (** T-Case: two clauses transported at one input reach one observation
      at every position, given agreement where exactly one of them writes. *)
  Lemma case_obs (Wi Wj : Pos → Prop) A' A1 Bi Bj :
    TOut DD Θ Wi A' A1 Bi → TOut DD Θ Wj A' A1 Bj →
    (∀ q, Wi q → ¬ Wj q → obs A1 q = obs A' q) → (∀ q, Wj q → ¬ Wi q → obs A1 q = obs A' q) →
    ∀ q, obs Bi q = obs Bj q.
  Proof.
    intros [Ti1 Ti2] [Tj1 Tj2] Hij Hji q.
    apply (dec_by_cases _ (Wi q)); intros Hi; apply (dec_by_cases _ (Wj q)); intros Hj.
    - by rewrite (Ti1 q Hi), (Tj1 q Hj).
    - rewrite (Ti1 q Hi), (Tj2 q Hj). symmetry. by apply Hij.
    - rewrite (Ti2 q Hi), (Tj1 q Hj). by apply Hji.
    - by rewrite (Ti2 q Hi), (Tj2 q Hj).
  Qed.
End compose.
