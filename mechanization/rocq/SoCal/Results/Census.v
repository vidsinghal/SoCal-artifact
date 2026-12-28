(** * The consumption census

    The Rocq counterpart of Lean's [GInvC], [GInvAN] and [HasType.gcensus]
    (ApCensus.lean): along a valid, clause-complete typing tree, a set [G]
    of locations that holds the pending members, the observed locations and
    the location-constraint entries (keys and predecessors) of a node's
    input keeps holding them at the node's output, holds every location the
    tree consumes (def:consumed-locations), and lets lem:weaken-c's
    restrictions 2 and 3 hold of [C₁] at every node ([CRootOK]).

    [G] is a predicate: no finiteness is assumed of it, nor of any
    allocation family. The allocation half reads observations
    ([Observe], def:aenv-core: defined only at [R ∈ dom Θ] and
    [π ∈ paths(τ_R)], at the node's own [Θ]), never a family's raw entries.

    The hypotheses, as Lean's section variables:
    - [GExt] (Lean [hext]): [G] is closed under typed extension, read at
      every extension [Θ'] of the root's [Θ₀] — a [letregion] body reads
      [Θ₀[R ↦ τ]], and a T-App or T-DataConstructor node beneath it its own;
    - Lean's [hbind] (every location on a binder atom is in [G]) is a
      premise at the root ([CensusPre]: every location on an atom the
      subject binds), carried to each child; [census_B] restates it with
      Lean's separate binder set [B];
    - [GNoLink] (Lean [hK]): no member of [G] is a field link of [C₁];
    - [GNoSrc] (Lean [hS]): no proper typed extension of a member of [G]
      is a source of [C₁];
    - [WfDecl] (Lean [hwf]): used at T-DataConstructor only, to read a
      factored field's key ([j ≤ m]) as a path of the constructed type.
    All five are used. [census] also takes a finer record of where the
    consumed locations stand: [GK], holding the keys (a chain location is
    one), and [GP] with [GExtP], holding the non-empty typed extensions of
    [G]'s members (a factored field is one). [census_G] is Lean's statement,
    at [GK = GP = G]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Decide Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.Weaken.

(** ** The invariant *)

(** The location-constraint half: every key, and every entry's predecessor
    ([le_source]), is in [G]. *)
Definition GInvC (G : Loc → Prop) (C : CEnv) : Prop :=
  (∀ k le, C !! k = Some le → G k) ∧ (∀ k le p, C !! k = Some le → le_source le = Some p → G p).

(** The allocation and pending half, at [Θ]: every pending member, and every
    location [A] observes, is in [G]. *)
Definition GInvAN (DD : Decls) (Θ : Theta) (G : Loc → Prop) (A : AEnv) (N : LocSet) : Prop :=
  (∀ l, l ∈ N → G l) ∧ (∀ R π l, Observe DD Θ A R π (OLoc l) → G l).

(** The keys of [C] satisfy [GK]: a finer record of where the keys stand,
    which the census carries beside [G] (a key's own position, not its
    typed extensions). *)
Definition GKeys (GK : Loc → Prop) (C : CEnv) : Prop := ∀ k le, C !! k = Some le → GK k.

(** The census's premise at a judgment: its [Θ] extends the root's, every
    location on an atom its subject binds is in [G] and [GK], and the input
    invariant. *)
Definition CensusPre (DD : Decls) (Θ0 : Theta) (G GK : Loc → Prop) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ Θ (MkTyCtx _ _ C) (MkAlCtx A N _) e _ _) =>
      Θ0 ⊆ Θ ∧ (∀ a ρ, NAtom a ∈ expr_binders e → G (MkLoc a ρ) ∧ GK (MkLoc a ρ)) ∧
      GInvC G C ∧ GKeys GK C ∧ GInvAN DD Θ G A N
  | JPat (MkPJ Θ _ (MkTyCtx _ _ C) (MkAlCtx A N _) p _ _) =>
      Θ0 ⊆ Θ ∧ (∀ a ρ, NAtom a ∈ pat_binders_names p → G (MkLoc a ρ) ∧ GK (MkLoc a ρ)) ∧
      GInvC G C ∧ GKeys GK C ∧ GInvAN DD Θ G A N
  | _ => False
  end.

(** The output invariant, at the judgment's own [Θ]. *)
Definition CensusPost (DD : Decls) (G : Loc → Prop) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ Θ _ _ _ _ (MkAlCtx A' N' _)) => GInvAN DD Θ G A' N'
  | JPat (MkPJ Θ _ _ _ _ _ (MkAlCtx A' N' _)) => GInvAN DD Θ G A' N'
  | _ => False
  end.

(** Lean's [hext]. *)
Definition GExt (DD : Decls) (Θ0 : Theta) (G : Loc → Prop) : Prop :=
  ∀ Θ' a ρ τR τρ π, Θ0 ⊆ Θ' → G (MkLoc a ρ) → Θ' !! pos_region ρ = Some τR →
    TypeAt DD τR (pos_path ρ) τρ → PathOf DD τρ π → G (MkLoc a (pos_extend ρ π)).

(** [hext]'s proper half, into a second set [GP]: a non-empty typed
    extension of a member of [G] is in [GP]. With [GP = G] it follows from
    [GExt] ([GExtP_of]). *)
Definition GExtP (DD : Decls) (Θ0 : Theta) (G GP : Loc → Prop) : Prop :=
  ∀ Θ' a ρ τR τρ π, Θ0 ⊆ Θ' → G (MkLoc a ρ) → Θ' !! pos_region ρ = Some τR →
    TypeAt DD τR (pos_path ρ) τρ → PathOf DD τρ π → π ≠ [] → GP (MkLoc a (pos_extend ρ π)).

Lemma GExtP_of DD Θ0 G : GExt DD Θ0 G → GExtP DD Θ0 G G.
Proof. intros H Θ' a ρ τR τρ π H1 H2 H3 H4 H5 _. by eapply H. Qed.

(** Lean's [hK]. *)
Definition GNoLink (G : Loc → Prop) (C1 : CEnv) : Prop := ∀ k, G k → ¬ InFieldLinks C1 k.

(** Lean's [hS]. *)
Definition GNoSrc (DD : Decls) (Θ0 : Theta) (G : Loc → Prop) (C1 : CEnv) : Prop :=
  ∀ Θ' a ρ τR τρ π, Θ0 ⊆ Θ' → G (MkLoc a ρ) → Θ' !! pos_region ρ = Some τR →
    TypeAt DD τR (pos_path ρ) τρ → PathOf DD τρ π → π ≠ [] → ¬ InSources C1 (MkLoc a (pos_extend ρ π)).

(** ** Observations after the allocation operations *)

Section obs.
  Context {DD : Decls}.

  (** The observation reads [Θ] and [A] at [R] only. *)
  Lemma Observe_ext Θ Θ' A A' R π o :
    Θ !! R = Θ' !! R → A !! R = A' !! R → Observe DD Θ A R π o → Observe DD Θ' A' R π o.
  Proof. intros HΘ HA (τR & H1 & H2 & H3). exists τR. rewrite <-HΘ, <-HA. done. Qed.

  Lemma obs_insert_started Θ A R g R' π' x :
    Observe DD Θ (<[R := Started g]> A) R' π' (OLoc x) →
    (R' ≠ R ∧ Observe DD Θ A R' π' (OLoc x)) ∨
    (R' = R ∧ ∃ τR L', Θ !! R = Some τR ∧ PathOf DD τR π' ∧ g π' = Some L' ∧ x = MkLoc L' (MkPos R π')).
  Proof.
    intros (τR & HΘ & Hp & [[Ha Ho]|(f & L & Ha & Hf & Ho)]); [done|].
    destruct (decide (R' = R)) as [->|Hne].
    - rewrite lookup_insert in Ha. injection Ha as <-. injection Ho as ->. right. eauto 10.
    - rewrite lookup_insert_ne in Ha by done. left. split; [done|]. exists τR. split_and!; [done|done|].
      right. eauto 10.
  Qed.

  Lemma obs_of_entry Θ A R f π' τR L' :
    A !! R = Some (Started f) → Θ !! R = Some τR → PathOf DD τR π' → f π' = Some L' →
    Observe DD Θ A R π' (OLoc (MkLoc L' (MkPos R π'))).
  Proof. intros Ha HΘ Hp Hf. exists τR. split_and!; [done|done|]. right. eauto 10. Qed.

  Lemma opt_rel_some_inv A0 A1 :
    opt_rel AEnvEq A0 (Some A1) → ∃ A'', A0 = Some A'' ∧ AEnvEq A1 A''.
  Proof. destruct A0 as [A''|]; simpl; [|done]. intros H. exists A''. split; [done|by symmetry]. Qed.

  Lemma obs_start Θ A R L A1 R' π' x :
    opt_rel AEnvEq (a_start DD Θ A R L) (Some A1) → Observe DD Θ A1 R' π' (OLoc x) →
    Observe DD Θ A R' π' (OLoc x) ∨ loc_atom x = L.
  Proof.
    intros (A'' & Ha & Heq)%opt_rel_some_inv Ho. apply (Observe_proper_1 A1 A'') in Ho; [|done].
    apply a_start_Some in Ha as (τR & HΘ & ->).
    apply obs_insert_started in Ho as [[_ Ho]|(_ & τR' & L' & _ & _ & Hg & ->)]; [by left|right].
    apply fam_const_Some in Hg as [-> _]. done.
  Qed.

  Lemma obs_point Θ A R π L A1 R' π' x :
    opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → Observe DD Θ A1 R' π' (OLoc x) →
    Observe DD Θ A R' π' (OLoc x) ∨ loc_atom x = L.
  Proof.
    intros (A'' & Ha & Heq)%opt_rel_some_inv Ho. apply (Observe_proper_1 A1 A'') in Ho; [|done].
    apply a_point_Some in Ha as (τR & f & HΘ & Hp & Ha & ->).
    apply obs_insert_started in Ho as [[_ Ho]|(-> & τR' & L' & HΘ' & Hp' & Hg & ->)]; [by left|].
    unfold fam_point in Hg. destruct (decide (π' = π)) as [->|Hne].
    - injection Hg as <-. by right.
    - left. by eapply obs_of_entry.
  Qed.

  Lemma obs_desc_full Θ A R π L A1 R' π' x :
    opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → Observe DD Θ A1 R' π' (OLoc x) →
    Observe DD Θ A R' π' (OLoc x) ∨
    (R' = R ∧ ∃ τR, Θ !! R = Some τR ∧ Desc DD τR π π' ∧ x = MkLoc L (MkPos R π')).
  Proof.
    intros (A'' & Ha & Heq)%opt_rel_some_inv Ho. apply (Observe_proper_1 A1 A'') in Ho; [|done].
    apply a_desc_Some in Ha as (τR & f & HΘ & Hp & Ha & ->).
    apply obs_insert_started in Ho as [[_ Ho]|(-> & τR' & L' & HΘ' & Hp' & Hg & ->)]; [by left|].
    rewrite HΘ in HΘ'. injection HΘ' as <-.
    unfold fam_desc in Hg. destruct (decide (Desc DD τR π π')) as [Hd|Hd].
    - injection Hg as <-. right. eauto 10.
    - left. by eapply obs_of_entry.
  Qed.

  Lemma obs_desc Θ A R π L A1 R' π' x :
    opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → Observe DD Θ A1 R' π' (OLoc x) →
    Observe DD Θ A R' π' (OLoc x) ∨ loc_atom x = L.
  Proof.
    intros Ha Ho. destruct (obs_desc_full _ _ _ _ _ _ _ _ _ Ha Ho) as [?|(_ & _ & _ & _ & ->)]; [by left|by right].
  Qed.

  (** A freshly inserted region observes only [φ]. *)
  Lemma obs_insert Θ A R A1 R' π' x :
    opt_rel AEnvEq (a_insert A R) (Some A1) → Observe DD Θ A1 R' π' (OLoc x) →
    R' ≠ R ∧ Observe DD Θ A R' π' (OLoc x).
  Proof.
    intros (A'' & Ha & Heq)%opt_rel_some_inv Ho. apply (Observe_proper_1 A1 A'') in Ho; [|done].
    apply a_insert_Some in Ha as [_ ->].
    destruct (decide (R' = R)) as [->|Hne].
    - exfalso. destruct Ho as (τR & _ & _ & [[_ Ho]|(f & L & Ha & _ & _)]); [done|].
      by rewrite lookup_insert in Ha.
    - split; [done|]. eapply Observe_ext; [done| |exact Ho]. by rewrite lookup_insert_ne.
  Qed.
End obs.

(** ** Small facts *)

Lemma NoAdv_of C1 C k : ¬ InFieldLinks C1 k → NoAdv C1 C k.
Proof. intros H le H1 _ l' K j t ->. apply H. by exists l', K, j, t. Qed.

Lemma NoPred_of C1 C k : ¬ InSources C1 k → NoPred C1 C k.
Proof. intros H k' le H1 _ Hs. apply H. by exists k', le. Qed.

Lemma GInvC_insert G C k le :
  GInvC G C → G k → (∀ p, le_source le = Some p → G p) → GInvC G (<[k := le]> C).
Proof.
  intros [HK HP] Hk Hle. split.
  - intros k' le' [[<- <-]|[_ H]]%lookup_insert_Some; [done|by eapply HK].
  - intros k' le' p [[<- <-]|[_ H]]%lookup_insert_Some Hs; [by apply Hle|by eapply HP].
Qed.

Lemma GInvAN_proper DD Θ G A A' N : AEnvEq A A' → GInvAN DD Θ G A N → GInvAN DD Θ G A' N.
Proof.
  intros HA [HN HO]. split; [done|]. intros R π l Hl. apply (HO R π l).
  eapply Observe_proper_1; [|exact Hl]. by symmetry.
Qed.

(** The invariant after a [letloc] binding [L]: new observations and new
    pending members are on [L]. *)
Lemma GInvAN_letloc DD Θ G A N A1 N1 L :
  GInvAN DD Θ G A N → (∀ ρ, G (MkLoc L ρ)) →
  (∀ R π x, Observe DD Θ A1 R π (OLoc x) → Observe DD Θ A R π (OLoc x) ∨ loc_atom x = L) →
  (∀ x, x ∈ N1 → x ∈ N ∨ loc_atom x = L) → GInvAN DD Θ G A1 N1.
Proof.
  intros [HN HO] HL HA HN1. split.
  - intros [a ρ] Hx. destruct (HN1 _ Hx) as [Hx'|Ha]; [by apply HN|]. simpl in Ha. subst. apply HL.
  - intros R π [a ρ] Hx. destruct (HA _ _ _ Hx) as [Hx'|Ha]; [by eapply HO|]. simpl in Ha. subst. apply HL.
Qed.

Lemma ChainRoot_in G C l r : GInvC G C → ChainRoot C l r → G l → G r.
Proof.
  intros [_ HP] H. induction H as [l Hl|l l' K k t r Hc Hpos Hr IH]; [done|].
  intros _. apply IH. by eapply (HP l _ l').
Qed.

(** A node's consumed set and its [CRootOK], from its own and its
    children's. *)
Lemma census_node DD C1 (G : Loc → Prop) lab ks :
  NodeCOK DD C1 lab → (∀ x, x ∈ node_consumed lab → G x) →
  (∀ i k, ks !! i = Some k → (∀ x, x ∈ consumed k → G x) ∧ CRootOK DD C1 k) →
  (∀ x, x ∈ consumed (RNode lab ks) → G x) ∧ CRootOK DD C1 (RNode lab ks).
Proof.
  intros HN Hn Hk. split.
  - intros x Hx. cbn [consumed] in Hx. apply elem_of_union in Hx as [Hx|Hx]; [by apply Hn|].
    apply elem_of_union_list in Hx as (X & HX & Hx). apply elem_of_list_In, in_map_iff in HX as (k & <- & Hk').
    apply elem_of_list_In, elem_of_list_lookup_1 in Hk' as [i Hi]. by apply (Hk i k Hi).
  - intros [|i p] lab' Hl.
    + unfold label_at in Hl. simpl in Hl. by injection Hl as <-.
    + unfold label_at in Hl. rewrite subtree_at_cons in Hl. destruct (ks !! i) as [k|] eqn:Hi; [|done].
      simpl in Hl. apply (proj2 (Hk i k Hi) p lab'). done.
Qed.

Lemma CensusPre_ExpPrem DD Θ0 G GK Θ PG PA PN PU e t PO c :
  ExpPrem Θ PG PA PN PU e t PO c → Θ0 ⊆ Θ →
  (∀ Gc, PG Gc → GInvC G (tc_C Gc) ∧ GKeys GK (tc_C Gc)) → (∀ Ac Nc, PA Ac → PN Nc → GInvAN DD Θ G Ac Nc) →
  (∀ a ρ, NAtom a ∈ expr_binders e → G (MkLoc a ρ) ∧ GK (MkLoc a ρ)) → CensusPre DD Θ0 G GK c.
Proof.
  destruct c as [[Θc [Γc Σc Cc] [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & H1 & H2 & H3 & _ & -> & _) HΘ HG HA HB.
  split_and!; [done|done|apply (HG _ H1)|apply (HG _ H1)|by apply HA].
Qed.

Lemma CensusPre_PatPrem DD Θ0 G GK Θ s PG PA PN PU p t PO c :
  PatPrem Θ s PG PA PN PU p t PO c → Θ0 ⊆ Θ →
  (∀ Gc, PG Gc → GInvC G (tc_C Gc) ∧ GKeys GK (tc_C Gc)) → (∀ Ac Nc, PA Ac → PN Nc → GInvAN DD Θ G Ac Nc) →
  (∀ a ρ, NAtom a ∈ pat_binders_names p → G (MkLoc a ρ) ∧ GK (MkLoc a ρ)) → CensusPre DD Θ0 G GK c.
Proof.
  destruct c as [|[Θc sc [Γc Σc Cc] [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & _ & H1 & H2 & H3 & _ & -> & _) HΘ HG HA HB.
  split_and!; [done|done|apply (HG _ H1)|apply (HG _ H1)|by apply HA].
Qed.

Lemma GKeys_insert GK C k le : GKeys GK C → GK k → GKeys GK (<[k := le]> C).
Proof. intros H Hk k' le' [[<- <-]|[_ H']]%lookup_insert_Some; [done|by eapply H]. Qed.

Lemma CensusPost_ExpPrem DD G Θ PG PA PN PU e t PO c :
  ExpPrem Θ PG PA PN PU e t PO c → CensusPost DD G c → ∃ Oc, PO Oc ∧ GInvAN DD Θ G (ac_A Oc) (ac_N Oc).
Proof.
  destruct c as [[Θc Gc [Ai Ni Ui] ec tc [Ac Nc Uc]]| | |]; simpl; try done.
  intros (-> & _ & _ & _ & _ & _ & _ & HO) H. by exists (MkAlCtx Ac Nc Uc).
Qed.

Lemma CensusPost_PatPrem DD G Θ s PG PA PN PU p t PO c :
  PatPrem Θ s PG PA PN PU p t PO c → CensusPost DD G c → ∃ Oc, PO Oc ∧ GInvAN DD Θ G (ac_A Oc) (ac_N Oc).
Proof.
  destruct c as [|[Θc sc Gc [Ai Ni Ui] pc tc [Ac Nc Uc]]| |]; simpl; try done.
  intros (-> & _ & _ & _ & _ & _ & _ & _ & HO) H. by exists (MkAlCtx Ac Nc Uc).
Qed.

(** An output related by [AlCtxEq] to one satisfying the invariant. *)
Lemma GInvAN_AlCtxEq DD Θ G O Oc A' N' U' :
  AlCtxEq O Oc → O = MkAlCtx A' N' U' → GInvAN DD Θ G (ac_A Oc) (ac_N Oc) → GInvAN DD Θ G A' N'.
Proof.
  intros (HA & HN & _) -> H. simpl in HA, HN. rewrite HN. eapply GInvAN_proper; [|exact H]. by symmetry.
Qed.

(** ** The census (Lean [HasType.gcensus]) *)

Section census.
  Context (DD : Decls) (FD : list FunDecl) (Θ0 : Theta) (G GK GP : Loc → Prop) (C1 : CEnv).
  Context (Hwf : WfDecl DD) (Hext : GExt DD Θ0 G) (HextP : GExtP DD Θ0 G GP) (HK : GNoLink G C1)
    (HS : GNoSrc DD Θ0 G C1).

  (** The output invariant, the consumed set in [G] — each consumed
      location a key ([GK]: a chain location) or a non-empty typed
      extension ([GP]: a factored field) — and lem:weaken-c's restrictions
      at every node. *)
  Definition CGoal (t : rtree TLabel) : Prop :=
    CensusPost DD G (tconcl t) ∧ (∀ x, x ∈ consumed t → G x ∧ (GK x ∨ GP x)) ∧ CRootOK DD C1 t.

  Theorem census t : TValid DD FD t → ClauseComplete t → CensusPre DD Θ0 G GK (tconcl t) → CGoal t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hpre.
    assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → CensusPre DD Θ0 G GK (tconcl k) → CGoal k).
    { intros i k Hk Hvk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|done|].
      by eapply ClauseComplete_child. }
    pose proof Hcc as [Hcc0 _]%ClauseComplete_node. unfold CGoal.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. apply adequacy_Var in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & HΩ).
      simpl in Hpre. destruct Hpre as (_ & _ & _ & _ & HAN). split.
      + simpl. eapply (GInvAN_AlCtxEq _ _ _ _ (MkAlCtx A N U)); [exact HΩ|reflexivity|exact HAN].
      + apply census_node; [exact I|intros x Hx; cbv [node_consumed lrule lconcl] in Hx; set_solver|].
        intros i k Hk. by rewrite lookup_nil in Hk.
    - (* T-Concrete-Loc *)
      destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. apply adequacy_ConcLoc in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & HΩ).
      simpl in Hpre. destruct Hpre as (_ & _ & _ & _ & HAN). split.
      + simpl. eapply (GInvAN_AlCtxEq _ _ _ _ (MkAlCtx A N U)); [exact HΩ|reflexivity|exact HAN].
      + apply census_node; [exact I|intros x Hx; cbv [node_consumed lrule lconcl] in Hx; set_solver|].
        intros i k Hk. by rewrite lookup_nil in Hk.
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      destruct t as [τ [a ρ]].
      apply adequacy_App in Hv as (Hr & Hlen & Hks). simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN).
      pose proof HAN as [HN HO].
      simpl in Hr. destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
      assert (HG : G (MkLoc a ρ)) by (by apply HN).
      destruct R8 as (τR & HR & HT).
      split; [|apply census_node].
      + simpl. split.
        * intros l Hl. apply R14 in Hl as [Hl _]. by apply HN.
        * intros R π l Hl. apply (HO R π l). by eapply Observe_proper_1.
      + simpl. split; [by apply NoAdv_of, HK|]. intros πc Hp Hne. split.
        * apply NoAdv_of, HK. by eapply (Hext Θ a ρ τR τ πc).
        * apply NoPred_of. by eapply (HS Θ a ρ τR τ πc).
      + intros x Hx. cbv [node_consumed lrule lconcl] in Hx. set_solver.
      + intros i k Hk. destruct (lookup_lt_is_Some_2 args i) as [v Hvi].
        { rewrite <-Hlen. by eapply lookup_lt_Some. }
        destruct (Hks i v k Hvi Hk) as (Hvk & a' & l' & _ & _ & Hp).
        refine (proj2 (IHk i k Hk Hvk _)).
        eapply CensusPre_ExpPrem; [exact Hp|done|intros ? <-; by split|intros Ac Nc HA <-; by eapply GInvAN_proper|].
        intros ? ? Hn. by apply elem_of_nil in Hn.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->).
      destruct l as [L ρ]. destruct t as [τ lt].
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN).
      pose proof HAN as [HN HO]. pose proof HC as [HCk _].
      simpl in Hr.
      destruct Hr as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17 & D18 & D19 & D20).
      assert (HG : G (MkLoc L ρ)) by (by apply HN).
      destruct D3 as (τR & HR & HT).
      split; [|apply census_node].
      + simpl. split.
        * intros x Hx. apply D19 in Hx as [Hx _]. by apply HN.
        * intros R π x Hx. destruct (obs_desc_full _ _ _ _ _ _ _ _ _ D18 Hx) as [Hx'|(-> & τR' & HR' & Hd & ->)];
            [by eapply HO|].
          destruct Hd as (τ' & πc & HT' & Hp & ->).
          change (MkPos (pos_region ρ) (pos_path ρ ++ πc)) with (pos_extend ρ πc). by eapply (Hext Θ L ρ τR' τ' πc).
      + simpl. by apply NoAdv_of, HK.
      + intros x Hx. cbv [node_consumed lrule lconcl] in Hx. simpl in Hx.
        apply elem_of_union in Hx as [Hx|Hx].
        * apply elem_of_list_to_set, elem_of_list_fmap in Hx as (jj & -> & Hjj). apply elem_of_seq in Hjj.
          destruct (D7 jj ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & _ & _ & Hτj & _).
          assert (Hne : τj ≠ τ).
          { apply (num_factored_spec τ K τs (jj - 1) τj Hwf D2 Hτj). lia. }
          assert (Hp : PathOf DD τ [MkKey K jj]).
          { apply (PathOf_cons _ τ τj (MkKey K jj) []); [|simpl|constructor].
            - exists τs, τj. simpl. split_and!; [done|lia|done|done].
            - apply (TypeOfField_of_InCtors τ K τs jj τj); [apply Hwf|done|lia|done]. }
          split; [by eapply (Hext Θ L ρ τR τ [MkKey K jj])|right; by eapply (HextP Θ L ρ τR τ [MkKey K jj])].
        * apply elem_of_list_to_set, elem_of_list_fmap in Hx as (a & -> & Ha).
          apply elem_of_list_lookup_1 in Ha as [k Hk]. pose proof (lookup_lt_Some _ _ _ Hk) as Hkl.
          destruct k as [|k].
          -- destruct (D8 ltac:(lia)) as (a0 & am & Ha0 & _ & HCa). rewrite Hk in Ha0. injection Ha0 as <-.
             split; [by eapply HCk|left; by eapply HCK].
          -- destruct (D9 (S k) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & _ & HCa). rewrite Hk in Hak.
             injection Hak as <-. split; [by eapply HCk|left; by eapply HCK].
      + intros i k Hk. destruct (lookup_lt_is_Some_2 args i) as [v Hvi].
        { rewrite <-Hlen. by eapply lookup_lt_Some. }
        destruct (Hks i v k Hvi Hk) as (Hvk & H1 & H2).
        refine (proj2 (IHk i k Hk Hvk _)).
        destruct (decide (i < num_factored τs τ)) as [Hi|Hi].
        * destruct (H1 Hi) as (τj & _ & Hp).
          eapply CensusPre_ExpPrem; [exact Hp|done|intros ? <-; by split|intros Ac Nc HA <-; by eapply GInvAN_proper|].
          intros ? ? Hn. by apply elem_of_nil in Hn.
        * assert (Hi' : num_factored τs τ ≤ i) by lia. destruct (H2 Hi') as (a & _ & Hp).
          eapply CensusPre_ExpPrem; [exact Hp|done|intros ? <-; by split|intros Ac Nc HA <-; by eapply GInvAN_proper|].
          intros ? ? Hn. by apply elem_of_nil in Hn.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & [A N U] & x & t1 & e1 & e2 & t & [A' N' U'] & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN).
      destruct (IHk 0 k0 eq_refl Hv0) as (P0 & Q0 & R0).
      { eapply CensusPre_ExpPrem; [exact H0|done|intros ? <-; by split|intros Ac Nc HA <-; by eapply GInvAN_proper|].
        intros a ρ Ha. apply HB. simpl. set_solver. }
      destruct (CensusPost_ExpPrem _ _ _ _ _ _ _ _ _ _ _ H0 P0) as (O0 & HO0 & HAN0).
      assert (HANm : GInvAN DD Θ G (ac_A mid) (ac_N mid)).
      { destruct mid as [Am Nm Um]. by eapply (GInvAN_AlCtxEq _ _ _ (MkAlCtx Am Nm Um) O0). }
      destruct (IHk 1 k1 eq_refl Hv1) as (P1 & Q1 & R1).
      { eapply CensusPre_ExpPrem; [exact H1|done|intros ? <-; by split|intros Ac Nc HA <-; by eapply GInvAN_proper|].
        intros a ρ Ha. apply HB. simpl. set_solver. }
      destruct (CensusPost_ExpPrem _ _ _ _ _ _ _ _ _ _ _ H1 P1) as (O1 & HO1 & HAN1).
      split; [simpl; by eapply GInvAN_AlCtxEq|apply census_node].
      + exact I.
      + intros y Hy. cbv [node_consumed lrule lconcl] in Hy. set_solver.
      + intros [|[|i]] k Hk; simpl in Hk; injection Hk as <- || done; done.
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & [A N U] & K & bs & e & t & [A' N' U'] & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN).
      destruct (IHk 0 k eq_refl Hvk) as (P & Q & R).
      { eapply CensusPre_ExpPrem; [exact Hp|done|intros ? <-; by split|intros Ac Nc HA <-; by eapply GInvAN_proper|].
        intros a ρ Ha. apply HB. simpl. set_solver. }
      destruct (CensusPost_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp P) as (O & HO & HANo).
      split; [simpl; by eapply GInvAN_AlCtxEq|apply census_node].
      + exact I.
      + intros y Hy. cbv [node_consumed lrule lconcl] in Hy. set_solver.
      + intros [|i] k' Hk; simpl in Hk; [injection Hk as <-; done|done].
    - (* T-Case *)
      destruct Hs as (s0 & Θ & [Γ Σ C] & [A N U] & v & pats & t & [A' N' U'] & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hks).
      simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN).
      assert (Hcl : ∀ i p k, pats !! i = Some p → ks !! S i = Some k → CGoal k).
      { intros i p k Hpi Hk. destruct (Hks i p k Hpi Hk) as (Hvk & Hp).
        apply (IHk (S i) k Hk Hvk).
        eapply CensusPre_PatPrem; [exact Hp|done|intros ? <-; by split|intros Ac Nc HA <-; by eapply GInvAN_proper|].
        intros a ρ Ha. apply HB. simpl. apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
        apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2. }
      assert (H0 : CGoal k0).
      { apply (IHk 0 k0 Hk0 Hv0).
        eapply CensusPre_ExpPrem; [exact Hp0|done|intros ? <-; by split|intros Ac Nc HA <-; by eapply GInvAN_proper|].
        intros ? ? Hn. by apply elem_of_nil in Hn. }
      (* clause-completeness: a first clause, whose output is the node's *)
      assert (Hn1 : 1 ≤ length pats) by (by apply Hcc0).
      destruct pats as [|p0 pats']; [simpl in Hn1; lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [rewrite Hlen; simpl; lia|].
      destruct (Hks 0 p0 k1 eq_refl Hk1) as (_ & Hp1).
      destruct (Hcl 0 p0 k1 eq_refl Hk1) as (P1 & _ & _).
      destruct (CensusPost_PatPrem _ _ _ _ _ _ _ _ _ _ _ _ Hp1 P1) as (O1 & HO1 & HAN1).
      split; [simpl; by eapply GInvAN_AlCtxEq|apply census_node].
      + exact I.
      + intros y Hy. cbv [node_consumed lrule lconcl] in Hy. set_solver.
      + intros [|i] k Hk.
        * rewrite Hk0 in Hk. injection Hk as <-. by destruct H0 as (_ & ? & ?).
        * destruct (lookup_lt_is_Some_2 (p0 :: pats') i) as [p Hpi].
          { apply lookup_lt_Some in Hk. rewrite Hlen in Hk. lia. }
          by destruct (Hcl i p k Hpi Hk) as (_ & ? & ?).
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & [A' N' U'] & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN).
      assert (HL : ∀ ρ, G (MkLoc (loc_atom l) ρ)) by (intros ρ; eapply proj1, HB; by left).
      assert (HLK : ∀ ρ, GK (MkLoc (loc_atom l) ρ)) by (intros ρ; eapply proj2, HB; by left).
      destruct (IHk 0 k eq_refl Hvk) as (P & Q & R').
      { eapply CensusPre_ExpPrem; [exact Hp|done| | |].
        - intros ? <-. simpl. split; [apply GInvC_insert; [done| |done]|apply GKeys_insert; [done|]]; destruct l as [a ρ]; [apply HL|apply HLK].
        - intros Ac Nc HA HN1. eapply GInvAN_letloc; [exact HAN|exact HL| |].
          + intros R0 π x Hx. eapply obs_start; [exact HA|exact Hx].
          + intros x Hx. apply HN1 in Hx as [Hx|(π & _ & ->)]; [by left|by right].
        - intros a ρ Ha. apply HB. simpl. by right. }
      destruct (CensusPost_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp P) as (O & HO & HANo).
      split; [simpl; by eapply GInvAN_AlCtxEq|apply census_node].
      + exact I.
      + intros y Hy. cbv [node_consumed lrule lconcl] in Hy. set_solver.
      + intros [|i] k' Hk; simpl in Hk; [injection Hk as <-; done|done].
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & [A' N' U'] & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN). pose proof HAN as [HN HO].
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      assert (HL : ∀ ρ, G (MkLoc (loc_atom l) ρ)) by (intros ρ; eapply proj1, HB; by left).
      assert (HLK : ∀ ρ, GK (MkLoc (loc_atom l) ρ)) by (intros ρ; eapply proj2, HB; by left).
      destruct (IHk 0 k eq_refl Hvk) as (P & Q & R').
      { eapply CensusPre_ExpPrem; [exact Hp|done| | |].
        - intros ? <-. simpl. split; [apply GInvC_insert; [done| |]|apply GKeys_insert; [done|destruct l as [a ρ]; apply HLK]].
          + destruct l as [a ρ]. apply HL.
          + intros p [= <-]. by apply HN.
        - intros Ac Nc HA HN1. eapply GInvAN_letloc; [exact HAN|exact HL| |].
          + intros R0 π x Hx. eapply obs_desc; [exact HA|exact Hx].
          + intros x Hx. apply HN1 in Hx as [[Hx|(q & _ & ->)] _]; [by left|by right].
        - intros a ρ Ha. apply HB. simpl. by right. }
      destruct (CensusPost_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp P) as (O & HO' & HANo).
      split; [simpl; by eapply GInvAN_AlCtxEq|apply census_node].
      + (* the chain root is in [G]: a pending member, or reached from one by predecessors *)
        simpl. apply NoAdv_of, HK. eapply ChainRoot_in; [exact HC|exact H5|by apply HN].
      + intros y Hy. cbv [node_consumed lrule lconcl] in Hy. set_solver.
      + intros [|i] k' Hk; simpl in Hk; [injection Hk as <-; done|done].
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & [A' N' U'] & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN). pose proof HAN as [HN HO].
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      assert (HL : ∀ ρ, G (MkLoc (loc_atom l) ρ)) by (intros ρ; eapply proj1, HB; by left).
      assert (HLK : ∀ ρ, GK (MkLoc (loc_atom l) ρ)) by (intros ρ; eapply proj2, HB; by left).
      destruct (IHk 0 k eq_refl Hvk) as (P & Q & R').
      { eapply CensusPre_ExpPrem; [exact Hp|done| | |].
        - intros ? <-. simpl. split; [apply GInvC_insert; [done| |]|apply GKeys_insert; [done|destruct l as [a ρ]; apply HLK]].
          + destruct l as [a ρ]. apply HL.
          + intros p [= <-]. by apply HN.
        - intros Ac Nc HA <-. eapply GInvAN_letloc; [exact HAN|exact HL| |].
          + intros R0 π x Hx. eapply obs_point; [exact HA|exact Hx].
          + intros x Hx. apply elem_of_union in Hx as [Hx|Hx]; [by left|right]. by apply elem_of_singleton in Hx as ->.
        - intros a ρ Ha. apply HB. simpl. by right. }
      destruct (CensusPost_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp P) as (O & HO' & HANo).
      split; [simpl; by eapply GInvAN_AlCtxEq|apply census_node].
      + exact I.
      + intros y Hy. cbv [node_consumed lrule lconcl] in Hy. set_solver.
      + intros [|i] k' Hk; simpl in Hk; [injection Hk as <-; done|done].
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & [A' N' U'] & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN). pose proof HAN as [HN HO].
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      assert (HL : ∀ ρ, G (MkLoc (loc_atom l) ρ)) by (intros ρ; eapply proj1, HB; by left).
      assert (HLK : ∀ ρ, GK (MkLoc (loc_atom l) ρ)) by (intros ρ; eapply proj2, HB; by left).
      destruct (IHk 0 k eq_refl Hvk) as (P & Q & R').
      { eapply CensusPre_ExpPrem; [exact Hp|done| | |].
        - intros ? <-. simpl. split; [apply GInvC_insert; [done| |]|apply GKeys_insert; [done|destruct l as [a ρ]; apply HLK]].
          + destruct l as [a ρ]. apply HL.
          + intros p [= <-]. by eapply HO.
        - intros Ac Nc HA HN1. eapply GInvAN_letloc; [exact HAN|exact HL| |].
          + intros R0 π x Hx. eapply obs_desc; [exact HA|exact Hx].
          + intros x Hx. apply HN1 in Hx as [Hx|(q & _ & ->)]; [by left|by right].
        - intros a ρ Ha. apply HB. simpl. by right. }
      destruct (CensusPost_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp P) as (O & HO' & HANo).
      split; [simpl; by eapply GInvAN_AlCtxEq|apply census_node].
      + exact I.
      + intros y Hy. cbv [node_consumed lrule lconcl] in Hy. set_solver.
      + intros [|i] k' Hk; simpl in Hk; [injection Hk as <-; done|done].
    - (* T-LetRegion: the body reads [Θ[R ↦ τ_ann]], an extension of [Θ₀] *)
      destruct Hs as (A2 & U2 & Θ & [Γ Σ C] & A & N & U & R & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp).
      simpl in Hpre. destruct Hpre as (HΘ & HB & HC & HCK & HAN). pose proof HAN as [HN HO].
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
      assert (HΘ1 : Θ0 ⊆ <[R := τa]> Θ) by (etrans; [exact HΘ|by apply insert_subseteq]).
      destruct (IHk 0 k eq_refl Hvk) as (P & Q & R').
      { eapply CensusPre_ExpPrem; [exact Hp|exact HΘ1|intros ? <-; by split| |].
        - intros Ac Nc HA <-. split; [done|]. intros R0 π x Hx.
          destruct (obs_insert _ _ _ _ _ _ _ HA Hx) as [Hne Hx']. apply (HO R0 π x).
          eapply Observe_ext; [|done|exact Hx']. by rewrite lookup_insert_ne.
        - intros a ρ Ha. apply HB. simpl. by right. }
      destruct (CensusPost_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp P) as ([Ao No Uo] & (HAo & HNo & HUo) & HNo' & HOo).
      simpl in HAo, HNo, HUo, HNo', HOo. subst No.
      split; [|apply census_node].
      + simpl. split; [done|]. intros R0 π x Hx.
        destruct (decide (R0 = R)) as [->|Hne].
        * exfalso. destruct Hx as (τR & HR & _). by rewrite H1 in HR.
        * apply (HOo R0 π x). apply (Observe_proper_1 A2 Ao); [by symmetry|].
          apply (Observe_proper_1 A' (a_remove A2 R)) in Hx; [|done].
          eapply Observe_ext; [|unfold a_remove; by rewrite lookup_delete_ne|exact Hx]. by rewrite lookup_insert_ne.
      + exact I.
      + intros y Hy. cbv [node_consumed lrule lconcl] in Hy. set_solver.
      + intros [|i] k' Hk; simpl in Hk; [injection Hk as <-; done|done].
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End census.

(** ** Lean's statement *)

Section lean.
  Context (DD : Decls) (FD : list FunDecl) (Θ0 : Theta) (G : Loc → Prop) (C1 : CEnv).
  Context (Hwf : WfDecl DD) (Hext : GExt DD Θ0 G) (HK : GNoLink G C1) (HS : GNoSrc DD Θ0 G C1).

  (** [census] at [GK = GP = G], at an expression judgment (Lean's [GGoal];
      the clause judgments are [census]'s [JPat] case). *)
  Theorem census_G t Γ Σ C A N U e τ A' N' U' :
    TValid DD FD t → ClauseComplete t →
    tconcl t = JExp (MkEJ Θ0 (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
    (∀ a ρ, NAtom a ∈ expr_binders e → G (MkLoc a ρ)) → GInvC G C → GInvAN DD Θ0 G A N →
    GInvAN DD Θ0 G A' N' ∧ (∀ x, x ∈ consumed t → G x) ∧ CRootOK DD C1 t.
  Proof.
    intros Hv Hcc Hc HB HC HAN.
    destruct (census DD FD Θ0 G G G C1 Hwf Hext (GExtP_of _ _ _ Hext) HK HS t Hv Hcc) as (Hpost & Hcons & Hr).
    - rewrite Hc. simpl. split_and!; [done|intros a ρ Ha; split; by apply HB|done|exact (proj1 HC)|done].
    - rewrite Hc in Hpost. simpl in Hpost. split_and!; [done| |done]. intros x Hx. by apply Hcons.
  Qed.

  (** With Lean's separate binder set [B] and [hbind]. *)
  Theorem census_B (B : Atom → Prop) t Γ Σ C A N U e τ A' N' U' :
    (∀ a, B a → ∀ ρ, G (MkLoc a ρ)) →
    TValid DD FD t → ClauseComplete t →
    tconcl t = JExp (MkEJ Θ0 (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
    (∀ a, NAtom a ∈ expr_binders e → B a) → GInvC G C → GInvAN DD Θ0 G A N →
    GInvAN DD Θ0 G A' N' ∧ (∀ x, x ∈ consumed t → G x) ∧ CRootOK DD C1 t.
  Proof. intros Hb Hv Hcc Hc HB. eapply census_G; [done|done|exact Hc|]. intros a ρ Ha. by apply Hb, HB. Qed.
End lean.
