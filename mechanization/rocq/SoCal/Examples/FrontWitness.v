(** * An ancestor allocation entry bounds a position's written indices:
    examples

    - [ex_front_witness_store]: [lem_front_witness] at the store [St_node]
      ([Node(MkP, Leaf, Leaf)] at [ρ0 = R0.ε], its payload at
      [ρ1 = R0.(Node,1)]), the location map [M_mf] (the consumable [Ls0^{ρ0}]
      at [⟨0⟩ (Node,1, ⟨0⟩)], the nonpending entry [Lq^{ρ0}] at
      [⟨3⟩ (Node,1, ⟨1⟩)]), [A_u] (the constant family [Lq] at [R0]), no
      pending member, [U = {Ls0^{ρ0}}]: every hypothesis the lemma states
      holds of this one state. At [ρ1] the greatest written index is [0],
      the event [(ρ1[0], MkP)]; at [ρ0] it is [2], the event [(ρ0[2], Leaf)].
      A witness at [ρ1] whose entry is a strict ancestor: [A_u(R0.ε) = Lq^{ρ0}],
      [Front(Lq^{ρ0}) = ⟨3⟩ (Node,1, ⟨1⟩)] (no traversal from the unwritten
      [ρ0[3]]), its index at [(Node,1)] [1 > 0].
    - [ex_cfg_front_witness]: [front_witness_cfg] at [prog_f]'s initial
      configuration, at the call output's entry [L_b^{R_b}]: the store is
      empty, so [R_b.ε] is allocated but unwritten ([MaxIdx = -1]).
    - [ex_pending_front_vs_end] (predicate only): at [St_node] and
      [M_n = {Ls0^{ρ0} ↦ ⟨0⟩ (Node,1, ⟨0⟩)}], [Ls0^{ρ0}]'s frontier is its own
      resolution [⟨0⟩ (Node,1, ⟨0⟩)] when it is pending, although a
      traversal from it exists, and that traversal's end
      [⟨3⟩ (Node,1, ⟨1⟩)] when it is not. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Admission Results.Admission Coherent Alloc Results.Alloc StoreWF
  Results.StoreWF Results.InitCfg Dynamic Results.Dynamic CallOutput Results.CallSafety Results.FrontWitness Results.CallStage
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission
  Examples.Dynamic Examples.Alloc Examples.StoreWF.

(** ** The store [St_node] *)

Lemma M_mf_ls0 : MRes DD Θ_n M_mf ls0 (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

Lemma M_mf_lq : MRes DD Θ_n M_mf (MkLoc Lq ρ0) (cTree 3 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

(** Every allocated position of [M_mf] is [ρ0] or [ρ1]. *)
Lemma M_mf_alloc ρ : AllocPos DD Θ_n M_mf ρ → ρ = ρ0 ∨ ρ = ρ1.
Proof.
  intros (Lx & c & π0 & π1 & τR & τ0 & c0 & HM & Hp & HL & Ht & Hπ & _). unfold M_mf in HM.
  apply lookup_insert_Some in HM as [[Hl _]|[_ HM]]; [|apply lookup_singleton_Some in HM as [Hl _]];
    injection Hl as Hr Hπ0; subst π0; destruct ρ as [R p]; simpl in *; subst R;
    unfold Θ_n in HL; rewrite lookup_singleton in HL; injection HL as <-;
    apply TypeAt_nil_inv in Ht as ->; apply paths_Tree in Hπ as [-> | ->]; subst p; [by left|by right|by left|by right].
Qed.

Lemma wlog_mf : WLog (AllocPos DD Θ_n M_mf) St_node.
Proof.
  split; [|by_decide]. intros e He. unfold St_node in He. set_unfold in He.
  destruct He as [He|[He|[He|[He|[]]]]]; subst e; simpl.
  - exists Ls0, (cP 0). apply (MRes_below _ _ _ _ _ (cTree 0 0) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity].
  - exists Ls0, (cTree 0 0). exact M_mf_ls0.
  - exists Ls0, (cTree 0 0). exact M_mf_ls0.
  - exists Ls0, (cTree 0 0). exact M_mf_ls0.
Qed.

Lemma aofsort_u : AOfSort DD Θ_n A_u.
Proof.
  intros R f Hf. unfold A_u in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists Tree. split; [reflexivity|]. intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
Qed.

Lemma end_ls0 : EndOf DD Θ_n St_node M_mf ls0 (cTree 3 1).
Proof.
  exists (cTree 0 0), Tree. split_and!; [exact M_mf_ls0|tyat|]. destruct ex_node as (Hv & Hc & _).
  apply VWF_iff_tree. by exists (node ρ0 0 0).
Qed.

Lemma walk_mf : ClaimsWalk DD Θ_n St_node M_mf {[ls0]}.
Proof.
  intros l Hl. apply elem_of_singleton in Hl as ->. exists (cTree 0 0). split_and!; [exact M_mf_ls0|by_decide|].
  destruct end_ls0 as (c & τ & Hc & HT & Hv). rewrite (MRes_functional _ _ _ _ M_mf_unique Hc M_mf_ls0) in Hv.
  by exists τ, (cTree 3 1).
Qed.

Lemma cover_mf : ClaimsCover DD Θ_n St_node M_mf {[ls0]}.
Proof.
  intros ρ i Hρ Hi. apply M_mf_alloc in Hρ as [-> | ->].
  - assert (Hw : written_at St_node ρ0 = {[0; 1; 2]}) by by_decide. rewrite Hw in Hi.
    exists ls0, [], Tree, (cTree 0 0), (cTree 3 1), 0, 3.
    split_and!; first [done|set_solver|tyat|constructor|exact M_mf_ls0|exact end_ls0|lia].
  - assert (Hw : written_at St_node ρ1 = {[0]}) by by_decide. rewrite Hw in Hi. apply elem_of_singleton in Hi as ->.
    exists ls0, [κ1], Tree, (cTree 0 0), (cTree 3 1), 0, 1.
    split_and!; first [done|set_solver|tyat|apply PathOf_Tree_N1|exact M_mf_ls0|exact end_ls0|lia].
Qed.

Lemma entry_mf : AllocEntry DD Θ_n St_node M_mf A_u ∅.
Proof.
  intros R π E (τR & HL & Hp & [(HR & _)|(f & L & HR & Hf & HE)]).
  - unfold A_u in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - unfold A_u in HR. apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _].
    injection HE as ->. unfold Θ_n in HL. rewrite lookup_singleton in HL. injection HL as <-.
    apply paths_Tree in Hp as [->| ->].
    + exists (cTree 3 1), Tree. split_and!; [exact M_mf_lq|tyat| |].
      * intros _. right. by_decide.
      * intros H. by apply not_elem_of_empty in H.
    + exists (cP 1), P. split_and!.
      * apply (MRes_below _ _ _ _ _ (cTree 3 1) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity].
      * tyat.
      * intros _. right. by_decide.
      * intros H. by apply not_elem_of_empty in H.
Qed.

Lemma obs_u1 : Observe DD Θ_n A_u (MkRegion 0) [κ1] (OLoc (MkLoc Lq (MkPos (MkRegion 0) [κ1]))).
Proof.
  exists Tree. split_and!; [reflexivity|apply PathOf_Tree_N1|]. right. exists (fam_const DD Tree Lq), Lq.
  split_and!; [done| |done]. unfold fam_const. rewrite decide_True; [done|apply PathOf_Tree_N1].
Qed.

Theorem ex_front_witness_store :
  (* the greatest written indices, at actual events *)
  max_idx St_node (MkPos (MkRegion 0) [κ1]) = 0%Z ∧ (MkAddr (MkPos (MkRegion 0) [κ1]) 0, MkP) ∈ St_node ∧
  max_idx St_node ρ0 = 2%Z ∧ (MkAddr ρ0 2, Leaf) ∈ St_node ∧
  (* the lemma at [ρ1] and at [ρ0], in this one state *)
  (∃ π0 π1 E cf k, [κ1] = π0 ++ π1 ∧ Observe DD Θ_n A_u (MkRegion 0) π0 (OLoc E) ∧
     Front DD Θ_n St_node M_mf ∅ E cf ∧ root_at cf π1 = Some k ∧
     (Z.of_nat k > max_idx St_node (MkPos (MkRegion 0) [κ1]))%Z) ∧
  (∃ π0 π1 E cf k, [] = π0 ++ π1 ∧ Observe DD Θ_n A_u (MkRegion 0) π0 (OLoc E) ∧
     Front DD Θ_n St_node M_mf ∅ E cf ∧ root_at cf π1 = Some k ∧ (Z.of_nat k > max_idx St_node ρ0)%Z) ∧
  (* a witness at [ρ1] whose entry is a strict ancestor *)
  Observe DD Θ_n A_u (MkRegion 0) [] (OLoc (MkLoc Lq ρ0)) ∧ Front DD Θ_n St_node M_mf ∅ (MkLoc Lq ρ0) (cTree 3 1) ∧
  root_at (cTree 3 1) [κ1] = Some 1 ∧ (Z.of_nat 1 > max_idx St_node (MkPos (MkRegion 0) [κ1]))%Z.
Proof.
  assert (Hfq : Front DD Θ_n St_node M_mf ∅ (MkLoc Lq ρ0) (cTree 3 1)).
  { apply Front_failed; [by_decide|exact M_mf_lq|]. intros (τ & c1 & _ & Hv).
    eapply (no_traversal_unwritten St_node ρ0 (cTree 3 1) τ); [by_decide|by exists c1]. }
  split_and!; [reflexivity|by_decide|reflexivity|by_decide| | |exact obs_u|exact Hfq|reflexivity|reflexivity].
  - exact (lem_front_witness St_node M_mf A_u ∅ {[ls0]} (MkRegion 0) [κ1] _ DD_wf wlog_mf M_mf_unique aofsort_u
      walk_mf cover_mf ex_member_front_store entry_mf obs_u1).
  - exact (lem_front_witness St_node M_mf A_u ∅ {[ls0]} (MkRegion 0) [] _ DD_wf wlog_mf M_mf_unique aofsort_u
      walk_mf cover_mf ex_member_front_store entry_mf obs_u).
Qed.

(** ** At the configuration: an allocated, unwritten entry *)

Theorem ex_cfg_front_witness :
  ∃ t G Ω l Ω',
    CfgWFAt DD FDf bN Θf [] (init_menv (top_decls prog_f) bN) main_f Tree t G Ω l Ω' ∧
    Observe DD Θf (ac_A Ω) Rb [] (OLoc (lr Lb)) ∧ max_idx [] (MkPos Rb []) = (-1)%Z ∧
    ∃ π0 π1 E cf k, [] = π0 ++ π1 ∧ Observe DD Θf (ac_A Ω) Rb π0 (OLoc E) ∧
      Front DD Θf [] (init_menv (top_decls prog_f) bN) (ac_N Ω) E cf ∧ root_at cf π1 = Some k ∧
      (Z.of_nat k > max_idx [] (MkPos Rb []))%Z.
Proof.
  destruct ex_cfgwf_f as (_ & _ & t & G & Ω & l & Ω' & Hw).
  destruct (call_safety_cfg DD FDf bN Θf [] _ CHole vf [lr Lb] [] Tree t G Ω l Ω' Hw)
    as (ts & xs & ef & ks & Ω0 & t0 & Ω0' & Hs & HΩ & Hr & _).
  (* the call's output location and its observation at the configuration's environment *)
  destruct G as [Gg Gs Gc], Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0']. pose proof Hr as Hr'. unfold Rule_App in Hr'. simpl in Hr'.
  destruct Hr' as (Hf0 & _ & _ & _ & _ & Hty & Hout & _ & _ & _ & Hobs & _).
  destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f) as (-> & _ & _).
  simpl in Hout, Hty. injection Hout as Hout.
  assert (Ho : Observe DD Θf (ac_A Ω) Rb [] (OLoc (lr Lb))).
  { destruct HΩ as (HA & _). simpl in HA. rewrite <-Hout in Hobs. unfold ObsAt in Hobs. simpl in Hobs.
    by apply (Observe_proper_1 _ _ _ _ _ HA). }
  exists t, (MkTyCtx Gg Gs Gc), Ω, l, Ω'. split_and!; [done|done|reflexivity|].
  exact (front_witness_cfg DD FDf bN Θf [] _ main_f Tree t _ Ω l Ω' Rb [] (lr Lb) Hw Ho).
Qed.

(** ** A pending frontier and a traversal end (predicate only) *)

Lemma M_n_ls0 : MRes DD Θ_n M_n ls0 (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

Example ex_pending_front_vs_end :
  (∃ c', VWF DD St_node ρ0 (cTree 0 0) Tree c') ∧
  (∀ c, Front DD Θ_n St_node M_n {[ls0]} ls0 c ↔ c = cTree 0 0) ∧
  (∀ c, Front DD Θ_n St_node M_n ∅ ls0 c ↔ c = cTree 3 1) ∧ cTree 0 0 ≠ cTree 3 1.
Proof.
  assert (Hv : VWF DD St_node ρ0 (cTree 0 0) Tree (cTree 3 1)).
  { destruct ex_node as (Hv & Hc & _). apply VWF_iff_tree. by exists (node ρ0 0 0). }
  assert (Hpend : Front DD Θ_n St_node M_n {[ls0]} ls0 (cTree 0 0)) by (apply Front_pending; [set_solver|exact M_n_ls0]).
  assert (Hend : Front DD Θ_n St_node M_n ∅ ls0 (cTree 3 1)).
  { apply (Front_traversal _ _ _ _ (cTree 0 0) Tree); [set_solver|exact M_n_ls0|tyat|exact Hv]. }
  split_and!.
  - by exists (cTree 3 1).
  - intros c. split; [|by intros ->]. intros Hc.
    exact (Front_functional (DD := DD) (Θ := Θ_n) _ _ _ _ _ _ DD_wf M_n_unique Hc Hpend).
  - intros c. split; [|by intros ->]. intros Hc.
    exact (Front_functional (DD := DD) (Θ := Θ_n) _ _ _ _ _ _ DD_wf M_n_unique Hc Hend).
  - intros [=].
Qed.

(** ** The existential reading of member-front does not suffice (predicate only)

    A state at which claims-walk, claims-cover, awf:entry and the
    existential reading [MemberFrontSome] hold, with the conventions
    (⊢data, a write log, distinct key atoms, an allocation environment of
    its sort), and lem:front-witness's conclusion fails at [ρ1]. The
    consumable member [Lu^{ρ1}] is also pending, which swf:nursery forbids;
    the existential clause is met at its pending reading [⟨1⟩], below the
    entry's frontier [⟨1⟩], while its consumable reading, its end [⟨2⟩], is
    not. The universal reading [MemberFront] fails here, as the exact
    theorem requires. This separates the two Rocq readings of the clause; it
    does not refute the source: lem:front-witness assumes no clause making
    def:memberboundary's cases disjoint, and the source's proof reads
    member-front at the consumable reading, which the universal reading
    asks (CORRESPONDENCE-HISTORY.md#reading-283). *)

Notation La := (MkAtom 150).
Notation Lu := (MkAtom 151).
Notation Lv := (MkAtom 152).
Notation pρ1 := (MkPos (MkRegion 0) [κ1]).
Notation lu := (MkLoc Lu pρ1).
Notation lv := (MkLoc Lv pρ1).
Notation e1g := (MkLoc La pρ1).

Definition A_g : AEnv := {[MkRegion 0 := Started (fam_const DD Tree La)]}.
Definition M_g : MEnv := {[MkLoc La ρ0 := cTree 5 0; lu := cP 1; lv := cP 0]}.
Definition N_g : LocSet := {[lu]}.
Definition U_g : LocSet := {[lu; lv]}.
Definition S_g : Store := [(MkAddr pρ1 0, MkP); (MkAddr pρ1 1, MkP)].

Lemma M_g_unique : MAtomsUnique M_g.
Proof.
  intros l1 l2 c1 c2 H1 H2 Ha. unfold M_g in H1, H2.
  repeat (apply lookup_insert_Some in H1 as [[<- _]|[_ H1]]; [|]); repeat (apply lookup_insert_Some in H2 as [[<- _]|[_ H2]]; [|]);
    try (apply lookup_singleton_Some in H1 as [<- _]); try (apply lookup_singleton_Some in H2 as [<- _]); simpl in Ha; congruence.
Qed.

Lemma M_g_e0 : MRes DD Θ_n M_g (MkLoc La ρ0) (cTree 5 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M_g_e1 : MRes DD Θ_n M_g e1g (cP 0).
Proof. apply (MRes_below _ _ _ _ _ (cTree 5 0) Tree); [reflexivity|reflexivity|apply PathOf_Tree_N1|reflexivity]. Qed.
Lemma M_g_lu : MRes DD Θ_n M_g lu (cP 1).
Proof. apply (MRes_at _ _ _ _ _ Tree P); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.
Lemma M_g_lv : MRes DD Θ_n M_g lv (cP 0).
Proof. apply (MRes_at _ _ _ _ _ Tree P); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]. Qed.

Lemma S_g_tag i : i = 0 ∨ i = 1 → TagAt S_g pρ1 i MkP.
Proof. intros [-> | ->]; (split; [by_decide|]); [by exists 0|by exists 1]. Qed.

Lemma vwf_g i : i = 0 ∨ i = 1 → VWF DD S_g pρ1 (cP i) P (cP (S i)).
Proof. intros Hi. apply (VWF_of (mkp pρ1 i)); [|reflexivity]. apply mkp_valid, S_g_tag, Hi. Qed.

Lemma A_g_obs R π E : Observe DD Θ_n A_g R π (OLoc E) → R = MkRegion 0 ∧ E = MkLoc La (MkPos (MkRegion 0) π) ∧ (π = [] ∨ π = [κ1]).
Proof.
  intros (τR & HΘ & Hp & [(_ & [=])|(f & L & HR & Hf & HE)]). unfold A_g in HR.
  apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _]. injection HE as ->.
  unfold Θ_n in HΘ. rewrite lookup_singleton in HΘ. injection HΘ as <-. split_and!; [done|done|]. by apply paths_Tree.
Qed.

(** [e1g]'s one frontier: its traversal's end [⟨1⟩]. *)
Lemma front_e1 cf : Front DD Θ_n S_g M_g N_g e1g cf ↔ cf = cP 1.
Proof.
  assert (Hf : Front DD Θ_n S_g M_g N_g e1g (cP 1)).
  { apply (Front_traversal _ _ _ _ (cP 0) P); [unfold N_g; set_solver|exact M_g_e1|tyat|by apply vwf_g; left]. }
  split; [|by intros ->]. intros H. exact (Front_functional (DD := DD) (Θ := Θ_n) _ _ _ _ _ _ DD_wf M_g_unique H Hf).
Qed.

(** [La^{ρ0}]'s one frontier: its resolution, no traversal existing from the unwritten [ρ0[5]]. *)
Lemma front_e0 cf : Front DD Θ_n S_g M_g N_g (MkLoc La ρ0) cf ↔ cf = cTree 5 0.
Proof.
  assert (Hf : Front DD Θ_n S_g M_g N_g (MkLoc La ρ0) (cTree 5 0)).
  { apply Front_failed; [by_decide|exact M_g_e0|]. intros (τ & c1 & _ & Hv).
    eapply (no_traversal_unwritten S_g ρ0 (cTree 5 0) τ); [by_decide|by exists c1]. }
  split; [|by intros ->]. intros H. exact (Front_functional (DD := DD) (Θ := Θ_n) _ _ _ _ _ _ DD_wf M_g_unique H Hf).
Qed.

Example ex_member_front_some_gap :
  WfDecl DD ∧ WLog (AllocPos DD Θ_n M_g) S_g ∧ MAtomsUnique M_g ∧ AOfSort DD Θ_n A_g ∧
  ClaimsWalk DD Θ_n S_g M_g U_g ∧ ClaimsCover DD Θ_n S_g M_g U_g ∧
  MemberFrontSome DD Θ_n S_g A_g M_g N_g U_g ∧ AllocEntry DD Θ_n S_g M_g A_g N_g ∧
  Observe DD Θ_n A_g (MkRegion 0) [κ1] (OLoc e1g) ∧
  ¬ (∃ π0 π1 E cf k, [κ1] = π0 ++ π1 ∧ Observe DD Θ_n A_g (MkRegion 0) π0 (OLoc E) ∧
       Front DD Θ_n S_g M_g N_g E cf ∧ root_at cf π1 = Some k ∧ (Z.of_nat k > max_idx S_g pρ1)%Z) ∧
  ¬ MemberFront DD Θ_n S_g A_g M_g N_g U_g ∧ ¬ Nursery DD Θ_n S_g M_g N_g.
Proof.
  assert (Hend_lu : EndOf DD Θ_n S_g M_g lu (cP 2)) by (exists (cP 1), P; split_and!; [exact M_g_lu|tyat|by apply vwf_g; right]).
  assert (Hend_lv : EndOf DD Θ_n S_g M_g lv (cP 1)) by (exists (cP 0), P; split_and!; [exact M_g_lv|tyat|by apply vwf_g; left]).
  assert (Hobs1 : Observe DD Θ_n A_g (MkRegion 0) [κ1] (OLoc e1g)).
  { exists Tree. split_and!; [reflexivity|apply PathOf_Tree_N1|]. right. exists (fam_const DD Tree La), La.
    split_and!; [done| |done]. unfold fam_const. rewrite decide_True; [done|apply PathOf_Tree_N1]. }
  (* members stand at [ρ1] *)
  assert (Hmem : ∀ lx, lx ∈ N_g ∪ U_g → lx = lu ∨ lx = lv) by (unfold N_g, U_g; set_solver).
  split_and!.
  - exact DD_wf.
  - split; [|by_decide]. intros e He. unfold S_g in He. set_unfold in He.
    destruct He as [He|[He|[]]]; subst e; simpl; exists Lu, (cP 1); exact M_g_lu.
  - exact M_g_unique.
  - intros R f Hf. unfold A_g in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
    exists Tree. split; [reflexivity|]. intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
  - intros l Hl. unfold U_g in Hl. apply elem_of_union in Hl as [Hl|Hl]; apply elem_of_singleton in Hl as ->.
    + exists (cP 1). split_and!; [exact M_g_lu|by_decide|]. exists P, (cP 2). split; [tyat|by apply vwf_g; right].
    + exists (cP 0). split_and!; [exact M_g_lv|by_decide|]. exists P, (cP 1). split; [tyat|by apply vwf_g; left].
  - intros ρ i _ Hi. apply written_at_spec in Hi. unfold S_g, addrs in Hi. simpl in Hi.
    apply elem_of_cons in Hi as [Hi|Hi]; [|apply elem_of_cons in Hi as [Hi|Hi]; [|by apply not_elem_of_nil in Hi]];
      injection Hi as -> ->.
    + exists lv, [], P, (cP 0), (cP 1), 0, 1. split_and!; first [done|set_solver|tyat|constructor|exact M_g_lv|exact Hend_lv|lia].
    + exists lu, [], P, (cP 1), (cP 2), 1, 2. split_and!; first [done|set_solver|tyat|constructor|exact M_g_lu|exact Hend_lu|lia].
  - intros R π E lx Ho Hlx Hp _. apply A_g_obs in Ho as (-> & -> & Hπ).
    destruct (Hmem lx Hlx) as [-> | ->]; injection Hp as Hπp; subst π.
    + exists (cP 1), (cP 1). split_and!; [left; split; [unfold N_g; set_solver|exact M_g_lu]|by apply front_e1|].
      intros τ π' (τR & HL & Ht) Hπ'. unfold Θ_n in HL. simpl in HL. rewrite lookup_singleton in HL. injection HL as <-.
      assert (τ = P) as -> by (apply (TypeAt_functional _ _ _ _ Ht); apply type_at_exact_spec; reflexivity).
      apply paths_P in Hπ' as ->. by exists 1, 1.
    + exists (cP 1), (cP 1). split_and!; [right; split; [unfold U_g; set_solver|exact Hend_lv]|by apply front_e1|].
      intros τ π' (τR & HL & Ht) Hπ'. unfold Θ_n in HL. simpl in HL. rewrite lookup_singleton in HL. injection HL as <-.
      assert (τ = P) as -> by (apply (TypeAt_functional _ _ _ _ Ht); apply type_at_exact_spec; reflexivity).
      apply paths_P in Hπ' as ->. by exists 1, 1.
  - intros R π E Ho. apply A_g_obs in Ho as (-> & -> & [-> | ->]).
    + exists (cTree 5 0), Tree. split_and!; [exact M_g_e0|tyat| |].
      * intros _. right. by_decide.
      * unfold N_g. set_solver.
    + exists (cP 0), P. split_and!; [exact M_g_e1|tyat| |].
      * intros _. left. exists (cP 1). by apply vwf_g; left.
      * unfold N_g. set_solver.
  - exact Hobs1.
  - intros (π0 & π1 & E & cf & k & Hπ & Ho & Hf & Hk & Hgt).
    assert (Hm : max_idx S_g pρ1 = 1%Z) by reflexivity. rewrite Hm in Hgt.
    apply A_g_obs in Ho as (_ & -> & [-> | ->]).
    + simpl in Hπ. subst π1. apply front_e0 in Hf as ->.
      assert (H0 : root_at (cTree 5 0) [κ1] = Some 0) by reflexivity. rewrite H0 in Hk. injection Hk as <-. lia.
    + simpl in Hπ. assert (π1 = []) as -> by (destruct π1; [done|discriminate]).
      apply front_e1 in Hf as ->.
      assert (H0 : root_at (cP 1) [] = Some 1) by reflexivity. rewrite H0 in Hk. injection Hk as <-. lia.
  - intros H. destruct (H _ _ _ lu Hobs1 ltac:(unfold N_g, U_g; set_solver) eq_refl (ex_intro _ _ M_g_lu)) as (_ & Hall).
    destruct (Hall (cP 2) (cP 1) P [] ltac:(right; split; [unfold U_g; set_solver|exact Hend_lu])
      ltac:(by apply front_e1) ltac:(tyat) ltac:(constructor)) as (kb & kf & Hkb & Hkf & Hle).
    unfold root_at in Hkb, Hkf. simpl in Hkb, Hkf. injection Hkb as <-. injection Hkf as <-. lia.
  - intros H. destruct (H lu ltac:(unfold N_g; set_solver)) as (c & Hc & Hun).
    rewrite (MRes_functional _ _ _ _ M_g_unique Hc M_g_lu) in Hun. apply Hun. by_decide.
Qed.
