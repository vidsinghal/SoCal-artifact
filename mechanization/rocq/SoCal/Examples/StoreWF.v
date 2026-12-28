(** * Store and configuration well-formedness examples

    - **Complete well-formed configurations:** [ex_cfgwf_node] and
      [ex_cfgwf_f], the initial configurations of Examples.Admission's
      admitted [prog_node] and [prog_f]; [ex_boot_member_front] and
      [ex_boot_straddler], the former's member-front clause applied at the
      factored path [(Node,1)] and its straddler clause at the root entry.
    - **Isolated predicate examples** (no configuration is claimed well
      formed), mostly at the store [St_node] holding [Node(MkP, Leaf,
      Leaf)]: [ex_front_entry_unwritten]; claims-cover, node-order,
      member-front (also strict), cursor-cut and straddler, each accepted
      and rejected;
      entry-max rejected; the nursery-cross pair; and
      [ex_uses_across_positions].
    - **A source gap:** [ex_sort_not_preserved], a valid derivation whose
      input allocation environment is of its sort and whose output is not
      (a zero-clause [case]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv Chains Typing Results.Typing
  Dynamic Results.Dynamic Admission Results.Admission Coherent Results.InitPrereq Alloc Results.Alloc
  Results.AllocInit StoreWF Results.StoreWF Results.InitCfg
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.Dynamic
  Examples.Alloc Examples.TypingMore.

(** ** A complete well-formed configuration *)

(** [⊢ ⟨Θb; ε; {Lb^{Rb} ↦ ⟨0⟩ (Node,1, ⟨0⟩)}; e1⟩ : Tree], from the admission witness. *)
Example ex_cfgwf_node : CfgWF DD [] bN Θb [] (init_menv DD bN) e1 Tree ∧ WLog (AllocPos DD Θb (init_menv DD bN)) [].
Proof. split; [apply (lem_initial_cfgwf _ _ _ _ _ _ ex_admitted_node)|apply (initial_wlog _ _ _ _ _ _ ex_admitted_node)]. Qed.

(** Its member-front clause, applied at the factored path [(Node,1)]: the
    pending entry [Lb^{Rb.(Node,1)}] is a member at its own position, so the
    clause yields a boundary and a frontier with [kb ≤ kf] at the root path;
    both are [⟨0⟩] there. *)
Example ex_boot_member_front :
  ∃ A0 N0, MkLoc Lb pRN ∈ N0 ∧ Observe DD Θb A0 Rb [κ1] (OLoc (MkLoc Lb pRN)) ∧
    ∃ cb cf kb kf, MemBoundary DD Θb [] (init_menv DD bN) N0 ∅ (MkLoc Lb pRN) cb ∧
      Front DD Θb [] (init_menv DD bN) N0 (MkLoc Lb pRN) cf ∧
      root_at cb [] = Some kb ∧ root_at cf [] = Some kf ∧ kb ≤ kf ∧ kf = 0.
Proof.
  destruct (init_main _ _ _ _ _ _ ex_admitted_node) as (ks & k & A0 & N0 & Oc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & HN).
  pose proof (init_storewf _ _ _ _ _ _ ex_admitted_node A0 N0 HA HN) as Hs.
  destruct Hs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmf & _).
  pose proof (init_front_entry _ _ _ _ _ _ ex_admitted_node N0 [κ1] HN PathOf_Tree_N1) as (Hin & c & Hzc & Hf & H0).
  assert (Ho : Observe DD Θb A0 Rb [κ1] (OLoc (MkLoc Lb pRN))).
  { destruct HA as (τR & HL & HA). apply (Observe_proper _ _ _ _ _ HA). unfold Θb in HL. injection HL as <-.
    exists Tree. split_and!; [done|apply PathOf_Tree_N1|]. right. eexists _, Lb. split_and!; [done| |done].
    unfold fam_const. rewrite decide_True; [done|apply PathOf_Tree_N1]. }
  assert (Hd : MDef DD Θb (init_menv DD bN) (MkLoc Lb pRN)) by (exists c; exact (proj1 (init_front _ _ _ N0 _ _ Hin) Hf)).
  destruct (Hmf Rb [κ1] (MkLoc Lb pRN) (MkLoc Lb pRN) Ho (elem_of_union_l _ _ _ Hin) eq_refl Hd)
    as ((cb & cf & Hb & Hf') & Hle).
  destruct (Hle cb cf P [] Hb Hf') as (kb & kf & Hkb & Hkf & Hk); [tyat|constructor|].
  exists A0, N0. split_and!; [done|done|]. exists cb, cf, kb, kf. split_and!; try done.
  (* the frontier is unique: it is [c], with root index 0 *)
  apply (proj1 (init_front _ _ _ N0 _ _ Hin)) in Hf'. apply (proj1 (init_front _ _ _ N0 _ _ Hin)) in Hf.
  rewrite (MRes_functional _ _ _ _ (init_atoms_unique prog_node bN) Hf' Hf) in Hkf. unfold root_at in Hkf. simpl in Hkf.
  rewrite H0 in Hkf. by injection Hkf as <-.
Qed.

(** Straddler's antecedent fires at the root entry [Lb^{Rb}]: the root
    member spans, its atom pending again at [(Node,1)], and the clause
    gives the entry as its own chain root. *)
Example ex_boot_straddler :
  ∃ A0 N0, Observe DD Θb A0 Rb [] (OLoc (MkLoc Lb pR)) ∧ MkLoc Lb pR ∈ N0 ∧ Spans DD Θb N0 Lb pR ∧
    ChainRoot {[loc_root Lb Rb := LStart Rb Tree]} (MkLoc Lb pR) (MkLoc Lb pR).
Proof.
  pose proof ex_admitted_node as Ha.
  destruct (init_main _ _ _ _ _ _ Ha) as (ks & k & A0 & N0 & Oc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & HN).
  pose proof (init_storewf _ _ _ _ _ _ Ha A0 N0 HA HN) as Hs.
  destruct Hs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hst & _).
  assert (Ho : Observe DD Θb A0 Rb [] (OLoc (MkLoc Lb pR))).
  { destruct HA as (τR & HL & HA). apply (Observe_proper _ _ _ _ _ HA). unfold Θb in HL. injection HL as <-.
    exists Tree. split_and!; [done|constructor|]. right. eexists _, Lb. split_and!; [done| |done].
    unfold fam_const. rewrite decide_True; [done|constructor]. }
  assert (Hr : MkLoc Lb pR ∈ N0) by (by destruct (init_front_entry _ _ _ _ _ _ Ha N0 [] HN ltac:(constructor)) as [? _]).
  assert (HrN : MkLoc Lb pRN ∈ N0) by (by destruct (init_front_entry _ _ _ _ _ _ Ha N0 [κ1] HN PathOf_Tree_N1) as [? _]).
  assert (Hsp : Spans DD Θb N0 Lb pR).
  { exists [κ1], Tree. split_and!; [done| |apply PathOf_Tree_N1|exact HrN]. exists Tree. split; [reflexivity|constructor]. }
  exists A0, N0. split_and!; try done.
  apply (Hst Rb [] (MkLoc Lb pR) (MkLoc Lb pR) Ho Hr eq_refl Hsp).
Qed.

(** ** Isolated predicate examples *)

(** A nonpending entry whose frontier exists by the unwritten branch:
    [Lq^{ρ0} ↦ ⟨3⟩ …] names [ρ0[3]], unwritten in [St_node]. *)
Example ex_front_entry_unwritten :
  Observe DD Θ_n A_u (MkRegion 0) [] (OLoc (MkLoc Lq ρ0)) ∧
  ∃ c, Front DD Θ_n St_node M_u ∅ (MkLoc Lq ρ0) c ∧ c = cTree 3 1.
Proof.
  assert (Ho : Observe DD Θ_n A_u (MkRegion 0) [] (OLoc (MkLoc Lq ρ0))).
  { exists Tree. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD Tree Lq), Lq. split_and!; [done| |done].
    unfold fam_const. rewrite decide_True; [done|constructor]. }
  split; [done|]. assert (Hwo : WriteOnce St_node) by by_decide. destruct (front_at_entry _ _ _ _ _ _ _ Hwo ex_nonpending_unwritten Ho) as [c Hc].
  exists c. split; [done|].
  apply (Front_functional (DD := DD) (Θ := Θ_n) St_node M_u ∅ (MkLoc Lq ρ0)); [apply DD_wf| |done|].
  - intros l1 l2 c1 c2 H1 H2 _. unfold M_u in H1, H2.
    apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _].
  - apply Front_failed; [by_decide|apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]|].
    intros (τ & c1 & _ & Hv). eapply (no_traversal_unwritten St_node ρ0 (cTree 3 1) τ); [by_decide|by exists c1].
Qed.

Lemma M_n_unique : MAtomsUnique M_n.
Proof.
  intros l1 l2 c1 c2 H1 H2 _. unfold M_n in H1, H2.
  apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _].
Qed.

(** Stamp ordering at every node of [Node(MkP, Leaf, Leaf)]'s traversal: the
    root tag [ρ0[0]] is written last (stamp 3), after the payload (0) and
    the two leaves (1, 2); the other nodes read only their own root. *)
Example ex_node_order : NodeOrder DD Θ_n St_node M_n {[ls0]}.
Proof.
  apply NodeOrder_intro; [apply DD_wf|apply M_n_unique|]. intros lu Hlu. apply elem_of_singleton in Hlu as ->.
  destruct ex_node as (Hv & Hc & _).
  exists (cTree 0 0), Tree, (cTree 3 1), (node ρ0 0 0). split_and!; [apply ls0_res|tyat|done|done|].
  intros t' a Ht' Ha Hne. simpl in Ht'. list_mem Ht'; subst; simpl in *.
  - (* the root: [ρ0[0]] at stamp 3 *)
    exists 3. assert (Ha' : a = MkAddr ρ1 0 ∨ a = MkAddr ρ0 1 ∨ a = MkAddr ρ0 2) by set_solver.
    destruct Ha' as [Ha'|[Ha'|Ha']]; subst a; [exists 0|exists 1|exists 2]; (split; [by eexists|split; [by eexists|lia]]).
  - exfalso. apply Hne. set_solver.
  - exfalso. apply Hne. set_solver.
  - exfalso. apply Hne. set_solver.
Qed.

(** Member-front at a nonempty store: the consumable member [Ls0^{ρ0}]'s
    boundary (its traversal end [⟨3⟩ (Node,1, ⟨1⟩)]) against the nonpending
    entry [Lq^{ρ0}]'s frontier ([⟨3⟩ (Node,1, ⟨1⟩)], by failure), at both
    paths of [Tree]. *)
Definition M_mf : MEnv := {[ls0 := cTree 0 0; MkLoc Lq ρ0 := cTree 3 1]}.

Lemma M_mf_unique : MAtomsUnique M_mf.
Proof.
  intros l1 l2 c1 c2 H1 H2 Ha. unfold M_mf in H1, H2.
  apply lookup_insert_Some in H1 as [[<- _]|[_ H1]]; apply lookup_insert_Some in H2 as [[<- _]|[_ H2]]; try done;
    try (apply lookup_singleton_Some in H1 as [<- _]); try (apply lookup_singleton_Some in H2 as [<- _]); done.
Qed.

Example ex_member_front_store : MemberFront DD Θ_n St_node A_u M_mf ∅ {[ls0]}.
Proof.
  intros R π E lx (τR & HL & Hp & [(HR & _)|(f & L & HR & Hf & HE)]) Hlx Hpx _.
  { unfold A_u in HR. apply lookup_singleton_Some in HR as [_ [=]]. }
  unfold A_u in HR. apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _].
  injection HE as ->. apply elem_of_union in Hlx as [Hlx|Hlx]; [by apply not_elem_of_empty in Hlx|].
  apply elem_of_singleton in Hlx as ->. unfold ls0 in Hpx. simpl in Hpx. injection Hpx as <-.
  assert (Hr0 : MRes DD Θ_n M_mf ls0 (cTree 0 0)) by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  assert (Hrq : MRes DD Θ_n M_mf (MkLoc Lq ρ0) (cTree 3 1)) by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  assert (He : EndOf DD Θ_n St_node M_mf ls0 (cTree 3 1)).
  { exists (cTree 0 0), Tree. split_and!; [done|tyat|].
    destruct ex_node as (Hv & Hc & _). apply VWF_iff_tree. by exists (node ρ0 0 0). }
  split.
  - exists (cTree 3 1), (cTree 3 1). split.
    + right. split; [set_solver|done].
    + apply Front_failed; [by_decide|done|]. intros (τ & c1 & _ & Hv).
      eapply (no_traversal_unwritten St_node ρ0 (cTree 3 1) τ); [by_decide|by exists c1].
  - intros cb cf τ π' Hb Hf (τR' & HL' & Ht) Hπ'.
    (* the one boundary: the consumable member's end *)
    destruct Hb as [[Hn _]|[_ Hb]]; [by apply not_elem_of_empty in Hn|].
    rewrite (EndOf_functional _ _ _ _ _ DD_wf M_mf_unique Hb He).
    (* the one frontier: the entry's resolution, no traversal existing *)
    destruct Hf as (c0 & Hc0 & [(_ & τ1 & _ & Hv)|(_ & ->)]);
      rewrite (MRes_functional _ _ _ _ M_mf_unique Hc0 Hrq) in *.
    { exfalso. eapply (no_traversal_unwritten St_node ρ0 (cTree 3 1) τ1); [by_decide|by exists cf]. }
    unfold Θ_n in HL'. simpl in HL'. rewrite lookup_singleton in HL'.
    injection HL' as <-. apply TypeAt_nil_inv in Ht as ->. apply paths_Tree in Hπ' as [->| ->].
    + exists 3, 3. done.
    + exists 1, 1. done.
Qed.

(** ** Rejections *)

Notation Lx' := (MkAtom 90).
Notation Ly' := (MkAtom 91).
Definition lx' : Loc := MkLoc Lx' ρ0.
Definition ly' : Loc := MkLoc Ly' ρ0.

(** A strict lead reversed below it: [x] leads [y] at [ε] ([0 < 1]) but
    trails at [(Node,1)] ([1 > 0]). *)
Definition M_nc : MEnv := {[lx' := cTree 0 1; ly' := cTree 1 0]}.

Example ex_nursery_cross_strict : ¬ NurseryCross DD Θ_n M_nc {[lx'; ly']}.
Proof.
  intros H.
  assert (Hx : MRes DD Θ_n M_nc lx' (cTree 0 1)) by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  assert (Hy : MRes DD Θ_n M_nc ly' (cTree 1 0)) by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  specialize (H lx' ly' (cTree 0 1) (cTree 1 0) Tree [] [κ1] 0 1 1 0 ltac:(set_solver) ltac:(set_solver)
    eq_refl Hx Hy ltac:(tyat) ltac:(constructor) PathOf_Tree_N1 eq_refl eq_refl eq_refl eq_refl ltac:(lia)).
  lia.
Qed.

(** Equal indices at [ε] impose nothing below: [x] and [y] agree at [ε] and
    reverse at [(Node,1)], and the clause holds. *)
Definition M_ne : MEnv := {[lx' := cTree 0 1; ly' := cTree 0 0]}.

Lemma M_ne_res l c : MRes DD Θ_n M_ne l c → l = lx' ∨ l = ly' → loc_pos l = ρ0 →
  (l = lx' ∧ c = cTree 0 1) ∨ (l = ly' ∧ c = cTree 0 0).
Proof.
  intros (π0 & π1 & τR & τ0 & c0 & HM & Hp & _ & _ & _ & Hc) Hl Hpos.
  rewrite Hpos in HM, Hp. simpl in Hp. destruct π0; [|done]. destruct π1; [|done]. simpl in Hc. injection Hc as <-.
  unfold M_ne in HM. destruct Hl as [->| ->]; simpl in HM.
  - rewrite lookup_insert in HM. injection HM as <-. by left.
  - rewrite lookup_insert_ne in HM by done. rewrite lookup_singleton in HM. injection HM as <-. by right.
Qed.

Example ex_nursery_cross_equal : NurseryCross DD Θ_n M_ne {[lx'; ly']}.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  assert (Hxs : x = lx' ∨ x = ly') by set_solver. assert (Hys : y = lx' ∨ y = ly') by set_solver.
  assert (Hpx : loc_pos x = ρ0) by (destruct Hxs as [Hxs|Hxs]; by subst x).
  assert (Hpy : loc_pos y = ρ0) by (by rewrite <-Hp).
  rewrite Hpx in HT.
  assert (τ = Tree) as Hτ by (destruct HT as (τR & HL & Ht); unfold Θ_n in HL; simpl in HL;
    rewrite lookup_singleton in HL; injection HL as <-; by apply TypeAt_nil_inv in Ht). subst τ.
  assert (Hrx : cur_idx cx = 0) by (destruct (M_ne_res _ _ Hcx Hxs Hpx) as [[_ Hc]|[_ Hc]]; by subst cx).
  assert (Hry : cur_idx cy = 0) by (destruct (M_ne_res _ _ Hcy Hys Hpy) as [[_ Hc]|[_ Hc]]; by subst cy).
  apply paths_Tree in Hπ1 as [Hπ1|Hπ1]; subst π1.
  - (* at [ε] the two agree: no strict lead *)
    unfold root_at in H1, H2. simpl in H1, H2. injection H1 as <-. injection H2 as <-. lia.
  - (* at [(Node,1)] the only extension is itself *)
    apply paths_Tree in Hπ2 as [Hπ2|Hπ2]; [destruct π3; discriminate|].
    destruct π3; [|discriminate]. rewrite app_nil_r in H3, H4. rewrite H1 in H3. rewrite H2 in H4.
    injection H3 as <-. injection H4 as <-. lia.
Qed.

(** Predecessor uses are counted over all of [dom C]: two entries at
    different positions both naming the pending [lx'] violate the count. *)
Definition C_uses : CEnv := {[MkLoc L1' ρ0 := LAdvTags lx' Node; MkLoc L2' ρ1 := LAfter (MkLTy P lx')]}.

Example ex_uses_across_positions : ¬ ChainsUses C_uses {[lx']}.
Proof.
  intros H. specialize (H lx' (MkLoc L1' ρ0) (MkLoc L2' ρ1) (LAdvTags lx' Node) (LAfter (MkLTy P lx'))
    ltac:(set_solver) ltac:(reflexivity) ltac:(reflexivity) eq_refl eq_refl). discriminate H.
Qed.

(** ** A configuration with a declared function *)

(** [prog_f]'s initial configuration: cfgwf:tcfun is checked at its one
    function. *)
Example ex_cfgwf_f :
  CfgWF (top_decls prog_f) (top_funs prog_f) bN Θf [] (init_menv (top_decls prog_f) bN) (top_main prog_f) (lty_ty tT).
Proof. apply (lem_initial_cfgwf _ _ _ _ _ _ ex_admitted_f). Qed.

(** ** Nonempty-store examples and further rejections *)

Lemma obs_u : Observe DD Θ_n A_u (MkRegion 0) [] (OLoc (MkLoc Lq ρ0)).
Proof.
  exists Tree. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD Tree Lq), Lq. split_and!; [done| |done].
  unfold fam_const. rewrite decide_True; [done|constructor].
Qed.

(** Every allocated position of [M_n] is [ρ0] or [ρ0.(Node,1)]. *)
Lemma M_n_alloc ρ : AllocPos DD Θ_n M_n ρ → ρ = ρ0 ∨ ρ = ρ1.
Proof.
  intros (Lx & c & π0 & π1 & τR & τ0 & c0 & HM & Hp & HL & Ht & Hπ & _). unfold M_n in HM.
  apply lookup_singleton_Some in HM as [Hl _]. injection Hl as Hr Hπ0. subst π0.
  destruct ρ as [R p]. simpl in *. subst R.
  unfold Θ_n in HL. rewrite lookup_singleton in HL. injection HL as <-.
  apply TypeAt_nil_inv in Ht as ->. apply paths_Tree in Hπ as [-> | ->]; subst p; [by left|by right].
Qed.

(** Claims-cover at [St_node]: the consumable [ls0]'s interval
    [M(ls0)(π') ≤ i < EndOf(ls0)(π')] covers every written index, at
    [ρ0] ([0 ≤ i < 3]) and at [ρ0.(Node,1)] ([0 ≤ i < 1]). *)
Example ex_claims_cover : ClaimsCover DD Θ_n St_node M_n {[ls0]}.
Proof.
  assert (He : EndOf DD Θ_n St_node M_n ls0 (cTree 3 1)).
  { exists (cTree 0 0), Tree. split_and!; [apply ls0_res|tyat|]. destruct ex_node as (Hv & Hc & _).
    apply VWF_iff_tree. by exists (node ρ0 0 0). }
  intros ρ i Hρ Hi. apply M_n_alloc in Hρ as [-> | ->].
  - assert (Hw : written_at St_node ρ0 = {[0; 1; 2]}) by by_decide. rewrite Hw in Hi.
    assert (Hi' : i = 0 ∨ i = 1 ∨ i = 2) by set_solver.
    exists ls0, [], Tree, (cTree 0 0), (cTree 3 1), 0, 3.
    split_and!; first [done|set_solver|tyat|constructor|apply ls0_res|lia].
  - assert (Hw : written_at St_node ρ1 = {[0]}) by by_decide. rewrite Hw in Hi. apply elem_of_singleton in Hi as ->.
    exists ls0, [κ1], Tree, (cTree 0 0), (cTree 3 1), 0, 1.
    split_and!; first [done|set_solver|tyat|apply PathOf_Tree_N1|apply ls0_res|lia].
Qed.

(** Without the claim, [ρ0[0]] is written but uncovered. *)
Example ex_claims_cover_reject : ¬ ClaimsCover DD Θ_n St_node M_n ∅.
Proof.
  intros H. destruct (H ρ0 0) as (lu & _ & _ & _ & _ & _ & _ & Hlu & _); [exists Ls0, (cTree 0 0); apply ls0_res|by_decide|].
  by apply not_elem_of_empty in Hlu.
Qed.

(** Node-order rejected: the same tree [Node(MkP, Leaf, Leaf)] at a store
    whose root tag [ρ0[0]] is written first (stamp 0), before the payload
    (stamp 1) that its node reads. *)
Definition St_early : Store :=
  [(MkAddr ρ0 0, Node); (MkAddr ρ1 0, MkP); (MkAddr ρ0 1, Leaf); (MkAddr ρ0 2, Leaf)].

Example ex_node_order_reject : ¬ NodeOrder DD Θ_n St_early M_n {[ls0]}.
Proof.
  intros H. assert (Hv : Valid DD St_early (node ρ0 0 0)).
  { apply node_valid; (split; [by_decide|]); [by exists 0|by exists 1|by exists 2|by exists 3]. }
  destruct (H ls0 (cTree 0 0) Tree (cTree 3 1) (node ρ0 0 0) (node ρ0 0 0) ltac:(set_solver) ls0_res ltac:(tyat)
    Hv eq_refl ltac:(apply elem_of_list_here) (MkAddr ρ1 0)) as (n0 & n & (K0 & H0) & (K & H1) & Hlt).
  - destruct ex_node as (_ & _ & Hr). rewrite Hr. set_solver.
  - simpl. intros [=].
  - unfold node in H0. simpl in H0. destruct n0 as [|[|[|[|n0]]]]; destruct n as [|[|[|[|n]]]]; simpl in H0, H1;
    try lia; try discriminate H0; try discriminate H1; unfold ρ1, pos_child, pos_extend in *; simpl in *; congruence.
Qed.

(** Member-front with strict inequalities at both paths: a pending member
    [lx' ↦ ⟨2⟩ (Node,1, ⟨0⟩)] behind the nonpending entry [Lq^{ρ0}]'s
    frontier [⟨3⟩ (Node,1, ⟨1⟩)]. *)
Definition M_ms : MEnv := {[lx' := cTree 2 0; MkLoc Lq ρ0 := cTree 3 1]}.

Example ex_member_front_strict : MemberFront DD Θ_n St_node A_u M_ms {[lx']} ∅.
Proof.
  intros R π E lx (τR & HL & Hp & [(HR & _)|(f & L & HR & Hf & HE)]) Hlx Hpx _.
  { unfold A_u in HR. apply lookup_singleton_Some in HR as [_ [=]]. }
  unfold A_u in HR. apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _].
  injection HE as ->. apply elem_of_union in Hlx as [Hlx|Hlx]; [|by apply not_elem_of_empty in Hlx].
  apply elem_of_singleton in Hlx as ->. unfold lx' in Hpx. simpl in Hpx. injection Hpx as <-.
  assert (Hrx : MRes DD Θ_n M_ms lx' (cTree 2 0)) by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  assert (Hrq : MRes DD Θ_n M_ms (MkLoc Lq ρ0) (cTree 3 1)) by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  split.
  - exists (cTree 2 0), (cTree 3 1). split.
    + left. split; [set_solver|done].
    + apply Front_failed; [by_decide|done|]. intros (τ & c1 & _ & Hv).
      eapply (no_traversal_unwritten St_node ρ0 (cTree 3 1) τ); [by_decide|by exists c1].
  - intros cb cf τ π' Hb Hf (τR' & HL' & Ht) Hπ'.
    destruct Hb as [[_ Hb]|[Hu _]]; [|by apply not_elem_of_empty in Hu].
    assert (Hums : MAtomsUnique M_ms).
    { intros l1 l2 c1 c2 H1 H2 Ha. unfold M_ms in H1, H2.
      apply lookup_insert_Some in H1 as [[<- _]|[_ H1]]; apply lookup_insert_Some in H2 as [[<- _]|[_ H2]]; try done;
        try (apply lookup_singleton_Some in H1 as [<- _]); try (apply lookup_singleton_Some in H2 as [<- _]); done. }
    rewrite (MRes_functional _ _ _ _ Hums Hb Hrx).
    destruct Hf as (c0 & Hc0 & [(_ & τ1 & _ & Hv)|(_ & ->)]);
      rewrite (MRes_functional _ _ _ _ Hums Hc0 Hrq) in *.
    { exfalso. eapply (no_traversal_unwritten St_node ρ0 (cTree 3 1) τ1); [by_decide|by exists cf]. }
    unfold Θ_n in HL'. simpl in HL'. rewrite lookup_singleton in HL'.
    injection HL' as <-. apply TypeAt_nil_inv in Ht as ->. apply paths_Tree in Hπ' as [->| ->].
    + exists 2, 3. split_and!; [done|done|lia].
    + exists 0, 1. split_and!; [done|done|lia].
Qed.

(** Entry-max and member-front rejected: a pending member [lx'] at the
    pending entry [Lq^{ρ0}]'s position, ahead of it ([⟨4⟩] against
    [⟨3⟩]). *)
Definition M_ef : MEnv := {[lx' := cTree 4 1; MkLoc Lq ρ0 := cTree 3 1]}.
Definition N_ef : LocSet := {[lx'; MkLoc Lq ρ0]}.

Lemma M_ef_unique : MAtomsUnique M_ef.
Proof.
  intros l1 l2 c1 c2 H1 H2 Ha. unfold M_ef in H1, H2.
  apply lookup_insert_Some in H1 as [[<- _]|[_ H1]]; apply lookup_insert_Some in H2 as [[<- _]|[_ H2]]; try done;
    try (apply lookup_singleton_Some in H1 as [<- _]); try (apply lookup_singleton_Some in H2 as [<- _]); done.
Qed.

Lemma M_ef_x : MRes DD Θ_n M_ef lx' (cTree 4 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.
Lemma M_ef_q : MRes DD Θ_n M_ef (MkLoc Lq ρ0) (cTree 3 1).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

Example ex_entry_max_reject : ¬ EntryMax DD Θ_n A_u M_ef N_ef.
Proof. intros H. specialize (H _ _ _ lx' _ _ obs_u ltac:(unfold N_ef; set_solver) eq_refl M_ef_x M_ef_q). simpl in H. lia. Qed.

Example ex_member_front_reject : ¬ MemberFront DD Θ_n [] A_u M_ef N_ef ∅.
Proof.
  intros H%MemberFront_some. destruct (H _ _ _ lx' obs_u ltac:(unfold N_ef; set_solver) eq_refl (ex_intro _ _ M_ef_x)) as (cb & cf & Hb & Hf & Hle).
  assert (cb = cTree 4 1) as ->.
  { destruct Hb as [[_ Hb]|[Hb _]]; [|by apply not_elem_of_empty in Hb]. exact (MRes_functional _ _ _ _ M_ef_unique Hb M_ef_x). }
  assert (cf = cTree 3 1) as ->.
  { destruct Hf as (c0 & Hc0 & [[Hn _]|[_ ->]]); [exfalso; apply Hn; unfold N_ef; set_solver|].
    exact (MRes_functional _ _ _ _ M_ef_unique Hc0 M_ef_q). }
  destruct (Hle Tree []) as (kb & kf & Hkb & Hkf & Hk); [tyat|constructor|].
  unfold root_at in Hkb, Hkf. simpl in Hkb, Hkf. injection Hkb as <-. injection Hkf as <-. lia.
Qed.

(** Cursor-cut rejected at [St_node]: a pending member at [ρ0] with root
    index 2 has [ρ0[0]] below its boundary and [ρ0[2]] at it, but [ρ0[0]]
    was written last (stamp 3 against 2). *)
Definition M_cc : MEnv := {[lx' := cTree 2 1]}.

Example ex_cursor_cut_reject : ¬ CursorCut DD Θ_n St_node M_cc {[lx']} ∅.
Proof.
  intros H. destruct (H lx' (cTree 2 1) Tree [] [] 2 2 0 2) as (n1 & n2 & (K1 & H1) & (K2 & H2) & Hlt);
    [set_solver|left; split; [set_solver|apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]]
    |tyat|constructor|constructor|reflexivity|reflexivity|by_decide|lia|by_decide|lia|].
  simpl in H1, H2. destruct n1 as [|[|[|[|n1]]]]; destruct n2 as [|[|[|[|n2]]]]; simpl in H1, H2;
    try lia; try discriminate H1; try discriminate H2; unfold ρ1, pos_child, pos_extend in *; simpl in *; congruence.
Qed.

(** Cursor-cut accepted, nonvacuously: at [ρ0[0] · ρ0[1]], the pending
    member at index 1 has [ρ0[0]] below and [ρ0[1]] at its boundary, written
    in that order. *)
Definition St_cc : Store := [(MkAddr ρ0 0, Leaf); (MkAddr ρ0 1, Leaf)].
Definition M_cc' : MEnv := {[lx' := cTree 1 0]}.

Example ex_cursor_cut : CursorCut DD Θ_n St_cc M_cc' {[lx']} ∅.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2.
  assert (lx = lx') as -> by set_solver.
  assert (Hr : MRes DD Θ_n M_cc' lx' (cTree 1 0)) by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  assert (Hu : MAtomsUnique M_cc').
  { intros l1 l2 c1 c2 H1 H2 _. unfold M_cc' in H1, H2.
    apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _]. }
  assert (c = cTree 1 0) as ->.
  { destruct Hb as [[_ Hb]|[Hb _]]; [|by apply not_elem_of_empty in Hb]. exact (MRes_functional _ _ _ _ Hu Hb Hr). }
  assert (τ = Tree) as ->.
  { destruct HT as (τR & HL & Ht). unfold Θ_n in HL. simpl in HL. rewrite lookup_singleton in HL. injection HL as <-.
    by apply TypeAt_nil_inv in Ht. }
  assert (Hw0 : written_at St_cc (Below (loc_pos lx') []) = {[0; 1]}) by by_decide.
  assert (Hw1 : written_at St_cc (Below (loc_pos lx') [κ1]) = ∅) by by_decide.
  apply paths_Tree in Hp1 as [-> | ->]; [|rewrite Hw1 in Hi1; by apply not_elem_of_empty in Hi1].
  apply paths_Tree in Hp2 as [Hp2|Hp2]; simpl in Hp2; subst π3; rewrite ?app_nil_l in *; [|rewrite Hw1 in Hi2; by apply not_elem_of_empty in Hi2].
  rewrite Hw0 in Hi1, Hi2. unfold root_at in Hk1, Hk2. simpl in Hk1, Hk2. injection Hk1 as <-. injection Hk2 as <-.
  assert (i1 = 0) as -> by (assert (i1 = 0 ∨ i1 = 1) by set_solver; lia).
  assert (i2 = 1) as -> by (assert (i2 = 0 ∨ i2 = 1) by set_solver; lia).
  exists 0, 1. split_and!; [by exists Leaf|by exists Leaf|lia].
Qed.

(** Straddler: [lx'] at [ρ0] spans, its atom pending again at
    [ρ0.(Node,1)]. Accepted when the entry [Lq^{ρ0}]'s chain reaches it
    by a field link, rejected at the empty [C]. *)
Definition N_st : LocSet := {[lx'; MkLoc Lx' (Below ρ0 [κ1])]}.
Definition C_st : CEnv := {[MkLoc Lq ρ0 := LAdvField lx' Node 1 (MkLTy P (MkLoc Lx' (Below ρ0 [κ1])))]}.

Lemma spans_lx' : Spans DD Θ_n N_st Lx' ρ0.
Proof. exists [κ1], Tree. split_and!; [done|tyat|apply PathOf_Tree_N1|unfold N_st; set_solver]. Qed.

Example ex_straddler_reject : ¬ Straddler DD Θ_n ∅ A_u N_st.
Proof.
  intros H. specialize (H _ _ _ lx' obs_u ltac:(unfold N_st; set_solver) eq_refl spans_lx').
  inversion H; match goal with Hc : ∅ !! _ = Some _ |- _ => by rewrite lookup_empty in Hc end.
Qed.

Example ex_straddler : Straddler DD Θ_n C_st A_u N_st.
Proof.
  intros R π E x (τR & HL & Hp & [(HR & _)|(f & L & HR & Hf & HE)]) Hx Hpx Hsp.
  { unfold A_u in HR. apply lookup_singleton_Some in HR as [_ [=]]. }
  unfold A_u in HR. apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _].
  injection HE as ->. unfold N_st in Hx. apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_singleton in Hx as ->.
  - simpl in Hpx. injection Hpx as <-. eapply CR_step; [reflexivity|reflexivity|]. apply CR_base.
    intros (l' & K & j & t & Hc). unfold C_st in Hc. by rewrite lookup_singleton_ne in Hc.
  - (* at [ρ0.(Node,1)], of type [P], nothing lies strictly below *)
    exfalso. destruct Hsp as (π' & τ & Hne & HT & Hπ' & _). simpl in Hpx. injection Hpx as <-.
    destruct HT as (τR' & HL' & Ht). unfold Θ_n in HL'. simpl in HL'. rewrite lookup_singleton in HL'. injection HL' as <-.
    assert (τ = P) as ->.
    { eapply TypeAt_functional; [exact Ht|apply Decide.type_at_exact_spec; reflexivity]. }
    by apply paths_P in Hπ'.
Qed.

(** ** The output sort needs clause-completeness *)

(** A valid zero-clause [case] whose input [A] (empty) is of its sort and
    whose output is not: its declared output [Ωbad] holds a family at a
    region outside [dom Θ]. So "a derivation whose input [A] is of its sort
    ends at one that is" fails without clause-completeness;
    [output_aofsort] assumes it. *)
Definition Ωbad : AlCtx := MkAlCtx {[MkRegion 9 := Started (λ _, None)]} ∅ ∅.
Definition tbad : rtree TLabel :=
  RNode (MkTLabel (RCase (MkLTy T7 lu)) (JExp (MkEJ Θz Gz Ωc (ECase (VVar vu) []) tw Ωbad)))
    [leaf RVar (MkEJ Θz Gz Ωc (EVal (VVar vu)) (MkLTy T7 lu) Ωc)].

Example ex_sort_not_preserved :
  TValid DD [] tbad ∧ AOfSort DD Θz (ac_A Ωc) ∧ ¬ AOfSort DD Θz (ac_A Ωbad).
Proof.
  split_and!.
  - apply adequacy_Case. split_and!.
    + unfold Rule_Case. simpl. split; [constructor|]. intros K' τs' H. exfalso. ctors_inv H.
    + done.
    + eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl.
      split_and!; [reflexivity|set_solver| |reflexivity]. exists T7. split; [reflexivity|constructor].
    + intros i p k Hp. done.
  - intros R f Hf. simpl in Hf. by rewrite lookup_empty in Hf.
  - intros H. destruct (H (MkRegion 9) (λ _, None)) as (τR & HL & _); [simpl; by rewrite lookup_singleton|].
    unfold Θz in HL. rewrite lookup_singleton_ne in HL; [discriminate|done].
Qed.
