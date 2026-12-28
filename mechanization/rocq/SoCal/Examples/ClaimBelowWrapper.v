(** * lem:claim-below's source wrapper on an actual state

    [ex_claim_below_wrapper] instantiates [lem_claim_below]
    (lem:claim-below's source wrapper, not only [claim_below_core]) at
    [Examples.ClaimBelow]'s [ex_call_child_box] data: the derivation [tCz]
    (a call [f [Lc3^ρ] ()] as the self-recursive child, [ρ =
    R_o.(MkBox,1)]), the store [St4], the map [M4], the root input's
    components ([ΣB0], [CBr], [AB0], [NB0], [UB0]) and [L_x^{ρ.(Node,1)} =
    L_o^{ρ.(Node,1)}]. Every hypothesis is proved, in particular:
    - the write log at the allocated positions ([wlog4]);
    - all fourteen clauses of [StoreWF] ([storewf4]): complete, constraints
      ([creal_St4]), allocation well-formedness (four observed entries:
      two pending, one unwritten nonpending, one traversing), nursery,
      claims-walk / claims-cover / node-order / claims-disjoint (by the
      checked finite checks of [Examples.MaxStamp]), chains (roots: the
      only field link is [Lc1^ρ]; uses; entries), entry-max, cursor-cut
      at all seven boundaries (four pending, three consumable),
      straddler, member-front (the frontier at each observed entry by
      [Front_cases]) and nursery-cross;
    - [SinglyBoundAgainst eCz FDf] at a bootstrap atom and region not in
      the program ([sb_eCz]).
    The returned witnesses are identified ([cx = ⟨0⟩], [τx = P],
    [ce = ⟨1⟩], [co = ⟨2⟩(⟨1⟩)]). This is a state satisfying store
    well-formedness and the wrapper's hypotheses; no [CfgWF] (in particular
    adequacy) is claimed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.StoreWF Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope Results.Dynamic
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimBelow
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow.
From SoCal Require Import LocAction Results.LocAction.
From SoCal Require Examples.MaxStamp.

Module MS := Examples.MaxStamp.

Notation vleaf := Examples.Traversal.leaf.
Notation pN := (MkPos Ro [κB1; κN1]).
Notation pB2 := (MkPos Ro [κB2]).
Notation lc3N := (MkLoc Lc3 (MkPos Ro [κB1; κN1])).

(** ** Resolutions at [M4] *)

Lemma M4_res_lpB : MRes DD Θh M4 lpB (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.

Lemma M4_res_lc3N : MRes DD Θh M4 lc3N (cP 1).
Proof.
  exists [κB1], [κN1], Box, Tree, (cTree 2 1). split_and!; [reflexivity|reflexivity|reflexivity| |apply PathOf_Tree_N1|reflexivity].
  apply type_at_exact_spec; reflexivity.
Qed.

Ltac tag_at4 := split; [exact St4_wo|first [by exists 0|by exists 1|by exists 2]].

Lemma vwf_lpB : VWF DD St4 pB2 (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (mkp pB2 0). split; [apply mkp_valid; tag_at4|reflexivity]. Qed.

Lemma vwf_lc2 : VWF DD St4 ρB (cTree 1 1) Tree (cTree 2 1).
Proof. apply VWF_iff_tree. exists (vleaf ρB 1 1). split; [apply leaf_valid; tag_at4|reflexivity]. Qed.

(** The consumable members with their traversals. *)
Definition ms4 : list MS.mem :=
  [MS.Mem loutN (cP 0) P (cP 1) (mkp pN 0); MS.Mem lc2 (cTree 1 1) Tree (cTree 2 1) (vleaf ρB 1 1);
   MS.Mem lpB (cP 0) P (cP 1) (mkp pB2 0)].

Lemma ms4_locs : MS.locs ms4 = UB0.
Proof. unfold MS.locs, UB0. simpl. set_solver. Qed.

Lemma ms4_ok : Forall (MS.MemOK Θh St4 M4) ms4.
Proof.
  apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_cons; split; [|apply Forall_nil_2]]].
  - split_and!; [exact M4_res_loutN|tyat|apply mkp_valid; tag_at4|reflexivity].
  - split_and!; [exact M4_res_lc2|tyat|apply leaf_valid; tag_at4|reflexivity].
  - split_and!; [exact M4_res_lpB|tyat|apply mkp_valid; tag_at4|reflexivity].
Qed.

(** Every boundary: [M] at the pending members, [EndOf] at the consumable ones. *)
Lemma bound_cases lx c :
  lx ∈ NB0 ∪ UB0 → MemBoundary DD Θh St4 M4 NB0 UB0 lx c →
  (lx = lo0 ∧ c = cBox 0 0 0 0) ∨ (lx = lout ∧ c = cTree 0 0) ∨ (lx = lc1 ∧ c = cTree 0 1) ∨
  (lx = lc3 ∧ c = cTree 2 1) ∨ (lx = loutN ∧ c = cP 1) ∨ (lx = lc2 ∧ c = cTree 2 1) ∨ (lx = lpB ∧ c = cP 1).
Proof.
  intros _ [[Hn Hc]|[Hu He]].
  - unfold NB0 in Hn. set_unfold in Hn. destruct Hn as [[[->| ->]| ->]| ->].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc M4_res_lo0).
    + right; left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc M4_res_lout).
    + right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc1).
    + right; right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3).
  - rewrite <-ms4_locs in Hu. destruct (MS.locs_elem _ _ Hu) as (m & Hm & <-).
    pose proof (MS.MemOK_EndOf _ _ _ _ (proj1 (Forall_forall _ _) ms4_ok m Hm)) as He'.
    rewrite (EndOf_functional _ _ _ _ _ DD_wf M4_unique He He').
    unfold ms4 in Hm. list_mem Hm; subst m; simpl; tauto.
Qed.

(** ** The observed entries *)

Lemma obs_cases R π E :
  Observe DD Θh AB0 R π (OLoc E) →
  (R = Ro ∧ π = [] ∧ E = lo0) ∨ (R = Ro ∧ π = [κB1] ∧ E = lc3) ∨ (R = Ro ∧ π = [κB1; κN1] ∧ E = lc3N) ∨
  (R = Ro ∧ π = [κB2] ∧ E = lpB).
Proof.
  intros (τR & HΘ & Hp & [(HA & _)|(f & L & HA & Hf & HE)]).
  - unfold AB0 in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold AB0 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
    unfold Θh in HΘ. rewrite lookup_insert_ne, lookup_insert_ne, lookup_singleton in HΘ by done. injection HΘ as <-.
    injection HE as ->. apply paths_Box in Hp as [->|[->|[->| ->]]]; [left|right; left|right; right; left|right; right; right];
      (split_and!; [done|done|]); compute in Hf; injection Hf as <-; reflexivity.
Qed.

Lemma Front_cases E cf :
  (E = lo0 ∨ E = lc3 ∨ E = lc3N ∨ E = lpB) → Front DD Θh St4 M4 NB0 E cf →
  (E = lo0 ∧ cf = cBox 0 0 0 0) ∨ (E = lc3 ∧ cf = cTree 2 1) ∨ (E = lc3N ∧ cf = cP 1) ∨ (E = lpB ∧ cf = cP 1).
Proof.
  intros HE (c0 & Hc0 & [(Hn & τ & HT & Hv)|(Hcond & ->)]).
  - destruct HE as [->|[->|[->| ->]]].
    + exfalso. apply Hn. unfold NB0. set_solver.
    + exfalso. apply Hn. unfold NB0. set_solver.
    + exfalso. rewrite (MRes_functional _ _ _ _ M4_unique Hc0 M4_res_lc3N) in Hv.
      apply VWF_root_written in Hv. revert Hv. by_decide.
    + right; right; right. split; [done|].
      rewrite (MRes_functional _ _ _ _ M4_unique Hc0 M4_res_lpB) in Hv.
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]).
      exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo Hv vwf_lpB).
  - destruct HE as [->|[->|[->| ->]]].
    + left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc0 M4_res_lo0).
    + right; left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc0 M4_res_lc3).
    + right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc0 M4_res_lc3N).
    + exfalso. rewrite (MRes_functional _ _ _ _ M4_unique Hc0 M4_res_lpB) in Hcond.
      destruct Hcond as [HN|[_ Hno]]; [revert HN; unfold NB0; by_decide|].
      apply Hno. exists P, (cP 1). split; [tyat|exact vwf_lpB].
Qed.

(** ** The fourteen clauses *)

Lemma complete4 : Complete DD Θh St4 M4 ΣB0.
Proof.
  intros l Hl. unfold ΣB0 in Hl. set_unfold in Hl. destruct Hl as [[->| ->]| ->].
  - exists (cP 0). split; [exact M4_res_loutN|]. exists P, (cP 1). split; [tyat|exact vwf_loutN].
  - exists (cTree 1 1). split; [exact M4_res_lc2|]. exists Tree, (cTree 2 1). split; [tyat|exact vwf_lc2].
  - exists (cP 0). split; [exact M4_res_lpB|]. exists P, (cP 1). split; [tyat|exact vwf_lpB].
Qed.

Lemma allocwf4 : AllocWF DD Θh St4 M4 AB0 NB0.
Proof.
  split.
  - intros R HR. unfold AB0 in HR. apply lookup_singleton_Some in HR as [_ [=]].
  - intros R π E HO. destruct (obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]].
    + exists (cBox 0 0 0 0), Box. split_and!; [exact M4_res_lo0|tyat| |].
      * intros Hn. exfalso. apply Hn. unfold NB0. set_solver.
      * intros _. unfold EntryPending. by_decide.
    + exists (cTree 2 1), Tree. split_and!; [exact M4_res_lc3|tyat| |].
      * intros Hn. exfalso. apply Hn. unfold NB0. set_solver.
      * intros _. unfold EntryPending. by_decide.
    + exists (cP 1), P. split_and!; [exact M4_res_lc3N|tyat| |].
      * intros _. right. by_decide.
      * intros Hn. exfalso. revert Hn. unfold NB0. by_decide.
    + exists (cP 0), P. split_and!; [exact M4_res_lpB|tyat| |].
      * intros _. left. exists (cP 1). exact vwf_lpB.
      * intros Hn. exfalso. revert Hn. unfold NB0. by_decide.
Qed.

Lemma keys4 l c : M4 !! l = Some c → pos_region (loc_pos l) = Ro.
Proof. intros Hl. unfold M4 in Hl. map_cases Hl; reflexivity. Qed.

Lemma walk_cover_order4 :
  ClaimsWalk DD Θh St4 M4 UB0 ∧ ClaimsCover DD Θh St4 M4 UB0 ∧ NodeOrder DD Θh St4 M4 UB0.
Proof.
  rewrite <-ms4_locs. destruct (MS.clauses_of_checks Θh St4 M4 ms4 M4_wf ms4_ok eq_refl _ (λ ρ, MS.alloc_region Θh M4 Ro Box ρ keys4 eq_refl) eq_refl) as (? & ? & ? & _).
  done.
Qed.

Lemma disjoint4 : ClaimsDisjoint DD Θh St4 M4 UB0.
Proof. rewrite <-ms4_locs. exact (MS.disjoint_of_checks Θh St4 M4 ms4 M4_wf ms4_ok eq_refl). Qed.

(** swf:chains: the only field link is [Lc1^ρ = advanceField(L_o^ρ, …)]. *)
Lemma FieldPred_CBr a b : FieldPred CBr a b → a = lout ∧ b = lc1.
Proof.
  intros (_ & K & k & t & Hb). unfold CBr in Hb.
  apply lookup_insert_Some in Hb as [[<- Hb]|[_ Hb]]; [injection Hb as <-; done|].
  apply lookup_insert_Some in Hb as [[<- Hb]|[_ Hb]]; [discriminate Hb|].
  apply lookup_singleton_Some in Hb as [<- Hb]. discriminate Hb.
Qed.

Lemma FieldJoined_CBr ρ x y : FieldJoined CBr ρ x y → x = y ∨ (x = lout ∧ y = lc1) ∨ (x = lc1 ∧ y = lout).
Proof.
  intros (ls & l0 & lk & ((Hne & _ & _) & Hf) & Hh & Hl & Hxy).
  destruct ls as [|a [|b [|c ls]]]; [done| | |].
  - simpl in Hh, Hl. injection Hh as <-. injection Hl as <-. left. by destruct Hxy as [[-> ->]|[-> ->]].
  - simpl in Hh, Hl. injection Hh as <-. injection Hl as <-.
    destruct (FieldPred_CBr _ _ (Hf 0 _ _ eq_refl eq_refl)) as [-> ->]. right. destruct Hxy as [[-> ->]|[-> ->]]; tauto.
  - exfalso. destruct (FieldPred_CBr _ _ (Hf 0 _ _ eq_refl eq_refl)) as [_ ->].
    destruct (FieldPred_CBr _ _ (Hf 1 _ _ eq_refl eq_refl)) as [Hb _]. discriminate Hb.
Qed.

Lemma lout_lc1_joined : FieldJoined CBr ρB lout lc1.
Proof.
  exists [lout; lc1], lout, lc1. split_and!; [|done|done|by left].
  assert (Hp : FieldPred CBr lout lc1) by (split; [done|]; by do 3 eexists).
  split.
  - split_and!; [done|repeat constructor|]. intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done.
    injection Ha as <-. injection Hb as <-. by apply FieldPred_Pred.
  - intros [|[|i]] a b Ha Hb; simpl in Ha, Hb; try done. injection Ha as <-. by injection Hb as <-.
Qed.

Lemma N_res l c : l ∈ NB0 → MRes DD Θh M4 l c →
  (l = lo0 ∧ c = cBox 0 0 0 0) ∨ (l = lout ∧ c = cTree 0 0) ∨ (l = lc1 ∧ c = cTree 0 1) ∨ (l = lc3 ∧ c = cTree 2 1).
Proof.
  intros Hn Hc. unfold NB0 in Hn. set_unfold in Hn. destruct Hn as [[[->| ->]| ->]| ->].
  - left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc M4_res_lo0).
  - right; left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc M4_res_lout).
  - right; right; left. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc1).
  - right; right; right. split; [done|]. exact (MRes_functional _ _ _ _ M4_unique Hc M4_res_lc3).
Qed.

Lemma chains4 : Chains DD Θh CBr AB0 M4 NB0.
Proof.
  split_and!; [|exact uses_CBr|].
  - intros x y cx cy Hx Hy Hp Hcx Hcy.
    destruct (N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
      destruct (N_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
      simpl in Hp; try discriminate Hp; simpl;
      (split; [intros Heq|intros HJ]);
      first [ by apply FieldJoined_refl
            | apply lout_lc1_joined
            | (destruct lout_lc1_joined as (ls & l0 & lk & H1 & H2 & H3 & H4); exists ls, l0, lk;
               split_and!; [exact H1|exact H2|exact H3|destruct H4 as [[-> ->]|[-> ->]]; tauto])
            | reflexivity
            | lia
            | (apply FieldJoined_CBr in HJ; destruct HJ as [HJ|[[HJ1 HJ2]|[HJ1 HJ2]]]; discriminate) ].
  - intros R π E HO HE (l1 & le & Hl1 & Hs).
    destruct (obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      unfold CBr in Hl1; map_cases Hl1; simpl in Hs; injection Hs as Hs; discriminate Hs.
Qed.

Lemma entrymax4 : EntryMax DD Θh AB0 M4 NB0.
Proof.
  intros R π E x cx cE HO Hx Hpx Hcx HcE.
  destruct (obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
    destruct (N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]; simpl in Hpx; try discriminate Hpx.
  - rewrite (MRes_functional _ _ _ _ M4_unique HcE M4_res_lo0). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ M4_unique HcE M4_res_lc3). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ M4_unique HcE M4_res_lc3). simpl. lia.
  - rewrite (MRes_functional _ _ _ _ M4_unique HcE M4_res_lc3). simpl. lia.
Qed.

(** swf:cursor-cut at every boundary, by [MS.cut_ok]. *)
Lemma cut4 : CursorCut DD Θh St4 M4 NB0 UB0.
Proof.
  intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
  apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  destruct (bound_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]]];
    [assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
    |assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
    |assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
    |assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
    |assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat])
    |assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
    |assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat])];
    (refine (MS.cut_ok_sound _ _ _ _ _ _ _ _ _ _ _ Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle); reflexivity).
Qed.

(** swf:member-front: at each observed entry, the members standing there. *)
Definition le_at (cb cf : cursor) (τ : Ty) : bool :=
  forallb (λ π, match root_at cb π, root_at cf π with Some kb, Some kf => bool_decide (kb ≤ kf) | _, _ => false end)
    (paths_of DD τ).

Lemma le_at_sound cb cf τ π : le_at cb cf τ = true → PathOf DD τ π →
  ∃ kb kf, root_at cb π = Some kb ∧ root_at cf π = Some kf ∧ kb ≤ kf.
Proof.
  intros H Hp. apply (paths_of_spec _ _ DD_wf) in Hp. pose proof (MS.forallb_elem _ _ _ H Hp) as H'. simpl in H'.
  destruct (root_at cb π) as [kb|], (root_at cf π) as [kf|]; try done. apply bool_decide_eq_true_1 in H'. by exists kb, kf.
Qed.

Lemma memberfront4 : MemberFront DD Θh St4 AB0 M4 NB0 UB0.
Proof.
  intros R π E lx HO Hlx Hpx _.
  assert (HE : E = lo0 ∨ E = lc3 ∨ E = lc3N ∨ E = lpB).
  { destruct (obs_cases _ _ _ HO) as [(_ & _ & ->)|[(_ & _ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]]; tauto. }
  assert (Hlx' : lx = lo0 ∨ lx = lout ∨ lx = lc1 ∨ lx = lc3 ∨ lx = loutN ∨ lx = lc2 ∨ lx = lpB).
  { unfold NB0, UB0 in Hlx. set_unfold in Hlx. tauto. }
  split.
  - (* existence: the boundary and the frontier named in [bound_cases], [Front_cases] *)
    assert (Hb : ∃ cb, MemBoundary DD Θh St4 M4 NB0 UB0 lx cb).
    { destruct Hlx' as [->|[->|[->|[->|[->|[->| ->]]]]]].
      - exists (cBox 0 0 0 0). left. split; [unfold NB0; set_solver|exact M4_res_lo0].
      - exists (cTree 0 0). left. split; [unfold NB0; set_solver|exact M4_res_lout].
      - exists (cTree 0 1). left. split; [unfold NB0; set_solver|exact M4_res_lc1].
      - exists (cTree 2 1). left. split; [unfold NB0; set_solver|exact M4_res_lc3].
      - exists (cP 1). right. split; [unfold UB0; set_solver|]. exists (cP 0), P. split_and!; [exact M4_res_loutN|tyat|exact vwf_loutN].
      - exists (cTree 2 1). right. split; [unfold UB0; set_solver|]. exists (cTree 1 1), Tree. split_and!; [exact M4_res_lc2|tyat|exact vwf_lc2].
      - exists (cP 1). right. split; [unfold UB0; set_solver|]. exists (cP 0), P. split_and!; [exact M4_res_lpB|tyat|exact vwf_lpB]. }
    destruct Hb as [cb Hb]. exists cb.
    destruct HE as [->|[->|[->| ->]]].
    + exists (cBox 0 0 0 0). split; [done|]. exists (cBox 0 0 0 0). split; [exact M4_res_lo0|]. right. split; [left; unfold NB0; set_solver|done].
    + exists (cTree 2 1). split; [done|]. exists (cTree 2 1). split; [exact M4_res_lc3|]. right. split; [left; unfold NB0; set_solver|done].
    + exists (cP 1). split; [done|]. apply Front_failed; [exact St4_wo|exact M4_res_lc3N|].
      intros (τ & c1 & _ & Hv). apply VWF_root_written in Hv. revert Hv. by_decide.
    + exists (cP 1). split; [done|]. apply (Front_traversal _ _ _ _ (cP 0) P); [|exact M4_res_lpB|tyat|exact vwf_lpB].
      unfold NB0. by_decide.
  - intros cb cf τ π' Hb Hf HT Hπ'.
    destruct (obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]];
      destruct (Front_cases _ _ HE Hf) as [(Hx & ->)|[(Hx & ->)|[(Hx & ->)|(Hx & ->)]]]; try discriminate Hx;
      destruct (bound_cases _ _ Hlx Hb) as [(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]]];
      simpl in Hpx; try discriminate Hpx;
      first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat])
            | assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
      (refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity).
Qed.

(** swf:nursery-cross, by a finite check over the paths of the type. *)
Definition nc_ok (cx cy : cursor) (ps : list Path) : bool :=
  forallb (λ π1, forallb (λ π2,
    match strip_prefix π1 π2 with
    | None => true
    | Some _ =>
        match root_at cx π1, root_at cy π1, root_at cx π2, root_at cy π2 with
        | Some kx1, Some ky1, Some kx2, Some ky2 => negb (bool_decide (kx1 < ky1)) || bool_decide (kx2 ≤ ky2)
        | _, _, _, _ => true
        end
    end) ps) ps.

Lemma nc_ok_sound cx cy τ π1 π3 kx1 ky1 kx2 ky2 :
  nc_ok cx cy (paths_of DD τ) = true → PathOf DD τ π1 → PathOf DD τ (π1 ++ π3) →
  root_at cx π1 = Some kx1 → root_at cy π1 = Some ky1 → root_at cx (π1 ++ π3) = Some kx2 →
  root_at cy (π1 ++ π3) = Some ky2 → kx1 < ky1 → kx2 ≤ ky2.
Proof.
  intros H Hp1 Hp2 H1 H2 H3 H4 Hlt. apply (paths_of_spec _ _ DD_wf) in Hp1, Hp2.
  pose proof (MS.forallb_elem _ _ _ (MS.forallb_elem _ _ _ H Hp1) Hp2) as H'. cbv beta in H'.
  rewrite strip_prefix_app, H1, H2, H3, H4 in H'. rewrite bool_decide_eq_true_2 in H' by done. simpl in H'.
  by apply bool_decide_eq_true_1 in H'.
Qed.

Lemma nurserycross4 : NurseryCross DD Θh M4 NB0.
Proof.
  intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
  destruct (N_res _ _ Hx Hcx) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
    destruct (N_res _ _ Hy Hcy) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]; simpl in Hp; try discriminate Hp;
    first [ assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|tyat])
          | assert (τ = Tree) as -> by (eapply TyAt_functional; [exact HT|tyat]) ];
    (refine (nc_ok_sound _ _ _ _ _ _ _ _ _ _ Hπ1 Hπ2 H1 H2 H3 H4 Hlt); reflexivity).
Qed.

Lemma storewf4 : StoreWF DD Θh ΣB0 CBr AB0 NB0 UB0 M4 St4.
Proof.
  destruct walk_cover_order4 as (Hw & Hc & Hn).
  split_and!; [exact complete4|exact creal_St4|exact allocwf4|exact nursery_St4|exact Hw|exact Hc|exact disjoint4
    |exact chains4|exact entrymax4|exact Hn|exact cut4|exact straddler_NB0|exact memberfront4|exact nurserycross4].
Qed.

Lemma wlog4 : WLog (AllocPos DD Θh M4) St4.
Proof. apply (MS.wlog_root _ M4 Lo Ro Box (cBox 0 0 0 0)); [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|exact St4_wo]. Qed.

Lemma sb_eCz : SinglyBoundAgainst eCz FDf (MkAtom 120) (MkRegion 120).
Proof. by_decide. Qed.

(** ** lem:claim-below, the source wrapper, at [tCz], [St4], [M4] *)
Example ex_claim_below_wrapper :
  StoreWF DD Θh ΣB0 CBr AB0 NB0 UB0 M4 St4 ∧ WLog (AllocPos DD Θh M4) St4 ∧
  SinglyBoundAgainst eCz FDf (MkAtom 120) (MkRegion 120) ∧
  (∃ DC j τs, [κN1] = [MkKey DC j] ∧ InCtors DD Tree DC τs ∧ 1 ≤ j ∧ j ≤ num_factored τs Tree) ∧
  (∃ cx τx ce co, MRes DD Θh M4 loutN cx ∧ TyAt DD Θh (loc_pos loutN) τx ∧ VWF DD St4 (loc_pos loutN) cx τx ce ∧
     MRes DD Θh M4 lc3 co ∧ (∃ iπ, root_at co [κN1] = Some iπ ∧ cur_idx cx < iπ) ∧
     cx = cP 0 ∧ τx = P ∧ ce = cP 1 ∧ co = cTree 2 1) ∧
  (∀ ce co, EndOf DD Θh St4 M4 loutN ce → MRes DD Θh M4 lc3 co → ∀ τπ π'', TypeAt DD Tree [κN1] τπ →
     PathOf DD τπ π'' → ∃ i i', root_at ce π'' = Some i ∧ root_at co ([κN1] ++ π'') = Some i' ∧ i ≤ i') ∧
  (∀ cx co iπ, MRes DD Θh M4 loutN cx → MRes DD Θh M4 lc3 co → root_at co [κN1] = Some iπ → cur_idx cx < iπ).
Proof.
  destruct (lem_claim_below DD FDf tCz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eCz tBx ΩBe St4 M4 (MkAtom 120) (MkRegion 120)
    [0] ts_f [] body_f Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 vf [lc3] [] (MkLTy Tree lc3) ΩBz lo0 Lo [κN1]
    DD_wf wlog4 valid_tCz cc_tCz eq_refl AOfSort_AB0 M4_wf storewf4 sb_eCz out_root_ΩBe
    ltac:(apply observe_spec; reflexivity) eq_refl eq_refl ltac:(reflexivity) eq_refl eq_refl PathOf_Tree_N1
    ltac:(done) ltac:(simpl; unfold UB0; set_solver))
    as (H1 & (cx & τx & ce & co & Hcx & HTx & HV & Hco & _ & Hlt) & Hall1 & Hall2).
  simpl in Hcx, HTx, HV, Hco, Hlt.
  assert (Hcx0 : cx = cP 0) by exact (MRes_functional _ _ _ _ M4_unique Hcx M4_res_loutN). subst cx.
  assert (Hτx : τx = P) by (eapply TyAt_functional; [exact HTx|tyat]). subst τx.
  assert (Hce : ce = cP 1) by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo HV vwf_loutN). subst ce.
  assert (Hco0 : co = cTree 2 1) by exact (MRes_functional _ _ _ _ M4_unique Hco M4_res_lc3). subst co.
  split_and!; [exact storewf4|exact wlog4|exact sb_eCz|exact H1| |exact Hall1|exact Hall2].
  exists (cP 0), P, (cP 1), (cTree 2 1). split_and!; try done.
Qed.
