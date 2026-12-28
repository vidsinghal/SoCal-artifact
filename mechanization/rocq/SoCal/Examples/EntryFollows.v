(** * Entry following, constructor clearing, the closing descent, field projection: examples

    Checked instances of lem:entry-follows ([lem_entry_follows_core],
    [Gen_A_step], [EntryStep], [AReplaces]), lem:constructor-nursery-clear
    ([lem_constructor_nursery_clear], [constructor_removes_family]),
    lem:claim-descends's closing consequences ([descends_closing]) and
    lem:field-projection ([lem_field_projection], [proj_preserved]). The
    derivations are [Examples.ClaimDescends]'s [tBz] (valid, clause
    complete) and [Examples.ClaimMask]'s [tb] (valid, clause complete, a
    T-LetRegion at its root); the stores and maps are [St4]/[M4] ([tBz]'s
    root input) and [St5]/[M5] ([tcB]'s root input). The cores are applied
    with exactly the hypotheses they read; [lem_entry_follows_core] reads
    validity only. Observations are at the root's [Θ]. Which rules can
    produce a step between two boundaries is computed over the tree's
    addresses and boundaries ([steps_in]).

    - [ex_clear_positional] (item 4): at [tBz]'s [Leaf] ([[0]], destination
      [Lc3^ρ], [ρ = R_o.(MkBox,1)]), [L_o^ρ] and [Lc1^ρ] — other atoms at the
      destination's own position — are pending in both [N] and [N'], while
      no member of [N'], on any atom, stands at [ρ.(Node,1)]
      ([lem_constructor_nursery_clear]); [constructor_removes_family] names
      only [Lc3^{ρ.(Node,1)}]. The statement is positional at proper paths.
    - [ex_self_replacement] (item 5): the [Leaf]'s destination [Lc3^ρ] is
      already [A]'s entry at [ρ]; the rule still produces the replacement
      [Lc3^ρ ≺_A^ρ Lc3^ρ] ([AReplaces], [EntryStep] from the root input to
      [In([1])]), and at the edge [In([0]) ◁ Out([0])] both of
      [Gen_A_step]'s alternatives hold. Equal entries are not the absence
      of a producing rule.
    - [ex_descends_closing_box] (item 6): [descends_closing] on
      [ex_descends_box]'s sequence ([n = 1], [L_{s,1} = L_o], [K_z] at
      [[1;1;0;0]]): [A(R_o.ε) = L_o^{R_o} ∈ N] and
      [M(L_o^{R_o})↓(MkBox,1) = M(L_o^ρ) = ⟨0⟩(⟨0⟩)], at the given cursors and
      at every resolution.
    - [ex_field_projection_preserved] (item 7): at [CBk], [St5], [M5] with
      [A(R_o.ε) = L1x^{R_o} = advanceField(L_o^{R_o}, MkBox, 1, …)], [j = 2]:
      [M(L1x) = ⟨0⟩(⟨1⟩(⟨0⟩), ⟨0⟩)] and [M(L_o) = ⟨0⟩(⟨0⟩(⟨0⟩), ⟨0⟩)] differ,
      also at [(MkBox,1)], but agree at [(MkBox,2)] ([proj_preserved]), and
      [lem_field_projection] gives [M(L1x)↓(MkBox,2) = M(L_o^{R_o.(MkBox,2)})].
      [M(L2x)], one link further at index [2 = j], differs there.
    - [ex_let_intermediate] (item 2): across the inner T-Let at [[1]] of
      [tBz], from its input to its second premise's input [[1;1]]: the
      entry at [ρ] goes from [Lc3^ρ] to [L_o^ρ]; every [EntryStep] between
      the two boundaries is produced by the [Node] at [[1;0]], inside the
      first premise, from [Lc3^ρ] to [L_o^ρ]; [Gen_A_step] at
      [In([1;0]) ◁ Out([1;0])] is forced into its replacing alternative;
      [lem_entry_follows_core] returns [L_o^ρ]. From the root input the
      sequence is [Lc3^ρ] (the [Leaf]'s self-replacement), then [L_o^ρ].
    - [ex_local_region] (item 3): on [tb] ([letregion R₅ in …] at the root),
      the entry [L_h^{R_h}] at [R_h.ε] is threaded across the region's
      insertion [In([]) ◁ In([0])] and erasure [Out([0]) ◁ Out([])]; [R₅]
      is outside the root's [Θ] and in [A] only between them. No
      [EntryStep] at all lies between [In([])] and [In([0;0])], so every
      [EntryStep] sequence there is trivial (every source witnessing
      sequence, [WitSeq], too: [Examples.EntryProvenance.exep_local_region_witseq]);
      across the whole tree
      [lem_entry_follows_core] returns [L_h^{R_h}].
    - [ex_rootU_free_letloc] (optional; root-atom item 1's [U] case,
      [rootU_free]) on [tBz], which has two [letloc]s: [Lc2] and [L_o]
      (root [U]) are free; [L1x], bound at [[1;1]], is not. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimDescendsFull
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends.
From SoCal Require Examples.PendingOut Examples.ClaimMask.

(** ** Shared facts on [tBz]'s root input *)

Lemma M4_keys : MKeysTyped DD Θh M4.
Proof.
  intros l c Hl. unfold M4 in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|first [constructor|apply type_at_exact_spec; reflexivity]|
    first [apply cBox_IsCursor|apply cTree_IsCursor]].
Qed.

Lemma M4_wf : MWF DD Θh M4.
Proof. split; [exact M4_keys|exact M4_unique]. Qed.

Lemma St4_wo : WriteOnce St4.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma uses_CBr : ChainsUses CBr NB0.
Proof.
  intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold CBr in H1, H2. map_cases H1; map_cases H2; simpl in S1, S2;
    congruence.
Qed.

Lemma IEP_tBz : IsExpOrPat (tconcl tBz).
Proof. exact I. Qed.

Lemma theta_tBz : judg_theta (tconcl tBz) = Θh.
Proof. reflexivity. Qed.

Lemma rule_tBleaf : Rule_Data DD [] [] []
  (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) (MkAlCtx AB0 NB0 UB0) (EData Leaf lc3 []) (MkLTy Tree lc3) (MkAlCtx AB0 NBz UBz)).
Proof. pose proof valid_tBleaf as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr. Qed.

(** ** 4. Constructor clearing is positional *)

Example ex_clear_positional :
  lout ∈ NB0 ∧ lc1 ∈ NB0 ∧ lout ∈ NBz ∧ lc1 ∈ NBz ∧ loc_pos lout = loc_pos lc3 ∧ loc_pos lc1 = loc_pos lc3 ∧
  loc_atom lout ≠ loc_atom lc3 ∧ loc_atom lc1 ≠ loc_atom lc3 ∧ lc3 ∈ NB0 ∧ lc3 ∉ NBz ∧
  (∀ x, x ∈ NBz → loc_pos x ≠ pos_extend (loc_pos lc3) [κN1]) ∧
  MkLoc Lc3 (pos_extend (loc_pos lc3) [κN1]) ∉ NBz ∧ MkLoc Lo (pos_extend (loc_pos lc3) [κN1]) ∉ NBz.
Proof.
  assert (Hclear : ∀ x, x ∈ NBz → loc_pos x ≠ pos_extend (loc_pos lc3) [κN1]).
  { intros x Hx. exact (lem_constructor_nursery_clear DD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tree [κN1] x rule_tBleaf
      ltac:(tyat) PathOf_Tree_N1 ltac:(done) Hx). }
  split_and!; [by_decide|by_decide|by_decide|by_decide|reflexivity|reflexivity|intros [=]|intros [=]
    |by_decide|by_decide|exact Hclear| |].
  - exact (constructor_removes_family DD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Node 1 [] rule_tBleaf PathOf_Tree_N1
      ltac:(done)).
  - intros Hx. exact (Hclear _ Hx eq_refl).
Qed.

(** ** 5. A self-replacing allocation update *)

Lemma obs_AB0_ρB : ObsAt DD Θh AB0 ρB (OLoc lc3).
Proof. obs. Qed.

Lemma label_tBz_0 : label_at tBz [0] = Some (rlabel tBleaf).
Proof. reflexivity. Qed.

Lemma rep_leaf : RepBy DD ρB lc3 lc3 (rlabel tBleaf).
Proof. cbn. left. split_and!; [reflexivity|reflexivity|exact obs_AB0_ρB]. Qed.

Lemma facts_leaf : StepFacts lc3 (rlabel tBleaf).
Proof. cbn. split_and!; [reflexivity|by_decide|by_decide|by intros []]. Qed.

Example ex_self_replacement :
  AReplaces DD tBz ρB lc3 lc3 ∧
  EntryStep (DD := DD) tBz (MkBnd [] SIn) (MkBnd [1] SIn) ρB lc3 lc3 ∧
  ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [0] SIn)) ρB (OLoc lc3) ∧
  ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [0] SOut)) ρB (OLoc lc3) ∧
  (∃ p lab l1, label_at tBz p = Some lab ∧ MkBnd [0] SIn = MkBnd p SIn ∧ RepBy DD ρB lc3 l1 lab ∧
     StepFacts l1 lab ∧ loc_pos l1 = ρB ∧ ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [0] SOut)) ρB (OLoc l1)).
Proof.
  assert (Hout : ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [0] SOut)) ρB (OLoc lc3)) by obs.
  split_and!.
  - split_and!; [reflexivity|reflexivity|]. exists [0], (rlabel tBleaf). split; [exact label_tBz_0|exact rep_leaf].
  - split_and!; [reflexivity|reflexivity|]. exists [0], (rlabel tBleaf), (MkBnd [0] SOut).
    split_and!; [exact label_tBz_0|exact rep_leaf|exact facts_leaf|by_decide|by_decide|by_decide].
  - obs.
  - exact Hout.
  - exists [0], (rlabel tBleaf), lc3. split_and!; [exact label_tBz_0|done|exact rep_leaf|exact facts_leaf|done|exact Hout].
Qed.

(** ** 6. The completed descent on [tBz] *)

Example ex_descends_closing_box :
  ∀ Sb, Branch tBz Sb → MkBnd [0] SIn ∈ Sb →
    ∃ ls ks cz, DescendsWith (DD := DD) tBz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 M4 Sb (MkPos Ro []) κB1 Lc3 [0] 1 ls ks cz ∧
      ls 1 = Lo ∧ cz = [1; 1; 0; 0] ∧
      ObsAt DD Θh AB0 (MkPos Ro []) (OLoc lo0) ∧ lo0 ∈ NB0 ∧
      MRes DD Θh M4 lo0 (cBox 0 0 0 0) ∧ MRes DD Θh M4 lout (cTree 0 0) ∧
      proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0) ∧
      (∀ cE cz', MRes DD Θh M4 lo0 cE → MRes DD Θh M4 lout cz' → proj cE [κB1] = Some cz').
Proof.
  intros Sb HS Hin.
  destruct ex_descends_box as (_ & _ & _ & Hd).
  destruct (Hd Sb HS Hin) as (ls & ks & cz & Hds & _ & Hls1 & _ & _ & Hcz & _).
  destruct (descends_closing DD [] tBz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eBz tBx ΩBe St4 M4 Sb (MkPos Ro []) κB1 Lc3 [0] 1
    ls ks cz valid_tBz cc_tBz eq_refl St4_wo AOfSort_AB0 M4_wf creal_St4 nursery_St4 uses_CBr Hds)
    as (E & HE & HEN & _ & Hall).
  assert (HE0 : ObsAt DD Θh AB0 (MkPos Ro []) (OLoc lo0)) by obs.
  pose proof (Observe_functional _ _ _ _ _ HE HE0) as Heq. injection Heq as ->.
  rewrite Hls1 in Hall. simpl in Hall.
  exists ls, ks, cz. split_and!; [exact Hds|exact Hls1|exact Hcz|exact HE0|exact HEN|apply M4_res_lo0|apply M4_res_lout
    |reflexivity|exact Hall].
Qed.

(** ** 7. A later field projection preserved past an earlier replacement *)

Definition ABq1 : AEnv := {[Ro := Started (fam_point (fam_const DD Box Lo) [] L1x)]}.

Lemma AOfSort_ABq1 : AOfSort DD Θh ABq1.
Proof.
  intros R' f Hf. unfold ABq1 in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists Box. split; [reflexivity|]. intros π. unfold fam_point, fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|apply paths_Box; tauto|by destruct H'].
Qed.

Lemma M5_keys : MKeysTyped DD Θh M5.
Proof.
  intros l c Hl. unfold M5 in Hl. map_cases Hl.
  all: eexists _, _; split_and!; [reflexivity|constructor|apply cBox_IsCursor].
Qed.

Lemma St5_wo : WriteOnce St5.
Proof. unfold WriteOnce. by_decide. Qed.

Definition ls7f (i : nat) : Atom := match i with 0 => Lo | _ => L1x end.

Lemma links7 : ∀ i, 1 ≤ i → i ≤ 1 → ∃ ki t, ki < 2 ∧
  CBk !! MkLoc (ls7f i) (MkPos Ro []) = Some (LAdvField (MkLoc (ls7f (i - 1)) (MkPos Ro [])) MkBox ki t).
Proof. intros i H1 H2. assert (i = 1) as -> by lia. exists 1, (MkLTy Tree lout). split; [lia|reflexivity]. Qed.

Lemma M5_res_lpB : MRes DD Θh M5 lpB (cP 0).
Proof. apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity]. Qed.

Example ex_field_projection_preserved :
  ChainRoot CBk l1x lo0 ∧
  MRes DD Θh M5 lo0 (cBox 0 0 0 0) ∧ MRes DD Θh M5 l1x (cBox 0 1 0 0) ∧ cBox 0 1 0 0 ≠ cBox 0 0 0 0 ∧
  proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0) ∧ proj (cBox 0 1 0 0) [κB1] = Some (cTree 1 0) ∧
  cTree 1 0 ≠ cTree 0 0 ∧
  proj (cBox 0 0 0 0) [κB2] = Some (cP 0) ∧ proj (cBox 0 1 0 0) [κB2] = Some (cP 0) ∧
  (∀ i, i ≤ 1 → ∃ ci, MRes DD Θh M5 (MkLoc (ls7f i) (MkPos Ro [])) ci ∧ proj ci [κB2] = Some (cP 0)) ∧
  (∀ cE cx, MRes DD Θh M5 l1x cE → MRes DD Θh M5 lpB cx → proj cE [κB2] = Some cx) ∧
  proj (cBox 0 1 0 1) [κB2] = Some (cP 1).
Proof.
  assert (Hroot : ChainRoot CBk l1x lo0).
  { apply (CR_step _ _ lo0 MkBox 1 (MkLTy Tree lout)); [reflexivity|reflexivity|].
    apply CR_base. by apply notin_fieldlinks_none. }
  assert (HM : MWF DD Θh M5) by (split; [exact M5_keys|exact M5_unique]).
  assert (Hr0 : MRes DD Θh M5 lo0 (cBox 0 0 0 0)) by (by apply M5_res).
  assert (Hr1 : MRes DD Θh M5 l1x (cBox 0 1 0 0)) by (by apply M5_res).
  destruct (lem_field_projection (DD := DD) (Θ := Θh) St5 CBk ABq1 {[lpB]} M5 Ro [] MkBox 2 l1x Lo
    St5_wo AOfSort_ABq1 HM creal_St5 ltac:(apply observe_spec; reflexivity) Hroot ltac:(by_decide)
    ltac:(by exists (cBox 0 1 0 0)) ltac:(exists (cP 0); exact M5_res_lpB)
    ltac:(exists 1, ls7f; split_and!; [reflexivity|reflexivity|exact links7])) as [_ Hall].
  split_and!; [exact Hroot|exact Hr0|exact Hr1|intros [=]; lia|reflexivity|reflexivity|intros [=]; lia
    |reflexivity|reflexivity| |exact Hall|reflexivity].
  exact (proj_preserved (DD := DD) (Θ := Θh) St5 CBk M5 (MkPos Ro []) MkBox 2 ls7f 1 (cBox 0 0 0 0) (cP 0)
    M5_unique creal_St5
    ltac:(intros i H1 H2; destruct (links7 i H1 H2) as (ki & t & Hlt & Hc); exists ki, t; split; [lia|exact Hc])
    Hr0 eq_refl).
Qed.

(** ** The rules that can produce a step between two boundaries, computed *)

Definition steps_in (t : rtree TLabel) (K K' : Bnd) (qs : list NodeAddr) : bool :=
  forallb (λ p, forallb (λ v, negb (bool_decide (Gen t (MkBnd p SIn) v)) ||
    negb (bool_decide (Flow t K (MkBnd p SIn))) || negb (bool_decide (Flow t v K')) || bool_decide (p ∈ qs))
    (all_bnds t)) (addrs t).

Lemma steps_in_spec t K K' qs : steps_in t K K' qs = true →
  ∀ p v, Flow t K (MkBnd p SIn) → Gen t (MkBnd p SIn) v → Flow t v K' → p ∈ qs.
Proof.
  intros H p v H1 Hg H2. unfold steps_in in H. rewrite forallb_forall in H.
  destruct (Gen_BndIn _ _ _ Hg) as [(( lab & Hl & _) & _) Hv].
  assert (Hp : p ∈ addrs t) by (apply elem_of_addrs; simpl in Hl; unfold label_at in Hl; destruct (subtree_at t p); [by eexists|done]).
  apply elem_of_list_In in Hp. specialize (H p Hp). rewrite forallb_forall in H.
  assert (Hv' : v ∈ all_bnds t) by (by apply elem_of_all_bnds). apply elem_of_list_In in Hv'.
  specialize (H v Hv'). repeat (apply orb_prop in H as [H|H]).
  all: first [by apply bool_decide_eq_true in H
             |exfalso; apply negb_true_iff, bool_decide_eq_false in H; done].
Qed.

(** ** 2. An allocation change inside a T-Let's first premise

    The inner T-Let at [[1]] ([let w = Node L_o^ρ [...] in ...]): its input
    [A] holds [Lc3^ρ] at [ρ = R_o.(MkBox,1)], the input of its second
    premise [[1;1]] holds [L_o^ρ]. *)

Lemma steps_let p v : Flow tBz (MkBnd [1] SIn) (MkBnd p SIn) → Gen tBz (MkBnd p SIn) v →
  Flow tBz v (MkBnd [1; 1] SIn) → p = [1] ∨ p = [1; 0].
Proof.
  intros H1 Hg H2. pose proof (steps_in_spec tBz (MkBnd [1] SIn) (MkBnd [1; 1] SIn) [[1]; [1; 0]] eq_refl p v H1 Hg H2) as Hp.
  repeat (apply elem_of_cons in Hp as [->|Hp]); [by left|by right|by apply not_elem_of_nil in Hp].
Qed.

Lemma rep_let p lab x y : p = [1] ∨ p = [1; 0] → label_at tBz p = Some lab → RepBy DD ρB x y lab → loc_pos y = ρB →
  p = [1; 0] ∧ x = lc3 ∧ y = lout.
Proof.
  intros [->| ->] Hl Hr Hy; cbn in Hl; injection Hl as <-; cbn in Hr; [done|].
  destruct Hr as [(_ & Ha & Ho)|(_ & _ & (π1 & Hne & Hpath) & _)].
  - split; [done|]. split.
    + pose proof (Observe_functional _ _ _ _ _ Ho obs_AB0_ρB) as He. by injection He.
    + destruct y as [ya yp]. simpl in *. by subst.
  - simpl in Hpath. injection Hpath as Hpath. by subst.
Qed.

Lemma rep_node : RepBy DD ρB lc3 lout (rlabel tBnode).
Proof. cbn. left. split_and!; [reflexivity|reflexivity|exact obs_AB0_ρB]. Qed.

Lemma facts_node : StepFacts lout (rlabel tBnode).
Proof. cbn. split_and!; [reflexivity|by_decide|by_decide|by intros []]. Qed.

Lemma step_node K : Flow tBz K (MkBnd [1; 0] SIn) →
  EntryStep (DD := DD) tBz K (MkBnd [1; 1] SIn) ρB lc3 lout.
Proof.
  intros HK. split_and!; [reflexivity|reflexivity|]. exists [1; 0], (rlabel tBnode), (MkBnd [1; 0] SOut).
  split_and!; [reflexivity|exact rep_node|exact facts_node|exact HK|by_decide|by_decide].
Qed.

Example ex_let_intermediate :
  rname_at tBz [1] = Some NLetR ∧
  ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [1] SIn)) ρB (OLoc lc3) ∧
  ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [1; 1] SIn)) ρB (OLoc lout) ∧
  (* the edge [In([1;0]) ◁ Out([1;0])], through [Gen_A_step]: the replacing rule is the [Node] *)
  (∃ lab, label_at tBz [1; 0] = Some lab ∧ RepBy DD ρB lc3 lout lab ∧ StepFacts lout lab) ∧
  ¬ ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [1; 0] SOut)) ρB (OLoc lc3) ∧
  (* every step between [In([1])] and [In([1;1])] is the [Node]'s, from [Lc3^ρ] to [L_o^ρ] *)
  (∀ x y, EntryStep (DD := DD) tBz (MkBnd [1] SIn) (MkBnd [1; 1] SIn) ρB x y → x = lc3 ∧ y = lout ∧
     ∀ p lab v, label_at tBz p = Some lab → RepBy DD ρB x y lab → Flow tBz (MkBnd [1] SIn) (MkBnd p SIn) →
       Gen tBz (MkBnd p SIn) v → Flow tBz v (MkBnd [1; 1] SIn) → p = [1; 0]) ∧
  (* lem:entry-follows's core: the entry at [In([1;1])] is [L_o^ρ], one step away *)
  (∃ l', ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [1; 1] SIn)) ρB (OLoc l') ∧
     rtc (EntryStep (DD := DD) tBz (MkBnd [1] SIn) (MkBnd [1; 1] SIn) ρB) lc3 l' ∧ AReplStar DD tBz ρB lc3 l' ∧
     l' = lout) ∧
  EntryStep (DD := DD) tBz (MkBnd [1] SIn) (MkBnd [1; 1] SIn) ρB lc3 lout ∧
  (* from the root input: the [Leaf]'s self-replacement, then the [Node]'s *)
  rtc (EntryStep (DD := DD) tBz (MkBnd [] SIn) (MkBnd [1; 1] SIn) ρB) lc3 lout.
Proof.
  assert (Hin : ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [1] SIn)) ρB (OLoc lc3)) by obs.
  assert (Hout : ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [1; 1] SIn)) ρB (OLoc lout)) by obs.
  assert (Hno : ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [1; 0] SOut)) ρB (OLoc lout)) by obs.
  split_and!.
  - reflexivity.
  - exact Hin.
  - exact Hout.
  - assert (H0 : ObsAt DD (judg_theta (tconcl tBz)) (BA tBz (MkBnd [1; 0] SIn)) ρB (OLoc lc3)) by obs.
    destruct (Gen_A_step (DD := DD) (FD := []) tBz (MkBnd [1; 0] SIn) (MkBnd [1; 0] SOut) ρB lc3 valid_tBz IEP_tBz
      ltac:(by_decide) H0) as [Hc|(p & lab & l1 & Hl & Hp & Hr & Hs & _ & Ho)].
    + pose proof (Observe_functional _ _ _ _ _ Hc Hno) as He. discriminate He.
    + injection Hp as <-. pose proof (Observe_functional _ _ _ _ _ Ho Hno) as He. injection He as ->.
      by exists lab.
  - intros Hc. pose proof (Observe_functional _ _ _ _ _ Hc Hno) as He. discriminate He.
  - intros x y (Hy & Hx & p & lab & v & Hl & Hr & _ & H1 & Hg & H2).
    destruct (rep_let p lab x y (steps_let p v H1 Hg H2) Hl Hr Hy) as (_ & -> & ->).
    split_and!; [done|done|]. intros p' lab' v' Hl' Hr' H1' Hg' H2'.
    exact (proj1 (rep_let p' lab' lc3 lout (steps_let p' v' H1' Hg' H2') Hl' Hr' eq_refl)).
  - destruct (lem_entry_follows_core (DD := DD) (FD := []) tBz (MkBnd [1] SIn) (MkBnd [1; 1] SIn) ρB lc3 valid_tBz
      IEP_tBz ltac:(by_decide) Hin) as (l' & Ho & Hseq & Hstar).
    pose proof (Observe_functional _ _ _ _ _ Ho Hout) as He. injection He as ->.
    exists lout. split_and!; [exact Hout|exact Hseq|exact Hstar|done].
  - apply step_node. by_decide.
  - eapply rtc_l; [|apply rtc_once, step_node; by_decide].
    split_and!; [reflexivity|reflexivity|]. exists [0], (rlabel tBleaf), (MkBnd [0] SOut).
    split_and!; [exact label_tBz_0|exact rep_leaf|exact facts_leaf|by_decide|by_decide|by_decide].
Qed.

(** ** 3. A local region without interference

    [Examples.ClaimMask]'s [tb] ([Examples.PendingOut]'s body of [g]):
    [letregion R₅ : P in letloc L₅^{R₅} = start R₅ in
     let y = Leaf L_h^{R_h} in let q = MkP L₅^{R₅} in y], at
    [Θ_g = {R_h ↦ Tree, R_o ↦ Tree}], root [A = {R_h ↦ started(F_{L_h})}]. *)

Notation Rh' := (MkRegion 81).
Notation Lh' := (MkAtom 81).
Notation R5' := (MkRegion 82).
Notation ρh := (MkPos Rh' []).
Notation lh' := (MkLoc Lh' ρh).
Notation tbR := Examples.ClaimMask.tb.

Lemma IEP_tbR : IsExpOrPat (tconcl tbR).
Proof. exact I. Qed.

Lemma steps_region p v : Flow tbR (MkBnd [] SIn) (MkBnd p SIn) → Gen tbR (MkBnd p SIn) v →
  Flow tbR v (MkBnd [0; 0] SIn) → p = [] ∨ p = [0].
Proof.
  intros H1 Hg H2. pose proof (steps_in_spec tbR (MkBnd [] SIn) (MkBnd [0; 0] SIn) [[]; [0]] eq_refl p v H1 Hg H2) as Hp.
  repeat (apply elem_of_cons in Hp as [->|Hp]); [by left|by right|by apply not_elem_of_nil in Hp].
Qed.

Example ex_local_region :
  Examples.PendingOut.Θg !! R5' = None ∧
  BA tbR (MkBnd [] SIn) !! R5' = None ∧ BA tbR (MkBnd [0] SIn) !! R5' = Some Unstarted ∧
  is_Some (BA tbR (MkBnd [0; 0] SIn) !! R5') ∧ is_Some (BA tbR (MkBnd [0] SOut) !! R5') ∧
  BA tbR (MkBnd [] SOut) !! R5' = None ∧
  Gen tbR (MkBnd [] SIn) (MkBnd [0] SIn) ∧ Gen tbR (MkBnd [0] SOut) (MkBnd [] SOut) ∧
  (* the entry at [R_h.ε], read at the root's [Θ], at the four boundaries of the region's two edges *)
  ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [] SIn)) ρh (OLoc lh') ∧
  ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [0] SIn)) ρh (OLoc lh') ∧
  ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [0] SOut)) ρh (OLoc lh') ∧
  ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [] SOut)) ρh (OLoc lh') ∧
  (* the insertion edge: [Gen_A_step]'s replacing alternative is impossible *)
  (∀ p lab l1, label_at tbR p = Some lab → MkBnd [] SIn = MkBnd p SIn → ¬ RepBy DD ρh lh' l1 lab) ∧
  (* no step at all up to the [letloc]'s body *)
  (∀ x y, ¬ EntryStep (DD := DD) tbR (MkBnd [] SIn) (MkBnd [0; 0] SIn) ρh x y) ∧
  (∀ l', ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [0; 0] SIn)) ρh (OLoc l') →
     rtc (EntryStep (DD := DD) tbR (MkBnd [] SIn) (MkBnd [0; 0] SIn) ρh) lh' l' → l' = lh') ∧
  (∃ l', ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [0; 0] SIn)) ρh (OLoc l') ∧
     rtc (EntryStep (DD := DD) tbR (MkBnd [] SIn) (MkBnd [0; 0] SIn) ρh) lh' l' ∧ l' = lh') ∧
  (* across the whole tree, insertion and erasure: the entry is [L_h^{R_h}] at the output *)
  (∃ l', ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [] SOut)) ρh (OLoc l') ∧
     rtc (EntryStep (DD := DD) tbR (MkBnd [] SIn) (MkBnd [] SOut) ρh) lh' l' ∧ AReplStar DD tbR ρh lh' l' ∧
     l' = lh').
Proof.
  assert (Hv : TValid DD Examples.PendingOut.FDg tbR) by exact Examples.ClaimMask.valid_tb.
  assert (H0 : ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [] SIn)) ρh (OLoc lh')) by obs.
  assert (H00 : ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [0; 0] SIn)) ρh (OLoc lh')) by obs.
  assert (Hend : ObsAt DD (judg_theta (tconcl tbR)) (BA tbR (MkBnd [] SOut)) ρh (OLoc lh')) by obs.
  assert (Hnone : ∀ x y, ¬ EntryStep (DD := DD) tbR (MkBnd [] SIn) (MkBnd [0; 0] SIn) ρh x y).
  { intros x y (_ & _ & p & lab & v & Hl & Hr & _ & H1 & Hg & H2).
    destruct (steps_region p v H1 Hg H2) as [->| ->]; cbn in Hl; injection Hl as <-; cbn in Hr; done. }
  assert (Htriv : ∀ l', rtc (EntryStep (DD := DD) tbR (MkBnd [] SIn) (MkBnd [0; 0] SIn) ρh) lh' l' → l' = lh').
  { intros l' Hs. apply rtc_inv in Hs as [<-|(z & Hz & _)]; [done|]. by apply Hnone in Hz. }
  split_and!; try reflexivity.
  - by eexists.
  - by eexists.
  - by_decide.
  - by_decide.
  - exact H0.
  - obs.
  - obs.
  - exact Hend.
  - intros p lab l1 Hl [= <-]. cbn in Hl. injection Hl as <-. intros Hr. cbn in Hr. done.
  - exact Hnone.
  - intros l' _ Hs. exact (Htriv l' Hs).
  - destruct (lem_entry_follows_core (DD := DD) (FD := Examples.PendingOut.FDg) tbR (MkBnd [] SIn) (MkBnd [0; 0] SIn)
      ρh lh' Hv IEP_tbR ltac:(by_decide) H0) as (l' & Ho & Hs & _).
    exists l'. split_and!; [exact Ho|exact Hs|exact (Htriv l' Hs)].
  - destruct (lem_entry_follows_core (DD := DD) (FD := Examples.PendingOut.FDg) tbR (MkBnd [] SIn) (MkBnd [] SOut)
      ρh lh' Hv IEP_tbR ltac:(by_decide) H0) as (l' & Ho & Hs & Hst).
    pose proof (Observe_functional _ _ _ _ _ Ho Hend) as He. injection He as ->.
    exists lh'. split_and!; [exact Ho|exact Hs|exact Hst|done].
Qed.

(** ** Root-atom item 1's [U] case on a tree with [letloc]s *)

Example ex_rootU_free_letloc :
  FreeAtom tBz Lc2 ∧ FreeAtom tBz Lo ∧ LetlocAt tBz [1; 1] l1x (LAdvField lo0 MkBox 1 (MkLTy Tree lout)) ∧
  ¬ FreeAtom tBz L1x.
Proof.
  split_and!.
  - exact (rootU_free (DD := DD) (FD := []) tBz Θh _ ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl sd_eBz lc2 ltac:(by_decide)).
  - exact (rootU_free (DD := DD) (FD := []) tBz Θh _ ΩB0 eBz tBx ΩBe valid_tBz cc_tBz eq_refl sd_eBz loutN ltac:(by_decide)).
  - exact (LetlocAt_of_label tBz [1; 1] (rlabel tBf1) _ _ _ eBf2 eq_refl eq_refl eq_refl eq_refl).
  - intros Hf. exact (Hf [1; 1] _ _ (LetlocAt_of_label tBz [1; 1] (rlabel tBf1) _ _ _ eBf2
      eq_refl eq_refl eq_refl eq_refl) eq_refl).
Qed.
