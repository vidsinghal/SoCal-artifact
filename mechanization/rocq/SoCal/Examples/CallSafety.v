(** * Call-output cursor safety: examples

    - [ex_cfg_call_safety]: [call_safety_cfg] at [prog_f]'s initial
      configuration ([Examples.StoreWF.ex_cfgwf_f], full [CfgWF]): the call
      [f [L_b^{R_b}] ()] at the empty context. The output [L_b^{R_b}]
      resolves to [⟨0⟩ (Node,1, ⟨0⟩)]; its projection at [(Node,1)] is a
      resolution of [L_b^{R_b.(Node,1)}] (a proper descendant); the store
      is empty, so [R_b.ε] is allocated but unwritten and
      [MaxIdx(R_b.ε, ε) = -1].
    - [ex_prefix_call_safety] (a store-level state, no configuration
      claimed): a call output at the nonempty prefix [R_p.(MkBox,1)] of a
      [Box] region, one cell written there ([MaxIdx = 0]), and a second
      pending member [L_x] at the output's own position with a smaller root
      index. [call_safety_core] gives [i_ε = 2 > 0], separation at [ε]
      ([L_x]'s index 1 is below 2) and at the descendant [(Node,1)]
      ([call_safety_b_core]), and the descendant projection
      [i_{(Node,1)} = 0].
    - [ex_same_position_violation] (predicate only): with [L_x]'s index
      raised to the output's, separation at [ε] fails. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Admission Results.Admission Coherent Alloc Results.Alloc StoreWF
  Results.StoreWF Results.InitCfg CallOutput Results.CallSafety Results.CallStage Dynamic Results.Dynamic
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF.

(** ** The configuration *)

Theorem ex_cfg_call_safety :
  ∃ t G Ω l Ω' c,
    CfgWFAt DD FDf bN Θf [] (init_menv (top_decls prog_f) bN) main_f Tree t G Ω l Ω' ∧
    MRes DD Θf (init_menv (top_decls prog_f) bN) (lr Lb) c ∧ c = cTree 0 0 ∧
    (* the proper descendant [R_b.(Node,1)] *)
    proj c [MkKey Node 1] = Some (cP 0) ∧
    MRes DD Θf (init_menv (top_decls prog_f) bN) (MkLoc Lb (MkPos Rb [MkKey Node 1])) (cP 0) ∧
    OutIdx DD Θf (init_menv (top_decls prog_f) bN) (lr Lb) [] 0 ∧
    OutIdx DD Θf (init_menv (top_decls prog_f) bN) (lr Lb) [MkKey Node 1] 0 ∧
    (* allocated, unwritten *)
    max_idx [] (loc_pos (lr Lb)) = (-1)%Z ∧
    WrittenIndexBound DD Θf [] (init_menv (top_decls prog_f) bN) (lr Lb) [] ∧
    ∀ π, PathOf DD Tree π → PendingSeparation DD Θf (init_menv (top_decls prog_f) bN) (ac_N Ω) (lr Lb) π.
Proof.
  destruct ex_cfgwf_f as (_ & _ & t & G & Ω & l & Ω' & Hw).
  destruct (call_safety_cfg DD FDf bN Θf [] _ CHole vf [lr Lb] [] Tree t G Ω l Ω' Hw)
    as (ts & xs & ef & ks & Ω0 & t0 & Ω0' & Hs & HΩ & Hr & H). cbv zeta in H.
  destruct H as (HN & _ & Hτ & (c & Hc & Hpr) & Hd & Hwb & Hsp).
  (* the call's output location *)
  assert (Ht0 : t0 = tT).
  { destruct G, Ω0, Ω0'. unfold Rule_App in Hr. simpl in Hr.
    destruct Hr as (Hf0 & _ & _ & _ & _ & Hty & Hout & _). destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f)
      as (-> & _ & _). simpl in Hout, Hty. injection Hout as Hout. by destruct t0; simpl in *; subst. }
  subst t0. simpl in *.
  assert (Hc0 : MRes DD Θf (init_menv (top_decls prog_f) bN) (lr Lb) (cTree 0 0))
    by (apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]).
  assert (Hu : MAtomsUnique (init_menv (top_decls prog_f) bN)).
  { intros l1 l2 c1 c2 H1 H2 _. unfold init_menv in H1, H2.
    apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _]. }
  rewrite (MRes_functional _ _ _ _ Hu Hc Hc0) in *.
  destruct (Hpr [MkKey Node 1] PathOf_Tree_N1) as (c' & Hc' & Hr').
  assert (Hc'0 : c' = cP 0) by (injection Hc' as <-; reflexivity). subst c'.
  exists t, G, Ω, l, Ω', (cTree 0 0). split_and!; try done.
  - by exists (cTree 0 0), (cTree 0 0).
  - by exists (cTree 0 0), (cP 0).
Qed.

(** ** A call at a nonempty output prefix *)

Notation Rp := (MkRegion 140).
Notation Lo := (MkAtom 140).
Notation Lx := (MkAtom 141).
Notation κb1 := (MkKey MkBox 1).
Notation κb2 := (MkKey MkBox 2).
Notation κn1 := (MkKey Node 1).
Notation ρp := (MkPos Rp [κb1]).
Notation lo := (MkLoc Lo ρp).
Notation lx := (MkLoc Lx ρp).

Definition Θp : Theta := {[Rp := Box]}.
Definition Ap : AEnv := {[Rp := Started (fam_const DD Box Lo)]}.
(** [L_o^{R_p}] bound to a [Box] cursor whose [(MkBox,1)] entry is [⟨2⟩ (Node,1, ⟨0⟩)]; [L_x] at the
    output's own position, root index 1. *)
Definition Mp : MEnv := {[MkLoc Lo (MkPos Rp []) := cBox 0 2 0 0; lx := cTree 1 0]}.
Definition Np : LocSet := {[lo; lx]}.
Definition S_p : Store := [(MkAddr ρp 0, Leaf)].

Lemma paths_Box' π : PathOf DD Box π ↔ π = [] ∨ π = [κb1] ∨ π = [κb1; κn1] ∨ π = [κb2].
Proof. rewrite <-(paths_of_spec _ _ DD_wf). change (paths_of DD Box) with [[]; [κb1]; [κb1; κn1]; [κb2]]. set_solver. Qed.

Lemma Mp_unique : MAtomsUnique Mp.
Proof.
  intros l1 l2 c1 c2 H1 H2 Ha. unfold Mp in H1, H2.
  apply lookup_insert_Some in H1 as [[<- _]|[_ H1]]; apply lookup_insert_Some in H2 as [[<- _]|[_ H2]]; try done;
    try (apply lookup_singleton_Some in H1 as [<- _]); try (apply lookup_singleton_Some in H2 as [<- _]); done.
Qed.

Lemma Mp_typed : MKeysTyped DD Θp Mp.
Proof.
  intros l c H. unfold Mp in H. apply lookup_insert_Some in H as [[<- <-]|[_ H]].
  - exists Box, Box. split_and!; [reflexivity|constructor|apply cBox_IsCursor].
  - apply lookup_singleton_Some in H as [<- <-]. exists Box, Tree. split_and!; [reflexivity| |apply cTree_IsCursor].
    apply type_at_exact_spec. reflexivity.
Qed.

Lemma Mp_root : MRes DD Θp Mp (MkLoc Lo (MkPos Rp [])) (cBox 0 2 0 0).
Proof. apply (MRes_at _ _ _ _ _ Box Box); [reflexivity|reflexivity|constructor]. Qed.

Lemma Mp_res_lx c : MRes DD Θp Mp lx c → c = cTree 1 0.
Proof.
  intros (π0 & π1 & τR & τ0 & c0 & HM & Hp & HΘ & Ht & Hπ & Hc). simpl in *. unfold Mp in HM.
  apply lookup_insert_Some in HM as [[[=] _]|[_ HM]]. apply lookup_singleton_Some in HM as [Hl <-].
  injection Hl as Hπ0. subst π0. destruct π1 as [|κ π1]; [by injection Hc|].
  exfalso. apply (f_equal length) in Hp. rewrite length_app in Hp. simpl in Hp. lia.
Qed.

Lemma Ap_obs R π E : Observe DD Θp Ap R π (OLoc E) → R = Rp ∧ E = MkLoc Lo (MkPos Rp π) ∧ PathOf DD Box π.
Proof.
  intros (τR & HΘ & Hp & [(_ & [=])|(f & L & HR & Hf & HE)]). unfold Ap in HR.
  apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _]. injection HE as ->.
  unfold Θp in HΘ. rewrite lookup_singleton in HΘ. injection HΘ as <-. done.
Qed.

Lemma FieldJoined_empty ρ x y : FieldJoined ∅ ρ x y → x = y.
Proof.
  intros (ls & l0 & lk & Hch & Hh & Hl & Hends). destruct (FieldPosChain_ends ∅ ρ ls l0 lk Hch Hh Hl) as [<-|[(l1 & le & Hle & _) _]].
  - destruct Hends as [[-> ->]|[-> ->]]; done.
  - by rewrite lookup_empty in Hle.
Qed.

Theorem ex_prefix_call_safety :
  OutIdx DD Θp Mp lo [] 2 ∧ OutIdx DD Θp Mp lo [κn1] 0 ∧
  MRes DD Θp Mp (MkLoc Lo (MkPos Rp [κb1; κn1])) (cP 0) ∧
  max_idx S_p ρp = 0%Z ∧
  WrittenIndexBound DD Θp S_p Mp lo [] ∧ PendingSeparation DD Θp Mp Np lo [] ∧
  PendingSeparation DD Θp Mp Np lo [κn1] ∧
  (* [L_x] at the output's own position, below it *)
  MRes DD Θp Mp lx (cTree 1 0) ∧ lx ∈ Np.
Proof.
  assert (Hlo : MRes DD Θp Mp lo (cTree 2 0)).
  { destruct (MRes_proj Mp Lo Rp [] (cBox 0 2 0 0) Box Box [κb1] Mp_typed Mp_root eq_refl ltac:(constructor)
      ltac:(apply paths_Box'; tauto)) as (c2 & Hc2 & Hr). injection Hc2 as <-. exact Hr. }
  assert (Hent : AllocEntry DD Θp S_p Mp Ap Np).
  { intros R π E Ho. apply Ap_obs in Ho as (-> & -> & Hp).
    destruct (MRes_proj Mp Lo Rp [] (cBox 0 2 0 0) Box Box π Mp_typed Mp_root eq_refl ltac:(constructor) Hp)
      as (c2 & Hc2 & Hr). simpl in Hr.
    destruct (PathOf_TypeAt _ _ Hp) as [τ Ht].
    exists c2, τ. split_and!; [done|by exists Box|..].
    - intros _. right. apply paths_Box' in Hp as [->|[->|[->| ->]]]; injection Hc2 as <-; by_decide.
    - intros HN. unfold Np in HN. apply elem_of_union in HN as [HN|HN]; apply elem_of_singleton in HN; [|done].
      injection HN as ->. injection Hc2 as <-. unfold EntryPending. simpl. reflexivity. }
  assert (Hmax : EntryMax DD Θp Ap Mp Np).
  { intros R π E x cx cE Ho Hx Hpx Hcx HcE. apply Ap_obs in Ho as (-> & -> & Hp).
    unfold Np in Hx. apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_singleton in Hx as ->; simpl in Hpx;
      injection Hpx as <-; rewrite (MRes_functional _ _ _ _ Mp_unique HcE Hlo).
    - rewrite (MRes_functional _ _ _ _ Mp_unique Hcx Hlo). done.
    - rewrite (Mp_res_lx _ Hcx). simpl. lia. }
  assert (Hroots : ChainsRoots DD Θp ∅ Mp Np).
  { intros x y cx cy Hx Hy _ Hcx Hcy. split.
    - unfold Np in Hx, Hy. apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union in Hy as [Hy|Hy];
        apply elem_of_singleton in Hx as ->; apply elem_of_singleton in Hy as ->;
        try (intros _; exists [lo], lo, lo; split_and!; [split; [split_and!; [done|by repeat constructor|]|]|done|done|by left];
          intros [|i] a b Ha Hb; done);
        try (intros _; exists [lx], lx, lx; split_and!; [split; [split_and!; [done|by repeat constructor|]|]|done|done|by left];
          intros [|i] a b Ha Hb; done);
        rewrite (MRes_functional _ _ _ _ Mp_unique Hcx Hlo) || rewrite (Mp_res_lx _ Hcx);
        rewrite (MRes_functional _ _ _ _ Mp_unique Hcy Hlo) || rewrite (Mp_res_lx _ Hcy); simpl; lia.
    - intros HJ. apply FieldJoined_empty in HJ as ->. by rewrite (MRes_functional _ _ _ _ Mp_unique Hcx Hcy). }
  assert (Hentry : ChainsEntry DD Θp ∅ Ap Np).
  { intros R π E _ _ (l1 & le & Hle & _). by rewrite lookup_empty in Hle. }
  assert (Hobs : ObsAt DD Θp Ap ρp (OLoc lo)).
  { exists Box. split_and!; [reflexivity|apply paths_Box'; tauto|]. right. exists (fam_const DD Box Lo), Lo.
    split_and!; [done| |done]. unfold fam_const. rewrite decide_True; [done|apply paths_Box'; tauto]. }
  assert (Hτ : TyAt DD Θp ρp Tree) by (exists Box; split; [reflexivity|apply type_at_exact_spec; reflexivity]).
  destruct (call_safety_core S_p Mp Ap Np ∅ lo Tree Mp_typed Mp_unique Hent Hmax Hroots Hentry
    ltac:(unfold Np; set_solver) Hobs Hτ ltac:(intros (l' & K & j & t & H); by rewrite lookup_empty in H))
    as ((c & Hc & Hpr) & _ & Hwb & Hsp).
  rewrite (MRes_functional _ _ _ _ Mp_unique Hc Hlo) in Hpr.
  destruct (Hpr [κn1] PathOf_Tree_N1) as (c' & Hc' & Hr'). injection Hc' as <-.
  split_and!; [by exists (cTree 2 0), (cTree 2 0)|by exists (cTree 2 0), (cP 0)|exact Hr'|reflexivity|done|done| | |].
  - apply (call_safety_b_core Mp Np lo Tree); [|apply PathOf_Tree_N1|done].
    intros πc Hp Hne Lx' HL. apply paths_Tree in Hp as [->| ->]; [done|].
    unfold Np in HL. set_unfold in HL. destruct HL as [HL|HL]; injection HL as _ Hq; discriminate.
  - apply (MRes_at _ _ _ _ _ Box Tree); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity].
  - unfold Np. set_solver.
Qed.

(** ** Same position, same index (predicate only) *)

Definition Mp' : MEnv := {[MkLoc Lo (MkPos Rp []) := cBox 0 2 0 0; lx := cTree 2 0]}.

Example ex_same_position_violation : ¬ PendingSeparation DD Θp Mp' Np lo [].
Proof.
  intros H.
  assert (Hlo : OutIdx DD Θp Mp' lo [] 2).
  { exists (cTree 2 0), (cTree 2 0). split_and!; [|done|done].
    exists [], [κb1], Box, Box, (cBox 0 2 0 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor| |reflexivity].
    apply paths_Box'; tauto. }
  assert (Hlx : MRes DD Θp Mp' lx (cTree 2 0))
    by (apply (MRes_at _ _ _ _ _ Box Tree); [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]).
  specialize (H 2 lx (cTree 2 0) Hlo ltac:(unfold Np; set_solver) eq_refl ltac:(intros [=]) Hlx). simpl in H. lia.
Qed.
