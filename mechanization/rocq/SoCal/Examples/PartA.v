(** * lem:parta: examples

    - [ex_parta_source] (store-level: a state satisfying the wrapper's
      hypotheses, no configuration claimed): the source theorem
      [lem_parta] at exactly [Examples.ClaimBelowWrapper]'s data — the
      derivation [tCz] (the call [f [Lc3^ρ] ()], [ρ = R_o.(MkBox,1)], a
      nonempty output prefix), the store [St4], the map [M4], the root
      input's components [ΣB0], [CBr], [AB0], [NB0], [UB0], with every
      hypothesis proved there ([storewf4], [wlog4], [sb_eCz], …). The
      written-index bound holds at every path of [Tree] from [Lc3^ρ]; it is
      stated concretely at both paths: [M4(Lc3^ρ) = ⟨2⟩(⟨1⟩)], so
      [i_ε = 2 > 1 = MaxIdx(ρ, St4)] (the [Leaf] at [ρ[1]]) and
      [i_{(Node,1)} = 1 > 0 = MaxIdx(ρ.(Node,1), St4)] (the [MkP] at
      [ρ.(Node,1)[0]]), each index the only one ([OutIdx_functional]).
    - [ex_parta_cfg] (full configuration: [CfgWF]): [parta_cfg] at
      [prog_f]'s initial configuration ([Examples.StoreWF.ex_cfgwf_f]), the
      call [f [L_b^{R_b}] ()] at the empty context, the T-App's result
      identified with [tT] (adequacy, function lookup functional). The
      store is empty ([MaxIdx = -1] at [R_b.ε] and [R_b.(Node,1)]), and
      [M(L_b^{R_b}) = ⟨0⟩(⟨0⟩)] gives [i_ε = i_{(Node,1)} = 0 > -1]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Admission Results.Admission Coherent Alloc Results.Alloc StoreWF
  Results.StoreWF Results.InitCfg CallOutput Results.CallSafety Results.CallStage Dynamic Results.Dynamic
  Results.Descent Results.Inversion Results.CfgClause Results.PartA
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF
  Examples.DAppCfg.
From SoCal Require Import FinEnvs Results.FinEnvs Results.VWFMeta Results.Coherent Prepare Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimBelow
  Examples.Traversal Examples.ResultRoot Examples.Flow Examples.ClaimFlow Examples.ClaimDescends
  Examples.EntryFollows Examples.ClaimBelow Examples.ClaimBelowWrapper.

(** ** The source theorem at [tCz], [St4], [M4] *)

Lemma OutIdx_lc3_nil : OutIdx DD Θh M4 lc3 [] 2.
Proof. exists (cTree 2 1), (cTree 2 1). split_and!; [exact M4_res_lc3|reflexivity|reflexivity]. Qed.

Lemma OutIdx_lc3_N1 : OutIdx DD Θh M4 lc3 [κN1] 1.
Proof. exists (cTree 2 1), (cP 1). split_and!; [exact M4_res_lc3|reflexivity|reflexivity]. Qed.

Example ex_parta_source :
  (∀ π, PathOf DD Tree π → WrittenIndexBound DD Θh St4 M4 lc3 π) ∧
  (* at [ε]: [i_ε = 2], [MaxIdx(ρ) = 1] *)
  OutIdx DD Θh M4 lc3 [] 2 ∧ (∀ i, OutIdx DD Θh M4 lc3 [] i → i = 2) ∧ max_idx St4 ρB = 1%Z ∧
  (Z.of_nat 2 > max_idx St4 ρB)%Z ∧
  (* at [(Node,1)]: [i_{(Node,1)} = 1], [MaxIdx(ρ.(Node,1)) = 0] *)
  OutIdx DD Θh M4 lc3 [κN1] 1 ∧ (∀ i, OutIdx DD Θh M4 lc3 [κN1] i → i = 1) ∧ max_idx St4 pN = 0%Z ∧
  (Z.of_nat 1 > max_idx St4 pN)%Z.
Proof.
  pose proof (lem_parta DD FDf tCz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eCz tBx ΩBe St4 M4 (MkAtom 120) (MkRegion 120)
    [0] ts_f [] body_f Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 vf [lc3] [] (MkLTy Tree lc3) ΩBz lo0
    DD_wf wlog4 valid_tCz cc_tCz eq_refl AOfSort_AB0 M4_wf storewf4 sb_eCz out_root_ΩBe
    ltac:(apply observe_spec; reflexivity) eq_refl eq_refl ltac:(reflexivity) eq_refl eq_refl) as Hb.
  simpl in Hb.
  assert (Hu : ∀ π i j, OutIdx DD Θh M4 lc3 π i → OutIdx DD Θh M4 lc3 π j → i = j)
    by (intros π i j; apply OutIdx_functional, M4_unique).
  split_and!.
  - exact Hb.
  - exact OutIdx_lc3_nil.
  - intros i Hi. exact (Hu _ _ _ Hi OutIdx_lc3_nil).
  - reflexivity.
  - exact (Hb [] ltac:(constructor) 2 OutIdx_lc3_nil).
  - exact OutIdx_lc3_N1.
  - intros i Hi. exact (Hu _ _ _ Hi OutIdx_lc3_N1).
  - reflexivity.
  - exact (Hb [κN1] PathOf_Tree_N1 1 OutIdx_lc3_N1).
Qed.

(** ** The configuration corollary at [prog_f]'s initial configuration *)

Lemma Mf_res_Lb : MRes DD Θf Mf (lr Lb) (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

Lemma Mf_unique : MAtomsUnique Mf.
Proof.
  intros l1 l2 c1 c2 H1 H2 _. unfold Mf, init_menv in H1, H2.
  apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _].
Qed.

Theorem ex_parta_cfg :
  ∃ t G Ω l Ω' ts xs ef ks Ω0 Ω0',
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' ∧
    subtree_at t (ctx_addr CHole) =
      Some (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θf G Ω0 (EApp vf [lr Lb] []) tT Ω0'))) ks) ∧
    AlCtxEq Ω0 Ω ∧
    (∀ π, PathOf DD Tree π → WrittenIndexBound DD Θf [] Mf (lr Lb) π) ∧
    (* at [ε] and [(Node,1)]: index 0, nothing written *)
    (∀ i, OutIdx DD Θf Mf (lr Lb) [] i ↔ i = 0) ∧ max_idx [] pR = (-1)%Z ∧ (Z.of_nat 0 > max_idx [] pR)%Z ∧
    (∀ i, OutIdx DD Θf Mf (lr Lb) [κN1] i ↔ i = 0) ∧ max_idx [] pRN = (-1)%Z ∧ (Z.of_nat 0 > max_idx [] pRN)%Z.
Proof.
  destruct ex_cfgwf_f as (_ & _ & t & G & Ω & l & Ω' & Hw).
  destruct (parta_cfg DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree t G Ω l Ω' Hw)
    as (ts & xs & ef & ks & Ω0 & t0 & Ω0' & Hs & HΩ & Hb).
  (* the call's output location *)
  assert (Ht0 : t0 = tT).
  { pose proof Hw as (_ & Hv & _). pose proof (TValid_subtree (DD := DD) (FD := FDf) _ _ _ Hv Hs) as Happ.
    destruct G, Ω0, Ω0'. apply adequacy_App in Happ as (Hr & _). simpl in Hr.
    destruct Hr as (Hf0 & _ & _ & _ & _ & Hty & Hout & _). destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f)
      as (-> & _ & _). simpl in Hout, Hty. injection Hout as Hout.
    by destruct t0; simpl in *; subst. }
  subst t0. simpl in Hb.
  assert (H0 : OutIdx DD Θf Mf (lr Lb) [] 0) by (exists (cTree 0 0), (cTree 0 0); split_and!; [exact Mf_res_Lb|done|done]).
  assert (H1 : OutIdx DD Θf Mf (lr Lb) [κN1] 0) by (exists (cTree 0 0), (cP 0); split_and!; [exact Mf_res_Lb|done|done]).
  exists t, G, Ω, l, Ω', ts, xs, ef, ks, Ω0, Ω0'. split_and!.
  - exact Hw.
  - exact Hs.
  - exact HΩ.
  - exact Hb.
  - intros i. split; [intros Hi; eapply OutIdx_functional; [exact Mf_unique|exact Hi|exact H0]|intros ->; exact H0].
  - reflexivity.
  - exact (Hb [] ltac:(constructor) 0 H0).
  - intros i. split; [intros Hi; eapply OutIdx_functional; [exact Mf_unique|exact Hi|exact H1]|intros ->; exact H1].
  - reflexivity.
  - exact (Hb [κN1] PathOf_Tree_N1 0 H1).
Qed.
