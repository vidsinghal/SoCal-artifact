(** * D-App trace transport, stage 1: the declaration body to its exact Freshen output

    The tree is [subst_fresh_tree sup Γ e Θ t] ([SoCal.Results.SubstFresh]):
    regions renamed by the product of swaps [f_R] (each bound region and
    its pick) at every node's own region typing environment, then atoms by
    [f_A], then Freshen's variable traversal.
    - Atoms: an atom renaming keeps every trace ([IsTrace_am]).
    - Variables: the traversal keeps every node's rule, own block and bound
      region ([vlab_keeps], [vt_keeps]), so traces are kept up to
      extensional block equality ([keeps_traces]).
    - Regions: Freshen moves locally bound regions. At every address the
      subtree's traces are the original subtree's relabelled by the swap
      ([rg_trace]), and its four sets are the original's read through the
      inverse swap ([freshen_moves]; [SoCal.Results.TraceRegion] at the
      subtree's own environment).
    - Erasure: at the root no trace key and no [MustAgree] member stands at
      a moved region. Every one stands at a region of the root's input
      allocation domain ([SoCal.Results.TraceDom]); a bound region or a
      pick occurs in no input, so the swap fixes it. The root's traces are
      the original's up to extensional block equality, and the four sets
      are equal ([freshen_root]).
    Hypotheses are those of lem:subst-fresh as [SoCal.Results.SubstFresh]
    states them; nothing about traces is assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent Results.Coherent
  Rename Results.Rename Prepare AtomMap RegionMap Results.AtomMap Results.RegionMap KeyImage Results.KeyImage
  Results.OutputAtoms Results.RenameAtom Results.SubstReg Results.SubstBridge Results.RegionSupport
  Results.RegionEquiv Results.FreshenInv Results.FreshenVar Results.SubstFresh Results.AllocDomain
  Flow Results.Flow Traces Results.Traces Results.TraceRename Results.TraceRegion Results.TraceMap Results.TraceDom.

(** ** Freshen's variable traversal keeps every key *)

Definition ehead (e : Expr) : nat :=
  match e with
  | EVal _ => 0 | EApp _ _ _ => 1 | EData _ _ _ => 2 | ELet _ _ _ _ => 3 | ELetLoc _ _ _ => 4
  | ELetRegion _ _ _ => 5 | ECase _ _ => 6
  end.

Lemma fr_head Γ e sup e' s : fr Γ e sup = Some (e', s) → ehead e' = ehead e.
Proof.
  destruct e; simpl; intros H; repeat (apply bind_Some in H as ([? ?] & _ & H); simpl in H); by simplify_eq/=.
Qed.

Lemma vsubj_head Γr e sup : ehead (vsubj Γr e sup) = ehead e.
Proof. unfold vsubj. destruct (fr Γr e sup) as [[e' s]|] eqn:E; [by apply fr_head in E|done]. Qed.

Lemma vlab_keeps DD FD st lab ks : TValid DD FD (RNode lab ks) → VInv st (lconcl lab) → NodeKeeps DD lab (vlab st lab).
Proof.
  intros Hv HI. destruct st as [Γr Gn sup]. destruct lab as [r J]. unfold NodeKeeps, vlab. cbn [lrule lconcl]. split; [done|].
  destruct J as [[Θ G Ω e t Ω']|[Θ s G Ω p t Ω']|j|j]; cbn [vjudg vs_ren vs_env vs_sup] in HI |- *.
  2: destruct r; (split; [apply TE_refl|done]).
  2-3: split; [apply TE_refl|done].
  pose proof HI as (HId & _ & _ & Hal & _). pose proof (vsubj_head Γr e sup) as Hh.
  destruct e as [v|f locs args|K l args|x t1 e1 e2|l le e0|R τa e0|v pats].
  - destruct (vsubj Γr (EVal v) sup) eqn:Ev; simpl in Hh; try discriminate. destruct r; (split; [apply TE_refl|done]).
  - destruct (vsubj Γr (EApp f locs args) sup) eqn:Ev; simpl in Hh; try discriminate.
    destruct r; (split; [apply TE_refl|done]).
  - unfold vsubj. simpl. rewrite (ren_loc_id Γr l HId). destruct r; (split; [apply TE_refl|done]).
  - destruct (vsubj Γr (ELet x t1 e1 e2) sup) eqn:Ev; simpl in Hh; try discriminate.
    destruct r; (split; [apply TE_refl|done]).
  - destruct (letloc_subj Γr Gn (tc_G G) (tc_S G) sup l le e0 _ _ HI) as (sup1 & e0' & s' & _ & Hfr & _).
    unfold vsubj. rewrite Hfr. destruct r; (split; [apply TE_refl|done]).
  - destruct (letregion_subj Γr Gn (tc_G G) (tc_S G) sup R τa e0 _ _ HI) as (sup1 & e0' & s' & _ & Hfr & _).
    unfold vsubj. rewrite Hfr. destruct r; (split; [apply TE_refl|done]).
  - destruct (vsubj Γr (ECase v pats) sup) eqn:Ev; simpl in Hh; try discriminate.
    destruct r; (split; [apply TE_refl|done]).
Qed.

Lemma vt_keeps DD FD st t : TValid DD FD t → VInv st (tconcl t) → rtree_rel (NodeKeeps DD) t (vt st t).
Proof.
  intros Hv HI. apply rtree_rel_addr.
  - intros p. exact (proj1 (subtree_at_vt t st p)).
  - intros p a b Ha Hb. destruct (vt_nodes DD FD t st p a Hv HI Ha) as (st' & Hb' & HI').
    rewrite Hb in Hb'. injection Hb' as ->.
    unfold label_at in Ha. destruct (subtree_at t p) as [[a' ks]|] eqn:Hs; [|done]. simpl in Ha. injection Ha as ->.
    apply (vlab_keeps DD FD st' a ks); [by eapply TValid_subtree|done].
Qed.

(** ** The region stage at every address *)

Section rgsub.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.
  Context (DD : Decls) (FD : list FunDecl) (D : Region → Prop).

  Lemma subtree_rg_inv t Θ2 p s : Inv (σ := σ) DD FD D t Θ2 → subtree_at t p = Some s →
    ∃ Θp, subtree_at (rg_tree σ Θ2 t) p = Some (rg_tree σ Θp s) ∧ Inv (σ := σ) DD FD D s Θp.
  Proof.
    revert t Θ2. induction p as [|i p IH]; intros [lab ks] Θ2 HI Hs.
    - simpl in Hs. injection Hs as <-. by exists Θ2.
    - rewrite subtree_at_cons in Hs. destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs.
      destruct (IH k (child_theta σ Θ2 lab) (Inv_child DD FD D lab ks i k Θ2 HI Hk) Hs) as (Θp & Hs' & HI').
      exists Θp. split; [|done]. cbn [rg_tree]. rewrite subtree_at_cons, list_lookup_map_std, Hk. done.
  Qed.
End rgsub.

(** ** Stage 1 *)

Section freshen.
  Context (DD : Decls) (FD : list FunDecl).
  Context (t : rtree TLabel) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (Ω Ω' : AlCtx) (e : Expr) (τ̂ : LTy)
    (Θc : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) (fd : FunDecl) (sup : list Name) (e' : Expr).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ̂ Ω'))
    (Hfd : fd ∈ FD) (Hb : fd_body fd = e) (Hgr : Grounded (MkTyCtx Γ Σ C) Ω M (fill E r) FD)
    (Hpk : FreshPicks Θc S M E r FD sup) (HΘ : ∀ R, is_Some (Θ !! R) → is_Some (Θc !! R))
    (Hsc : SFScope e) (Hout : SFOutputs (MkTyCtx Γ Σ C) Ω e τ̂ Ω') (Hreg : SFRegs (MkTyCtx Γ Σ C) Ω e τ̂ Ω')
    (Hlocs : SFLocs Γ Σ) (Hfr : freshen sup e = Some e').

  Local Notation ps := (zip (regions_of (expr_binders e)) (regions_of sup)).
  Local Notation fR := (rfwd ps).
  Local Notation rb := (rbwd ps).
  Local Notation fA := (sf_atoms sup e).
  Local Notation D := (λ R : Region, NRegion R ∉ sup).
  Local Notation t1 := (rg_tree fR Θ t).
  Local Notation t2 := (am_tree fA t1).
  Local Notation t' := (subst_fresh_tree sup Γ e Θ t).

  Lemma fr_defined : is_Some (freshen sup e).
  Proof. by rewrite Hfr. Qed.

  Lemma fr_inv : Inv (σ := fR) DD FD D t Θ.
  Proof.
    destruct Hsc as [Hsa Hsf], Hreg as [Hrd Hrg]. split_and!; [done| |].
    - exact (stage1_good DD FD t Θ Γ Σ C Ω Ω' e τ̂ Θc S M E r fd sup Hv Hcc Hc Hfd Hb Hgr Hpk HΘ fr_defined Hsa Hsf Hout Hrd Hrg).
    - rewrite Hc. exact (stage1_theta DD FD t Θ Γ Σ C Ω Ω' e τ̂ Θc S M E r fd sup Hv Hc Hfd Hb Hpk HΘ fr_defined Hsa Hsf Hout Hrd Hrg).
  Qed.

  Lemma fr_keeps : rtree_rel (NodeKeeps DD) t2 t'.
  Proof.
    destruct Hsc as [Hsa Hsf], Hreg as [Hrd Hrg]. unfold subst_fresh_tree. apply (vt_keeps DD FD).
    - exact (stage2_valid DD FD t Θ Γ Σ C Ω Ω' e τ̂ Θc S M E r fd sup Hv Hcc Hc Hfd Hb Hgr Hpk HΘ fr_defined Hsa Hsf Hout Hrd Hrg).
    - exact (stage3_inv DD FD t Θ Γ Σ C Ω Ω' e τ̂ Θc S M E r fd sup Hv Hcc Hc Hfd Hb Hgr Hpk HΘ fr_defined Hsa Hsf Hout Hrd Hrg
        Hlocs).
  Qed.

  (** *** The moves, at every address *)

  Theorem freshen_moves p s : subtree_at t p = Some s → ∃ s', subtree_at t' p = Some s' ∧
    (∀ tr, IsTrace DD s tr → ∃ tr', IsTrace DD s' tr' ∧ TraceEq tr' (rg_trace fR rb tr)) ∧
    (∀ tr', IsTrace DD s' tr' → ∃ tr, IsTrace DD s tr ∧ TraceEq tr' (rg_trace fR rb tr)) ∧
    ∀ q', (W DD s' q' ↔ W DD s (rg_pos rb q')) ∧ (W_all DD s' q' ↔ W_all DD s (rg_pos rb q')) ∧
          (FirstRead DD s' q' ↔ FirstRead DD s (rg_pos rb q')) ∧ (MustAgree DD s' q' ↔ MustAgree DD s (rg_pos rb q')).
  Proof.
    intros Hs. destruct (subtree_rg_inv (σ := fR) DD FD D t Θ p s fr_inv Hs) as (Θp & Hs1 & HI).
    assert (Hs2 : subtree_at t2 p = Some (am_tree fA (rg_tree fR Θp s))).
    { unfold am_tree. rewrite subtree_at_tmap, Hs1. done. }
    destruct (rtree_rel_subtree _ _ _ p _ fr_keeps Hs2) as (s' & Hs' & Hr).
    exists s'. split; [done|]. destruct (keeps_traces DD _ _ Hr) as (H1 & H2 & H3). split_and!.
    - intros tr Ht. destruct (IsTrace_rg_1 DD FD D s tr Ht Θp HI) as (tr1 & Ht1 & He1).
      apply (proj2 (IsTrace_am DD fA _ tr1)) in Ht1. destruct (H1 tr1 Ht1) as (tr' & Ht' & He').
      exists tr'. split; [done|]. eapply TE_trans; [apply TE_sym, He'|exact He1].
    - intros tr' Ht'. destruct (H2 tr' Ht') as (tr1 & Ht1 & He'). apply (proj1 (IsTrace_am DD fA _ tr1)) in Ht1.
      destruct (IsTrace_rg_2 DD FD D _ tr1 Ht1 s Θp eq_refl HI) as (tr & Ht & He1).
      exists tr. split; [done|]. eapply TE_trans; [apply TE_sym, He'|exact He1].
    - intros q'. destruct (H3 q') as (HW & HWa & HF & HM). split_and!.
      + rewrite HW, (W_am DD fA). apply (W_rg DD FD D s Θp q' HI).
      + rewrite HWa, (W_all_am DD fA). apply (W_all_rg DD FD D s Θp q' HI).
      + rewrite HF, (FirstRead_am DD fA). apply (FirstRead_rg DD FD D s Θp q' HI).
      + rewrite HM, (MustAgree_am DD fA). apply (MustAgree_rg DD FD D s Θp q' HI).
  Qed.

  (** *** Erasure: the root's keys stand off the moved regions *)

  Lemma fr_dom_fixed R : is_Some (ac_A Ω !! R) → fR R = R ∧ rb R = R.
  Proof.
    intros [st Hst]. assert (Hf : sf_regions sup e R = R).
    { destruct Hsc as [Hsa Hsf], Hreg as [Hrd Hrg].
      apply (root_region_fixed DD FD t Θ Γ Σ C Ω Ω' e τ̂ Θc S M E r fd sup Hv Hcc Hc Hfd Hb Hgr Hpk HΘ fr_defined
        Hsa Hsf Hout Hrd Hrg).
      - rewrite Hc. right. left. right. right. right. left. exists R, st. split; [done|by left].
      - intros Hbd. apply (proj1 (Hrg R Hbd)). right. right. right. left. exists R, st. split; [done|by left]. }
    unfold sf_regions in Hf. split; [exact Hf|]. rewrite <-Hf at 1. apply rbwd_rfwd.
  Qed.

  Lemma fr_pos_fixed q : is_Some (ac_A Ω !! pos_region q) → rg_pos fR q = q ∧ rg_pos rb q = q.
  Proof.
    destruct q as [R π]. simpl. intros H. destruct (fr_dom_fixed R H) as [H1 H2].
    unfold rg_pos. simpl. by rewrite H1, H2.
  Qed.

  (** A position whose inverse-swap image is in the input domain is that
      image. *)
  Lemma fr_pos_back q : is_Some (ac_A Ω !! pos_region (rg_pos rb q)) → rg_pos rb q = q.
  Proof.
    intros H. destruct (fr_pos_fixed _ H) as [H1 _]. destruct q as [R π]. unfold rg_pos in *. simpl in *.
    injection H1 as H1. rewrite rfwd_rbwd in H1. by rewrite <-H1.
  Qed.

  Lemma fr_root_in : jin (tconcl t) = Some (ac_A Ω).
  Proof. by rewrite Hc. Qed.

  Lemma fr_trace_fixed tr : IsTrace DD t tr → TraceEq (rg_trace fR rb tr) tr.
  Proof.
    intros Ht. pose proof (trace_keys_dom t tr Ht Hv Hcc _ fr_root_in) as Hk. clear Ht.
    induction tr as [|b tr IH]; [constructor|]. constructor.
    - destruct b as [q|w]; simpl.
      + apply fr_pos_fixed, Hk. apply TrKey_cons. by left.
      + intros q'. destruct (w q') eqn:E1.
        * rewrite (proj2 (fr_pos_fixed q' (Hk q' ltac:(apply TrKey_cons; by left)))). done.
        * destruct (w (rg_pos rb q')) eqn:E2; [|done].
          assert (Hq : rg_pos rb q' = q') by (apply fr_pos_back, Hk; apply TrKey_cons; by left).
          rewrite Hq in E2. congruence.
    - apply IH. intros q Hq. apply Hk. apply TrKey_cons. by right.
  Qed.

  (** At the root: the same traces up to extensional block equality, and
      the same four sets. *)
  Theorem freshen_root :
    (∀ tr, IsTrace DD t tr → ∃ tr', IsTrace DD t' tr' ∧ TraceEq tr' tr) ∧
    (∀ tr', IsTrace DD t' tr' → ∃ tr, IsTrace DD t tr ∧ TraceEq tr' tr) ∧
    ∀ q, (W DD t' q ↔ W DD t q) ∧ (W_all DD t' q ↔ W_all DD t q) ∧ (FirstRead DD t' q ↔ FirstRead DD t q) ∧
         (MustAgree DD t' q ↔ MustAgree DD t q).
  Proof.
    destruct (freshen_moves [] t eq_refl) as (s' & Hs' & H1 & H2 & H3). simpl in Hs'. injection Hs' as <-.
    assert (HE : ExpClause (tconcl t)) by (by rewrite Hc).
    split_and!.
    - intros tr Ht. destruct (H1 tr Ht) as (tr' & Ht' & He). exists tr'. split; [done|].
      eapply TE_trans; [exact He|by apply fr_trace_fixed].
    - intros tr' Ht'. destruct (H2 tr' Ht') as (tr & Ht & He). exists tr. split; [done|].
      eapply TE_trans; [exact He|by apply fr_trace_fixed].
    - intros q. destruct (H3 q) as (HW & HWa & HF & HM). split_and!.
      + rewrite HW. split; intros Hq.
        * by rewrite <-(fr_pos_back q (W_dom t _ _ Hv Hcc fr_root_in Hq)).
        * by rewrite (proj2 (fr_pos_fixed q (W_dom t _ _ Hv Hcc fr_root_in Hq))).
      + rewrite HWa. split; intros Hq.
        * pose proof (W_all_sub_W _ _ Hv Hcc HE Hq) as Hw. by rewrite <-(fr_pos_back q (W_dom t _ _ Hv Hcc fr_root_in Hw)).
        * pose proof (W_all_sub_W _ _ Hv Hcc HE Hq) as Hw. by rewrite (proj2 (fr_pos_fixed q (W_dom t _ _ Hv Hcc fr_root_in Hw))).
      + rewrite HF. split; intros Hq.
        * by rewrite <-(fr_pos_back q (FirstRead_dom t _ _ Hv Hcc fr_root_in Hq)).
        * by rewrite (proj2 (fr_pos_fixed q (FirstRead_dom t _ _ Hv Hcc fr_root_in Hq))).
      + rewrite HM. split; intros Hq.
        * by rewrite <-(fr_pos_back q (MustAgree_dom t Hv Hcc _ fr_root_in _ Hq)).
        * by rewrite (proj2 (fr_pos_fixed q (MustAgree_dom t Hv Hcc _ fr_root_in _ Hq))).
  Qed.
End freshen.
