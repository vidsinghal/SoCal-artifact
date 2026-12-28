(** * Store well-formedness under a name permutation (def:storewf, thm:equivariance item 2)

    All fourteen clauses of def:storewf, each carried by an arbitrary
    permutation, with no hypothesis on the state:
    1. swf:complete ([Complete]);
    2. swf:creal ([CReal]);
    3. def:allocwf ([AllocWF]);
    4. swf:nursery ([Nursery]);
    5. swf:claims-walk ([ClaimsWalk]);
    6. swf:claims-cover ([ClaimsCover]);
    7. swf:claims-disjoint ([ClaimsDisjoint]);
    8. swf:chains ([Chains]: [ChainsRoots], [ChainsUses], [ChainsEntry]);
    9. swf:entry-max ([EntryMax]);
    10. swf:node-order ([NodeOrder]);
    11. swf:cursor-cut ([CursorCut]);
    12. swf:straddler ([Straddler], with the spanning relation [Spans]);
    13. swf:member-front ([MemberFront], the universal production clause:
        existence of a boundary and a frontier, and the bound at every
        boundary, every frontier and every path);
    14. swf:nursery-cross ([NurseryCross]).

    Each clause is stated at the image of every component. A clause
    quantifies over every name, location, position, traversal derivation or
    address set of the permuted state; each such object is the image of its
    preimage (surjectivity), and each hypothesis about it is pulled back by
    the two-way laws of [SoCal.Results.PermStore]. Existence (boundaries,
    frontiers, end cursors, member read sets, stamps) is carried witness by
    witness.

    The converse [StoreWF_pm] goes through the inverse permutation. Every
    component returns exactly except the allocation environment, whose
    families return pointwise ([pm_aenv_inv : AEnvEq]); [StoreWF_proper]
    closes that gap. No equality of families is used. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Syntax Envs Resolve Traversal
  Results.Traversal Typing Chains Alloc StoreWF Results.StoreWF Perm Results.PermLaws Results.PermStore.

Ltac pull_vtree pm := let t := fresh "t" in intros t; rewrite <-(pm_vtree_inv_r pm t); generalize (pm_vtree (perm_inv pm) t); clear t.
Ltac pull_addr pm := let a := fresh "a" in intros a; rewrite <-(pm_addr_inv_r pm a); generalize (pm_addr (perm_inv pm) a); clear a.
Ltac pull_addrset pm := let X := fresh "X" in intros X; rewrite <-(pm_addrset_inv_r pm X); generalize (pm_addrset (perm_inv pm) X); clear X.

#[global] Instance pm_vtree_inj pm : Inj (=) (=) (pm_vtree pm).
Proof. intros a b H. by rewrite <-(pm_vtree_inv pm a), H, pm_vtree_inv. Qed.

Lemma pm_vj_inv pm j : pm_vj (perm_inv pm) (pm_vj pm j) = j.
Proof. destruct j as [p i t o]. unfold pm_vj. cbn [vj_pos vj_in vj_ty vj_out]. by rewrite pm_pos_inv. Qed.

#[global] Instance pm_vj_inj pm : Inj (=) (=) (pm_vj pm).
Proof. intros a b H. by rewrite <-(pm_vj_inv pm a), H, pm_vj_inv. Qed.

Lemma pm_vj_VJ pm ρ c τ c' : pm_vj pm (VJ ρ c τ c') = VJ (pm_pos pm ρ) c τ c'.
Proof. done. Qed.

Lemma Below_pm pm ρ π : Below (pm_pos pm ρ) π = pm_pos pm (Below ρ π).
Proof. done. Qed.

Lemma MkPos_pm pm R π : MkPos (pr pm R) π = pm_pos pm (MkPos R π).
Proof. done. Qed.

Lemma pm_locset_union' pm X Y : pm_locset pm X ∪ pm_locset pm Y = pm_locset pm (X ∪ Y).
Proof. by rewrite pm_locset_union. Qed.

Section spans.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).
  Local Notation Θ' := (pm_theta pm Θ).

  Lemma Spans_pm_fwd N L ρ : Spans DD Θ N L ρ → Spans DD Θ' (pm_locset pm N) (pa pm L) (pm_pos pm ρ).
  Proof.
    intros (π' & τ & Hne & Ht & Hp & Hin). exists π', τ. rewrite TyAt_pm. split_and!; try done.
    apply (pm_locset_bij pm N (MkLoc L (Below ρ π'))). done.
  Qed.
End spans.

Section spans_iff.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).
  Local Notation Θ' := (pm_theta pm Θ).

  Lemma Spans_pm N L ρ : Spans DD Θ' (pm_locset pm N) (pa pm L) (pm_pos pm ρ) ↔ Spans DD Θ N L ρ.
  Proof.
    split; [|apply Spans_pm_fwd]. intros H. apply (Spans_pm_fwd pm') in H.
    rewrite pm_theta_inv, pm_locset_inv, pm_pos_inv in H.
    change (pa pm' (pa pm L)) with (pa_inv pm (pa pm L)) in H. by rewrite pa_inv_l in H.
  Qed.
End spans_iff.

Section clauses.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).
  Local Notation Θ' := (pm_theta pm Θ).
  Local Notation pS S := (pm_store pm S).
  Local Notation pM M := (pm_menv pm M).
  Local Notation pA A := (pm_aenv pm A).
  Local Notation pC C := (pm_cenv pm C).
  Local Notation pX X := (pm_locset pm X).

  (** 1. swf:complete. *)
  Lemma Complete_pm_fwd S M Σ : Complete DD Θ S M Σ → Complete DD Θ' (pS S) (pM M) (pX Σ).
  Proof.
    intros H. unfold Complete. pull_loc pm. intros l Hl. rewrite pm_locset_bij in Hl.
    destruct (H l Hl) as (c & Hc & τ & c' & Ht & Hv). exists c. rewrite MRes_pm. split; [done|].
    exists τ, c'. rewrite loc_pos_pm, TyAt_pm, VWF_pm. done.
  Qed.

  (** 6. swf:claims-cover. *)
  Lemma ClaimsCover_pm_fwd S M U : ClaimsCover DD Θ S M U → ClaimsCover DD Θ' (pS S) (pM M) (pX U).
  Proof.
    intros H. unfold ClaimsCover. pull_pos pm. intros ρ i Ha Hi. rewrite AllocPos_pm in Ha. rewrite written_at_pm in Hi.
    destruct (H ρ i Ha Hi) as (lu & π' & τ & c & ce & k1 & k2 & Hu & Ht & Hp & -> & Hc & He & H1 & H2 & Hk).
    exists (pm_loc pm lu), π', τ, c, ce, k1, k2.
    rewrite pm_locset_bij, loc_pos_pm, TyAt_pm, MRes_pm, EndOf_pm, Below_pm. done.
  Qed.

  (** 7. swf:claims-disjoint. *)
  Lemma ClaimsDisjoint_pm_fwd S M U : ClaimsDisjoint DD Θ S M U → ClaimsDisjoint DD Θ' (pS S) (pM M) (pX U).
  Proof.
    intros H. unfold ClaimsDisjoint. pull_loc pm. intros l1. pull_loc pm. intros l2. pull_addrset pm. intros X1.
    pull_addrset pm. intros X2. intros Hu1 Hu2 Hne HR1 HR2. rewrite pm_locset_bij in Hu1. rewrite pm_locset_bij in Hu2.
    rewrite MemberReads_pm in HR1. rewrite MemberReads_pm in HR2. apply pm_addrset_disjoint.
    apply (H l1 l2); try done. intros ->. done.
  Qed.

  (** 8. swf:chains, its three conjuncts. *)
  Lemma ChainsRoots_pm_fwd C M N : ChainsRoots DD Θ C M N → ChainsRoots DD Θ' (pC C) (pM M) (pX N).
  Proof.
    intros H. unfold ChainsRoots. pull_loc pm. intros x. pull_loc pm. intros y cx cy Hx Hy Hp Hcx Hcy.
    rewrite pm_locset_bij in Hx. rewrite pm_locset_bij in Hy. rewrite MRes_pm in Hcx. rewrite MRes_pm in Hcy.
    rewrite !loc_pos_pm in Hp. apply (inj (pm_pos pm)) in Hp. rewrite loc_pos_pm, FieldJoined_pm. by apply H.
  Qed.

  Lemma ChainsUses_pm_fwd C N : ChainsUses C N → ChainsUses (pC C) (pX N).
  Proof.
    intros H. unfold ChainsUses. pull_loc pm. intros x. pull_loc pm. intros l1. pull_loc pm. intros l2 le1 le2 Hx H1 H2 Hs1 Hs2.
    rewrite pm_locset_bij in Hx. rewrite lookup_pm_cenv in H1. rewrite lookup_pm_cenv in H2.
    apply fmap_Some in H1 as (le1' & H1 & ->). apply fmap_Some in H2 as (le2' & H2 & ->).
    rewrite le_source_pm in Hs1. rewrite le_source_pm in Hs2.
    apply fmap_Some in Hs1 as (s1 & Hs1 & Hs1'). apply fmap_Some in Hs2 as (s2 & Hs2 & Hs2').
    apply (inj (pm_loc pm)) in Hs1'. apply (inj (pm_loc pm)) in Hs2'. subst. f_equal. eapply H; eauto.
  Qed.

  Lemma ChainsEntry_pm_fwd C A N : ChainsEntry DD Θ C A N → ChainsEntry DD Θ' (pC C) (pA A) (pX N).
  Proof.
    intros H. unfold ChainsEntry. pull_reg pm. intros R π. pull_loc pm. intros E HO%Observe_loc_pm HE.
    rewrite pm_locset_bij in HE. rewrite InSources_pm. by apply (H R π E).
  Qed.

  Lemma Chains_pm_fwd C A M N : Chains DD Θ C A M N → Chains DD Θ' (pC C) (pA A) (pM M) (pX N).
  Proof.
    intros (H1 & H2 & H3). split_and!; [by apply ChainsRoots_pm_fwd|by apply ChainsUses_pm_fwd|by apply ChainsEntry_pm_fwd].
  Qed.

  (** 9. swf:entry-max. *)
  Lemma EntryMax_pm_fwd A M N : EntryMax DD Θ A M N → EntryMax DD Θ' (pA A) (pM M) (pX N).
  Proof.
    intros H. unfold EntryMax. pull_reg pm. intros R π. pull_loc pm. intros E. pull_loc pm. intros x cx cE HO%Observe_loc_pm Hx Hp Hcx HcE.
    rewrite pm_locset_bij in Hx. rewrite MRes_pm in Hcx. rewrite MRes_pm in HcE.
    rewrite loc_pos_pm, MkPos_pm in Hp. apply (inj (pm_pos pm)) in Hp. by apply (H R π E x).
  Qed.

  (** 10. swf:node-order. *)
  Lemma NodeOrder_pm_fwd S M U : NodeOrder DD Θ S M U → NodeOrder DD Θ' (pS S) (pM M) (pX U).
  Proof.
    intros H. unfold NodeOrder. pull_loc pm. intros lu c τ c'. pull_vtree pm. intros t. pull_vtree pm. intros t'.
    intros Hu Hc Ht Hv Hcl Hsub. pull_addr pm. intros a Ha Hne.
    rewrite pm_locset_bij in Hu. rewrite MRes_pm in Hc. rewrite loc_pos_pm, TyAt_pm in Ht. rewrite Valid_pm in Hv.
    rewrite vconcl_pm, loc_pos_pm, <-pm_vj_VJ in Hcl. apply (inj (pm_vj pm)) in Hcl.
    apply elem_of_subtrees_pm in Hsub as (s & Hs & Hst). apply (inj (pm_vtree pm)) in Hst. subst s.
    rewrite reads_pm, pm_addr_elem_of_pm_addrset in Ha.
    rewrite vt_inst_pm in Hne. change (MkAddr (vi_pos (pm_vinst pm (vt_inst t'))) (vi_i (pm_vinst pm (vt_inst t'))))
      with (pm_addr pm (MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')))) in Hne.
    assert (Hne' : a ≠ MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t'))) by (intros ->; done).
    destruct (H lu c τ c' t t' Hu Hc Ht Hv Hcl Hs a Ha Hne') as (n0 & n & H0 & H1 & Hlt).
    exists n0, n. rewrite vt_inst_pm.
    change (MkAddr (vi_pos (pm_vinst pm (vt_inst t'))) (vi_i (pm_vinst pm (vt_inst t'))))
      with (pm_addr pm (MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')))).
    rewrite !Stamp_pm. done.
  Qed.

  (** 11. swf:cursor-cut. *)
  Lemma CursorCut_pm_fwd S M N U : CursorCut DD Θ S M N U → CursorCut DD Θ' (pS S) (pM M) (pX N) (pX U).
  Proof.
    intros H. unfold CursorCut. pull_loc pm. intros lx c τ π1 π3 k1 k2 i1 i2 Hx Hb Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hlt2.
    rewrite pm_locset_union', pm_locset_bij in Hx. rewrite MemBoundary_pm in Hb. rewrite loc_pos_pm, TyAt_pm in Ht.
    rewrite loc_pos_pm, Below_pm, written_at_pm in Hi1. rewrite loc_pos_pm, Below_pm, written_at_pm in Hi2.
    destruct (H lx c τ π1 π3 k1 k2 i1 i2 Hx Hb Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hlt2) as (n1 & n2 & H1 & H2 & Hlt).
    exists n1, n2. rewrite loc_pos_pm, !Below_pm, <-!pm_addr_MkAddr, !Stamp_pm. done.
  Qed.

  (** 12. swf:straddler. *)
  Lemma Straddler_pm_fwd C A N : Straddler DD Θ C A N → Straddler DD Θ' (pC C) (pA A) (pX N).
  Proof.
    intros H. unfold Straddler. pull_reg pm. intros R π. pull_loc pm. intros E. pull_loc pm. intros x HO%Observe_loc_pm Hx Hp Hs.
    rewrite pm_locset_bij in Hx. rewrite loc_pos_pm, MkPos_pm in Hp. apply (inj (pm_pos pm)) in Hp.
    rewrite loc_atom_pm, MkPos_pm, Spans_pm in Hs. apply ChainRoot_pm. by apply (H R π E x).
  Qed.

  (** 13. swf:member-front, universal: the boundary and the frontier exist,
      and the bound holds at every boundary, every frontier and every path. *)
  Lemma MemberFront_pm_fwd S A M N U : MemberFront DD Θ S A M N U → MemberFront DD Θ' (pS S) (pA A) (pM M) (pX N) (pX U).
  Proof.
    intros H. unfold MemberFront. pull_reg pm. intros R π. pull_loc pm. intros E. pull_loc pm. intros lx HO%Observe_loc_pm Hx Hp Hd.
    rewrite pm_locset_union', pm_locset_bij in Hx. rewrite loc_pos_pm, MkPos_pm in Hp. apply (inj (pm_pos pm)) in Hp.
    rewrite MDef_pm in Hd. destruct (H R π E lx HO Hx Hp Hd) as [(cb & cf & Hb & Hf) Hall]. split.
    - exists cb, cf. rewrite MemBoundary_pm, Front_pm. done.
    - intros cb' cf' τ π' Hb' Hf' Ht Hpo. rewrite MemBoundary_pm in Hb'. rewrite Front_pm in Hf'.
      rewrite MkPos_pm, TyAt_pm in Ht. by apply (Hall cb' cf' τ π').
  Qed.

  (** 14. swf:nursery-cross. *)
  Lemma NurseryCross_pm_fwd M N : NurseryCross DD Θ M N → NurseryCross DD Θ' (pM M) (pX N).
  Proof.
    intros H. unfold NurseryCross. pull_loc pm. intros x. pull_loc pm. intros y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy Ht.
    rewrite pm_locset_bij in Hx. rewrite pm_locset_bij in Hy. rewrite !loc_pos_pm in Hp. apply (inj (pm_pos pm)) in Hp.
    rewrite MRes_pm in Hcx. rewrite MRes_pm in Hcy. rewrite loc_pos_pm, TyAt_pm in Ht. by apply (H x y cx cy τ).
  Qed.

  (** def:storewf, all fourteen clauses. *)
  Theorem StoreWF_pm_fwd Σ C A N U M S :
    StoreWF DD Θ Σ C A N U M S → StoreWF DD Θ' (pX Σ) (pC C) (pA A) (pX N) (pX U) (pM M) (pS S).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14). split_and!.
    - by apply Complete_pm_fwd.
    - by apply CReal_pm_fwd.
    - by apply AllocWF_pm_fwd.
    - by apply Nursery_pm_fwd.
    - by apply ClaimsWalk_pm_fwd.
    - by apply ClaimsCover_pm_fwd.
    - by apply ClaimsDisjoint_pm_fwd.
    - by apply Chains_pm_fwd.
    - by apply EntryMax_pm_fwd.
    - by apply NodeOrder_pm_fwd.
    - by apply CursorCut_pm_fwd.
    - by apply Straddler_pm_fwd.
    - by apply MemberFront_pm_fwd.
    - by apply NurseryCross_pm_fwd.
  Qed.

  (** The preamble's reading conditions. *)
  Lemma StoreWFDomain_pm M S : StoreWFDomain DD Θ' (pM M) (pS S) ↔ StoreWFDomain DD Θ M S.
  Proof. unfold StoreWFDomain. by rewrite WLog_AllocPos_pm. Qed.
End clauses.

(** The converse: through the inverse, with the allocation environment's
    families returned pointwise. *)
Section storewf_iff.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).

  Theorem StoreWF_pm Σ C A N U M S :
    StoreWF DD (pm_theta pm Θ) (pm_locset pm Σ) (pm_cenv pm C) (pm_aenv pm A) (pm_locset pm N) (pm_locset pm U)
      (pm_menv pm M) (pm_store pm S) ↔ StoreWF DD Θ Σ C A N U M S.
  Proof.
    split; [|apply StoreWF_pm_fwd]. intros H. apply (StoreWF_pm_fwd pm') in H.
    rewrite pm_theta_inv, !pm_locset_inv, pm_cenv_inv, pm_menv_inv, pm_store_inv in H.
    eapply StoreWF_proper; [|exact H]. apply pm_aenv_inv.
  Qed.
End storewf_iff.
