(** * The name-permutation action on the runtime state (def:name-permutation, thm:equivariance item 2)

    The store's events, their order and their stamps are kept: [pm_store]
    maps each event's address through its position's region and leaves its
    index and constructor. Cursors, paths, constructor names and datatype
    names carry no name, so they are fixed. This file carries every runtime
    relation def:storewf reads to the permuted state. Where a relation is read
    in a hypothesis (store reads, traversals, resolution, end cursors, read
    sets, boundaries, frontiers, the joining relation, chain roots) the law is
    two-way; the rest (realization, allocation well-formedness, the nursery
    and walks, position chains, formation) are stated forward, and their
    converse is the forward law at the inverse:
    - the store's reads: addresses, write-once, lookup, the tag judgment,
      written indices, stamps, maximum indices, the write log;
    - traversal derivations ([pm_vtree], node for node: only each node's
      position moves), their validity, nodes and read sets, and the
      traversal judgment [VWF];
    - location resolution, allocated positions and definedness, the
      location map's formation conditions, and allocation environments of
      their sort;
    - constraint realization, allocation well-formedness, the nursery and
      consumable walks, end cursors, member read sets, boundaries and
      frontiers, position chains and the joining relation.

    Every statement holds for an arbitrary permutation, with no hypothesis
    on the store, the location map or the declarations: no write-once, no
    formation and no uniqueness. A relation that is functional only under
    such a hypothesis (the end cursor, the frontier, a read set) is carried
    as a relation, witness by witness. A converse is obtained through the
    inverse permutation, never by deciding whether a traversal exists; the
    negative case of the frontier ("no traversal exists") is carried by the
    two-way law for [VWF]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Syntax Envs Resolve Traversal
  Results.Traversal Typing Chains Alloc Perm Results.PermLaws.

(** ** The action on traversal derivations and address sets *)

Section act.
  Context (pm : NamePerm).

  (** One rule instance: only its position carries a name. *)
  Definition pm_vinst (r : vinst) : vinst :=
    VInst (pm_pos pm (vi_pos r)) (vi_i r) (vi_CF r) (vi_ty r) (vi_con r) (vi_fields r) (vi_n r) (vi_m r) (vi_p r)
      (vi_d r) (vi_g r) (vi_f r).

  Fixpoint pm_vtree (t : vtree) : vtree :=
    match t with VNode r kids => VNode (pm_vinst r) (List.map pm_vtree kids) end.

  Definition pm_vj (j : vjudg) : vjudg := VJ (pm_pos pm (vj_pos j)) (vj_in j) (vj_ty j) (vj_out j).

  Definition pm_addrset (X : gset Addr) : gset Addr := set_map (pm_addr pm) X.
End act.

(** ** Surjectivity, sort by sort: a statement for every image is one for
    every name. *)

Section surj.
  Context (pm : NamePerm).

  Lemma forall_pr (P : Region → Prop) : (∀ R, P (pr pm R)) → ∀ R, P R.
  Proof. intros H R. rewrite <-(pr_inv_r pm R). apply H. Qed.
  Lemma forall_pa (P : Atom → Prop) : (∀ a, P (pa pm a)) → ∀ a, P a.
  Proof. intros H a. rewrite <-(pa_inv_r pm a). apply H. Qed.
  Lemma forall_pm_pos (P : Pos → Prop) : (∀ ρ, P (pm_pos pm ρ)) → ∀ ρ, P ρ.
  Proof. intros H ρ. rewrite <-(pm_pos_inv_r pm ρ). apply H. Qed.

  Lemma loc_pos_pm l : loc_pos (pm_loc pm l) = pm_pos pm (loc_pos l).
  Proof. done. Qed.
  Lemma loc_atom_pm l : loc_atom (pm_loc pm l) = pa pm (loc_atom l).
  Proof. done. Qed.
End surj.

(** Pull a universally bound name back through the permutation: the goal
    [∀ x, P x] becomes [∀ y, P (π y)] (surjectivity). *)
Ltac pull_loc pm := let l := fresh "l" in intros l; rewrite <-(pm_loc_inv_r pm l); generalize (pm_loc (perm_inv pm) l); clear l.
Ltac pull_reg pm := let R := fresh "R" in intros R; rewrite <-(pr_inv_r pm R); generalize (pr_inv pm R); clear R.
Ltac pull_pos pm := let ρ := fresh "ρ" in intros ρ; rewrite <-(pm_pos_inv_r pm ρ); generalize (pm_pos (perm_inv pm) ρ); clear ρ.

(** ** The store *)

Section store.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  Lemma pm_addr_inv a : pm_addr pm' (pm_addr pm a) = a.
  Proof. destruct a as [ρ i]. unfold pm_addr. cbn [addr_pos addr_idx]. by rewrite pm_pos_inv. Qed.
  Lemma pm_addr_inv_r a : pm_addr pm (pm_addr pm' a) = a.
  Proof. destruct a as [ρ i]. unfold pm_addr. cbn [addr_pos addr_idx]. by rewrite pm_pos_inv_r. Qed.

  #[global] Instance pm_addr_inj : Inj (=) (=) (pm_addr pm).
  Proof. intros a b H. by rewrite <-(pm_addr_inv a), H, pm_addr_inv. Qed.
  #[global] Instance pm_event_inj : Inj (=) (=) (pm_event pm).
  Proof.
    intros [a K] [b K'] H. pose proof (f_equal fst H) as Ha. pose proof (f_equal snd H) as Hk.
    cbn [fst snd pm_event] in Ha, Hk. subst K'. by apply (inj (pm_addr pm)) in Ha as ->.
  Qed.

  Lemma pm_addr_MkAddr ρ i : pm_addr pm (MkAddr ρ i) = MkAddr (pm_pos pm ρ) i.
  Proof. done. Qed.

  Lemma forall_pm_addr (P : Addr → Prop) : (∀ a, P (pm_addr pm a)) → ∀ a, P a.
  Proof. intros H a. rewrite <-(pm_addr_inv_r a). apply H. Qed.

  (** The events keep their order: the [n]-th event of the image is the
      image of the [n]-th event. *)
  Lemma lookup_pm_store S n : pm_store pm S !! n = pm_event pm <$> S !! n.
  Proof. unfold pm_store. apply list_lookup_fmap. Qed.
  Lemma length_pm_store S : length (pm_store pm S) = length S.
  Proof. unfold pm_store. apply length_fmap. Qed.

  Lemma addrs_pm S : addrs (pm_store pm S) = pm_addr pm <$> addrs S.
  Proof. induction S as [|[a K] S IH]; [done|]. unfold addrs, pm_store in *. rewrite !fmap_cons, IH. done. Qed.

  Lemma elem_of_addrs_pm S a : a ∈ addrs (pm_store pm S) ↔ pm_addr pm' a ∈ addrs S.
  Proof. rewrite <-(pm_addr_inv_r a) at 1. rewrite addrs_pm. apply elem_of_list_fmap_inj, _. Qed.

  Lemma WriteOnce_pm S : WriteOnce (pm_store pm S) ↔ WriteOnce S.
  Proof. unfold WriteOnce. rewrite addrs_pm. apply NoDup_fmap, _. Qed.

  Lemma Lookup_pm S ρ i K : Lookup (pm_store pm S) (pm_pos pm ρ) i K ↔ Lookup S ρ i K.
  Proof.
    unfold Lookup. setoid_rewrite lookup_pm_store. split.
    - intros (n & Hn). exists n. apply fmap_Some in Hn as (ev & Hev & Heq).
      change (MkAddr (pm_pos pm ρ) i, K) with (pm_event pm (MkAddr ρ i, K)) in Heq.
      apply (inj (pm_event pm)) in Heq. by subst.
    - intros (n & Hn). exists n. by rewrite Hn.
  Qed.

  Lemma TagAt_pm S ρ i K : TagAt (pm_store pm S) (pm_pos pm ρ) i K ↔ TagAt S ρ i K.
  Proof. unfold TagAt. by rewrite WriteOnce_pm, Lookup_pm. Qed.

  (** The written indices at a position are those at its preimage. *)
  Lemma written_at_pm S ρ : written_at (pm_store pm S) (pm_pos pm ρ) = written_at S ρ.
  Proof.
    apply set_eq. intros i. rewrite !written_at_spec, addrs_pm, <-pm_addr_MkAddr. apply elem_of_list_fmap_inj, _.
  Qed.

  (** Stamps are kept exactly. *)
  Lemma Stamp_pm S a n : Stamp (pm_store pm S) (pm_addr pm a) n ↔ Stamp S a n.
  Proof.
    unfold Stamp. setoid_rewrite lookup_pm_store. split.
    - intros (K & HK). apply fmap_Some in HK as (ev & Hev & Heq).
      change (pm_addr pm a, K) with (pm_event pm (a, K)) in Heq.
      apply (inj (pm_event pm)) in Heq. subst. by exists K.
    - intros (K & HK). exists K. by rewrite HK.
  Qed.

  Lemma max_idx_pm S ρ : max_idx (pm_store pm S) (pm_pos pm ρ) = max_idx S ρ.
  Proof.
    induction S as [|[a K] S IH]; [done|]. unfold pm_store in *. rewrite fmap_cons, !max_idx_cons, IH. simpl.
    change (addr_pos (pm_addr pm a)) with (pm_pos pm (addr_pos a)).
    destruct (decide (pm_pos pm (addr_pos a) = pm_pos pm ρ)) as [E|E], (decide (addr_pos a = ρ)) as [E'|E'];
      try done; [by apply (inj (pm_pos pm)) in E|by subst].
  Qed.

  Lemma cells_pm S : cells (pm_store pm S) = cells S.
  Proof. apply length_pm_store. Qed.

  (** The write log, at any set of permitted positions carried along. *)
  Lemma WLog_pm (W W' : Pos → Prop) S :
    (∀ ρ, W' (pm_pos pm ρ) ↔ W ρ) → WLog W' (pm_store pm S) ↔ WLog W S.
  Proof.
    intros HW. unfold WLog. rewrite WriteOnce_pm. split; intros [H Hwo]; split; try done; intros ev Hev.
    - rewrite <-HW. apply (H (pm_event pm ev)). unfold pm_store. by apply elem_of_list_fmap_1.
    - unfold pm_store in Hev. apply elem_of_list_fmap in Hev as (ev0 & -> & Hev0). simpl. rewrite HW. by apply H.
  Qed.
End store.

Section store_ext.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  Lemma Extends_pm S S' : Extends (pm_store pm S) (pm_store pm S') ↔ Extends S S'.
  Proof.
    unfold Extends. split.
    - intros (T & HT & Hn). exists (pm_store pm' T). split.
      + apply (inj (pm_store pm)). rewrite HT. pose proof (pm_store_inv pm' T) as E. rewrite perm_inv_inv in E.
        unfold pm_store in *. by rewrite fmap_app, E.
      + intros [b K'] Hb Ha. apply (Hn (pm_event pm (b, K'))).
        * unfold pm_store in Hb. apply elem_of_list_fmap in Hb as (y & Hy & Hy'). rewrite Hy.
          destruct y as [c K0]. unfold pm_event. cbn [fst snd]. by rewrite pm_addr_inv_r.
        * cbn [fst pm_event]. apply elem_of_addrs_pm. rewrite pm_addr_inv. by cbn [fst] in Ha.
    - intros (T & -> & Hn). exists (pm_store pm T). split; [unfold pm_store; by rewrite fmap_app|].
      intros [a K] Hin. unfold pm_store in Hin. apply elem_of_list_fmap in Hin as ([b K'] & [= -> ->] & Hb).
      simpl. rewrite elem_of_addrs_pm, pm_addr_inv. apply (Hn (b, K') Hb).
  Qed.
End store_ext.

#[global] Instance pm_store_inj pm : Inj (=) (=) (pm_store pm).
Proof. intros S1 S2 H. by rewrite <-(pm_store_inv pm S1), H, pm_store_inv. Qed.

(** ** Traversal derivations *)

Section vtree.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  Lemma vconcl_pm t : vconcl (pm_vtree pm t) = pm_vj pm (vconcl t).
  Proof. by destruct t. Qed.
  Lemma vt_inst_pm t : vt_inst (pm_vtree pm t) = pm_vinst pm (vt_inst t).
  Proof. by destruct t. Qed.

  Lemma fac_premise_pm r j : fac_premise (pm_vinst pm r) j = pm_vj pm <$> fac_premise r j.
  Proof.
    unfold fac_premise. simpl. destruct (vi_d r !! j) as [dj|]; simpl; [|done].
    destruct (vi_g r !! j); simpl; [|done]. destruct (vi_fields r !! j); simpl; [|done].
    by destruct (cur_sub dj !! _).
  Qed.

  Lemma self_premise_pm r k : self_premise (pm_vinst pm r) k = pm_vj pm <$> self_premise r k.
  Proof.
    unfold self_premise. simpl. destruct (vi_f r !! k); simpl; [|done]. by destruct (vi_f r !! S k).
  Qed.

  Lemma premises_pm r : premises (pm_vinst pm r) = (λ o : option vjudg, pm_vj pm <$> o) <$> premises r.
  Proof.
    unfold premises. simpl. rewrite fmap_app, <-!list_fmap_compose. f_equal; apply list_fmap_ext; intros k x _; simpl.
    - apply fac_premise_pm.
    - apply self_premise_pm.
  Qed.

  Lemma InstOK_pm DD St r : InstOK DD (pm_store pm St) (pm_vinst pm r) ↔ InstOK DD St r.
  Proof.
    split; intros []; split; simpl; try done.
    - match goal with H : TagAt _ _ _ _ |- _ => by apply TagAt_pm in H end.
    - by apply TagAt_pm.
  Qed.

  Local Lemma concl_kids_pm kids :
    (λ t, Some (vconcl t)) <$> List.map (pm_vtree pm) kids = (λ o : option vjudg, pm_vj pm <$> o) <$> ((λ t, Some (vconcl t)) <$> kids).
  Proof. induction kids as [|t kids IH]; [done|]. cbn [List.map]. rewrite !fmap_cons, IH, vconcl_pm. done. Qed.

  Lemma elem_of_map_pm_vtree (kids : list vtree) t' :
    t' ∈ List.map (pm_vtree pm) kids ↔ ∃ k, k ∈ kids ∧ t' = pm_vtree pm k.
  Proof.
    rewrite elem_of_list_In, in_map_iff. split.
    - intros (k & <- & Hk). exists k. split; [by apply elem_of_list_In|done].
    - intros (k & Hk & ->). exists k. split; [done|by apply elem_of_list_In].
  Qed.

  Lemma Valid_pm_fwd DD St t : Valid DD St t → Valid DD (pm_store pm St) (pm_vtree pm t).
  Proof.
    induction 1 as [r kids Hok Hprem _ IH]. simpl. constructor.
    - by apply InstOK_pm.
    - by rewrite concl_kids_pm, Hprem, premises_pm.
    - intros t' (k & Hk & ->)%elem_of_map_pm_vtree. by apply IH.
  Qed.

  Lemma pm_vinst_inv r : pm_vinst pm' (pm_vinst pm r) = r.
  Proof. destruct r. unfold pm_vinst. simpl. by rewrite pm_pos_inv. Qed.

  Lemma pm_vtree_inv t : pm_vtree pm' (pm_vtree pm t) = t.
  Proof.
    induction t as [r kids IH] using vtree_ind'. simpl. rewrite pm_vinst_inv. f_equal.
    induction IH as [|k kids Hk _ IHk]; [done|]. cbn [List.map]. by rewrite Hk, IHk.
  Qed.

  Lemma elem_of_subtrees_pm t : ∀ t', t' ∈ subtrees (pm_vtree pm t) ↔ ∃ s, s ∈ subtrees t ∧ t' = pm_vtree pm s.
  Proof.
    induction t as [r kids IH] using vtree_ind'. intros t'. simpl. rewrite elem_of_cons. rewrite Forall_forall in IH.
    split.
    - intros [->|(l & Hin & Hl)%elem_of_list_join]; [exists (VNode r kids); split; [left|done]|].
      apply elem_of_list_In, in_map_iff in Hl as (k' & <- & Hk'%elem_of_list_In).
      apply elem_of_map_pm_vtree in Hk' as (k & Hk & ->).
      destruct (proj1 (IH k Hk t') Hin) as (s & Hs & ->).
      exists s. split; [|done]. right. apply elem_of_list_join. exists (subtrees k). split; [done|].
      apply elem_of_list_In, in_map_iff. exists k. split; [done|by apply elem_of_list_In].
    - intros (s & [->|(l & Hin & Hl)%elem_of_list_join]%elem_of_cons & ->); [by left|right].
      apply elem_of_list_In, in_map_iff in Hl as (k & <- & Hk%elem_of_list_In).
      apply elem_of_list_join. exists (subtrees (pm_vtree pm k)). split.
      + apply (IH k Hk). eauto.
      + apply elem_of_list_In, in_map_iff. exists (pm_vtree pm k). split; [done|].
        apply elem_of_list_In, elem_of_map_pm_vtree. eauto.
  Qed.

  Lemma elem_of_pm_addrset X a : a ∈ pm_addrset pm X ↔ pm_addr pm' a ∈ X.
  Proof.
    unfold pm_addrset. rewrite elem_of_map. split.
    - intros (b & -> & Hb). by rewrite pm_addr_inv.
    - intros H. exists (pm_addr pm' a). by rewrite pm_addr_inv_r.
  Qed.

  Lemma pm_addr_elem_of_pm_addrset X a : pm_addr pm a ∈ pm_addrset pm X ↔ a ∈ X.
  Proof. by rewrite elem_of_pm_addrset, pm_addr_inv. Qed.

  (** Read sets: the image of the original's, address by address. *)
  Lemma elem_of_reads_pm t a : a ∈ reads (pm_vtree pm t) ↔ pm_addr pm' a ∈ reads t.
  Proof.
    rewrite !elem_of_reads. split.
    - intros (t' & (s & Hs & ->)%elem_of_subtrees_pm & ->). exists s. split; [done|].
      rewrite vt_inst_pm. change (vi_pos (pm_vinst pm (vt_inst s))) with (pm_pos pm (vi_pos (vt_inst s))).
      change (vi_i (pm_vinst pm (vt_inst s))) with (vi_i (vt_inst s)). by rewrite pm_addr_MkAddr, pm_pos_inv.
    - intros (s & Hs & Ha). exists (pm_vtree pm s). split; [apply elem_of_subtrees_pm; eauto|].
      rewrite vt_inst_pm, <-(pm_addr_inv_r pm a), Ha. done.
  Qed.

  Lemma reads_pm t : reads (pm_vtree pm t) = pm_addrset pm (reads t).
  Proof. apply set_eq. intros a. by rewrite elem_of_reads_pm, elem_of_pm_addrset. Qed.

  (** Disjointness of address sets, both ways. *)
  Lemma pm_addrset_disjoint X Y : pm_addrset pm X ∩ pm_addrset pm Y = ∅ ↔ X ∩ Y = ∅.
  Proof.
    split; intros H; apply set_eq; intros a; split; try (by rewrite elem_of_empty); rewrite elem_of_intersection.
    - intros [Ha Hb]. assert (Hin : pm_addr pm a ∈ pm_addrset pm X ∩ pm_addrset pm Y).
      { rewrite elem_of_intersection, !pm_addr_elem_of_pm_addrset. done. }
      rewrite H in Hin. by apply elem_of_empty in Hin.
    - rewrite !elem_of_pm_addrset. intros [Ha Hb]. assert (Hin : pm_addr pm' a ∈ X ∩ Y) by set_solver.
      rewrite H in Hin. by apply elem_of_empty in Hin.
  Qed.

  Lemma VWF_pm_fwd DD St ρ c τ c' : VWF DD St ρ c τ c' → VWF DD (pm_store pm St) (pm_pos pm ρ) c τ c'.
  Proof.
    rewrite !VWF_iff_tree. intros (t & Hv & Hc). exists (pm_vtree pm t). split; [by apply Valid_pm_fwd|].
    by rewrite vconcl_pm, Hc.
  Qed.
End vtree.

(** Two-way laws, through the inverse. *)
Section vtree_iff.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  Lemma pm_vtree_inv_r t : pm_vtree pm (pm_vtree pm' t) = t.
  Proof. pose proof (pm_vtree_inv pm' t) as E. by rewrite perm_inv_inv in E. Qed.

  Lemma forall_pm_vtree (P : vtree → Prop) : (∀ t, P (pm_vtree pm t)) → ∀ t, P t.
  Proof. intros H t. rewrite <-(pm_vtree_inv_r t). apply H. Qed.

  Lemma pm_addrset_inv X : pm_addrset pm' (pm_addrset pm X) = X.
  Proof. apply set_eq. intros a. by rewrite elem_of_pm_addrset, perm_inv_inv, pm_addr_elem_of_pm_addrset. Qed.

  Lemma pm_addrset_inv_r X : pm_addrset pm (pm_addrset pm' X) = X.
  Proof.
    apply set_eq. intros a. rewrite elem_of_pm_addrset, elem_of_pm_addrset, perm_inv_inv. by rewrite pm_addr_inv_r.
  Qed.

  Lemma forall_pm_addrset (P : gset Addr → Prop) : (∀ X, P (pm_addrset pm X)) → ∀ X, P X.
  Proof. intros H X. rewrite <-(pm_addrset_inv_r X). apply H. Qed.

  Lemma Valid_pm DD St t : Valid DD (pm_store pm St) (pm_vtree pm t) ↔ Valid DD St t.
  Proof.
    split; [|apply Valid_pm_fwd]. intros H. apply (Valid_pm_fwd pm') in H. by rewrite pm_store_inv, pm_vtree_inv in H.
  Qed.

  Lemma VWF_pm DD St ρ c τ c' : VWF DD (pm_store pm St) (pm_pos pm ρ) c τ c' ↔ VWF DD St ρ c τ c'.
  Proof.
    split; [|apply VWF_pm_fwd]. intros H. apply (VWF_pm_fwd pm') in H. by rewrite pm_store_inv, pm_pos_inv in H.
  Qed.
End vtree_iff.

(** ** Resolution, allocated positions, formation of the location map *)

Section resolve_fwd.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation Θ' := (pm_theta pm Θ).

  Lemma MRes_pm_fwd M l c : MRes DD Θ M l c → MRes DD Θ' (pm_menv pm M) (pm_loc pm l) c.
  Proof.
    destruct l as [a [R π]]. unfold MRes. intros (π0 & π1 & τR & τ0 & c0 & HM & Hp & HR & HT & HP & Hc).
    exists π0, π1, τR, τ0, c0. split_and!; try done.
    - rewrite <-HM. apply (lookup_pm_menv pm M (MkLoc a (MkPos R π0))).
    - rewrite <-HR. apply (lookup_pm_theta pm Θ R).
  Qed.

  Lemma AllocPos_pm_fwd M ρ : AllocPos DD Θ M ρ → AllocPos DD Θ' (pm_menv pm M) (pm_pos pm ρ).
  Proof. intros (Lx & c & H). exists (pa pm Lx), c. apply (MRes_pm_fwd M (MkLoc Lx ρ) c H). Qed.

  Lemma MDef_pm_fwd M l : MDef DD Θ M l → MDef DD Θ' (pm_menv pm M) (pm_loc pm l).
  Proof. intros (c & H). exists c. by apply MRes_pm_fwd. Qed.

  Lemma MKeysTyped_pm_fwd M : MKeysTyped DD Θ M → MKeysTyped DD Θ' (pm_menv pm M).
  Proof.
    intros HT l c H. rewrite lookup_pm_menv' in H. destruct (HT _ _ H) as (τR & τ & HR & HTA & HC).
    exists τR, τ. split_and!; [|done|done]. rewrite lookup_pm_theta'. exact HR.
  Qed.

  Lemma MAtomsUnique_pm_fwd M : MAtomsUnique M → MAtomsUnique (pm_menv pm M).
  Proof.
    intros HU l1 l2 c1 c2 H1 H2 Ha. rewrite lookup_pm_menv' in H1, H2.
    assert (pm_loc (perm_inv pm) l1 = pm_loc (perm_inv pm) l2) as E.
    { apply (HU _ _ _ _ H1 H2). simpl. by rewrite Ha. }
    by apply (inj (pm_loc (perm_inv pm))) in E.
  Qed.

  Lemma AOfSort_pm_fwd A : AOfSort DD Θ A → AOfSort DD Θ' (pm_aenv pm A).
  Proof.
    intros HA R f H. rewrite lookup_pm_aenv' in H.
    destruct (A !! pr_inv pm R) as [[|f0]|] eqn:E; simpl in H; try discriminate. injection H as <-.
    destruct (HA _ _ E) as (τR & HR & Hp). exists τR. rewrite lookup_pm_theta'. split; [done|].
    intros π. unfold pm_fam. rewrite fmap_is_Some. apply Hp.
  Qed.

  Lemma AShape_pm_fwd A : AShape DD Θ A → AShape DD Θ' (pm_aenv pm A).
  Proof.
    intros HA R f H. rewrite lookup_pm_aenv' in H.
    destruct (A !! pr_inv pm R) as [[|f0]|] eqn:E; simpl in H; try discriminate. injection H as <-.
    destruct (HA _ _ E) as (τR & HR & Hp). exists τR. rewrite lookup_pm_theta'. split; [done|].
    intros π L. unfold pm_fam. destruct (f0 π) as [L0|] eqn:Hf; simpl; [|done]. intros _. by apply (Hp π L0).
  Qed.
End resolve_fwd.

Section resolve.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).
  Local Notation Θ' := (pm_theta pm Θ).

  Lemma MRes_pm M l c : MRes DD Θ' (pm_menv pm M) (pm_loc pm l) c ↔ MRes DD Θ M l c.
  Proof.
    split; [|apply MRes_pm_fwd]. intros H. apply (MRes_pm_fwd pm') in H.
    by rewrite pm_theta_inv, pm_menv_inv, pm_loc_inv in H.
  Qed.

  Lemma MRes_pm' M l c : MRes DD Θ' (pm_menv pm M) l c ↔ MRes DD Θ M (pm_loc pm' l) c.
  Proof. rewrite <-(pm_loc_inv_r pm l) at 1. apply MRes_pm. Qed.

  Lemma AllocPos_pm M ρ : AllocPos DD Θ' (pm_menv pm M) (pm_pos pm ρ) ↔ AllocPos DD Θ M ρ.
  Proof.
    split; [|apply AllocPos_pm_fwd]. intros H. apply (AllocPos_pm_fwd pm') in H.
    by rewrite pm_theta_inv, pm_menv_inv, pm_pos_inv in H.
  Qed.

  Lemma MDef_pm M l : MDef DD Θ' (pm_menv pm M) (pm_loc pm l) ↔ MDef DD Θ M l.
  Proof. unfold MDef. by setoid_rewrite MRes_pm. Qed.

  Lemma MDef_pm' M l : MDef DD Θ' (pm_menv pm M) l ↔ MDef DD Θ M (pm_loc pm' l).
  Proof. unfold MDef. by setoid_rewrite MRes_pm'. Qed.

  (** The runtime store formation [S : WLog(AllocatedPositions M)]. *)
  Lemma WLog_AllocPos_pm M S :
    WLog (AllocPos DD Θ' (pm_menv pm M)) (pm_store pm S) ↔ WLog (AllocPos DD Θ M) S.
  Proof. apply WLog_pm. intros ρ. apply AllocPos_pm. Qed.

  Lemma Observe_loc_pm A R π E :
    Observe DD Θ' (pm_aenv pm A) (pr pm R) π (OLoc (pm_loc pm E)) ↔ Observe DD Θ A R π (OLoc E).
  Proof. apply (Observe_pm pm DD Θ A R π (OLoc E)). Qed.

  Lemma Observe_phi_pm A R π : Observe DD Θ' (pm_aenv pm A) (pr pm R) π OPhi ↔ Observe DD Θ A R π OPhi.
  Proof. apply (Observe_pm pm DD Θ A R π OPhi). Qed.
End resolve.

(** ** Allocation well-formedness, realization, members and frontiers *)

Section alloc_fwd.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).
  Local Notation Θ' := (pm_theta pm Θ).

  Lemma Realizes_pm_fwd S M l le :
    Realizes DD Θ S M l le → Realizes DD Θ' (pm_store pm S) (pm_menv pm M) (pm_loc pm l) (pm_le pm le).
  Proof.
    destruct 1 as [R τ c Hc Hz Hr|l' K c c' Hp Hc Hc' Heq|τ' l' c c' Hp Hc Hc' Hv|l' K j t0 c c' cj g Hp Hc Hc' Hpj Hv Heq];
      simpl.
    - subst R. eapply Real_Start; [by apply MRes_pm_fwd|done|done].
    - eapply Real_Tags; [|by apply MRes_pm_fwd|by apply MRes_pm_fwd|done]. rewrite !loc_pos_pm. by rewrite Hp.
    - eapply (Real_After _ _ _ _ _ τ' (pm_loc pm l')); [|by apply MRes_pm_fwd|by apply MRes_pm_fwd|].
      + rewrite !loc_pos_pm. by rewrite Hp.
      + rewrite loc_pos_pm. by apply VWF_pm_fwd.
    - eapply (Real_Field _ _ _ _ _ (pm_loc pm l') K j (pm_lty pm t0) c c' cj g);
        [|by apply MRes_pm_fwd|by apply MRes_pm_fwd|done| |done].
      + rewrite !loc_pos_pm. by rewrite Hp.
      + rewrite loc_pos_pm, <-pm_pos_extend. simpl. by apply VWF_pm_fwd.
  Qed.

  Lemma CReal_pm_fwd S C M : CReal DD Θ S C M → CReal DD Θ' (pm_store pm S) (pm_cenv pm C) (pm_menv pm M).
  Proof.
    intros H. unfold CReal. pull_loc pm. intros l le' Hl. rewrite lookup_pm_cenv in Hl.
    destruct (C !! l) as [le|] eqn:E; simpl in Hl; [|done]. injection Hl as <-. by apply Realizes_pm_fwd, H.
  Qed.

  Lemma EntryWritten_pm S ρ c τ : EntryWritten DD (pm_store pm S) (pm_pos pm ρ) c τ ↔ EntryWritten DD S ρ c τ.
  Proof. unfold EntryWritten. setoid_rewrite VWF_pm. by rewrite written_at_pm. Qed.

  Lemma EntryPending_pm S ρ c : EntryPending (pm_store pm S) (pm_pos pm ρ) c ↔ EntryPending S ρ c.
  Proof. unfold EntryPending. by rewrite max_idx_pm. Qed.

  Lemma AllocWF_pm_fwd S M A N :
    AllocWF DD Θ S M A N → AllocWF DD Θ' (pm_store pm S) (pm_menv pm M) (pm_aenv pm A) (pm_locset pm N).
  Proof.
    intros [Hun Hent]. split.
    - pull_reg pm. intros R HR (Lx & π & c & Hp & Hr). rewrite lookup_pm_aenv in HR.
      destruct (A !! R) as [[|F]|] eqn:E; simpl in HR; try discriminate.
      apply (Hun _ E). exists (pa_inv pm Lx), π, c. split; [by apply PathsReg_pm in Hp|].
      rewrite <-(pa_inv_r pm Lx) in Hr. exact (proj1 (MRes_pm pm DD Θ M (MkLoc (pa_inv pm Lx) (MkPos R π)) c) Hr).
    - pull_reg pm. intros R π. pull_loc pm. intros E HO%Observe_loc_pm.
      destruct (Hent _ _ _ HO) as (c & τ & Hc & Ht & Hw & Hpend). exists c, τ. split_and!.
      + by apply MRes_pm.
      + by apply (TyAt_pm pm DD Θ (MkPos R π)).
      + rewrite pm_locset_bij. intros Hn. apply (EntryWritten_pm S (MkPos R π)). by apply Hw.
      + rewrite pm_locset_bij. intros Hn. apply (EntryPending_pm S (MkPos R π)). by apply Hpend.
  Qed.

  Lemma Nursery_pm_fwd S M N : Nursery DD Θ S M N → Nursery DD Θ' (pm_store pm S) (pm_menv pm M) (pm_locset pm N).
  Proof.
    intros H. unfold Nursery. pull_loc pm. intros l Hl. rewrite pm_locset_bij in Hl.
    destruct (H l Hl) as (c & Hc & Hw). exists c. rewrite MRes_pm, loc_pos_pm, written_at_pm. done.
  Qed.

  Lemma ClaimsWalk_pm_fwd S M U :
    ClaimsWalk DD Θ S M U → ClaimsWalk DD Θ' (pm_store pm S) (pm_menv pm M) (pm_locset pm U).
  Proof.
    intros H. unfold ClaimsWalk. pull_loc pm. intros l Hl. rewrite pm_locset_bij in Hl.
    destruct (H l Hl) as (c & Hc & Hw & τ & c' & Ht & Hv). exists c. rewrite MRes_pm, loc_pos_pm, written_at_pm.
    split_and!; [done|done|]. exists τ, c'. rewrite TyAt_pm, VWF_pm. done.
  Qed.

  Lemma EndOf_pm_fwd S M l c' : EndOf DD Θ S M l c' → EndOf DD Θ' (pm_store pm S) (pm_menv pm M) (pm_loc pm l) c'.
  Proof.
    intros (c & τ & Hc & Ht & Hv). exists c, τ. rewrite MRes_pm, loc_pos_pm, TyAt_pm, VWF_pm. done.
  Qed.

  Lemma MemberReads_pm_fwd S M l X :
    MemberReads DD Θ S M l X → MemberReads DD Θ' (pm_store pm S) (pm_menv pm M) (pm_loc pm l) (pm_addrset pm X).
  Proof.
    intros (c & τ & c' & t & Hc & Ht & Hv & Hcl & ->). exists c, τ, c', (pm_vtree pm t).
    rewrite MRes_pm, loc_pos_pm, TyAt_pm, Valid_pm, vconcl_pm, Hcl, reads_pm. done.
  Qed.

  Lemma MemBoundary_pm_fwd S M N U l c :
    MemBoundary DD Θ S M N U l c →
    MemBoundary DD Θ' (pm_store pm S) (pm_menv pm M) (pm_locset pm N) (pm_locset pm U) (pm_loc pm l) c.
  Proof.
    intros [[Hn Hc]|[Hu He]]; [left|right]; rewrite pm_locset_bij; split; try done.
    - by apply MRes_pm.
    - by apply EndOf_pm_fwd.
  Qed.

  Lemma Front_pm_fwd S M N l c :
    Front DD Θ S M N l c → Front DD Θ' (pm_store pm S) (pm_menv pm M) (pm_locset pm N) (pm_loc pm l) c.
  Proof.
    intros (c0 & Hc0 & [[Hn (τ & Ht & Hv)]|[Hor ->]]); exists c0; rewrite MRes_pm; (split; [done|]).
    - left. rewrite pm_locset_bij. split; [done|]. exists τ. rewrite loc_pos_pm, TyAt_pm, VWF_pm. done.
    - right. split; [|done]. rewrite pm_locset_bij, WriteOnce_pm, loc_pos_pm.
      destruct Hor as [Hn|[Hwo Hno]]; [by left|right]. split; [done|].
      intros (τ & c1 & Ht & Hv). apply Hno. exists τ, c1. rewrite TyAt_pm in Ht. rewrite VWF_pm in Hv. done.
  Qed.
End alloc_fwd.

Section alloc.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).
  Local Notation Θ' := (pm_theta pm Θ).

  Lemma EndOf_pm S M l c' : EndOf DD Θ' (pm_store pm S) (pm_menv pm M) (pm_loc pm l) c' ↔ EndOf DD Θ S M l c'.
  Proof.
    split; [|apply EndOf_pm_fwd]. intros H. apply (EndOf_pm_fwd pm') in H.
    by rewrite pm_theta_inv, pm_store_inv, pm_menv_inv, pm_loc_inv in H.
  Qed.

  Lemma MemberReads_pm S M l X :
    MemberReads DD Θ' (pm_store pm S) (pm_menv pm M) (pm_loc pm l) (pm_addrset pm X) ↔ MemberReads DD Θ S M l X.
  Proof.
    split; [|apply MemberReads_pm_fwd]. intros H. apply (MemberReads_pm_fwd pm') in H.
    by rewrite pm_theta_inv, pm_store_inv, pm_menv_inv, pm_loc_inv, pm_addrset_inv in H.
  Qed.

  Lemma MemBoundary_pm S M N U l c :
    MemBoundary DD Θ' (pm_store pm S) (pm_menv pm M) (pm_locset pm N) (pm_locset pm U) (pm_loc pm l) c ↔
    MemBoundary DD Θ S M N U l c.
  Proof.
    split; [|apply MemBoundary_pm_fwd]. intros H. apply (MemBoundary_pm_fwd pm') in H.
    by rewrite pm_theta_inv, pm_store_inv, pm_menv_inv, !pm_locset_inv, pm_loc_inv in H.
  Qed.

  Lemma Front_pm S M N l c :
    Front DD Θ' (pm_store pm S) (pm_menv pm M) (pm_locset pm N) (pm_loc pm l) c ↔ Front DD Θ S M N l c.
  Proof.
    split; [|apply Front_pm_fwd]. intros H. apply (Front_pm_fwd pm') in H.
    by rewrite pm_theta_inv, pm_store_inv, pm_menv_inv, pm_locset_inv, pm_loc_inv in H.
  Qed.
End alloc.

(** ** Predecessors, position chains, the joining relation *)

Section chains_fwd.
  Context (pm : NamePerm).

  Lemma Pred_pm_fwd C l l' : Pred C l l' → Pred (pm_cenv pm C) (pm_loc pm l) (pm_loc pm l').
  Proof.
    intros [Hp Hor]. split; [rewrite !loc_pos_pm; by rewrite Hp|]. rewrite lookup_pm_cenv.
    destruct Hor as [(K & HK)|[(τ & HK)|(K & k & t & HK)]]; rewrite HK; simpl.
    - left. by exists K.
    - right; left. by exists τ.
    - right; right. by exists K, k, (pm_lty pm t).
  Qed.

  Lemma FieldPred_pm_fwd C l l' : FieldPred C l l' → FieldPred (pm_cenv pm C) (pm_loc pm l) (pm_loc pm l').
  Proof.
    intros [Hp (K & k & t & HK)]. split; [rewrite !loc_pos_pm; by rewrite Hp|].
    exists K, k, (pm_lty pm t). by rewrite lookup_pm_cenv, HK.
  Qed.

  Local Lemma adjacent_fmap (ls : list Loc) i a b :
    (pm_loc pm <$> ls) !! i = Some a → (pm_loc pm <$> ls) !! S i = Some b →
    ∃ a0 b0, ls !! i = Some a0 ∧ ls !! S i = Some b0 ∧ a = pm_loc pm a0 ∧ b = pm_loc pm b0.
  Proof.
    rewrite !list_lookup_fmap. destruct (ls !! i) as [a0|], (ls !! S i) as [b0|]; simpl; try discriminate.
    intros [= <-] [= <-]. by exists a0, b0.
  Qed.

  Lemma PosChain_pm_fwd C ρ ls : PosChain C ρ ls → PosChain (pm_cenv pm C) (pm_pos pm ρ) (pm_loc pm <$> ls).
  Proof.
    intros (Hne & Hall & Hp). split_and!.
    - destruct ls; [done|]. discriminate.
    - rewrite Forall_fmap. eapply Forall_impl; [exact Hall|]. intros l Hl. unfold compose. by rewrite loc_pos_pm, Hl.
    - intros i a b Ha Hb. destruct (adjacent_fmap ls i a b Ha Hb) as (a0 & b0 & Ha0 & Hb0 & -> & ->).
      apply Pred_pm_fwd. by apply (Hp i).
  Qed.

  Lemma FieldPosChain_pm_fwd C ρ ls :
    FieldPosChain C ρ ls → FieldPosChain (pm_cenv pm C) (pm_pos pm ρ) (pm_loc pm <$> ls).
  Proof.
    intros [Hc Hf]. split; [by apply PosChain_pm_fwd|]. intros i a b Ha Hb.
    destruct (adjacent_fmap ls i a b Ha Hb) as (a0 & b0 & Ha0 & Hb0 & -> & ->). apply FieldPred_pm_fwd. by apply (Hf i).
  Qed.

  Local Lemma last_fmap_loc (ls : list Loc) : last (pm_loc pm <$> ls) = pm_loc pm <$> last ls.
  Proof.
    induction ls as [|a ls IH]; [done|]. destruct ls as [|b ls]; [done|].
    rewrite !fmap_cons, !last_cons_cons. rewrite fmap_cons in IH. done.
  Qed.

  Lemma FieldJoined_pm_fwd C ρ x y :
    FieldJoined C ρ x y → FieldJoined (pm_cenv pm C) (pm_pos pm ρ) (pm_loc pm x) (pm_loc pm y).
  Proof.
    intros (ls & l0 & lk & Hc & Hh & Hl & Hor). exists (pm_loc pm <$> ls), (pm_loc pm l0), (pm_loc pm lk). split_and!.
    - by apply FieldPosChain_pm_fwd.
    - destruct ls as [|a ls]; simpl in *; [done|]. by injection Hh as ->.
    - by rewrite last_fmap_loc, Hl.
    - destruct Hor as [[-> ->]|[-> ->]]; [by left|by right].
  Qed.
End chains_fwd.

Section chains.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  Lemma FieldJoined_pm C ρ x y :
    FieldJoined (pm_cenv pm C) (pm_pos pm ρ) (pm_loc pm x) (pm_loc pm y) ↔ FieldJoined C ρ x y.
  Proof.
    split; [|apply FieldJoined_pm_fwd]. intros H. apply (FieldJoined_pm_fwd pm') in H.
    by rewrite pm_cenv_inv, pm_pos_inv, !pm_loc_inv in H.
  Qed.

  Lemma ChainRoot_pm_iff C l r : ChainRoot (pm_cenv pm C) (pm_loc pm l) (pm_loc pm r) ↔ ChainRoot C l r.
  Proof.
    split; [|apply ChainRoot_pm]. intros H. apply (ChainRoot_pm pm') in H. by rewrite pm_cenv_inv, !pm_loc_inv in H.
  Qed.
End chains.
