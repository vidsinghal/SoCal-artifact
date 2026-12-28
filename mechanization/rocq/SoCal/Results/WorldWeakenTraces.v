(** * lem:world-weaken keeps the trace skeleton

    lem:world-weaken's derivation [ww_tree Θ' t] (SoCal.Results.WorldWeaken)
    reads every node at [Θ'] followed by its enclosing extensions. Traces
    read [Θ] only inside write blocks ([desc_set], [region_set] of
    [own_block]), always at a region the node's own rule types (a
    T-DataConstructor destination, a [start]'s region, the bound location
    of T-LetLoc-Advance-Tags and T-LetLoc-After), so at an extension the
    block is the same set of keys ([own_block_ww]). The two trees then
    correspond under the identity position map ([ww_kcorr], [KCorr] of
    SoCal.Results.TraceMap), and [W], [W_all], [FirstRead] and [MustAgree]
    are unchanged ([lem_world_weaken_traces]); the identity is injective,
    so the injectivity hypotheses of [FirstRead_kc] and [MustAgree_kc] hold
    trivially. Traces stay symbolic; no write block is flattened. Lean:
    [HasType.worldWeaken_facts] ([Results/WorldWeakenTraces.lean]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Deriv Results.Deriv Typing Results.Typing Traces
  Results.Traces Results.TraceMap Results.WorldWeaken Results.RegionSupport Results.Coherent Results.AllocDomain.

Lemma ThetaExt_ins_all bs Θ Θ' : ThetaExt Θ Θ' → ThetaExt (ins_all bs Θ) (ins_all bs Θ').
Proof. revert Θ Θ'. induction bs as [|b bs IH]; intros Θ Θ' H; simpl; [done|]. apply IH. by apply ThetaExt_insert. Qed.

Section ww_traces.
  Context (DD : Decls) (FD : list FunDecl).

  Lemma desc_set_cov Θ Θ' ρ q :
    ThetaExt Θ Θ' → is_Some (Θ !! pos_region ρ) → desc_set DD Θ ρ q = desc_set DD Θ' ρ q.
  Proof.
    intros Hext [τ Hτ]. assert (Hτ' : Θ' !! pos_region ρ = Some τ) by (by apply Hext).
    unfold desc_set. apply bool_decide_ext. unfold DescAt.
    split; intros [Hr (τR & HR & Hd)]; (split; [done|]); exists τR; split; [by apply Hext| |congruence|]; done.
  Qed.

  Lemma region_set_cov Θ Θ' R q : ThetaExt Θ Θ' → is_Some (Θ !! R) → region_set DD Θ R q = region_set DD Θ' R q.
  Proof.
    intros Hext [τ Hτ]. assert (Hτ' : Θ' !! R = Some τ) by (by apply Hext).
    unfold region_set. apply bool_decide_ext. unfold PathsReg.
    split; intros [Hr (τR & HR & Hd)]; (split; [done|]); exists τR; split; [by apply Hext| |congruence|]; done.
  Qed.

  Local Ltac te_rw H := repeat constructor; simpl; try done; intros ?; apply H.

  (** A node's own block, read at an extension of its [Θ]: the same keys. *)
  Lemma own_block_ww Θ' lab :
    RuleConcl DD FD lab → ThetaExt (judg_theta (lconcl lab)) Θ' → TraceEq (own_block DD lab) (own_block DD (ww_lab Θ' lab)).
  Proof.
    intros Hr Hext. destruct lab as [r J]. unfold RuleConcl in Hr. unfold ww_lab. simpl in *.
    destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]|[]|[]|[]]; simpl in *;
      [|destruct r; unfold own_block; simpl; apply TE_refl..].
    destruct r; unfold own_block; simpl; try apply TE_refl.
    all: destruct e as [|fn locs args|K l args|x t1 e1 e2|l le e0|R0 τ0 e0|v pats]; simpl in *;
      try apply TE_refl; try contradiction.
    all: try (destruct le as [R τ|l' K|t'|l' K j t'']; simpl in *; try apply TE_refl; try contradiction).
    (* the four writing rules: T-DataConstructor, T-LetLoc-Start, -Advance-Tags, -After; each types the
       written region at its own [Θ] *)
    all: repeat constructor; simpl; try done; intros q.
    all: first [ apply region_set_cov; [done|]; destruct Hr as (_ & _ & HR & _); by eexists
               | apply desc_set_cov; [done|];
                 first [ destruct Hr as (_ & _ & Ht & _); by eapply TyAt_dom
                       | destruct Hr as (_ & _ & _ & (τρ & Ht & _) & _); by eapply TyAt_dom
                       | destruct Hr as (_ & _ & _ & Ht & _); by eapply TyAt_dom ] ].
  Qed.

  Lemma letregion_of_ww Θ' lab : letregion_of (ww_lab Θ' lab) = letregion_of lab.
  Proof. destruct lab as [r [[]|[]|[]|[]]]; done. Qed.

  (** The world-weakened tree corresponds to the original under the
      identity position map. *)
  Theorem ww_kcorr t : ∀ Θ', TValid DD FD t → ThetaExt (judg_theta (tconcl t)) Θ' → KCorr DD id t (ww_tree Θ' t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Θ' Hv Hext. rewrite ww_tree_node. constructor.
    - split_and!.
      + done.
      + apply TraceMap_id_iff, own_block_ww; [by eapply TValid_RuleConcl|done].
      + by rewrite letregion_of_ww.
    - intros R R' H1 H2 q _. rewrite letregion_of_ww, H1 in H2. injection H2 as <-. done.
    - apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros k Hk.
      rewrite Forall_forall in IH. apply elem_of_list_lookup_1 in Hk as (i & Hi).
      apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|].
      rewrite (theta_at_valid (DD := DD) (FD := FD) (RNode lab ks) [i] k Hv); [|simpl; by rewrite Hi].
      simpl. rewrite Hi. simpl. rewrite app_nil_r. by apply ThetaExt_ins_all.
  Qed.

  (** lem:world-weaken's trace half: the write sets, [FirstRead] and
      [MustAgree] are the original's. *)
  Theorem lem_world_weaken_traces t Θ' :
    TValid DD FD t → ThetaExt (judg_theta (tconcl t)) Θ' →
    (∀ q, W DD (ww_tree Θ' t) q ↔ W DD t q) ∧ (∀ q, W_all DD (ww_tree Θ' t) q ↔ W_all DD t q) ∧
    (∀ q, FirstRead DD (ww_tree Θ' t) q ↔ FirstRead DD t q) ∧ (∀ q, MustAgree DD (ww_tree Θ' t) q ↔ MustAgree DD t q).
  Proof.
    intros Hv Hext. pose proof (ww_kcorr t Θ' Hv Hext) as Hc.
    assert (Hi : InjOn id (TKey DD t)) by (intros q1 q2 _ _; done).
    split_and!.
    - intros q. rewrite (W_kc DD id t _ q Hc). split; [by intros (? & <- & ?)|intros H; by exists q].
    - intros q. split; [|intros H; apply (W_all_kc_back DD id t _ q Hc H)].
      intros Hall tr Ht. destruct (IsTrace_kc_1 DD id t tr Ht _ Hc) as (tr' & Ht' & Hm).
      destruct (proj1 (writes_map id tr tr' q Hm) (Hall tr' Ht')) as (q0 & <- & Hw). done.
    - intros q. rewrite (FirstRead_kc DD id t _ q Hc Hi). split; [by intros (? & <- & ?)|intros H; by exists q].
    - intros q. rewrite (MustAgree_kc DD id t _ q Hc Hi). split; [by intros (? & <- & ?)|intros H; by exists q].
  Qed.
End ww_traces.
