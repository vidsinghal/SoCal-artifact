(** * Strengthening off a set of regions: existence of masks, executable restriction

    [Results.StrengthenRegion] transports a derivation along any masks
    ([SQ]). Here: when masks exist, and how to compute them.

    - The obstruction. An allocation environment is a finite map and a
      consumable set a finite set. [A ∖ Q] exists exactly when, at every key
      [R] of [A], [¬ Q R ∨ ¬¬ Q R] holds ([MaskA_exists_iff]); [U ∖ Q]
      exists exactly when that holds at every member's region
      ([MaskU_exists_iff]). For an arbitrary [Q : Region → Prop] this is
      weak excluded middle at those regions, which the representation
      cannot supply. So for arbitrary [Q] the source's statement, which
      presupposes [A ∖ Q] and [U ∖ Q], has its masks only under that
      principle ([mask_needs_wlem]). The transport itself needs none.
    - Existence under it: if [¬ Q R ∨ ¬¬ Q R] holds at every region, every
      derivation has a masked counterpart ([SQ_exists]), every
      intermediate state included, and lem:strengthen-region holds
      ([lem_strengthen_region_wlem]). This is proved, not assumed: the
      disjunction is used only inside proofs of propositions.
    - Executable: for decidable [Q] the masks are filters ([a_mask],
      [u_mask]) and the derivation is a function ([sq_tree];
      [lem_strengthen_region_dec]). The finite-set case D-LetRegion uses
      is [Q = (∈ Qs)] for [Qs : gset Region] ([lem_strengthen_region_fin]).
    No axiom is used. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Store Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Results.OutputAtoms Results.WorldWeaken Results.StrengthenRegion.

(** ** The obstruction *)

Section mask_exist.
  Context (Q : Region → Prop).

  Definition WLEMAt (R : Region) : Prop := ¬ Q R ∨ ¬ ¬ Q R.

  Lemma MaskA_exists_inv A Am : MaskA Q A Am → ∀ R, is_Some (A !! R) → WLEMAt R.
  Proof.
    intros H R [s Hs]. unfold WLEMAt. destruct (Am !! R) as [s'|] eqn:Hm.
    - left. intros HQ. rewrite (proj1 (H R) HQ) in Hm. discriminate.
    - right. intros HnQ. rewrite (proj2 (H R) HnQ), Hs in Hm. discriminate.
  Qed.

  Lemma MaskA_exists A : (∀ R, is_Some (A !! R) → WLEMAt R) → ∃ Am, MaskA Q A Am.
  Proof.
    induction A as [|R s A HR IH] using map_ind; intros Hw.
    - exists ∅. intros R. split; [by rewrite lookup_empty|by rewrite !lookup_empty].
    - destruct IH as [Am HAm].
      { intros R0 HR0. apply Hw. destruct (decide (R0 = R)) as [->|Hne]; [by rewrite lookup_insert|].
        by rewrite lookup_insert_ne. }
      destruct (Hw R ltac:(by rewrite lookup_insert)) as [HnQ|HnnQ].
      + exists (<[R := s]> Am). intros R0. destruct (decide (R0 = R)) as [->|Hne].
        * rewrite !lookup_insert. split; [done|done].
        * rewrite !lookup_insert_ne by done. apply HAm.
      + exists Am. intros R0. destruct (decide (R0 = R)) as [->|Hne].
        * rewrite lookup_insert. split; [exact (proj1 (HAm R))|intros HnQ; by exfalso].
        * rewrite lookup_insert_ne by done. apply HAm.
  Qed.

  Theorem MaskA_exists_iff A : (∃ Am, MaskA Q A Am) ↔ ∀ R, is_Some (A !! R) → WLEMAt R.
  Proof. split; [intros [Am H]; by eapply MaskA_exists_inv|apply MaskA_exists]. Qed.

  Lemma MaskU_exists_inv U Um : MaskU Q U Um → ∀ x, x ∈ U → WLEMAt (pos_region (loc_pos x)).
  Proof.
    intros H x Hx. unfold WLEMAt. destruct (decide (x ∈ Um)) as [Hm|Hm].
    - left. by apply H in Hm as [_ ?].
    - right. intros HnQ. apply Hm, H. by split.
  Qed.

  Lemma MaskU_exists U : (∀ x, x ∈ U → WLEMAt (pos_region (loc_pos x))) → ∃ Um, MaskU Q U Um.
  Proof.
    induction U as [|x U Hx IH] using set_ind_L; intros Hw.
    - exists ∅. intros y. set_solver.
    - destruct IH as [Um HUm]; [intros y Hy; apply Hw; set_solver|].
      destruct (Hw x ltac:(set_solver)) as [HnQ|HnnQ].
      + exists ({[x]} ∪ Um). intros y. rewrite !elem_of_union, elem_of_singleton, (HUm y).
        split; [intros [->|(Hy & HQ)]; split; try done; [by left|by right]|].
        intros [[->|Hy] HQ]; [by left|by right].
      + exists Um. intros y. rewrite (HUm y), elem_of_union, elem_of_singleton.
        split; [intros [Hy HQ]; split; [by right|done]|].
        intros [[->|Hy] HQ]; [by exfalso|by split].
  Qed.

  Theorem MaskU_exists_iff U : (∃ Um, MaskU Q U Um) ↔ ∀ x, x ∈ U → WLEMAt (pos_region (loc_pos x)).
  Proof. split; [intros [Um H]; by eapply MaskU_exists_inv|apply MaskU_exists]. Qed.

  (** Masks for every environment exist only under weak excluded middle at
      every region. *)
  Corollary mask_needs_wlem : (∀ A, ∃ Am, MaskA Q A Am) → ∀ R, WLEMAt R.
  Proof.
    intros H R. destruct (H {[R := Unstarted]}) as [Am HAm]. apply (MaskA_exists_inv _ _ HAm). by rewrite lookup_singleton.
  Qed.

  (** ** Existence under weak excluded middle *)

  Context (Hw : ∀ R, WLEMAt R).

  Lemma MaskO_exists Ω : ∃ Ωm, MaskO Q Ω Ωm.
  Proof.
    destruct (MaskA_exists (ac_A Ω) (λ R _, Hw R)) as [Am HA].
    destruct (MaskU_exists (ac_U Ω) (λ x _, Hw _)) as [Um HU].
    exists (MkAlCtx Am (ac_N Ω) Um). by split_and!.
  Qed.

  Lemma MaskR_exists r : ∃ r', MaskR Q r r'.
  Proof.
    destruct r as [| | | |mid| | | | | | |A2 U2| |]; simpl; try by eexists.
    - destruct (MaskO_exists mid) as [mid' H]. by exists (RLet mid').
    - destruct (MaskA_exists A2 (λ R _, Hw R)) as [A2m HA]. destruct (MaskU_exists U2 (λ x _, Hw _)) as [U2m HU].
      by exists (RLetRegion A2m U2m).
  Qed.

  Lemma MaskJ_exists Θ' J : ∃ J', MaskJ Q Θ' J J'.
  Proof.
    destruct J as [[Θ G Ω e t Ω']|[Θ s G Ω p t Ω']|[Θ fd]|[Θ P t Ω']].
    - destruct (MaskO_exists Ω) as [Ωm H1]. destruct (MaskO_exists Ω') as [Ω'm H2].
      exists (JExp (MkEJ Θ' G Ωm e t Ω'm)). by simpl.
    - destruct (MaskO_exists Ω) as [Ωm H1]. destruct (MaskO_exists Ω') as [Ω'm H2].
      exists (JPat (MkPJ Θ' s G Ωm p t Ω'm)). by simpl.
    - by exists (JFun (MkFJ Θ' fd)).
    - by exists (JProg (MkPrJ Θ' P t Ω')).
  Qed.

  (** Every derivation has a masked counterpart, at every node. *)
  Theorem SQ_exists t : ∀ Θ', ∃ t', SQ Q Θ' t t'.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Θ'.
    destruct (MaskR_exists (lrule lab)) as [r' HR]. destruct (MaskJ_exists Θ' (lconcl lab)) as [J' HJ].
    assert (Hks : ∃ ks', Forall2 (SQ Q (ins_all (lr_here lab) Θ')) ks ks').
    { clear HR HJ. induction IH as [|k ks Hk Hks IHks]; [by exists []|].
      destruct (Hk (ins_all (lr_here lab) Θ')) as [k' Hk']. destruct IHks as [ks' Hks'].
      exists (k' :: ks'). by constructor. }
    destruct Hks as [ks' Hks]. exists (RNode (MkTLabel r' J') ks'). apply SQ_node. by split_and!.
  Qed.
End mask_exist.

(** lem:strengthen-region under weak excluded middle at every region. *)
Theorem lem_strengthen_region_wlem DD FD (Q : Region → Prop) t Θ1 Θ2 G Ω e τ Ω' :
  (∀ R, WLEMAt Q R) →
  TValid DD FD t → tconcl t = JExp (MkEJ Θ1 G Ω e τ Ω') →
  (∀ R, Q R → NRegion R ∉ expr_names e) → (∀ l, l ∈ tc_S G → ¬ Q (pos_region (loc_pos l))) →
  (∀ R, ¬ Q R → Θ2 !! R = Θ1 !! R) →
  ∃ t' Ωm Ω'm, SQ Q Θ2 t t' ∧ TValid DD FD t' ∧ tconcl t' = JExp (MkEJ Θ2 G Ωm e τ Ω'm) ∧
    MaskO Q Ω Ωm ∧ MaskO Q Ω' Ω'm.
Proof.
  intros Hw Hv Hc He HS HΘ. destruct (SQ_exists Q Hw t Θ2) as [t' Hsq].
  destruct (lem_strengthen_region_rel DD FD Q t t' Θ1 Θ2 G Ω e τ Ω' Hv Hc He HS HΘ Hsq) as (Hv' & Ωm & Ω'm & Hc' & H1 & H2).
  by exists t', Ωm, Ω'm.
Qed.

(** ** The executable restriction, for decidable [Q] *)

Section exec.
  Context (Q : Region → Prop) `{∀ R, Decision (Q R)}.

  Definition a_mask (A : AEnv) : AEnv := filter (λ kv : Region * AState, ¬ Q kv.1) A.
  Definition u_mask (U : LocSet) : LocSet := filter (λ x : Loc, ¬ Q (pos_region (loc_pos x))) U.
  Definition o_mask (Ω : AlCtx) : AlCtx := MkAlCtx (a_mask (ac_A Ω)) (ac_N Ω) (u_mask (ac_U Ω)).

  Lemma a_mask_spec A : MaskA Q A (a_mask A).
  Proof.
    intros R. unfold a_mask. rewrite map_lookup_filter. split.
    - intros HQ. destruct (A !! R); simpl; [|done]. by rewrite option_guard_False by (simpl; tauto).
    - intros HQ. destruct (A !! R); simpl; [|done]. by rewrite option_guard_True by done.
  Qed.

  Lemma u_mask_spec U : MaskU Q U (u_mask U).
  Proof. intros x. unfold u_mask. rewrite elem_of_filter. tauto. Qed.

  Lemma o_mask_spec Ω : MaskO Q Ω (o_mask Ω).
  Proof. split_and!; [apply a_mask_spec|done|apply u_mask_spec]. Qed.

  Definition sq_judg (Θ' : Theta) (J : Judg) : Judg :=
    match J with
    | JExp (MkEJ _ G Ω e t Ω') => JExp (MkEJ Θ' G (o_mask Ω) e t (o_mask Ω'))
    | JPat (MkPJ _ s G Ω p t Ω') => JPat (MkPJ Θ' s G (o_mask Ω) p t (o_mask Ω'))
    | JFun (MkFJ _ fd) => JFun (MkFJ Θ' fd)
    | JProg (MkPrJ _ P t Ω') => JProg (MkPrJ Θ' P t Ω')
    end.

  Definition sq_rule (r : TRule) : TRule :=
    match r with
    | RLet mid => RLet (o_mask mid)
    | RLetRegion A2 U2 => RLetRegion (a_mask A2) (u_mask U2)
    | r => r
    end.

  Definition sq_lab (Θ' : Theta) (lab : TLabel) : TLabel := MkTLabel (sq_rule (lrule lab)) (sq_judg Θ' (lconcl lab)).

  Fixpoint sq_tree (Θ' : Theta) (t : rtree TLabel) : rtree TLabel :=
    match t with
    | RNode lab ks => RNode (sq_lab Θ' lab) (List.map (sq_tree (ins_all (lr_here lab) Θ')) ks)
    end.

  Lemma sq_rule_spec r : MaskR Q r (sq_rule r).
  Proof. destruct r; simpl; try done; [apply o_mask_spec|split; [apply a_mask_spec|apply u_mask_spec]]. Qed.

  Lemma sq_judg_spec Θ' J : MaskJ Q Θ' J (sq_judg Θ' J).
  Proof. destruct J as [[]|[]|[]|[]]; simpl; try done; split_and!; try done; apply o_mask_spec. Qed.

  Theorem sq_tree_spec t : ∀ Θ', SQ Q Θ' t (sq_tree Θ' t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Θ'. simpl.
    split_and!; [apply sq_rule_spec|apply sq_judg_spec|].
    induction IH as [|k ks Hk Hks IHks]; [done|]. simpl. split; [apply Hk|exact IHks].
  Qed.
End exec.

(** lem:strengthen-region for decidable [Q], by an executable derivation. *)
Theorem lem_strengthen_region_dec DD FD (Q : Region → Prop) `{∀ R, Decision (Q R)} t Θ1 Θ2 G Ω e τ Ω' :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ1 G Ω e τ Ω') →
  (∀ R, Q R → NRegion R ∉ expr_names e) → (∀ l, l ∈ tc_S G → ¬ Q (pos_region (loc_pos l))) →
  (∀ R, ¬ Q R → Θ2 !! R = Θ1 !! R) →
  TValid DD FD (sq_tree Q Θ2 t) ∧ tconcl (sq_tree Q Θ2 t) = JExp (MkEJ Θ2 G (o_mask Q Ω) e τ (o_mask Q Ω')).
Proof.
  intros Hv Hc He HS HΘ. split.
  - by apply (proj1 (lem_strengthen_region_rel DD FD Q t (sq_tree Q Θ2 t) Θ1 Θ2 G Ω e τ Ω' Hv Hc He HS HΘ
      (sq_tree_spec Q t Θ2))).
  - destruct t as [lab ks]. unfold tconcl in Hc |- *. simpl in Hc |- *. unfold sq_lab. simpl. by rewrite Hc.
Qed.

Theorem lem_strengthen_region_dec_pat DD FD (Q : Region → Prop) `{∀ R, Decision (Q R)} t Θ1 Θ2 s G Ω p τ Ω' :
  TValid DD FD t → tconcl t = JPat (MkPJ Θ1 s G Ω p τ Ω') →
  (∀ R, Q R → NRegion R ∉ pat_names p) → (∀ l, l ∈ tc_S G → ¬ Q (pos_region (loc_pos l))) →
  (∀ R, ¬ Q R → Θ2 !! R = Θ1 !! R) →
  TValid DD FD (sq_tree Q Θ2 t) ∧ tconcl (sq_tree Q Θ2 t) = JPat (MkPJ Θ2 s G (o_mask Q Ω) p τ (o_mask Q Ω')).
Proof.
  intros Hv Hc He HS HΘ. split.
  - by apply (proj1 (lem_strengthen_region_rel_pat DD FD Q t (sq_tree Q Θ2 t) Θ1 Θ2 s G Ω p τ Ω' Hv Hc He HS HΘ
      (sq_tree_spec Q t Θ2))).
  - destruct t as [lab ks]. unfold tconcl in Hc |- *. simpl in Hc |- *. unfold sq_lab. simpl. by rewrite Hc.
Qed.

(** The finite-set case D-LetRegion reads: [Q = (∈ Qs)]. *)
Corollary lem_strengthen_region_fin DD FD (Qs : gset Region) t Θ1 Θ2 G Ω e τ Ω' :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ1 G Ω e τ Ω') →
  (∀ R, R ∈ Qs → NRegion R ∉ expr_names e) → (∀ l, l ∈ tc_S G → pos_region (loc_pos l) ∉ Qs) →
  (∀ R, R ∉ Qs → Θ2 !! R = Θ1 !! R) →
  TValid DD FD (sq_tree (λ R, R ∈ Qs) Θ2 t) ∧
  tconcl (sq_tree (λ R, R ∈ Qs) Θ2 t) = JExp (MkEJ Θ2 G (o_mask (λ R, R ∈ Qs) Ω) e τ (o_mask (λ R, R ∈ Qs) Ω')).
Proof. intros Hv Hc He HS HΘ. eapply (lem_strengthen_region_dec DD FD (λ R, R ∈ Qs) t Θ1); eauto. Qed.
