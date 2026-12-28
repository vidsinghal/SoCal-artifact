(** * lem:mustagree-rename, atom part

    The symbolic traces read a node only through its rule's name, its own
    read/write block ([own_block]: positions and [Θ]) and the region a
    T-LetRegion binds ([letregion_of]). An atom renaming changes none of
    them: it fixes every position, region, path and [Θ] ([own_block_am],
    [letregion_of_am], [rule_name_am]). So for any relabelling keeping
    those three ([Keeps]), and in particular [am_lab f] for every atom map
    [f] (the non-injective replacement [repl L L_f] included):
    - [IsTrace] corresponds in both directions, with the same trace
      ([IsTrace_relabel]): the very same symbolic blocks, not flattened;
    - [W], [W_all], [FirstRead] and [MustAgree] are equal pointwise, as
      predicates on positions ([W_relabel], [W_all_relabel],
      [FirstRead_relabel], [MustAgree_relabel]);
    - the local facts: own reads and writes ([OwnRead_am], [OwnWrite_am]),
      the bound region erased ([letregion_of_am]), T-Let's [¬ W(D₀)]
      guard and T-Case's [Asym] over the clauses ([Asym_relabel]).

    [lem_mustagree_rename_atom] states the source's item 1 for the renamed
    derivation of lem:rename-atom. The region part (item 2) is not
    treated here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Deriv Results.Deriv Typing Results.Typing
  Traces Coherent Results.Coherent Prepare AtomMap Results.AtomMap Results.OutputAtoms Results.AtomEquiv
  Results.RenameAtom.

Section relabel.
  Context (DD : Decls) (h : TLabel → TLabel).

  (** What the traces read of a label. *)
  Definition Keeps : Prop :=
    (∀ lab, rule_name (lrule (h lab)) = rule_name (lrule lab)) ∧
    (∀ lab, own_block DD (h lab) = own_block DD lab) ∧
    (∀ lab, letregion_of (h lab) = letregion_of lab).

  Context (HK : Keeps).

  Local Lemma Hn lab : rule_name (lrule (h lab)) = rule_name (lrule lab).
  Proof. apply HK. Qed.
  Local Lemma Ho lab : own_block DD (h lab) = own_block DD lab.
  Proof. apply HK. Qed.
  Local Lemma Hr lab : letregion_of (h lab) = letregion_of lab.
  Proof. apply HK. Qed.

  Lemma OwnRead_relabel lab q : OwnRead DD (h lab) q ↔ OwnRead DD lab q.
  Proof. unfold OwnRead. by rewrite Ho. Qed.

  Lemma OwnWrite_relabel lab q : OwnWrite DD (h lab) q ↔ OwnWrite DD lab q.
  Proof. unfold OwnWrite. by rewrite Ho. Qed.

  Lemma IsTrace_relabel_1 t tr : IsTrace DD t tr → IsTrace DD (tmap h t) tr.
  Proof.
    induction 1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH|lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1
      |lab ks i k tr Hp Hi Hk' _ IH]; simpl.
    - rewrite <-Ho. apply IT_leaf. by rewrite Hn.
    - rewrite <-Ho. apply IT_prefix; [by rewrite Hn|done].
    - apply IT_pattern; [by rewrite Hn|done].
    - apply (IT_letregion _ _ _ _ R); [by rewrite Hn|by rewrite Hr|done].
    - apply IT_let; [by rewrite Hn|done|done].
    - apply (IT_case _ _ _ i (tmap h k)); [by rewrite Hn|done|by rewrite list_lookup_map_std, Hk'|done].
  Qed.

  Lemma IsTrace_relabel_2 u tr : IsTrace DD u tr → ∀ t, u = tmap h t → IsTrace DD t tr.
  Proof.
    induction 1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH|lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1
      |lab ks i k tr Hp Hi Hk' _ IH]; intros [lab' ks'] [= -> Hks].
    - rewrite Ho. apply IT_leaf. by rewrite <-Hn.
    - destruct ks' as [|k' []]; try discriminate. injection Hks as ->. rewrite Ho.
      apply IT_prefix; [by rewrite <-Hn|by apply IH].
    - destruct ks' as [|k' []]; try discriminate. injection Hks as ->.
      apply IT_pattern; [by rewrite <-Hn|by apply IH].
    - destruct ks' as [|k' []]; try discriminate. injection Hks as ->.
      apply (IT_letregion _ _ _ _ R); [by rewrite <-Hn|by rewrite <-Hr|by apply IH].
    - destruct ks' as [|k0' [|k1' []]]; try discriminate. injection Hks as -> ->.
      apply IT_let; [by rewrite <-Hn|by apply IH0|by apply IH1].
    - subst ks. rewrite list_lookup_map_std in Hk'. destruct (ks' !! i) as [k'|] eqn:E; [|done].
      injection Hk' as <-. apply (IT_case _ _ _ i k'); [by rewrite <-Hn|done|done|by apply IH].
  Qed.

  (** Both directions, the same symbolic trace. *)
  Theorem IsTrace_relabel t tr : IsTrace DD (tmap h t) tr ↔ IsTrace DD t tr.
  Proof. split; [intros H; by eapply IsTrace_relabel_2|apply IsTrace_relabel_1]. Qed.

  Theorem W_relabel t q : W DD (tmap h t) q ↔ W DD t q.
  Proof. unfold W. by setoid_rewrite IsTrace_relabel. Qed.

  Theorem W_all_relabel t q : W_all DD (tmap h t) q ↔ W_all DD t q.
  Proof. unfold W_all. by setoid_rewrite IsTrace_relabel. Qed.

  Theorem FirstRead_relabel t q : FirstRead DD (tmap h t) q ↔ FirstRead DD t q.
  Proof. unfold FirstRead. by setoid_rewrite IsTrace_relabel. Qed.

  (** T-Case's asymmetry over the clauses. *)
  Lemma Asym_relabel ks q : Asym DD (List.map (tmap h) ks) q ↔ Asym DD ks q.
  Proof.
    unfold Asym. setoid_rewrite list_lookup_map_std. split.
    - intros [(i & k & Hi & Hk & HW) Hn']. split.
      + apply fmap_Some in Hk as (k0 & Hk & ->). exists i, k0. split_and!; [done|done|by apply W_relabel].
      + intros Hall. apply Hn'. intros j k' Hj Hk'. apply fmap_Some in Hk' as (k0 & Hk' & ->).
        apply W_relabel. by apply (Hall j).
    - intros [(i & k & Hi & Hk & HW) Hn']. split.
      + exists i, (tmap h k). rewrite Hk. split_and!; [done|done|by apply W_relabel].
      + intros Hall. apply Hn'. intros j k' Hj Hk'. apply (W_relabel k' q). apply (Hall j); [done|by rewrite Hk'].
  Qed.

  Local Lemma mas_iff ks i q :
    Forall (λ k, ∀ q, MustAgree DD (tmap h k) q ↔ MustAgree DD k q) ks →
    (∃ M, List.map (MustAgree DD) (List.map (tmap h) ks) !! i = Some M ∧ M q) ↔
    (∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M q).
  Proof.
    intros IH. rewrite !list_lookup_map_std. destruct (ks !! i) as [k|] eqn:E; simpl.
    - pose proof (Forall_lookup_1 _ _ _ _ IH E) as Hk'. split; intros (M & [= <-] & HM); eexists; split; try done;
        by apply Hk'.
    - split; by intros (M & ? & _).
  Qed.

  Theorem MustAgree_relabel t q : MustAgree DD (tmap h t) q ↔ MustAgree DD t q.
  Proof.
    revert q. induction t as [lab ks IH] using rtree_ind'. intros q. cbn [tmap MustAgree].
    rewrite Hn. destruct (rule_name (lrule lab)); try done.
    - apply OwnRead_relabel.
    - apply OwnRead_relabel.
    - (* T-Let: the second premise counts only where [D₀] writes nothing. *)
      rewrite !mas_iff by done. apply or_iff_compat_l. apply and_iff_compat_l.
      rewrite list_lookup_map_std. split.
      + intros (k0 & Hk0 & HW). apply fmap_Some in Hk0 as (k0' & Hk0 & ->). exists k0'. split; [done|].
        by rewrite W_relabel in HW.
      + intros (k0 & Hk0 & HW). exists (tmap h k0). rewrite Hk0. split; [done|]. by rewrite W_relabel.
    - by rewrite mas_iff.
    - (* T-Case *)
      rewrite Asym_relabel. apply or_iff_compat_r. split.
      + intros (i & M & Hi & HM & Hq). destruct (proj1 (mas_iff ks i q IH) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?).
        by exists i, M'.
      + intros (i & M & Hi & HM & Hq). destruct (proj2 (mas_iff ks i q IH) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?).
        by exists i, M'.
    - by rewrite mas_iff, OwnRead_relabel, OwnWrite_relabel.
    - by rewrite mas_iff, OwnRead_relabel, OwnWrite_relabel.
    - by rewrite mas_iff, OwnRead_relabel, OwnWrite_relabel.
    - by rewrite mas_iff, OwnRead_relabel, OwnWrite_relabel.
    - by rewrite mas_iff, Hr.
  Qed.
End relabel.

(** ** The atom action keeps what the traces read *)

Section atom.
  Context (DD : Decls) (f : Atom → Atom).

  Lemma own_block_am lab : own_block DD (am_lab f lab) = own_block DD lab.
  Proof.
    destruct lab as [r [[Θ G Ω e t Ω']| | |]]; destruct r; try done; unfold own_block; simpl; try done;
      destruct e as [| | | |l [] e0| |]; done.
  Qed.

  Lemma letregion_of_am lab : letregion_of (am_lab f lab) = letregion_of lab.
  Proof. destruct lab as [r [[Θ G Ω e t Ω']| | |]]; unfold letregion_of; simpl; try done. by destruct e. Qed.

  Lemma Keeps_am : Keeps DD (am_lab f).
  Proof. split_and!; intros lab; [apply rule_name_am|apply own_block_am|apply letregion_of_am]. Qed.

  Lemma OwnRead_am lab q : OwnRead DD (am_lab f lab) q ↔ OwnRead DD lab q.
  Proof. apply OwnRead_relabel, Keeps_am. Qed.

  Lemma OwnWrite_am lab q : OwnWrite DD (am_lab f lab) q ↔ OwnWrite DD lab q.
  Proof. apply OwnWrite_relabel, Keeps_am. Qed.

  Theorem IsTrace_am t tr : IsTrace DD (am_tree f t) tr ↔ IsTrace DD t tr.
  Proof. apply IsTrace_relabel, Keeps_am. Qed.

  Theorem W_am t q : W DD (am_tree f t) q ↔ W DD t q.
  Proof. apply W_relabel, Keeps_am. Qed.

  Theorem W_all_am t q : W_all DD (am_tree f t) q ↔ W_all DD t q.
  Proof. apply W_all_relabel, Keeps_am. Qed.

  Theorem FirstRead_am t q : FirstRead DD (am_tree f t) q ↔ FirstRead DD t q.
  Proof. apply FirstRead_relabel, Keeps_am. Qed.

  Theorem MustAgree_am t q : MustAgree DD (am_tree f t) q ↔ MustAgree DD t q.
  Proof. apply MustAgree_relabel, Keeps_am. Qed.
End atom.

(** ** The source statement, item 1 *)

(** For [D] clause-complete and [Dα] the renamed derivation of
    lem:rename-atom: [Dα] is a clause-complete derivation, and the four
    sets agree pointwise. *)
Theorem lem_mustagree_rename_atom DD FD L Lf t Θ G Ω e τ̂ Ω' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
  NAtom Lf ∉ expr_names e → ¬ StaticOcc G Ω (NAtom Lf) →
  TValid DD FD (am_tree (repl L Lf) t) ∧ ClauseComplete (am_tree (repl L Lf) t) ∧
  (∀ q, W DD (am_tree (repl L Lf) t) q ↔ W DD t q) ∧
  (∀ q, W_all DD (am_tree (repl L Lf) t) q ↔ W_all DD t q) ∧
  (∀ q, FirstRead DD (am_tree (repl L Lf) t) q ↔ FirstRead DD t q) ∧
  (∀ q, MustAgree DD (am_tree (repl L Lf) t) q ↔ MustAgree DD t q).
Proof.
  intros Hv Hcc Hc He HS. destruct (lem_rename_atom_textual DD FD L Lf t Θ G Ω e τ̂ Ω' Hv Hcc Hc He HS) as (H1 & H2 & _).
  split_and!; [done|done|apply W_am|apply W_all_am|apply FirstRead_am|apply MustAgree_am].
Qed.

(** The clause judgment. *)
Theorem lem_mustagree_rename_atom_pat DD FD L Lf t Θ s G Ω p τ̂ Ω' :
  TValid DD FD t → ClauseComplete t → tconcl t = JPat (MkPJ Θ s G Ω p τ̂ Ω') →
  NAtom Lf ∉ pat_names p → ¬ StaticOcc G Ω (NAtom Lf) → NAtom Lf ∉ lty_names s →
  TValid DD FD (am_tree (repl L Lf) t) ∧ ClauseComplete (am_tree (repl L Lf) t) ∧
  (∀ q, W DD (am_tree (repl L Lf) t) q ↔ W DD t q) ∧
  (∀ q, W_all DD (am_tree (repl L Lf) t) q ↔ W_all DD t q) ∧
  (∀ q, FirstRead DD (am_tree (repl L Lf) t) q ↔ FirstRead DD t q) ∧
  (∀ q, MustAgree DD (am_tree (repl L Lf) t) q ↔ MustAgree DD t q).
Proof.
  intros Hv Hcc Hc Hp HS Hs. destruct (rename_atom_pat DD FD L Lf t Θ s G Ω p τ̂ Ω' Hv Hcc Hc Hp HS Hs) as (H1 & H2 & _).
  split_and!; [done|done|apply W_am|apply W_all_am|apply FirstRead_am|apply MustAgree_am].
Qed.
