(** * Laws of [Cσ] and [Aσ] at any number of roots

    [SoCal.LocSubstEnv]'s actions.

    - [Cσ], at [LSCInj]:
      - every binding of [C] holds at its rewritten key, with its value
        rewritten ([ls_cenv_binding]);
      - the domain is the image of [dom C] ([ls_cenv_dom]);
      - a lookup at an arbitrary key is characterized by preimages
        ([ls_cenv_lookup_Some], [ls_cenv_lookup_None]).
      Without injectivity, two keys with one image are both lost
      ([ls_cenv_collision]), which is why [Cσ] is undefined there.
    - [Aσ]: region equations ([ls_aenv_lookup]: [ls_aenv_domain],
      [ls_aenv_target], [ls_aenv_other]) and path equations of the target
      family ([ls_tgt_under]; absent, unstarted, partial and defined
      sources separately; [ls_tgt_off] beneath no prefix). At a
      prefix-separated [σ] the contributing domain region and residual
      path are unique ([ls_under_unique], [ls_hit_spec]).
    - One root: [Cσ] is [sl_cenv], defined at [R ≠ R']
      and [CSp] ([sl_cenv_def]); [Aσ] agrees with [sl_aenv] at [R ≠ R']
      ([ls_aenv_sl]). At a self-target [R = R'] they differ
      ([sl_self_mismatch]): [Aσ] removes [R], [sl_aenv] keeps it.
      lem:subst-loc's hypotheses give [R ≠ R'] and [CSp] at every
      judgment ([SoCal.Results.SubstLoc]).
    - Typed observation ([observe], def:aenv-core) through the raw action:
      [ls_aenv_observe_moved], [ls_aenv_observe_off]. An unstarted source
      region carries no [φ] into its target prefix, and an unstarted
      target region observes nothing beneath no prefix: the action reads
      families, not observations.

    Nothing here states that [Aσ] keeps an environment of its sort or
    [AllocWF]: a target region without a family of its own holds one
    defined beneath the target prefixes only. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Envs Subst KeyImage LocAction LocSubstEnv
  Relocation Results.KeyImage Results.Subst Results.LocAction Results.Relocation.

(** ** Constraint environments *)

Section cenv.
  Context (σ : LocSubst) (C : CEnv).

  (** Every lookup of the key image is the rewriting of a binding. *)
  Lemma ls_cenv_inv k' v' : ls_cenv σ C !! k' = Some v' → ∃ k v, C !! k = Some v ∧ k' = ls_loc σ k ∧ v' = ls_le σ v.
  Proof. unfold ls_cenv. intros (k & v & Hk & _ & -> & ->)%lookup_kimg. by exists k, v. Qed.

  (** Two keys of [C] that [σ] identifies are both lost. *)
  Theorem ls_cenv_collision k1 k2 :
    k1 ∈ dom C → k2 ∈ dom C → k1 ≠ k2 → ls_loc σ k1 = ls_loc σ k2 → ls_cenv σ C !! ls_loc σ k1 = None.
  Proof.
    intros [v1 H1]%elem_of_dom [v2 H2]%elem_of_dom Hne Heq. unfold ls_cenv. apply lookup_kimg_None.
    intros k v Hk Hc Hkk. apply not_true_iff_false in Hc. apply Hc, kcollides_spec.
    destruct (decide (k = k1)) as [->|Hk1].
    - exists k2, v2. split_and!; [done|congruence|done].
    - exists k1, v1. split_and!; [done|done|done].
  Qed.

  Lemma ls_cenv_def_None : ¬ LSCInj σ C → ls_cenv_def σ C = None.
  Proof. intros H. unfold ls_cenv_def. by rewrite decide_False. Qed.

  Lemma ls_cenv_def_iff C' : ls_cenv_def σ C = Some C' ↔ LSCInj σ C ∧ C' = ls_cenv σ C.
  Proof. unfold ls_cenv_def. case_decide; naive_solver. Qed.

  Section inj.
    Context (Hinj : LSCInj σ C).

    Lemma ls_cenv_def_Some : ls_cenv_def σ C = Some (ls_cenv σ C).
    Proof. unfold ls_cenv_def. by rewrite decide_True. Qed.

    Lemma ls_cenv_lookup_dom k : k ∈ dom C → ls_cenv σ C !! ls_loc σ k = ls_le σ <$> C !! k.
    Proof.
      intros Hk. unfold ls_cenv. apply kimg_inj. intros k2 Hk2 Heq. apply Hinj; [by apply elem_of_dom|done|done].
    Qed.

    (** Each binding at its rewritten key, its value rewritten. *)
    Theorem ls_cenv_binding k v : C !! k = Some v → ls_cenv σ C !! ls_loc σ k = Some (ls_le σ v).
    Proof. intros Hk. rewrite ls_cenv_lookup_dom; [by rewrite Hk|by apply elem_of_dom]. Qed.

    (** The domain is the image of [dom C]. *)
    Theorem ls_cenv_dom : dom (ls_cenv σ C) = set_map (ls_loc σ) (dom C).
    Proof.
      apply set_eq. intros k'. rewrite elem_of_dom, elem_of_map. split.
      - intros [v' (k & v & Hk & -> & _)%ls_cenv_inv]. exists k. split; [done|]. by apply elem_of_dom.
      - intros (k & -> & [v Hk]%elem_of_dom). eexists. by apply ls_cenv_binding.
    Qed.

    (** A lookup at any key: through its one preimage. *)
    Theorem ls_cenv_lookup_Some k' v' :
      ls_cenv σ C !! k' = Some v' ↔ ∃ k v, C !! k = Some v ∧ k' = ls_loc σ k ∧ v' = ls_le σ v.
    Proof.
      split; [apply ls_cenv_inv|]. intros (k & v & Hk & -> & ->). by apply ls_cenv_binding.
    Qed.

    Theorem ls_cenv_lookup_None k' : ls_cenv σ C !! k' = None ↔ ∀ k, k ∈ dom C → ls_loc σ k ≠ k'.
    Proof.
      split.
      - intros Hn k [v Hk]%elem_of_dom <-. by rewrite (ls_cenv_binding k v Hk) in Hn.
      - intros H. destruct (ls_cenv σ C !! k') as [v'|] eqn:E; [|done].
        apply ls_cenv_inv in E as (k & v & Hk & -> & _). exfalso. apply (H k); [by apply elem_of_dom|done].
    Qed.

    (** The preimage is unique: [LSCInj] itself. *)
    Lemma ls_cenv_preimage_unique k1 k2 v1 v2 :
      C !! k1 = Some v1 → C !! k2 = Some v2 → ls_loc σ k1 = ls_loc σ k2 → k1 = k2.
    Proof. intros H1 H2. apply Hinj; by apply elem_of_dom. Qed.
  End inj.
End cenv.

(** At one root: [Cσ] is [sl_cenv], defined at [R ≠ R'] and supported keys
    ([CSp]), which lem:subst-loc's hypotheses give at every judgment. *)
Lemma ls_cenv_sl L R L' R' π' C : ls_cenv (sl_sigma L R L' R' π') C = sl_cenv L R L' R' π' C.
Proof. reflexivity. Qed.

Theorem sl_cenv_def L R L' R' π' C :
  R ≠ R' → CSp L R L' R' C → ls_cenv_def (sl_sigma L R L' R' π') C = Some (sl_cenv L R L' R' π' C).
Proof.
  intros HRR HC. rewrite ls_cenv_def_Some; [done|]. intros k1 k2 [v1 H1]%elem_of_dom [v2 H2]%elem_of_dom Heq.
  apply (lsl_inj L R L' R' π' HRR); [by eapply CSp_key|by eapply CSp_key|done].
Qed.

(** ** Allocation environments: regions *)

Lemma lookup_foldr_delete_gen {X} (m : gmap Region X) (l : list Region) k :
  foldr delete m l !! k = if decide (k ∈ l) then None else m !! k.
Proof.
  induction l as [|r l IH]; [rewrite decide_False; [done|apply not_elem_of_nil]|simpl].
  destruct (decide (r = k)) as [->|Hne].
  - rewrite lookup_delete. rewrite decide_True; [done|]. by left.
  - rewrite lookup_delete_ne by done. rewrite IH. case_decide; case_decide; set_solver.
Qed.

Lemma lookup_foldr_insert_gen {X} (F : Region → X) (m : gmap Region X) (l : list Region) k :
  foldr (λ r m0, <[r := F r]> m0) m l !! k = if decide (k ∈ l) then Some (F k) else m !! k.
Proof.
  induction l as [|r l IH]; [rewrite decide_False; [done|apply not_elem_of_nil]|simpl].
  destruct (decide (r = k)) as [->|Hne].
  - rewrite lookup_insert. rewrite decide_True; [done|]. by left.
  - rewrite lookup_insert_ne by done. rewrite IH. case_decide; case_decide; set_solver.
Qed.

Section aenv.
  Context (σ : LocSubst).

  Lemma ls_tregions_spec R' :
    R' ∈ ls_tregions σ ↔ ∃ R ρ, R ∈ ls_dregions σ ∧ ls_pos σ R = Some ρ ∧ pos_region ρ = R'.
  Proof.
    unfold ls_tregions. rewrite elem_of_list_omap. split.
    - intros (R & HR & (ρ & Hρ & ->)%fmap_Some). by exists R, ρ.
    - intros (R & ρ & HR & Hρ & <-). exists R. split; [done|]. by rewrite Hρ.
  Qed.

  (** At a well-formed [σ], the domain regions are those with a target
      position. *)
  Lemma ls_dregions_pos R : LSWF σ → R ∈ ls_dregions σ ↔ is_Some (ls_pos σ R).
  Proof. intros Hwf. exact (ls_MR_pos σ R Hwf). Qed.

  (** The region equations. *)
  Theorem ls_aenv_lookup A R0 :
    ls_aenv σ A !! R0 =
      if decide (R0 ∈ ls_dregions σ) then None
      else if decide (R0 ∈ ls_tregions σ) then Some (Started (ls_tgt σ A R0)) else A !! R0.
  Proof.
    unfold ls_aenv. rewrite lookup_foldr_delete_gen. case_decide; [done|].
    by rewrite (lookup_foldr_insert_gen (λ r, Started (ls_tgt σ A r))).
  Qed.

  (** A domain region has no key, also when it is a target region. *)
  Corollary ls_aenv_domain A R : R ∈ ls_dregions σ → ls_aenv σ A !! R = None.
  Proof. intros H. rewrite ls_aenv_lookup. by rewrite decide_True. Qed.

  (** A target region that is no domain region is started. *)
  Corollary ls_aenv_target A R' :
    R' ∉ ls_dregions σ → R' ∈ ls_tregions σ → ls_aenv σ A !! R' = Some (Started (ls_tgt σ A R')).
  Proof. intros H1 H2. rewrite ls_aenv_lookup. by rewrite decide_False, decide_True. Qed.

  (** Every other region keeps its entry. *)
  Corollary ls_aenv_other A R0 : R0 ∉ ls_dregions σ → R0 ∉ ls_tregions σ → ls_aenv σ A !! R0 = A !! R0.
  Proof. intros H1 H2. rewrite ls_aenv_lookup. by rewrite !decide_False. Qed.

  Lemma ls_aenv_def_Some A : PrefixSep σ → ls_aenv_def σ A = Some (ls_aenv σ A).
  Proof. intros H. unfold ls_aenv_def. by rewrite decide_True. Qed.

  Lemma ls_aenv_def_None A : ¬ PrefixSep σ → ls_aenv_def σ A = None.
  Proof. intros H. unfold ls_aenv_def. by rewrite decide_False. Qed.

  (** ** The contributing domain region and residual path *)

  Lemma ls_under_spec R' q R q0 :
    ls_under σ R' q R = Some q0 ↔ ∃ ρ, ls_pos σ R = Some ρ ∧ pos_region ρ = R' ∧ q = pos_path ρ ++ q0.
  Proof.
    unfold ls_under. split.
    - destruct (ls_pos σ R) as [ρ|]; [|done]. case_decide; [|done]. intros Hs.
      exists ρ. split_and!; [done|done|]. by apply strip_prefix_Some.
    - intros (ρ & -> & <- & ->). rewrite decide_True by done. apply strip_prefix_app.
  Qed.

  Lemma PrefixSep_apart R1 R2 :
    PrefixSep σ → R1 ∈ ls_dregions σ → R2 ∈ ls_dregions σ → R1 ≠ R2 → PosApart (ls_pos σ R1) (ls_pos σ R2).
  Proof. intros HP H1 H2 Hne. unfold PrefixSep in HP. rewrite Forall_forall in HP. specialize (HP R1 H1). rewrite Forall_forall in HP. auto. Qed.

  (** At most one domain region and residual path contribute. *)
  Theorem ls_under_unique R' q R1 R2 q1 q2 :
    PrefixSep σ → R1 ∈ ls_dregions σ → R2 ∈ ls_dregions σ →
    ls_under σ R' q R1 = Some q1 → ls_under σ R' q R2 = Some q2 → R1 = R2 ∧ q1 = q2.
  Proof.
    intros HP HR1 HR2 Hu1 Hu2. destruct (decide (R1 = R2)) as [<-|Hne]; [split; congruence|exfalso].
    apply ls_under_spec in Hu1 as (ρ1 & Hρ1 & Hr1 & Hq1). apply ls_under_spec in Hu2 as (ρ2 & Hρ2 & Hr2 & Hq2).
    assert (Hp1 : pos_path ρ1 `prefix_of` q) by (exists q1; done).
    assert (Hp2 : pos_path ρ2 `prefix_of` q) by (exists q2; done).
    pose proof (PrefixSep_apart R1 R2 HP HR1 HR2 Hne) as A12. pose proof (PrefixSep_apart R2 R1 HP HR2 HR1 (not_eq_sym Hne)) as A21.
    rewrite Hρ1, Hρ2 in A12. rewrite Hρ1, Hρ2 in A21. simpl in A12, A21.
    destruct (prefix_weak_total _ _ _ Hp1 Hp2) as [H|H]; [apply A12|apply A21]; congruence || done.
  Qed.

  Lemma ls_hit_sound R' q R q0 : ls_hit σ R' q = Some (R, q0) → R ∈ ls_dregions σ ∧ ls_under σ R' q R = Some q0.
  Proof.
    unfold ls_hit. intros Hh. apply head_Some_elem_of, elem_of_list_omap in Hh as (R1 & HR1 & Hg).
    apply fmap_Some in Hg as (q1 & Hu & [= -> ->]). done.
  Qed.

  Lemma ls_hit_None R' q : ls_hit σ R' q = None ↔ ∀ R, R ∈ ls_dregions σ → ls_under σ R' q R = None.
  Proof.
    unfold ls_hit. split.
    - intros Hh R HR. destruct (ls_under σ R' q R) as [q0|] eqn:E; [|done]. exfalso.
      destruct (omap _ (ls_dregions σ)) as [|y ys] eqn:Eo; [|done].
      assert (Hin : (R, q0) ∈ omap (λ R, pair R <$> ls_under σ R' q R) (ls_dregions σ)).
      { apply elem_of_list_omap. exists R. split; [done|]. by rewrite E. }
      rewrite Eo in Hin. set_solver.
    - intros H. destruct (omap _ (ls_dregions σ)) as [|y ys] eqn:Eo; [done|]. exfalso.
      assert (Hin : y ∈ omap (λ R, pair R <$> ls_under σ R' q R) (ls_dregions σ)) by (rewrite Eo; by left).
      apply elem_of_list_omap in Hin as (R & HR & Hg). rewrite (H R HR) in Hg. done.
  Qed.

  (** At a prefix-separated [σ] the search finds exactly the contributing
      pair. *)
  Theorem ls_hit_spec R' q R q0 :
    PrefixSep σ → ls_hit σ R' q = Some (R, q0) ↔ R ∈ ls_dregions σ ∧ ls_under σ R' q R = Some q0.
  Proof.
    intros HP. split; [apply ls_hit_sound|]. intros [HR Hu].
    destruct (ls_hit σ R' q) as [[R1 q1]|] eqn:E.
    - apply ls_hit_sound in E as [HR1 Hu1]. destruct (ls_under_unique R' q R1 R q1 q0 HP HR1 HR Hu1 Hu) as [-> ->].
      done.
    - rewrite ls_hit_None in E. by rewrite (E R HR) in Hu.
  Qed.

  (** ** The target family: path equations *)

  (** Beneath a domain region's target prefix, that region's family alone. *)
  Theorem ls_tgt_under A R ρ R' q0 :
    PrefixSep σ → R ∈ ls_dregions σ → ls_pos σ R = Some ρ → pos_region ρ = R' →
    ls_tgt σ A R' (pos_path ρ ++ q0) = match A !! R with Some (Started f) => ls_atom σ R <$> f q0 | _ => None end.
  Proof.
    intros HP HR Hρ Hr. unfold ls_tgt.
    rewrite (proj2 (ls_hit_spec R' (pos_path ρ ++ q0) R q0 HP)); [done|].
    split; [done|]. apply ls_under_spec. by exists ρ.
  Qed.

  Section under.
    Context (A : AEnv) (R : Region) (ρ : Pos) (R' : Region) (q0 : Path).
    Context (HP : PrefixSep σ) (HR : R ∈ ls_dregions σ) (Hρ : ls_pos σ R = Some ρ) (Hr : pos_region ρ = R').

    Corollary ls_tgt_absent : A !! R = None → ls_tgt σ A R' (pos_path ρ ++ q0) = None.
    Proof. intros H. rewrite (ls_tgt_under A R ρ R' q0 HP HR Hρ Hr). by rewrite H. Qed.

    Corollary ls_tgt_unstarted : A !! R = Some Unstarted → ls_tgt σ A R' (pos_path ρ ++ q0) = None.
    Proof. intros H. rewrite (ls_tgt_under A R ρ R' q0 HP HR Hρ Hr). by rewrite H. Qed.

    (** A partial family undefined at the residual path: nothing, whatever
        [R']'s own family holds there. *)
    Corollary ls_tgt_partial f : A !! R = Some (Started f) → f q0 = None → ls_tgt σ A R' (pos_path ρ ++ q0) = None.
    Proof. intros H Hf. rewrite (ls_tgt_under A R ρ R' q0 HP HR Hρ Hr). by rewrite H, Hf. Qed.

    Corollary ls_tgt_started f L :
      A !! R = Some (Started f) → f q0 = Some L → ls_tgt σ A R' (pos_path ρ ++ q0) = Some (ls_atom σ R L).
    Proof. intros H Hf. rewrite (ls_tgt_under A R ρ R' q0 HP HR Hρ Hr). by rewrite H, Hf. Qed.
  End under.

  (** The atom held is the one of the rewritten location, which stands at
      the target position. *)
  Lemma ls_loc_under R ρ L q0 :
    ls_pos σ R = Some ρ → ls_loc σ (MkLoc L (MkPos R q0)) = MkLoc (ls_atom σ R L) (MkPos (pos_region ρ) (pos_path ρ ++ q0)).
  Proof. intros Hρ. unfold ls_loc. simpl. by rewrite Hρ. Qed.

  (** Beneath no target prefix, the region's own family, if any. *)
  Theorem ls_tgt_off A R' q :
    (∀ R ρ, R ∈ ls_dregions σ → ls_pos σ R = Some ρ → pos_region ρ = R' → ¬ pos_path ρ `prefix_of` q) →
    ls_tgt σ A R' q = match A !! R' with Some (Started g) => g q | _ => None end.
  Proof.
    intros Hoff. unfold ls_tgt. rewrite (proj2 (ls_hit_None R' q)); [done|].
    intros R HR. destruct (ls_under σ R' q R) as [q0|] eqn:E; [|done]. exfalso.
    apply ls_under_spec in E as (ρ & Hρ & Hr & Hq). apply (Hoff R ρ HR Hρ Hr). by exists q0.
  Qed.

  (** The action reads [A] only up to pointwise equality. *)
  Lemma ls_tgt_proper A1 A2 R' : AEnvEq A1 A2 → FamEq (ls_tgt σ A1 R') (ls_tgt σ A2 R').
  Proof.
    intros HA q. unfold ls_tgt. destruct (ls_hit σ R' q) as [[R q0]|].
    - specialize (HA R). destruct (A1 !! R) as [[|f1]|], (A2 !! R) as [[|f2]|]; simpl in HA; try done. by rewrite HA.
    - specialize (HA R'). destruct (A1 !! R') as [[|g1]|], (A2 !! R') as [[|g2]|]; simpl in HA; try done.
  Qed.

  Lemma ls_aenv_proper A1 A2 : AEnvEq A1 A2 → AEnvEq (ls_aenv σ A1) (ls_aenv σ A2).
  Proof.
    intros HA R0. rewrite !ls_aenv_lookup. case_decide; [done|]. case_decide; [simpl; by apply ls_tgt_proper|].
    apply HA.
  Qed.
End aenv.

(** ** One root *)

Section one.
  Context (L : Atom) (R : Region) (L' : Atom) (R' : Region) (π' : Path).
  Notation σ := (sl_sigma L R L' R' π').

  Lemma sl_dregions : ls_dregions σ = [R].
  Proof. reflexivity. Qed.

  Lemma sl_pos_R : ls_pos σ R = Some (MkPos R' π').
  Proof. apply (ls_pos_spec σ (sl_sigma_wf L R L' R' π') 0 L R (MkLoc L' (MkPos R' π'))); done. Qed.

  Lemma sl_tregions R0 : R0 ∈ ls_tregions σ ↔ R0 = R'.
  Proof.
    rewrite ls_tregions_spec, sl_dregions. split.
    - intros (R1 & ρ & ->%elem_of_list_singleton & Hρ & <-). rewrite sl_pos_R in Hρ. by injection Hρ as <-.
    - intros ->. exists R, (MkPos R' π'). split_and!; [by left|apply sl_pos_R|done].
  Qed.

  Lemma sl_prefixsep : PrefixSep σ.
  Proof. unfold PrefixSep. rewrite sl_dregions. repeat constructor. intros H. exfalso. by apply H. Qed.

  Lemma sl_atom_ls a : ls_atom σ R a = sl_atom L R L' R a.
  Proof.
    pose proof (lsl_atom L R L' R' π' (MkLoc a (MkPos R []))) as H. simpl in H.
    rewrite <-H. unfold ls_loc. simpl. by rewrite sl_pos_R.
  Qed.

  Lemma sl_hit q : ls_hit σ R' q = pair R <$> strip_prefix π' q.
  Proof.
    unfold ls_hit. rewrite sl_dregions. simpl. unfold ls_under. rewrite sl_pos_R. simpl.
    rewrite decide_True by done. by destruct (strip_prefix π' q).
  Qed.

  (** Away from a self-target, [Aσ] is [sl_aenv], up to pointwise equality
      of families. *)
  Theorem ls_aenv_sl A : R ≠ R' → AEnvEq (ls_aenv σ A) (sl_aenv L R L' R' π' A).
  Proof.
    intros HRR R0. rewrite ls_aenv_lookup, sl_dregions.
    destruct (decide (R0 = R)) as [->|H1].
    - rewrite decide_True by (by left). rewrite (slA_R L R L' R' π' HRR). done.
    - rewrite decide_False by (rewrite elem_of_list_singleton; done).
      destruct (decide (R0 = R')) as [->|H2].
      + rewrite decide_True by (by apply sl_tregions). rewrite slA_R'. simpl. intros q.
        unfold ls_tgt, sl_tgt. rewrite sl_hit. destruct (strip_prefix π' q) as [q0|]; simpl; [|done].
        destruct (A !! R) as [[|f]|]; [done| |done]. destruct (f q0); simpl; [by rewrite sl_atom_ls|done].
      + rewrite decide_False by (rewrite sl_tregions; done). rewrite (slA_other L R L' R' π' A R0 H1 H2).
        destruct (A !! R0) as [[|f]|]; simpl; [done| |done]. by intros q.
  Qed.

  Lemma ls_aenv_def_sl A : ls_aenv_def σ A = Some (ls_aenv σ A).
  Proof. apply ls_aenv_def_Some, sl_prefixsep. Qed.
End one.

(** A self-target: [Aσ] removes the domain region; [sl_aenv] keeps it,
    holding the moved family. (lem:subst-loc's hypotheses imply [R ≠ R'].) *)
Theorem sl_self_mismatch L R L' π' A :
  ls_aenv (sl_sigma L R L' R π') A !! R = None ∧
  sl_aenv L R L' R π' A !! R = Some (Started (sl_tgt L R L' R π' A)).
Proof.
  split.
  - apply ls_aenv_domain. rewrite sl_dregions. by left.
  - unfold sl_aenv. apply lookup_insert.
Qed.

(** ** Typed observation through the raw action *)

Section observe.
  Context (DD : Decls) (Θ : Theta) (σ : LocSubst).

  (** At a target prefix typed as its domain region ([TypeAt]), the
      observation beneath it is the domain region's, rewritten, when that
      region holds a family; nothing when it holds none or is unstarted. *)
  Theorem ls_aenv_observe_moved A R ρ R' τR τR' q0 :
    PrefixSep σ → R ∈ ls_dregions σ → ls_pos σ R = Some ρ → pos_region ρ = R' → R' ∉ ls_dregions σ →
    Θ !! R = Some τR → Θ !! R' = Some τR' → TypeAt DD τR' (pos_path ρ) τR →
    observe DD Θ (ls_aenv σ A) R' (pos_path ρ ++ q0) =
      match A !! R with Some (Started _) => ls_obs σ <$> observe DD Θ A R q0 | _ => None end.
  Proof.
    intros HP HR Hρ Hr HR' HΘ HΘ' HTA.
    assert (Ht : R' ∈ ls_tregions σ) by (apply ls_tregions_spec; by exists R, ρ).
    unfold observe. rewrite HΘ'. simpl. rewrite (ls_aenv_target σ A R' HR' Ht).
    rewrite (ls_tgt_under σ A R ρ R' q0 HP HR Hρ Hr).
    pose proof (PathOf_pre (pos_path ρ) DD τR τR' HTA q0) as Hpre.
    destruct (A !! R) as [[|f]|] eqn:EA.
    - by case_decide.
    - rewrite HΘ. simpl. case_decide as H1; case_decide as H2; try tauto; try done.
      destruct (f q0) as [La|]; simpl; [|done]. do 2 f_equal. rewrite (ls_loc_under σ R ρ La q0 Hρ). by rewrite Hr.
    - by case_decide.
  Qed.

  (** Beneath no target prefix: the region's own observation if it holds
      a family; nothing otherwise, also where it was unstarted. *)
  Theorem ls_aenv_observe_off A R' q :
    R' ∉ ls_dregions σ → R' ∈ ls_tregions σ →
    (∀ R ρ, R ∈ ls_dregions σ → ls_pos σ R = Some ρ → pos_region ρ = R' → ¬ pos_path ρ `prefix_of` q) →
    observe DD Θ (ls_aenv σ A) R' q = match A !! R' with Some (Started _) => observe DD Θ A R' q | _ => None end.
  Proof.
    intros H1 H2 Hoff. unfold observe. rewrite (ls_aenv_target σ A R' H1 H2), (ls_tgt_off σ A R' q Hoff).
    destruct (A !! R') as [[|g]|]; destruct (Θ !! R'); simpl; try done; by case_decide.
  Qed.
End observe.
