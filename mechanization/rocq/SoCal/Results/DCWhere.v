(** * T-DataConstructor's where-clause, read as agreement outside the destination's family

    The -dc proof's paragraph "The static output sets" and its use in
    "Output allocation well-formedness" and "Output store well-formedness":
    the Rocq counterpart of Lean's [InFam] and [dc_where]
    ([Results/DCSetup.lean]) and [InFam.typed] ([Results/DCAlloc.lean]).
    Every fact is read off one [Rule_Data] instance at the input [Γ;Σ;C],
    [A;N;U] and the outputs [A';N';U'], through [dc_N'], [dc_U'] and
    [dc_A'] ([SoCal.Results.DCStep]) — the rule's three pending
    subtractions, its consumed set and its descendant override, never a
    simplified update.

    Two families are kept apart.
    - [DCFam ρ q], the positional family (Lean's [InFam]): [q] in [ρ]'s
      region with [ρ]'s path a prefix of [q]'s. The where-clause's sets are
      read against it.
    - The override's own set, [Desc(τ_R, π)] ([DescAt]): the typed
      descendants, [π ++ π_c] with [π_c] a path of [τ = typeAt(τ_R, π)].
      Inside the positional family a position with an observation is a
      typed one ([dcw_fam_typed], [dcw_fam_obs]): the suffix's validity is
      derived before anything is read at that path. A positional-family
      position whose suffix is not a path of [τ] has no observation in
      either environment ([dcw_fam_untyped]).

    Exports.
    - [DCFam] (decidable), [DCFam_self], [DCFam_extend], [DCFam_inv].
    - Sets: [dcw_N_sub] ([N' ⊆ N]); [dcw_N_out], [dcw_U_out] (agreement
      outside the family); [dcw_U_cases] ([U' ⊆ U ∪ {l}]).
    - The environment: [dcw_A] (the destination's region started in [A]
      and [A'], [A']'s family pointwise [fam_desc τ_R π L F]: [L] on
      [Desc], [F] elsewhere in the same region — the override is not a
      whole-region replacement; every other region related by
      [AStateEq]); [dcw_unstarted], [dcw_dom], [dcw_dest_started],
      [dcw_sort].
    - Observations, as equivalences at every [o], so definedness agrees
      too: [dcw_obs_out_desc] (outside [Desc]), [dcw_obs_out] (outside the
      positional family), [dcw_observe_out] (the same as an equation of the
      computed [option Obs]: both undefined, or both defined and equal);
      inside, [dcw_obs_in] ([L^{ρ.π'}] at every path [π'] of [τ]),
      [dcw_fam_obs] and [dcw_fam_untyped].

    Nothing here reads the store, [M] or a derivation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Decide Typing Alloc Results.Alloc StoreWF Results.StoreWF Results.ChainWalk Results.DCStep.

(** ** The positional family *)

Definition DCFam (ρ q : Pos) : Prop := pos_region q = pos_region ρ ∧ pos_path ρ `prefix_of` pos_path q.

Global Instance DCFam_dec ρ q : Decision (DCFam ρ q).
Proof. unfold DCFam. apply _. Defined.

Lemma DCFam_extend ρ π' : DCFam ρ (pos_extend ρ π').
Proof. split; [done|]. by exists π'. Qed.

Lemma DCFam_self ρ : DCFam ρ ρ.
Proof. rewrite <-(pos_extend_nil ρ) at 2. apply DCFam_extend. Qed.

Lemma DCFam_inv ρ q : DCFam ρ q → ∃ π', q = pos_extend ρ π'.
Proof.
  destruct q as [R π]. intros [HR [π' Hp]]. simpl in *. exists π'. unfold pos_extend. by rewrite <-HR, <-Hp.
Qed.

Lemma DCFam_loc ρ a : DCFam ρ (loc_pos (MkLoc a ρ)).
Proof. apply DCFam_self. Qed.

Section dcw.
  Context {DD : Decls}.
  Context {τs : list Ty} {Ls Ls' : list Atom} {Θ : Theta} {Γ : TEnv} {Σ : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {K : Con} {l : Loc} {vs : list Val} {t : LTy} {A' : AEnv} {N' U' : LocSet}.
  Context (Hr : Rule_Data DD τs Ls Ls'
    (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U'))).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).

  (** ** The pending and consumable sets *)

  Lemma dcw_N_sub x : x ∈ N' → x ∈ N.
  Proof. exact (dc_N'_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr x). Qed.

  (** Every location [N'] subtracts stands at [ρ] or below it. *)
  Lemma dcw_N_out x : ¬ DCFam ρ (loc_pos x) → x ∈ N' ↔ x ∈ N.
  Proof.
    intros Hx. rewrite (dc_N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr x). split; [by intros [? _]|].
    intros HxN. split_and!; [done| | |].
    - intros ->. apply Hx, DCFam_self.
    - intros a _ ->. apply Hx, DCFam_self.
    - intros (K' & j' & π' & _ & _ & ->). apply Hx, DCFam_extend.
  Qed.

  (** Every location [U'] removes ([K_J]) or adjoins ([l]) stands at [ρ]
      or at one of its factored positions. *)
  Lemma dcw_U_out x : ¬ DCFam ρ (loc_pos x) → x ∈ U' ↔ x ∈ U.
  Proof.
    intros Hx. rewrite (dc_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr x). split.
    - intros [[? _]| ->]; [done|]. by destruct (Hx (DCFam_self _)).
    - intros HxU. left. split; [done|]. intros [(jj & _ & _ & ->)|(a & _ & ->)].
      + apply Hx, DCFam_extend.
      + apply Hx, DCFam_self.
  Qed.

  Lemma dcw_U_cases x : x ∈ U' → x = l ∨ x ∈ U.
  Proof. intros [[? _]| ->]%(dc_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr x); [by right|by left]. Qed.

  (** ** The allocation environment *)

  Lemma dcw_tyat : TyAt DD Θ ρ τ.
  Proof. apply (dc_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr). Qed.

  (** The descendant-set update at the destination's region: [A] and [A']
      started there, [A']'s family [L] on [Desc(τ_R, π)] and [F] elsewhere
      in the region; every other region related by [AStateEq]. *)
  Lemma dcw_A :
    ∃ τR F F', Θ !! pos_region ρ = Some τR ∧ PathOf DD τR (pos_path ρ) ∧
      A !! pos_region ρ = Some (Started F) ∧ A' !! pos_region ρ = Some (Started F') ∧
      FamEq F' (fam_desc DD τR (pos_path ρ) L F) ∧
      (∀ π'', Desc DD τR (pos_path ρ) π'' → F' π'' = Some L) ∧
      (∀ π'', ¬ Desc DD τR (pos_path ρ) π'' → F' π'' = F π'') ∧
      (∀ R', R' ≠ pos_region ρ → opt_rel AStateEq (A !! R') (A' !! R')) ∧
      AEnvEq (<[pos_region ρ := Started (fam_desc DD τR (pos_path ρ) L F)]> A) A'.
  Proof.
    pose proof (dc_A' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as HA.
    destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) as [A0|] eqn:E; [|done]. simpl in HA.
    apply a_desc_Some in E as (τR & F & HΘ & Hp & HF & ->).
    pose proof (HA (pos_region ρ)) as HR. rewrite lookup_insert in HR.
    destruct (A' !! pos_region ρ) as [[|F']|] eqn:HF'; cbn [opt_rel AStateEq] in HR; try done.
    exists τR, F, F'. split_and!; [done|done|done|done| | | | |done].
    - intros π''. symmetry. apply (HR π'').
    - intros π'' Hd. rewrite <-(HR π''). by apply fam_desc_in.
    - intros π'' Hd. rewrite <-(HR π''). by apply fam_desc_out.
    - intros R' Hne. specialize (HA R'). by rewrite lookup_insert_ne in HA by done.
  Qed.

  Lemma dcw_dest_started : ∃ F F', A !! pos_region ρ = Some (Started F) ∧ A' !! pos_region ρ = Some (Started F').
  Proof. destruct dcw_A as (τR & F & F' & _ & _ & HF & HF' & _). eauto. Qed.

  (** [A'(R) = φ] exactly where [A(R) = φ]: never at the destination's
      region, which is started in both. *)
  Lemma dcw_unstarted R' : A' !! R' = Some Unstarted ↔ A !! R' = Some Unstarted.
  Proof.
    destruct dcw_A as (τR & F & F' & _ & _ & HF & HF' & _ & _ & _ & Hother & _).
    destruct (decide (R' = pos_region ρ)) as [->|Hne]; [by rewrite HF, HF'|].
    specialize (Hother R' Hne). destruct (A !! R') as [[|f]|], (A' !! R') as [[|g]|]; simpl in Hother; done.
  Qed.

  Lemma dcw_dom R' : is_Some (A' !! R') ↔ is_Some (A !! R').
  Proof.
    destruct dcw_A as (τR & F & F' & _ & _ & HF & HF' & _ & _ & _ & Hother & _).
    destruct (decide (R' = pos_region ρ)) as [->|Hne]; [rewrite HF, HF'; split; eauto|].
    specialize (Hother R' Hne). destruct (A !! R') as [[|f]|], (A' !! R') as [[|g]|]; simpl in Hother; try done;
      split; eauto.
  Qed.

  Lemma dcw_sort : AOfSort DD Θ A → AOfSort DD Θ A'.
  Proof.
    intros Hs. pose proof (dc_A' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as HA.
    destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) as [A0|] eqn:E; [|done]. simpl in HA.
    eapply AOfSort_eq; [exact HA|]. by eapply AOfSort_desc.
  Qed.

  (** ** Observations *)

  Lemma dcw_obs_out_desc R' π'' o :
    ¬ (R' = pos_region ρ ∧ DescAt DD Θ ρ π'') → Observe DD Θ A' R' π'' o ↔ Observe DD Θ A R' π'' o.
  Proof.
    intros Hn. pose proof (dc_A' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as HA.
    destruct (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) as [A0|] eqn:E; [|done]. simpl in HA.
    rewrite <-(Observe_proper A0 A' R' π'' o HA).
    destruct (decide (R' = pos_region ρ)) as [->|Hne].
    - apply (a_desc_observe_out _ _ _ _ _ _ _ E). intros Hd. apply Hn. split; [done|].
      pose proof E as (τR & _ & HΘ & _)%a_desc_Some. exists τR. split; [done|]. by rewrite HΘ in Hd.
    - by apply (a_desc_other _ _ _ _ _ _ _ _ E).
  Qed.

  Lemma DescAt_DCFam π'' : DescAt DD Θ ρ π'' → DCFam ρ (MkPos (pos_region ρ) π'').
  Proof. intros (τR & _ & τ0 & πc & _ & _ & ->). split; [done|]. by exists πc. Qed.

  (** Outside the positional family, [A'] observes exactly as [A]: the
      same observation where one is defined, and none where none is. *)
  Lemma dcw_obs_out R' π'' o : ¬ DCFam ρ (MkPos R' π'') → Observe DD Θ A' R' π'' o ↔ Observe DD Θ A R' π'' o.
  Proof. intros Hn. apply dcw_obs_out_desc. intros [-> Hd]. by apply Hn, DescAt_DCFam. Qed.

  (** The same as an equation of optional observations: [A'(R.π)] and
      [A(R.π)] are both undefined or both defined and equal. *)
  Lemma dcw_observe_out R' π'' : ¬ DCFam ρ (MkPos R' π'') → observe DD Θ A' R' π'' = observe DD Θ A R' π''.
  Proof.
    intros Hn. destruct (observe DD Θ A R' π'') as [o|] eqn:E.
    - apply observe_spec, (dcw_obs_out R' π'' o Hn), observe_spec, E.
    - apply observe_None. intros o Ho. apply (dcw_obs_out R' π'' o Hn) in Ho.
      by apply (proj1 (observe_None _ _ _) E o).
  Qed.

  (** Inside the family, at a position of [Θ]'s region type: the suffix is
      a path of [τ], and every type the position carries is the suffix's
      type in [τ]. *)
  Lemma dcw_fam_typed q τR : DCFam ρ q → Θ !! pos_region q = Some τR → PathOf DD τR (pos_path q) →
    ∃ π', q = pos_extend ρ π' ∧ PathOf DD τ π' ∧ ∀ τ', TyAt DD Θ q τ' → TypeAt DD τ π' τ'.
  Proof.
    intros Hq HΘ Hp. destruct (DCFam_inv _ _ Hq) as [π' ->]. exists π'. split; [done|].
    destruct dcw_tyat as (τR0 & HΘ0 & Hτ). simpl in HΘ, Hp. rewrite HΘ0 in HΘ. injection HΘ as <-.
    split.
    - apply PathOf_app_inv in Hp as (τ0 & H0 & H1). by rewrite (TypeAt_functional _ _ _ _ Hτ H0).
    - intros τ' (τR1 & HΘ1 & Hτ'). simpl in HΘ1, Hτ'. rewrite HΘ0 in HΘ1. injection HΘ1 as <-.
      apply TypeAt_app_inv in Hτ' as (τ0 & H0 & H1). by rewrite (TypeAt_functional _ _ _ _ Hτ H0).
  Qed.

  (** An observation in the family, in either environment, is at a typed
      descendant. *)
  Lemma dcw_fam_obs AA R' π'' o : DCFam ρ (MkPos R' π'') → Observe DD Θ AA R' π'' o →
    ∃ π', MkPos R' π'' = pos_extend ρ π' ∧ PathOf DD τ π' ∧ ∀ τ', TyAt DD Θ (MkPos R' π'') τ' → TypeAt DD τ π' τ'.
  Proof. intros Hq (τR & HΘ & Hp & _). by apply (dcw_fam_typed (MkPos R' π'') τR). Qed.

  Lemma dcw_fam_untyped π' o : ¬ PathOf DD τ π' →
    ¬ Observe DD Θ A' (pos_region ρ) (pos_path ρ ++ π') o ∧ ¬ Observe DD Θ A (pos_region ρ) (pos_path ρ ++ π') o.
  Proof.
    intros Hn. split; intros Ho; (destruct (dcw_fam_obs _ _ _ _ (DCFam_extend ρ π') Ho) as (π1 & Heq & Hp1 & _));
      unfold pos_extend in Heq; injection Heq as Heq; apply app_inv_head in Heq; subst; done.
  Qed.

  (** The override at every typed descendant. *)
  Lemma dcw_obs_in π' : PathOf DD τ π' →
    ObsAt DD Θ A' (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))).
  Proof.
    intros Hp. destruct dcw_A as (τR & F & F' & HΘ & HpR & _ & HF' & _ & Hin & _).
    destruct dcw_tyat as (τR0 & HΘ0 & Hτ). rewrite HΘ0 in HΘ. injection HΘ as ->.
    exists τR. split_and!; [done| |].
    - simpl. by eapply PathOf_app.
    - right. exists F', L. split_and!; [done| |done]. apply Hin. by exists τ, π'.
  Qed.
End dcw.
