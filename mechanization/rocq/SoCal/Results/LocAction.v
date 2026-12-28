(** * Laws of the single-root location substitution

    - Agreement: the existing [ls_loc] at [sl_sigma] is [sl_loc]
      ([lsl_sl]), and [sl_sigma] is well formed.
    - Positions: [σ] carries residual paths ([sl_pos_extend]) and is
      injective on positions off [R'] ([sl_pos_inj]). Locations: injective
      on supported locations ([Sp]: off [R'], and not [L'] at [R] unless
      [L' = L]) ([sl_loc_inj]). No global injectivity is claimed:
      [ex_collision] in the examples shows two locations [σ] identifies.
    - Types, at type agreement [typeAt(τ_{R'}, π') = τ_R]: the type at a
      position and at its image agree ([TyAt_sl]); paths, descendant sets
      correspond ([PathsAt_sl], [DescAt_sl_R]).
    - Families: the image observes [a_R] of the source family beneath the
      prefix ([sl_tgt_prefix]) and nothing outside it ([sl_tgt_off]);
      observation is preserved and reflected on the image ([ObsAt_sl],
      [ObsAt_sl_refl]). The domains of observation differ: the image has
      none outside the embedded subtree ([Observe_sl_off]).
    - Allocation updates commute with the move ([a_desc_sl_R],
      [a_point_sl_R], and at other regions).
    - Sets, constraints, chains and freshness: transported where the
      supported locations make [σ] injective. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Names Results.Names Envs Results.Envs Deriv
  Typing Results.Typing Chains Subst Results.Subst KeyImage Results.KeyImage Decide Coherent Results.Coherent
  Results.OutputAtoms LocAction.

Lemma strip_prefix_app p q : strip_prefix p (p ++ q) = Some q.
Proof. induction p as [|κ p IH]; simpl; [done|]. by rewrite decide_True. Qed.

Lemma strip_prefix_Some p q q0 : strip_prefix p q = Some q0 → q = p ++ q0.
Proof.
  revert q. induction p as [|κ p IH]; intros q; simpl; [by intros [= ->]|].
  destruct q as [|κ' q]; [done|]. case_decide; [|done]. subst. intros H. by rewrite (IH q H).
Qed.

Section one.
  Context (L : Atom) (R : Region) (L' : Atom) (R' : Region) (π' : Path).

  Notation σ := (sl_sigma L R L' R' π').
  Notation lsl := (ls_loc σ).
  Notation sa := (sl_atom L R L').
  Notation sp := (sl_pos R R' π').
  Notation sloc := (sl_loc L R L' R' π').

  (** ** Agreement with the existing implementation *)

  Lemma sl_sigma_wf : LSWF σ.
  Proof.
    split_and!; [done|repeat constructor; set_solver| |];
      intros [|[]] [|[]] ri rk ti tk; simpl; try done; by intros [= <-] [= <-] [= <-] [= <-].
  Qed.

  Lemma lsl_sl l : lsl l = sloc l.
  Proof.
    destruct l as [a [R0 π]]. unfold ls_loc, ls_pos, ls_atom, ls_pairs, sl_loc, sl_atom, sl_pos. simpl.
    destruct (decide (R0 = R)) as [->|Hne].
    - rewrite filter_cons_True by done. simpl.
      destruct (decide (a = L)) as [->|Ha].
      + rewrite filter_cons_True by done. simpl. by rewrite decide_True.
      + rewrite filter_cons_False by (simpl; congruence). simpl. rewrite decide_False by (intros [_ ?]; congruence).
        done.
    - rewrite filter_cons_False by (simpl; congruence). simpl. rewrite decide_False by (intros [? _]; congruence).
      done.
  Qed.

  (** ** Positions and locations *)

  Lemma sp_R π : sp (MkPos R π) = MkPos R' (π' ++ π).
  Proof. unfold sl_pos. simpl. by rewrite decide_True. Qed.

  Lemma sp_other ρ : pos_region ρ ≠ R → sp ρ = ρ.
  Proof. intros H. unfold sl_pos. by rewrite decide_False. Qed.

  Lemma sp_extend ρ π : sp (pos_extend ρ π) = pos_extend (sp ρ) π.
  Proof. destruct ρ as [R0 π0]. unfold sl_pos, pos_extend. simpl. case_decide; simpl; [by rewrite app_assoc|done]. Qed.

  Lemma sp_region ρ : pos_region (sp ρ) = if decide (pos_region ρ = R) then R' else pos_region ρ.
  Proof. unfold sl_pos. by case_decide. Qed.

  Lemma sa_other R0 a : R0 ≠ R → sa R0 a = a.
  Proof. intros H. unfold sl_atom. rewrite decide_False; [done|]. by intros [? _]. Qed.

  Lemma sa_R a : sa R a = if decide (a = L) then L' else a.
  Proof. unfold sl_atom. repeat case_decide; naive_solver. Qed.

  Lemma sloc_MkLoc a ρ : sloc (MkLoc a ρ) = MkLoc (sa (pos_region ρ) a) (sp ρ).
  Proof. done. Qed.

  Lemma lsl_MkLoc a ρ : lsl (MkLoc a ρ) = MkLoc (sa (pos_region ρ) a) (sp ρ).
  Proof. apply lsl_sl. Qed.

  Lemma lsl_pos l : loc_pos (lsl l) = sp (loc_pos l).
  Proof. by rewrite lsl_sl. Qed.

  Lemma lsl_atom l : loc_atom (lsl l) = sa (pos_region (loc_pos l)) (loc_atom l).
  Proof. by rewrite lsl_sl. Qed.

  Lemma lsl_other l : pos_region (loc_pos l) ≠ R → lsl l = l.
  Proof. intros H. rewrite lsl_sl. destruct l as [a ρ]. unfold sl_loc. simpl. by rewrite sa_other, sp_other. Qed.

  (** At a location's own position, extended: the same atom map. *)
  Lemma lsl_extend a ρ π : lsl (MkLoc a (pos_extend ρ π)) = MkLoc (sa (pos_region ρ) a) (pos_extend (sp ρ) π).
  Proof. rewrite lsl_MkLoc, sp_extend. done. Qed.

  (** A location is supported when it is off [R'] and is not [L'] at [R],
      unless [L' = L]. *)
  Definition Sp (l : Loc) : Prop :=
    pos_region (loc_pos l) ≠ R' ∧ (pos_region (loc_pos l) = R → loc_atom l = L' → L' = L).

  Context (HRR : R ≠ R').

  Lemma sp_inj ρ1 ρ2 : pos_region ρ1 ≠ R' → pos_region ρ2 ≠ R' → sp ρ1 = sp ρ2 → ρ1 = ρ2.
  Proof.
    destruct ρ1 as [R1 π1], ρ2 as [R2 π2]. unfold sl_pos. simpl. intros H1 H2 Heq.
    repeat case_decide; simpl in *; inversion Heq; subst; try done. f_equal. by eapply app_inv_head.
  Qed.

  Lemma sa_inj_R a1 a2 : (a1 = L' → L' = L) → (a2 = L' → L' = L) → sa R a1 = sa R a2 → a1 = a2.
  Proof. rewrite !sa_R. intros H1 H2. repeat case_decide; subst; naive_solver. Qed.

  Lemma lsl_inj l1 l2 : Sp l1 → Sp l2 → lsl l1 = lsl l2 → l1 = l2.
  Proof.
    rewrite !lsl_sl. destruct l1 as [a1 ρ1], l2 as [a2 ρ2]. unfold Sp, sl_loc. simpl. intros [H1 H1'] [H2 H2'] [= Ha Hp].
    assert (ρ1 = ρ2) as <- by by apply sp_inj. f_equal. destruct (decide (pos_region ρ1 = R)) as [He|He].
    - rewrite He in Ha. apply sa_inj_R; [by apply H1'|by apply H2'|done].
    - by rewrite !sa_other in Ha.
  Qed.

  (** ** Location sets *)

  Lemma sl_locset_elem X x : x ∈ X → lsl x ∈ sl_locset L R L' R' π' X.
  Proof. intros H. unfold sl_locset. by apply elem_of_map_2. Qed.

  Lemma sl_locset_inv X y : y ∈ sl_locset L R L' R' π' X → ∃ x, y = lsl x ∧ x ∈ X.
  Proof. unfold sl_locset. intros (x & -> & Hx)%elem_of_map. by exists x. Qed.

  Lemma sl_locset_iff X x : (∀ y, y ∈ X → Sp y) → Sp x → lsl x ∈ sl_locset L R L' R' π' X ↔ x ∈ X.
  Proof.
    intros HX Hx. split; [|apply sl_locset_elem]. intros (y & Hy & Hin)%sl_locset_inv.
    assert (x = y) as -> by (apply lsl_inj; [done|by apply HX|done]). done.
  Qed.

  Lemma sl_locset_union X Y : sl_locset L R L' R' π' (X ∪ Y) = sl_locset L R L' R' π' X ∪ sl_locset L R L' R' π' Y.
  Proof. unfold sl_locset. apply set_map_union_L. Qed.

  Lemma sl_locset_singleton l : sl_locset L R L' R' π' {[l]} = {[lsl l]}.
  Proof. unfold sl_locset. apply set_map_singleton_L. Qed.

  Lemma sl_locset_empty : sl_locset L R L' R' π' ∅ = ∅.
  Proof. unfold sl_locset. apply set_map_empty. Qed.

  (** Region masking at a region neither [R] nor [R']. *)
  Lemma lsl_region_ne l R0 : R0 ≠ R → R0 ≠ R' → pos_region (loc_pos (lsl l)) ≠ R0 ↔ pos_region (loc_pos l) ≠ R0.
  Proof. intros H1 H2. rewrite lsl_pos, sp_region. case_decide; split; congruence. Qed.

  Lemma sl_locset_filter X R0 : R0 ≠ R → R0 ≠ R' →
    sl_locset L R L' R' π' (filter (λ x, pos_region (loc_pos x) ≠ R0) X) =
    filter (λ x, pos_region (loc_pos x) ≠ R0) (sl_locset L R L' R' π' X).
  Proof.
    intros H1 H2. apply set_eq. intros y. rewrite elem_of_filter. split.
    - intros (x & -> & (Hx & HxX)%elem_of_filter)%sl_locset_inv. split; [by apply lsl_region_ne|by apply sl_locset_elem].
    - intros [Hy (x & -> & Hx)%sl_locset_inv]. apply sl_locset_elem, elem_of_filter. split; [|done].
      by apply (lsl_region_ne x R0).
  Qed.

  (** ** Families: the general laws *)

  Notation slA := (sl_aenv L R L' R' π').
  Notation stg := (sl_tgt L R L' R' π').

  Lemma slA_R' A : slA A !! R' = Some (Started (stg A)).
  Proof. unfold sl_aenv. apply lookup_insert. Qed.

  Lemma slA_R A : slA A !! R = None.
  Proof. unfold sl_aenv. rewrite lookup_insert_ne by done. apply lookup_delete. Qed.

  Lemma slA_other A R0 : R0 ≠ R → R0 ≠ R' → slA A !! R0 = A !! R0.
  Proof. intros H1 H2. unfold sl_aenv. rewrite lookup_insert_ne by done. by rewrite lookup_delete_ne. Qed.

  Lemma stg_prefix A f q : A !! R = Some (Started f) → stg A (π' ++ q) = sa R <$> f q.
  Proof. intros HA. unfold sl_tgt. by rewrite strip_prefix_app, HA. Qed.

  (** Outside the embedded paths the family at [R'] is [A]'s own one
      there, and nothing when [A] has no family at [R']. *)
  Lemma stg_off A q : A !! R' = None → strip_prefix π' q = None → stg A q = None.
  Proof. intros HA Hq. unfold sl_tgt. by rewrite Hq, HA. Qed.

  Lemma stg_proper A1 A2 : AEnvEq A1 A2 → FamEq (stg A1) (stg A2).
  Proof.
    intros H q. unfold sl_tgt. pose proof (H R) as H1. pose proof (H R') as H2.
    destruct (strip_prefix π' q).
    - destruct (A1 !! R) as [[|f1]|], (A2 !! R) as [[|f2]|]; simpl in H1; try done. by rewrite H1.
    - destruct (A1 !! R') as [[|f1]|], (A2 !! R') as [[|f2]|]; simpl in H2; try done.
  Qed.

  Lemma sl_aenv_proper A1 A2 : AEnvEq A1 A2 → AEnvEq (slA A1) (slA A2).
  Proof.
    intros H. unfold sl_aenv. apply AEnvEq_insert; [by apply AEnvEq_delete|]. simpl. by apply stg_proper.
  Qed.

  Lemma stg_insert_other A R0 s : R0 ≠ R → R0 ≠ R' → stg (<[R0 := s]> A) = stg A.
  Proof.
    intros H1 H2. unfold sl_tgt. by rewrite !lookup_insert_ne by done.
  Qed.

  Lemma sl_aenv_insert_other A R0 s : R0 ≠ R → R0 ≠ R' → slA (<[R0 := s]> A) = <[R0 := s]> (slA A).
  Proof.
    intros H1 H2. unfold sl_aenv. rewrite stg_insert_other by done.
    rewrite delete_insert_ne by done. by rewrite insert_commute by done.
  Qed.

  Lemma sl_aenv_delete_other A R0 : R0 ≠ R → R0 ≠ R' → slA (delete R0 A) = delete R0 (slA A).
  Proof.
    intros H1 H2. unfold sl_aenv. assert (Hs : stg (delete R0 A) = stg A).
    { unfold sl_tgt. by rewrite !lookup_delete_ne by done. }
    rewrite Hs. rewrite delete_insert_ne by done. by rewrite delete_commute.
  Qed.

  (** ** Types, at type agreement *)

  Section types.
    Context (DD : Decls) (Θ : Theta) (τR τR' : Ty).
    Context (HΘR : Θ !! R = Some τR) (HΘR' : Θ !! R' = Some τR') (HTA : TypeAt DD τR' π' τR).

    Lemma TypeAt_pre π τ : TypeAt DD τR' (π' ++ π) τ ↔ TypeAt DD τR π τ.
    Proof.
      split; [|intros H; by eapply TypeAt_app].
      intros (τ0 & H0 & H1)%TypeAt_app_inv. by rewrite (TypeAt_functional _ _ _ _ H0 HTA) in H1.
    Qed.

    Lemma PathOf_pre π : PathOf DD τR' (π' ++ π) ↔ PathOf DD τR π.
    Proof.
      split; [|intros H; by eapply PathOf_app].
      intros (τ0 & H0 & H1)%PathOf_app_inv. by rewrite (TypeAt_functional _ _ _ _ H0 HTA) in H1.
    Qed.

    Lemma Desc_pre π q : Desc DD τR' (π' ++ π) (π' ++ q) ↔ Desc DD τR π q.
    Proof.
      unfold Desc. split.
      - intros (τ & πc & Ht & Hp & Hq). rewrite <-app_assoc in Hq. apply app_inv_head in Hq as ->.
        exists τ, πc. split_and!; [by apply TypeAt_pre|done|done].
      - intros (τ & πc & Ht & Hp & ->). exists τ, πc. split_and!; [by apply TypeAt_pre|done|by rewrite app_assoc].
    Qed.

    Lemma Desc_pre_off π q : Desc DD τR' (π' ++ π) q → strip_prefix π' q = Some (π ++ drop (length (π' ++ π)) q).
    Proof.
      intros (τ & πc & _ & _ & ->). rewrite <-app_assoc, strip_prefix_app. f_equal.
      by rewrite app_assoc, drop_app_length.
    Qed.

    Lemma TyAt_sl ρ τ : TyAt DD Θ (sp ρ) τ ↔ TyAt DD Θ ρ τ.
    Proof.
      destruct ρ as [R0 π]. destruct (decide (R0 = R)) as [->|Hne]; [|by rewrite sp_other].
      rewrite sp_R. unfold TyAt. simpl. rewrite HΘR, HΘR'. split.
      - intros (? & [= <-] & H). exists τR. split; [done|]. by apply TypeAt_pre.
      - intros (? & [= <-] & H). exists τR'. split; [done|]. by apply TypeAt_pre.
    Qed.

    Lemma PathsAt_sl ρ πc : PathsAt DD Θ (sp ρ) πc ↔ PathsAt DD Θ ρ πc.
    Proof. unfold PathsAt. by setoid_rewrite TyAt_sl. Qed.

    (** The descendant sets: those of [ρ]'s image are the images of [ρ]'s. *)
    Lemma DescAt_sl ρ q : DescAt DD Θ (sp ρ) q ↔ ∃ q0, MkPos (pos_region (sp ρ)) q = sp (MkPos (pos_region ρ) q0) ∧
      DescAt DD Θ ρ q0.
    Proof.
      destruct ρ as [R0 π]. destruct (decide (R0 = R)) as [->|Hne].
      - rewrite sp_R. unfold DescAt. simpl. rewrite HΘR, HΘR'. split.
        + intros (? & [= <-] & Hd). pose proof (Desc_pre_off π q Hd) as Hs. apply strip_prefix_Some in Hs.
          set (q0 := π ++ drop (length (π' ++ π)) q) in *. exists q0. rewrite sp_R. split; [by rewrite Hs|].
          exists τR. split; [done|]. apply Desc_pre. by rewrite <-Hs.
        + intros (q0 & Hq & ? & [= <-] & Hd). rewrite sp_R in Hq. injection Hq as ->. exists τR'.
          split; [done|]. by apply Desc_pre.
      - assert (Hs : ∀ q0, sp (MkPos R0 q0) = MkPos R0 q0) by (intros; by apply sp_other).
        setoid_rewrite Hs. simpl. split; [intros H; by exists q|]. by intros (q0 & [= ->] & H).
    Qed.

    (** ** Observations at the image *)

    Definition sl_obs (o : Obs) : Obs := match o with OPhi => OPhi | OLoc l => OLoc (lsl l) end.

    Section obs.
      Context (A : AEnv) (f : Family) (HA : A !! R = Some (Started f)) (HA' : A !! R' = None).

      (** Preservation: an observation at a position off [R'] is an
          observation at its image. *)
      Lemma ObsAt_sl ρ o : pos_region ρ ≠ R' → ObsAt DD Θ A ρ o → ObsAt DD Θ (slA A) (sp ρ) (sl_obs o).
      Proof.
        destruct ρ as [R0 π]. unfold ObsAt, Observe. simpl. intros HR0 (τ0 & Hτ & Hp & Ho).
        destruct (decide (R0 = R)) as [->|Hne].
        - rewrite sp_R. simpl. rewrite HΘR in Hτ. injection Hτ as <-. exists τR'. split_and!; [done|by apply PathOf_pre|].
          destruct Ho as [[Hu _]|(f0 & L1 & Hf & Hf0 & ->)]; [congruence|]. rewrite HA in Hf. injection Hf as <-.
          right. exists (stg A), (sa R L1). split_and!; [apply slA_R'|by rewrite stg_prefix with (f := f), Hf0|].
          simpl. by rewrite lsl_MkLoc, sp_R.
        - rewrite sp_other by done. simpl. exists τ0. split_and!; [done|done|]. rewrite slA_other by done.
          destruct Ho as [[Hu ->]|(f0 & L1 & Hf & Hf0 & ->)]; [by left|]. right. exists f0, L1. split_and!; [done|done|].
          simpl. by rewrite lsl_other.
      Qed.

      (** Reflection: an observation at the image of a position off [R']
          is the image of an observation there. *)
      Lemma ObsAt_sl_refl ρ o' : pos_region ρ ≠ R' → ObsAt DD Θ (slA A) (sp ρ) o' → ∃ o, o' = sl_obs o ∧ ObsAt DD Θ A ρ o.
      Proof.
        destruct ρ as [R0 π]. unfold ObsAt, Observe. simpl. intros HR0. destruct (decide (R0 = R)) as [->|Hne].
        - rewrite sp_R. simpl. rewrite HΘR'. intros (? & [= <-] & Hp & Ho). rewrite slA_R' in Ho.
          destruct Ho as [[[=] _]|(g & L2 & [= <-] & Hg & ->)]. rewrite stg_prefix with (f := f) in Hg by done.
          destruct (f π) as [L1|] eqn:Hf; [|done]. injection Hg as <-.
          exists (OLoc (MkLoc L1 (MkPos R π))). split; [simpl; by rewrite lsl_MkLoc, sp_R|].
          exists τR. split_and!; [done|by apply PathOf_pre|]. right. by exists f, L1.
        - rewrite sp_other by done. simpl. rewrite slA_other by done. intros (τ0 & Hτ & Hp & Ho).
          destruct Ho as [[Hu ->]|(f0 & L1 & Hf & Hf0 & ->)].
          + exists OPhi. split; [done|]. exists τ0. split_and!; [done|done|by left].
          + exists (OLoc (MkLoc L1 (MkPos R0 π))). split; [simpl; by rewrite lsl_other|].
            exists τ0. split_and!; [done|done|]. right. by exists f0, L1.
      Qed.

      (** The domains differ: the image observes nothing at [R'] outside the
          embedded subtree. *)
      Lemma Observe_sl_off q o : strip_prefix π' q = None → ¬ Observe DD Θ (slA A) R' q o.
      Proof.
        intros Hq (τ0 & _ & _ & Ho). rewrite slA_R' in Ho.
        destruct Ho as [[[=] _]|(g & L2 & [= <-] & Hg & _)]. by rewrite stg_off in Hg.
      Qed.

      (** ** The updates at [R] *)

      Lemma a_desc_sl_R π L0 A1 :
        opt_rel AEnvEq (a_desc DD Θ A R π L0) (Some A1) →
        opt_rel AEnvEq (a_desc DD Θ (slA A) R' (π' ++ π) (sa R L0)) (Some (slA A1)).
      Proof.
        destruct (a_desc DD Θ A R π L0) as [A0|] eqn:E; [|done]. simpl. intros H01.
        apply a_desc_Some in E as (τ0 & f0 & Hτ & Hp & Hf & ->). rewrite HΘR in Hτ. injection Hτ as <-.
        rewrite HA in Hf. injection Hf as <-.
        assert (Hd : a_desc DD Θ (slA A) R' (π' ++ π) (sa R L0) =
                     Some (<[R' := Started (fam_desc DD τR' (π' ++ π) (sa R L0) (stg A))]> (slA A))).
        { apply a_desc_Some. exists τR', (stg A). split_and!; [done|by apply PathOf_pre|apply slA_R'|done]. }
        rewrite Hd. simpl. etransitivity; [|by apply sl_aenv_proper]. unfold sl_aenv.
        rewrite insert_insert. rewrite delete_insert_delete. apply AEnvEq_insert; [done|]. simpl. intros q.
        unfold sl_tgt at 2. rewrite lookup_insert, lookup_insert_ne by done.
        destruct (strip_prefix π' q) as [q0|] eqn:Hq.
        - apply strip_prefix_Some in Hq as ->. unfold fam_desc. destruct (decide (Desc DD τR π q0)) as [Hd0|Hd0].
          + by rewrite decide_True by (by apply Desc_pre).
          + rewrite decide_False by (by rewrite Desc_pre). by rewrite stg_prefix with (f := f).
        - unfold fam_desc. rewrite decide_False; [rewrite stg_off by done; by rewrite HA'|].
          intros Hd0. apply Desc_pre_off in Hd0. congruence.
      Qed.

      Lemma a_point_sl_R π L0 A1 :
        opt_rel AEnvEq (a_point DD Θ A R π L0) (Some A1) →
        opt_rel AEnvEq (a_point DD Θ (slA A) R' (π' ++ π) (sa R L0)) (Some (slA A1)).
      Proof.
        destruct (a_point DD Θ A R π L0) as [A0|] eqn:E; [|done]. simpl. intros H01.
        apply a_point_Some in E as (τ0 & f0 & Hτ & Hp & Hf & ->). rewrite HΘR in Hτ. injection Hτ as <-.
        rewrite HA in Hf. injection Hf as <-.
        assert (Hd : a_point DD Θ (slA A) R' (π' ++ π) (sa R L0) =
                     Some (<[R' := Started (fam_point (stg A) (π' ++ π) (sa R L0))]> (slA A))).
        { apply a_point_Some. exists τR', (stg A). split_and!; [done|by apply PathOf_pre|apply slA_R'|done]. }
        rewrite Hd. simpl. etransitivity; [|by apply sl_aenv_proper]. unfold sl_aenv.
        rewrite insert_insert. rewrite delete_insert_delete. apply AEnvEq_insert; [done|]. simpl. intros q.
        unfold sl_tgt at 2. rewrite lookup_insert, lookup_insert_ne by done.
        destruct (strip_prefix π' q) as [q0|] eqn:Hq.
        - apply strip_prefix_Some in Hq as ->. unfold fam_point. destruct (decide (q0 = π)) as [->|Hne0].
          + by rewrite decide_True.
          + rewrite decide_False by (intros Heq; by apply Hne0, (app_inv_head π')). by rewrite stg_prefix with (f := f).
        - unfold fam_point. rewrite decide_False; [rewrite stg_off by done; by rewrite HA'|]. intros ->. by rewrite strip_prefix_app in Hq.
      Qed.
    End obs.

    (** ** The updates at another region *)

    Lemma a_desc_sl_other A R0 π L0 A1 : R0 ≠ R → R0 ≠ R' →
      opt_rel AEnvEq (a_desc DD Θ A R0 π L0) (Some A1) → opt_rel AEnvEq (a_desc DD Θ (slA A) R0 π L0) (Some (slA A1)).
    Proof.
      intros H1 H2. destruct (a_desc DD Θ A R0 π L0) as [A0|] eqn:E; [|done]. simpl. intros H01.
      apply a_desc_Some in E as (τ0 & f0 & Hτ & Hp & Hf & ->).
      erewrite (proj2 (a_desc_Some (slA A) R0 π L0 _)); [|exists τ0, f0; split_and!; [done|done|by rewrite slA_other|done]].
      simpl. rewrite <-sl_aenv_insert_other by done. by apply sl_aenv_proper.
    Qed.

    Lemma a_point_sl_other A R0 π L0 A1 : R0 ≠ R → R0 ≠ R' →
      opt_rel AEnvEq (a_point DD Θ A R0 π L0) (Some A1) → opt_rel AEnvEq (a_point DD Θ (slA A) R0 π L0) (Some (slA A1)).
    Proof.
      intros H1 H2. destruct (a_point DD Θ A R0 π L0) as [A0|] eqn:E; [|done]. simpl. intros H01.
      apply a_point_Some in E as (τ0 & f0 & Hτ & Hp & Hf & ->).
      erewrite (proj2 (a_point_Some (slA A) R0 π L0 _)); [|exists τ0, f0; split_and!; [done|done|by rewrite slA_other|done]].
      simpl. rewrite <-sl_aenv_insert_other by done. by apply sl_aenv_proper.
    Qed.

    Lemma a_start_sl_other A R0 L0 A1 : R0 ≠ R → R0 ≠ R' →
      opt_rel AEnvEq (a_start DD Θ A R0 L0) (Some A1) → opt_rel AEnvEq (a_start DD Θ (slA A) R0 L0) (Some (slA A1)).
    Proof.
      intros H1 H2. destruct (a_start DD Θ A R0 L0) as [A0|] eqn:E; [|done]. simpl. intros H01.
      apply a_start_Some in E as (τ0 & Hτ & ->).
      erewrite (proj2 (a_start_Some (slA A) R0 L0 _)); [|exists τ0; split; [done|reflexivity]].
      simpl. rewrite <-sl_aenv_insert_other by done. by apply sl_aenv_proper.
    Qed.
  End types.

  Lemma a_insert_sl_other A R0 A1 : R0 ≠ R → R0 ≠ R' →
    opt_rel AEnvEq (a_insert A R0) (Some A1) → opt_rel AEnvEq (a_insert (slA A) R0) (Some (slA A1)).
  Proof.
    intros H1 H2. unfold a_insert. rewrite slA_other by done. destruct (A !! R0); [done|]. simpl. intros H.
    rewrite <-sl_aenv_insert_other by done. by apply sl_aenv_proper.
  Qed.

  Lemma a_remove_sl_other A R0 : R0 ≠ R → R0 ≠ R' → slA (a_remove A R0) = a_remove (slA A) R0.
  Proof. intros H1 H2. unfold a_remove. by apply sl_aenv_delete_other. Qed.

  Lemma sl_alctx_proper Ω1 Ω2 : AlCtxEq Ω1 Ω2 → AlCtxEq (sl_alctx L R L' R' π' Ω1) (sl_alctx L R L' R' π' Ω2).
  Proof. intros (HA & HN & HU). split_and!; simpl; [by apply sl_aenv_proper|by rewrite HN|by rewrite HU]. Qed.

  Lemma sl_tenv_insert Γ x t : sl_tenv L R L' R' π' (<[x := t]> Γ) = <[x := ls_lty σ t]> (sl_tenv L R L' R' π' Γ).
  Proof. unfold sl_tenv. apply fmap_insert. Qed.

  (** A location whose names avoid [R'], and [L'] unless [L' = L], is
      supported. *)
  Lemma Sp_from (P : Name → Prop) l : ¬ P (NRegion R') → (L' = L ∨ ¬ P (NAtom L')) → (∀ n, n ∈ loc_names l → P n) → Sp l.
  Proof.
    intros HR HL Hl. split.
    - intros He. apply HR. rewrite <-He. apply Hl. right. by left.
    - intros _ Ha. destruct HL as [HL|HL]; [done|]. exfalso. apply HL. rewrite <-Ha. apply Hl. by left.
  Qed.

  (** ** Location expressions *)

  Lemma le_source_sl le : le_source (ls_le σ le) = lsl <$> le_source le.
  Proof. by destruct le. Qed.

  (** ** Constraint environments: no collision on supported keys *)

  Notation slC := (sl_cenv L R L' R' π').

  Definition CSp (C : CEnv) : Prop := ∀ k v, C !! k = Some v → Sp k ∧ ∀ s, le_source v = Some s → Sp s.

  Lemma CSp_key C k v : CSp C → C !! k = Some v → Sp k.
  Proof. intros HC Hk. exact (proj1 (HC k v Hk)). Qed.

  Lemma sl_cenv_lookup C k : CSp C → Sp k → slC C !! lsl k = ls_le σ <$> C !! k.
  Proof.
    intros HC Hk. unfold sl_cenv. apply kimg_inj. intros k2 [v2 Hv2] Heq.
    apply lsl_inj; [by eapply CSp_key|done|done].
  Qed.

  Lemma sl_cenv_inv C k' v' : slC C !! k' = Some v' → ∃ k v, C !! k = Some v ∧ k' = lsl k ∧ v' = ls_le σ v.
  Proof. unfold sl_cenv. intros (k & v & Hk & _ & -> & ->)%lookup_kimg. by exists k, v. Qed.

  Lemma sl_cenv_insert C k v : CSp C → Sp k → slC (<[k := v]> C) = <[lsl k := ls_le σ v]> (slC C).
  Proof.
    intros HC Hk. apply map_eq. intros x. destruct (decide (x = lsl k)) as [->|Hne].
    - rewrite lookup_insert. unfold sl_cenv. rewrite kimg_inj; [by rewrite lookup_insert|].
      intros k2 [v2 Hv2] Heq. apply lsl_inj; [|done|done].
      apply lookup_insert_Some in Hv2 as [[<- _]|[_ Hv2]]; [done|by eapply CSp_key].
    - rewrite lookup_insert_ne by done. destruct (slC C !! x) as [w|] eqn:Ex.
      + apply sl_cenv_inv in Ex as (k2 & v2 & Hk2 & -> & ->).
        assert (k2 ≠ k) by congruence. unfold sl_cenv. rewrite kimg_inj.
        * by rewrite lookup_insert_ne, Hk2.
        * intros k3 [v3 Hv3] Heq. apply lsl_inj; [|by eapply CSp_key|done].
          apply lookup_insert_Some in Hv3 as [[<- _]|[_ Hv3]]; [done|by eapply CSp_key].
      + destruct (slC (<[k := v]> C) !! x) as [w|] eqn:Ex'; [|done].
        apply sl_cenv_inv in Ex' as (k2 & v2 & Hk2 & -> & ->).
        apply lookup_insert_Some in Hk2 as [[<- <-]|[Hne2 Hk2]]; [done|].
        rewrite (sl_cenv_lookup C k2 HC (proj1 (HC _ _ Hk2))), Hk2 in Ex. done.
  Qed.

  Lemma InFieldLinks_sl C l : CSp C → Sp l → InFieldLinks (slC C) (lsl l) ↔ InFieldLinks C l.
  Proof.
    intros HC Hl. unfold InFieldLinks. rewrite sl_cenv_lookup by done. split.
    - intros (l' & K & j & t & H). destruct (C !! l) as [[]|]; simpl in H; try done. by do 4 eexists.
    - intros (l' & K & j & t & H). rewrite H. simpl. by do 4 eexists.
  Qed.

  Lemma InSources_sl C l : CSp C → Sp l → InSources (slC C) (lsl l) ↔ InSources C l.
  Proof.
    intros HC Hl. unfold InSources. split.
    - intros (l1 & le & H1 & Hs). apply sl_cenv_inv in H1 as (k & v & Hk & -> & ->).
      rewrite le_source_sl in Hs. destruct (le_source v) as [s0|] eqn:Hs0; [|done]. injection Hs as Hs.
      exists k, v. split; [done|]. rewrite Hs0. f_equal. apply lsl_inj; [exact (proj2 (HC k v Hk) s0 Hs0)|done|done].
    - intros (l1 & le & H1 & Hs). exists (lsl l1), (ls_le σ le). split.
      + rewrite sl_cenv_lookup; [by rewrite H1|done|by eapply CSp_key].
      + by rewrite le_source_sl, Hs.
  Qed.

  Lemma FieldChain_sl DD C l0 K j l' : CSp C → FieldChain DD C l0 K j l' → FieldChain DD (slC C) (lsl l0) K j (lsl l').
  Proof.
    intros HC (Hj & Hp & Ls & Hlen & H0 & Hl & Hk). set (r := pos_region (loc_pos l0)).
    split_and!; [done|by rewrite !lsl_pos, Hp|]. exists (sa r <$> Ls). split_and!.
    - by rewrite length_fmap.
    - by rewrite list_lookup_fmap, H0, lsl_atom.
    - rewrite list_lookup_fmap, Hl. simpl. by rewrite lsl_atom, Hp.
    - intros k H1 H2. destruct (Hk k H1 H2) as (ak & ak1 & τk & Hak & Hak1 & Htf & Hc).
      exists (sa r ak), (sa r ak1), τk. rewrite !list_lookup_fmap, Hak, Hak1. split_and!; [done|done|done|].
      assert (Hkey : MkLoc (sa r ak) (loc_pos (lsl l0)) = lsl (MkLoc ak (loc_pos l0))) by by rewrite lsl_MkLoc, lsl_pos.
      rewrite Hkey, sl_cenv_lookup; [|done|by eapply CSp_key]. rewrite Hc. simpl. unfold ls_lty. simpl.
      rewrite lsl_MkLoc, lsl_extend, lsl_pos, lsl_atom. done.
  Qed.

  Lemma ChainRoot_sl C l r : CSp C → Sp l → ChainRoot C l r → ChainRoot (slC C) (lsl l) (lsl r).
  Proof.
    intros HC Hl H. induction H as [l Hn|l l' K k t r Hc Hp _ IH].
    - apply CR_base. by rewrite InFieldLinks_sl.
    - eapply CR_step.
      + rewrite sl_cenv_lookup by done. by rewrite Hc.
      + by rewrite !lsl_pos, Hp.
      + apply IH. by apply (proj2 (HC _ _ Hc) l').
  Qed.

  (** ** Freshness *)

  (** The atom of a location's image, against an atom read at a region. *)
  Lemma sa_ne r0 a r b : a ≠ b → b ≠ L' → (L' = L ∨ a ≠ L') → sa r0 a ≠ sa r b.
  Proof. unfold sl_atom. intros Hab Hb Ha. repeat case_decide; naive_solver. Qed.

  Lemma loc_names_lsl_atom l b : NAtom b ∈ loc_names (lsl l) ↔ b = sa (pos_region (loc_pos l)) (loc_atom l).
  Proof. rewrite lsl_sl. unfold loc_names, pos_names. simpl. set_solver. Qed.

  Lemma loc_names_lsl_region l R0 : NRegion R0 ∈ loc_names (lsl l) ↔ R0 = pos_region (sp (loc_pos l)).
  Proof. rewrite lsl_sl. unfold loc_names, pos_names. simpl. set_solver. Qed.

  (** The two freshness conditions on an atom [b] bound at region [r],
      at one location. *)
  Lemma atom_fresh_loc l b r : NAtom b ∉ loc_names l → b ≠ L' → (L' = L ∨ NAtom L' ∉ loc_names l) →
    NAtom (sa r b) ∉ loc_names (lsl l).
  Proof.
    intros Hb HbL HL. rewrite loc_names_lsl_atom. intros Heq. symmetry in Heq. revert Heq. apply sa_ne; [| |].
    - intros Heq. apply Hb. rewrite <-Heq. by left.
    - done.
    - destruct HL as [->|HL]; [by left|right]. intros Heq. apply HL. rewrite <-Heq. by left.
  Qed.

  Lemma region_fresh_loc l R0 : NRegion R0 ∉ loc_names l → R0 ≠ R' → NRegion R0 ∉ loc_names (lsl l).
  Proof.
    intros Hl HR0. rewrite loc_names_lsl_region, sp_region. case_decide as Hr; [done|]. intros ->.
    apply Hl. by right; left.
  Qed.

  Lemma lty_names_lsl t : lty_names (ls_lty σ t) = loc_names (lsl (lty_loc t)).
  Proof. done. Qed.

  Lemma locexpr_names_sl le n : n ∈ locexpr_names (ls_le σ le) →
    (∃ R0 τ, le = LStart R0 τ ∧ n = NRegion R0) ∨
    (∃ l, (le_source le = Some l ∨ (∃ l0 K j t, le = LAdvField l0 K j t ∧ l = lty_loc t)) ∧ n ∈ loc_names (lsl l)).
  Proof.
    destruct le as [R0 τ|l K|t|l K j t]; cbn [ls_le locexpr_names le_source].
    - intros ->%elem_of_list_singleton. left. by eexists _, _.
    - intros H. right. exists l. split; [by left|done].
    - intros H. right. exists (lty_loc t). split; [by left|done].
    - intros [H|H]%elem_of_app; right; [exists l; split; [by left|done]|].
      exists (lty_loc t). split; [right; by do 4 eexists|done].
  Qed.

  Lemma locexpr_locs le l n :
    (le_source le = Some l ∨ (∃ l0 K j t, le = LAdvField l0 K j t ∧ l = lty_loc t)) → n ∈ loc_names l →
    n ∈ locexpr_names le.
  Proof.
    intros [Hs|(l0 & K & j & t & -> & ->)] Hn; [|cbn [locexpr_names]; apply elem_of_app; by right].
    destruct le as [R0 τ|l1 K|t|l1 K j t]; simpl in Hs; try done; injection Hs as <-; cbn [locexpr_names]; try done.
    apply elem_of_app. by left.
  Qed.

  Lemma lookup_sl_tenv Γ x t : sl_tenv L R L' R' π' Γ !! x = Some t → ∃ t0, Γ !! x = Some t0 ∧ t = ls_lty σ t0.
  Proof. unfold sl_tenv. rewrite lookup_fmap. intros (t0 & ? & ->)%fmap_Some. by exists t0. Qed.

  (** A bound atom [b] at region [r], fresh for the six inputs, gives the
      image atom fresh for their images. [L'] is either [L] or absent from
      the inputs, and [b] is not [L'] (avoidance). *)
  Lemma FreshCtx_sl_atom G Ω b r :
    FreshCtx (NAtom b) G Ω → b ≠ L' → (L' = L ∨ ¬ StaticOcc G Ω (NAtom L')) → ¬ StaticOcc G Ω (NRegion R') →
    FreshCtx (NAtom (sa r b)) (sl_tyctx L R L' R' π' G) (sl_alctx L R L' R' π' Ω).
  Proof.
    destruct G as [Γ Σ C], Ω as [A N U]. intros (H1 & H2 & H3 & H4 & H5 & H6) Hb HL HR'.
    unfold FreshCtx, sl_tyctx, sl_alctx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in *.
    assert (HLs : ∀ l, (∀ n, n ∈ loc_names l → StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n) → NAtom b ∉ loc_names l →
              NAtom (sa r b) ∉ loc_names (lsl l)).
    { intros l Hl Hbl. apply atom_fresh_loc; [done|done|]. destruct HL as [HL|HL]; [by left|right].
      intros Hn. by apply HL, Hl. }
    assert (Hset : ∀ X, (∀ x n, x ∈ X → n ∈ loc_names x → StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n) →
              Fresh (NAtom b) (locset_names X) → Fresh (NAtom (sa r b)) (locset_names (sl_locset L R L' R' π' X))).
    { intros X HX HF. apply Fresh_locset_iff. intros x (y & -> & Hy)%sl_locset_inv. apply HLs.
      - intros n Hn. by apply (HX y).
      - exact (proj1 (Fresh_locset_iff _ _) HF y Hy). }
    split_and!.
    - apply Fresh_tenv_iff. intros x t (t0 & Ht0 & ->)%lookup_sl_tenv. split; [done|]. rewrite lty_names_lsl.
      apply HLs.
      + intros n Hn. left. apply elem_of_tenv_names. exists x, t0. by split; [|right].
      + exact (proj2 (proj1 (Fresh_tenv_iff _ _) H1 x t0 Ht0)).
    - apply Hset; [|done]. intros x n Hx Hn. right; left. apply elem_of_locset_names. by exists x.
    - intros Hin. apply elem_of_cenv_names in Hin as (l & le & Hl & Hn).
      apply sl_cenv_inv in Hl as (k & v & Hk & -> & ->). destruct Hn as [Hn|Hn].
      + revert Hn. apply HLs.
        * intros n Hn. right; right; left. apply elem_of_cenv_names. exists k, v. by split; [|left].
        * intros Hn. apply H3, elem_of_cenv_names. exists k, v. by split; [|left].
      + apply locexpr_names_sl in Hn as [(R0 & τ & -> & [=])|(l0 & Hl0 & Hn)]. revert Hn. apply HLs.
        * intros n Hn. right; right; left. apply elem_of_cenv_names. exists k, v. split; [done|right].
          by eapply locexpr_locs.
        * intros Hn. apply H3, elem_of_cenv_names. exists k, v. split; [done|right]. by eapply locexpr_locs.
    - intros (R0 & s0 & Hs0 & [[=]|Ho]). unfold sl_aenv in Hs0.
      apply lookup_insert_Some in Hs0 as [[<- <-]|[HR0 Hs0]].
      + destruct Ho as (q & La & Hq & [= Hla]). unfold sl_tgt in Hq.
        destruct (strip_prefix π' q) as [q0|].
        * destruct (A !! R) as [[|f]|] eqn:HAR; try done. destruct (f q0) as [a|] eqn:Hfa; [|done].
          injection Hq as Hq. rewrite <-Hq in Hla. symmetry in Hla. revert Hla. apply sa_ne.
          -- intros ->. apply H4. exists R, (Started f). split; [done|right]. by exists q0, b.
          -- done.
          -- destruct HL as [HL|HL]; [by left|right]. intros ->. apply HL. do 3 right. left.
             exists R, (Started f). split; [done|right]. by exists q0, L'.
        * destruct (A !! R') as [[|g]|] eqn:HAR'; try done. apply HR'. do 3 right. left.
          exists R', (Started g). split; [done|by left].
      + apply lookup_delete_Some in Hs0 as [HR0R Hs0]. destruct s0 as [|g]; [done|].
        destruct Ho as (q & La & Hq & [= Hla]). rewrite <-(sa_other R0 La (not_eq_sym HR0R)) in Hla.
        symmetry in Hla. revert Hla. apply sa_ne.
        * intros Heq. apply H4. exists R0, (Started g). split; [done|right]. exists q, La. split; [done|by rewrite Heq].
        * done.
        * destruct HL as [HL|HL]; [by left|right]. intros Heq. apply HL. do 3 right. left.
          exists R0, (Started g). split; [done|right]. exists q, La. split; [done|by rewrite Heq].
    - apply Hset; [|done]. intros x n Hx Hn. do 3 right. right; left. apply elem_of_locset_names. by exists x.
    - apply Hset; [|done]. intros x n Hx Hn. do 3 right. right; right. apply elem_of_locset_names. by exists x.
  Qed.

  (** A bound region other than [R'], fresh for the inputs, is fresh for
      their images. *)
  Lemma FreshCtx_sl_region G Ω R0 : FreshCtx (NRegion R0) G Ω → R0 ≠ R' →
    FreshCtx (NRegion R0) (sl_tyctx L R L' R' π' G) (sl_alctx L R L' R' π' Ω).
  Proof.
    destruct G as [Γ Σ C], Ω as [A N U]. intros (H1 & H2 & H3 & H4 & H5 & H6) HR0.
    unfold FreshCtx, sl_tyctx, sl_alctx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in *.
    assert (Hset : ∀ X, Fresh (NRegion R0) (locset_names X) → Fresh (NRegion R0) (locset_names (sl_locset L R L' R' π' X))).
    { intros X HF. apply Fresh_locset_iff. intros x (y & -> & Hy)%sl_locset_inv. apply region_fresh_loc; [|done].
      exact (proj1 (Fresh_locset_iff _ _) HF y Hy). }
    split_and!.
    - apply Fresh_tenv_iff. intros x t (t0 & Ht0 & ->)%lookup_sl_tenv. split; [done|]. rewrite lty_names_lsl.
      apply region_fresh_loc; [|done]. exact (proj2 (proj1 (Fresh_tenv_iff _ _) H1 x t0 Ht0)).
    - by apply Hset.
    - intros Hin. apply elem_of_cenv_names in Hin as (l & le & Hl & Hn).
      apply sl_cenv_inv in Hl as (k & v & Hk & -> & ->). destruct Hn as [Hn|Hn].
      + revert Hn. apply region_fresh_loc; [|done]. intros Hn. apply H3, elem_of_cenv_names. exists k, v. by split; [|left].
      + apply locexpr_names_sl in Hn as [(R1 & τ & -> & [= ->])|(l0 & Hl0 & Hn)].
        * apply H3, elem_of_cenv_names. exists k, (LStart R1 τ). split; [done|right]. by left.
        * revert Hn. apply region_fresh_loc; [|done]. intros Hn. apply H3, elem_of_cenv_names. exists k, v.
          split; [done|right]. by eapply locexpr_locs.
    - intros (R1 & s0 & Hs0 & [[= ->]|Ho]).
      + unfold sl_aenv in Hs0. apply lookup_insert_Some in Hs0 as [[? _]|[_ Hs0]]; [done|].
        apply lookup_delete_Some in Hs0 as [_ Hs0]. apply H4. exists R1, s0. split; [done|by left].
      + destruct s0 as [|g]; [done|]. by destruct Ho as (q & La & _ & [=]).
    - by apply Hset.
    - by apply Hset.
  Qed.
End one.
