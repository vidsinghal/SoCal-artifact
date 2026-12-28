(** * lem:entry-unwritten, lem:step-appends and lem:allocpos-step at actual steps

    TeX: [main-fragments/results/lem-entry-unwritten.tex],
    [lem-step-appends.tex], [lem-allocpos-step.tex] (each with its
    [.proof.tex]). Lean: [Results/StoreBasics.lean] ([lem_entry_unwritten],
    [lem_step_appends]), [Results/AllocPosStep.lean] ([lem_allocpos_step]).

    - lem:entry-unwritten ([lem_entry_unwritten]): from the swf:nursery
      clause alone ([Nursery]), the resolution cursor [c] of a pending
      [L_x^{R.π}], its root index [c(ε)] ([root_at c [] = Some i]) and the
      root address's absence from [addrs S]. The observation hypothesis is
      not used ([entry_unwritten_core] omits it); the location [L_x^{R.π}]
      already stands at [R.π].
    - lem:step-appends ([lem_step_appends]), at the production [Step]: [S]
      is a prefix of [S''], and at most one event longer. The reusable form
      ([step_store_cases]): the store is unchanged, or the step is
      D-DataConstructor at [fill E (EData K l vs)], with [M]'s resolution
      [l ↦ ⟨i⟩…] and [S'' = S ⊕ (ρ[i], K)], the context [E] the step's own.
      Neither typing nor well-formedness is read.
    - lem:allocpos-step, item after, at every instance
      ([lem_allocpos_step_after_gen]): the annotation type [τ'] of the
      step's traversal is not equated with the type [τ_p] read at [ρ]. The
      traversal makes [c] and [c'] cursors of [τ'], so they project along
      the same paths ([vwf_proj_domain]). A new resolution under [L_f^ρ]
      names a path of [τ_p], at which [c'] projects, hence [c] too, and the
      argument [L'^ρ] resolves the position. No formation is read.
      [lem_allocpos_step_after] ([SoCal.Results.StoreAfter]) is the case
      [τ' = τ_p].
    - The five items at the actual [BasicStep] ([allocpos_step_start],
      [allocpos_step_tags], [allocpos_step_field], [allocpos_step_after],
      [allocpos_step_case]): each takes the step itself and returns its
      own cursor and map data with the equation; at D-Case, the tag read,
      the field traversals and the cursor chains ([CaseCursors]) too. Start keeps the source's
      hypotheses exactly: [A(R.ε) = φ] ([ObsAt]) and awf:unstarted
      ([AwfUnstarted], [AllocWF]'s first conjunct), for disjointness only.
      The union equation needs neither. Case reads the formation condition
      [MKeysTyped M], as the source's proof does; the other four items read
      no condition on [M].
    - The whole lemma at a [BasicStep] ([lem_allocpos_step]) and at a
      contextual [Step] ([lem_allocpos_step_ctx]): the redex and its
      context read off the step ([step_inv]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax Names
  Envs Results.Envs Resolve Results.Resolve StoreView Traversal Results.Traversal Results.VWFMeta Typing Chains
  Alloc Results.Alloc StoreWF Prepare Dynamic Results.Dynamic Results.AllocPosCone Results.MapFresh
  Results.StoreStart Results.StoreTags Results.StoreField Results.StoreAfter Results.StoreCase.

(** ** lem:entry-unwritten *)

Section entry.
  Context {DD : Decls} {Θ : Theta}.

  (** The content, from the clause and the membership alone. *)
  Theorem entry_unwritten_core S M N l :
    Nursery DD Θ S M N → l ∈ N →
    ∃ c i, MRes DD Θ M l c ∧ root_at c [] = Some i ∧ MkAddr (loc_pos l) i ∉ addrs S.
  Proof.
    intros Hn Hl. destruct (Hn l Hl) as (c & Hc & Hw). exists c, (cur_idx c). split_and!; [done|apply root_at_nil|].
    by rewrite <-written_at_spec.
  Qed.

  (** lem:entry-unwritten, at the source's hypotheses. *)
  Theorem lem_entry_unwritten S M (A : AEnv) N R π Lx :
    Nursery DD Θ S M N → ObsAt DD Θ A (MkPos R π) (OLoc (MkLoc Lx (MkPos R π))) → MkLoc Lx (MkPos R π) ∈ N →
    ∃ c i, MRes DD Θ M (MkLoc Lx (MkPos R π)) c ∧ root_at c [] = Some i ∧ MkAddr (MkPos R π) i ∉ addrs S.
  Proof. intros Hn _ Hl. exact (entry_unwritten_core S M N _ Hn Hl). Qed.
End entry.

(** ** lem:step-appends *)

Section appends.
  Context {DD : Decls} {FD : list FunDecl}.

  (** At a basic contraction: the store is the input's, or the contraction
      is D-DataConstructor and appends exactly its tag event. *)
  Theorem step_store_basic Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' →
    S' = S ∨ ∃ K l vs i CF, r = EData K l vs ∧ r' = EVal (VLoc l) ∧ Θ' = Θ ∧ M' = M ∧
      MRes DD Θ M l (CMk i CF) ∧ S' = snoc S (MkAddr (loc_pos l) i) K.
  Proof. inversion 1; subst; try by left. right. by do 5 eexists. Qed.

  (** At a contextual step, the context kept. *)
  Theorem step_store_cases Θ S M e Θ' S' M' e' :
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ' S' M' e') →
    S' = S ∨ ∃ E K l vs i CF, e = fill E (EData K l vs) ∧ e' = fill E (EVal (VLoc l)) ∧ Θ' = Θ ∧ M' = M ∧
      MRes DD Θ M l (CMk i CF) ∧ S' = snoc S (MkAddr (loc_pos l) i) K ∧
      BasicStep DD FD Θ S M E (EData K l vs) Θ' S' M' (EVal (VLoc l)).
  Proof.
    intros Hs. apply step_inv in Hs as (Θ0 & S0 & M0 & E & r & Θ1 & S1 & M1 & r' & [= <- <- <- ->] & [= <- <- <- ->] & Hb).
    destruct (step_store_basic _ _ _ _ _ _ _ _ _ Hb) as [->|(K & l & vs & i & CF & -> & -> & -> & -> & Hc & ->)];
      [by left|right].
    exists E, K, l, vs, i, CF. by split_and!.
  Qed.

  (** lem:step-appends. *)
  Theorem lem_step_appends Θ S M e Θ'' S'' M'' e'' :
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'') → ∃ T, S'' = S ++ T ∧ length T ≤ 1.
  Proof.
    intros Hs. destruct (step_store_cases _ _ _ _ _ _ _ _ Hs) as [->|(_ & K & l & _ & i & _ & _ & _ & _ & _ & _ & -> & _)].
    - exists []. split; [by rewrite app_nil_r|simpl; clear; lia].
    - exists [(MkAddr (loc_pos l) i, K)]. split; [done|simpl; clear; lia].
  Qed.

  Corollary step_store_prefix Θ S M e Θ'' S'' M'' e'' :
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'') → S `prefix_of` S'' ∧ length S'' ≤ length S + 1.
  Proof.
    intros Hs. destruct (lem_step_appends _ _ _ _ _ _ _ _ Hs) as (T & -> & HT). split; [by exists T|].
    rewrite length_app. clear - HT. lia.
  Qed.
End appends.

(** ** lem:allocpos-step *)

(** awf:unstarted (def:allocwf), the item the start case reads. *)
Definition AwfUnstarted (DD : Decls) (Θ : Theta) (A : AEnv) (M : MEnv) : Prop :=
  ∀ R, A !! R = Some Unstarted → ¬ ∃ Lx π c, PathsReg DD Θ R π ∧ MRes DD Θ M (MkLoc Lx (MkPos R π)) c.

Lemma AllocWF_awf_unstarted DD Θ S M A N : AllocWF DD Θ S M A N → AwfUnstarted DD Θ A M.
Proof. intros H. exact (proj1 H). Qed.

Section allocpos.
  Context {DD : Decls} {Θ : Theta}.

  (** A resolved location stands at a typed position. *)
  Lemma MRes_tyat M l c : MRes DD Θ M l c → ∃ τ, TyAt DD Θ (loc_pos l) τ.
  Proof.
    intros (π0 & π1 & τR & τ0 & c0 & _ & Hp & HΘ & Ht & Hpo & _).
    destruct (PathOf_TypeAt _ _ Hpo) as [τ1 Ht1]. exists τ1, τR. split; [done|]. rewrite Hp.
    by apply (TypeAt_app _ _ _ _ _ Ht Ht1).
  Qed.

  (** The two ends of a traversal project along the same paths: both are
      cursors of its type. *)
  Lemma vwf_proj_domain S ρ c τ c' π : VWF DD S ρ c τ c' → is_Some (proj c π) ↔ is_Some (proj c' π).
  Proof.
    intros Hv. destruct (VWF_sorts _ _ _ _ _ Hv) as [Hc Hc'].
    rewrite (proj_defined_iff _ _ _ Hc), (proj_defined_iff _ _ _ Hc'). done.
  Qed.

  (** Item after, at every instance: the annotation [τ'] of the traversal
      and the type at [ρ] are kept apart. *)
  Theorem lem_allocpos_step_after_gen M S Lf L' ρ τ' c c' ρ' :
    NAtom Lf ∉ menv_names M → MRes DD Θ M (MkLoc L' ρ) c → VWF DD S ρ c τ' c' →
    AllocPos DD Θ (<[MkLoc Lf ρ := c']> M) ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros HM Hc Hv. destruct (MRes_tyat _ _ _ Hc) as [τp HT]. simpl in HT.
    split; [|apply AllocPos_insert_mono, AtomFresh_names, HM].
    intros (Lx & c0 & Hm). destruct (decide (Lx = Lf)) as [->|HL].
    - apply (after_mres_new M Lf ρ τp c' ρ' c0 HM HT) in Hm as (πc & -> & Hp & Hc0).
      destruct (proj2 (vwf_proj_domain S ρ c τ' c' πc Hv) (ex_intro _ c0 Hc0)) as [d Hd].
      exists L', d. by apply (MRes_extend_path M L' ρ c τp).
    - exists Lx, c0. by rewrite <-(after_mres_old M Lf ρ c' (MkLoc Lx ρ') c0 HL).
  Qed.
End allocpos.

Section step.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma fft_menv_names Θ S M E r Lf : FreshForTransition Θ S M E r FD (NAtom Lf) → NAtom Lf ∉ menv_names M.
  Proof. intros [Hf _] Hn. apply Hf. unfold transition_names. rewrite !elem_of_app. right. by left. Qed.

  Local Ltac inv_step H := inversion H; subst.

  (** Item start, at an actual D-LetLoc-Start step: the step's fresh atom
      and zero cursor; the union, and, at an [A] observing [φ] at [R.ε]
      where awf:unstarted holds with [M], disjointness. *)
  Theorem allocpos_step_start Θ S M E l R τ e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetLoc l (LStart R τ) e) Θ' S' M' r' →
    ∃ Lf c, l = MkLoc (loc_atom l) (MkPos R []) ∧ Θ !! R = Some τ ∧ IsZeroCursor DD τ c ∧
      NAtom Lf ∉ menv_names M ∧ M' = <[MkLoc Lf (MkPos R []) := c]> M ∧ Θ' = Θ ∧ S' = S ∧
      (∀ ρ, AllocPos DD Θ M' ρ ↔ AllocPos DD Θ M ρ ∨ (pos_region ρ = R ∧ PathOf DD τ (pos_path ρ))) ∧
      ∀ A : AEnv, ObsAt DD Θ A (MkPos R []) OPhi → AwfUnstarted DD Θ A M →
        ∀ ρ, AllocPos DD Θ M ρ → ¬ (pos_region ρ = R ∧ PathOf DD τ (pos_path ρ)).
  Proof.
    intros H. inv_step H. rename select (FreshForTransition _ _ _ _ _ _ _) into Hf.
    pose proof (fft_menv_names _ _ _ _ _ _ Hf) as HM.
    eexists _, _. split_and!; [done|done|done|done|done|done|done| |].
    - intros ρ. by apply lem_allocpos_step_start.
    - intros A (τR & _ & _ & [[HA _]|(f & L' & _ & _ & [=])]) Hun ρ. by apply (lem_allocpos_step_start_disjoint M A R τ).
  Qed.

  (** Item tags, at an actual D-LetLoc-Advance-Tags step. *)
  Theorem allocpos_step_tags Θ S M E l l' K e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetLoc l (LAdvTags l' K) e) Θ' S' M' r' →
    ∃ Lf c, loc_pos l' = loc_pos l ∧ MRes DD Θ M l' c ∧ NAtom Lf ∉ menv_names M ∧
      M' = <[MkLoc Lf (loc_pos l) := tag_next c]> M ∧ Θ' = Θ ∧ S' = S ∧
      ∀ ρ', AllocPos DD Θ M' ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros H. inv_step H. rename select (FreshForTransition _ _ _ _ _ _ _) into Hf.
    pose proof (fft_menv_names _ _ _ _ _ _ Hf) as HM.
    rename select (MRes _ _ _ _ _) into Hc. destruct (MRes_tyat _ _ _ Hc) as [τp HT].
    eexists _, _. split_and!; [done|exact Hc|done|done|done|done|].
    intros ρ'. exact (lem_allocpos_step_tags M Lf L' ρ τp c ρ' HM HT Hc).
  Qed.

  (** Item field, at an actual D-LetLoc-Advance-Field step. *)
  Theorem allocpos_step_field Θ S M E l l' K j lt e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetLoc l (LAdvField l' K j lt) e) Θ' S' M' r' →
    ∃ Lf c cj g, loc_pos l' = loc_pos l ∧ MRes DD Θ M l' c ∧ proj c [MkKey K j] = Some cj ∧
      VWF DD S (pos_child (loc_pos l) (MkKey K j)) cj (lty_ty lt) g ∧ NAtom Lf ∉ menv_names M ∧
      M' = <[MkLoc Lf (loc_pos l) := replace c (MkKey K j) g]> M ∧ Θ' = Θ ∧ S' = S ∧
      ∀ ρ', AllocPos DD Θ M' ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros H. inv_step H. rename select (FreshForTransition _ _ _ _ _ _ _) into Hf.
    pose proof (fft_menv_names _ _ _ _ _ _ Hf) as HM.
    rename select (MRes _ _ _ _ _) into Hc. destruct (MRes_tyat _ _ _ Hc) as [τp HT].
    rename select (proj _ _ = Some _) into Hj. rename select (VWF _ _ _ _ _ _) into Hv.
    eexists _, _, _, _. split_and!; [done|exact Hc|exact Hj|exact Hv|done|done|done|done|].
    intros ρ'. exact (lem_allocpos_step_field M S' Lf L' ρ τp c (MkKey K j) _ τ' g ρ' HM HT Hc Hj Hv).
  Qed.

  (** Item after, at an actual D-LetLoc-After step: no restriction on the
      annotation type. *)
  Theorem allocpos_step_after Θ S M E l lt e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetLoc l (LAfter lt) e) Θ' S' M' r' →
    ∃ Lf c c', loc_pos (lty_loc lt) = loc_pos l ∧ MRes DD Θ M (lty_loc lt) c ∧
      VWF DD S (loc_pos l) c (lty_ty lt) c' ∧ NAtom Lf ∉ menv_names M ∧
      M' = <[MkLoc Lf (loc_pos l) := c']> M ∧ Θ' = Θ ∧ S' = S ∧
      ∀ ρ', AllocPos DD Θ M' ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros H. inv_step H. rename select (FreshForTransition _ _ _ _ _ _ _) into Hf.
    pose proof (fft_menv_names _ _ _ _ _ _ Hf) as HM.
    rename select (MRes _ _ _ _ _) into Hc. rename select (VWF _ _ _ _ _ _) into Hv.
    eexists _, _, _. split_and!; [done|exact Hc|exact Hv|done|done|done|done|].
    intros ρ'. exact (lem_allocpos_step_after_gen M S' Lf L' ρ τ' c c' ρ' HM Hc Hv).
  Qed.

  (** Item case, at an actual D-Case step, under the formation condition
      on [M]. *)
  Theorem allocpos_step_case Θ S M E v pats Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ECase v pats) Θ' S' M' r' → MKeysTyped DD Θ M →
    ∃ ls i CF K τ τs m n (d g f cj : nat → cursor) (τf : nat → Ty) Lfs, v = VLoc ls ∧ MRes DD Θ M ls (CMk i CF) ∧
      TagAt S (loc_pos ls) i K ∧ CaseCursors DD S (loc_pos ls) K τ τs n m g f τf cj ∧ d 0 = CMk i CF ∧
      (∀ j, 1 ≤ j → j ≤ m → proj (d (j - 1)) [MkKey K j] = Some (cj j)) ∧
      (∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)) ∧ f 0 = tag_next (d m) ∧ length Lfs = n ∧
      (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) ∧
      M' = list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M ∧
      Θ' = Θ ∧ S' = S ∧ ∀ ρ', AllocPos DD Θ M' ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros H Hty. inv_step H. rename select (FreshPicks _ _ _ _ _ _ _) into Hf.
    destruct (case_picks _ _ _ _ _ _ _ Hf) as [_ HM]. rename select (MRes _ _ _ _ _) into Hc.
    eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _. split_and!; [done|exact Hc|done| |done|done|done|done|done|exact HM
      |done|done|done|].
    - split; done.
    - intros ρ'. by apply (lem_allocpos_step_case M _ _ _ _ _ _ _ _ ρ' Hty HM Hc).
  Qed.

  (** What lem:allocpos-step asserts at a contraction [r] from [M] to [M']. *)
  Definition AllocPosMoves (Θ : Theta) (M : MEnv) (r : Expr) (Θ' : Theta) (M' : MEnv) : Prop :=
    (∀ l R τ e, r = ELetLoc l (LStart R τ) e →
       Θ' = Θ ∧ (∀ ρ, AllocPos DD Θ M' ρ ↔ AllocPos DD Θ M ρ ∨ (pos_region ρ = R ∧ PathOf DD τ (pos_path ρ))) ∧
       ∀ A : AEnv, ObsAt DD Θ A (MkPos R []) OPhi → AwfUnstarted DD Θ A M →
         ∀ ρ, AllocPos DD Θ M ρ → ¬ (pos_region ρ = R ∧ PathOf DD τ (pos_path ρ))) ∧
    (∀ l le e, r = ELetLoc l le e → (∀ R τ, le ≠ LStart R τ) →
       Θ' = Θ ∧ ∀ ρ, AllocPos DD Θ M' ρ ↔ AllocPos DD Θ M ρ) ∧
    (∀ v pats, r = ECase v pats → MKeysTyped DD Θ M → Θ' = Θ ∧ ∀ ρ, AllocPos DD Θ M' ρ ↔ AllocPos DD Θ M ρ).

  (** lem:allocpos-step, at every basic contraction under any context. *)
  Theorem lem_allocpos_step Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → AllocPosMoves Θ M r Θ' M'.
  Proof.
    intros H. split_and!.
    - intros l R τ e ->. destruct (allocpos_step_start _ _ _ _ _ _ _ _ _ _ _ _ H)
        as (Lf & c & _ & _ & _ & _ & _ & HΘ & _ & Hu & Hd). by split_and!.
    - intros l [R τ|l' K|lt|l' K j lt] e -> Hne; [by destruct (Hne R τ)|..].
      + destruct (allocpos_step_tags _ _ _ _ _ _ _ _ _ _ _ _ H) as (? & ? & _ & _ & _ & _ & HΘ & _ & Hi). by split.
      + destruct (allocpos_step_after _ _ _ _ _ _ _ _ _ _ _ H) as (? & ? & ? & _ & _ & _ & _ & _ & HΘ & _ & Hi).
        by split.
      + destruct (allocpos_step_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
          as (? & ? & ? & ? & _ & _ & _ & _ & _ & _ & HΘ & _ & Hi). by split.
    - intros v pats -> Hty. destruct (allocpos_step_case _ _ _ _ _ _ _ _ _ _ H Hty)
        as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HΘ & _ & Hi).
      by split.
  Qed.

  (** At a contextual step: the redex and context the step decomposes into. *)
  Theorem lem_allocpos_step_ctx Θ S M e Θ' S' M' e' :
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ' S' M' e') →
    ∃ E r r', e = fill E r ∧ e' = fill E r' ∧ BasicStep DD FD Θ S M E r Θ' S' M' r' ∧ AllocPosMoves Θ M r Θ' M'.
  Proof.
    intros Hs. apply step_inv in Hs as (Θ0 & S0 & M0 & E & r & Θ1 & S1 & M1 & r' & [= <- <- <- ->] & [= <- <- <- ->] & Hb).
    exists E, r, r'. split_and!; [done|done|done|]. by eapply lem_allocpos_step.
  Qed.

  (** The other four rules leave [M] as it is. *)
  Theorem allocpos_step_other Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → (∀ l le e, r ≠ ELetLoc l le e) → (∀ v pats, r ≠ ECase v pats) → M' = M.
  Proof. inversion 1; subst; intros Hl Hc; try done; [exfalso; by eapply Hl..|exfalso; by eapply Hc]. Qed.
End step.
