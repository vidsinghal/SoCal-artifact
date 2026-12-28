(** * The bridge between finite and production allocation environments

    Hypotheses are stated exactly.
    - No hypothesis: lookup correspondence and injectivity of the
      denotations; round trips under finite support; the characterization of
      representable families and environments; the observation; region
      insertion, removal and point update; the characterizations of the
      constant family and descendant override.
    - [WfDecl DD]: the executable constant family and descendant override,
      and so the finite start and descendant update. [WfDecl DD] supplies a
      finite path domain ([paths_of]); a family's support within that domain
      is still a premise of representing it ([representable_in_paths]).
    - The descendant characterization [desc_representable_iff] starts from a
      finite input family; it says nothing of an infinite one.

    The finite operations refine the production ones up to [AEnvEq]
    ([opt_rel AEnvEq]): both defined and equivalent, or both undefined, so
    undefinedness is preserved and reflected. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs.

Lemma opt_rel_None_iff {X Y} (Rel : Y → Y → Prop) (o1 : option X) (g : X → Y) o2 :
  opt_rel Rel (g <$> o1) o2 → o1 = None ↔ o2 = None.
Proof. destruct o1, o2; simpl; done. Qed.

Section families.
  Context {DD : Decls}.

  (** ** Families: lookup, uniqueness, round trips *)

  Lemma fam_of_fin_lookup F π : fam_of_fin F π = F !! π.
  Proof. done. Qed.

  (** Two finite families are equal iff they denote pointwise-equal
      families. No hypothesis. *)
  Lemma fam_of_fin_inj F G : FamEq (fam_of_fin F) (fam_of_fin G) ↔ F = G.
  Proof. split; [intros H; by apply map_eq|by intros ->]. Qed.

  (** The empty finite family is the empty partial family: a started
      family with no entry, not [φ]. *)
  Lemma fam_of_fin_empty : FamEq (fam_of_fin ∅) (λ _, None).
  Proof. intros π. apply lookup_empty. Qed.

  (** From a family with support in [l] to a finite family and back:
      pointwise the same. Needs only finite support. *)
  Lemma fin_of_fam_spec l f :
    (∀ π, is_Some (f π) → π ∈ l) → FamEq (fam_of_fin (fin_of_fam l f)) f.
  Proof.
    intros Hsupp π. unfold fam_of_fin, fin_of_fam.
    destruct (f π) as [L|] eqn:Hf.
    - apply elem_of_list_to_map_1'.
      + intros L' (π' & Hin & HL)%elem_of_list_omap. destruct (f π') eqn:Hf'; [|done].
        simpl in HL. injection HL as -> ->. congruence.
      + apply elem_of_list_omap. exists π. split; [apply Hsupp; by eexists|]. by rewrite Hf.
    - apply not_elem_of_list_to_map_1. intros ([π' L] & -> & Hin)%elem_of_list_fmap.
      apply elem_of_list_omap in Hin as (π'' & _ & HL). destruct (f π'') eqn:Hf'; [|done].
      simpl in *. injection HL as -> ->. congruence.
  Qed.

  (** From a finite family to a family and back: the same finite family,
      Leibniz, when [l] covers its domain. *)
  Lemma fin_of_fam_of F l : (∀ π, is_Some (F !! π) → π ∈ l) → fin_of_fam l (fam_of_fin F) = F.
  Proof. intros Hsupp. apply fam_of_fin_inj. by apply fin_of_fam_spec. Qed.

  (** A family is represented by a finite family iff its support is
      finite. No hypothesis. *)
  Theorem representable_iff f :
    (∃ F, FamEq (fam_of_fin F) f) ↔ ∃ l : list Path, ∀ π, is_Some (f π) → π ∈ l.
  Proof.
    split.
    - intros [F HF]. exists (map_to_list F).*1. intros π [L HL]. rewrite <-HF in HL.
      apply elem_of_list_fmap. exists (π, L). split; [done|]. by apply elem_of_map_to_list.
    - intros [l Hl]. exists (fin_of_fam l f). by apply fin_of_fam_spec.
  Qed.

  (** Support within the paths of a type with finitely many paths:
      representable. Both premises are needed: finitely many paths alone do
      not bound a raw family's entries off those paths. *)
  Lemma representable_in_paths τ f :
    (∃ l : list Path, ∀ π, PathOf DD τ π → π ∈ l) → (∀ π, is_Some (f π) → PathOf DD τ π) →
    ∃ F, FamEq (fam_of_fin F) f.
  Proof. intros [l Hl] Hsupp. apply representable_iff. exists l. intros π Hs. by apply Hl, Hsupp. Qed.

  (** Under [⊢data], every family with support on the paths of a type is
      representable. *)
  Corollary representable_WfDecl τ f :
    WfDecl DD → (∀ π, is_Some (f π) → PathOf DD τ π) → ∃ F, FamEq (fam_of_fin F) f.
  Proof.
    intros Hwf. apply representable_in_paths. exists (paths_of DD τ). intros π. by apply paths_of_spec.
  Qed.

  (** ** The constant family *)

  (** A finite family is [L_const] on [paths(τ)] iff it denotes the
      production constant family. No hypothesis. *)
  Lemma ConstFam_iff_ref τ L F : ConstFam DD τ L F ↔ FamEq (fam_of_fin F) (fam_const DD τ L).
  Proof.
    unfold fam_const, fam_of_fin. split.
    - intros Hc π. destruct (decide (PathOf DD τ π)) as [Hp|Hp].
      + by apply Hc.
      + destruct (F !! π) as [L'|] eqn:HF; [|done]. by apply Hc in HF as [_ ?].
    - intros Heq π L'. rewrite Heq. destruct (decide (PathOf DD τ π)); split; naive_solver.
  Qed.

  Lemma ConstFam_unique τ L F1 F2 : ConstFam DD τ L F1 → ConstFam DD τ L F2 → F1 = F2.
  Proof.
    intros H1%ConstFam_iff_ref H2%ConstFam_iff_ref. apply fam_of_fin_inj. by rewrite H1, H2.
  Qed.

  (** The constant family is finitely representable iff [paths(τ)] is
      finite. No hypothesis. *)
  Theorem const_representable_iff τ L :
    (∃ F, ConstFam DD τ L F) ↔ ∃ l : list Path, ∀ π, PathOf DD τ π → π ∈ l.
  Proof.
    setoid_rewrite ConstFam_iff_ref. rewrite representable_iff. unfold fam_const.
    split; intros [l Hl]; exists l; intros π Hπ.
    - apply Hl. by rewrite decide_True.
    - destruct (decide (PathOf DD τ π)) as [Hp|Hp]; [by apply Hl|by destruct Hπ].
  Qed.

  (** Under [⊢data], the executable [fin_const] is the constant family. *)
  Lemma fin_const_spec τ L : WfDecl DD → ConstFam DD τ L (fin_const DD τ L).
  Proof.
    intros Hwf π L'. unfold fin_const. split.
    - intros Hl. apply elem_of_list_to_map_2, elem_of_list_fmap in Hl as (π0 & [= <- <-] & Hin).
      split; [done|]. by apply (paths_of_spec _ _ Hwf).
    - intros [-> Hp]. apply elem_of_list_to_map_1'.
      + intros x' Hx'. apply elem_of_list_fmap in Hx' as (π0 & Heq & _). by injection Heq.
      + apply elem_of_list_fmap. exists π. split; [done|]. by apply (paths_of_spec _ _ Hwf).
  Qed.

  Lemma fin_const_ref τ L : WfDecl DD → FamEq (fam_of_fin (fin_const DD τ L)) (fam_const DD τ L).
  Proof. intros Hwf. apply ConstFam_iff_ref. by apply fin_const_spec. Qed.

  (** ** Point update: no hypothesis *)

  Lemma point_ref F π L : FamEq (fam_of_fin (<[π := L]> F)) (fam_point (fam_of_fin F) π L).
  Proof.
    intros π'. unfold fam_of_fin, fam_point. destruct (decide (π' = π)) as [->|Hne].
    - apply lookup_insert.
    - by rewrite lookup_insert_ne.
  Qed.

  (** ** Descendant override *)

  (** A finite family overrides [F] on [Desc(R, π)] iff it denotes the
      production override of [F]'s family. No hypothesis. *)
  Lemma DescOverride_iff_ref τR π L F F' :
    DescOverride DD τR π L F F' ↔ FamEq (fam_of_fin F') (fam_desc DD τR π L (fam_of_fin F)).
  Proof.
    unfold fam_desc, fam_of_fin. split.
    - intros [Hin Hout] π'. destruct (decide (Desc DD τR π π')) as [Hd|Hd]; [by apply Hin|by apply Hout].
    - intros Heq. split; intros π' Hd; rewrite Heq; [by rewrite decide_True|by rewrite decide_False].
  Qed.

  Lemma DescOverride_unique τR π L F F1 F2 :
    DescOverride DD τR π L F F1 → DescOverride DD τR π L F F2 → F1 = F2.
  Proof.
    intros H1%DescOverride_iff_ref H2%DescOverride_iff_ref. apply fam_of_fin_inj. by rewrite H1, H2.
  Qed.

  (** For a finite input family [F], the override is finitely representable
      iff the descendant set is finite. The statement is about finite
      inputs only: an infinite input family has no finite override
      whatever the descendant set. No hypothesis. *)
  Theorem desc_representable_iff τR π L F :
    (∃ F', DescOverride DD τR π L F F') ↔ ∃ l : list Path, ∀ π', Desc DD τR π π' → π' ∈ l.
  Proof.
    setoid_rewrite DescOverride_iff_ref. rewrite representable_iff. unfold fam_desc, fam_of_fin. split.
    - intros [l Hl]. exists l. intros π' Hd. apply Hl. by rewrite decide_True.
    - intros [l Hl]. exists (l ++ (map_to_list F).*1). intros π' Hs. apply elem_of_app.
      destruct (decide (Desc DD τR π π')) as [Hd|Hd]; [left; by apply Hl|right].
      destruct Hs as [L' HL]. apply elem_of_list_fmap. exists (π', L'). split; [done|].
      by apply elem_of_map_to_list.
  Qed.

  Lemma foldr_insert_lookup_in (π : Path) (L : Atom) (l : list Path) (F : FinFamily) π' πc :
    πc ∈ l → π' = π ++ πc → foldr (λ πc F, <[π ++ πc := L]> F) F l !! π' = Some L.
  Proof.
    intros Hin ->. induction l as [|x l IH]; simpl; [by apply not_elem_of_nil in Hin|].
    destruct (decide (π ++ πc = π ++ x)) as [Heq|Hne].
    - rewrite Heq. by rewrite lookup_insert.
    - rewrite lookup_insert_ne by done. apply elem_of_cons in Hin as [->|Hin]; [done|]. auto.
  Qed.

  Lemma foldr_insert_lookup_out (π : Path) (L : Atom) (l : list Path) (F : FinFamily) π' :
    (∀ πc, πc ∈ l → π' ≠ π ++ πc) → foldr (λ πc F, <[π ++ πc := L]> F) F l !! π' = F !! π'.
  Proof.
    intros Hn. induction l as [|x l IH]; simpl; [done|].
    rewrite lookup_insert_ne by (intros Heq; apply (Hn x); [left|done]).
    apply IH. intros πc Hin. apply Hn. by right.
  Qed.

  (** Under [⊢data], the executable override is the document's. *)
  Lemma fin_desc_fam_spec τR π τ L F :
    WfDecl DD → TypeAt DD τR π τ → DescOverride DD τR π L F (fin_desc_fam DD τ π L F).
  Proof.
    intros Hwf Ht. unfold fin_desc_fam. split.
    - intros π' (τ' & πc & Ht' & Hp & ->). apply (foldr_insert_lookup_in _ _ _ _ _ πc); [|done].
      apply (paths_of_spec _ _ Hwf). by rewrite (TypeAt_functional _ _ _ _ Ht Ht').
    - intros π' Hn. apply foldr_insert_lookup_out. intros πc Hin ->. apply Hn.
      exists τ, πc. split_and!; [done| |done]. by apply (paths_of_spec _ _ Hwf) in Hin.
  Qed.

  Lemma fin_desc_fam_ref τR π τ L F :
    WfDecl DD → TypeAt DD τR π τ →
    FamEq (fam_of_fin (fin_desc_fam DD τ π L F)) (fam_desc DD τR π L (fam_of_fin F)).
  Proof. intros Hwf Ht. apply DescOverride_iff_ref. by apply fin_desc_fam_spec. Qed.

  (** ** Non-representability *)

  Lemma elem_le_list_max (x : nat) (l : list nat) : x ∈ l → x ≤ list_max l.
  Proof.
    intros Hx. assert (Hall : Forall (λ k, k ≤ list_max l) l) by (apply list_max_le; lia).
    rewrite Forall_forall in Hall. by apply Hall.
  Qed.

  (** A type whose paths are unbounded in length has no finitely
      representable constant family, and no finitely representable override
      of its whole descendant set. No hypothesis. *)
  Theorem unbounded_not_representable τ L :
    (∀ n, ∃ π, PathOf DD τ π ∧ n ≤ length π) → ¬ ∃ F, FamEq (fam_of_fin F) (fam_const DD τ L).
  Proof.
    intros Hunb Hrep. setoid_rewrite <-ConstFam_iff_ref in Hrep.
    apply const_representable_iff in Hrep as [l Hl].
    destruct (Hunb (S (list_max (length <$> l)))) as (π & Hp & Hlen).
    pose proof (Hl π Hp) as Hin.
    assert (length π ≤ list_max (length <$> l)).
    { apply elem_le_list_max, elem_of_list_fmap. by exists π. }
    lia.
  Qed.

  Theorem unbounded_desc_not_representable τ L f :
    (∀ n, ∃ π, PathOf DD τ π ∧ n ≤ length π) → ¬ ∃ F, FamEq (fam_of_fin F) (fam_desc DD τ [] L f).
  Proof.
    intros Hunb [F HF]. destruct (Hunb (S (list_max (length <$> (map_to_list F).*1)))) as (π & Hp & Hlen).
    assert (Hd : Desc DD τ [] π) by (exists τ, π; split_and!; [constructor|done|done]).
    assert (Hin : is_Some (F !! π)).
    { rewrite <-fam_of_fin_lookup, HF. unfold fam_desc. rewrite decide_True by done. by eexists. }
    destruct Hin as [L' HL'].
    assert (length π ≤ list_max (length <$> (map_to_list F).*1)).
    { apply elem_le_list_max, elem_of_list_fmap. exists π. split; [done|].
      apply elem_of_list_fmap. exists (π, L'). split; [done|]. by apply elem_of_map_to_list. }
    lia.
  Qed.
End families.

Section environments.
  Context {DD : Decls} {Θ : Theta}.

  (** ** States and environments *)

  (** The denotation keeps the three states apart and is injective. *)
  Lemma state_of_fin_inj s1 s2 : AStateEq (state_of_fin s1) (state_of_fin s2) ↔ s1 = s2.
  Proof.
    split; [|intros ->; reflexivity].
    destruct s1 as [|F1], s2 as [|F2]; simpl; intros H; try done; try (by destruct H).
    f_equal. by apply fam_of_fin_inj.
  Qed.

  Lemma aenv_of_fin_lookup A R : aenv_of_fin A !! R = state_of_fin <$> A !! R.
  Proof. unfold aenv_of_fin. apply lookup_fmap. Qed.

  Lemma aenv_of_fin_none A R : aenv_of_fin A !! R = None ↔ A !! R = None.
  Proof. rewrite aenv_of_fin_lookup. by destruct (A !! R). Qed.

  Lemma aenv_of_fin_unstarted A R : aenv_of_fin A !! R = Some Unstarted ↔ A !! R = Some FUnstarted.
  Proof. rewrite aenv_of_fin_lookup. destruct (A !! R) as [[|F]|]; done. Qed.

  Lemma aenv_of_fin_started A R f :
    aenv_of_fin A !! R = Some (Started f) ↔ ∃ F, A !! R = Some (FStarted F) ∧ f = fam_of_fin F.
  Proof.
    rewrite aenv_of_fin_lookup. destruct (A !! R) as [[|F]|]; simpl; split; try done.
    - by intros (? & ? & _).
    - intros [= <-]. by exists F.
    - by intros (F' & [= ->] & ->).
    - by intros (? & ? & _).
  Qed.

  (** Finite environments are equal iff their denotations are equivalent. *)
  Lemma aenv_of_fin_inj A1 A2 : AEnvEq (aenv_of_fin A1) (aenv_of_fin A2) ↔ A1 = A2.
  Proof.
    split; [|intros ->; reflexivity].
    intros Heq. apply map_eq. intros R. specialize (Heq R). rewrite !aenv_of_fin_lookup in Heq.
    destruct (A1 !! R) as [s1|], (A2 !! R) as [s2|]; simpl in Heq; try done.
    f_equal. by apply state_of_fin_inj.
  Qed.

  (** An environment is represented by a finite one iff each of its started
      families has finite support. Unstarted regions and missing regions
      need nothing; finitely many regions are not enough. No hypothesis. *)
  Theorem aenv_representable_iff A :
    (∃ A', AEnvEq (aenv_of_fin A') A) ↔
    ∀ R f, A !! R = Some (Started f) → ∃ l : list Path, ∀ π, is_Some (f π) → π ∈ l.
  Proof.
    split.
    - intros [A' Heq] R f Ha. destruct (AEnvEq_started A (aenv_of_fin A') R f (symmetry Heq) Ha)
        as (g & Hg & Hfg).
      apply aenv_of_fin_started in Hg as (F & _ & ->). apply representable_iff. exists F. by symmetry.
    - induction A as [|R s A0 Hn IH] using map_ind; intros Hfin.
      + exists ∅. intros R. by rewrite aenv_of_fin_lookup, !lookup_empty.
      + destruct IH as [A0' HA0].
        { intros R' f Ha. apply (Hfin R' f). rewrite lookup_insert_ne; [done|]. intros ->. congruence. }
        destruct s as [|f].
        * exists (<[R := FUnstarted]> A0'). unfold aenv_of_fin. rewrite fmap_insert.
          by apply AEnvEq_insert.
        * destruct (Hfin R f) as [l Hl]; [by rewrite lookup_insert|].
          exists (<[R := FStarted (fin_of_fam l f)]> A0'). unfold aenv_of_fin. rewrite fmap_insert.
          apply AEnvEq_insert; [done|]. simpl. by apply fin_of_fam_spec.
  Qed.

  (** ** The observation: exact, for arbitrary declarations *)

  Theorem fin_observe_ref A R π : fin_observe DD Θ A R π = observe DD Θ (aenv_of_fin A) R π.
  Proof.
    unfold fin_observe, observe. destruct (Θ !! R) as [τR|]; simpl; [|done].
    destruct (decide (PathOf DD τR π)); [|done]. rewrite aenv_of_fin_lookup.
    by destruct (A !! R) as [[|F]|].
  Qed.

  (** Defined exactly where the production observation is, with the same
      value: a missing entry, a non-path and a missing family entry stay
      undefined, and [φ] stays [φ]. *)
  Corollary fin_observe_spec A R π o :
    fin_observe DD Θ A R π = Some o ↔ Observe DD Θ (aenv_of_fin A) R π o.
  Proof. rewrite fin_observe_ref. apply observe_spec. Qed.

  Corollary fin_observe_None A R π :
    fin_observe DD Θ A R π = None ↔ ∀ o, ¬ Observe DD Θ (aenv_of_fin A) R π o.
  Proof. rewrite fin_observe_ref. apply observe_None. Qed.

  (** ** The operations *)

  (** Insertion and removal: Leibniz, no hypothesis. *)
  Theorem fin_insert_ref A R : aenv_of_fin <$> fin_insert A R = a_insert (aenv_of_fin A) R.
  Proof.
    unfold fin_insert, a_insert. rewrite aenv_of_fin_lookup.
    destruct (A !! R); simpl; [done|]. unfold aenv_of_fin. by rewrite fmap_insert.
  Qed.

  Theorem fin_remove_ref A R : aenv_of_fin (fin_remove A R) = a_remove (aenv_of_fin A) R.
  Proof. unfold aenv_of_fin, fin_remove, a_remove. by rewrite fmap_delete. Qed.

  (** Point update: up to [AEnvEq], no hypothesis. *)
  Theorem fin_point_ref A R π L :
    opt_rel AEnvEq (aenv_of_fin <$> fin_point DD Θ A R π L) (a_point DD Θ (aenv_of_fin A) R π L).
  Proof.
    unfold fin_point, a_point. destruct (Θ !! R) as [τR|]; simpl; [|done].
    destruct (decide (PathOf DD τR π)); [|done]. rewrite aenv_of_fin_lookup.
    destruct (A !! R) as [[|F]|]; simpl; try done.
    unfold aenv_of_fin at 1. rewrite fmap_insert. apply AEnvEq_insert; [done|]. simpl. apply point_ref.
  Qed.

  (** Start and descendant update: up to [AEnvEq], under [⊢data]. *)
  Theorem fin_start_ref A R L :
    WfDecl DD → opt_rel AEnvEq (aenv_of_fin <$> fin_start DD Θ A R L) (a_start DD Θ (aenv_of_fin A) R L).
  Proof.
    intros Hwf. unfold fin_start, a_start. destruct (Θ !! R) as [τR|]; simpl; [|done].
    unfold aenv_of_fin at 1. rewrite fmap_insert. apply AEnvEq_insert; [done|]. simpl.
    by apply fin_const_ref.
  Qed.

  Theorem fin_desc_ref A R π L :
    WfDecl DD → opt_rel AEnvEq (aenv_of_fin <$> fin_desc DD Θ A R π L) (a_desc DD Θ (aenv_of_fin A) R π L).
  Proof.
    intros Hwf. unfold fin_desc, a_desc. destruct (Θ !! R) as [τR|]; simpl; [|done].
    destruct (type_at_exact DD τR π) as [τ|] eqn:Ht; simpl.
    - apply type_at_exact_spec in Ht. pose proof (TypeAt_PathOf _ _ _ Ht) as Hp.
      rewrite decide_True by done. rewrite aenv_of_fin_lookup.
      destruct (A !! R) as [[|F]|]; simpl; try done.
      unfold aenv_of_fin at 1. rewrite fmap_insert. apply AEnvEq_insert; [done|]. simpl.
      by apply fin_desc_fam_ref.
    - rewrite decide_False; [done|]. intros Hp. apply PathOf_iff_exact in Hp as [τ Hτ]. congruence.
  Qed.

  (** Undefinedness is preserved and reflected. *)
  Corollary fin_point_None A R π L :
    fin_point DD Θ A R π L = None ↔ a_point DD Θ (aenv_of_fin A) R π L = None.
  Proof. eapply opt_rel_None_iff, fin_point_ref. Qed.

  Corollary fin_start_None A R L :
    fin_start DD Θ A R L = None ↔ a_start DD Θ (aenv_of_fin A) R L = None.
  Proof.
    unfold fin_start, a_start. rewrite !fmap_None. done.
  Qed.

  Corollary fin_desc_None A R π L :
    WfDecl DD → fin_desc DD Θ A R π L = None ↔ a_desc DD Θ (aenv_of_fin A) R π L = None.
  Proof. intros Hwf. eapply opt_rel_None_iff, fin_desc_ref, Hwf. Qed.
End environments.
